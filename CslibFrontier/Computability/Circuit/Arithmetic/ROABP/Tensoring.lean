module

public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP.Nisan
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker Tensoring of Multivariate Polynomials and Nisan Rank Multiplicativity

This module defines the `l`-fold Kronecker tensoring operator `tensorPoly d l f` obtained by
multiplying variable-power shifts `f(x_1^{(d+1)^k}, ..., x_n^{(d+1)^k})` for `0 ≤ k < l`, and
proves exact multiplicativity of Nisan matrix rank under tensoring (`nisanRank_tensorPoly`)
whenever each individual variable degree of `f` is at most `d`.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.tensorPoly`: `l`-fold Kronecker tensoring operator
  with base `d + 1`.

## Main results

* `CslibFrontier.Circuits.Arithmetic.nisanRank_mul_pow_subst`: multiplicative Nisan rank
  under disjoint base-`d + 1` exponent scaling.
* `CslibFrontier.Circuits.Arithmetic.nisanRank_tensorPoly`:
  `nisanRank (tensorPoly d l f) S = (nisanRank f S) ^ l`.
* `CslibFrontier.Circuits.Arithmetic.totalDegree_tensorPoly_le`: total degree upper bound
  under tensoring.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic

open MvPolynomial Finset

/-! ### Kronecker rank multiplicativity: Kronecker Tensoring of Nisan Rank -/

section Tensoring

variable {F : Type*} [Field F] {n : ℕ}

/-- The `l`-fold tensoring `f^{⊗ l}(x) = ∏_{k=0}^{l-1} f(x_1^{(d+1)^k}, …, x_n^{(d+1)^k})`. -/
noncomputable def tensorPoly (d l : ℕ) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∏ k ∈ Finset.range l,
    MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1) ^ k) f

theorem tensorPoly_zero (d : ℕ) (f : MvPolynomial (Fin n) F) : tensorPoly d 0 f = 1 := by
  simp [tensorPoly]

theorem tensorPoly_succ (d l : ℕ) (f : MvPolynomial (Fin n) F) :
    tensorPoly d (l + 1) f =
      f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1))
        (tensorPoly d l f) := by
  unfold tensorPoly
  rw [Finset.prod_range_succ', pow_zero, map_prod]
  simp only [pow_one]
  have h0 : MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F)) f = f := by
    simpa using MvPolynomial.aeval_X_left_apply f
  rw [h0, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcomp :
      (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1))).comp
          (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1) ^ k)) =
        MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1) ^ (k + 1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_pow, ← pow_mul, ← pow_succ']
  exact (AlgHom.congr_fun hcomp f).symm

theorem tensorPoly_succ_right (d l : ℕ) (f : MvPolynomial (Fin n) F) :
    tensorPoly d (l + 1) f =
      tensorPoly d l f *
        MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1) ^ l) f := by
  unfold tensorPoly
  rw [Finset.prod_range_succ]

theorem eval_zero_tensorPoly (d l : ℕ) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval (0 : Fin n → F) (tensorPoly d l f) =
      (MvPolynomial.eval (0 : Fin n → F) f) ^ l := by
  induction l with
  | zero => simp [tensorPoly_zero]
  | succ l ih =>
    rw [tensorPoly_succ, map_mul, pow_succ']
    have hcomp : (MvPolynomial.eval (0 : Fin n → F)).comp
        (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1))).toRingHom =
        MvPolynomial.eval (0 : Fin n → F) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have happ := RingHom.congr_fun hcomp (tensorPoly d l f)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at happ
    rw [happ, ih]

private noncomputable def loPart (B : ℕ) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (· % B) (Nat.zero_mod B)

private noncomputable def hiPart (B : ℕ) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (· / B) (Nat.zero_div B)

private theorem loPart_apply (B : ℕ) (m : Fin n →₀ ℕ) (i : Fin n) : loPart B m i = m i % B :=
  Finsupp.mapRange_apply

private theorem hiPart_apply (B : ℕ) (m : Fin n →₀ ℕ) (i : Fin n) : hiPart B m i = m i / B :=
  Finsupp.mapRange_apply

private theorem loPart_add_smul_hiPart (B : ℕ) (m : Fin n →₀ ℕ) :
    loPart B m + B • hiPart B m = m := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, loPart_apply, hiPart_apply]
  exact Nat.mod_add_div (m i) B

private theorem loPart_add_smul {B : ℕ} {a b : Fin n →₀ ℕ} (ha : ∀ i, a i < B) :
    loPart B (a + B • b) = a := by
  ext i
  simp only [loPart_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i)]

private theorem hiPart_add_smul {B : ℕ} (hB : 0 < B) {a b : Fin n →₀ ℕ} (ha : ∀ i, a i < B) :
    hiPart B (a + B • b) = b := by
  ext i
  simp only [hiPart_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [add_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (ha i), add_zero]

private theorem coeff_aeval_pow {B : ℕ} (hB : 0 < B) (g : MvPolynomial (Fin n) F)
    (u : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ B) g).coeff u =
      if ∀ i, B ∣ u i then g.coeff (hiPart B u) else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial β c =>
    have hmon :
        MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ B) (monomial β c) =
          monomial (B • β) c := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
      congr 1
      have hsupp : (B • β).support = β.support := by
        ext i
        simp [Finsupp.mem_support_iff, hB.ne']
      rw [hsupp]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [← pow_mul]
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hdiv : ∀ i, B ∣ u i
    · rw [ite_eq_left hdiv]
      have hiff : B • β = u ↔ β = hiPart B u := by
        constructor
        · intro heq
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) i
          simp only [Finsupp.smul_apply, smul_eq_mul] at hi
          rw [hiPart_apply, ← hi, Nat.mul_div_right _ hB]
        · intro heq
          ext i
          rw [heq, Finsupp.smul_apply, smul_eq_mul, hiPart_apply]
          exact Nat.mul_div_cancel' (hdiv i)
      by_cases h : β = hiPart B u
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    · rw [ite_eq_right hdiv]
      have hne : B • β ≠ u := by
        intro heq
        apply hdiv
        intro i
        have hi := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi
        exact ⟨β i, hi.symm⟩
      rw [ite_eq_right hne]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

private theorem coeff_mul_aeval_pow {d : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d) (m : Fin n →₀ ℕ) :
    (f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1)) g).coeff m =
      f.coeff (loPart (d + 1) m) * g.coeff (hiPart (d + 1) m) := by
  set B := d + 1
  have hB : 0 < B := Nat.succ_pos d
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single_of_mem (loPart B m, B • hiPart B m)
    (Finset.mem_antidiagonal.mpr (loPart_add_smul_hiPart B m))]
  · rw [coeff_aeval_pow hB]
    have hdiv : ∀ i, B ∣ (B • hiPart B m) i := fun i => ⟨hiPart B m i, rfl⟩
    rw [ite_eq_left hdiv]
    have hhi : hiPart B (B • hiPart B m) = hiPart B m := by
      ext i; simp [hiPart_apply, Nat.mul_div_right _ hB]
    rw [hhi]
  · rintro ⟨α, u⟩ hmem hne
    have hsum : α + u = m := Finset.mem_antidiagonal.mp hmem
    by_cases hα : ∀ i, α i < B
    · by_cases hu : ∀ i, B ∣ u i
      · exfalso
        have hu_eq : u = B • hiPart B u := by
          ext i; simp [hiPart_apply, Nat.mul_div_cancel' (hu i)]
        have hm_eq : m = α + B • hiPart B u := by
          rw [← hsum]
          conv_lhs => rw [hu_eq]
        have h1 : loPart B m = α := by rw [hm_eq]; exact loPart_add_smul hα
        have h2 : hiPart B m = hiPart B u := by rw [hm_eq]; exact hiPart_add_smul hB hα
        exact hne (Prod.ext h1.symm (by rw [hu_eq, ← h2]))
      · rw [coeff_aeval_pow hB, ite_eq_right hu, mul_zero]
    · push Not at hα
      obtain ⟨i, hi⟩ := hα
      have hf0 : f.coeff α = 0 := by
        by_contra hnz
        have hle : α i ≤ f.degreeOf i :=
          MvPolynomial.monomial_le_degreeOf i (mem_support_iff.mpr hnz)
        have := hf i
        omega
      rw [hf0, zero_mul]

private theorem nisanRow_mul_aeval_pow {d : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d) (S : Finset (Fin n)) (m u : Fin n →₀ ℕ) :
    nisanRow (f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1)) g) S m u =
      nisanRow f S (loPart (d + 1) m) (loPart (d + 1) u) *
        nisanRow g S (hiPart (d + 1) m) (hiPart (d + 1) u) := by
  set B := d + 1
  by_cases hsupp : (∀ i, i ∉ S → m i = 0) ∧ (∀ i, i ∈ S → u i = 0)
  · have hloM : ∀ i, i ∉ S → loPart B m i = 0 := fun i hi => by simp [loPart_apply, hsupp.1 i hi]
    have hhiM : ∀ i, i ∉ S → hiPart B m i = 0 := fun i hi => by simp [hiPart_apply, hsupp.1 i hi]
    have hloU : ∀ i, i ∈ S → loPart B u i = 0 := fun i hi => by simp [loPart_apply, hsupp.2 i hi]
    have hhiU : ∀ i, i ∈ S → hiPart B u i = 0 := fun i hi => by simp [hiPart_apply, hsupp.2 i hi]
    have hloSum : loPart B (m + u) = loPart B m + loPart B u := by
      ext i
      by_cases hi : i ∈ S
      · simp [loPart_apply, hsupp.2 i hi]
      · simp [loPart_apply, hsupp.1 i hi]
    have hhiSum : hiPart B (m + u) = hiPart B m + hiPart B u := by
      ext i
      by_cases hi : i ∈ S
      · simp [hiPart_apply, hsupp.2 i hi]
      · simp [hiPart_apply, hsupp.1 i hi]
    rw [nisanRow_apply, nisanRow_apply, nisanRow_apply]
    rw [ite_eq_left hsupp, ite_eq_left ⟨hloM, hloU⟩, ite_eq_left ⟨hhiM, hhiU⟩,
      coeff_mul_aeval_pow hf, hloSum, hhiSum]
  · rw [nisanRow_apply, nisanRow_apply, nisanRow_apply]
    rw [ite_eq_right hsupp]
    by_cases h1 : (∀ i, i ∉ S → loPart B m i = 0) ∧ (∀ i, i ∈ S → loPart B u i = 0)
    · have h2 : ¬ ((∀ i, i ∉ S → hiPart B m i = 0) ∧ (∀ i, i ∈ S → hiPart B u i = 0)) := by
        intro h2
        apply hsupp
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := Nat.mod_add_div (m i) B
          have h1' := h1.1 i hi
          have h2' := h2.1 i hi
          rw [loPart_apply] at h1'; rw [hiPart_apply] at h2'
          rw [h1', h2', mul_zero, add_zero] at h
          exact h.symm
        · have h := Nat.mod_add_div (u i) B
          have h1' := h1.2 i hi
          have h2' := h2.2 i hi
          rw [loPart_apply] at h1'; rw [hiPart_apply] at h2'
          rw [h1', h2', mul_zero, add_zero] at h
          exact h.symm
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- One-step Kronecker multiplication of Nisan rank when `f` has individual degree at most `d`. -/
theorem nisanRank_mul_pow_subst {d : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d) (S : Finset (Fin n)) :
    nisanRank (f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1)) g) S =
      nisanRank f S * nisanRank g S := by
  classical
  set B := d + 1
  have hB : 0 < B := Nat.succ_pos d
  set h := f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ B) g
  let kron (a b : (Fin n →₀ ℕ) → F) : (Fin n →₀ ℕ) → F :=
    fun u => a (loPart B u) * b (hiPart B u)
  have hkron_add_left : ∀ a₁ a₂ b, kron (a₁ + a₂) b = kron a₁ b + kron a₂ b := by
    intro a₁ a₂ b; funext u; simp [kron, add_mul]
  have hkron_add_right : ∀ a b₁ b₂, kron a (b₁ + b₂) = kron a b₁ + kron a b₂ := by
    intro a b₁ b₂; funext u; simp [kron, mul_add]
  have hkron_smul_left : ∀ (c : F) a b, kron (c • a) b = c • kron a b := by
    intro c a b; funext u; simp [kron, mul_assoc]
  have hkron_smul_right : ∀ (c : F) a b, kron a (c • b) = c • kron a b := by
    intro c a b; funext u; simp [kron]; ring
  have hkron_zero_left : ∀ b, kron 0 b = 0 := by intro b; funext u; simp [kron]
  have hkron_zero_right : ∀ a, kron a 0 = 0 := by intro a; funext u; simp [kron]
  let bf := Module.finBasis F (nisanRowSpace f S)
  let bg := Module.finBasis F (nisanRowSpace g S)
  set rf := nisanRank f S
  set rg := nisanRank g S
  have hrf : Module.finrank F (nisanRowSpace f S) = rf := (nisanRank_eq_finrank f S).symm
  have hrg : Module.finrank F (nisanRowSpace g S) = rg := (nisanRank_eq_finrank g S).symm
  let bf' : Module.Basis (Fin rf) F (nisanRowSpace f S) := bf.reindex (finCongr hrf)
  let bg' : Module.Basis (Fin rg) F (nisanRowSpace g S) := bg.reindex (finCongr hrg)
  apply le_antisymm
  · let gen : Fin rf × Fin rg → ((Fin n →₀ ℕ) → F) := fun p => kron (bf' p.1).1 (bg' p.2).1
    have hle : nisanRowSpace h S ≤ Submodule.span F (Set.range gen) := by
      rw [nisanRowSpace_eq_span, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      have hrow : nisanRow h S m =
          kron (nisanRow f S (loPart B m)) (nisanRow g S (hiPart B m)) := by
        funext u; exact nisanRow_mul_aeval_pow hf S m u
      rw [hrow]
      let am : nisanRowSpace f S :=
        ⟨nisanRow f S (loPart B m), by
          rw [nisanRowSpace_eq_span]; exact Submodule.subset_span ⟨_, rfl⟩⟩
      let bm : nisanRowSpace g S :=
        ⟨nisanRow g S (hiPart B m), by
          rw [nisanRowSpace_eq_span]; exact Submodule.subset_span ⟨_, rfl⟩⟩
      have ham : (am : (Fin n →₀ ℕ) → F) = ∑ i : Fin rf, (bf'.repr am i) • (bf' i).1 := by
        have := bf'.sum_repr am
        exact (congrArg Subtype.val this).symm.trans (by
          rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun _ _ => rfl)
      have hbm : (bm : (Fin n →₀ ℕ) → F) = ∑ j : Fin rg, (bg'.repr bm j) • (bg' j).1 := by
        have := bg'.sum_repr bm
        exact (congrArg Subtype.val this).symm.trans (by
          rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun _ _ => rfl)
      have hexp : kron am.1 bm.1 =
          ∑ i : Fin rf, ∑ j : Fin rg, (bf'.repr am i * bg'.repr bm j) • gen (i, j) := by
        funext u
        dsimp only [kron, gen]
        rw [ham, hbm]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [show kron (nisanRow f S (loPart B m)) (nisanRow g S (hiPart B m)) = kron am.1 bm.1 from
        rfl, hexp]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have : FiniteDimensional F (Submodule.span F (Set.range gen)) :=
      FiniteDimensional.span_of_finite F (Set.finite_range gen)
    have hfin := finrank_span_le_card (R := F) (s := Set.range gen)
    have hcard : (Set.range gen).toFinset.card ≤ rf * rg := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    rw [nisanRank_eq_finrank]
    exact (Submodule.finrank_mono hle).trans (hfin.trans hcard)
  · have hkron_mem : ∀ a ∈ nisanRowSpace f S, ∀ b ∈ nisanRowSpace g S,
        kron a b ∈ nisanRowSpace h S := by
      intro a ha b hb
      rw [nisanRowSpace_eq_span] at ha hb
      induction ha using Submodule.span_induction with
      | mem _ hma =>
        obtain ⟨m₁, rfl⟩ := hma
        induction hb using Submodule.span_induction with
        | mem _ hmb =>
          obtain ⟨m₂, rfl⟩ := hmb
          by_cases hm1 : ∀ i, m₁ i < B
          · have heq : kron (nisanRow f S m₁) (nisanRow g S m₂) =
                nisanRow h S (m₁ + B • m₂) := by
              funext u
              rw [nisanRow_mul_aeval_pow hf S (m₁ + B • m₂) u,
                loPart_add_smul hm1, hiPart_add_smul hB hm1]
            rw [heq, nisanRowSpace_eq_span]
            exact Submodule.subset_span ⟨m₁ + B • m₂, rfl⟩
          · push Not at hm1
            obtain ⟨i, hi⟩ := hm1
            have hzero : nisanRow f S m₁ = 0 := by
              funext u
              rw [Pi.zero_apply, nisanRow_apply]
              split_ifs with hsupp
              · by_contra hnz
                have hle := MvPolynomial.monomial_le_degreeOf i (mem_support_iff.mpr hnz)
                have := hf i
                simp only [Finsupp.add_apply] at hle
                omega
              · rfl
            rw [hzero, hkron_zero_left]
            exact Submodule.zero_mem _
        | zero => rw [hkron_zero_right]; exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => rw [hkron_add_right]; exact Submodule.add_mem _ h1 h2
        | smul c _ _ h1 => rw [hkron_smul_right]; exact Submodule.smul_mem _ c h1
      | zero => rw [hkron_zero_left]; exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => rw [hkron_add_left]; exact Submodule.add_mem _ h1 h2
      | smul c _ _ h1 => rw [hkron_smul_left]; exact Submodule.smul_mem _ c h1
    have hvanish : ∀ a ∈ nisanRowSpace f S, ∀ u : Fin n →₀ ℕ, (∃ i, B ≤ u i) → a u = 0 := by
      intro a ha
      rw [nisanRowSpace_eq_span] at ha
      induction ha using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        intro u ⟨i, hi⟩
        rw [nisanRow_apply]
        split_ifs with hsupp
        · by_contra hnz
          have hle := MvPolynomial.monomial_le_degreeOf i (mem_support_iff.mpr hnz)
          have := hf i
          simp only [Finsupp.add_apply] at hle
          omega
        · rfl
      | zero => intro _ _; rfl
      | add _ _ _ _ h1 h2 => intro u hu; simp [h1 u hu, h2 u hu]
      | smul _ _ _ h1 => intro u hu; simp [h1 u hu]
    let vecs : Fin rf × Fin rg → nisanRowSpace h S :=
      fun p => ⟨kron (bf' p.1).1 (bg' p.2).1, hkron_mem _ (bf' p.1).2 _ (bg' p.2).2⟩
    have hli : LinearIndependent F vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_val : ∀ u : Fin n →₀ ℕ,
          ∑ p : Fin rf × Fin rg, c p * kron (bf' p.1).1 (bg' p.2).1 u = 0 := by
        intro u
        have := congrFun (congrArg Subtype.val hc) u
        simpa [vecs, Finset.sum_apply] using this
      have hmid : ∀ i : Fin rf, ∀ u₂ : Fin n →₀ ℕ,
          ∑ j : Fin rg, c (i, j) * (bg' j).1 u₂ = 0 := by
        intro i u₂
        have hlin : ∑ i' : Fin rf, (∑ j : Fin rg, c (i', j) * (bg' j).1 u₂) • bf' i' = 0 := by
          apply Subtype.ext
          funext u₁
          simp only [Submodule.coe_zero, Pi.zero_apply, Submodule.coe_sum,
            SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hu1 : ∀ k, u₁ k < B
          · have h0 := hc_val (u₁ + B • u₂)
            simp only [kron, loPart_add_smul hu1, hiPart_add_smul hB hu1,
              Fintype.sum_prod_type] at h0
            rw [← h0]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          · push Not at hu1
            refine Finset.sum_eq_zero fun i' _ => ?_
            rw [hvanish _ (bf' i').2 u₁ hu1, mul_zero]
        exact Fintype.linearIndependent_iff.mp bf'.linearIndependent _ hlin i
      rintro ⟨i, j⟩
      have hlin2 : ∑ j' : Fin rg, c (i, j') • bg' j' = 0 := by
        apply Subtype.ext
        funext u₂
        simpa [Finset.sum_apply] using hmid i u₂
      exact Fintype.linearIndependent_iff.mp bg'.linearIndependent _ hlin2 j
    have hle := hli.fintype_card_le_finrank
    simpa [nisanRank_eq_finrank] using hle

/-- **Kronecker rank multiplicativity**: for every
polynomial `f` of individual degree at most `d`, every `l : ℕ`, and every variable subset `S`,
`nisanRank (tensorPoly d l f) S = (nisanRank f S) ^ l`. -/
theorem nisanRank_tensorPoly {d : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d) (l : ℕ) (S : Finset (Fin n)) :
    nisanRank (tensorPoly d l f) S = (nisanRank f S) ^ l := by
  induction l with
  | zero =>
    rw [tensorPoly_zero, pow_zero]
    have h1 : (1 : MvPolynomial (Fin n) F) = monomial 0 (1 : F) := by simp
    exact le_antisymm (h1 ▸ nisanRank_monomial_le_one 0 1 S)
      (one_le_nisanRank_of_ne_zero one_ne_zero S)
  | succ l ih =>
    rw [tensorPoly_succ, nisanRank_mul_pow_subst hf S, ih, pow_succ']

theorem totalDegree_aeval_pow_le (B : ℕ) (g : MvPolynomial (Fin n) F) :
    (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ B) g).totalDegree ≤
      B * g.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  by_cases hB : B = 0
  · subst hB
    have hconst : ∀ p : MvPolynomial (Fin n) F,
        MvPolynomial.aeval (fun _ : Fin n => (1 : MvPolynomial (Fin n) F)) p =
        C (MvPolynomial.eval (fun _ => 1) p) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial β c => simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
      | add p q hp hq => simp [hp, hq]
    simp only [pow_zero] at hm
    rw [hconst g] at hm
    have hm0 : m = 0 := by
      by_contra hne
      exact mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)])
    subst hm0; simp
  · have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    have hcoeff := coeff_aeval_pow hBpos g m
    have hnz : (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ B) g).coeff m ≠ 0 :=
      mem_support_iff.mp hm
    rw [hcoeff] at hnz
    split_ifs at hnz with hdiv
    · have hhi_supp : hiPart B m ∈ g.support := mem_support_iff.mpr hnz
      have hdeg := MvPolynomial.le_totalDegree hhi_supp
      have hsum_eq : m.sum (fun _ e => e) = B * (hiPart B m).sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl),
          Finsupp.sum_fintype (hiPart B m) (fun _ e => e) (fun _ => rfl), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hiPart_apply, Nat.mul_div_cancel' (hdiv i)]
      rw [hsum_eq]
      exact Nat.mul_le_mul_left B hdeg
    · exact absurd rfl hnz

private theorem totalDegree_tensorPoly_le_sum {d D : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : f.totalDegree ≤ D) (l : ℕ) :
    (tensorPoly d l f).totalDegree ≤ D * ∑ k ∈ Finset.range l, (d + 1) ^ k := by
  induction l with
  | zero => simp [tensorPoly_zero]
  | succ l ih =>
    rw [tensorPoly_succ, Finset.sum_range_succ', pow_zero]
    have hmul := MvPolynomial.totalDegree_mul f
      (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1)) (tensorPoly d l f))
    have haev := totalDegree_aeval_pow_le (d + 1) (tensorPoly d l f)
    have hsum : (∑ k ∈ Finset.range l, (d + 1) ^ (k + 1)) =
        (d + 1) * ∑ k ∈ Finset.range l, (d + 1) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    calc (f * MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1))
            (tensorPoly d l f)).totalDegree
        ≤ f.totalDegree +
            (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) F) ^ (d + 1))
              (tensorPoly d l f)).totalDegree := hmul
      _ ≤ D + (d + 1) * (D * ∑ k ∈ Finset.range l, (d + 1) ^ k) :=
            Nat.add_le_add hf (haev.trans (Nat.mul_le_mul_left _ ih))
      _ = D * ((∑ k ∈ Finset.range l, (d + 1) ^ (k + 1)) + 1) := by rw [hsum]; ring

theorem totalDegree_tensorPoly_le {d D : ℕ} (hd : 1 ≤ d) {f : MvPolynomial (Fin n) F}
    (hf : f.totalDegree ≤ D) (l : ℕ) :
    (tensorPoly d l f).totalDegree ≤ D * (d + 1) ^ l := by
  have hgeom : d * (∑ k ∈ Finset.range l, (d + 1) ^ k) + 1 = (d + 1) ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      linarith
  have hle : (∑ k ∈ Finset.range l, (d + 1) ^ k) ≤ (d + 1) ^ l := by
    have : 1 * (∑ k ∈ Finset.range l, (d + 1) ^ k) ≤ d * (∑ k ∈ Finset.range l, (d + 1) ^ k) :=
      Nat.mul_le_mul_right _ hd
    omega
  exact (totalDegree_tensorPoly_le_sum hf l).trans (Nat.mul_le_mul_left D hle)

end Tensoring

end CslibFrontier.Circuits.Arithmetic
