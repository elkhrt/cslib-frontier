module

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Weight Bound for Polynomial Threshold Functions

Every degree-`k` polynomial threshold function (PTF) on `n` Boolean variables admits an integer
Fourier representation whose weights are bounded in absolute value by `N!`, where
`N = #{S : Finset (Fin n) | #S ≤ k} ≤ (n + 1) ^ k`.

The proof rescales a real Fourier representation to satisfy `signVal (f x) · p(x) ≥ 1` everywhere,
descends along orthogonal directions to a vertex of the feasibility polytope where `N` linearly
independent constraints are tight, and applies Cramer's rule over `ℤ` with the Leibniz determinant
bound for `±1` matrices.

## Main results

* `CslibFrontier.BooleanAnalysis.card_lowDegSets_le`:
  `Fintype.card {S : Finset (Fin n) // S.card ≤ k} ≤ (n + 1) ^ k`.
* `CslibFrontier.BooleanAnalysis.muroga_ptf_integer_weights`:
  integer-weight existence and `N!` magnitude bound for `Cslib.BitString.IsPTF k f`.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Finset Function Cslib Cslib.BitString
open scoped BigOperators

/-- Integer sign convention `false ↦ 1`, `true ↦ -1`. -/
def signValInt (b : Bool) : ℤ :=
  if b then -1 else 1

/-- `signValInt false = 1`. -/
@[simp] theorem signValInt_false : signValInt false = 1 := by rfl

/-- `signValInt true = -1`. -/
@[simp] theorem signValInt_true : signValInt true = -1 := by rfl

/-- Casting `signValInt b : ℤ` to `ℝ` recovers `Cslib.BitString.signVal b`. -/
@[simp] theorem signValInt_cast (b : Bool) : (signValInt b : ℝ) = signVal b := by
  cases b <;> simp [signValInt]

/-- Casting the integer parity character `chi ℤ S x` to `ℝ` recovers `chi ℝ S x`. -/
@[simp] theorem chi_int_cast {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    (Cslib.BitString.chi ℤ S x : ℝ) = Cslib.BitString.chi ℝ S x := by
  simp [Cslib.BitString.chi]

/-- The number of subsets of `Fin n` of cardinality at most `k` is at most `(n + 1) ^ k`. -/
theorem card_lowDegSets_le (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ k} ≤ (n + 1) ^ k := by
  classical
  let embed : {S : Finset (Fin n) // S.card ≤ k} → (Fin k → Option (Fin n)) :=
    fun S i =>
      if hi : i.1 < (S.1.sort (· ≤ ·)).length then
        some ((S.1.sort (· ≤ ·))[i.1]'hi)
      else none
  have hinj : Function.Injective embed := by
    intro S₁ S₂ h
    apply Subtype.ext
    ext a
    have hmem (S : {S : Finset (Fin n) // S.card ≤ k}) :
        a ∈ S.1 ↔ ∃ i : Fin k, embed S i = some a := by
      constructor
      · intro ha
        have hsort : a ∈ S.1.sort (· ≤ ·) := (Finset.mem_sort _).2 ha
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hsort
        have hlen : (S.1.sort (· ≤ ·)).length = S.1.card := Finset.length_sort _
        have hidx' : idx < S.1.card := by simpa [hlen] using hidx
        refine ⟨⟨idx, lt_of_lt_of_le hidx' S.2⟩, ?_⟩
        simp [embed, hidx', hget]
      · rintro ⟨i, hi⟩
        simp only [embed] at hi
        split_ifs at hi with hlt
        injection hi with hval
        exact (Finset.mem_sort _).1 (hval ▸ List.getElem_mem hlt)
    rw [hmem S₁, hmem S₂, h]
  calc Fintype.card {S : Finset (Fin n) // S.card ≤ k}
      ≤ Fintype.card (Fin k → Option (Fin n)) := Fintype.card_le_of_injective embed hinj
    _ = (n + 1) ^ k := by simp [Fintype.card_option]

/-- Every degree-`k` polynomial threshold function on `n` Boolean inputs admits integer Fourier
weights `w : {S : Finset (Fin n) // S.card ≤ k} → ℤ` with `|w S| ≤ N!` (where
`N = Fintype.card {S : Finset (Fin n) // S.card ≤ k}`) and margin at least `1` on every input. -/
theorem muroga_ptf_integer_weights {n k : ℕ} {f : BitString n → Bool}
    (hf : Cslib.BitString.IsPTF k f) :
    ∃ w : {S : Finset (Fin n) // S.card ≤ k} → ℤ,
      (∀ S, (w S).natAbs ≤ (Fintype.card {S : Finset (Fin n) // S.card ≤ k}).factorial) ∧
      ∀ x : BitString n,
        1 ≤ signValInt (f x) * ∑ S : {S : Finset (Fin n) // S.card ≤ k},
          w S * Cslib.BitString.chi ℤ S.1 x := by
  classical
  let T := {S : Finset (Fin n) // S.card ≤ k}
  set N := Fintype.card T
  obtain ⟨p, hpdeg, hppos⟩ := Cslib.BitString.isPTF_iff.mp hf
  let AInt (x : BitString n) (S : T) : ℤ := signValInt (f x) * Cslib.BitString.chi ℤ S.1 x
  let A (x : BitString n) (S : T) : ℝ := signVal (f x) * Cslib.BitString.chi ℝ S.1 x
  have hAcast (x : BitString n) (S : T) : (AInt x S : ℝ) = A x S := by
    simp [AInt, A]
  have hex_min : ∃ x₀ : BitString n, ∀ x, signVal (f x₀) * p x₀ ≤ signVal (f x) * p x := by
    obtain ⟨x₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun x => signVal (f x) * p x)
      Finset.univ_nonempty
    exact ⟨x₀, fun x => hmin x (Finset.mem_univ x)⟩
  obtain ⟨x₀, hx₀⟩ := hex_min
  set m_min : ℝ := signVal (f x₀) * p x₀
  have hm_pos : 0 < m_min := hppos x₀
  let w₀ : T → ℝ := fun S => Cslib.BitString.fourierCoeff p S.1 / m_min
  have hw₀_feas : ∀ x : BitString n, 1 ≤ ∑ S : T, A x S * w₀ S := by
    intro x
    have hexp : ∑ S : T, A x S * w₀ S = (signVal (f x) * p x) / m_min := by
      have hp_eq : p x =
        ∑ S : T, Cslib.BitString.fourierCoeff p S.1 * Cslib.BitString.chi ℝ S.1 x := by
        rw [← Cslib.BitString.sum_fourierCoeff_mul_chi p x]
        rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k)
          (fun S => by simp)
            (fun S => Cslib.BitString.fourierCoeff p S * Cslib.BitString.chi ℝ S x)]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
          rw [hpdeg S hS, zero_mul]).symm
      rw [hp_eq, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => by simp only [A, w₀]; ring
    rw [hexp, one_le_div hm_pos]
    exact hx₀ x
  have horth_full : ∀ v : T → ℝ, (∀ x : BitString n, ∑ S : T, A x S * v S = 0) → v = 0 := by
    intro v hv
    let c : Finset (Fin n) → ℝ := fun S => if hS : S.card ≤ k then v ⟨S, hS⟩ else 0
    have hsum0 (x : BitString n) : ∑ S : Finset (Fin n), c S * Cslib.BitString.chi ℝ S x = 0 := by
      have h1 : ∑ S : Finset (Fin n), c S * Cslib.BitString.chi ℝ S x =
          ∑ S : T, v S * Cslib.BitString.chi ℝ S.1 x := by
        calc ∑ S : Finset (Fin n), c S * Cslib.BitString.chi ℝ S x
            = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
                c S * Cslib.BitString.chi ℝ S x := by
              symm
              exact Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
                simp [c, not_le.mpr hS]
          _ = ∑ S : T, c S.1 * Cslib.BitString.chi ℝ S.1 x :=
              Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k)
                (p := fun S => S.card ≤ k) (fun S => by simp)
                (fun S => c S * Cslib.BitString.chi ℝ S x)
          _ = ∑ S : T, v S * Cslib.BitString.chi ℝ S.1 x :=
              Finset.sum_congr rfl fun S _ => by simp [c, S.2]
      rw [h1]
      have h2 := hv x
      have h3 : ∑ S : T, A x S * v S =
          signVal (f x) * ∑ S : T, v S * Cslib.BitString.chi ℝ S.1 x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by simp only [A]; ring
      rw [h3] at h2
      have hne : signVal (f x) ≠ 0 := by cases f x <;> norm_num
      exact (mul_eq_zero.mp h2).resolve_left hne
    funext S
    have hc := Cslib.BitString.fourierCoeff_sum_mul_chi c S.1
    have hfun : (fun x => ∑ U : Finset (Fin n), c U * Cslib.BitString.chi ℝ U x) = fun _ => 0 :=
      funext hsum0
    rw [hfun, Cslib.BitString.fourierCoeff_const] at hc
    simp only [c, S.2, ↓reduceDIte, ite_self] at hc
    exact hc.symm
  let tight (w : T → ℝ) : Finset (BitString n) :=
    Finset.univ.filter fun x => ∑ S : T, A x S * w S = 1
  let spanTight (w : T → ℝ) : Submodule ℝ (T → ℝ) :=
    Submodule.span ℝ (A '' (tight w : Set (BitString n)))
  have hvertex : ∀ (d : ℕ) (w : T → ℝ),
      (∀ x, 1 ≤ ∑ S : T, A x S * w S) →
      N - Module.finrank ℝ (spanTight w) ≤ d →
      ∃ w' : T → ℝ, (∀ x, 1 ≤ ∑ S : T, A x S * w' S) ∧ spanTight w' = ⊤ := by
    intro d
    induction d with
    | zero =>
      intro w hw hd
      refine ⟨w, hw, ?_⟩
      have hle : N ≤ Module.finrank ℝ (spanTight w) := by omega
      have htop : Module.finrank ℝ (T → ℝ) = N := Module.finrank_fintype_fun_eq_card ℝ
      exact Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le (spanTight w)) (htop.symm ▸ hle))
    | succ d ih =>
      intro w hw hd
      by_cases hfull : Module.finrank ℝ (spanTight w) = N
      · exact ih w hw (by omega)
      · have hlt : Module.finrank ℝ (spanTight w) < N :=
          lt_of_le_of_ne
            ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)) hfull
        let r := Module.finrank ℝ (spanTight w)
        let B : Module.Basis (Fin r) ℝ (spanTight w) := Module.finBasis ℝ (spanTight w)
        let L : (T → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
          { toFun := fun u j => ∑ S : T, (B j : T → ℝ) S * u S
            map_add' := fun u₁ u₂ => funext fun j => by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c u => funext fun j => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => by ring }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker L
          have hdom : Module.finrank ℝ (T → ℝ) = N := Module.finrank_fintype_fun_eq_card ℝ
          have hrng : Module.finrank ℝ (LinearMap.range L) ≤ r :=
            (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
          omega
        have hker_ne : LinearMap.ker L ≠ ⊥ := fun h => by
          rw [h, finrank_bot] at hker_pos; omega
        obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hv_orth : ∀ u ∈ spanTight w, ∑ S : T, u S * v S = 0 := by
          intro u hu
          have hrep : (⟨u, hu⟩ : spanTight w) = ∑ j : Fin r, (B.repr ⟨u, hu⟩ j) • B j :=
            (B.sum_repr ⟨u, hu⟩).symm
          have hu_eq (S : T) : u S = ∑ j : Fin r, (B.repr ⟨u, hu⟩ j) * (B j : T → ℝ) S := by
            have := congrArg (fun z : spanTight w => (z : T → ℝ) S) hrep
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] using this
          simp_rw [hu_eq, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hLj : ∑ S : T, (B j : T → ℝ) S * v S = 0 := congrFun (LinearMap.mem_ker.mp hvker) j
          have h1 : ∑ S : T, B.repr ⟨u, hu⟩ j * (B j : T → ℝ) S * v S =
              B.repr ⟨u, hu⟩ j * ∑ S : T, (B j : T → ℝ) S * v S := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
          rw [h1, hLj, mul_zero]
        have hex_ne : ∃ x₀ : BitString n, ∑ S : T, A x₀ S * v S ≠ 0 := by
          by_contra hall; push Not at hall
          exact hvne (horth_full v hall)
        obtain ⟨x_hit, hx_hit⟩ := hex_ne
        let v' : T → ℝ := if ∑ S : T, A x_hit S * v S < 0 then v else -v
        have hv'_orth : ∀ u ∈ spanTight w, ∑ S : T, u S * v' S = 0 := by
          intro u hu
          simp only [v']
          split_ifs
          · exact hv_orth u hu
          · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv_orth u hu, neg_zero]
        have hv'_neg : ∑ S : T, A x_hit S * v' S < 0 := by
          simp only [v']
          split_ifs with hlt0
          · exact hlt0
          · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
            have hgt : 0 < ∑ S : T, A x_hit S * v S := lt_of_le_of_ne (not_lt.mp hlt0) hx_hit.symm
            linarith
        let negSet : Finset (BitString n) := Finset.univ.filter fun x => ∑ S : T, A x S * v' S < 0
        have hneg_ne : negSet.Nonempty :=
          ⟨x_hit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'_neg⟩⟩
        let ratio (x : BitString n) : ℝ := (∑ S : T, A x S * w S - 1) / (-(∑ S : T, A x S * v' S))
        obtain ⟨x_star, hx_star_mem, hx_star_min⟩ := Finset.exists_min_image negSet ratio hneg_ne
        have hx_star_neg : ∑ S : T, A x_star S * v' S < 0 := (Finset.mem_filter.mp hx_star_mem).2
        have hratio_pos : 0 < ratio x_star := by
          have hnot_tight : x_star ∉ tight w := by
            intro ht
            have hmem : A x_star ∈ spanTight w := Submodule.subset_span ⟨x_star, ht, rfl⟩
            have h0 := hv'_orth _ hmem
            linarith
          simp only [tight, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_tight
          have hgt1 : 1 < ∑ S : T, A x_star S * w S :=
            lt_of_le_of_ne (hw x_star) (Ne.symm hnot_tight)
          exact div_pos (by linarith) (by linarith)
        set t_star : ℝ := ratio x_star
        let w₁ : T → ℝ := fun S => w S + t_star * v' S
        have hw₁_sum (x : BitString n) :
            ∑ S : T, A x S * w₁ S = (∑ S : T, A x S * w S) + t_star * (∑ S : T, A x S * v' S) := by
          simp only [w₁, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun S _ => by ring
        have hw₁_feas : ∀ x : BitString n, 1 ≤ ∑ S : T, A x S * w₁ S := by
          intro x
          rw [hw₁_sum]
          by_cases hx : ∑ S : T, A x S * v' S < 0
          · have hmem : x ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            have hle := hx_star_min x hmem
            have hden : 0 < -(∑ S : T, A x S * v' S) := by linarith
            have hmul := (le_div_iff₀ hden).mp hle
            linarith
          · push Not at hx
            have := hw x
            nlinarith
        have htight_sub : tight w ⊆ tight w₁ := by
          intro x hx
          have hx_eq : ∑ S : T, A x S * w S = 1 := (Finset.mem_filter.mp hx).2
          have hmem : A x ∈ spanTight w := Submodule.subset_span ⟨x, hx, rfl⟩
          have hv0 := hv'_orth _ hmem
          simp only [tight, Finset.mem_filter, Finset.mem_univ, true_and, hw₁_sum, hx_eq, hv0,
            mul_zero, add_zero]
        have hx_star_tight : x_star ∈ tight w₁ := by
          simp only [tight, Finset.mem_filter, Finset.mem_univ, true_and, hw₁_sum, t_star, ratio]
          have hden : ∑ S : T, A x_star S * v' S ≠ 0 := ne_of_lt hx_star_neg
          field_simp
          ring
        have hspan_le : spanTight w ≤ spanTight w₁ :=
          Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))
        have hspan_lt : spanTight w < spanTight w₁ := by
          refine lt_of_le_of_ne hspan_le fun heq => ?_
          have hmem : A x_star ∈ spanTight w :=
            heq ▸ Submodule.subset_span ⟨x_star, hx_star_tight, rfl⟩
          have h0 := hv'_orth _ hmem
          linarith
        have hrank_lt : Module.finrank ℝ (spanTight w) < Module.finrank ℝ (spanTight w₁) :=
          Submodule.finrank_lt_finrank_of_lt hspan_lt
        exact ih w₁ hw₁_feas (by omega)
  obtain ⟨w_v, hw_v_feas, hw_v_top⟩ := hvertex N w₀ hw₀_feas (Nat.sub_le N _)
  obtain ⟨t_sub, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℝ (A '' (tight w_v : Set (BitString n)))
  have ht_top : Submodule.span ℝ t_sub = ⊤ := ht_span.trans hw_v_top
  have hfin_t : t_sub.Finite := (Set.toFinite _).subset ht_sub
  let : Fintype t_sub := hfin_t.fintype
  let B_full : Module.Basis t_sub ℝ (T → ℝ) :=
    Module.Basis.mk ht_li (by simpa [Subtype.range_coe_subtype] using le_of_eq ht_top.symm)
  have hcard_t : Fintype.card t_sub = N := by
    have h1 := Module.finrank_eq_card_basis B_full
    have h2 : Module.finrank ℝ (T → ℝ) = N := Module.finrank_fintype_fun_eq_card ℝ
    omega
  let eRow : Fin N ≃ t_sub := (Fintype.equivFinOfCardEq hcard_t).symm
  let eCol : T ≃ Fin N := Fintype.equivFin T
  have hrow_ex (i : Fin N) : ∃ x ∈ tight w_v, A x = (eRow i : T → ℝ) := ht_sub (eRow i).2
  choose rows hrows_tight hrows_eq using hrow_ex
  let MInt : Matrix (Fin N) (Fin N) ℤ := fun i j => AInt (rows i) (eCol.symm j)
  let MReal : Matrix (Fin N) (Fin N) ℝ := MInt.map (Int.cast : ℤ → ℝ)
  have hMReal_entry (i j : Fin N) : MReal i j = A (rows i) (eCol.symm j) :=
    hAcast (rows i) (eCol.symm j)
  have hM_li : LinearIndependent ℝ (fun i : Fin N => MReal i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∑ i : Fin N, g i • (eRow i : T → ℝ) = 0 := by
      funext S
      have hj := congrFun hg (eCol S)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hj
      rw [hMReal_entry, Equiv.symm_apply_apply, hrows_eq]
    have hli_e : LinearIndependent ℝ (fun i : Fin N => (eRow i : T → ℝ)) :=
      ht_li.comp eRow eRow.injective
    exact Fintype.linearIndependent_iff.mp hli_e g hsum
  have hdet_real_ne : MReal.det ≠ 0 := by
    have hinj : Function.Injective MReal.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have h0 : MReal.transpose.mulVec u = 0 := LinearMap.mem_ker.mp hu
      have hlin : ∑ i : Fin N, u i • MReal i = 0 := by
        funext j
        have hj := congrFun h0 j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine (Finset.sum_congr rfl fun i _ => mul_comm (u i) (MReal i j)).trans hj
      funext i
      exact Fintype.linearIndependent_iff.mp hM_li u hlin i
    have hbij : Function.Bijective MReal.transpose.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Bmat : Matrix (Fin N) (Fin N) ℝ :=
      LinearMap.toMatrix' (LinearEquiv.ofBijective _ hbij).symm.toLinearMap
    have hmul : Bmat * MReal.transpose = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun u => funext fun j => ?_
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Bmat, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact congrFun ((LinearEquiv.ofBijective _ hbij).symm_apply_apply u) j
    have hdet1 : Bmat.det * MReal.transpose.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [Matrix.det_transpose] at hdet1
    exact right_ne_zero_of_mul_eq_one hdet1
  let D : ℤ := MInt.det
  have hD_cast : (D : ℝ) = MReal.det :=
    (Int.castRingHom ℝ).map_det MInt
  have hD_ne : D ≠ 0 := by
    intro h0; apply hdet_real_ne; rw [← hD_cast, h0, Int.cast_zero]
  let cInt : Fin N → ℤ := MInt.cramer (fun _ => 1)
  have hc_eq (j : Fin N) : (cInt j : ℝ) = (D : ℝ) * w_v (eCol.symm j) := by
    have h1 : MInt.mulVec cInt = D • (fun _ => (1 : ℤ)) := Matrix.mulVec_cramer MInt (fun _ => 1)
    have h1R : MReal.mulVec (fun j => (cInt j : ℝ)) = (D : ℝ) • (fun _ => (1 : ℝ)) := by
      funext i
      have hi := congrFun h1 i
      have hcast := congrArg (Int.cast : ℤ → ℝ) hi
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Int.cast_one] at hcast ⊢
      simpa only [MReal, Matrix.map_apply] using hcast
    have h2R : MReal.mulVec (fun j => w_v (eCol.symm j)) = fun _ => (1 : ℝ) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, hMReal_entry]
      rw [Equiv.sum_comp eCol.symm (fun S => A (rows i) S * w_v S)]
      exact (Finset.mem_filter.mp (hrows_tight i)).2
    have h3R : MReal.mulVec (fun j => (cInt j : ℝ)) =
      MReal.mulVec ((D : ℝ) • fun j => w_v (eCol.symm j)) := by
      rw [h1R, Matrix.mulVec_smul, h2R]
    have h4 := congrArg MReal.adjugate.mulVec h3R
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h4
    have h5 := congrFun h4 j
    simp only [Pi.smul_apply, smul_eq_mul] at h5
    exact mul_left_cancel₀ hdet_real_ne h5
  let sgnD : ℤ := if 0 < D then 1 else -1
  let wInt : T → ℤ := fun S => sgnD * cInt (eCol S)
  refine ⟨wInt, fun S => ?_, fun x => ?_⟩
  · have habs_sgn : (sgnD).natAbs = 1 := by simp only [sgnD]; split_ifs <;> rfl
    have habs_mul : (wInt S).natAbs = (cInt (eCol S)).natAbs := by
      simp only [wInt, Int.natAbs_mul, habs_sgn, one_mul]
    rw [habs_mul]
    have hdet_bd : |cInt (eCol S)| ≤ (N.factorial : ℤ) := by
      simp only [cInt, Matrix.cramer_apply, Matrix.det_apply']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ σ : Equiv.Perm (Fin N),
              |Equiv.Perm.sign σ • ∏ i : Fin N, MInt.updateCol (eCol S) (fun _ => 1) (σ i) i|
          ≤ ∑ _σ : Equiv.Perm (Fin N), (1 : ℤ) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hprod_le : |∏ i : Fin N, MInt.updateCol (eCol S) (fun _ => 1) (σ i) i| ≤ 1 := by
              rw [Finset.abs_prod]
              refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
              by_cases hi : i = eCol S
              · subst hi; simp [Matrix.updateCol_self]
              · rw [Matrix.updateCol_ne hi]
                simp only [MInt, AInt, abs_mul]
                have h1 : |signValInt (f (rows (σ i)))| = 1 := by
                  cases f (rows (σ i)) <;> simp [signValInt]
                have h2 : |Cslib.BitString.chi ℤ (eCol.symm i).1 (rows (σ i))| = 1 := by
                  have h2R : |(Cslib.BitString.chi ℤ (eCol.symm i).1 (rows (σ i)) : ℝ)| = 1 := by
                    rw [chi_int_cast, Cslib.BitString.abs_chi]
                  exact_mod_cast h2R
                rw [h1, h2, mul_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
            · simpa [h] using hprod_le
            · simpa [h] using hprod_le
        _ = (Fintype.card (Equiv.Perm (Fin N)) : ℤ) := by simp
        _ = (N.factorial : ℤ) := by simp [Fintype.card_perm]
    exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hdet_bd)
  · have hR : (1 : ℝ) ≤
      ((signValInt (f x) * ∑ S : T, wInt S * Cslib.BitString.chi ℤ S.1 x : ℤ) : ℝ) := by
      have hsgnD : (sgnD : ℝ) * (D : ℝ) = |(D : ℝ)| := by
        simp only [sgnD]
        split_ifs with hpos
        · have hposR : (0 : ℝ) < D := by exact_mod_cast hpos
          rw [Int.cast_one, one_mul, abs_of_pos hposR]
        · have hnegR : (D : ℝ) < 0 := lt_of_le_of_ne (by exact_mod_cast not_lt.mp hpos)
            (by exact_mod_cast hD_ne)
          rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg hnegR]
      have h1 : ((signValInt (f x) * ∑ S : T, wInt S * Cslib.BitString.chi ℤ S.1 x : ℤ) : ℝ) =
          |(D : ℝ)| * ∑ S : T, A x S * w_v S := by
        push_cast [wInt]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hcS := hc_eq (eCol S)
        rw [Equiv.symm_apply_apply] at hcS
        rw [hcS, signValInt_cast, chi_int_cast]
        simp only [A]
        rw [← hsgnD]
        ring
      rw [h1]
      have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by
        have hD1 : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
        exact_mod_cast hD1
      have hfeas := hw_v_feas x
      nlinarith
    exact_mod_cast hR

end CslibFrontier.BooleanAnalysis
