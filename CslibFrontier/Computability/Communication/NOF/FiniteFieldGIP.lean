module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Piecewise
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Generalized Inner Product and Cylinder-Intersection Dispersers

This module establishes the `(k - 1)`-step complex cube inequality for number-on-the-forehead
(NOF) cylinder intersections and applies it to the `k`-party generalized inner product
`GIP(x) = ∑ j, ∏ i, x i j` over an arbitrary finite field `F` of cardinality `q`.

## Main definitions

- `CslibFrontier.Communication.NOF.conjIfOdd`: conjugation parity operator used to track complex
  conjugates across alternating cube corners.
- `CslibFrontier.Communication.NOF.gipField`: the `k`-party generalized inner product
  `(Fin k → Fin r → F) → F` over a commutative ring `F`.

## Main results

- `CslibFrontier.Communication.NOF.pow_norm_expect_mul_prod_le`: the `(k - 1)`-step complex
  Babai–Nisan–Szegedy / Chung cube inequality with exponent `2 ^ (k - 1)`.
- `CslibFrontier.Communication.NOF.gipField_cylinderIntersection_mass_le`: unnormalized
  uniformity bound `μ(S ∩ gipField⁻¹(v)) ≤ μ(S) / q + (k / q) ^ 4` for any cylinder
  intersection `S ⊆ (F ^ r) ^ k` when `r ≥ 2 ^ (k + 1)`.
- `CslibFrontier.Communication.NOF.gipField_disperser`: conditional cylinder-intersection
  disperser bound `Pr_{x ∈ S}[gipField x = v] ≤ 1 / q + q * (k / q) ^ 4` whenever
  `|S| ≥ q ^ (r * k - 1)` and `r ≥ 2 ^ (k + 1)`.
-/

public section

namespace CslibFrontier.Communication.NOF

open Cslib.Communication Finset Function
open scoped BigOperators

section ComplexCube

/-- Conjugation parity operator: identity on even counts and complex conjugation on odd counts. -/
def conjIfOdd (n : ℕ) (z : ℂ) : ℂ :=
  if Even n then z else star z

private theorem conjIfOdd_zero (z : ℂ) : conjIfOdd 0 z = z := by
  simp [conjIfOdd]

private theorem conjIfOdd_mul (n : ℕ) (u v : ℂ) :
    conjIfOdd n (u * v) = conjIfOdd n u * conjIfOdd n v := by
  unfold conjIfOdd
  split_ifs <;> simp

private theorem conjIfOdd_star (n : ℕ) (z : ℂ) :
    conjIfOdd n (star z) = conjIfOdd (n + 1) z := by
  unfold conjIfOdd
  by_cases hn : Even n
  · have hodd : ¬ Even (n + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hn
    simp [hn, hodd]
  · have heven : Even (n + 1) := by
      rw [Nat.even_add_one]
      exact hn
    simp [hn, heven]

private theorem piecewise_update_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i) (c d : X j) :
    S.piecewise (update b j d) (update a j c) = update (S.piecewise b a) j c := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hi : i ∈ S <;> simp [hi, hij]

private theorem piecewise_insert_update_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i) (c d : X j) :
    (insert j S).piecewise (update b j d) (update a j c) = update (S.piecewise b a) j d := by
  rw [piecewise_insert, piecewise_update_update hj, update_idem, update_self]

private theorem norm_expect_le {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖𝔼 x ∈ s, f x‖ ≤ 𝔼 x ∈ s, ‖f x‖ := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s f) (Nat.cast_nonneg _)

private theorem norm_expect_mul_sq_le {α : Type*} (s : Finset α) (u v : α → ℂ) :
    ‖𝔼 x ∈ s, u x * v x‖ ^ 2 ≤ (𝔼 x ∈ s, ‖u x‖ ^ 2) * (𝔼 x ∈ s, ‖v x‖ ^ 2) := by
  have h1 : ‖𝔼 x ∈ s, u x * v x‖ ≤ 𝔼 x ∈ s, ‖u x‖ * ‖v x‖ := by
    refine (norm_expect_le s (fun x => u x * v x)).trans_eq ?_
    exact Finset.expect_congr rfl fun x _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (expect_mul_sq_le_sq_mul_sq s _ _)

private theorem norm_expect_sq_eq_complex {α : Type*} (s : Finset α) (f : α → ℂ) :
    ((‖𝔼 x ∈ s, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x ∈ s, 𝔼 y ∈ s, f x * star (f y) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
    starRingEnd_apply]
  have hstar : star (𝔼 x ∈ s, f x) = 𝔼 y ∈ s, star (f y) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← starRingEnd_apply,
      map_div₀, map_sum, map_natCast]
    rfl
  rw [hstar, Finset.expect_mul_expect]

/-- The `(k - 1)`-step complex Babai–Nisan–Szegedy / Chung cube inequality: for a distinguished
player `i₀ ∉ T`, `#T` applications of Cauchy–Schwarz followed by a final triangle inequality on
player `i₀` yield exponent `2 ^ #T`. -/
theorem pow_norm_expect_mul_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (i₀ : ι) (T : Finset ι) (hi₀ : i₀ ∉ T)
    (F : (∀ i, X i) → ℂ) (g : ι → (∀ i, X i) → ℂ)
    (hg : ∀ i ∈ insert i₀ T, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i ∈ insert i₀ T, ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, F x * g i₀ x * ∏ i ∈ T, g i x‖ ^ (2 ^ T.card) ≤
      𝔼 a, 𝔼 b, ‖𝔼 e : X i₀,
        ∏ S ∈ T.powerset, conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖ := by
  induction T using Finset.induction_on generalizing F g with
  | empty =>
      simp only [card_empty, pow_zero, pow_one, prod_empty, mul_one, powerset_empty,
        prod_singleton, conjIfOdd_zero, piecewise_empty, Fintype.expect_const]
      have hres : 𝔼 x, F x * g i₀ x = 𝔼 x, g i₀ x * 𝔼 e : X i₀, F (update x i₀ e) := by
        rw [← Fintype.expect_expect_update_pi _ i₀]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun e _ => ?_
        rw [hg i₀ (mem_insert_self _ _) x e, mul_comm]
      rw [hres]
      refine (norm_expect_le Finset.univ _).trans (Finset.expect_le_expect fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 i₀ (mem_insert_self _ _) x)
  | @insert j T hj ih =>
      have hjne : j ≠ i₀ := fun h => hi₀ (h ▸ mem_insert_self j T)
      have hi₀T : i₀ ∉ T := fun h => hi₀ (mem_insert_of_mem h)
      rw [card_insert_of_notMem hj, pow_succ', pow_mul]
      let H (x : ∀ i, X i) (c : X j) : ℂ :=
        F (update x j c) * g i₀ (update x j c) * ∏ i ∈ T, g i (update x j c)
      have hres : 𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x =
          𝔼 x, g j x * 𝔼 c : X j, H x c := by
        rw [← Fintype.expect_expect_update_pi _ j]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun c _ => ?_
        rw [prod_insert hj, hg j (mem_insert_of_mem (mem_insert_self j T)) x c]
        dsimp only [H]
        ring
      have hcs : ‖𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x‖ ^ 2 ≤
          𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 := by
        rw [hres]
        refine (norm_expect_mul_sq_le Finset.univ (fun x => g j x)
          (fun x => 𝔼 c : X j, H x c)).trans ?_
        refine mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) ?_
        refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
        exact pow_le_one₀ (norm_nonneg _)
          (hg1 j (mem_insert_of_mem (mem_insert_self j T)) x)
      have hexp : 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 ≤
          𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
            (g i₀ (update x j c) * star (g i₀ (update x j d))) *
            ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ := by
        have hcast : ((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) =
            𝔼 c : X j, 𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d))) := by
          have h1 : ((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) =
              𝔼 x, ((‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
              Complex.ofReal_natCast]
          rw [h1]
          calc 𝔼 x, ((‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ)
              = 𝔼 x, 𝔼 c : X j, 𝔼 d : X j, H x c * star (H x d) :=
                Finset.expect_congr rfl fun x _ => norm_expect_sq_eq_complex Finset.univ (H x)
            _ = 𝔼 c : X j, 𝔼 x, 𝔼 d : X j, H x c * star (H x d) := Finset.expect_comm _ _ _
            _ = 𝔼 c : X j, 𝔼 d : X j, 𝔼 x, H x c * star (H x d) :=
                Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _
            _ = _ := by
                refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
                refine Finset.expect_congr rfl fun x _ => ?_
                dsimp only [H]
                rw [star_mul, star_mul, star_prod, prod_mul_distrib]
                ring
        have hnonneg : 0 ≤ 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 :=
          Finset.expect_nonneg fun _ _ => sq_nonneg _
        calc 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2
            = ‖((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
          _ = ‖𝔼 c : X j, 𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
                (g i₀ (update x j c) * star (g i₀ (update x j d))) *
                ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ := by
              rw [hcast]
          _ ≤ 𝔼 c : X j, ‖𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
                (g i₀ (update x j c) * star (g i₀ (update x j d))) *
                ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ :=
              norm_expect_le Finset.univ _
          _ ≤ _ := Finset.expect_le_expect fun c _ => norm_expect_le Finset.univ _
      have hih (c d : X j) :
          ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
            (g i₀ (update x j c) * star (g i₀ (update x j d))) *
            ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ ^ (2 ^ T.card) ≤
          𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
            conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
              star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ := by
        refine ih hi₀T (fun x => F (update x j c) * star (F (update x j d)))
          (fun i x => g i (update x j c) * star (g i (update x j d))) ?_ ?_
        · intro i hi x e
          have hi' : i ∈ insert i₀ (insert j T) := by
            rcases mem_insert.mp hi with rfl | hT
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem hT)
          by_cases hij : i = j
          · subst hij; simp only [update_idem]
          · rw [update_comm hij e c x, update_comm hij e d x, hg i hi', hg i hi']
        · intro i hi x
          have hi' : i ∈ insert i₀ (insert j T) := by
            rcases mem_insert.mp hi with rfl | hT
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem hT)
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hg1 i hi' _) (hg1 i hi' _) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
      have hcube :
          𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
            conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
              star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ =
          𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
            conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖ := by
        symm
        calc 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖
            = 𝔼 a, 𝔼 c : X j, 𝔼 b, 𝔼 d : X j, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card
                  (F (update (S.piecewise (update b j d) (update a j c)) i₀ e))‖ := by
              rw [← Fintype.expect_expect_update_pi _ j]
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun c _ => ?_
              exact (Fintype.expect_expect_update_pi _ j).symm
          _ = 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card
                  (F (update (S.piecewise (update b j d) (update a j c)) i₀ e))‖ := by
              rw [Finset.expect_comm]
              refine Finset.expect_congr rfl fun c _ => ?_
              rw [Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _,
                Finset.expect_comm]
          _ = _ := by
              refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
              congr 1
              refine Finset.expect_congr rfl fun e _ => ?_
              rw [prod_powerset_insert hj, ← prod_mul_distrib]
              refine prod_congr rfl fun S hS => ?_
              have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
              rw [piecewise_update_update hjS, piecewise_insert_update_update hjS,
                card_insert_of_notMem hjS, conjIfOdd_mul, conjIfOdd_star,
                update_comm hjne c e, update_comm hjne d e]
      calc (‖𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x‖ ^ 2) ^ (2 ^ T.card)
          ≤ (𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖) ^ (2 ^ T.card) :=
            pow_le_pow_left₀ (sq_nonneg _) (hcs.trans hexp) _
        _ ≤ 𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ ^ (2 ^ T.card) := by
            refine (pow_two_pow_expect_le_expect_pow_two_pow _ _ _).trans ?_
            exact Finset.expect_le_expect fun c _ =>
              pow_two_pow_expect_le_expect_pow_two_pow _ _ _
        _ ≤ 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
              conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
                star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ :=
            Finset.expect_le_expect fun c _ => Finset.expect_le_expect fun d _ => hih c d
        _ = _ := hcube

end ComplexCube

/-- The `k`-party generalized inner product `∑ j : Fin r, ∏ i : Fin k, x i j` over a commutative
ring `F`. -/
def gipField {F : Type*} [CommRing F] {k r : ℕ} (x : Fin k → Fin r → F) : F :=
  ∑ j : Fin r, ∏ i : Fin k, x i j

section Disperser

private theorem ringChar_pos_of_finite_field (F : Type*) [Field F] [Finite F] :
    0 < ringChar F := by
  by_contra h0
  have hzero : ringChar F = 0 := by omega
  let : CharP F 0 := hzero ▸ ringChar.charP F
  let : CharZero F := CharP.charP_to_charZero F
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  exact not_finite F

private theorem exists_primitive_addChar (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive := by
  let p := ringChar F
  have hp_pos : 0 < p := ringChar_pos_of_finite_field F
  let : NeZero p := ⟨hp_pos.ne'⟩
  let : CharP F p := ringChar.charP F
  let hp_fact : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp_pos.ne'
  exact ⟨AddChar.traceChar F hζ, AddChar.isPrimitive_traceChar hζ⟩

private theorem gipField_cube_alternating_sum {F : Type*} [Field F] {k r : ℕ} (i₀ : Fin k)
    (a b : Fin k → Fin r → F) (e : Fin r → F) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset,
      (-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e) =
    ∑ j : Fin r, (∏ i ∈ Finset.univ.erase i₀, (a i j - b i j)) * e j := by
  set T := Finset.univ.erase i₀
  have hterm (S : Finset (Fin k)) (_ : S ∈ T.powerset) :
      (-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e) =
      ∑ j : Fin r, ((-1 : F) ^ S.card * ∏ i ∈ T, (S.piecewise b a) i j) * e j := by
    rw [gipField, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hprod : ∏ i : Fin k, update (S.piecewise b a) i₀ e i j =
        (∏ i ∈ T, (S.piecewise b a) i j) * e j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i₀), update_self, mul_comm]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [update_of_ne (mem_erase.mp hi).1]
    rw [hprod, mul_assoc]
  rw [sum_congr rfl hterm, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsub : ∏ i ∈ T, (a i j - b i j) = ∏ i ∈ T, ((-b i j) + a i j) :=
    prod_congr rfl fun i _ => by ring
  rw [hsub, Finset.prod_add]
  refine sum_congr rfl fun S hS => ?_
  have hST : S ⊆ T := mem_powerset.mp hS
  rw [Finset.prod_neg]
  have hsplit : ∏ i ∈ T, (S.piecewise b a) i j =
      (∏ i ∈ S, b i j) * ∏ i ∈ T \ S, a i j := by
    rw [← Finset.prod_sdiff hST, mul_comm]
    refine congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [Finset.piecewise, hi])
      (prod_congr rfl fun i hi => by
        have hni : i ∉ S := (mem_sdiff.mp hi).2
        simp [Finset.piecewise, hni])
  rw [hsplit]
  ring

private theorem addChar_star_eq_neg {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
    star (ψ x) = ψ (-x) := by
  have hchar : 0 < ringChar F := ringChar_pos_of_finite_field F
  rw [← starRingEnd_apply, AddChar.starComp_apply hchar, AddChar.inv_apply]

private theorem gipField_char_expect_pow_le {F : Type*} [Field F] [Fintype F] {k r : ℕ} (hk : 0 < k)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) {a₀ : F} (ha₀ : a₀ ≠ 0)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → F) i → Bool) :
    ‖𝔼 x : Fin k → Fin r → F,
        ψ (a₀ * gipField x) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)‖ ^ (2 ^ (k - 1)) ≤
      (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ (k - 1)) ^ r := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let T : Finset (Fin k) := Finset.univ.erase i₀
  have hi₀ : i₀ ∉ T := notMem_erase i₀ Finset.univ
  have hcardT : T.card = k - 1 := by simp [T]
  let g (i : Fin k) (x : Fin k → Fin r → F) : ℂ :=
    if φ i (NOF.view i x) = true then 1 else 0
  have hind (x : Fin k → Fin r → F) :
      (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) =
        g i₀ x * ∏ i ∈ T, g i x := by
    dsimp only [T]
    rw [Finset.mul_prod_erase Finset.univ (fun i => g i x) (mem_univ i₀)]
    by_cases hx : x ∈ NOF.cylinderIntersection φ
    · rw [ite_eq_left hx, prod_eq_one fun i _ => ite_eq_left (NOF.mem_cylinderIntersection.mp hx i)]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := not_forall.mp (NOF.mem_cylinderIntersection.not.mp hx)
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have hLHS : 𝔼 x : Fin k → Fin r → F,
        ψ (a₀ * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) =
      𝔼 x : Fin k → Fin r → F, ψ (a₀ * gipField x) * g i₀ x * ∏ i ∈ T, g i x := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [hind x, mul_assoc]
  rw [hLHS, ← hcardT]
  have hcube := pow_norm_expect_mul_prod_le i₀ T hi₀
    (fun x => ψ (a₀ * gipField x)) g
    (fun i _ x e => by simp [g, NOF.view_update_self])
    (fun i _ x => by dsimp only [g]; split_ifs <;> simp)
  refine hcube.trans ?_
  have hinner (a b : Fin k → Fin r → F) :
      ‖𝔼 e : Fin r → F, ∏ S ∈ T.powerset,
          conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e)))‖ =
      ∏ j : Fin r, if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0 := by
    have hprod (e : Fin r → F) :
        ∏ S ∈ T.powerset, conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e))) =
        ∏ j : Fin r, ψ (a₀ * ((∏ i ∈ T, (a i j - b i j)) * e j)) := by
      have hconj (S : Finset (Fin k)) :
          conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e))) =
          ψ (a₀ * ((-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e))) := by
        unfold conjIfOdd
        by_cases hev : Even S.card
        · simp [hev, hev.neg_one_pow]
        · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd.neg_one_pow, addChar_star_eq_neg]
      have hsum_prod : ∀ {α : Type} (s : Finset α) (f : α → F),
          ψ (∑ x ∈ s, f x) = ∏ x ∈ s, ψ (f x) := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
      rw [prod_congr rfl fun S _ => hconj S, ← hsum_prod T.powerset, ← Finset.mul_sum,
        gipField_cube_alternating_sum i₀ a b e, Finset.mul_sum, hsum_prod Finset.univ]
    rw [Finset.expect_congr rfl fun e _ => hprod e,
      ← Fintype.prod_expect (fun j u => ψ (a₀ * ((∏ i ∈ T, (a i j - b i j)) * u))),
      norm_prod]
    refine prod_congr rfl fun j _ => ?_
    set c : F := ∏ i ∈ T, (a i j - b i j)
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ u : F, ψ (a₀ * (c * u)) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
      have hcomm : ∑ u : F, ψ (a₀ * (c * u)) = ∑ u : F, ψ (u * (a₀ * c)) :=
        sum_congr rfl fun u _ => by ring_nf
      rw [hcomm, AddChar.sum_mulShift (a₀ * c) hψ]
      simp [mul_eq_zero, ha₀]
    rw [hsum]
    by_cases hc : c = 0
    · simp [hc]
    · simp [hc]
  simp only [hinner]
  have hshift :
      𝔼 a : Fin k → Fin r → F, 𝔼 b : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0) =
      𝔼 d : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) := by
    rw [Finset.expect_comm]
    have heq (b : Fin k → Fin r → F) :
        𝔼 a : Fin k → Fin r → F,
          ∏ j : Fin r, (if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0) =
        𝔼 d : Fin k → Fin r → F,
          ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) := by
      exact Fintype.expect_equiv (Equiv.subRight b) _ _ fun _ => rfl
    rw [Finset.expect_congr rfl fun b _ => heq b, Fintype.expect_const]
  rw [hshift]
  have hfactor :
      𝔼 d : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) =
      (𝔼 v : Fin k → F, if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) ^ r := by
    rw [Fintype.expect_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin r) => F)
      (fun d : Fin k → Fin r → F => ∏ j : Fin r, if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0)
      (fun d' : Fin r → Fin k → F => ∏ j : Fin r, if (∏ i ∈ T, d' j i) = 0 then (1 : ℝ) else 0)
      (fun _ => rfl),
      ← Fintype.prod_expect (fun (_ : Fin r) (v : Fin k → F) =>
        if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0),
      prod_const, card_univ, Fintype.card_fin]
  rw [hfactor]
  have hone :
      𝔼 v : Fin k → F, (if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) =
        1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ T.card := by
    have hcomp (v : Fin k → F) :
        (if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) =
        1 - ∏ i : Fin k, (if i ∈ T then (if v i ≠ 0 then (1 : ℝ) else 0) else 1) := by
      by_cases hz : ∏ i ∈ T, v i = 0
      · rw [ite_eq_left hz]
        obtain ⟨i, hiT, hvi⟩ := Finset.prod_eq_zero_iff.mp hz
        have hp0 : ∏ i' : Fin k, (if i' ∈ T then (if v i' ≠ 0 then (1 : ℝ) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [hiT, hvi])
        rw [hp0, sub_zero]
      · rw [ite_eq_right hz]
        have hnz : ∀ i ∈ T, v i ≠ 0 := fun i hi => fun h0 =>
          hz (Finset.prod_eq_zero hi h0)
        have hp1 : ∏ i : Fin k, (if i ∈ T then (if v i ≠ 0 then (1 : ℝ) else 0) else 1) = 1 :=
          prod_eq_one fun i _ => by
            by_cases hi : i ∈ T
            · simp [hi, hnz i hi]
            · simp [hi]
        rw [hp1, sub_self]
    rw [Finset.expect_congr rfl fun v _ => hcomp v, Finset.expect_sub_distrib,
      Fintype.expect_const, ← Fintype.prod_expect
        (fun i (u : F) => if i ∈ T then (if u ≠ 0 then (1 : ℝ) else 0) else 1)]
    congr 1
    have hcoord (i : Fin k) :
        (𝔼 u : F, if i ∈ T then (if u ≠ 0 then (1 : ℝ) else 0) else 1) =
        if i ∈ T then 1 - (Fintype.card F : ℝ)⁻¹ else 1 := by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        have hnz (u : F) : (if u ≠ 0 then (1 : ℝ) else 0) = 1 - (if u = 0 then 1 else 0) := by
          by_cases hu : u = 0 <;> simp [hu]
        rw [Finset.expect_congr rfl fun u _ => hnz u, Finset.expect_sub_distrib,
          Fintype.expect_const, Fintype.expect_eq_sum_div_card]
        simp [div_eq_mul_inv]
      · simp [hi]
    rw [prod_congr rfl fun i _ => hcoord i, ← prod_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, prod_const]
  rw [hone]

/-- Unnormalized cylinder-intersection uniformity bound for `gipField`: for any finite field `F`
of cardinality `q`, any `k > 0`, `r ≥ 2 ^ (k + 1)`, any cylinder intersection `S ⊆ (F^r)^k`,
and any `v : F`, `μ(S ∩ gipField⁻¹(v)) ≤ μ(S) / q + (k / q) ^ 4`. -/
theorem gipField_cylinderIntersection_mass_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r : ℕ} (hk : 0 < k) (hr : 2 ^ (k + 1) ≤ r)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → F) i → Bool) (v : F) :
    (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) ≤
      (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (Fintype.card F : ℝ) +
      ((k : ℝ) / (Fintype.card F : ℝ)) ^ 4 := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hkq : (1 : ℝ) ≤ (k : ℝ) / (q : ℝ)
  · have hle1 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun _ _ => by split_ifs <;> norm_num
    have hpow : (1 : ℝ) ≤ ((k : ℝ) / (q : ℝ)) ^ 4 := one_le_pow₀ hkq
    have hnonneg : 0 ≤ (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) :=
      div_nonneg (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num) hq_pos.le
    linarith
  push Not at hkq
  obtain ⟨ψ, hψ⟩ := exists_primitive_addChar F
  have hfour (x : Fin k → Fin r → F) :
      (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) +
      (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (ψ (a * gipField x) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)) := by
    have hind : (if gipField x = v then (1 : ℂ) else 0) =
        (q : ℂ)⁻¹ * ∑ a : F, ψ (a * (gipField x - v)) := by
      have hsum := AddChar.sum_mulShift (gipField x - v) hψ
      rw [hsum]
      by_cases hgv : gipField x = v
      · simp only [hgv, ↓reduceIte, sub_self]
        change (1 : ℂ) = (q : ℂ)⁻¹ * (q : ℂ)
        exact (inv_mul_cancel₀ hq_ne).symm
      · have hne : gipField x - v ≠ 0 := sub_ne_zero.mpr hgv
        simp [hgv, hne]
    have hsplit : (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
        (if gipField x = v then (1 : ℂ) else 0) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) := by
      by_cases h1 : x ∈ NOF.cylinderIntersection φ <;> by_cases h2 : gipField x = v <;>
        simp [h1, h2]
    let ind : ℂ := if x ∈ NOF.cylinderIntersection φ then 1 else 0
    change (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ind + (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (ψ (a * gipField x) * ind)
    calc (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0)
        = ((q : ℂ)⁻¹ * ∑ a : F, ψ (a * (gipField x - v))) * ind := by rw [hsplit, hind]
      _ = ((q : ℂ)⁻¹ * (1 + ∑ a ∈ Finset.univ.erase (0 : F),
            ψ (-(a * v)) * ψ (a * gipField x))) * ind := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : F)), zero_mul,
            AddChar.map_zero_eq_one]
          congr 3
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
      _ = (q : ℂ)⁻¹ * ind + (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
            ψ (-(a * v)) * (ψ (a * gipField x) * ind) := by
          rw [mul_add, add_mul, mul_one, mul_assoc, Finset.sum_mul]
          congr 2
          refine sum_congr rfl fun a _ => by ring
  have hchar_bound (a : F) (ha : a ≠ 0) :
      ‖𝔼 x : Fin k → Fin r → F,
        ψ (a * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)‖ ≤
      ((k : ℝ) / (q : ℝ)) ^ 4 := by
    have hbase := gipField_char_expect_pow_le hk ψ hψ ha φ
    have hbern : 1 - (1 - (q : ℝ)⁻¹) ^ (k - 1) ≤ (k : ℝ) / (q : ℝ) := by
      have h1 : 1 - ((k - 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ≤ (1 - (q : ℝ)⁻¹) ^ (k - 1) := by
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos (α := F)
        have hinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqge1
        have hneg : (-2 : ℝ) ≤ -(q : ℝ)⁻¹ := by linarith
        simpa [sub_eq_add_neg, neg_mul] using one_add_mul_le_pow hneg (k - 1)
      have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hstep : ((k - 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ≤ (k : ℝ) / (q : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hksub (by positivity)
      linarith
    have hnonneg : 0 ≤ 1 - (1 - (q : ℝ)⁻¹) ^ (k - 1) := by
      have hle1 : 1 - (q : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hq_pos]
      have h0 : 0 ≤ 1 - (q : ℝ)⁻¹ := by
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos (α := F)
        linarith [inv_le_one_of_one_le₀ hqge1]
      linarith [pow_le_one₀ h0 hle1 (n := k - 1)]
    have hexp_le : 4 * 2 ^ (k - 1) ≤ r := by
      have hpow : 4 * 2 ^ (k - 1) = 2 ^ (k + 1) := by
        have hk1 : k + 1 = (k - 1) + 2 := by omega
        rw [hk1, pow_add]; ring
      omega
    have hpow_le : (1 - (1 - (q : ℝ)⁻¹) ^ (k - 1)) ^ r ≤
        (((k : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ (k - 1)) := by
      calc (1 - (1 - (q : ℝ)⁻¹) ^ (k - 1)) ^ r
          ≤ ((k : ℝ) / (q : ℝ)) ^ r := pow_le_pow_left₀ hnonneg hbern r
        _ ≤ ((k : ℝ) / (q : ℝ)) ^ (4 * 2 ^ (k - 1)) :=
            pow_le_pow_of_le_one (by positivity) hkq.le hexp_le
        _ = (((k : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ (k - 1)) := by rw [pow_mul]
    have hle := hbase.trans hpow_le
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by positivity : 2 ^ (k - 1) ≠ 0)
    linarith
  have hnorm_psi (z : F) : ‖ψ z‖ = 1 := by
    have h1 : ‖ψ z‖ ^ 2 = 1 := by
      have hc : ((‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, starRingEnd_apply,
          addChar_star_eq_neg, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      exact_mod_cast hc
    nlinarith [norm_nonneg (ψ z)]
  have hre : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (q : ℂ)⁻¹ * ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ) +
      (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (𝔼 x : Fin k → Fin r → F,
          ψ (a * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)) := by
    have hcast1 : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ) =
        𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0 := by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
      congr 1
      refine sum_congr rfl fun x _ => by split_ifs <;> simp
    have hcast2 : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ) =
        𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0 := by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
      congr 1
      refine sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hcast1, hcast2, Finset.expect_congr rfl fun x _ => hfour x, Finset.expect_add_distrib,
      ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_sum_comm]
    congr 2
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_expect]
  have hLHS_nonneg : 0 ≤ 𝔼 x : Fin k → Fin r → F,
      if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hS_nonneg : 0 ≤ 𝔼 x : Fin k → Fin r → F,
      if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0)
      = ‖((𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hLHS_nonneg]
    _ ≤ ‖(q : ℂ)⁻¹ * ((𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ)‖ +
        ‖(q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
          ψ (-(a * v)) * (𝔼 x : Fin k → Fin r → F,
            ψ (a * gipField x) *
              (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0))‖ := by
        rw [hre]; exact norm_add_le _ _
    _ ≤ (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) +
        (q : ℝ)⁻¹ * ∑ _a ∈ Finset.univ.erase (0 : F), ((k : ℝ) / (q : ℝ)) ^ 4 := by
        gcongr
        · rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hS_nonneg, div_eq_inv_mul]
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
          rw [norm_mul, hnorm_psi, one_mul]
          exact hchar_bound a (mem_erase.mp ha).1
    _ ≤ (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) +
        ((k : ℝ) / (q : ℝ)) ^ 4 := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : F)), card_univ]
        have hratio : (q : ℝ)⁻¹ * ((q - 1 : ℕ) : ℝ) ≤ 1 := by
          have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
          calc (q : ℝ)⁻¹ * ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ)⁻¹ * (q : ℝ) := by gcongr
            _ = 1 := inv_mul_cancel₀ hq_pos.ne'
        have hterm : (q : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4) ≤
            ((k : ℝ) / (q : ℝ)) ^ 4 := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (by positivity) hratio
        linarith

/-- Cylinder-intersection disperser bound for the finite-field generalized inner product:
for any finite field `F` of cardinality `q`, `k > 0`, `r ≥ 2 ^ (k + 1)`, and any cylinder
intersection `S ⊆ (F^r)^k` of size `|S| ≥ q ^ (r * k - 1)`, every `v ∈ F` satisfies
`Pr_{x ∈ S}[gipField x = v] ≤ 1 / q + q * (k / q) ^ 4`. -/
theorem gipField_disperser {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ}
    (hk : 0 < k) (hr : 2 ^ (k + 1) ≤ r)
    (S : Finset (Fin k → Fin r → F))
    (hS : NOF.IsCylinderIntersection (S : Set (Fin k → Fin r → F)))
    (hcard : Fintype.card F ^ (r * k - 1) ≤ S.card) (v : F) :
    ((S.filter fun x => gipField x = v).card : ℝ) / (S.card : ℝ) ≤
      1 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) * ((k : ℝ) / (Fintype.card F : ℝ)) ^ 4 := by
  obtain ⟨φ, hφ⟩ := NOF.isCylinderIntersection_iff.mp hS
  have hmem (x : Fin k → Fin r → F) : x ∈ S ↔ x ∈ NOF.cylinderIntersection φ := by
    rw [← Finset.mem_coe, hφ]
  set q : ℕ := Fintype.card F
  have htot : Fintype.card (Fin k → Fin r → F) = q ^ (r * k) := by
    simp [q, ← pow_mul]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < S.card := by
    have : 0 < q ^ (r * k - 1) := pow_pos Fintype.card_pos _
    exact_mod_cast lt_of_lt_of_le this hcard
  have hmass := gipField_cylinderIntersection_mass_le hk hr φ v
  have hE1 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) =
      ((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    rw [Fintype.expect_eq_sum_div_card, htot]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 1
      apply congrArg Finset.card
      ext x
      simp [hmem]
    · push_cast; rfl
  have hE2 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) =
      (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    rw [Fintype.expect_eq_sum_div_card, htot]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 1
      apply congrArg Finset.card
      ext x
      simp [hmem]
    · push_cast; rfl
  rw [hE1, hE2] at hmass
  have hmu_ge : (q : ℝ)⁻¹ ≤ (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    have hrk : 1 ≤ r * k := by
      have : 1 ≤ r := le_trans Nat.one_le_two_pow hr
      exact Nat.mul_pos this hk
    have hpow : (q : ℝ) ^ (r * k) = (q : ℝ) * (q : ℝ) ^ (r * k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hrk, pow_succ']
    rw [hpow, le_div_iff₀ (by positivity)]
    have hcardR : (q : ℝ) ^ (r * k - 1) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    calc (q : ℝ)⁻¹ * ((q : ℝ) * (q : ℝ) ^ (r * k - 1))
        = (q : ℝ) ^ (r * k - 1) := by field_simp
      _ ≤ (S.card : ℝ) := hcardR
  have hdiv : ((S.filter fun x => gipField x = v).card : ℝ) / (S.card : ℝ) =
      (((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k))) /
      ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
    field_simp
  rw [hdiv]
  have hmu_pos : 0 < (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by positivity
  calc (((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k))) /
        ((S.card : ℝ) / ((q : ℝ) ^ (r * k)))
      ≤ (((S.card : ℝ) / ((q : ℝ) ^ (r * k))) / (q : ℝ) +
          ((k : ℝ) / (q : ℝ)) ^ 4) / ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) :=
        div_le_div_of_nonneg_right hmass hmu_pos.le
    _ = 1 / (q : ℝ) + (((k : ℝ) / (q : ℝ)) ^ 4) / ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
        rw [add_div, div_div, mul_comm ((q : ℝ)), ← div_div, div_self hmu_pos.ne']
    _ ≤ 1 / (q : ℝ) + (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 := by
        gcongr
        rw [div_le_iff₀ hmu_pos]
        calc ((k : ℝ) / (q : ℝ)) ^ 4
            = (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 * (q : ℝ)⁻¹ := by field_simp
          _ ≤ (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 * ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
              gcongr

end Disperser

end CslibFrontier.Communication.NOF

end
