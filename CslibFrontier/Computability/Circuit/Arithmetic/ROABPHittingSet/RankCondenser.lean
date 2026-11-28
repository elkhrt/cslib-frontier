/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABPHittingSet.RankPreserving
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Lagrange–Vandermonde rank condensers over arbitrary fields

Using a greedy minimum-index basis of a finite family of vectors and the strict rearrangement
inequality via Abel summation, the polynomial matrix `Q b j = ∑ m, C (c m j) * X ^ ((b + 1) * m)`
has a unique minimum-degree monomial in its Leibniz determinant expansion and is therefore
nonsingular over `F[X]` in every characteristic (`exists_greedy_vandermonde_coords`).

From this nonsingular polynomial matrix and `R` distinct interpolation nodes `α : Fin R ↪ F`, we
construct:
* `rankCondenserMap`: a Lagrange–Vandermonde variable-reduction map reducing `k` variables of
  individual degree at most `d` to two variables `(X 0, X 1)` while preserving the exact
  coefficient-matrix rank of any matrix polynomial whose coefficient span has dimension at most `R`
  (`isRankPreserving_rankCondenserMap`).
* `pairCondenser`: a rational-function two-to-one layer condenser compressing a product of two
  univariate matrix layers `M₀(x₀) * M₁(x₁)` into a single univariate matrix layer over `RatFunc F`
  of degree at most `2 * d * R` while preserving its base-changed coefficient span
  (`coeffSpan_pairCondenser_eq`).

## Main definitions

* `Cslib.Circuits.Arithmetic.rankCondenserMap`.
* `Cslib.Circuits.Arithmetic.condenserPoly0`, `Cslib.Circuits.Arithmetic.condenserPoly1`,
  `Cslib.Circuits.Arithmetic.pairCondenser`.

## Main results

* `Cslib.Circuits.Arithmetic.exists_greedy_vandermonde_coords`.
* `Cslib.Circuits.Arithmetic.isRankPreserving_rankCondenserMap`.
* `Cslib.Circuits.Arithmetic.natDegree_pairCondenser_le`,
  `Cslib.Circuits.Arithmetic.coeffSpan_pairCondenser_eq`.
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### Strict rearrangement inequality, greedy basis, and Vandermonde determinant -/

section GreedyDeterminant

variable {F : Type*} [Field F]

/-- Among all `c`-element subsets of `Fin n`, the initial segment `{x | x < c}` has the smallest
sum of coordinates. -/
private theorem sum_filter_lt_le_sum {n c : ℕ} (hc : c ≤ n) (T : Finset (Fin n))
    (hT : T.card = c) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n => (x : ℕ) < c), (x : ℕ) ≤
      ∑ x ∈ T, (x : ℕ) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (x : ℕ) < c
  have hAcard : A.card = c := by
    have hbij : A.card = (Finset.range c).card := by
      refine Finset.card_bij (fun x _ => (x : ℕ)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h
        exact Fin.ext h
      · intro b hb
        have hbc : b < c := Finset.mem_range.mp hb
        exact ⟨⟨b, lt_of_lt_of_le hbc hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, rfl⟩
    simpa using hbij
  have hsd : (A \ T).card = (T \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A T
    have h2 := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm] at h2
    omega
  have hleft : ∑ x ∈ A \ T, (x : ℕ) ≤ (A \ T).card * c := by
    calc ∑ x ∈ A \ T, (x : ℕ) ≤ ∑ _x ∈ A \ T, c :=
          Finset.sum_le_sum fun x hx =>
            le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      _ = (A \ T).card * c := by rw [Finset.sum_const, smul_eq_mul]
  have hright : (T \ A).card * c ≤ ∑ x ∈ T \ A, (x : ℕ) := by
    calc (T \ A).card * c = ∑ _x ∈ T \ A, c := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ T \ A, (x : ℕ) := Finset.sum_le_sum fun x hx => by
          have hnot : x ∉ A := (Finset.mem_sdiff.mp hx).2
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact hnot
  have hAsum : ∑ x ∈ A, (x : ℕ) = ∑ x ∈ A \ T, (x : ℕ) + ∑ x ∈ A ∩ T, (x : ℕ) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A T), Finset.sdiff_union_inter]
  have hTsum : ∑ x ∈ T, (x : ℕ) = ∑ x ∈ T \ A, (x : ℕ) + ∑ x ∈ T ∩ A, (x : ℕ) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T A), Finset.sdiff_union_inter]
  have hinter : ∑ x ∈ A ∩ T, (x : ℕ) = ∑ x ∈ T ∩ A, (x : ℕ) := by rw [Finset.inter_comm]
  change ∑ x ∈ A, (x : ℕ) ≤ ∑ x ∈ T, (x : ℕ)
  rw [hAsum, hTsum, hinter]
  rw [hsd] at hleft
  omega

/-- Abel summation (summation by parts) for a monotone sequence `e : Fin (m + 1) → ℕ`. -/
private theorem sum_mul_eq_abel {m : ℕ} (a e : Fin (m + 1) → ℕ) (he : Monotone e) :
    ∑ j : Fin (m + 1), a j * e j =
      e 0 * (∑ j : Fin (m + 1), a j) +
        ∑ k : Fin m, (e k.succ - e k.castSucc) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), a j := by
  have htel : ∀ j : Fin (m + 1),
      e j = e 0 + ∑ k : Fin m, if (k : ℕ) < (j : ℕ) then e k.succ - e k.castSucc else 0 := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hsplit : ∑ k : Fin m,
            (if (k : ℕ) < (j.succ : ℕ) then e k.succ - e k.castSucc else 0) =
          (∑ k : Fin m, if (k : ℕ) < (j.castSucc : ℕ) then e k.succ - e k.castSucc else 0) +
            (e j.succ - e j.castSucc) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        conv_rhs => rw [add_comm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_self, ↓reduceIte, lt_irrefl,
          zero_add]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : (k : ℕ) ≠ (j : ℕ) := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hiff : (k : ℕ) < (j : ℕ) + 1 ↔ (k : ℕ) < (j : ℕ) := by omega
        simp only [hiff]
      have hle : e j.castSucc ≤ e j.succ := he (Fin.castSucc_le_succ j)
      rw [hsplit, ← add_assoc, ← ih, Nat.add_sub_of_le hle]
  calc ∑ j : Fin (m + 1), a j * e j
      = ∑ j : Fin (m + 1), (a j * e 0 +
          ∑ k : Fin m, if (k : ℕ) < (j : ℕ) then a j * (e k.succ - e k.castSucc) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [htel j]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    _ = (∑ j : Fin (m + 1), a j * e 0) +
          ∑ j : Fin (m + 1), ∑ k : Fin m,
            if (k : ℕ) < (j : ℕ) then a j * (e k.succ - e k.castSucc) else 0 :=
        Finset.sum_add_distrib
    _ = e 0 * (∑ j : Fin (m + 1), a j) +
          ∑ k : Fin m, (e k.succ - e k.castSucc) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), a j := by
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [mul_comm]

/-- **Strict rearrangement inequality**: for a strictly increasing sequence `e : Fin r → ℕ`, the
weighted sum `∑ j, ((σ j : ℕ) + 1) * e j` attains its unique strict minimum at
`σ = Fin.revPerm`. -/
private theorem sum_succ_mul_strictMono_lt {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e)
    {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ Fin.revPerm) :
    ∑ j : Fin r, ((Fin.revPerm j : ℕ) + 1) * e j < ∑ j : Fin r, ((σ j : ℕ) + 1) * e j := by
  cases r with
  | zero => exact absurd (Equiv.ext fun i => i.elim0) hσ
  | succ m =>
    suffices hval : ∑ j : Fin (m + 1), (Fin.revPerm j : ℕ) * e j <
        ∑ j : Fin (m + 1), (σ j : ℕ) * e j by
      have h1 : ∀ τ : Equiv.Perm (Fin (m + 1)),
          ∑ j : Fin (m + 1), ((τ j : ℕ) + 1) * e j =
            (∑ j : Fin (m + 1), (τ j : ℕ) * e j) + ∑ j : Fin (m + 1), e j := fun τ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1 Fin.revPerm, h1 σ]
      omega
    rw [sum_mul_eq_abel (fun j => (Fin.revPerm j : ℕ)) e he.monotone,
      sum_mul_eq_abel (fun j => (σ j : ℕ)) e he.monotone]
    have htot : ∑ j : Fin (m + 1), (Fin.revPerm j : ℕ) = ∑ j : Fin (m + 1), (σ j : ℕ) := by
      rw [Equiv.sum_comp Fin.revPerm (fun x : Fin (m + 1) => (x : ℕ)),
        Equiv.sum_comp σ (fun x : Fin (m + 1) => (x : ℕ))]
    rw [htot]
    refine Nat.add_lt_add_left ?_ _
    have htail : ∀ k : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)),
            (Fin.revPerm j : ℕ) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), (σ j : ℕ) := by
      intro k
      let S_k := Finset.univ.filter fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)
      have hrev_eq : S_k.image Fin.revPerm =
          Finset.univ.filter fun x : Fin (m + 1) => (x : ℕ) < m - (k : ℕ) := by
        ext x
        simp only [S_k, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          simp only [Fin.revPerm_apply, Fin.val_rev]
          omega
        · intro hx
          refine ⟨Fin.rev x, ?_, by simp⟩
          simp only [Fin.val_rev]
          omega
      have hcard_S : S_k.card = m - (k : ℕ) := by
        have h1 : (S_k.image Fin.revPerm).card = S_k.card :=
          Finset.card_image_of_injective _ Fin.revPerm.injective
        rw [← h1, hrev_eq]
        have hbij : (Finset.univ.filter fun x : Fin (m + 1) => (x : ℕ) < m - (k : ℕ)).card =
            (Finset.range (m - (k : ℕ))).card := by
          refine Finset.card_bij (fun x _ => (x : ℕ))
            (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => Fin.ext h) fun b hb => ?_
          have hlt := Finset.mem_range.mp hb
          exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        simpa using hbij
      rw [← Finset.sum_image (f := fun x : Fin (m + 1) => (x : ℕ))
          (fun _ _ _ _ h => Fin.revPerm.injective h),
        ← Finset.sum_image (f := fun x : Fin (m + 1) => (x : ℕ))
          (fun _ _ _ _ h => σ.injective h), hrev_eq]
      exact sum_filter_lt_le_sum (by omega) (S_k.image σ)
        ((Finset.card_image_of_injective _ σ.injective).trans hcard_S)
    have hle_all : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        (e k.succ - e k.castSucc) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)),
              (Fin.revPerm j : ℕ) ≤
          (e k.succ - e k.castSucc) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), (σ j : ℕ) :=
      fun k _ => Nat.mul_le_mul_left _ (htail k)
    refine lt_of_le_of_ne (Finset.sum_le_sum hle_all) fun heq => hσ ?_
    have heq_k : ∀ k : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)),
            (Fin.revPerm j : ℕ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), (σ j : ℕ) := by
      intro k
      have hk := (Finset.sum_eq_sum_iff_of_le hle_all).mp heq k (Finset.mem_univ k)
      have hpos : 0 < e k.succ - e k.castSucc :=
        Nat.sub_pos_of_lt (he Fin.castSucc_lt_succ)
      exact Nat.eq_of_mul_eq_mul_left hpos hk
    have htail_step : ∀ (τ : Equiv.Perm (Fin (m + 1))) (k : Fin m),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)), (τ j : ℕ) =
          (τ k.succ : ℕ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (k.succ : ℕ) < (j : ℕ)),
              (τ j : ℕ) := by
      intro τ k
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => (k : ℕ) < (j : ℕ)) =
          insert k.succ (Finset.univ.filter (fun j : Fin (m + 1) => (k.succ : ℕ) < (j : ℕ))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ]
        constructor
        · intro hkj
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hkj) with hlt | heq'
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq'.symm)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_of_succ_lt hlt
      rw [hfilt, Finset.sum_insert (by simp)]
    have hlast_tail : ∀ τ : Equiv.Perm (Fin (m + 1)),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (Fin.last m : ℕ) < (j : ℕ)),
            (τ j : ℕ) = 0 := fun τ => by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt := (Finset.mem_filter.mp hj).2
      have := j.isLt
      simp only [Fin.val_last] at hlt
      omega
    have hsucc_eq : ∀ k : Fin m, σ k.succ = Fin.revPerm k.succ := by
      intro k
      have h1 := heq_k k
      rw [htail_step Fin.revPerm k, htail_step σ k] at h1
      by_cases hk : k.val + 1 < m
      · let k' : Fin m := ⟨k.val + 1, hk⟩
        have hk' := heq_k k'
        have hEq1 : (Finset.univ.filter fun j : Fin (m + 1) => (k.succ : ℕ) < (j : ℕ)) =
            Finset.univ.filter fun j : Fin (m + 1) => (k' : ℕ) < (j : ℕ) := rfl
        rw [hEq1, hk'] at h1
        exact Fin.ext (Nat.add_right_cancel h1).symm
      · have hkm : k.succ = Fin.last m := Fin.ext (by simp; omega)
        rw [hkm, hlast_tail Fin.revPerm, hlast_tail σ, add_zero, add_zero] at h1
        exact Fin.ext (by simpa [hkm] using h1.symm)
    refine Equiv.ext fun j => ?_
    refine Fin.cases ?_ hsucc_eq j
    have h0 : (Fin.revPerm (0 : Fin (m + 1)) : ℕ) + ∑ k : Fin m, (Fin.revPerm k.succ : ℕ) =
        (σ (0 : Fin (m + 1)) : ℕ) + ∑ k : Fin m, (σ k.succ : ℕ) := by
      rw [← Fin.sum_univ_succ (n := m) (f := fun j => (Fin.revPerm j : ℕ)),
        ← Fin.sum_univ_succ (n := m) (f := fun j => (σ j : ℕ))]
      exact htot
    have hsum_succ : ∑ k : Fin m, (σ k.succ : ℕ) = ∑ k : Fin m, (Fin.revPerm k.succ : ℕ) :=
      Finset.sum_congr rfl fun k _ => congrArg Fin.val (hsucc_eq k)
    rw [hsum_succ] at h0
    exact Fin.ext (Nat.add_right_cancel h0).symm

/-- Lowest-degree coefficient of a product of polynomials whose factors vanish below given
degrees. -/
private theorem coeff_prod_of_low_deg {ι : Type*} (s : Finset ι) (P : ι → F[X]) (deg : ι → ℕ)
    (hlow : ∀ j ∈ s, ∀ d < deg j, (P j).coeff d = 0) :
    (∀ d < ∑ j ∈ s, deg j, (∏ j ∈ s, P j).coeff d = 0) ∧
      (∏ j ∈ s, P j).coeff (∑ j ∈ s, deg j) = ∏ j ∈ s, (P j).coeff (deg j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih_lt, ih_eq⟩ := ih fun j hj => hlow j (Finset.mem_insert_of_mem hj)
    have ha_low : ∀ d < deg a, (P a).coeff d = 0 := hlow a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · intro d hd
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < deg a
      · rw [ha_low x.1 h1, zero_mul]
      · rw [ih_lt x.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul, Finset.prod_insert ha]
      rw [Finset.sum_eq_single_of_mem (deg a, ∑ j ∈ s, deg j) (Finset.mem_antidiagonal.mpr rfl)]
      · rw [ih_eq]
      · rintro ⟨x₁, x₂⟩ hx hne
        have hsum : x₁ + x₂ = deg a + ∑ j ∈ s, deg j := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x₁ < deg a
        · rw [ha_low x₁ h1, zero_mul]
        · have h2 : x₂ < ∑ j ∈ s, deg j := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [ih_lt x₂ h2, mul_zero]

/-- Greedy minimum-index basis of the span of a finite family `v : Fin N → E`. -/
private theorem exists_greedy_basis {E : Type*} [AddCommGroup E] [Module F E] {N : ℕ}
    (v : Fin N → E) :
    ∃ (e : Fin (Module.finrank F (Submodule.span F (Set.range v))) → Fin N),
      StrictMono e ∧ LinearIndependent F (v ∘ e) ∧
        Submodule.span F (Set.range (v ∘ e)) = Submodule.span F (Set.range v) ∧
        ∀ m : Fin N, v m ∈ Submodule.span F
          (Set.range fun j : { j // e j ≤ m } => v (e j.1)) := by
  classical
  have hS : ∃ S : Finset (Fin N), LinearIndepOn F v (S : Set (Fin N)) ∧
      Submodule.span F (v '' (S : Set (Fin N))) = Submodule.span F (Set.range v) ∧
      ∀ m : Fin N, v m ∈ Submodule.span F (v '' { m' | m' ∈ S ∧ m' ≤ m }) := by
    suffices hstep : ∀ (k : ℕ) (hk : k ≤ N),
        ∃ S : Finset (Fin N), (∀ x ∈ S, (x : ℕ) < k) ∧
          LinearIndepOn F v (S : Set (Fin N)) ∧
          ∀ m : Fin N, (m : ℕ) < k → v m ∈ Submodule.span F (v '' { m' | m' ∈ S ∧ m' ≤ m }) by
      obtain ⟨S, -, hli, hgen⟩ := hstep N le_rfl
      refine ⟨S, hli, le_antisymm ?_ ?_, fun m => hgen m m.isLt⟩
      · exact Submodule.span_mono (Set.image_subset_range _ _)
      · rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        exact Submodule.span_mono (Set.image_mono (s := { m' | m' ∈ S ∧ m' ≤ m })
          fun _ hx => hx.1) (hgen m m.isLt)
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hSlt, hli, hgen⟩ := ih (Nat.le_of_succ_le hk)
      let m₀ : Fin N := ⟨k, hk⟩
      by_cases hmem : v m₀ ∈ Submodule.span F (v '' (S : Set (Fin N)))
      · refine ⟨S, fun x hx => Nat.lt_succ_of_lt (hSlt x hx), hli, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact hgen m hlt
        · have hmm : m = m₀ := Fin.ext heq
          subst hmm
          exact Submodule.span_mono
            (Set.image_mono (t := { m' | m' ∈ S ∧ m' ≤ m₀ })
              fun x hx => ⟨hx, le_of_lt (Fin.mk_lt_mk.mpr (hSlt x hx))⟩) hmem
      · refine ⟨insert m₀ S, fun x hx => ?_, Finset.coe_insert m₀ S ▸ hli.insert hmem,
            fun m hm => ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hSlt x hxS)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
          · exact Submodule.span_mono
              (Set.image_mono (s := { m' | m' ∈ S ∧ m' ≤ m })
                (t := { m' | m' ∈ insert m₀ S ∧ m' ≤ m })
                fun _ hx => ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩) (hgen m hlt)
          · have hmm : m = m₀ := Fin.ext heq
            subst hmm
            exact Submodule.subset_span ⟨m₀, ⟨Finset.mem_insert_self _ _, le_rfl⟩, rfl⟩
  obtain ⟨S, hli, hspan, hlow⟩ := hS
  have hli_img : LinearIndepOn F id (v '' (S : Set (Fin N))) :=
    (linearIndepOn_iff_image (LinearIndepOn.injOn hli)).mp hli
  have hcard : S.card = Module.finrank F (Submodule.span F (Set.range v)) := by
    rw [← hspan, finrank_span_set_eq_card hli_img]
    rw [Set.toFinset_image, Finset.toFinset_coe,
      Finset.card_image_of_injOn (LinearIndepOn.injOn hli)]
  let emb : Fin (Module.finrank F (Submodule.span F (Set.range v))) ↪o Fin N :=
    S.orderEmbOfFin hcard
  have hrange : Set.range emb = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S hcard
  refine ⟨emb, emb.strictMono, ?_, ?_, fun m => ?_⟩
  · have hcomp : v ∘ emb = (S : Set (Fin N)).domRestrict v ∘
        fun i => ⟨emb i, hrange ▸ Set.mem_range_self i⟩ := rfl
    rw [hcomp]
    refine hli.comp _ fun i j hij => emb.injective (congrArg Subtype.val hij)
  · rw [Set.range_comp, hrange, hspan]
  · refine Submodule.span_mono ?_ (hlow m)
    rintro _ ⟨m', ⟨hm'S, hm'le⟩, rfl⟩
    have hm'r : m' ∈ Set.range emb := hrange.symm ▸ hm'S
    obtain ⟨j, rfl⟩ := hm'r
    exact ⟨⟨j, hm'le⟩, rfl⟩

/-- **Greedy Vandermonde polynomial matrix**: given `v : Fin N → E` spanning an `r`-dimensional
subspace, produces a basis `e : Fin r → Fin N` of `span (range v)`, coordinates
`c : Fin N → Fin r → F` satisfying `v m = ∑ j, c m j • v (e j)`, and proves that the polynomial
matrix `Q b j = ∑ m, C (c m j) * X ^ ((b + 1) * m)` has `Q.det ≠ 0` in `F[X]`. -/
theorem exists_greedy_vandermonde_coords {E : Type*} [AddCommGroup E] [Module F E] {N : ℕ}
    (v : Fin N → E) :
    ∃ (e : Fin (Module.finrank F (Submodule.span F (Set.range v))) → Fin N)
      (c : Fin N → Fin (Module.finrank F (Submodule.span F (Set.range v))) → F),
      Submodule.span F (Set.range (v ∘ e)) = Submodule.span F (Set.range v) ∧
      (∀ m : Fin N, v m = ∑ j, c m j • v (e j)) ∧
      (Matrix.of fun (b j : Fin (Module.finrank F (Submodule.span F (Set.range v)))) =>
        ∑ m : Fin N, Polynomial.C (c m j) * Polynomial.X ^ ((b.val + 1) * m.val)).det ≠ 0 := by
  classical
  obtain ⟨e, he, hli, hspan, hlow⟩ := exists_greedy_basis (F := F) v
  let r := Module.finrank F (Submodule.span F (Set.range v))
  let bas : Module.Basis (Fin r) F (Submodule.span F (Set.range v)) :=
    Module.Basis.mk
      (v := fun j => (⟨v (e j), Submodule.subset_span ⟨e j, rfl⟩⟩ : Submodule.span F (Set.range v)))
      (by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg
        exact hli g (by
          simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg))
      (by
        rintro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span F (Set.range (v ∘ e)) := hspan.symm ▸ hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        obtain ⟨a, ha⟩ := hx'
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨a, Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using ha)⟩)
  let c : Fin N → Fin r → F := fun m j =>
    bas.repr ⟨v m, Submodule.subset_span ⟨m, rfl⟩⟩ j
  have hv_eq : ∀ m : Fin N, v m = ∑ j : Fin r, c m j • v (e j) := fun m => by
    have h := congrArg Subtype.val (bas.sum_repr ⟨v m, Submodule.subset_span ⟨m, rfl⟩⟩)
    simpa [bas, c, Submodule.coe_sum] using h.symm
  have hc_self : ∀ j : Fin r, c (e j) j = 1 := fun j => by
    have hself : (⟨v (e j), Submodule.subset_span ⟨e j, rfl⟩⟩ : Submodule.span F (Set.range v)) =
        bas j := by simp [bas]
    simp [c, hself]
  have hc_lt : ∀ (m : Fin N) (j : Fin r), m < e j → c m j = 0 := by
    intro m j hlt
    have hm := hlow m
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨a, ha⟩ := hm
    let a' : Fin r → F := fun i => if h : e i ≤ m then a ⟨i, h⟩ else 0
    have hsum : ∑ i : Fin r, a' i • bas i =
        ⟨v m, Submodule.subset_span ⟨m, rfl⟩⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      change (∑ i : Fin r, a' i • (bas i : E)) = v m
      rw [← ha]
      simp only [a', bas, Module.Basis.mk_apply]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ => j.1) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro j₁ _ _ j₂ _ _ h; exact Subtype.ext h
      · intro i _ hne
        have hle : e i ≤ m := by
          by_contra hnot
          exact hne (by simp [hnot])
        exact ⟨⟨i, hle⟩, Finset.mem_univ _, by simpa [hle] using hne, rfl⟩
      · intro j _ _
        simp [j.2]
    have hrepr : c m j = a' j := by
      have hr : bas.repr ⟨v m, Submodule.subset_span ⟨m, rfl⟩⟩ =
          ∑ i : Fin r, a' i • Finsupp.single i (1 : F) := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Module.Basis.repr_self]
      have hj : bas.repr ⟨v m, Submodule.subset_span ⟨m, rfl⟩⟩ j =
          ∑ i : Fin r, (a' i • Finsupp.single i (1 : F)) j := by
        simpa [map_sum] using congrArg (Finsupp.applyAddHom j) hr
      simp only [c, hj, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    rw [hrepr]
    simp [a', not_le_of_gt hlt]
  let Q : Matrix (Fin r) (Fin r) F[X] :=
    Matrix.of fun b j => ∑ m : Fin N, Polynomial.C (c m j) * Polynomial.X ^ ((b.val + 1) * m.val)
  have hQ_low : ∀ (b j : Fin r) (d : ℕ), d < (b.val + 1) * (e j).val → (Q b j).coeff d = 0 := by
    intro b j d hd
    simp only [Q, Matrix.of_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with heq
    · have hmlt : m < e j := by
        have : (b.val + 1) * m.val < (b.val + 1) * (e j).val := heq ▸ hd
        exact Fin.mk_lt_mk.mpr (Nat.lt_of_mul_lt_mul_left this)
      exact hc_lt m j hmlt
    · rfl
  have hQ_diag : ∀ b j : Fin r, (Q b j).coeff ((b.val + 1) * (e j).val) = 1 := by
    intro b j
    simp only [Q, Matrix.of_apply, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (e j)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, hc_self j]
    · intro m _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : (b.val + 1) * (e j).val ≠ (b.val + 1) * m.val := fun h =>
        hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b.val) h).symm)
      rw [ite_eq_right hne']
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  refine ⟨e, c, hspan, hv_eq, ?_⟩
  intro hdet0
  change Q.det = 0 at hdet0
  let M_min : ℕ := ∑ j : Fin r, ((Fin.revPerm j : ℕ) + 1) * (e j).val
  have hcoeff := congrArg (fun p : F[X] => p.coeff M_min) hdet0
  rw [Polynomial.coeff_zero, Matrix.det_apply', Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single (Fin.revPerm : Equiv.Perm (Fin r))] at hcoeff
  · have hprod := (coeff_prod_of_low_deg Finset.univ (fun j => Q (Fin.revPerm j) j)
        (fun j => ((Fin.revPerm j : ℕ) + 1) * (e j).val) (fun j _ => hQ_low _ j)).2
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r))) with h | h
    · rw [h] at hcoeff
      simp only [Units.val_one, Int.cast_one, one_mul] at hcoeff
      rw [hprod] at hcoeff
      simp only [hQ_diag, Finset.prod_const_one] at hcoeff
      exact one_ne_zero hcoeff
    · rw [h] at hcoeff
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Polynomial.coeff_neg, neg_eq_zero] at hcoeff
      rw [hprod] at hcoeff
      simp only [hQ_diag, Finset.prod_const_one] at hcoeff
      exact one_ne_zero hcoeff
  · intro σ _ hσ
    have hlt : M_min < ∑ j : Fin r, ((σ j : ℕ) + 1) * (e j).val :=
      sum_succ_mul_strictMono_lt (e := fun j => (e j).val)
        (fun i j hij => Fin.mk_lt_mk.mp (he hij)) hσ
    have h0 := (coeff_prod_of_low_deg Finset.univ (fun j => Q (σ j) j)
        (fun j => ((σ j : ℕ) + 1) * (e j).val) (fun j _ => hQ_low _ j)).1 M_min hlt
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact h0
    · rw [h]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Polynomial.coeff_neg, neg_eq_zero]
      exact h0
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end GreedyDeterminant

/-! ### Lagrange–Vandermonde rank condenser -/

section LagrangeCondenser

variable {F : Type*} [Field F] {R r c w k : ℕ}

/-- Mapping a Lagrange basis polynomial along a field embedding preserves it. -/
theorem map_lagrange_basis {K : Type*} [Field K] [Algebra F K] (α : Fin R ↪ F) (b : Fin R) :
    (Lagrange.basis Finset.univ α b).map (algebraMap F K) =
      Lagrange.basis Finset.univ (fun i => algebraMap F K (α i)) b := by
  simp only [Lagrange.basis, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, map_inv₀]

theorem natDegree_lagrange_basis_le (α : Fin R ↪ F) (b : Fin R) :
    (Lagrange.basis Finset.univ α b).natDegree ≤ R := by
  rw [Lagrange.natDegree_basis (α.injective.injOn) (Finset.mem_univ b)]
  simp

/-- The Lagrange–Vandermonde rank-condensing variable-reduction map reducing `k` variables (of
individual degree at most `d`) to two variables `(X 0, X 1)` using `R` distinct interpolation
nodes `α : Fin R ↪ F`. -/
@[expose] noncomputable def rankCondenserMap (α : Fin R ↪ F) (d : ℕ) (i : Fin k) :
    MvPolynomial (Fin 2) F :=
  ∑ b : Fin R,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (Lagrange.basis Finset.univ α b) *
      X 1 ^ ((b.val + 1) * (d + 1) ^ i.val)

/-- Evaluating `rankCondenserMap α d i` at `X 0 = α b` and `X 1 = t` produces the exponential
monomial `t ^ ((b + 1) * (d + 1) ^ i)`. -/
theorem aeval_rankCondenserMap_node {K : Type*} [Field K] [Algebra F K] (α : Fin R ↪ F) (d : ℕ)
    (b : Fin R) (t : K) (i : Fin k) :
    aeval ![algebraMap F K (α b), t] (rankCondenserMap α d i) =
      t ^ ((b.val + 1) * (d + 1) ^ i.val) := by
  rw [rankCondenserMap, map_sum, Finset.sum_eq_single b]
  · simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcomp : aeval ![algebraMap F K (α b), t]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (Lagrange.basis Finset.univ α b)) =
        algebraMap F K ((Lagrange.basis Finset.univ α b).eval (α b)) := by
      rw [← AlgHom.comp_apply]
      have : (aeval ![algebraMap F K (α b), t]).comp
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) =
          Polynomial.aeval (algebraMap F K (α b)) := by
        apply Polynomial.algHom_ext
        simp
      rw [this, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    rw [hcomp, Lagrange.eval_basis_self (α.injective.injOn) (Finset.mem_univ b), map_one, one_mul]
  · intro b' _ hb'
    simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcomp : aeval ![algebraMap F K (α b), t]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (Lagrange.basis Finset.univ α b')) =
        algebraMap F K ((Lagrange.basis Finset.univ α b').eval (α b)) := by
      rw [← AlgHom.comp_apply]
      have : (aeval ![algebraMap F K (α b), t]).comp
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) =
          Polynomial.aeval (algebraMap F K (α b)) := by
        apply Polynomial.algHom_ext
        simp
      rw [this, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    rw [hcomp, Lagrange.eval_basis_of_ne hb' (Finset.mem_univ b), map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ b) hnot

/-- Core algebraic recovery lemma: if `E_b = ∑ m, t ^ ((b + 1) * m) • (v m).map (algebraMap F K)`
lies in a `K`-subspace `W` for every `b < r` (where `r = finrank F (span (range v))`), and `t` is
`RatFunc.X` over `K = RatFunc F`, then `baseChangeSpan (RatFunc F) (span (range v)) ≤ W`. -/
theorem baseChangeSpan_le_of_vandermonde_mem {N : ℕ}
    (v : Fin N → Matrix (Fin r) (Fin c) F)
    (W : Submodule (RatFunc F) (Matrix (Fin r) (Fin c) (RatFunc F)))
    (hW : ∀ b : Fin (Module.finrank F (Submodule.span F (Set.range v))),
      (∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
        (v m).map (algebraMap F (RatFunc F))) ∈ W) :
    baseChangeSpan (RatFunc F) (Submodule.span F (Set.range v)) ≤ W := by
  classical
  let ρ := Module.finrank F (Submodule.span F (Set.range v))
  obtain ⟨e, c_coef, hspan, hv_eq, hdet⟩ := exists_greedy_vandermonde_coords (F := F) v
  let Q : Matrix (Fin ρ) (Fin ρ) F[X] :=
    Matrix.of fun b j =>
      ∑ m : Fin N, Polynomial.C (c_coef m j) * Polynomial.X ^ ((b.val + 1) * m.val)
  let QK : Matrix (Fin ρ) (Fin ρ) (RatFunc F) := Q.map (algebraMap F[X] (RatFunc F))
  have hQK_det : QK.det ≠ 0 := by
    have hmap : QK = (algebraMap F[X] (RatFunc F)).mapMatrix Q := rfl
    rw [hmap, ← RingHom.map_det]
    exact RatFunc.algebraMap_ne_zero hdet
  have hE : ∀ b : Fin ρ,
      (∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
        (v m).map (algebraMap F (RatFunc F))) =
      ∑ j : Fin ρ, QK b j • (v (e j)).map (algebraMap F (RatFunc F)) := by
    intro b
    have hv_map : ∀ m : Fin N, (v m).map (algebraMap F (RatFunc F)) =
        ∑ j : Fin ρ, (algebraMap F (RatFunc F) (c_coef m j)) •
          (v (e j)).map (algebraMap F (RatFunc F)) := fun m => by
      refine Matrix.ext fun i l => ?_
      have hij := congrFun (congrFun (hv_eq m) i) l
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      rw [hij, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
    have hsum_lhs : (∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
        (v m).map (algebraMap F (RatFunc F))) =
        ∑ m : Fin N, ∑ j : Fin ρ,
          (RatFunc.X ^ ((b.val + 1) * m.val) * algebraMap F (RatFunc F) (c_coef m j)) •
            (v (e j)).map (algebraMap F (RatFunc F)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hv_map m, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    rw [hsum_lhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    dsimp only [QK, Q]
    rw [Matrix.map_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
      mul_comm]
  have hbasis_mem : ∀ s : Fin ρ, (v (e s)).map (algebraMap F (RatFunc F)) ∈ W := by
    intro s
    have hcomb : (∑ b : Fin ρ, (QK.det⁻¹ * QK.adjugate s b) •
        ∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
          (v m).map (algebraMap F (RatFunc F))) ∈ W :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hW b)
    have hrec : (∑ b : Fin ρ, (QK.det⁻¹ * QK.adjugate s b) •
        ∑ j : Fin ρ, QK b j • (v (e j)).map (algebraMap F (RatFunc F))) =
        (v (e s)).map (algebraMap F (RatFunc F)) := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hdelta : ∀ j : Fin ρ,
          ∑ b : Fin ρ, QK.det⁻¹ * QK.adjugate s b * QK b j = if s = j then 1 else 0 := fun j => by
        have hadj := congrFun (congrFun (Matrix.adjugate_mul QK) s) j
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hadj
        calc ∑ b : Fin ρ, QK.det⁻¹ * QK.adjugate s b * QK b j
            = QK.det⁻¹ * ∑ b : Fin ρ, QK.adjugate s b * QK b j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
          _ = QK.det⁻¹ * (QK.det * if s = j then 1 else 0) := by rw [hadj]
          _ = if s = j then 1 else 0 := by rw [← mul_assoc, inv_mul_cancel₀ hQK_det, one_mul]
      simp_rw [← Finset.sum_smul, hdelta]
      rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs
        simp [hjs.symm]
      · intro hnot
        exact absurd (Finset.mem_univ s) hnot
    simp_rw [hE] at hcomb
    rwa [hrec] at hcomb
  rw [baseChangeSpan, Submodule.span_le]
  rintro _ ⟨C, hC, rfl⟩
  rw [← hspan] at hC
  refine Submodule.span_induction
    (p := fun X _ => X.map (algebraMap F (RatFunc F)) ∈ W) ?_ ?_ ?_ ?_ hC
  · rintro _ ⟨s, rfl⟩
    exact hbasis_mem s
  · have : (0 : Matrix (Fin r) (Fin c) F).map (algebraMap F (RatFunc F)) = 0 :=
      Matrix.ext fun i j => by simp
    rw [this]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    have : (x + y).map (algebraMap F (RatFunc F)) =
        x.map (algebraMap F (RatFunc F)) + y.map (algebraMap F (RatFunc F)) :=
      Matrix.ext fun i j => by simp
    rw [this]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    have : (a • x).map (algebraMap F (RatFunc F)) =
        (algebraMap F (RatFunc F) a) • x.map (algebraMap F (RatFunc F)) :=
      Matrix.ext fun i j => by simp
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- **Rank preservation of the Lagrange–Vandermonde rank condenser**: over any field `F` with `R`
distinct elements `α : Fin R ↪ F`, `rankCondenserMap α d` reduces `k` variables to `2` variables
while preserving the exact coefficient-matrix rank of every matrix polynomial `M` of individual
degree at most `d` and coefficient-span dimension at most `R`. -/
theorem isRankPreserving_rankCondenserMap (α : Fin R ↪ F) (d : ℕ)
    {M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin k) F)}
    (hM : ∀ i a b, (M a b).degreeOf i ≤ d)
    (hrank : Module.finrank F (coeffSpan M) ≤ R) :
    IsRankPreserving (rankCondenserMap α d) M := by
  classical
  let N := (d + 1) ^ k
  let v : Fin N → Matrix (Fin r) (Fin c) F := fun e => coeffMatrix M (radixDecode d k e.val)
  have hv_span : Submodule.span F (Set.range v) = coeffSpan M := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact Submodule.subset_span ⟨radixDecode d k e.val, rfl⟩
    · rw [coeffSpan, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      by_cases hm : ∀ i, m i ≤ d
      · refine Submodule.subset_span ⟨⟨kroneckerWeight d m, kroneckerWeight_lt d hm⟩, ?_⟩
        simp only [v, radixDecode_kroneckerWeight d hm]
      · push Not at hm
        obtain ⟨i, hi⟩ := hm
        have hzero : coeffMatrix M m = 0 := Matrix.ext fun a b => by
          simp only [coeffMatrix, Matrix.map_apply, Matrix.zero_apply]
          by_contra hne
          exact not_le_of_gt hi
            ((monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hM i a b))
        rw [hzero]
        exact Submodule.zero_mem _
  have hle_R : Module.finrank F (Submodule.span F (Set.range v)) ≤ R := hv_span ▸ hrank
  let W : Submodule (RatFunc F) (Matrix (Fin r) (Fin c) (RatFunc F)) :=
    baseChangeSpan (RatFunc F) (coeffSpan (substMatrix (rankCondenserMap α d) M))
  have hW : ∀ b : Fin (Module.finrank F (Submodule.span F (Set.range v))),
      (∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
        (v m).map (algebraMap F (RatFunc F))) ∈ W := by
    intro b
    let bR : Fin R := ⟨b.val, lt_of_lt_of_le b.isLt hle_R⟩
    let evalB : MvPolynomial (Fin 2) F →ₐ[F] RatFunc F :=
      aeval ![algebraMap F (RatFunc F) (α bR), RatFunc.X]
    let M' := substMatrix (rankCondenserMap α d) M
    have heval_eq : M'.map evalB =
        ∑ m : Fin N, (RatFunc.X ^ ((b.val + 1) * m.val) : RatFunc F) •
          (v m).map (algebraMap F (RatFunc F)) := by
      refine Matrix.ext fun a l => ?_
      simp only [M', substMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, v, coeffMatrix]
      conv_lhs => rw [(M a l).as_sum]
      rw [map_sum, map_sum]
      have hterm : ∀ m ∈ (M a l).support,
          evalB (aeval (rankCondenserMap α d) (monomial m ((M a l).coeff m))) =
            RatFunc.X ^ ((b.val + 1) * kroneckerWeight d m) *
              algebraMap F (RatFunc F) ((M a l).coeff m) := fun m _ => by
        rw [aeval_monomial, map_mul, map_finsuppProd]
        have hC : evalB (algebraMap F (MvPolynomial (Fin 2) F) ((M a l).coeff m)) =
            algebraMap F (RatFunc F) ((M a l).coeff m) := by simp [evalB]
        rw [hC, mul_comm, Finsupp.prod_fintype _ _ (fun _ => by simp)]
        congr 1
        have hfac : ∀ i : Fin k, evalB (rankCondenserMap α d i ^ m i) =
            RatFunc.X ^ ((b.val + 1) * (m i * (d + 1) ^ i.val)) := fun i => by
          rw [map_pow]
          dsimp only [evalB]
          rw [aeval_rankCondenserMap_node, ← pow_mul]
          congr 1
          dsimp only [bR]
          ring
        rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_pow_eq_pow_sum, kroneckerWeight,
          Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm]
      symm
      refine Finset.sum_bij_ne_zero (fun e _ _ => radixDecode d k e.val) ?_ ?_ ?_ ?_
      · intro e _ hne
        refine mem_support_iff.mpr fun h0 => hne ?_
        rw [h0, map_zero, mul_zero]
      · intro e₁ _ _ e₂ _ _ h
        have h1 := congrArg (kroneckerWeight d) h
        rw [kroneckerWeight_radixDecode d e₁.isLt, kroneckerWeight_radixDecode d e₂.isLt] at h1
        exact Fin.ext h1
      · intro m hm hne
        have hmle : ∀ i, m i ≤ d := fun i => (monomial_le_degreeOf i hm).trans (hM i a l)
        refine ⟨⟨kroneckerWeight d m, kroneckerWeight_lt d hmle⟩, Finset.mem_univ _, ?_,
          radixDecode_kroneckerWeight d hmle⟩
        simpa [radixDecode_kroneckerWeight d hmle] using hne
      · intro e _ _
        rw [kroneckerWeight_radixDecode d e.isLt]
    rw [← heval_eq]
    let S' : Finset (Fin 2 →₀ ℕ) :=
      Finset.univ.biUnion fun al : Fin r × Fin c => (M' al.1 al.2).support
    have hM'sum : M'.map evalB =
        ∑ m' ∈ S', (evalB (monomial m' (1 : F))) •
          (coeffMatrix M' m').map (algebraMap F (RatFunc F)) := by
      refine Matrix.ext fun a l => ?_
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coeffMatrix]
      have hsum : M' a l = ∑ m' ∈ S', monomial m' ((M' a l).coeff m') := by
        conv_lhs => rw [(M' a l).as_sum]
        refine Finset.sum_subset
          (fun m' hm' => Finset.mem_biUnion.mpr ⟨(a, l), Finset.mem_univ _, hm'⟩)
          fun m' _ hm' => by rw [notMem_support_iff.mp hm', monomial_zero]
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hsmul : monomial m' ((M' a l).coeff m') =
          ((M' a l).coeff m') • monomial m' (1 : F) := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, Algebra.smul_def, mul_comm]
    rw [hM'sum]
    exact Submodule.sum_mem _ fun m' _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨coeffMatrix M' m',
        Submodule.subset_span ⟨m', rfl⟩, rfl⟩)
  have hsub := baseChangeSpan_le_of_vandermonde_mem v W hW
  have hfin_le := Submodule.finrank_mono hsub
  rw [finrank_baseChangeSpan, finrank_baseChangeSpan, hv_span] at hfin_le
  exact le_antisymm (finrank_coeffSpan_substMatrix_le _ _) hfin_le

/-! #### Rational-function two-to-one layer condenser for binary-tree iteration -/

/-- Left coordinate univariate polynomial over `RatFunc F` of the two-to-one condenser. -/
@[expose] noncomputable def condenserPoly0 (α : Fin R ↪ F) : (RatFunc F)[X] :=
  ∑ b : Fin R,
    (Lagrange.basis Finset.univ α b).map (algebraMap F (RatFunc F)) *
      Polynomial.C (RatFunc.X ^ (b.val + 1))

/-- Right coordinate univariate polynomial over `RatFunc F` of the two-to-one condenser. -/
@[expose] noncomputable def condenserPoly1 (α : Fin R ↪ F) (d : ℕ) : (RatFunc F)[X] :=
  ∑ b : Fin R,
    (Lagrange.basis Finset.univ α b).map (algebraMap F (RatFunc F)) *
      Polynomial.C (RatFunc.X ^ ((b.val + 1) * (d + 1)))

theorem natDegree_condenserPoly0_le (α : Fin R ↪ F) : (condenserPoly0 α).natDegree ≤ R := by
  rw [condenserPoly0]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_map_le.trans (natDegree_lagrange_basis_le α b)

theorem natDegree_condenserPoly1_le (α : Fin R ↪ F) (d : ℕ) :
    (condenserPoly1 α d).natDegree ≤ R := by
  rw [condenserPoly1]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_map_le.trans (natDegree_lagrange_basis_le α b)

/-- Two-to-one layer condenser over `RatFunc F`: compresses the product of two univariate matrix
layers `M₀(x₀) * M₁(x₁)` into a single univariate matrix layer in `z` over `RatFunc F`. -/
@[expose] noncomputable def pairCondenser (α : Fin R ↪ F) (d : ℕ)
    (M₀ M₁ : Matrix (Fin w) (Fin w) F[X]) : Matrix (Fin w) (Fin w) (RatFunc F)[X] :=
  (M₀.map fun p => (p.map (algebraMap F (RatFunc F))).comp (condenserPoly0 α)) *
    (M₁.map fun p => (p.map (algebraMap F (RatFunc F))).comp (condenserPoly1 α d))

theorem natDegree_pairCondenser_le (α : Fin R ↪ F) (d : ℕ)
    {M₀ M₁ : Matrix (Fin w) (Fin w) F[X]}
    (h₀ : ∀ i j, (M₀ i j).natDegree ≤ d) (h₁ : ∀ i j, (M₁ i j).natDegree ≤ d)
    (i j : Fin w) :
    (pairCondenser α d M₀ M₁ i j).natDegree ≤ 2 * d * R := by
  rw [pairCondenser, Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  simp only [Matrix.map_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hd0 : ((M₀ i l).map (algebraMap F (RatFunc F)) |>.comp (condenserPoly0 α)).natDegree ≤
      d * R :=
    Polynomial.natDegree_comp_le.trans
      (Nat.mul_le_mul (Polynomial.natDegree_map_le.trans (h₀ i l))
        (natDegree_condenserPoly0_le α))
  have hd1 : ((M₁ l j).map (algebraMap F (RatFunc F)) |>.comp (condenserPoly1 α d)).natDegree ≤
      d * R :=
    Polynomial.natDegree_comp_le.trans
      (Nat.mul_le_mul (Polynomial.natDegree_map_le.trans (h₁ l j))
        (natDegree_condenserPoly1_le α d))
  have h2 : d * R + d * R = 2 * d * R := by ring
  omega

/-- Evaluating `condenserPoly0` at node `α b` gives `RatFunc.X ^ (b + 1)`. -/
theorem eval_condenserPoly0_node (α : Fin R ↪ F) (b : Fin R) :
    (condenserPoly0 α).eval (algebraMap F (RatFunc F) (α b)) = RatFunc.X ^ (b.val + 1) := by
  rw [condenserPoly0, Polynomial.eval_finsetSum, Finset.sum_eq_single b]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_basis_self (α.injective.injOn) (Finset.mem_univ b), map_one, one_mul]
  · intro b' _ hb'
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_basis_of_ne hb' (Finset.mem_univ b), map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ b) hnot

/-- Evaluating `condenserPoly1` at node `α b` gives `RatFunc.X ^ ((b + 1) * (d + 1))`. -/
theorem eval_condenserPoly1_node (α : Fin R ↪ F) (d : ℕ) (b : Fin R) :
    (condenserPoly1 α d).eval (algebraMap F (RatFunc F) (α b)) =
      RatFunc.X ^ ((b.val + 1) * (d + 1)) := by
  rw [condenserPoly1, Polynomial.eval_finsetSum, Finset.sum_eq_single b]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_basis_self (α.injective.injOn) (Finset.mem_univ b), map_one, one_mul]
  · intro b' _ hb'
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_basis_of_ne hb' (Finset.mem_univ b), map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ b) hnot

/-- **Two-to-one layer condensation preserves the coefficient span over `RatFunc F`**:
viewing `pairCondenser α d M₀ M₁` as a univariate matrix polynomial in `X 0` over `RatFunc F`,
its coefficient span equals the `RatFunc F`-base-change of the coefficient span of
`M₀(X 0) * M₁(X 1)`. -/
theorem coeffSpan_pairCondenser_eq (α : Fin R ↪ F) (d : ℕ) (hwR : w * w ≤ R)
    {M₀ M₁ : Matrix (Fin w) (Fin w) F[X]}
    (h₀ : ∀ i j, (M₀ i j).natDegree ≤ d) (h₁ : ∀ i j, (M₁ i j).natDegree ≤ d) :
    coeffSpan ((pairCondenser α d M₀ M₁).map
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F)))) =
      baseChangeSpan (RatFunc F)
        (coeffSpan (M₀.map (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) *
          M₁.map (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F)))) := by
  classical
  let A : Matrix (Fin w) (Fin w) (MvPolynomial (Fin 2) F) :=
    M₀.map (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) *
      M₁.map (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F))
  let P : Matrix (Fin w) (Fin w) (MvPolynomial (Fin 1) (RatFunc F)) :=
    (pairCondenser α d M₀ M₁).map (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F)))
  let φK : Fin 2 → MvPolynomial (Fin 1) (RatFunc F) :=
    ![Polynomial.aeval (X 0) (condenserPoly0 α), Polynomial.aeval (X 0) (condenserPoly1 α d)]
  have hP_eq : P = substMatrix φK (A.map (MvPolynomial.map (algebraMap F (RatFunc F)))) := by
    refine Matrix.ext fun i j => ?_
    simp only [P, A, pairCondenser, substMatrix, Matrix.map_apply, Matrix.mul_apply, map_sum,
      map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hpoly_subst : ∀ (p : F[X]) (idx : Fin 2) (q : (RatFunc F)[X]),
        φK idx = Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F)) q →
        Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))
            ((p.map (algebraMap F (RatFunc F))).comp q) =
          MvPolynomial.aeval φK
            (MvPolynomial.map (algebraMap F (RatFunc F))
              (Polynomial.aeval (X idx : MvPolynomial (Fin 2) F) p)) := by
      intro p idx q hq
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [Polynomial.map_add, Polynomial.add_comp, map_add, hp₁, hp₂]
      | monomial e a =>
        simp only [Polynomial.map_monomial, Polynomial.monomial_comp, Polynomial.aeval_monomial,
          Polynomial.aeval_C, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.aeval_X,
          map_mul, map_pow, algebraMap_eq, MvPolynomial.aeval_C, hq]
    rw [hpoly_subst (M₀ i l) 0 (condenserPoly0 α) rfl,
      hpoly_subst (M₁ l j) 1 (condenserPoly1 α d) rfl]
  have hle : coeffSpan P ≤ baseChangeSpan (RatFunc F) (coeffSpan A) := by
    rw [hP_eq, ← coeffSpan_map_algebraMap]
    exact coeffSpan_substMatrix_le φK _
  refine le_antisymm hle ?_
  let N := (d + 1) ^ 2
  let v : Fin N → Matrix (Fin w) (Fin w) F := fun e => coeffMatrix A (radixDecode d 2 e.val)
  have hAdeg : ∀ (idx : Fin 2) (a b : Fin w), (A a b).degreeOf idx ≤ d := by
    intro idx a b
    rw [degreeOf_le_iff]
    intro m hm
    by_contra hlt
    push Not at hlt
    have hcoeff0 : (A a b).coeff m = 0 := by
      dsimp only [A]
      rw [Matrix.mul_apply, coeff_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have h0supp : M₀.map (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) a l ∈
          supported F ({0} : Set (Fin 2)) := by
        have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ supported F ({0} : Set (Fin 2)) :=
          Algebra.subset_adjoin ⟨0, Set.mem_singleton 0, rfl⟩
        rw [Matrix.map_apply, ← Subtype.coe_mk (X 0) hX, ← Polynomial.aeval_subalgebra_coe]
        exact Subtype.coe_prop _
      have h1supp : M₁.map (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F)) l b ∈
          supported F ({1} : Set (Fin 2)) := by
        have hX : (X 1 : MvPolynomial (Fin 2) F) ∈ supported F ({1} : Set (Fin 2)) :=
          Algebra.subset_adjoin ⟨1, Set.mem_singleton 1, rfl⟩
        rw [Matrix.map_apply, ← Subtype.coe_mk (X 1) hX, ← Polynomial.aeval_subalgebra_coe]
        exact Subtype.coe_prop _
      have hm_eq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
        ext t; fin_cases t <;> simp
      rw [← hm_eq, coeff_mul_add_of_disjoint (by simp) h0supp h1supp
          (fun t ht => by fin_cases t <;> simp_all) (fun t ht => by fin_cases t <;> simp_all)]
      have hc0 : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (M₀ a l)).coeff
          (Finsupp.single 0 (m 0)) = (M₀ a l).coeff (m 0) := by
        have := coeff_aeval_X_mul_of_mem_supported (S := (∅ : Set (Fin 2))) (i := 0)
          (Set.notMem_empty 0) (M₀ a l) (one_mem _) (Finsupp.single 0 (m 0))
        simpa using this
      have hc1 : (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) (M₁ l b)).coeff
          (Finsupp.single 1 (m 1)) = (M₁ l b).coeff (m 1) := by
        have := coeff_aeval_X_mul_of_mem_supported (S := (∅ : Set (Fin 2))) (i := 1)
          (Set.notMem_empty 1) (M₁ l b) (one_mem _) (Finsupp.single 1 (m 1))
        simpa using this
      rw [Matrix.map_apply, Matrix.map_apply, hc0, hc1]
      fin_cases idx
      · have hlt0 : d < m 0 := hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((h₀ a l).trans_lt hlt0), zero_mul]
      · have hlt1 : d < m 1 := hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((h₁ l b).trans_lt hlt1), mul_zero]
    exact mem_support_iff.mp hm hcoeff0
  have hv_span : Submodule.span F (Set.range v) = coeffSpan A := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact Submodule.subset_span ⟨radixDecode d 2 e.val, rfl⟩
    · rw [coeffSpan, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      by_cases hm : ∀ i, m i ≤ d
      · refine Submodule.subset_span ⟨⟨kroneckerWeight d m, kroneckerWeight_lt d hm⟩, ?_⟩
        simp only [v, radixDecode_kroneckerWeight d hm]
      · push Not at hm
        obtain ⟨i, hi⟩ := hm
        have hzero : coeffMatrix A m = 0 := Matrix.ext fun a b => by
          simp only [coeffMatrix, Matrix.map_apply, Matrix.zero_apply]
          by_contra hne
          exact not_le_of_gt hi
            ((monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hAdeg i a b))
        rw [hzero]
        exact Submodule.zero_mem _
  have hle_R : Module.finrank F (Submodule.span F (Set.range v)) ≤ R := by
    calc Module.finrank F (Submodule.span F (Set.range v))
        ≤ Module.finrank F (Matrix (Fin w) (Fin w) F) := Submodule.finrank_le _
      _ = w * w := by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
      _ ≤ R := hwR
  rw [← hv_span]
  refine baseChangeSpan_le_of_vandermonde_mem v (coeffSpan P) fun b => ?_
  let bR : Fin R := ⟨b.val, lt_of_lt_of_le b.isLt hle_R⟩
  let evalZ : MvPolynomial (Fin 1) (RatFunc F) →ₐ[RatFunc F] RatFunc F :=
    aeval (fun _ => algebraMap F (RatFunc F) (α bR))
  have hP_eval : P.map evalZ =
      ∑ e : Fin N, (RatFunc.X ^ ((b.val + 1) * e.val) : RatFunc F) •
        (v e).map (algebraMap F (RatFunc F)) := by
    refine Matrix.ext fun i j => ?_
    have hcomp : evalZ (P i j) =
        eval ![RatFunc.X ^ (b.val + 1), RatFunc.X ^ ((b.val + 1) * (d + 1))]
          (MvPolynomial.map (algebraMap F (RatFunc F)) (A i j)) := by
      rw [hP_eq, substMatrix, Matrix.map_apply, Matrix.map_apply]
      change (evalZ.comp (MvPolynomial.aeval φK)) _ = _
      rw [comp_aeval]
      simp only [aeval_eq_eval]
      refine eval₂Hom_congr rfl ?_ rfl
      funext idx
      fin_cases idx
      · have hev : evalZ (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))
            (condenserPoly0 α)) =
            (condenserPoly0 α).eval (algebraMap F (RatFunc F) (α bR)) := by
          rw [← AlgHom.comp_apply]
          have : evalZ.comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))) =
              Polynomial.aeval (algebraMap F (RatFunc F) (α bR)) := by
            apply Polynomial.algHom_ext
            simp [evalZ]
          rw [this, Polynomial.coe_aeval_eq_eval]
        change evalZ (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))
          (condenserPoly0 α)) = RatFunc.X ^ (b.val + 1)
        rw [hev, eval_condenserPoly0_node]
      · have hev : evalZ (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))
            (condenserPoly1 α d)) =
            (condenserPoly1 α d).eval (algebraMap F (RatFunc F) (α bR)) := by
          rw [← AlgHom.comp_apply]
          have : evalZ.comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))) =
              Polynomial.aeval (algebraMap F (RatFunc F) (α bR)) := by
            apply Polynomial.algHom_ext
            simp [evalZ]
          rw [this, Polynomial.coe_aeval_eq_eval]
        change evalZ (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (RatFunc F))
          (condenserPoly1 α d)) = RatFunc.X ^ ((b.val + 1) * (d + 1))
        rw [hev, eval_condenserPoly1_node]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, v, coeffMatrix]
    rw [hcomp]
    have hAsum : A i j = ∑ e : Fin N, monomial (radixDecode d 2 e.val)
        ((A i j).coeff (radixDecode d 2 e.val)) := by
      conv_lhs => rw [(A i j).as_sum]
      symm
      refine Finset.sum_bij_ne_zero (fun e _ _ => radixDecode d 2 e.val) ?_ ?_ ?_ ?_
      · intro e _ hne
        exact mem_support_iff.mpr fun h0 => hne (by rw [h0, monomial_zero])
      · intro e₁ _ _ e₂ _ _ h
        have h1 := congrArg (kroneckerWeight d) h
        rw [kroneckerWeight_radixDecode d e₁.isLt, kroneckerWeight_radixDecode d e₂.isLt] at h1
        exact Fin.ext h1
      · intro m hm _
        have hmle : ∀ idx, m idx ≤ d := fun idx =>
          (monomial_le_degreeOf idx hm).trans (hAdeg idx i j)
        refine ⟨⟨kroneckerWeight d m, kroneckerWeight_lt d hmle⟩, Finset.mem_univ _, ?_,
          radixDecode_kroneckerWeight d hmle⟩
        rw [radixDecode_kroneckerWeight d hmle]
        exact fun h0 => mem_support_iff.mp hm (by simpa using congrArg (fun p => p.coeff m) h0)
      · intro _ _ _; rfl
    conv_lhs => rw [hAsum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_comm]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul,
      ← pow_add]
    congr 1
    have hwt := kroneckerWeight_radixDecode d e.isLt
    rw [kroneckerWeight, Fin.sum_univ_two] at hwt
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hwt
    have : (bR.val + 1) * (radixDecode d 2 e.val 0 + radixDecode d 2 e.val 1 * (d + 1)) =
        (b.val + 1) * e.val := by rw [hwt]
    linarith
  rw [← hP_eval]
  let S' : Finset (Fin 1 →₀ ℕ) :=
    Finset.univ.biUnion fun ij : Fin w × Fin w => (P ij.1 ij.2).support
  have hPsum : P.map evalZ =
      ∑ m' ∈ S', (evalZ (monomial m' (1 : RatFunc F))) • coeffMatrix P m' := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coeffMatrix]
    have hsum : P i j = ∑ m' ∈ S', monomial m' ((P i j).coeff m') := by
      conv_lhs => rw [(P i j).as_sum]
      refine Finset.sum_subset
        (fun m' hm' => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hm'⟩)
        fun m' _ hm' => by rw [notMem_support_iff.mp hm', monomial_zero]
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have hsmul : monomial m' ((P i j).coeff m') =
        ((P i j).coeff m') • monomial m' (1 : RatFunc F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  rw [hPsum]
  exact Submodule.sum_mem _ fun m' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m', rfl⟩)

end LagrangeCondenser

end Cslib.Circuits.Arithmetic
