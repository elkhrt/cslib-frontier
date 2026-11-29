module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.MultiPartition
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine-permutation balanced-cut hitting over finite fields

This module proves an exact pairwise-independence second-moment bound for the affine group
`x ↦ a * x + b` (`a ∈ Fˣ, b ∈ F`) acting on a finite field `F`, and derives a deterministic
existence theorem for hitting balanced bipartitions simultaneously across a family of subsets:
given a balanced subset `X ⊆ F` (`|F| ≤ 3|X|` and `|F| ≤ 3|Xᶜ|`) and `r` subsets `B i ⊆ F`
each of cardinality `m > 4 * r + 1`, there exists an affine permutation `x ↦ a * x + b` that
maps at least one element of every `B i` into `X` and at least one element of every `B i` into
`Xᶜ`.

## Main definitions

- `CslibFrontier.Combinatorics.affinePerm`: the affine bijection `x ↦ a * x + b` on a field `F`.

## Main results

- `CslibFrontier.Combinatorics.affinePerm_zero_hits_bound`: exact Cauchy–Schwarz / Chebyshev
  upper bound on the number of affine permutations whose image of `B` is disjoint from `X`.
- `CslibFrontier.Combinatorics.exists_affinePerm_balanced_cut`: simultaneous hitting of both
  sides of a balanced bipartition `(X, Xᶜ)` across `r` blocks of size `m > 4 * r + 1`.
- `CslibFrontier.Combinatorics.exists_affinePerm_gf2_balanced_cut`: specialization to
  `GaloisField 2 k`.
-/

open Cslib.Communication.MultiPartition

namespace CslibFrontier.Combinatorics

public section

/-- The affine permutation `x ↦ a * x + b` on a field `F` for `a ∈ Fˣ` and `b ∈ F`. -/
@[expose] def affinePerm {F : Type*} [Field F] (a : Fˣ) (b : F) : F ≃ F where
  toFun x := (a : F) * x + b
  invFun y := (a⁻¹ : Fˣ) * (y - b)
  left_inv x := by simp
  right_inv y := by simp [mul_sub]

private theorem cauchy_schwarz_finset_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hZ : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
          ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      have : ∀ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := fun y => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ) =
        2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  have hleZ : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast hleZ

/-- Exact second-moment upper bound on the number of affine permutations `x ↦ a * x + b` over a
finite field `F` that map every element of `B` outside `X`. -/
theorem affinePerm_zero_hits_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B X : Finset F) (hB : 1 ≤ B.card) (hX : 1 ≤ X.card) :
    let S : Finset (Fˣ × F) := Finset.univ
    let S0 := S.filter fun p => (B.filter fun u => affinePerm p.1 p.2 u ∈ X).card = 0
    S0.card * (B.card - 1) * X.card ≤ S.card * (Fintype.card F - X.card) := by
  intro S S0
  let q := Fintype.card F
  let m := B.card
  let t := X.card
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hm_le_q : m ≤ q := Finset.card_le_univ B
  have ht_le_q : t ≤ q := Finset.card_le_univ X
  have hcardS : S.card = (q - 1) * q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units]
  let Z : Fˣ × F → ℕ := fun p => (B.filter fun u => affinePerm p.1 p.2 u ∈ X).card
  have hsum1 : ∑ p ∈ S, Z p = m * (q - 1) * t := by
    have h1 : ∀ p ∈ S, Z p = ∑ u ∈ B, if affinePerm p.1 p.2 u ∈ X then 1 else 0 := fun p _ => by
      dsimp only [Z]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ u ∈ B,
        (∑ p ∈ S, if affinePerm p.1 p.2 u ∈ X then (1 : ℕ) else 0) = (q - 1) * t := by
      intro u _
      rw [← Finset.card_filter]
      let e : {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X} ≃ Fˣ × ↥X :=
        { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨a, ⟨affinePerm a b u, h⟩⟩
          invFun := fun ⟨a, ⟨y, hy⟩⟩ =>
            ⟨⟨a, y - (a : F) * u⟩, by simp [affinePerm, hy]⟩
          left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp [affinePerm]
          right_inv := fun ⟨a, ⟨y, _⟩⟩ => by ext <;> simp [affinePerm] }
      have hfc : (S.filter fun p => affinePerm p.1 p.2 u ∈ X).card =
          Fintype.card {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X} :=
        (Fintype.card_subtype _).symm
      rw [hfc, Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, Fintype.card_coe]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  have hsum2 : ∑ p ∈ S, (Z p) ^ 2 = m * (q - 1) * t + m * (m - 1) * (t * (t - 1)) := by
    have hsq : ∀ p ∈ S, (Z p) ^ 2 =
        ∑ u ∈ B, ∑ v ∈ B,
          if affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X then 1 else 0 := by
      intro p _
      have h1 : Z p = ∑ u ∈ B, if affinePerm p.1 p.2 u ∈ X then 1 else 0 := by
        dsimp only [Z]; rw [Finset.card_filter]
      rw [sq, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : affinePerm p.1 p.2 u ∈ X <;> by_cases hv : affinePerm p.1 p.2 v ∈ X <;>
        simp [hu, hv]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap : ∑ u ∈ B, ∑ p ∈ S,
        (∑ v ∈ B, if affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X then 1 else 0) =
        ∑ u ∈ B, ∑ v ∈ B,
          ∑ p ∈ S, if affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hswap]
    have hpair : ∀ u ∈ B, ∀ v ∈ B,
        (∑ p ∈ S, if affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X then (1 : ℕ) else 0) =
          if u = v then (q - 1) * t else t * (t - 1) := by
      intro u _ v _
      rw [← Finset.card_filter]
      by_cases huv : u = v
      · subst huv
        simp only [and_self, ↓reduceIte]
        let e : {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X} ≃ Fˣ × ↥X :=
          { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨a, ⟨affinePerm a b u, h⟩⟩
            invFun := fun ⟨a, ⟨y, hy⟩⟩ => ⟨⟨a, y - (a : F) * u⟩, by simp [affinePerm, hy]⟩
            left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp [affinePerm]
            right_inv := fun ⟨a, ⟨y, _⟩⟩ => by ext <;> simp [affinePerm] }
        have hfc : (S.filter fun p => affinePerm p.1 p.2 u ∈ X).card =
            Fintype.card {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X} :=
          (Fintype.card_subtype _).symm
        rw [hfc, Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, Fintype.card_coe]
      · simp only [huv, ↓reduceIte]
        have huv_sub : u - v ≠ 0 := sub_ne_zero.mpr huv
        let e : {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X} ≃
            {xy : ↥X × ↥X // (xy.1 : F) ≠ (xy.2 : F)} :=
          { toFun := fun ⟨⟨a, b⟩, h⟩ =>
              ⟨⟨⟨affinePerm a b u, h.1⟩, ⟨affinePerm a b v, h.2⟩⟩,
                fun heq => huv ((affinePerm a b).injective heq)⟩
            invFun := fun ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, hne⟩ =>
              let a0 : F := (y₁ - y₂) / (u - v)
              have ha0 : a0 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) huv_sub
              let a : Fˣ := Units.mk0 a0 ha0
              let b : F := y₁ - a0 * u
              ⟨⟨a, b⟩,
                by
                  change a0 * u + (y₁ - a0 * u) ∈ X ∧ a0 * v + (y₁ - a0 * u) ∈ X
                  refine ⟨by simpa using hy₁, ?_⟩
                  have hval : a0 * v + (y₁ - a0 * u) = y₂ := by
                    dsimp only [a0]
                    field_simp [huv_sub]
                    ring
                  rwa [hval]⟩
            left_inv := fun ⟨⟨a, b⟩, _⟩ => by
              ext
              · change ((a : F) * u + b - ((a : F) * v + b)) / (u - v) = (a : F)
                field_simp [huv_sub]; ring
              · change (a : F) * u + b -
                  ((a : F) * u + b - ((a : F) * v + b)) / (u - v) * u = b
                field_simp [huv_sub]; ring
            right_inv := fun ⟨⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩, hne⟩ => by
              ext
              · change (y₁ - y₂) / (u - v) * u + (y₁ - (y₁ - y₂) / (u - v) * u) = y₁
                ring
              · change (y₁ - y₂) / (u - v) * v + (y₁ - (y₁ - y₂) / (u - v) * u) = y₂
                field_simp [huv_sub]; ring }
        have hfc : (S.filter fun p => affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X).card =
            Fintype.card {p : Fˣ × F // affinePerm p.1 p.2 u ∈ X ∧ affinePerm p.1 p.2 v ∈ X} :=
          (Fintype.card_subtype _).symm
        rw [hfc, Fintype.card_congr e]
        have hoff : Fintype.card {xy : ↥X × ↥X // (xy.1 : F) ≠ (xy.2 : F)} = t * (t - 1) := by
          rw [Fintype.card_subtype]
          have hcomp : (Finset.univ.filter fun xy : ↥X × ↥X => (xy.1 : F) ≠ (xy.2 : F)).card +
              (Finset.univ.filter fun xy : ↥X × ↥X => ¬ (xy.1 : F) ≠ (xy.2 : F)).card =
              (Finset.univ : Finset (↥X × ↥X)).card :=
            Finset.card_filter_add_card_filter_not _
          have hdiag : (Finset.univ.filter fun xy : ↥X × ↥X => ¬ (xy.1 : F) ≠ (xy.2 : F)).card =
              t := by
            let ed : {xy : ↥X × ↥X // ¬ (xy.1 : F) ≠ (xy.2 : F)} ≃ ↥X :=
              { toFun := fun ⟨xy, _⟩ => xy.1
                invFun := fun x => ⟨⟨x, x⟩, not_not.mpr rfl⟩
                left_inv := fun ⟨⟨x, y⟩, h⟩ => by
                  have : x = y := Subtype.ext (not_not.mp h)
                  subst this; rfl
                right_inv := fun _ => rfl }
            have h1 : (Finset.univ.filter fun xy : ↥X × ↥X => ¬ (xy.1 : F) ≠ (xy.2 : F)).card =
                Fintype.card {xy : ↥X × ↥X // ¬ (xy.1 : F) ≠ (xy.2 : F)} :=
              (Fintype.card_subtype _).symm
            rw [h1, Fintype.card_congr ed, Fintype.card_coe]
          have htot : (Finset.univ : Finset (↥X × ↥X)).card = t * t := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
          have hmul : t * (t - 1) + t = t * t := by
            cases t with
            | zero => simp
            | succ t' => simp [Nat.mul_succ]
          omega
        exact hoff
    have hsplit : ∑ u ∈ B, ∑ v ∈ B, (if u = v then (q - 1) * t else t * (t - 1)) =
        m * (q - 1) * t + m * (m - 1) * (t * (t - 1)) := by
      have hinner : ∀ u ∈ B, ∑ v ∈ B, (if u = v then (q - 1) * t else t * (t - 1)) =
          (q - 1) * t + (m - 1) * (t * (t - 1)) := by
        intro u hu
        rw [← Finset.add_sum_erase B _ hu]
        simp only [↓reduceIte]
        have herase : ∑ v ∈ B.erase u, (if u = v then (q - 1) * t else t * (t - 1)) =
            ∑ _v ∈ B.erase u, t * (t - 1) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          simp [hne]
        rw [herase, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_add]
      ring
    rw [← hsplit]
    exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpair u hu v hv
  let Spos := S.filter fun p => ¬ Z p = 0
  have hpart : S0.card + Spos.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p => Z p = 0)
  have hsum1_pos : ∑ p ∈ Spos, Z p = ∑ p ∈ S, Z p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : Z p = 0 <;> simp [h]
  have hsum2_pos : ∑ p ∈ Spos, (Z p) ^ 2 = ∑ p ∈ S, (Z p) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : Z p = 0 <;> simp [h]
  have hcs := cauchy_schwarz_finset_nat Spos Z
  rw [hsum1_pos, hsum2_pos, hsum1, hsum2] at hcs
  have hfact : m * (q - 1) * t + m * (m - 1) * (t * (t - 1)) =
      m * t * ((q - m) + (m - 1) * t) := by
    have hqZ : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hmZ : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
    have htZ : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Nat.cast_sub (by omega)
    have hqmZ : ((q - m : ℕ) : ℤ) = (q : ℤ) - (m : ℤ) := Nat.cast_sub hm_le_q
    zify [hqZ, hmZ, htZ, hqmZ]; ring
  rw [hfact] at hcs
  have hmt_pos : 0 < m * t := Nat.mul_pos (by omega) (by omega)
  have hcs' : m * t * (m * (q - 1) ^ 2 * t) ≤ m * t * (Spos.card * ((q - m) + (m - 1) * t)) := by
    have hlhs : (m * (q - 1) * t) ^ 2 = m * t * (m * (q - 1) ^ 2 * t) := by ring
    have hrhs : Spos.card * (m * t * ((q - m) + (m - 1) * t)) =
        m * t * (Spos.card * ((q - m) + (m - 1) * t)) := by ring
    rw [← hlhs, ← hrhs]
    exact hcs
  have hred : m * (q - 1) ^ 2 * t ≤ Spos.card * ((q - m) + (m - 1) * t) :=
    Nat.le_of_mul_le_mul_left hcs' hmt_pos
  have halg : S0.card * ((q - m) + (m - 1) * t) ≤ (q - 1) * (q - m) * (q - t) := by
    have hSpos : (Spos.card : ℤ) = (S.card : ℤ) - (S0.card : ℤ) := by omega
    have hredZ : (m : ℤ) * ((q - 1 : ℕ) : ℤ) ^ 2 * (t : ℤ) ≤
        ((S.card : ℤ) - (S0.card : ℤ)) * (((q - m : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) * (t : ℤ)) := by
      rw [← hSpos]; exact_mod_cast hred
    have hqZ : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hmZ : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
    have hqmZ : ((q - m : ℕ) : ℤ) = (q : ℤ) - (m : ℤ) := Nat.cast_sub hm_le_q
    have hqtZ : ((q - t : ℕ) : ℤ) = (q : ℤ) - (t : ℤ) := Nat.cast_sub ht_le_q
    have hSZ : (S.card : ℤ) = ((q : ℤ) - 1) * (q : ℤ) := by rw [hcardS]; push_cast [hqZ]; ring
    have hgoalZ : (S0.card : ℤ) * (((q - m : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) * (t : ℤ)) ≤
        ((q - 1 : ℕ) : ℤ) * ((q - m : ℕ) : ℤ) * ((q - t : ℕ) : ℤ) := by
      rw [hqZ, hmZ, hqmZ] at hredZ ⊢
      rw [hqtZ]
      rw [hSZ] at hredZ
      linarith
    exact_mod_cast hgoalZ
  have hstep1 : S0.card * ((m - 1) * t) ≤ S0.card * ((q - m) + (m - 1) * t) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hstep2 : (q - 1) * (q - m) * (q - t) ≤ S.card * (q - t) := by
    rw [hcardS]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le q m))
  calc S0.card * (m - 1) * t
      = S0.card * ((m - 1) * t) := by ring
    _ ≤ S.card * (q - t) := hstep1.trans (halg.trans hstep2)

/-- Over any finite field `F`, given a balanced subset `X : Finset F` (`|F| ≤ 3|X|` and
`|F| ≤ 3|Xᶜ|`) and `r` subsets `B i ⊆ F` each of size `m > 4 * r + 1`, there exists an affine
permutation `affinePerm a b` (`a ∈ Fˣ, b ∈ F`) that maps at least one element of every `B i`
into `X` and at least one element of every `B i` into `Xᶜ`. -/
theorem exists_affinePerm_balanced_cut {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {X : Finset F} (hX : IsBalanced X) {r m : ℕ} (B : Fin r → Finset F)
    (hB : ∀ i, (B i).card = m) (hm : 4 * r + 1 < m) :
    ∃ (a : Fˣ) (b : F), ∀ i : Fin r,
      (∃ u ∈ B i, affinePerm a b u ∈ X) ∧ (∃ v ∈ B i, affinePerm a b v ∉ X) := by
  let S : Finset (Fˣ × F) := Finset.univ
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hX_pos : 1 ≤ X.card := by have := hX.1; omega
  have hXc_pos : 1 ≤ Xᶜ.card := by have := hX.2; omega
  let badX (i : Fin r) : Finset (Fˣ × F) :=
    S.filter fun p => (B i |>.filter fun u => affinePerm p.1 p.2 u ∈ X).card = 0
  let badXc (i : Fin r) : Finset (Fˣ × F) :=
    S.filter fun p => (B i |>.filter fun u => affinePerm p.1 p.2 u ∈ Xᶜ).card = 0
  have hbadX : ∀ i : Fin r, (badX i).card * (m - 1) ≤ 2 * S.card := by
    intro i
    have hb := affinePerm_zero_hits_bound (B i) X (by rw [hB i]; omega) hX_pos
    rw [hB i] at hb
    have hcomp : Fintype.card F - X.card ≤ 2 * X.card := by have := hX.1; omega
    have h1 : (badX i).card * (m - 1) * X.card ≤ (2 * S.card) * X.card := by
      calc (badX i).card * (m - 1) * X.card
          ≤ S.card * (Fintype.card F - X.card) := hb
        _ ≤ S.card * (2 * X.card) := Nat.mul_le_mul_left _ hcomp
        _ = (2 * S.card) * X.card := by ring
    exact Nat.le_of_mul_le_mul_right h1 hX_pos
  have hbadXc : ∀ i : Fin r, (badXc i).card * (m - 1) ≤ 2 * S.card := by
    intro i
    have hb := affinePerm_zero_hits_bound (B i) Xᶜ (by rw [hB i]; omega) hXc_pos
    rw [hB i] at hb
    have hcomp : Fintype.card F - Xᶜ.card ≤ 2 * Xᶜ.card := by have := hX.2; omega
    have h1 : (badXc i).card * (m - 1) * Xᶜ.card ≤ (2 * S.card) * Xᶜ.card := by
      calc (badXc i).card * (m - 1) * Xᶜ.card
          ≤ S.card * (Fintype.card F - Xᶜ.card) := hb
        _ ≤ S.card * (2 * Xᶜ.card) := Nat.mul_le_mul_left _ hcomp
        _ = (2 * S.card) * Xᶜ.card := by ring
    exact Nat.le_of_mul_le_mul_right h1 hXc_pos
  let badAll : Finset (Fˣ × F) := Finset.univ.biUnion fun i => badX i ∪ badXc i
  have hbadAll_le : badAll.card * (m - 1) ≤ 4 * r * S.card := by
    have h1 : badAll.card ≤ ∑ i : Fin r, (badX i ∪ badXc i).card := Finset.card_biUnion_le
    have h2 : (∑ i : Fin r, (badX i ∪ badXc i).card) * (m - 1) ≤
        ∑ i : Fin r, 4 * S.card := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : (badX i ∪ badXc i).card ≤ (badX i).card + (badXc i).card := Finset.card_union_le _ _
      have hx := hbadX i
      have hxc := hbadXc i
      calc (badX i ∪ badXc i).card * (m - 1)
          ≤ ((badX i).card + (badXc i).card) * (m - 1) := Nat.mul_le_mul_right _ hu
        _ = (badX i).card * (m - 1) + (badXc i).card * (m - 1) := Nat.add_mul _ _ _
        _ ≤ 2 * S.card + 2 * S.card := Nat.add_le_add hx hxc
        _ = 4 * S.card := by ring
    have h3 : (∑ _i : Fin r, 4 * S.card) = 4 * r * S.card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    exact (Nat.mul_le_mul_right _ h1).trans (h2.trans (le_of_eq h3))
  have hS_pos : 0 < S.card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units]
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact Nat.mul_pos (by omega) hq_pos
  have hlt : badAll.card < S.card := by
    have hmul : badAll.card * (m - 1) < S.card * (m - 1) := by
      calc badAll.card * (m - 1) ≤ 4 * r * S.card := hbadAll_le
        _ < (m - 1) * S.card := Nat.mul_lt_mul_of_pos_right (by omega) hS_pos
        _ = S.card * (m - 1) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hne : (S \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  have hnot_bad : (a, b) ∉ badAll := (Finset.mem_sdiff.mp hab).2
  refine ⟨a, b, fun i => ?_⟩
  have hnotX : (a, b) ∉ badX i := fun h =>
    hnot_bad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩)
  have hnotXc : (a, b) ∉ badXc i := fun h =>
    hnot_bad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩)
  have hposX : 0 < ((B i).filter fun u => affinePerm a b u ∈ X).card := by
    by_contra h0
    apply hnotX
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only; omega
  have hposXc : 0 < ((B i).filter fun u => affinePerm a b u ∈ Xᶜ).card := by
    by_contra h0
    apply hnotXc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hposX
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hposXc
  exact ⟨⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩,
    ⟨v, (Finset.mem_filter.mp hv).1, Finset.mem_compl.mp (Finset.mem_filter.mp hv).2⟩⟩

/-- Specialization of `exists_affinePerm_balanced_cut` to `GF(2^k)` (`GaloisField 2 k`). -/
theorem exists_affinePerm_gf2_balanced_cut (k : ℕ) [Fintype (GaloisField 2 k)]
    [DecidableEq (GaloisField 2 k)]
    {X : Finset (GaloisField 2 k)} (hX : IsBalanced X) {r m : ℕ}
    (B : Fin r → Finset (GaloisField 2 k)) (hB : ∀ i, (B i).card = m) (hm : 4 * r + 1 < m) :
    ∃ (a : (GaloisField 2 k)ˣ) (b : GaloisField 2 k), ∀ i : Fin r,
      (∃ u ∈ B i, affinePerm a b u ∈ X) ∧ (∃ v ∈ B i, affinePerm a b v ∉ X) :=
  exists_affinePerm_balanced_cut hX B hB hm

end

end CslibFrontier.Combinatorics
