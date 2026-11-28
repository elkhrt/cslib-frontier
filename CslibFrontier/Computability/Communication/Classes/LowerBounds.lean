/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Classes.Inclusions
public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fooling-set, matrix-rank, discrepancy, and unbiased-rectangle lower bounds

This module formalizes four rectangular lower-bound engines and applies them to separate major
communication complexity classes:

1. **Fooling sets**: partial-problem fooling sets (`IsPartialFoolingSet`), equivalence with
   `Cslib.Communication.IsFoolingSet` on total functions, lower bounds for `NP^cc`, `coNP^cc`, and
   `P^cc`, and benchmark separations on equality (`EQ_n`), non-equality (`NEQ_n`), set
   intersection (`INTER_n`), set disjointness (`DISJ_n`), and unambiguous intersection
   (`Unambig-Inter_n`), together with a two-bit inner-product hashing `RP^cc` protocol for `NEQ_n`.
2. **Matrix rank**: rectangle-hit matrix rank upper bounds over arbitrary fields, yielding the
   `UP^cc` rank lower bound over every field and the `⊕P^cc` rank lower bound over `GF(2)`.
   Applications establish `RP^cc ⊈ ⊕P^cc`, `FewP_n^cc ⊈ UP^cc`, a constant-ambiguity `FewP_2^cc` vs
   `UP^cc` separation on 2-element subsets paired with the quadratic rank converse
   `rank_ℚ(M_F) ≤ 2^k + 2^(2k)`, an exponential `US^cc(NEQ_n) ≥ n` lower bound (`RP^cc ⊈ US^cc`,
   `coDP^cc ⊈ US^cc`), and the partial-problem separation on `Which-EQ_m`
   (`ZPP^cc ∩ NP^cc ∩ coNP^cc ⊈ ⊕P^cc ∪ UP^cc`).
3. **Discrepancy**: signed-correlation bounds for `BPP^cc` and `PP^cc` (with a direct bridge to
   `Cslib.Communication.discrepancy`) and Hadamard orthogonality for inner product modulo 2
   (`IP_n`), establishing `⊕P^cc ⊈ PP^cc ∪ BPP^cc`.
4. **Unbiased-rectangle peeling**: greedy rectangle peeling for `UPostBPP_□^cc` under product
   reference measures, separating `⊕P^cc ⊈ UPostBPP_□^cc` unconditionally via `IP_{2m}`, together
   with the `PP^cc` upper bound, middle-layer binomial ratio, balanced-subrectangle packing
   criterion, and unconditional `t = 0` non-vacuity witness for composed majority `MAJ ∘ IP`.

## Main definitions

* `Cslib.Communication.Classes.IsPartialFoolingSet`: fooling sets for partial communication
  problems.
* `Cslib.Communication.Classes.eqFunc`, `neqFunc`, `interFunc`, `disjFunc`, `unambigInterProb`,
  `ip2Func`, `pairNeqFunc`, `whichEqProb`, `confMajFunc`: canonical benchmark communication
  problems.
* `Cslib.Communication.Classes.rectHitMatrix`, `rectMass`, `rectDisc`, `rectBitMass`,
  `IsMuUnbiased`, `HasBalancedSubrectPacking`: matrix and measure-theoretic lower-bound objects.

## Main results

* `Cslib.Communication.Classes.foolingSet_np_conp_det_lb`,
  `Cslib.Communication.Classes.eq_and_disj_fooling_sets`,
  `Cslib.Communication.Classes.neq_rp_two_bits`.
* `Cslib.Communication.Classes.up_and_parityP_rank_lb`,
  `Cslib.Communication.Classes.neqMatrix_full_rank_rat_and_zmod2`,
  `Cslib.Communication.Classes.fewP2_vs_up_separation_and_quadratic_converse`,
  `Cslib.Communication.Classes.us_neq_rank_lb`,
  `Cslib.Communication.Classes.whichEq_zpp_vs_parityP_and_up`.
* `Cslib.Communication.Classes.discrepancy_bpp_and_pp_lb`,
  `Cslib.Communication.Classes.ip2_discrepancy_and_parityP_vs_pp_separation`.
* `Cslib.Communication.Classes.upostBPPRect_unbiased_peeling_lb`,
  `Cslib.Communication.Classes.ip2_parityP_vs_upostBPPRect_separation`,
  `Cslib.Communication.Classes.confMaj_pp_upper`,
  `Cslib.Communication.Classes.confMaj_t0_unconditional_packing_witness`.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open scoped BigOperators Matrix
open Cslib.Communication

/-! ## Bit-flipping, sign, and matrix-rank utilities -/

/-- Flip coordinate `i₀` of a bit string `x : BitString n`. -/
def flipBit {n : ℕ} (x : BitString n) (i₀ : Fin n) : BitString n :=
  fun i => if i = i₀ then !(x i) else x i

@[simp]
theorem flipBit_self {n : ℕ} (x : BitString n) (i₀ : Fin n) :
    flipBit x i₀ i₀ = !(x i₀) := by
  simp [flipBit]

@[simp]
theorem flipBit_ne {n : ℕ} (x : BitString n) {i i₀ : Fin n} (h : i ≠ i₀) :
    flipBit x i₀ i = x i := by
  simp [flipBit, h]

@[simp]
theorem flipBit_involutive {n : ℕ} (x : BitString n) (i₀ : Fin n) :
    flipBit (flipBit x i₀) i₀ = x := by
  funext i
  by_cases h : i = i₀
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem signVal_not (b : Bool) : BitString.signVal (!b) = -BitString.signVal b := by
  cases b <;> simp [BitString.signVal]

theorem signVal_xor (a b : Bool) :
    BitString.signVal (xor a b) = BitString.signVal a * BitString.signVal b := by
  cases a <;> cases b <;> simp [BitString.signVal]

/-- A sum of `m` rank-one outer products over a commutative ring with the strong rank condition has
matrix rank at most `m`. -/
theorem monomial_sum_matrix_rank_le {K X Y : Type} [CommRing K] [StrongRankCondition K]
    [Fintype Y] (m : ℕ) (u : Fin m → X → K) (v : Fin m → Y → K) :
    (Matrix.of fun x y => ∑ i : Fin m, u i x * v i y).rank ≤ m := by
  let A : Matrix X (Fin m) K := Matrix.of fun x i => u i x
  let B : Matrix (Fin m) Y K := Matrix.of fun i y => v i y
  have hmul : (Matrix.of fun x y => ∑ i : Fin m, u i x * v i y) = A * B := by
    ext x y
    simp [A, B, Matrix.mul_apply]
  rw [hmul]
  calc
    (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_width A
    _ = m := Fintype.card_fin m

/-- Every rank-one outer product matrix has rank at most `1`. -/
theorem outer_prod_rank_le_one {K X Y : Type} [CommRing K] [StrongRankCondition K] [Fintype Y]
    (u : X → K) (v : Y → K) :
    (Matrix.of fun x y => u x * v y).rank ≤ 1 := by
  have heq : (Matrix.of fun x y => u x * v y) =
      Matrix.of fun x y => ∑ _ : Fin 1, u x * v y := by
    ext x y; simp
  rw [heq]
  exact monomial_sum_matrix_rank_le 1 (fun _ => u) (fun _ => v)

/-- Reindexing rows and columns does not increase matrix rank. -/
theorem submatrix_rank_le {K X Y X' Y' : Type} [CommRing K] [StrongRankCondition K]
    [Finite X] [Fintype Y] [Fintype Y']
    (M : Matrix X Y K) (f : X' → X) (g : Y' → Y) :
    (Matrix.of fun x' y' => M (f x') (g y')).rank ≤ M.rank := by
  classical
  have := Fintype.ofFinite X
  let L : Matrix X' X K := Matrix.of fun x' x => if x = f x' then 1 else 0
  let R : Matrix Y Y' K := Matrix.of fun y y' => if y = g y' then 1 else 0
  have hmul : (Matrix.of fun x' y' => M (f x') (g y')) = (L * M) * R := by
    ext x' y'
    simp [L, R, Matrix.mul_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)

/-! ##. Fooling-set engine and benchmark functions -/

/-- A finite set `S ⊆ X × Y` is a `b`-fooling set for a partial problem `F : CommProb X Y` if
every `(x, y) ∈ S` is a valid `b`-input of `F` and for every distinct pair `p₁ ≠ p₂` in `S`, at
least one cross-corner `(p₁.1, p₂.2)` or `(p₂.1, p₁.2)` is a valid `(!b)`-input of `F`. -/
def IsPartialFoolingSet {X Y : Type} (F : CommProb X Y) (b : Bool) (S : Finset (X × Y)) : Prop :=
  (∀ p ∈ S, F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b) ∧
  (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
    (F.dom p₁.1 p₂.2 = true ∧ F.val p₁.1 p₂.2 = !b) ∨
    (F.dom p₂.1 p₁.2 = true ∧ F.val p₂.1 p₁.2 = !b))

/-- On total Boolean functions, `IsPartialFoolingSet` agrees with
`Cslib.Communication.IsFoolingSet`. -/
theorem isPartialFoolingSet_ofTotal_iff {X Y : Type} (F : X → Y → Bool) (b : Bool)
    (S : Finset (X × Y)) :
    IsPartialFoolingSet (CommProb.ofTotal F) b S ↔ Communication.IsFoolingSet F b S := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => (h1 p hp).2, fun p₁ hp₁ p₂ hp₂ h12 h21 => ?_⟩
    by_contra hne
    rcases h2 p₁ hp₁ p₂ hp₂ hne with ⟨_, hv⟩ | ⟨_, hv⟩
    · dsimp only [CommProb.ofTotal] at hv
      rw [h12] at hv; cases b <;> cases hv
    · dsimp only [CommProb.ofTotal] at hv
      rw [h21] at hv; cases b <;> cases hv
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ⟨rfl, h1 p hp⟩, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
    by_cases h12 : F p₁.1 p₂.2 = b
    · right
      refine ⟨rfl, ?_⟩
      dsimp only [CommProb.ofTotal]
      have h21 : F p₂.1 p₁.2 ≠ b := fun h => hne (h2 p₁ hp₁ p₂ hp₂ h12 h)
      cases b <;> cases h : F p₂.1 p₁.2 <;> simp_all
    · left
      refine ⟨rfl, ?_⟩
      dsimp only [CommProb.ofTotal]
      cases b <;> cases h : F p₁.1 p₂.2 <;> simp_all

/-- **Fooling-set lower-bound engine**: every `true`-fooling set bounds `NP^cc` covers from below,
every `false`-fooling set bounds `coNP^cc` covers from below, and every `b`-fooling set bounds
deterministic `P^cc` protocols from below. -/
theorem foolingSet_np_conp_det_lb {X Y : Type} [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] (F : CommProb X Y) :
    (∀ {k : ℕ} (PiFam : RectFamily X Y k) (S : Finset (X × Y)),
      IsPartialFoolingSet F true S → ComputesNP PiFam F → S.card ≤ 2 ^ k) ∧
    (∀ {k : ℕ} (PiFam : RectFamily X Y k) (S : Finset (X × Y)),
      IsPartialFoolingSet F false S → ComputesCoNP PiFam F → S.card ≤ 2 ^ k) ∧
    (∀ (P : Protocol X Y Bool) (b : Bool) (S : Finset (X × Y)),
      IsPartialFoolingSet F b S → ComputesDet P F → S.card ≤ 2 ^ P.depth) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hnp : ∀ {k : ℕ} (G : CommProb X Y) (PiFam : RectFamily X Y k) (S : Finset (X × Y)),
      IsPartialFoolingSet G true S → ComputesNP PiFam G → S.card ≤ 2 ^ k := by
    intro k G PiFam S hFool hNP
    have hex_w : ∀ p ∈ S, ∃ w : Fin (2 ^ k), (PiFam.rects w).mem p.1 p.2 = true := by
      intro p hp
      rcases hFool.1 p hp with ⟨hdom, hval⟩
      have h := hNP p.1 p.2 hdom
      rw [hval, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card] at h
      rcases h with ⟨w, hw⟩
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    let pickW : (p : X × Y) → p ∈ S → Fin (2 ^ k) := fun p hp => Classical.choose (hex_w p hp)
    have hpick : ∀ p (hp : p ∈ S), (PiFam.rects (pickW p hp)).mem p.1 p.2 = true :=
      fun p hp => Classical.choose_spec (hex_w p hp)
    have hinj : S.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : p ∈ S then pickW p hp else ⟨0, Nat.two_pow_pos k⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      have hp₁' : p₁ ∈ S := hp₁
      have hp₂' : p₂ ∈ S := hp₂
      dsimp only at heq
      simp only [hp₁', hp₂', ↓reduceDIte] at heq
      by_contra hne
      let w := pickW p₁ hp₁'
      have hm1 : (PiFam.rects w).mem p₁.1 p₁.2 = true := hpick p₁ hp₁'
      have hm2 : (PiFam.rects w).mem p₂.1 p₂.2 = true := by
        dsimp [w]; rw [heq]; exact hpick p₂ hp₂'
      simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm1 hm2
      rcases hFool.2 p₁ hp₁' p₂ hp₂' hne with ⟨hd12, hv12⟩ | ⟨hd21, hv21⟩
      · have hcross : (PiFam.rects w).mem p₁.1 p₂.2 = true := by simp [CommRect.mem, hm1.1, hm2.2]
        have hc1 : 1 ≤ PiFam.hitCount p₁.1 p₂.2 := Finset.one_le_card.mpr ⟨w, by simp [hcross]⟩
        have h := hNP p₁.1 p₂.2 hd12
        simp [hc1, hv12] at h
      · have hcross : (PiFam.rects w).mem p₂.1 p₁.2 = true := by simp [CommRect.mem, hm2.1, hm1.2]
        have hc1 : 1 ≤ PiFam.hitCount p₂.1 p₁.2 := Finset.one_le_card.mpr ⟨w, by simp [hcross]⟩
        have h := hNP p₂.1 p₁.2 hd21
        simp [hc1, hv21] at h
    simpa using hinj
  refine ⟨fun PiFam S hf hc => hnp F PiFam S hf hc, fun PiFam S hf hc => ?_,
    fun P b S hf hdet => ?_⟩
  · have hf_neg : IsPartialFoolingSet F.neg true S := by
      refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
      · rcases hf.1 p hp with ⟨hd, hv⟩; simp [CommProb.neg, hd, hv]
      · rcases hf.2 p₁ hp₁ p₂ hp₂ hne with ⟨hd, hv⟩ | ⟨hd, hv⟩
        · exact Or.inl ⟨hd, by simp [CommProb.neg, hv]⟩
        · exact Or.inr ⟨hd, by simp [CommProb.neg, hv]⟩
    exact hnp F.neg PiFam S hf_neg hc
  · cases b
    · have hup := det_to_up (P := P.map Bool.not) (F := F.neg) (fun x y hdom => by
        simp [CommProb.neg, hdet x y hdom])
      have hNP_neg : ComputesNP (detToRectFamily (P.map Bool.not)) F.neg :=
        (fewP_to_np_and_sharpness _ _).1 (up_to_fewP (by omega : 1 ≤ 1) hup)
      have hf_neg : IsPartialFoolingSet F.neg true S := by
        refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
        · rcases hf.1 p hp with ⟨hd, hv⟩; simp [CommProb.neg, hd, hv]
        · rcases hf.2 p₁ hp₁ p₂ hp₂ hne with ⟨hd, hv⟩ | ⟨hd, hv⟩
          · exact Or.inl ⟨hd, by simp [CommProb.neg, hv]⟩
          · exact Or.inr ⟨hd, by simp [CommProb.neg, hv]⟩
      have hle := hnp F.neg _ S hf_neg hNP_neg
      simpa [Protocol.depth_map] using hle
    · have hNP : ComputesNP (detToRectFamily P) F :=
        (fewP_to_np_and_sharpness _ _).1 (up_to_fewP (by omega : 1 ≤ 1) (det_to_up hdet))
      exact hnp F (detToRectFamily P) S hf hNP

/-- Two-party equality `EQ_n(x, y) := decide (x = y)`. -/
def eqFunc (n : ℕ) (x y : BitString n) : Bool :=
  decide (x = y)

/-- Two-party non-equality `NEQ_n(x, y) := decide (x ≠ y)`. -/
def neqFunc (n : ℕ) (x y : BitString n) : Bool :=
  decide (x ≠ y)

/-- Two-party set intersection `INTER_n(x, y) := decide (∃ i, x i ∧ y i)`. -/
def interFunc (n : ℕ) (x y : BitString n) : Bool :=
  decide (∃ i : Fin n, x i = true ∧ y i = true)

/-- Two-party set disjointness `DISJ_n(x, y) := !(INTER_n(x, y))`. -/
def disjFunc (n : ℕ) (x y : BitString n) : Bool :=
  !(interFunc n x y)

/-- Unambiguous set intersection promise problem (`|x ∩ y| ≤ 1`). -/
def unambigInterProb (n : ℕ) : CommProb (BitString n) (BitString n) where
  dom := fun x y => decide ((Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card ≤ 1)
  val := interFunc n

/-- Two-party inner product modulo 2 `IP_n(x, y) := (∑_i x_i y_i) mod 2`. -/
def ip2Func (n : ℕ) (x y : BitString n) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card % 2 = 1)

/-- Diagonal `2^n`-element fooling set for `EQ_n` and `NEQ_n`, and antidiagonal `2^n`-element
fooling set for `DISJ_n` and `INTER_n`. -/
theorem eq_and_disj_fooling_sets (n : ℕ) :
    let diag : Finset (BitString n × BitString n) :=
      (Finset.univ : Finset (BitString n)).image (fun x => (x, x))
    let anti : Finset (BitString n × BitString n) :=
      (Finset.univ : Finset (BitString n)).image (fun x => (x, fun i => !(x i)))
    diag.card = 2 ^ n ∧
    IsPartialFoolingSet (CommProb.ofTotal (eqFunc n)) true diag ∧
    IsPartialFoolingSet (CommProb.ofTotal (neqFunc n)) false diag ∧
    anti.card = 2 ^ n ∧
    IsPartialFoolingSet (CommProb.ofTotal (disjFunc n)) true anti ∧
    IsPartialFoolingSet (CommProb.ofTotal (interFunc n)) false anti := by
  intro diag anti
  have hdiag_card : diag.card = 2 ^ n := by
    dsimp [diag]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hanti_card : anti.card = 2 ^ n := by
    dsimp [anti]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hdiag_eq : IsPartialFoolingSet (CommProb.ofTotal (eqFunc n)) true diag := by
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      simp [CommProb.ofTotal, eqFunc]
    · rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
      have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      exact Or.inl ⟨rfl, decide_eq_false hxne⟩
  have hdiag_neq : IsPartialFoolingSet (CommProb.ofTotal (neqFunc n)) false diag := by
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      simp [CommProb.ofTotal, neqFunc]
    · rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
      have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      exact Or.inl ⟨rfl, decide_eq_true hxne⟩
  have hanti_inter : IsPartialFoolingSet (CommProb.ofTotal (interFunc n)) false anti := by
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      simp only [CommProb.ofTotal, interFunc, true_and, decide_eq_false_iff_not, not_exists]
      rintro i ⟨h1, h2⟩
      rw [h1] at h2
      cases h2
    · rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
      have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      have hex_diff : ∃ i : Fin n, x₁ i ≠ x₂ i := by
        by_contra hno; push Not at hno; exact hxne (funext hno)
      rcases hex_diff with ⟨i, hi⟩
      cases hx1 : x₁ i <;> cases hx2 : x₂ i
      · exact absurd (hx1.trans hx2.symm) hi
      · right
        refine ⟨rfl, ?_⟩
        dsimp only [CommProb.ofTotal, interFunc]
        exact decide_eq_true ⟨i, hx2, by rw [hx1]; rfl⟩
      · left
        refine ⟨rfl, ?_⟩
        dsimp only [CommProb.ofTotal, interFunc]
        exact decide_eq_true ⟨i, hx1, by rw [hx2]; rfl⟩
      · exact absurd (hx1.trans hx2.symm) hi
  have hanti_disj : IsPartialFoolingSet (CommProb.ofTotal (disjFunc n)) true anti := by
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
    · rcases hanti_inter.1 p hp with ⟨_, hv⟩
      exact ⟨rfl, by dsimp only [CommProb.ofTotal, disjFunc] at hv ⊢; rw [hv]; rfl⟩
    · rcases hanti_inter.2 p₁ hp₁ p₂ hp₂ hne with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact Or.inl ⟨rfl, by dsimp only [CommProb.ofTotal, disjFunc] at hv ⊢; rw [hv]; rfl⟩
      · exact Or.inr ⟨rfl, by dsimp only [CommProb.ofTotal, disjFunc] at hv ⊢; rw [hv]; rfl⟩
  exact ⟨hdiag_card, hdiag_eq, hdiag_neq, hanti_card, hanti_disj, hanti_inter⟩

/-- Explicit `2n`-rectangle witness family for `NEQ_n` (`FewP_n^cc`, `NP^cc`) and `EQ_n`
(`coNP^cc`). -/
def neqRectFamily {n k : ℕ} (hk : 2 * n ≤ 2 ^ k) : RectFamily (BitString n) (BitString n) k where
  rects := fun w =>
    if hw : w.val < 2 * n then
      let i : Fin n :=
        ⟨w.val / 2, Eq.mp (congrArg (fun _ => w.val / 2 < n) (eq_true hk)) (by omega)⟩
      let b : Bool := decide (w.val % 2 = 1)
      ⟨Finset.univ.filter (fun x => x i = b), Finset.univ.filter (fun y => y i = !b)⟩
    else
      CommRect.empty _ _

/-- Explicit `n`-rectangle witness family for `INTER_n` (`NP^cc`), `DISJ_n` (`coNP^cc`),
`Unambig-Inter_n` (`UP^cc`), and `IP_n` (`⊕P^cc`). -/
def interRectFamily {n k : ℕ} (hk : n ≤ 2 ^ k) : RectFamily (BitString n) (BitString n) k where
  rects := fun w =>
    if hw : w.val < n then
      let i : Fin n := ⟨w.val, Eq.mp (congrArg (fun _ => w.val < n) (eq_true hk)) hw⟩
      ⟨Finset.univ.filter (fun x => x i = true), Finset.univ.filter (fun y => y i = true)⟩
    else
      CommRect.empty _ _

theorem neq_and_inter_rectFamily_specs {n k : ℕ} :
    (∀ hk : 2 * n ≤ 2 ^ k,
      ComputesFewP n (neqRectFamily hk) (CommProb.ofTotal (neqFunc n)) ∧
      ComputesNP (neqRectFamily hk) (CommProb.ofTotal (neqFunc n)) ∧
      ComputesCoNP (neqRectFamily hk) (CommProb.ofTotal (eqFunc n))) ∧
    (∀ hk : n ≤ 2 ^ k,
      ComputesNP (interRectFamily hk) (CommProb.ofTotal (interFunc n)) ∧
      ComputesCoNP (interRectFamily hk) (CommProb.ofTotal (disjFunc n)) ∧
      ComputesUP (interRectFamily hk) (unambigInterProb n)) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hhit : ∀ x y : BitString n,
        (neqRectFamily hk).hitCount x y = (Finset.univ.filter fun i : Fin n => x i ≠ y i).card := by
      intro x y
      unfold RectFamily.hitCount
      refine Finset.card_bij
        (fun w hw => ⟨w.val / 2, by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [neqRectFamily] at hm
          by_cases hlt : w.val < 2 * n
          · omega
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm⟩)
        (fun w hw => ?_)
        (fun w₁ hw₁ w₂ hw₂ heq => ?_)
        (fun i hi => ?_)
      · have hm := (Finset.mem_filter.mp hw).2
        simp only [neqRectFamily] at hm
        by_cases hlt : w.val < 2 * n
        · simp only [hlt, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_filter, Finset.mem_univ, true_and] at hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hm.1, hm.2]
          cases decide (w.val % 2 = 1) <;> decide
        · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm
      · have hm₁ := (Finset.mem_filter.mp hw₁).2
        have hm₂ := (Finset.mem_filter.mp hw₂).2
        simp only [neqRectFamily] at hm₁ hm₂
        have hlt₁ : w₁.val < 2 * n := by
          by_contra hc
          simp only [hc, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm₁
        have hlt₂ : w₂.val < 2 * n := by
          by_contra hc
          simp only [hc, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm₂
        simp only [hlt₁, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_filter, Finset.mem_univ, true_and] at hm₁
        simp only [hlt₂, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_filter, Finset.mem_univ, true_and] at hm₂
        have hq : w₁.val / 2 = w₂.val / 2 := congrArg Fin.val heq
        have hxi : x ⟨w₁.val / 2, by omega⟩ = x ⟨w₂.val / 2, by omega⟩ := by congr 1
        rw [hm₁.1, hm₂.1] at hxi
        have hmod : w₁.val % 2 = w₂.val % 2 := by
          have hr1 : w₁.val % 2 = 0 ∨ w₁.val % 2 = 1 := by omega
          have hr2 : w₂.val % 2 = 0 ∨ w₂.val % 2 = 1 := by omega
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> simp [h1, h2] at hxi <;> omega
        ext
        have := Nat.div_add_mod w₁.val 2
        have := Nat.div_add_mod w₂.val 2
        omega
      · have hne_i : x i ≠ y i := (Finset.mem_filter.mp hi).2
        let bit := if x i then 1 else 0
        let wval := 2 * i.val + bit
        have hw_2n : wval < 2 * n := by dsimp [wval, bit]; split_ifs <;> omega
        refine ⟨⟨wval, lt_of_lt_of_le hw_2n hk⟩, ?_,
          Fin.ext (by dsimp [wval, bit]; split_ifs <;> omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, neqRectFamily, hw_2n, ↓reduceDIte,
          CommRect.mem, Bool.and_eq_true, decide_eq_true_eq]
        have hdiv : (⟨wval / 2, by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp [wval, bit]; split_ifs <;> omega)
        rw [hdiv]
        cases hxi : x i <;> cases hyi : y i
        · exact absurd (hxi.trans hyi.symm) hne_i
        · simp [wval, bit, hxi]
        · simp [wval, bit, hxi]
        · exact absurd (hxi.trans hyi.symm) hne_i
    have hfew : ComputesFewP n (neqRectFamily hk) (CommProb.ofTotal (neqFunc n)) := by
      intro x y _
      rw [hhit x y]
      by_cases hxy : x ≠ y
      · have hval : (CommProb.ofTotal (neqFunc n)).val x y = true := decide_eq_true hxy
        simp only [hval, ↓reduceIte]
        have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra hno; push Not at hno; exact hxy (funext hno)
        rcases hex with ⟨i, hi⟩
        refine ⟨Finset.one_le_card.mpr ⟨i, by simp [hi]⟩, ?_⟩
        calc
          (Finset.univ.filter fun i : Fin n => x i ≠ y i).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      · push Not at hxy
        subst hxy
        simp [CommProb.ofTotal, neqFunc]
    have hnp := (fewP_to_np_and_sharpness _ _).1 hfew
    refine ⟨hfew, hnp, fun x y _ => ?_⟩
    have h := hnp x y rfl
    simp only [CommProb.ofTotal, CommProb.neg, neqFunc, eqFunc] at h ⊢
    rw [h]
    by_cases hxy : x = y <;> simp [hxy]
  · have hhit : ∀ x y : BitString n,
        (interRectFamily hk).hitCount x y =
          (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card := by
      intro x y
      unfold RectFamily.hitCount
      refine Finset.card_bij
        (fun w hw => ⟨w.val, by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [interRectFamily] at hm
          by_cases hlt : w.val < n
          · exact hlt
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm⟩)
        (fun w hw => ?_)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun i hi => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_, rfl⟩)
      · have hm := (Finset.mem_filter.mp hw).2
        simp only [interRectFamily] at hm
        by_cases hlt : w.val < n
        · simp only [hlt, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact hm
        · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm
      · rcases (Finset.mem_filter.mp hi).2 with ⟨hxi, hyi⟩
        simp [interRectFamily, i.isLt, CommRect.mem, hxi, hyi]
    have hnp : ComputesNP (interRectFamily hk) (CommProb.ofTotal (interFunc n)) := by
      intro x y _
      rw [hhit x y]
      simp [CommProb.ofTotal, interFunc, Finset.one_le_card, Finset.filter_nonempty_iff]
    refine ⟨hnp, fun x y _ => ?_, fun x y hdom => ?_⟩
    · have h := hnp x y rfl
      simp [CommProb.ofTotal, CommProb.neg, disjFunc, h]
    · rw [hhit x y]
      dsimp only [unambigInterProb] at hdom
      rw [decide_eq_true_eq] at hdom
      by_cases hex : ∃ i : Fin n, x i = true ∧ y i = true
      · have hval : (unambigInterProb n).val x y = true := decide_eq_true hex
        simp only [hval, ↓reduceIte]
        rcases hex with ⟨i, hi⟩
        have hge1 : 1 ≤ (Finset.univ.filter fun j : Fin n => x j = true ∧ y j = true).card :=
          Finset.one_le_card.mpr ⟨i, by simp [hi]⟩
        omega
      · have hval : (unambigInterProb n).val x y = false := decide_eq_false hex
        simp only [hval, Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hex ⟨i, hi⟩

/-- Two-bit inner-product hashing protocol for `NEQ_n`: Alice sends `IP_n(x, r)`, Bob sends
`IP_n(y, r)`, and they accept iff the two bits differ. -/
def neqHashProto (n : ℕ) (r : BitString n) : Protocol (BitString n) (BitString n) Bool :=
  .alice (fun x => ip2Func n x r)
    (.bob (fun y => ip2Func n y r) (.output false) (.output true))
    (.bob (fun y => ip2Func n y r) (.output true) (.output false))

theorem ip2Func_flipBit_right {n : ℕ} (x r : BitString n) (i₀ : Fin n) (hx : x i₀ = true) :
    ip2Func n x (flipBit r i₀) = !(ip2Func n x r) := by
  unfold ip2Func
  let S := Finset.univ.filter fun i : Fin n => x i = true ∧ r i = true
  let S' := Finset.univ.filter fun i : Fin n => x i = true ∧ flipBit r i₀ i = true
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  by_cases hr : r i₀ = true
  · have heq : S = insert i₀ S' := by
      ext i
      simp only [S, S', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [hx, hr]
      · simp [hi]
    have hnot : i₀ ∉ S' := by simp [S', hr]
    have hc : S.card = S'.card + 1 := by rw [heq, Finset.card_insert_of_notMem hnot]
    rw [hc]
    by_cases hp : S'.card % 2 = 1
    · have hp' : (S'.card + 1) % 2 ≠ 1 := by omega
      rw [decide_eq_false hp', decide_eq_true hp]; rfl
    · have hp' : (S'.card + 1) % 2 = 1 := by omega
      rw [decide_eq_true hp', decide_eq_false hp]; rfl
  · have hr_f : r i₀ = false := by cases h : r i₀ <;> simp_all
    have hnot : i₀ ∉ S := by simp [S, hr_f]
    have heq : S' = insert i₀ S := by
      ext i
      simp only [S, S', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [hx, hr_f]
      · simp [hi]
    have hc : S'.card = S.card + 1 := by rw [heq, Finset.card_insert_of_notMem hnot]
    rw [hc]
    by_cases hp : S.card % 2 = 1
    · have hp' : (S.card + 1) % 2 ≠ 1 := by omega
      rw [decide_eq_false hp', decide_eq_true hp]; rfl
    · have hp' : (S.card + 1) % 2 = 1 := by omega
      rw [decide_eq_true hp', decide_eq_false hp]; rfl

theorem ip2Func_xor_eq {n : ℕ} (x y r : BitString n) :
    xor (ip2Func n x r) (ip2Func n y r) = ip2Func n (xorCoins x y) r := by
  have hmod_decide : ∀ a b c : ℕ, (a + b) % 2 = c % 2 →
      xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide (c % 2 = 1) := by
    intro a b c h
    by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
    · have hc : c % 2 ≠ 1 := by omega
      rw [decide_eq_true ha, decide_eq_true hb, decide_eq_false hc]; rfl
    · have hc : c % 2 = 1 := by omega
      rw [decide_eq_true ha, decide_eq_false hb, decide_eq_true hc]; rfl
    · have hc : c % 2 = 1 := by omega
      rw [decide_eq_false ha, decide_eq_true hb, decide_eq_true hc]; rfl
    · have hc : c % 2 ≠ 1 := by omega
      rw [decide_eq_false ha, decide_eq_false hb, decide_eq_false hc]; rfl
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hx; subst hy; simp [ip2Func, xorCoins]
  | succ m ih =>
    let x' : BitString m := fun j => x j.succ
    let y' : BitString m := fun j => y j.succ
    let r' : BitString m := fun j => r j.succ
    have hsplit : ∀ z : BitString (m + 1),
        (Finset.univ.filter fun i : Fin (m + 1) => z i = true ∧ r i = true).card =
        (if z 0 = true ∧ r 0 = true then 1 else 0) +
        (Finset.univ.filter fun j : Fin m => z j.succ = true ∧ r' j = true).card := by
      intro z
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    have hih := ih x' y' r'
    unfold ip2Func at hih ⊢
    let cx := (Finset.univ.filter fun j : Fin m => x' j = true ∧ r' j = true).card
    let cy := (Finset.univ.filter fun j : Fin m => y' j = true ∧ r' j = true).card
    let cxy := (Finset.univ.filter fun j : Fin m => xorCoins x' y' j = true ∧ r' j = true).card
    change xor (decide (cx % 2 = 1)) (decide (cy % 2 = 1)) = decide (cxy % 2 = 1) at hih
    have hmod_tail : (cx + cy) % 2 = cxy % 2 := by
      by_cases hpx : cx % 2 = 1 <;> by_cases hpy : cy % 2 = 1
      · rw [decide_eq_true hpx, decide_eq_true hpy] at hih
        have : cxy % 2 ≠ 1 := decide_eq_false_iff_not.mp hih.symm; omega
      · rw [decide_eq_true hpx, decide_eq_false hpy] at hih
        have : cxy % 2 = 1 := decide_eq_true_eq.mp hih.symm; omega
      · rw [decide_eq_false hpx, decide_eq_true hpy] at hih
        have : cxy % 2 = 1 := decide_eq_true_eq.mp hih.symm; omega
      · rw [decide_eq_false hpx, decide_eq_false hpy] at hih
        have : cxy % 2 ≠ 1 := decide_eq_false_iff_not.mp hih.symm; omega
    have hb0_aux : ∀ a b c : Bool,
        ((if a = true ∧ c = true then 1 else 0) + (if b = true ∧ c = true then 1 else 0)) % 2 =
        (if xor a b = true ∧ c = true then 1 else 0) % 2 := by
      intro a b c; cases a <;> cases b <;> cases c <;> decide
    let b0 : BitString (m + 1) → ℕ := fun z => if z 0 = true ∧ r 0 = true then 1 else 0
    have hb0_mod : (b0 x + b0 y) % 2 = b0 (xorCoins x y) % 2 := hb0_aux (x 0) (y 0) (r 0)
    rw [hsplit x, hsplit y, hsplit (xorCoins x y)]
    refine hmod_decide (b0 x + cx) (b0 y + cy) (b0 (xorCoins x y) + cxy) ?_
    omega

/-- Canonical equivalence `BitString n ≃ Fin (2 ^ n)` indexing public coins for `NEQ_n` hashing. -/
noncomputable def neqCoinEquiv (n : ℕ) : BitString n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Two-bit `RP^cc` protocol family for `NEQ_n` over uniform public coins `Fin (2 ^ n)`. -/
noncomputable def neqRPProto (n : ℕ) (ω : Fin (2 ^ n)) :
    Protocol (BitString n) (BitString n) Bool :=
  neqHashProto n ((neqCoinEquiv n).symm ω)

/-- `NEQ_n ∈ RP^cc` at constant communication depth `2`. -/
theorem neq_rp_two_bits (n : ℕ) :
    (∀ ω, (neqRPProto n ω).depth ≤ 2) ∧
    ComputesRP (unifCoinWeight n) (neqRPProto n) (CommProb.ofTotal (neqFunc n)) := by
  let eqv := neqCoinEquiv n
  let PiFam := neqRPProto n
  have hrun_proto : ∀ (r x y : BitString n),
      (neqHashProto n r).run x y = xor (ip2Func n x r) (ip2Func n y r) := by
    intro r x y
    unfold neqHashProto
    cases hx : ip2Func n x r <;> cases hy : ip2Func n y r <;> simp [hx, hy]
  refine ⟨fun ω => by simp [neqRPProto, neqHashProto],
    isProbWeight_unifCoinWeight n, fun x y _ => ?_⟩
  by_cases hxy : x ≠ y
  · have hval : (CommProb.ofTotal (neqFunc n)).val x y = true := decide_eq_true hxy
    simp only [hval, ↓reduceIte]
    have hex_i : ∃ i₀ : Fin n, xorCoins x y i₀ = true := by
      by_contra hno
      push Not at hno
      apply hxy
      funext i
      have hi := hno i
      unfold xorCoins at hi
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
    rcases hex_i with ⟨i₀, hi₀⟩
    let Acc := Finset.univ.filter fun r : BitString n =>
      (neqHashProto n r).run x y = true
    let Rej := Finset.univ.filter fun r : BitString n =>
      (neqHashProto n r).run x y = false
    have hbij_flip : Acc.card = Rej.card := by
      refine Finset.card_bij (fun r _ => flipBit r i₀)
        (fun r hr => by
          have hm := (Finset.mem_filter.mp hr).2
          rw [hrun_proto, ip2Func_xor_eq] at hm
          simp only [Rej, Finset.mem_filter, Finset.mem_univ, true_and, hrun_proto, ip2Func_xor_eq,
            ip2Func_flipBit_right _ r i₀ hi₀, hm, Bool.not_true])
        (fun _ _ _ _ h => by
          have := congrArg (fun z => flipBit z i₀) h
          simpa using this)
        (fun r hr => ⟨flipBit r i₀, by
          have hm := (Finset.mem_filter.mp hr).2
          rw [hrun_proto, ip2Func_xor_eq] at hm
          simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and, hrun_proto, ip2Func_xor_eq,
            ip2Func_flipBit_right _ r i₀ hi₀, hm, Bool.not_false],
          flipBit_involutive r i₀⟩)
    have hpart : Acc.card + Rej.card = 2 ^ n := by
      have hd : Disjoint Acc Rej := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; cases h2
      have hu : Acc ∪ Rej = Finset.univ := by ext r; simp [Acc, Rej]
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ] at hc
      simpa using hc.symm
    have hAcc_card : 2 * Acc.card = 2 ^ n := by omega
    have hAcc_fin : (Finset.univ.filter fun ω : Fin (2 ^ n) => (PiFam ω).run x y = true).card =
        Acc.card := by
      refine Finset.card_bij (fun ω _ => eqv.symm ω)
        (fun ω hω => by simpa [Acc, PiFam, neqRPProto, eqv] using hω)
        (fun _ _ _ _ h => eqv.symm.injective h)
        (fun r hr => ⟨eqv r, by simpa [Acc, PiFam, neqRPProto, eqv] using hr,
          eqv.symm_apply_apply r⟩)
    unfold unifCoinWeight
    rw [Finset.sum_const, hAcc_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hreal : 2 * (Acc.card : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hAcc_card
    have hdiv : (Acc.card : ℝ) * ((1 : ℝ) / (2 ^ n : ℝ)) = 1 / 2 := by
      field_simp [hpos.ne']
      linarith
    linarith
  · push Not at hxy
    subst hxy
    simp only [CommProb.ofTotal, neqFunc, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    intro ω
    dsimp only [PiFam, neqRPProto]
    rw [hrun_proto]
    simp

/-! ##. Matrix-rank lower bounds (`UP^cc`, `FewP_2^cc`, `US^cc`, `⊕P^cc`) -/

/-- Witness-count matrix `N_PiFam(x, y) := (PiFam.hitCount x y : K)` of a `RectFamily X Y k`. -/
def rectHitMatrix (K : Type) [Ring K] {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) : Matrix X Y K :=
  Matrix.of fun x y => (PiFam.hitCount x y : K)

/-- Over any commutative ring with the strong rank condition, `rectHitMatrix K PiFam` is a sum of
`2^k` rank-one rectangle indicator matrices and therefore has rank `≤ 2 ^ k`. -/
theorem rectHitMatrix_rank_le (K : Type) [CommRing K] [StrongRankCondition K] {X Y : Type}
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) :
    (rectHitMatrix K PiFam).rank ≤ 2 ^ k := by
  have heq : rectHitMatrix K PiFam = Matrix.of fun x y =>
      ∑ w : Fin (2 ^ k),
        (if x ∈ (PiFam.rects w).leftSet then (1 : K) else 0) *
        (if y ∈ (PiFam.rects w).rightSet then (1 : K) else 0) := by
    ext x y
    simp only [rectHitMatrix, Matrix.of_apply, RectFamily.hitCount]
    have h1 : ∀ w : Fin (2 ^ k),
        (if x ∈ (PiFam.rects w).leftSet then (1 : K) else 0) *
        (if y ∈ (PiFam.rects w).rightSet then (1 : K) else 0) =
        if (PiFam.rects w).mem x y = true then 1 else 0 := by
      intro w
      by_cases hx : x ∈ (PiFam.rects w).leftSet <;> by_cases hy : y ∈ (PiFam.rects w).rightSet <;>
        simp [CommRect.mem, hx, hy]
    simp_rw [h1]
    rw [Finset.sum_boole]
  rw [heq]
  exact monomial_sum_matrix_rank_le (2 ^ k) _ _

/-- **Matrix-rank lower bounds for `UP^cc` and `⊕P^cc`**:
1. Every `UP^cc` protocol of cost `k` for total `F` satisfies `(communicationMatrix K F).rank ≤ 2^k`
   over every commutative ring `K` with the strong rank condition (in particular, every field);
2. Every `⊕P^cc` protocol of cost `k` for total `F` satisfies
   `(communicationMatrix (ZMod 2) F).rank ≤ 2^k`. -/
theorem up_and_parityP_rank_lb {X Y : Type} [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {k : ℕ} (PiFam : RectFamily X Y k) (F : X → Y → Bool) :
    (∀ (K : Type) [CommRing K] [StrongRankCondition K],
      ComputesUP PiFam (CommProb.ofTotal F) → (communicationMatrix K F).rank ≤ 2 ^ k) ∧
    (ComputesParityP PiFam (CommProb.ofTotal F) →
      (communicationMatrix (ZMod 2) F).rank ≤ 2 ^ k) := by
  refine ⟨fun K _ _ hUP => ?_, fun hPar => ?_⟩
  · have heq : communicationMatrix K F = rectHitMatrix K PiFam := by
      ext x y
      have h := hUP x y rfl
      simp only [CommProb.ofTotal] at h
      cases hF : F x y <;> simp [communicationMatrix, rectHitMatrix, hF] at h ⊢ <;> simp [h]
    rw [heq]
    exact rectHitMatrix_rank_le K PiFam
  · have heq : communicationMatrix (ZMod 2) F = rectHitMatrix (ZMod 2) PiFam := by
      ext x y
      have h := hPar x y rfl
      simp only [CommProb.ofTotal] at h
      have hcast : ((PiFam.hitCount x y : ZMod 2) = 1) ↔ PiFam.hitCount x y % 2 = 1 := by
        constructor
        · intro h1
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast] at hv
          exact hv
        · intro hm
          apply ZMod.val_injective
          rw [ZMod.val_natCast, hm]
          rfl
      cases hF : F x y
      · simp only [hF, decide_eq_false_iff_not] at h
        have h0 : (PiFam.hitCount x y : ZMod 2) = 0 := by
          have hmod : PiFam.hitCount x y % 2 = 0 := by omega
          apply ZMod.val_injective
          rw [ZMod.val_natCast, hmod]
          rfl
        simp [communicationMatrix, rectHitMatrix, hF, h0]
      · simp only [hF, decide_eq_true_eq] at h
        have h1 : (PiFam.hitCount x y : ZMod 2) = 1 := hcast.mpr h
        simp [communicationMatrix, rectHitMatrix, hF, h1]
    rw [heq]
    exact rectHitMatrix_rank_le (ZMod 2) PiFam

/-- Full rank of the non-equality matrix `J - I` over `ℚ` on any finite type of cardinality `≥ 2`
and over `ZMod 2` on `BitString n` (`1 ≤ n`). -/
theorem neqMatrix_full_rank_rat_and_zmod2 :
    (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α →
      (communicationMatrix ℚ (fun x y : α => decide (x ≠ y))).rank = Fintype.card α) ∧
    (∀ n : ℕ, 1 ≤ n →
      communicationMatrix (ZMod 2) (neqFunc n) * communicationMatrix (ZMod 2) (neqFunc n) = 1 ∧
      (communicationMatrix (ZMod 2) (neqFunc n)).rank = 2 ^ n) := by
  have hfull_of_mul_one : ∀ (K α : Type) [CommRing K] [StrongRankCondition K] [Fintype α]
      [DecidableEq α] (M N : Matrix α α K), M * N = 1 → M.rank = Fintype.card α := by
    intro K α _ _ _ _ M N hMN
    apply le_antisymm
    · exact M.rank_le_card_width
    · have h1 : (1 : Matrix α α K).rank = Fintype.card α := by
        unfold Matrix.rank
        have hr : LinearMap.range (1 : Matrix α α K).mulVecLin = ⊤ := by
          rw [eq_top_iff]
          intro v _
          exact ⟨v, by simp⟩
        rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card]
      rw [← h1, ← hMN]
      exact Matrix.rank_mul_le_left M N
  refine ⟨fun α _ _ hcard => ?_, fun n hn => ?_⟩
  · let M := communicationMatrix ℚ (fun x y : α => decide (x ≠ y))
    let c : ℚ := ((Fintype.card α : ℚ) - 1)⁻¹
    have hden_ne : (Fintype.card α : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hcard
      linarith
    let N : Matrix α α ℚ := Matrix.of fun x y => if x = y then c - 1 else c
    have hMN : M * N = 1 := by
      ext x y
      simp only [M, N, communicationMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ z : α,
          (if decide (x ≠ z) = true then (1 : ℚ) else 0) * (if z = y then c - 1 else c) =
          (if z ≠ x then c else 0) - (if x ≠ y ∧ z = y then 1 else 0) := by
        intro z
        by_cases hzx : z = x <;> by_cases hzy : z = y
        · subst hzx; subst hzy; simp
        · subst hzx; simp
        · subst hzy
          have hxz : x ≠ z := Ne.symm hzx
          simp [hzx, hxz]
        · have hxz : x ≠ z := Ne.symm hzx
          simp [hzx, hzy, hxz]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hs1 : (∑ z : α, if z ≠ x then c else 0) = ((Fintype.card α : ℚ) - 1) * c := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfc : (Finset.univ.filter fun z : α => z ≠ x).card = Fintype.card α - 1 := by
          have hsub : Finset.univ.filter (fun z : α => z ≠ x) = Finset.univ.erase x := by
            ext z; simp
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        rw [hfc, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
      have hs1_one : ((Fintype.card α : ℚ) - 1) * c = 1 := mul_inv_cancel₀ hden_ne
      rw [hs1, hs1_one]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    exact hfull_of_mul_one ℚ α M N hMN
  · let M := communicationMatrix (ZMod 2) (neqFunc n)
    have hsq : M * M = 1 := by
      ext x y
      simp only [M, communicationMatrix, neqFunc, Matrix.mul_apply, Matrix.of_apply,
        Matrix.one_apply, decide_eq_true_eq]
      by_cases hxy : x = y
      · subst hxy
        have hterm : ∀ z : BitString n,
            (if x ≠ z then (1 : ZMod 2) else 0) * (if z ≠ x then (1 : ZMod 2) else 0) =
            if z ≠ x then 1 else 0 := by
          intro z
          by_cases hzx : z = x
          · subst hzx; simp
          · have hxz : x ≠ z := fun h => hzx h.symm
            simp [hzx, hxz]
        simp_rw [hterm]
        rw [Finset.sum_boole]
        have hfc : (Finset.univ.filter fun z : BitString n => z ≠ x).card = 2 ^ n - 1 := by
          have hsub : Finset.univ.filter (fun z : BitString n => z ≠ x) = Finset.univ.erase x := by
            ext z; simp
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          simp
        rw [hfc, Nat.cast_sub (Nat.two_pow_pos n)]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        have h2n : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, hm⟩
          rw [hm, pow_succ, Nat.cast_mul, h2z, mul_zero]
        simp only [h2n, ↓reduceIte, Nat.cast_one]
        decide
      · have hterm : ∀ z : BitString n,
            (if x ≠ z then (1 : ZMod 2) else 0) * (if z ≠ y then (1 : ZMod 2) else 0) =
            if z ≠ x ∧ z ≠ y then 1 else 0 := by
          intro z
          by_cases hzx : z = x <;> by_cases hzy : z = y
          · subst hzx; simp
          · subst hzx; simp
          · subst hzy; simp
          · have hxz : x ≠ z := fun h => hzx h.symm
            simp [hzx, hzy, hxz]
        simp_rw [hterm]
        simp only [hxy, ↓reduceIte]
        rw [Finset.sum_boole]
        have hfc : (Finset.univ.filter fun z : BitString n => z ≠ x ∧ z ≠ y).card = 2 ^ n - 2 := by
          have hsub : Finset.univ.filter (fun z : BitString n => z ≠ x ∧ z ≠ y) =
              (Finset.univ.erase y).erase x := by
            ext z; simp [and_comm]
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩),
            Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          simp; omega
        have h2le : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        rw [hfc, Nat.cast_sub h2le]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        have h2n : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, hm⟩
          rw [hm, pow_succ, Nat.cast_mul, h2z, mul_zero]
        rw [h2n]
        decide
    refine ⟨hsq, ?_⟩
    have hr := hfull_of_mul_one (ZMod 2) (BitString n) M M hsq
    simpa using hr

/-- Two-element subsets of `Fin m` (`|PairSub m| = m.choose 2`), hosting the quadratic total
separation between `FewP_2^cc` and `UP^cc`. -/
abbrev PairSub (m : ℕ) : Type := {S : Finset (Fin m) // S.card = 2}

/-- Non-equality on `PairSub m`. -/
def pairNeqFunc (m : ℕ) (S T : PairSub m) : Bool :=
  decide (S ≠ T)

/-- `FewP_2^cc` rectangle family of size `m` for `pairNeqFunc m`. -/
def pairNeqFewP2Family {m k : ℕ} (hk : m ≤ 2 ^ k) : RectFamily (PairSub m) (PairSub m) k where
  rects := fun w =>
    if hw : w.val < m then
      let i : Fin m := ⟨w.val, Eq.mp (congrArg (fun _ => w.val < m) (eq_true hk)) hw⟩
      ⟨Finset.univ.filter (fun S => i ∈ S.1), Finset.univ.filter (fun T => i ∉ T.1)⟩
    else
      CommRect.empty _ _

/-- **Constant-ambiguity `FewP_2^cc` vs `UP^cc` separation and quadratic rank converse**:
1. `pairNeqFunc m` has a `FewP_2^cc` cover of `m` rectangles (`m ≤ 2^k`) while every `UP^cc` cover
   requires `m.choose 2 ≤ 2 ^ k'` (concrete witness at `m = 8`: `k = 3` vs `k' ≥ 5`);
2. Every total `FewP_2^cc` protocol of cost `k` satisfies
   `(communicationMatrix ℚ F).rank ≤ 2 ^ k + 2 ^ (2 * k)` via `M_F = (3/2) N - (1/2) (N ∘ N)`. -/
theorem fewP2_vs_up_separation_and_quadratic_converse :
    (∀ {m k : ℕ} (hk : m ≤ 2 ^ k),
      ComputesFewP 2 (pairNeqFewP2Family hk) (CommProb.ofTotal (pairNeqFunc m))) ∧
    (∀ {m k' : ℕ}, 3 ≤ m →
      ∀ PiFam : RectFamily (PairSub m) (PairSub m) k',
        ComputesUP PiFam (CommProb.ofTotal (pairNeqFunc m)) → Nat.choose m 2 ≤ 2 ^ k') ∧
    ((∃ PiFam : RectFamily (PairSub 8) (PairSub 8) 3,
        ComputesFewP 2 PiFam (CommProb.ofTotal (pairNeqFunc 8))) ∧
      ∀ PiFam' : RectFamily (PairSub 8) (PairSub 8) 4,
        ¬ComputesUP PiFam' (CommProb.ofTotal (pairNeqFunc 8))) ∧
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}
        (PiFam : RectFamily X Y k) (F : X → Y → Bool),
      ComputesFewP 2 PiFam (CommProb.ofTotal F) →
      (communicationMatrix ℚ F).rank ≤ 2 ^ k + 2 ^ (2 * k)) := by
  have hcard_pair : ∀ m : ℕ, Fintype.card (PairSub m) = Nat.choose m 2 := by
    intro m
    have heqv : PairSub m ≃ ↑((Finset.univ : Finset (Fin m)).powersetCard 2) :=
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hfew : ∀ {m k : ℕ} (hk : m ≤ 2 ^ k),
      ComputesFewP 2 (pairNeqFewP2Family hk) (CommProb.ofTotal (pairNeqFunc m)) := by
    intro m k hk S T _
    have hhit : (pairNeqFewP2Family hk).hitCount S T = (S.1 \ T.1).card := by
      unfold RectFamily.hitCount
      refine Finset.card_bij
        (fun w hw => ⟨w.val, by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [pairNeqFewP2Family] at hm
          by_cases hlt : w.val < m
          · exact hlt
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm⟩)
        (fun w hw => ?_)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
        (fun i hi => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_, rfl⟩)
      · have hm := (Finset.mem_filter.mp hw).2
        simp only [pairNeqFewP2Family] at hm
        by_cases hlt : w.val < m
        · simp only [hlt, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact Finset.mem_sdiff.mpr hm
        · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm
      · rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
        simp [pairNeqFewP2Family, i.isLt, CommRect.mem, hiS, hiT]
    rw [hhit]
    by_cases hST : S ≠ T
    · have hval : (CommProb.ofTotal (pairNeqFunc m)).val S T = true := decide_eq_true hST
      simp only [hval, ↓reduceIte]
      have hle2 : (S.1 \ T.1).card ≤ 2 := by
        calc (S.1 \ T.1).card ≤ S.1.card := Finset.card_le_card Finset.sdiff_subset
          _ = 2 := S.2
      have hge1 : 1 ≤ (S.1 \ T.1).card := by
        by_contra h0
        have hemp : S.1 \ T.1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsub : S.1 ⊆ T.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have heq_set : S.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])
        exact hST (Subtype.ext heq_set)
      exact ⟨hge1, hle2⟩
    · push Not at hST
      subst hST
      simp [CommProb.ofTotal, pairNeqFunc]
  have hup_lb : ∀ {m k' : ℕ}, 3 ≤ m →
      ∀ PiFam : RectFamily (PairSub m) (PairSub m) k',
        ComputesUP PiFam (CommProb.ofTotal (pairNeqFunc m)) → Nat.choose m 2 ≤ 2 ^ k' := by
    intro m k' hm PiFam hUP
    have hcard_ge2 : 2 ≤ Fintype.card (PairSub m) := by
      rw [hcard_pair]
      have : Nat.choose 3 2 ≤ Nat.choose m 2 := Nat.choose_le_choose 2 hm
      have hc3 : Nat.choose 3 2 = 3 := by decide
      omega
    have hrk_eq := neqMatrix_full_rank_rat_and_zmod2.1 (PairSub m) hcard_ge2
    have hrk_le := (up_and_parityP_rank_lb PiFam (pairNeqFunc m)).1 ℚ hUP
    change (communicationMatrix ℚ (pairNeqFunc m)).rank = _ at hrk_eq
    rw [hrk_eq, hcard_pair] at hrk_le
    exact hrk_le
  refine ⟨hfew, hup_lb, ⟨⟨pairNeqFewP2Family (by decide : 8 ≤ 2 ^ 3), hfew _⟩,
    fun PiFam' hUP => ?_⟩, ?_⟩
  · have hlb := hup_lb (by decide : 3 ≤ 8) PiFam' hUP
    have hc8 : Nat.choose 8 2 = 28 := by decide
    rw [hc8] at hlb
    omega
  · intro X Y _ _ _ _ k PiFam F hFew2
    let N := rectHitMatrix ℚ PiFam
    let Nsq : Matrix X Y ℚ := Matrix.of fun x y => N x y * N x y
    have hpoly : communicationMatrix ℚ F = ((3 / 2 : ℚ) • N) + ((-1 / 2 : ℚ) • Nsq) := by
      ext x y
      have h := hFew2 x y rfl
      simp only [CommProb.ofTotal] at h
      simp only [communicationMatrix, N, Nsq, rectHitMatrix, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      cases hF : F x y
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [h]; norm_num
      · simp only [hF, ↓reduceIte] at h ⊢
        have hc : PiFam.hitCount x y = 1 ∨ PiFam.hitCount x y = 2 := by omega
        rcases hc with hc1 | hc2 <;> [rw [hc1]; rw [hc2]] <;> norm_num
    let eqv2 : (Fin (2 ^ k) × Fin (2 ^ k)) ≃ Fin (2 ^ (2 * k)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        rw [Nat.mul_comm 2 k, pow_mul, sq])
    have hNsq_rk : Nsq.rank ≤ 2 ^ (2 * k) := by
      have heq_sq : Nsq = Matrix.of fun x y =>
          ∑ u : Fin (2 ^ (2 * k)),
            (let p := eqv2.symm u
             if x ∈ (PiFam.rects p.1).leftSet ∧ x ∈ (PiFam.rects p.2).leftSet then
               (1 : ℚ) else 0) *
            (let p := eqv2.symm u
             if y ∈ (PiFam.rects p.1).rightSet ∧ y ∈ (PiFam.rects p.2).rightSet then
               (1 : ℚ) else 0) := by
        ext x y
        simp only [Nsq, N, rectHitMatrix, Matrix.of_apply]
        have hsum_N : (PiFam.hitCount x y : ℚ) = ∑ w : Fin (2 ^ k),
            if (PiFam.rects w).mem x y = true then (1 : ℚ) else 0 := by
          unfold RectFamily.hitCount
          rw [Finset.sum_boole]
        rw [hsum_N, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqv2.symm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rcases eqv2.symm u with ⟨w₁, w₂⟩
        by_cases hx1 : x ∈ (PiFam.rects w₁).leftSet <;>
          by_cases hy1 : y ∈ (PiFam.rects w₁).rightSet <;>
          by_cases hx2 : x ∈ (PiFam.rects w₂).leftSet <;>
          by_cases hy2 : y ∈ (PiFam.rects w₂).rightSet <;>
          simp [CommRect.mem, hx1, hy1, hx2, hy2]
      rw [heq_sq]
      exact monomial_sum_matrix_rank_le (2 ^ (2 * k)) _ _
    rw [hpoly]
    calc
      (((3 / 2 : ℚ) • N) + ((-1 / 2 : ℚ) • Nsq)).rank
        ≤ ((3 / 2 : ℚ) • N).rank + ((-1 / 2 : ℚ) • Nsq).rank := Matrix.rank_add_le _ _
      _ ≤ N.rank + Nsq.rank := Nat.add_le_add (Matrix.rank_smul_le _ _) (Matrix.rank_smul_le _ _)
      _ ≤ 2 ^ k + 2 ^ (2 * k) := Nat.add_le_add (rectHitMatrix_rank_le ℚ PiFam) hNsq_rk

/-- **Exponential `US^cc(NEQ_n)` rank lower bound**: every `US^cc` protocol of cost `k` for
`neqFunc n` satisfies `2 ^ n - 1 ≤ 2 ^ k`, separating `RP^cc ⊈ US^cc` and `coDP^cc ⊈ US^cc`. -/
theorem us_neq_rank_lb {n k : ℕ} (PiFam : RectFamily (BitString n) (BitString n) k)
    (hUS : ComputesUS PiFam (CommProb.ofTotal (neqFunc n))) :
    2 ^ n - 1 ≤ 2 ^ k := by
  let M := rectHitMatrix ℚ PiFam
  let J : Matrix (BitString n) (BitString n) ℚ := Matrix.of fun _ _ => 1
  let d : BitString n → ℚ := fun x => (PiFam.hitCount x x : ℚ) - 1
  have hd_ne : ∀ x : BitString n, d x ≠ 0 := by
    intro x
    have h := hUS x x rfl
    simp only [CommProb.ofTotal, neqFunc, ne_eq, not_true_eq_false, decide_false,
      decide_eq_false_iff_not] at h
    intro hd0
    have hc1 : (PiFam.hitCount x x : ℚ) = 1 := by dsimp [d] at hd0; linarith
    exact h (by exact_mod_cast hc1)
  let D := Matrix.diagonal d
  have hMD : M = D + J := by
    ext x y
    simp only [M, D, J, rectHitMatrix, Matrix.add_apply, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp [d]
    · have h := hUS x y rfl
      dsimp only [CommProb.ofTotal, neqFunc] at h
      rw [decide_eq_true hxy, decide_eq_true_eq] at h
      simp [Matrix.diagonal_apply_ne _ hxy, h]
  have hD_inv : D * Matrix.diagonal (fun x => (d x)⁻¹) = 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [D, mul_inv_cancel₀ (hd_ne x)]
    · simp [D, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  have hD_rank : D.rank = 2 ^ n := by
    apply le_antisymm
    · have h := Submodule.finrank_le (LinearMap.range D.mulVecLin)
      simpa [Matrix.rank, Module.finrank_pi] using h
    · have h1 : (1 : Matrix (BitString n) (BitString n) ℚ).rank = 2 ^ n := by
        unfold Matrix.rank
        have hr : LinearMap.range (1 : Matrix (BitString n) (BitString n) ℚ).mulVecLin = ⊤ := by
          rw [eq_top_iff]; intro v _; exact ⟨v, by simp⟩
        rw [hr, finrank_top, Module.finrank_pi]; simp
      rw [← h1, ← hD_inv]
      exact Matrix.rank_mul_le_left _ _
  have hJ_rank : J.rank ≤ 1 := by
    simpa [J] using outer_prod_rank_le_one (fun _ : BitString n => (1 : ℚ)) (fun _ => (1 : ℚ))
  have hadd : D.rank ≤ M.rank + J.rank := by
    have hDeq : D = M + (-J) := by rw [hMD]; abel
    calc D.rank = (M + (-J)).rank := by rw [← hDeq]
      _ ≤ M.rank + (-J).rank := Matrix.rank_add_le M (-J)
      _ = M.rank + J.rank := by rw [Matrix.rank_neg]
  have hM_le : M.rank ≤ 2 ^ k := rectHitMatrix_rank_le ℚ PiFam
  omega

/-- Partial communication problem `Which-EQ_m` on `BitString m × BitString m`: defined when
exactly one of the two pairs is equal, outputting `true` iff `x.1 ≠ y.1 ∧ x.2 = y.2`. -/
def whichEqProb (m : ℕ) : CommProb (BitString m × BitString m) (BitString m × BitString m) where
  dom := fun x y => xor (decide (x.1 = y.1)) (decide (x.2 = y.2))
  val := fun x y => decide (x.1 ≠ y.1)

/-- Single-round 4-bit zero-error constituent protocol for `Which-EQ_m`. -/
def whichEqRoundProto (m : ℕ) (r : BitString m × BitString m) :
    Protocol (BitString m × BitString m) (BitString m × BitString m) TernaryOut :=
  ((neqHashProto m r.1).comap Prod.fst Prod.fst).bind fun d₀ =>
    ((neqHashProto m r.2).comap Prod.snd Prod.snd).bind fun d₁ =>
      if d₀ && !d₁ then .output .one
      else if !d₀ && d₁ then .output .zero
      else .output .bot

/-- **Partial-function separation on `Which-EQ_m`**:
1. `Which-EQ_m ∈ ZPP^cc` at constant communication depth `≤ 8` and `Which-EQ_m ∈ NP^cc ∩ coNP^cc`
   whenever `2 * m ≤ 2 ^ k`;
2. Every `⊕P^cc` or `UP^cc` protocol for `Which-EQ_m` (`1 ≤ m`) requires `2 ^ (m - 1) - 1 ≤ 2 ^ k`,
   separating `ZPP^cc ⊈ ⊕P^cc ∪ UP^cc` and `(NP ∩ coNP)^cc ⊈ UP^cc ∪ P^cc` on partial problems. -/
theorem whichEq_zpp_vs_parityP_and_up (m : ℕ) (hm : 1 ≤ m) :
    (∃ (w : (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ m) × Fin (2 ^ m)) → ℝ)
        (PiFam : (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ m) × Fin (2 ^ m)) →
          Protocol (BitString m × BitString m) (BitString m × BitString m) TernaryOut),
      (∀ c, (PiFam c).depth ≤ 8) ∧ ComputesZPP w PiFam (whichEqProb m)) ∧
    (∀ {k : ℕ}, 2 * m ≤ 2 ^ k →
      ∃ (PiFam1 PiFam0 : RectFamily (BitString m × BitString m) (BitString m × BitString m) k),
        ComputesNP PiFam1 (whichEqProb m) ∧ ComputesCoNP PiFam0 (whichEqProb m)) ∧
    (∀ {k : ℕ} (PiFam : RectFamily (BitString m × BitString m) (BitString m × BitString m) k),
      (ComputesParityP PiFam (whichEqProb m) ∨ ComputesUP PiFam (whichEqProb m)) →
      2 ^ (m - 1) - 1 ≤ 2 ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · let eqv := neqCoinEquiv m
    let C1 := Fin (2 ^ m) × Fin (2 ^ m)
    let w1 : C1 → ℝ := prodWeight (unifCoinWeight m) (unifCoinWeight m)
    have hpw1 : IsProbWeight w1 := isProbWeight_prodWeight (isProbWeight_unifCoinWeight m)
      (isProbWeight_unifCoinWeight m)
    let P1 : C1 → Protocol (BitString m × BitString m) (BitString m × BitString m) TernaryOut :=
      fun p => whichEqRoundProto m (eqv.symm p.1, eqv.symm p.2)
    have hd1 : ∀ p : C1, (P1 p).depth ≤ 4 := by
      intro p
      dsimp only [P1, whichEqRoundProto]
      refine le_trans (Protocol.depth_bind_le (d := 2) fun _ => ?_) ?_
      · refine le_trans (Protocol.depth_bind_le (d := 0) fun _ => ?_) ?_
        · split_ifs <;> simp
        · simp [neqHashProto]
      · simp [neqHashProto]
    let w2 := prodWeight w1 w1
    let P2 : C1 × C1 →
        Protocol (BitString m × BitString m) (BitString m × BitString m) TernaryOut :=
      fun q => (P1 q.1).bind fun o₁ => match o₁ with
        | .bot => P1 q.2
        | out => .output out
    refine ⟨w2, P2, fun q => ?_, isProbWeight_prodWeight hpw1 hpw1, fun x y hdom => ?_⟩
    · dsimp only [P2]
      refine le_trans (Protocol.depth_bind_le (d := 4) fun o₁ => ?_) ?_
      · cases o₁ <;> [simp; simp; exact hd1 q.2]
      · have := hd1 q.1; omega
    · have hrp := (neq_rp_two_bits m).2.2
      dsimp only [whichEqProb] at hdom ⊢
      have hround : ∀ p : C1,
          (P1 p).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1)) ∨ (P1 p).run x y = .bot := by
        intro p
        dsimp only [P1, whichEqRoundProto]
        simp only [Protocol.run_bind, Protocol.run_comap]
        by_cases h1 : x.1 = y.1
        · have h2 : x.2 ≠ y.2 := by
            have hd := hdom
            simp only [h1, decide_true, Bool.true_xor, Bool.not_eq_true',
              decide_eq_false_iff_not] at hd
            exact hd
          have hd0 : (neqHashProto m (eqv.symm p.1)).run x.1 y.1 = false := by
            have ht := hrp x.1 y.1 rfl
            simp only [CommProb.ofTotal, neqFunc, h1, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte] at ht
            rw [h1]
            exact ht p.1
          rw [hd0, decide_eq_false (not_not.mpr h1)]
          cases (neqHashProto m (eqv.symm p.2)).run x.2 y.2 <;> simp [TernaryOut.ofBool]
        · have h2 : x.2 = y.2 := by
            have hd := hdom
            simp only [h1, decide_false, Bool.false_xor, decide_eq_true_eq] at hd
            exact hd
          have hd1' : (neqHashProto m (eqv.symm p.2)).run x.2 y.2 = false := by
            have ht := hrp x.2 y.2 rfl
            simp only [CommProb.ofTotal, neqFunc, h2, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte] at ht
            rw [h2]
            exact ht p.2
          rw [hd1', decide_eq_true h1]
          cases (neqHashProto m (eqv.symm p.1)).run x.1 y.1 <;> simp [TernaryOut.ofBool]
      have hsucc1 : (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter
          (fun p : C1 => (P1 p).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1))), w1 p := by
        by_cases h1 : x.1 = y.1
        · have h2 : x.2 ≠ y.2 := by
            have hd := hdom
            simp only [h1, decide_true, Bool.true_xor, Bool.not_eq_true',
              decide_eq_false_iff_not] at hd
            exact hd
          have hd0_all : ∀ c0 : Fin (2 ^ m),
              (neqHashProto m (eqv.symm c0)).run x.1 y.1 = false := by
            have ht := hrp x.1 y.1 rfl
            simp only [CommProb.ofTotal, neqFunc, h1, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte] at ht
            rw [h1]
            exact ht
          have hr2 := hrp x.2 y.2 rfl
          have hcond2 : (CommProb.ofTotal (neqFunc m)).val x.2 y.2 = true := decide_eq_true h2
          simp only [hcond2, ↓reduceIte] at hr2
          let G2 := Finset.univ.filter fun c1 : Fin (2 ^ m) =>
            (neqHashProto m (eqv.symm c1)).run x.2 y.2 = true
          have hfeq : Finset.univ.filter
              (fun p : C1 => (P1 p).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1))) =
              Finset.univ ×ˢ G2 := by
            dsimp only [C1]
            ext ⟨c0, c1⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, G2]
            dsimp only [P1, whichEqRoundProto]
            rw [Protocol.run_bind, Protocol.run_comap, Protocol.run_bind,
              Protocol.run_comap, hd0_all c0, decide_eq_false (not_not.mpr h1)]
            cases (neqHashProto m (eqv.symm c1)).run x.2 y.2 <;> simp [TernaryOut.ofBool]
          rw [hfeq, Finset.sum_product]
          simp only [w1, prodWeight, ← Finset.mul_sum, ← Finset.sum_mul,
            (isProbWeight_unifCoinWeight m).2, one_mul]
          exact hr2
        · have h2 : x.2 = y.2 := by
            have hd := hdom
            simp only [h1, decide_false, Bool.false_xor, decide_eq_true_eq] at hd
            exact hd
          have hd1_all : ∀ c1 : Fin (2 ^ m),
              (neqHashProto m (eqv.symm c1)).run x.2 y.2 = false := by
            have ht := hrp x.2 y.2 rfl
            simp only [CommProb.ofTotal, neqFunc, h2, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte] at ht
            rw [h2]
            exact ht
          have hr1 := hrp x.1 y.1 rfl
          have hcond1 : (CommProb.ofTotal (neqFunc m)).val x.1 y.1 = true := decide_eq_true h1
          simp only [hcond1, ↓reduceIte] at hr1
          let G1 := Finset.univ.filter fun c0 : Fin (2 ^ m) =>
            (neqHashProto m (eqv.symm c0)).run x.1 y.1 = true
          have hfeq : Finset.univ.filter
              (fun p : C1 => (P1 p).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1))) =
              G1 ×ˢ Finset.univ := by
            dsimp only [C1]
            ext ⟨c0, c1⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, G1]
            dsimp only [P1, whichEqRoundProto]
            rw [Protocol.run_bind, Protocol.run_comap, Protocol.run_bind,
              Protocol.run_comap, hd1_all c1, decide_eq_true h1]
            cases (neqHashProto m (eqv.symm c0)).run x.1 y.1 <;> simp [TernaryOut.ofBool]
          rw [hfeq, Finset.sum_product]
          simp only [w1, prodWeight, ← Finset.mul_sum, (isProbWeight_unifCoinWeight m).2, mul_one]
          exact hr1
      refine ⟨fun q => ?_, ?_⟩
      · dsimp only [P2]
        rw [Protocol.run_bind]
        rcases hround q.1 with hok | hbot
        · rw [hok]
          cases decide (x.1 ≠ y.1) <;> [left; left] <;> rfl
        · rw [hbot]; exact hround q.2
      · let S1 := Finset.univ.filter fun p : C1 =>
          (P1 p).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1))
        let B1 := Finset.univ.filter fun p : C1 => (P1 p).run x y = .bot
        have hbot_ne : TernaryOut.bot ≠ TernaryOut.ofBool (decide (x.1 ≠ y.1)) := by
          cases decide (x.1 ≠ y.1) <;> decide
        have hd_SB : Disjoint S1 B1 := by
          rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h2] at h1; exact hbot_ne h1
        have hu_SB : S1 ∪ B1 = Finset.univ := by
          ext p
          simp only [S1, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact hround p
        have hsum_SB : (∑ p ∈ S1, w1 p) + (∑ p ∈ B1, w1 p) = 1 := by
          rw [← Finset.sum_union hd_SB, hu_SB, hpw1.2]
        have hB1_le : ∑ p ∈ B1, w1 p ≤ 1 / 2 := by
          change (1 / 2 : ℝ) ≤ ∑ p ∈ S1, w1 p at hsucc1
          linarith
        have hB1_nn : 0 ≤ ∑ p ∈ B1, w1 p := Finset.sum_nonneg fun p _ => hpw1.1 p
        let S2 := Finset.univ.filter fun q : C1 × C1 =>
          (P2 q).run x y = TernaryOut.ofBool (decide (x.1 ≠ y.1))
        let B2 := B1 ×ˢ B1
        have hd2 : Disjoint S2 B2 := by
          rw [Finset.disjoint_left]
          rintro ⟨p1, p2⟩ hs2 hb2
          simp only [S2, B2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            B1, P2, Protocol.run_bind] at hs2 hb2
          rw [hb2.1, hb2.2] at hs2
          exact hbot_ne hs2
        have hu2 : S2 ∪ B2 = Finset.univ := by
          ext ⟨p1, p2⟩
          simp only [S2, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, B1, P2, Protocol.run_bind, iff_true]
          rcases hround p1 with h1 | h1 <;> rcases hround p2 with h2 | h2
          · left; rw [h1]; cases decide (x.1 ≠ y.1) <;> rfl
          · left; rw [h1]; cases decide (x.1 ≠ y.1) <;> rfl
          · left; rw [h1, h2]
          · right; exact ⟨h1, h2⟩
        have hsum2 : (∑ q ∈ S2, w2 q) + (∑ q ∈ B2, w2 q) = 1 := by
          rw [← Finset.sum_union hd2, hu2, (isProbWeight_prodWeight hpw1 hpw1).2]
        have hB2_eq : (∑ q ∈ B2, w2 q) = (∑ p ∈ B1, w1 p) * (∑ p ∈ B1, w1 p) := by
          unfold B2 w2 prodWeight
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        have hB2_le : ∑ q ∈ B2, w2 q ≤ 1 / 4 := by rw [hB2_eq]; nlinarith
        change (3 / 4 : ℝ) ≤ ∑ q ∈ S2, w2 q
        linarith
  · intro k hk
    let baseFam := neqRectFamily hk
    let PiFam1 : RectFamily (BitString m × BitString m) (BitString m × BitString m) k :=
      ⟨fun w => (baseFam.rects w).comap Prod.fst Prod.fst⟩
    let PiFam0 : RectFamily (BitString m × BitString m) (BitString m × BitString m) k :=
      ⟨fun w => (baseFam.rects w).comap Prod.snd Prod.snd⟩
    have hbase := (neq_and_inter_rectFamily_specs.1 hk).2.1
    refine ⟨PiFam1, PiFam0, fun x y _ => ?_, fun x y hdom => ?_⟩
    · have hh : PiFam1.hitCount x y = baseFam.hitCount x.1 y.1 := by
        simp [PiFam1, RectFamily.hitCount]
      rw [hh]
      simpa [CommProb.ofTotal, neqFunc, whichEqProb] using hbase x.1 y.1 rfl
    · have hh : PiFam0.hitCount x y = baseFam.hitCount x.2 y.2 := by
        simp [PiFam0, RectFamily.hitCount]
      rw [hh]
      have hb := hbase x.2 y.2 rfl
      simp only [CommProb.ofTotal, neqFunc] at hb
      simp only [whichEqProb, CommProb.neg] at hdom ⊢
      rw [hb]
      by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2] at hdom ⊢
  · intro k PiFam hPorU
    have hPar : ComputesParityP PiFam (whichEqProb m) := by
      rcases hPorU with hP | hU
      · exact hP
      · exact (up_to_us_and_parityP hU).2
    let PPair := BitString m × BitString m
    let M : Matrix PPair PPair (ZMod 2) := rectHitMatrix (ZMod 2) PiFam
    have hM_rk : M.rank ≤ 2 ^ k := rectHitMatrix_rank_le (ZMod 2) PiFam
    have hM_agree : ∀ x y : PPair, (whichEqProb m).dom x y = true →
        M x y = if x.1 ≠ y.1 then 1 else 0 := by
      intro x y hdom
      have h := hPar x y hdom
      dsimp only [whichEqProb] at h
      by_cases h1 : x.1 ≠ y.1
      · rw [decide_eq_true h1, decide_eq_true_eq] at h
        have h1z : (PiFam.hitCount x y : ZMod 2) = 1 := by
          apply ZMod.val_injective
          rw [ZMod.val_natCast, h]
          rfl
        simp [M, rectHitMatrix, h1, h1z]
      · rw [decide_eq_false h1, decide_eq_false_iff_not] at h
        have h0z : (PiFam.hitCount x y : ZMod 2) = 0 := by
          have hm0 : PiFam.hitCount x y % 2 = 0 := by omega
          apply ZMod.val_injective
          rw [ZMod.val_natCast, hm0]; rfl
        simp [M, rectHitMatrix, h1, h0z]
    let Diag1 := Finset.univ.filter fun z : PPair => M z z = 1
    let Diag0 := Finset.univ.filter fun z : PPair => M z z = 0
    have hpart_D : Diag1.card + Diag0.card = 2 ^ m * 2 ^ m := by
      have hd : Disjoint Diag1 Diag0 := by
        rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; exact one_ne_zero h2
      have hu : Diag1 ∪ Diag0 = Finset.univ := by
        ext z
        simp only [Diag1, Diag0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        have hv : (M z z).val < 2 := ZMod.val_lt _
        have hor : (M z z).val = 0 ∨ (M z z).val = 1 := by omega
        rcases hor with h0 | h1
        · right; apply ZMod.val_injective; exact h0
        · left; apply ZMod.val_injective; exact h1
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ] at hc
      simpa [PPair] using hc.symm
    have hhalf_pow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      simp [pow_succ']
    by_cases hD1 : 2 ^ m * 2 ^ (m - 1) ≤ Diag1.card
    · have hex_z0 : ∃ z₀ : BitString m,
          2 ^ (m - 1) ≤
            (Finset.univ.filter fun z₁ : BitString m => M (z₀, z₁) (z₀, z₁) = 1).card := by
        by_contra hno
        push Not at hno
        have hfib : Diag1.card = ∑ z₀ : BitString m,
            (Finset.univ.filter fun z₁ : BitString m => M (z₀, z₁) (z₀, z₁) = 1).card := by
          have heq : Diag1 = Finset.univ.biUnion fun z₀ : BitString m =>
              (Finset.univ.filter fun z₁ : BitString m => M (z₀, z₁) (z₀, z₁) = 1).image
                (fun z₁ => (z₀, z₁)) := by
            ext ⟨z₀, z₁⟩
            simp only [Diag1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_image]
            exact ⟨fun h => ⟨z₀, z₁, h, rfl⟩,
                   fun ⟨_, _, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
          rw [heq, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun _ _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
          · intro a _ b _ hne
            exact Finset.disjoint_left.mpr fun p ha hb => by
              rcases Finset.mem_image.mp ha with ⟨_, _, heq1⟩
              rcases Finset.mem_image.mp hb with ⟨_, _, heq2⟩
              exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
        have hlt_sum : Diag1.card < ∑ _z₀ : BitString m, 2 ^ (m - 1) := by
          rw [hfib]
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z₀ _ => hno z₀
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul] at hlt_sum
        omega
      rcases hex_z0 with ⟨z₀, hz₀⟩
      let Z₁ := Finset.univ.filter fun z₁ : BitString m => M (z₀, z₁) (z₀, z₁) = 1
      change 2 ^ (m - 1) ≤ Z₁.card at hz₀
      let emb : ↥Z₁ → PPair := fun u => (z₀, u.1)
      have hsub_id : (Matrix.of fun u v : ↥Z₁ => M (emb u) (emb v)) = 1 := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [Matrix.of_apply, Matrix.one_apply, emb, Subtype.mk.injEq]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          exact (Finset.mem_filter.mp hu).2
        · have hdom : (whichEqProb m).dom (z₀, u) (z₀, v) = true := by simp [whichEqProb, huv]
          rw [hM_agree (z₀, u) (z₀, v) hdom]
          simp [huv]
      have hid_rk : (1 : Matrix ↥Z₁ ↥Z₁ (ZMod 2)).rank = Z₁.card := by
        unfold Matrix.rank
        have hr : LinearMap.range (1 : Matrix ↥Z₁ ↥Z₁ (ZMod 2)).mulVecLin = ⊤ := by
          rw [eq_top_iff]; intro v _; exact ⟨v, by simp⟩
        rw [hr, finrank_top, Module.finrank_pi, Fintype.card_coe]
      have hsub_le := submatrix_rank_le M emb emb
      rw [hsub_id, hid_rk] at hsub_le
      have : Z₁.card ≤ 2 ^ k := le_trans hsub_le hM_rk
      omega
    · have hD0 : 2 ^ m * 2 ^ (m - 1) ≤ Diag0.card := by
        have : 2 ^ m * 2 ^ m = 2 * (2 ^ m * 2 ^ (m - 1)) := by
          calc 2 ^ m * 2 ^ m = 2 ^ m * (2 * 2 ^ (m - 1)) := by rw [hhalf_pow]
            _ = 2 * (2 ^ m * 2 ^ (m - 1)) := by ring
        omega
      have hex_z1 : ∃ z₁ : BitString m,
          2 ^ (m - 1) ≤
            (Finset.univ.filter fun z₀ : BitString m => M (z₀, z₁) (z₀, z₁) = 0).card := by
        by_contra hno
        push Not at hno
        have hfib : Diag0.card = ∑ z₁ : BitString m,
            (Finset.univ.filter fun z₀ : BitString m => M (z₀, z₁) (z₀, z₁) = 0).card := by
          have heq : Diag0 = Finset.univ.biUnion fun z₁ : BitString m =>
              (Finset.univ.filter fun z₀ : BitString m => M (z₀, z₁) (z₀, z₁) = 0).image
                (fun z₀ => (z₀, z₁)) := by
            ext ⟨z₀, z₁⟩
            simp only [Diag0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_image]
            exact ⟨fun h => ⟨z₁, z₀, h, rfl⟩,
                   fun ⟨_, _, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
          rw [heq, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun _ _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
          · intro a _ b _ hne
            exact Finset.disjoint_left.mpr fun p ha hb => by
              rcases Finset.mem_image.mp ha with ⟨_, _, heq1⟩
              rcases Finset.mem_image.mp hb with ⟨_, _, heq2⟩
              exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
        have hlt_sum : Diag0.card < ∑ _z₁ : BitString m, 2 ^ (m - 1) := by
          rw [hfib]
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z₁ _ => hno z₁
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul] at hlt_sum
        omega
      rcases hex_z1 with ⟨z₁, hz₁⟩
      let Z₀ := Finset.univ.filter fun z₀ : BitString m => M (z₀, z₁) (z₀, z₁) = 0
      change 2 ^ (m - 1) ≤ Z₀.card at hz₁
      let emb : ↥Z₀ → PPair := fun u => (u.1, z₁)
      let SubM := Matrix.of fun u v : ↥Z₀ => M (emb u) (emb v)
      let J₀ : Matrix ↥Z₀ ↥Z₀ (ZMod 2) := Matrix.of fun _ _ => 1
      have hSub_add_J : SubM + J₀ = 1 := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [SubM, J₀, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, emb,
          Subtype.mk.injEq]
        by_cases huv : u = v
        · subst huv
          rw [(Finset.mem_filter.mp hu).2, zero_add]
          simp
        · have hdom : (whichEqProb m).dom (u, z₁) (v, z₁) = true := by simp [whichEqProb, huv]
          rw [hM_agree (u, z₁) (v, z₁) hdom]
          simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
          decide
      have hrk_ineq : Z₀.card ≤ SubM.rank + 1 := by
        by_cases h0 : Z₀.card = 0
        · omega
        · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨u0_val, hu0⟩
          let u0 : ↥Z₀ := ⟨u0_val, hu0⟩
          let Rest := {u : ↥Z₀ // u ≠ u0}
          let W : Matrix ↥Z₀ Rest (ZMod 2) := Matrix.of fun x y =>
            if x = y.1 then 1 else if x = u0 then 1 else 0
          let L : Matrix Rest ↥Z₀ (ZMod 2) := Matrix.of fun x y => if x.1 = y then 1 else 0
          have hJW : J₀ * W = 0 := by
            ext x y
            simp only [J₀, W, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, one_mul]
            have hsum_eq : (∑ z : ↥Z₀, if z = y.1 then (1 : ZMod 2) else if z = u0 then 1 else 0) =
                (∑ z : ↥Z₀, if z = y.1 then (1 : ZMod 2) else 0) +
                (∑ z : ↥Z₀, if z = u0 then (1 : ZMod 2) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hzy : z = y.1
              · subst hzy; simp [y.2]
              · by_cases hzu : z = u0
                · subst hzu; simp [hzy]
                · simp [hzy, hzu]
            rw [hsum_eq]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            decide
          have hLW : L * W = 1 := by
            ext x y
            simp only [L, W, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            have hterm : ∀ z : ↥Z₀,
                (if x.1 = z then (1 : ZMod 2) else 0) *
                  (if z = y.1 then 1 else if z = u0 then 1 else 0) =
                if z = x.1 then (if x.1 = y.1 then 1 else if x.1 = u0 then 1 else 0) else 0 := by
              intro z
              by_cases hzx : z = x.1
              · subst hzx; simp
              · have hxz : x.1 ≠ z := fun h => hzx h.symm
                simp [hzx, hxz]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x.2]
            by_cases hxy : x = y
            · subst hxy; simp
            · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
              simp [hxy, hxy']
          have hSW : SubM * W = W := by
            have h1 : (SubM + J₀) * W = (1 : Matrix ↥Z₀ ↥Z₀ (ZMod 2)) * W := by rw [hSub_add_J]
            rw [Matrix.add_mul, hJW, add_zero, Matrix.one_mul] at h1
            exact h1
          have hid_rest : (1 : Matrix Rest Rest (ZMod 2)).rank = Fintype.card Rest := by
            unfold Matrix.rank
            have hr : LinearMap.range (1 : Matrix Rest Rest (ZMod 2)).mulVecLin = ⊤ := by
              rw [eq_top_iff]; intro v _; exact ⟨v, by simp⟩
            rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card]
          have hcard_rest : Fintype.card Rest = Z₀.card - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
          have hle_rk : Fintype.card Rest ≤ SubM.rank := by
            calc Fintype.card Rest = (1 : Matrix Rest Rest (ZMod 2)).rank := hid_rest.symm
              _ = (L * (SubM * W)).rank := by rw [hSW, hLW]
              _ ≤ (SubM * W).rank := Matrix.rank_mul_le_right L (SubM * W)
              _ ≤ SubM.rank := Matrix.rank_mul_le_left SubM W
          omega
      have hsub_le := submatrix_rank_le M emb emb
      have : SubM.rank ≤ 2 ^ k := le_trans hsub_le hM_rk
      omega

/-! ##. Discrepancy engine and inner-product separation (`⊕P^cc ⊈ PP^cc ∪ BPP^cc`) -/

/-- Total measure `μ(R)` of a combinatorial rectangle `R` under `μ : X × Y → ℝ`. -/
noncomputable def rectMass {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : X × Y → ℝ) (R : CommRect X Y) : ℝ :=
  ∑ p : X × Y, if R.mem p.1 p.2 = true then μ p else 0

/-- Signed discrepancy `|∑_{(x, y) ∈ R ∩ dom(F)} μ(x, y) · (-1)^{F(x, y)}|` of a rectangle `R`
under `μ : X × Y → ℝ`. -/
noncomputable def rectDisc {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : X × Y → ℝ) (F : CommProb X Y) (R : CommRect X Y) : ℝ :=
  |∑ p : X × Y,
    if R.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
      μ p * BitString.signVal (F.val p.1 p.2)
    else 0|

/-- Bridge to `Cslib.Communication.discrepancy`: for any discrete distribution `ν : PMF (X × Y)`
and total Boolean function `F`, every rectangle's `rectDisc` is bounded by `discrepancy ν F`. -/
theorem rectDisc_le_discrepancy {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ν : PMF (X × Y)) (F : X → Y → Bool) (R : CommRect X Y) :
    rectDisc (fun p => (ν p).toReal) (CommProb.ofTotal F) R ≤ discrepancy ν F := by
  have heq : rectDisc (fun p => (ν p).toReal) (CommProb.ofTotal F) R =
      |∑ x ∈ R.leftSet, ∑ y ∈ R.rightSet, (ν (x, y)).toReal * BitString.signVal (F x y)| := by
    unfold rectDisc
    congr 1
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : X,
        (∑ y : Y,
          if R.mem x y = true ∧ (CommProb.ofTotal F).dom x y = true then
            (ν (x, y)).toReal * BitString.signVal ((CommProb.ofTotal F).val x y)
          else 0) =
        if x ∈ R.leftSet then
          ∑ y ∈ R.rightSet, (ν (x, y)).toReal * BitString.signVal (F x y)
        else 0 := by
      intro x
      by_cases hx : x ∈ R.leftSet
      · simp only [hx, ↓reduceIte]
        have hf : ∀ y : Y,
            (if R.mem x y = true ∧ (CommProb.ofTotal F).dom x y = true then
              (ν (x, y)).toReal * BitString.signVal ((CommProb.ofTotal F).val x y)
             else 0) =
            if y ∈ R.rightSet then (ν (x, y)).toReal * BitString.signVal (F x y) else 0 := by
          intro y
          by_cases hy : y ∈ R.rightSet <;> simp [CommRect.mem, CommProb.ofTotal, hx, hy]
        simp_rw [hf, ← Finset.sum_filter]
        have hs : (Finset.univ.filter fun y => y ∈ R.rightSet) = R.rightSet := by ext y; simp
        rw [hs]
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by simp [CommRect.mem, hx]
    simp_rw [hrow, ← Finset.sum_filter]
    have hsx : (Finset.univ.filter fun x => x ∈ R.leftSet) = R.leftSet := by ext x; simp
    rw [hsx]
  rw [heq]
  exact abs_sum_le_discrepancy ν F R.leftSet R.rightSet

/-- **Discrepancy lower-bound engine for `BPP^cc` and `PP^cc`**: if `μ` is supported on `dom(F)`
and `rectDisc μ F R ≤ δ` for every rectangle `R`, then
1. every `BPP^cc` protocol of depth `≤ c` satisfies `1 ≤ 2 * 2^c * δ`;
2. every `PP^cc` protocol over `Fin (2 ^ r)` of depth `≤ c` satisfies `1 ≤ 2^(r + c) * δ`. -/
theorem discrepancy_bpp_and_pp_lb {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {μ : X × Y → ℝ} {F : CommProb X Y} {δ : ℝ}
    (hμ : IsProbWeight μ)
    (hsupp : ∀ p : X × Y, F.dom p.1 p.2 = false → μ p = 0)
    (hδ_nn : 0 ≤ δ)
    (hdisc : ∀ R : CommRect X Y, rectDisc μ F R ≤ δ) :
    (∀ {Ω : Type} [Fintype Ω] {c : ℕ} (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool),
      (∀ ω, (PiFam ω).depth ≤ c) → ComputesBPP w PiFam F → 1 ≤ 2 * (2 ^ c : ℝ) * δ) ∧
    (∀ {r c : ℕ} (PiFam : Fin (2 ^ r) → Protocol X Y Bool),
      (∀ ω, (PiFam ω).depth ≤ c) → ComputesPP PiFam F → 1 ≤ (2 ^ (r + c) : ℝ) * δ) := by
  have hdet_corr : ∀ {c : ℕ} (P : Protocol X Y Bool), P.depth ≤ c →
      (∑ p : X × Y, μ p * (if P.run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) ≤
        (2 ^ c : ℝ) * δ := by
    intro c P hPc
    have hsign_prod : ∀ p : X × Y, F.dom p.1 p.2 = true →
        (if P.run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) =
        BitString.signVal (P.run p.1 p.2) * BitString.signVal (F.val p.1 p.2) := by
      intro p _
      cases P.run p.1 p.2 <;> cases F.val p.1 p.2 <;> simp [BitString.signVal]
    have hpart_leaf : ∀ p : X × Y,
        μ p * (if P.run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) =
        ∑ ℓ : Fin P.leafCount,
          BitString.signVal (P.leafOutput ℓ) *
            (if (protocolLeafRect P ℓ).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
              μ p * BitString.signVal (F.val p.1 p.2)
             else 0) := by
      intro p
      by_cases hdom : F.dom p.1 p.2 = true
      · rw [hsign_prod p hdom, Protocol.run_eq_leafOutput_leaf P p.1 p.2]
        let ℓ₀ := P.leaf p.1 p.2
        have hsingle : ∀ ℓ : Fin P.leafCount,
            BitString.signVal (P.leafOutput ℓ) *
              (if (protocolLeafRect P ℓ).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
                μ p * BitString.signVal (F.val p.1 p.2)
               else 0) =
            if ℓ = ℓ₀ then
              BitString.signVal (P.leafOutput ℓ₀) * (μ p * BitString.signVal (F.val p.1 p.2))
            else 0 := by
          intro ℓ
          by_cases hℓ : ℓ = ℓ₀
          · rw [hℓ]
            have hm : (protocolLeafRect P ℓ₀).mem p.1 p.2 = true :=
              (mem_protocolLeafRect_iff P ℓ₀ p.1 p.2).mpr rfl
            simp [hm, hdom]
          · have hm : (protocolLeafRect P ℓ).mem p.1 p.2 ≠ true := fun h =>
              hℓ ((mem_protocolLeafRect_iff P ℓ p.1 p.2).mp h).symm
            simp [hm, hℓ]
        rw [Finset.sum_congr rfl fun ℓ _ => hsingle ℓ, Finset.sum_ite_eq' Finset.univ ℓ₀]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      · have hf : F.dom p.1 p.2 = false := Bool.eq_false_iff.mpr hdom
        rw [hsupp p hf]
        simp [hf]
    simp_rw [hpart_leaf]
    rw [Finset.sum_comm]
    calc
      (∑ ℓ : Fin P.leafCount, ∑ p : X × Y,
          BitString.signVal (P.leafOutput ℓ) *
            (if (protocolLeafRect P ℓ).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
              μ p * BitString.signVal (F.val p.1 p.2)
             else 0))
        = ∑ ℓ : Fin P.leafCount, BitString.signVal (P.leafOutput ℓ) *
            (∑ p : X × Y,
              if (protocolLeafRect P ℓ).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
                μ p * BitString.signVal (F.val p.1 p.2)
              else 0) := by
            refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ℓ : Fin P.leafCount, |BitString.signVal (P.leafOutput ℓ) *
            (∑ p : X × Y,
              if (protocolLeafRect P ℓ).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
                μ p * BitString.signVal (F.val p.1 p.2)
              else 0)| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ = ∑ ℓ : Fin P.leafCount, rectDisc μ F (protocolLeafRect P ℓ) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [abs_mul]
            have hbs : |BitString.signVal (P.leafOutput ℓ)| = 1 := by
              cases P.leafOutput ℓ <;> simp [BitString.signVal]
            rw [hbs, one_mul]; rfl
      _ ≤ ∑ _ℓ : Fin P.leafCount, δ := Finset.sum_le_sum fun ℓ _ => hdisc (protocolLeafRect P ℓ)
      _ = (P.leafCount : ℝ) * δ := by simp
      _ ≤ (2 ^ c : ℝ) * δ := by
            have hcle : P.leafCount ≤ 2 ^ c :=
              le_trans (Protocol.leafCount_le_two_pow_depth P) (Nat.pow_le_pow_right (by omega) hPc)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) hδ_nn
  refine ⟨fun {Ω} _ {c} w PiFam hdepth ⟨hw, hBPP⟩ => ?_, fun {r c} PiFam hdepth hPP => ?_⟩
  · classical
    have hpt : ∀ p : X × Y,
        (1 / 2 : ℝ) * μ p ≤ μ p * ∑ ω : Ω,
          w ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
      intro p
      cases hdom : F.dom p.1 p.2
      · rw [hsupp p hdom]; simp
      · rw [mul_comm (1 / 2 : ℝ) (μ p)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ.1 p)
        have hsucc := hBPP p.1 p.2 hdom
        let G := Finset.univ.filter fun ω : Ω => (PiFam ω).run p.1 p.2 = F.val p.1 p.2
        let B := Finset.univ.filter fun ω : Ω => (PiFam ω).run p.1 p.2 ≠ F.val p.1 p.2
        have hd : Disjoint G B := by
          rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact h2 h1
        have hu : G ∪ B = Finset.univ := by
          ext ω
          simp only [G, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact eq_or_ne _ _
        have hGB : (∑ ω ∈ G, w ω) + (∑ ω ∈ B, w ω) = 1 := by
          rw [← Finset.sum_union hd, hu, hw.2]
        have hexp : (∑ ω : Ω,
            w ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
            (∑ ω ∈ G, w ω) - (∑ ω ∈ B, w ω) := by
          rw [← hu, Finset.sum_union hd]
          have hG : (∑ ω ∈ G,
              w ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
              ∑ ω ∈ G, w ω := Finset.sum_congr rfl fun ω hω => by
            simp [(Finset.mem_filter.mp hω).2]
          have hB : (∑ ω ∈ B,
              w ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
              -(∑ ω ∈ B, w ω) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun ω hω => by
              simp [(Finset.mem_filter.mp hω).2]
          rw [hG, hB]; ring
        rw [hexp]; linarith
    have hsum_lb : (1 / 2 : ℝ) ≤
        ∑ ω : Ω, w ω * ∑ p : X × Y,
          μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∑ p : X × Y, μ p := by rw [hμ.2, mul_one]
        _ = ∑ p : X × Y, (1 / 2 : ℝ) * μ p := Finset.mul_sum _ _ _
        _ ≤ ∑ p : X × Y, μ p * ∑ ω : Ω,
              w ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) :=
            Finset.sum_le_sum fun p _ => hpt p
        _ = ∑ p : X × Y, ∑ ω : Ω,
              w ω * (μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by ring
        _ = ∑ ω : Ω, w ω * ∑ p : X × Y,
              μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    have hsum_ub : (∑ ω : Ω, w ω * ∑ p : X × Y,
          μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) ≤
        (2 ^ c : ℝ) * δ := by
      calc
        _ ≤ ∑ ω : Ω, w ω * ((2 ^ c : ℝ) * δ) :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hdet_corr (PiFam ω) (hdepth ω)) (hw.1 ω)
        _ = (∑ ω : Ω, w ω) * ((2 ^ c : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
        _ = (2 ^ c : ℝ) * δ := by rw [hw.2, one_mul]
    linarith
  · have hpt : ∀ p : X × Y,
        ((1 : ℝ) / (2 ^ r : ℝ)) * μ p ≤ μ p * ∑ ω : Fin (2 ^ r),
          unifCoinWeight r ω * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
      intro p
      cases hdom : F.dom p.1 p.2
      · rw [hsupp p hdom]; simp
      · rw [mul_comm ((1 : ℝ) / (2 ^ r : ℝ)) (μ p)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ.1 p)
        have hsucc := hPP p.1 p.2 hdom
        let G := Finset.univ.filter fun ω : Fin (2 ^ r) => (PiFam ω).run p.1 p.2 = F.val p.1 p.2
        let B := Finset.univ.filter fun ω : Fin (2 ^ r) => (PiFam ω).run p.1 p.2 ≠ F.val p.1 p.2
        have hd : Disjoint G B := by
          rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact h2 h1
        have hu : G ∪ B = Finset.univ := by
          ext ω
          simp only [G, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact eq_or_ne _ _
        have hcard_GB : G.card + B.card = 2 ^ r := by
          have hc := Finset.card_union_of_disjoint hd
          rw [hu, Finset.card_univ, Fintype.card_fin] at hc; omega
        change 2 ^ r < 2 * G.card at hsucc
        have hdiff_ge1 : B.card + 1 ≤ G.card := by omega
        have hexp : (∑ ω : Fin (2 ^ r),
            unifCoinWeight r ω *
              (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
            ((G.card : ℝ) - (B.card : ℝ)) / (2 ^ r : ℝ) := by
          rw [← hu, Finset.sum_union hd]
          unfold unifCoinWeight
          have hG : (∑ ω ∈ G, ((1 : ℝ) / (2 ^ r : ℝ)) *
              (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
              (G.card : ℝ) / (2 ^ r : ℝ) := by
            have hc : ∀ ω ∈ G, ((1 : ℝ) / (2 ^ r : ℝ)) *
                (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) =
                (1 : ℝ) / (2 ^ r : ℝ) := fun ω hω => by
              simp [(Finset.mem_filter.mp hω).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
          have hB : (∑ ω ∈ B, ((1 : ℝ) / (2 ^ r : ℝ)) *
              (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) =
              -(B.card : ℝ) / (2 ^ r : ℝ) := by
            have hc : ∀ ω ∈ B, ((1 : ℝ) / (2 ^ r : ℝ)) *
                (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) =
                -((1 : ℝ) / (2 ^ r : ℝ)) := fun ω hω => by
              simp [(Finset.mem_filter.mp hω).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
          rw [hG, hB]; ring
        rw [hexp]
        have hpos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
        have h1 : (1 : ℝ) ≤ (G.card : ℝ) - (B.card : ℝ) := by
          have : (B.card : ℝ) + 1 ≤ (G.card : ℝ) := by exact_mod_cast hdiff_ge1
          linarith
        exact div_le_div_of_nonneg_right h1 hpos.le
    have hsum_lb : (1 : ℝ) / (2 ^ r : ℝ) ≤
        ∑ ω : Fin (2 ^ r), unifCoinWeight r ω * ∑ p : X × Y,
          μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
      calc
        (1 : ℝ) / (2 ^ r : ℝ) = ((1 : ℝ) / (2 ^ r : ℝ)) * ∑ p : X × Y, μ p := by
            rw [hμ.2, mul_one]
        _ = ∑ p : X × Y, ((1 : ℝ) / (2 ^ r : ℝ)) * μ p := Finset.mul_sum _ _ _
        _ ≤ ∑ p : X × Y, μ p * ∑ ω : Fin (2 ^ r),
              unifCoinWeight r ω *
                (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) :=
            Finset.sum_le_sum fun p _ => hpt p
        _ = ∑ p : X × Y, ∑ ω : Fin (2 ^ r),
              unifCoinWeight r ω *
                (μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by ring
        _ = ∑ ω : Fin (2 ^ r), unifCoinWeight r ω * ∑ p : X × Y,
              μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    have hpw_r := isProbWeight_unifCoinWeight r
    have hsum_ub : (∑ ω : Fin (2 ^ r), unifCoinWeight r ω * ∑ p : X × Y,
          μ p * (if (PiFam ω).run p.1 p.2 = F.val p.1 p.2 then (1 : ℝ) else -1)) ≤
        (2 ^ c : ℝ) * δ := by
      calc
        _ ≤ ∑ ω : Fin (2 ^ r), unifCoinWeight r ω * ((2 ^ c : ℝ) * δ) :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hdet_corr (PiFam ω) (hdepth ω)) (hpw_r.1 ω)
        _ = (∑ ω : Fin (2 ^ r), unifCoinWeight r ω) * ((2 ^ c : ℝ) * δ) :=
            (Finset.sum_mul _ _ _).symm
        _ = (2 ^ c : ℝ) * δ := by rw [hpw_r.2, one_mul]
    have hle : (1 : ℝ) / (2 ^ r : ℝ) ≤ (2 ^ c : ℝ) * δ := le_trans hsum_lb hsum_ub
    have hpos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have h1 : (2 ^ r : ℝ) * ((1 : ℝ) / (2 ^ r : ℝ)) = 1 := by field_simp [hpos.ne']
    have h2 : (2 ^ r : ℝ) * ((2 ^ c : ℝ) * δ) = (2 ^ (r + c) : ℝ) * δ := by
      rw [pow_add]; ring
    linarith

/-- Uniform 2D distribution `(x, y) ↦ 1 / 4^n` on `BitString n × BitString n`. -/
noncomputable def unif2DWeight (n : ℕ) : BitString n × BitString n → ℝ :=
  fun _ => (1 : ℝ) / (4 ^ n : ℝ)

theorem isProbWeight_unif2DWeight (n : ℕ) : IsProbWeight (unif2DWeight n) := by
  refine ⟨fun _ => by unfold unif2DWeight; positivity, ?_⟩
  unfold unif2DWeight
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have h4 : ((2 ^ n * 2 ^ n : ℕ) : ℝ) = (4 ^ n : ℝ) := by
    push_cast
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [h4]
  have hpos : (0 : ℝ) < (4 ^ n : ℝ) := by positivity
  field_simp [hpos.ne']

/-- **Hadamard discrepancy bound and `⊕P^cc ⊈ PP^cc ∪ BPP^cc` separation on `IP_n`**:
1. `IP_n ∈ ⊕P^cc` at cost `k` whenever `n ≤ 2 ^ k`;
2. Every rectangle `R` satisfies `rectDisc (unif2DWeight n) (ofTotal (ip2Func n)) R ^ 2 ≤ 1 / 2^n`;
3. Every `PP^cc` protocol (`r` coins, depth `≤ c`) satisfies `n ≤ 2 * (r + c)`, and every `BPP^cc`
   protocol (depth `≤ c`) satisfies `n ≤ 2 * (c + 1)`. -/
theorem ip2_discrepancy_and_parityP_vs_pp_separation (n : ℕ) :
    (∀ {k : ℕ} (hk : n ≤ 2 ^ k),
      ComputesParityP (interRectFamily hk) (CommProb.ofTotal (ip2Func n))) ∧
    (∀ R : CommRect (BitString n) (BitString n),
      rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R ^ 2 ≤
        (1 : ℝ) / (2 ^ n : ℝ)) ∧
    (∀ {r c : ℕ} (PiFam : Fin (2 ^ r) → Protocol (BitString n) (BitString n) Bool),
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesPP PiFam (CommProb.ofTotal (ip2Func n)) → n ≤ 2 * (r + c)) ∧
    (∀ {Ω : Type} [Fintype Ω] {c : ℕ} (w : Ω → ℝ)
        (PiFam : Ω → Protocol (BitString n) (BitString n) Bool),
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesBPP w PiFam (CommProb.ofTotal (ip2Func n)) → n ≤ 2 * (c + 1)) := by
  have hpar : ∀ {k : ℕ} (hk : n ≤ 2 ^ k),
      ComputesParityP (interRectFamily hk) (CommProb.ofTotal (ip2Func n)) := by
    intro k hk x y _
    have hhit : (interRectFamily hk).hitCount x y =
        (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card := by
      unfold RectFamily.hitCount
      refine Finset.card_bij
        (fun w hw => ⟨w.val, by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [interRectFamily] at hm
          by_cases hlt : w.val < n
          · exact hlt
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm⟩)
        (fun w hw => by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [interRectFamily] at hm
          by_cases hlt : w.val < n
          · simp only [hlt, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
              Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact hm
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun i hi => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hxi, hyi⟩
          simp [interRectFamily, i.isLt, CommRect.mem, hxi, hyi], rfl⟩)
    rw [hhit]
    rfl
  have hortho : ∀ y₁ y₂ : BitString n,
      (∑ x : BitString n, BitString.signVal (ip2Func n x y₁) * BitString.signVal (ip2Func n x y₂)) =
      if y₁ = y₂ then (2 ^ n : ℝ) else 0 := by
    intro y₁ y₂
    have hprod : ∀ x : BitString n,
        BitString.signVal (ip2Func n x y₁) * BitString.signVal (ip2Func n x y₂) =
        BitString.signVal (ip2Func n x (xorCoins y₁ y₂)) := by
      intro x
      have hcomm1 : ip2Func n x y₁ = ip2Func n y₁ x := by simp only [ip2Func, and_comm]
      have hcomm2 : ip2Func n x y₂ = ip2Func n y₂ x := by simp only [ip2Func, and_comm]
      have hcomm3 : ip2Func n x (xorCoins y₁ y₂) = ip2Func n (xorCoins y₁ y₂) x := by
        simp only [ip2Func, and_comm]
      rw [hcomm1, hcomm2, hcomm3, ← ip2Func_xor_eq, signVal_xor]
    simp_rw [hprod]
    by_cases hy : y₁ = y₂
    · subst hy
      have h0 : ∀ x : BitString n, ip2Func n x (xorCoins y₁ y₁) = false := by
        intro x
        have hz : xorCoins y₁ y₁ = fun _ => false := by funext i; simp [xorCoins]
        rw [hz]; simp [ip2Func]
      simp_rw [h0]
      simp [BitString.signVal]
    · have hex_i : ∃ i₀ : Fin n, xorCoins y₁ y₂ i₀ = true := by
        by_contra hno; push Not at hno; apply hy; funext i
        have hi := hno i; unfold xorCoins at hi
        cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp [hy1, hy2] at hi ⊢
      rcases hex_i with ⟨i₀, hi₀⟩
      simp only [hy, ↓reduceIte]
      have hflip_sum : (∑ x : BitString n, BitString.signVal (ip2Func n x (xorCoins y₁ y₂))) =
          -(∑ x : BitString n, BitString.signVal (ip2Func n x (xorCoins y₁ y₂))) := by
        conv_lhs =>
          rw [← Equiv.sum_comp
            { toFun := fun x => flipBit x i₀
              invFun := fun x => flipBit x i₀
              left_inv := fun x => flipBit_involutive x i₀
              right_inv := fun x => flipBit_involutive x i₀ }]
        simp only [Equiv.coe_fn_mk]
        have hterm : ∀ x : BitString n,
            BitString.signVal (ip2Func n (flipBit x i₀) (xorCoins y₁ y₂)) =
            -BitString.signVal (ip2Func n x (xorCoins y₁ y₂)) := by
          intro x
          have hsym1 : ip2Func n (flipBit x i₀) (xorCoins y₁ y₂) =
              ip2Func n (xorCoins y₁ y₂) (flipBit x i₀) := by simp only [ip2Func, and_comm]
          have hsym2 : ip2Func n x (xorCoins y₁ y₂) = ip2Func n (xorCoins y₁ y₂) x := by
            simp only [ip2Func, and_comm]
          rw [hsym1, hsym2, ip2Func_flipBit_right _ x i₀ hi₀, signVal_not]
        simp_rw [hterm, Finset.sum_neg_distrib]
      linarith
  have hdisc_sq : ∀ R : CommRect (BitString n) (BitString n),
      rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R ^ 2 ≤
        (1 : ℝ) / (2 ^ n : ℝ) := by
    intro R
    let g : BitString n → ℝ := fun x => ∑ y ∈ R.rightSet, BitString.signVal (ip2Func n x y)
    have hcs : (∑ x ∈ R.leftSet, g x) ^ 2 ≤ (R.leftSet.card : ℝ) * ∑ x ∈ R.leftSet, g x ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq R.leftSet (fun _ => (1 : ℝ)) g
      simpa using h
    have hsub_univ : ∑ x ∈ R.leftSet, g x ^ 2 ≤ ∑ x : BitString n, g x ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (g x)
    have hparseval : (∑ x : BitString n, g x ^ 2) = (R.rightSet.card : ℝ) * (2 ^ n : ℝ) := by
      have hsq : ∀ x : BitString n, g x ^ 2 =
          ∑ y₁ ∈ R.rightSet, ∑ y₂ ∈ R.rightSet,
            BitString.signVal (ip2Func n x y₁) * BitString.signVal (ip2Func n x y₂) := by
        intro x; simp only [g, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      calc
        (∑ y₁ ∈ R.rightSet, ∑ x : BitString n, ∑ y₂ ∈ R.rightSet,
            BitString.signVal (ip2Func n x y₁) * BitString.signVal (ip2Func n x y₂))
          = ∑ y₁ ∈ R.rightSet, ∑ y₂ ∈ R.rightSet, ∑ x : BitString n,
              BitString.signVal (ip2Func n x y₁) * BitString.signVal (ip2Func n x y₂) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y₁ ∈ R.rightSet, ∑ y₂ ∈ R.rightSet, if y₁ = y₂ then (2 ^ n : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => hortho y₁ y₂
        _ = ∑ y₁ ∈ R.rightSet, (2 ^ n : ℝ) := by
              refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
              simp [hy₁]
        _ = (R.rightSet.card : ℝ) * (2 ^ n : ℝ) := by simp
    have hrect_sum_eq : rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R =
        |(∑ x ∈ R.leftSet, g x)| / (4 ^ n : ℝ) := by
      unfold rectDisc unif2DWeight
      have hsum_eq : (∑ p : BitString n × BitString n,
          if R.mem p.1 p.2 = true ∧ (CommProb.ofTotal (ip2Func n)).dom p.1 p.2 = true then
            ((1 : ℝ) / (4 ^ n : ℝ)) *
              BitString.signVal ((CommProb.ofTotal (ip2Func n)).val p.1 p.2)
          else 0) = ((1 : ℝ) / (4 ^ n : ℝ)) * ∑ x ∈ R.leftSet, g x := by
        rw [Fintype.sum_prod_type]
        have hrow : ∀ x : BitString n,
            (∑ y : BitString n,
              if R.mem x y = true ∧ (CommProb.ofTotal (ip2Func n)).dom x y = true then
                ((1 : ℝ) / (4 ^ n : ℝ)) *
                  BitString.signVal ((CommProb.ofTotal (ip2Func n)).val x y)
              else 0) =
            if x ∈ R.leftSet then ((1 : ℝ) / (4 ^ n : ℝ)) * g x else 0 := by
          intro x
          by_cases hx : x ∈ R.leftSet
          · simp only [hx, ↓reduceIte]
            have hfilter : ∀ y : BitString n,
                (if R.mem x y = true ∧ (CommProb.ofTotal (ip2Func n)).dom x y = true then
                  ((1 : ℝ) / (4 ^ n : ℝ)) *
                    BitString.signVal ((CommProb.ofTotal (ip2Func n)).val x y)
                 else 0) =
                if y ∈ R.rightSet then
                  ((1 : ℝ) / (4 ^ n : ℝ)) * BitString.signVal (ip2Func n x y)
                else 0 := by
              intro y
              by_cases hy : y ∈ R.rightSet <;> simp [CommRect.mem, CommProb.ofTotal, hx, hy]
            simp_rw [hfilter, ← Finset.sum_filter]
            have hf : (Finset.univ.filter fun y => y ∈ R.rightSet) = R.rightSet := by ext y; simp
            rw [hf, ← Finset.mul_sum]
          · simp only [hx, ↓reduceIte]
            exact Finset.sum_eq_zero fun y _ => by simp [CommRect.mem, hx]
        simp_rw [hrow, ← Finset.sum_filter]
        have hfx : (Finset.univ.filter fun x => x ∈ R.leftSet) = R.leftSet := by ext x; simp
        rw [hfx, ← Finset.mul_sum]
      rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (4 ^ n : ℝ))]
      ring
    rw [hrect_sum_eq, div_pow, sq_abs]
    have hA_le : (R.leftSet.card : ℝ) ≤ (2 ^ n : ℝ) := by
      have : R.leftSet.card ≤ (Finset.univ : Finset (BitString n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa using (show (R.leftSet.card : ℝ) ≤ ((Finset.univ : Finset (BitString n)).card : ℝ) by
        exact_mod_cast this)
    have hB_le : (R.rightSet.card : ℝ) ≤ (2 ^ n : ℝ) := by
      have : R.rightSet.card ≤ (Finset.univ : Finset (BitString n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa using (show (R.rightSet.card : ℝ) ≤ ((Finset.univ : Finset (BitString n)).card : ℝ) by
        exact_mod_cast this)
    have hnum_le : (∑ x ∈ R.leftSet, g x) ^ 2 ≤ (2 ^ n : ℝ) * ((2 ^ n : ℝ) * (2 ^ n : ℝ)) := by
      calc
        (∑ x ∈ R.leftSet, g x) ^ 2 ≤ (R.leftSet.card : ℝ) * ∑ x ∈ R.leftSet, g x ^ 2 := hcs
        _ ≤ (R.leftSet.card : ℝ) * ∑ x : BitString n, g x ^ 2 :=
            mul_le_mul_of_nonneg_left hsub_univ (Nat.cast_nonneg _)
        _ = (R.leftSet.card : ℝ) * ((R.rightSet.card : ℝ) * (2 ^ n : ℝ)) := by rw [hparseval]
        _ ≤ (2 ^ n : ℝ) * ((2 ^ n : ℝ) * (2 ^ n : ℝ)) := by
            refine mul_le_mul hA_le (mul_le_mul_of_nonneg_right hB_le (by positivity))
              (by positivity) (by positivity)
    have hden_eq :
        ((4 ^ n : ℝ) ^ 2) = (2 ^ n : ℝ) * ((2 ^ n : ℝ) * ((2 ^ n : ℝ) * (2 ^ n : ℝ))) := by
      have h4 : (4 ^ n : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      rw [h4]; ring
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) h2n_pos, hden_eq]
    nlinarith
  let δ := Real.sqrt ((1 : ℝ) / (2 ^ n : ℝ))
  have hdisc_le : ∀ R, rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R ≤ δ := by
    intro R
    have hnn : 0 ≤ rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R := abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (hdisc_sq R)
  have heng := discrepancy_bpp_and_pp_lb (isProbWeight_unif2DWeight n)
    (fun _ h => by cases h) (Real.sqrt_nonneg _) hdisc_le
  have hδ_sq : δ ^ 2 = (1 : ℝ) / (2 ^ n : ℝ) := Real.sq_sqrt (by positivity)
  refine ⟨hpar, hdisc_sq, fun {r c} PiFam hd hPP => ?_, fun {Ω} _ {c} w PiFam hd hBPP => ?_⟩
  · have h1 := heng.2 PiFam hd hPP
    have hsq := sq_le_sq' (by linarith) h1
    rw [one_pow, mul_pow, hδ_sq] at hsq
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hmul : (2 ^ n : ℝ) ≤ ((2 ^ (r + c) : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsq hpos.le
      field_simp [hpos.ne'] at this
      linarith
    have hpow_eq : ((2 ^ (r + c) : ℝ) ^ 2) = ((2 ^ (2 * (r + c)) : ℕ) : ℝ) := by
      push_cast; rw [Nat.mul_comm 2 (r + c), pow_mul, sq]
    rw [hpow_eq] at hmul
    have hnat : 2 ^ n ≤ 2 ^ (2 * (r + c)) := by exact_mod_cast hmul
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat
  · have h1 := heng.1 w PiFam hd hBPP
    have hsq := sq_le_sq' (by linarith) h1
    rw [one_pow, mul_pow, mul_pow, hδ_sq] at hsq
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hmul : (2 ^ n : ℝ) ≤ 4 * ((2 ^ c : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsq hpos.le
      field_simp [hpos.ne'] at this
      linarith
    have hpow_eq : (4 : ℝ) * ((2 ^ c : ℝ) ^ 2) = ((2 ^ (2 * (c + 1)) : ℕ) : ℝ) := by
      push_cast; rw [Nat.mul_add, pow_add, Nat.mul_comm 2 c, pow_mul]; ring
    rw [hpow_eq] at hmul
    have hnat : 2 ^ n ≤ 2 ^ (2 * (c + 1)) := by exact_mod_cast hmul
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat

/-! ##. Unbiased-rectangle peeling (`UPostBPP_□^cc`) and composed majority -/

/-- `μ`-mass of `b`-inputs inside rectangle `R`: `μ(R ∩ F⁻¹(b))`. -/
noncomputable def rectBitMass {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : X × Y → ℝ) (F : CommProb X Y) (R : CommRect X Y) (b : Bool) : ℝ :=
  ∑ p : X × Y, if R.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b then μ p else 0

/-- A rectangle `R` is `μ`-unbiased with respect to `F` if `μ(R ∩ F⁻¹(1))` and `μ(R ∩ F⁻¹(0))` lie
within a factor of `2` of each other. -/
def IsMuUnbiased {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : X × Y → ℝ) (F : CommProb X Y) (R : CommRect X Y) : Prop :=
  (1 / 2 : ℝ) * rectBitMass μ F R false ≤ rectBitMass μ F R true ∧
  rectBitMass μ F R true ≤ 2 * rectBitMass μ F R false

/-- **Unbiased-rectangle peeling lower bound for `UPostBPP_□^cc`**: if `μ` is supported on
`dom(F)` and a product reference distribution `ρ = ρ_A × ρ_B` certifies that every rectangle of
`ρ`-mass `≥ δ` is `μ`-unbiased and every rectangle of `ρ`-mass `≥ 1 / 2` has positive `μ`-mass,
then every cost-`k` `UPostBPP_□^cc` protocol satisfies `1 < 2 * 2^k * √δ` and
`1 < 4 * 4^k * δ`. -/
theorem upostBPPRect_unbiased_peeling_lb {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {μ : X × Y → ℝ} {ρ_A : X → ℝ} {ρ_B : Y → ℝ}
    {F : CommProb X Y} {δ : ℝ} {k : ℕ}
    (hμ : IsProbWeight μ)
    (hsupp : ∀ p : X × Y, F.dom p.1 p.2 = false → μ p = 0)
    (hρA : IsProbWeight ρ_A) (hρB : IsProbWeight ρ_B)
    (hδ_pos : 0 < δ)
    (hunb : ∀ R : CommRect X Y, δ ≤ rectMass (prodWeight ρ_A ρ_B) R → IsMuUnbiased μ F R)
    (hpos_half : ∀ R : CommRect X Y,
      (1 / 2 : ℝ) ≤ rectMass (prodWeight ρ_A ρ_B) R → 0 < rectMass μ R)
    {w : Fin (2 ^ k) → ℝ} {PiFam : LabeledRectFamily X Y k}
    (hUPost : ComputesUPostBPPRect w PiFam F) :
    1 < 2 * (2 ^ k : ℝ) * Real.sqrt δ ∧ 1 < 4 * (4 ^ k : ℝ) * δ := by
  let ρ := prodWeight ρ_A ρ_B
  have hρ_fact : ∀ R : CommRect X Y,
      rectMass ρ R = (∑ x ∈ R.leftSet, ρ_A x) * (∑ y ∈ R.rightSet, ρ_B y) := by
    intro R
    unfold rectMass
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : X,
        (∑ y : Y, if R.mem x y = true then ρ (x, y) else 0) =
        if x ∈ R.leftSet then ρ_A x * (∑ y ∈ R.rightSet, ρ_B y) else 0 := by
      intro x
      by_cases hx : x ∈ R.leftSet
      · simp only [hx, ↓reduceIte, Finset.mul_sum]
        have hf : ∀ y : Y, (if R.mem x y = true then ρ (x, y) else 0) =
            if y ∈ R.rightSet then ρ_A x * ρ_B y else 0 := fun y => by
          by_cases hy : y ∈ R.rightSet <;> simp [CommRect.mem, ρ, prodWeight, hx, hy]
        simp_rw [hf, ← Finset.sum_filter]
        have hs : (Finset.univ.filter fun y => y ∈ R.rightSet) = R.rightSet := by ext y; simp
        rw [hs]
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by simp [CommRect.mem, hx]
    simp_rw [hrow, ← Finset.sum_filter]
    have hsx : (Finset.univ.filter fun x => x ∈ R.leftSet) = R.leftSet := by ext x; simp
    rw [hsx, ← Finset.sum_mul]
  have hex_biased : ∀ Q : CommRect X Y, 0 < rectMass μ Q →
      ∃ i : Fin (2 ^ k), 0 < w i ∧ ¬IsMuUnbiased μ F (Q.inter (PiFam.rects i)) := by
    intro Q hQ_pos
    by_contra hno
    push Not at hno
    have hpt_strict : ∀ p : X × Y, Q.mem p.1 p.2 = true → F.dom p.1 p.2 = true → 0 < μ p →
        0 < μ p * (∑ i : Fin (2 ^ k),
          w i * (if (PiFam.rects i).mem p.1 p.2 = true then
            (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
          else 0)) := by
      intro p hmQ hdom hμp
      refine mul_pos hμp ?_
      have hup := hUPost.2 p.1 p.2 hdom
      let RightI := Finset.univ.filter fun i : Fin (2 ^ k) =>
        (PiFam.rects i).mem p.1 p.2 = true ∧ PiFam.labels i = F.val p.1 p.2
      let WrongI := Finset.univ.filter fun i : Fin (2 ^ k) =>
        (PiFam.rects i).mem p.1 p.2 = true ∧ PiFam.labels i = !(F.val p.1 p.2)
      have hpay : (∑ i : Fin (2 ^ k),
          w i * (if (PiFam.rects i).mem p.1 p.2 = true then
            (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
          else 0)) =
          (∑ i ∈ RightI, w i) - 2 * (∑ i ∈ WrongI, w i) := by
        have hterm : ∀ i : Fin (2 ^ k),
            w i * (if (PiFam.rects i).mem p.1 p.2 = true then
              (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
            else 0) =
            (if i ∈ RightI then w i else 0) - 2 * (if i ∈ WrongI then w i else 0) := by
          intro i
          by_cases hm : (PiFam.rects i).mem p.1 p.2 = true
          · cases hl : PiFam.labels i <;> cases hFv : F.val p.1 p.2 <;>
              simp [RightI, WrongI, hm, hl, hFv] <;> ring
          · simp [RightI, WrongI, hm]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        simp
      rw [hpay]
      linarith
    have hex_p0 : ∃ p₀ : X × Y, Q.mem p₀.1 p₀.2 = true ∧ F.dom p₀.1 p₀.2 = true ∧ 0 < μ p₀ := by
      by_contra hall0
      push Not at hall0
      have h0 : rectMass μ Q ≤ 0 := by
        unfold rectMass
        refine Finset.sum_nonpos fun p _ => ?_
        split_ifs with hmQ
        · cases hd : F.dom p.1 p.2
          · rw [hsupp p hd]
          · exact hall0 p hmQ hd
        · exact le_rfl
      linarith
    have hpos_total : 0 < ∑ p : X × Y,
        if Q.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
          μ p * (∑ i : Fin (2 ^ k),
            w i * (if (PiFam.rects i).mem p.1 p.2 = true then
              (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
            else 0))
        else 0 := by
      rcases hex_p0 with ⟨p₀, hm0, hd0, hμ0⟩
      refine Finset.sum_pos' (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
      · split_ifs with hp
        · by_cases hμp : 0 < μ p
          · exact le_of_lt (hpt_strict p hp.1 hp.2 hμp)
          · have h0 : μ p = 0 := le_antisymm (not_lt.mp hμp) (hμ.1 p)
            rw [h0, zero_mul]
        · exact le_rfl
      · simp only [hm0, hd0, and_self, ↓reduceIte]
        exact hpt_strict p₀ hm0 hd0 hμ0
    have hswap : (∑ p : X × Y,
        if Q.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
          μ p * (∑ i : Fin (2 ^ k),
            w i * (if (PiFam.rects i).mem p.1 p.2 = true then
              (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
            else 0))
        else 0) =
        ∑ i : Fin (2 ^ k), w i *
          (rectBitMass μ F (Q.inter (PiFam.rects i)) (PiFam.labels i) -
           2 * rectBitMass μ F (Q.inter (PiFam.rects i)) (!(PiFam.labels i))) := by
      have h1 : ∀ p : X × Y,
          (if Q.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true then
            μ p * (∑ i : Fin (2 ^ k),
              w i * (if (PiFam.rects i).mem p.1 p.2 = true then
                (if PiFam.labels i = F.val p.1 p.2 then (1 : ℝ) else -2)
              else 0))
           else 0) =
          ∑ i : Fin (2 ^ k), w i *
            ((if (Q.inter (PiFam.rects i)).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧
                F.val p.1 p.2 = PiFam.labels i then μ p else 0) -
             2 * (if (Q.inter (PiFam.rects i)).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧
                F.val p.1 p.2 = !(PiFam.labels i) then μ p else 0)) := by
        intro p
        by_cases hmQ : Q.mem p.1 p.2 = true <;> by_cases hd : F.dom p.1 p.2 = true
        · simp only [hmQ, hd, and_self, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [CommRect.mem_inter, hmQ, Bool.true_and]
          by_cases hmR : (PiFam.rects i).mem p.1 p.2 = true
          · cases PiFam.labels i <;> cases F.val p.1 p.2 <;> simp [hmR] <;> ring
          · simp [hmR]
        · simp [hmQ, hd, CommRect.mem_inter]
        · simp [hmQ, hd, CommRect.mem_inter]
        · simp [hmQ, hd, CommRect.mem_inter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    have hnonpos : (∑ i : Fin (2 ^ k), w i *
        (rectBitMass μ F (Q.inter (PiFam.rects i)) (PiFam.labels i) -
         2 * rectBitMass μ F (Q.inter (PiFam.rects i)) (!(PiFam.labels i)))) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hwi : 0 < w i
      · have hun := hno i hwi
        refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwi) ?_
        cases hl : PiFam.labels i
        · simp only [Bool.not_false]; linarith [hun.1]
        · simp only [Bool.not_true]; linarith [hun.2]
      · have hw0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hUPost.1.1 i)
        rw [hw0, zero_mul]
    linarith
  have hpeel_one : ∀ Q : CommRect X Y, (1 / 2 : ℝ) ≤ rectMass ρ Q →
      ∃ (i : Fin (2 ^ k)) (Q' : CommRect X Y),
        0 < w i ∧
        Q'.leftSet ⊆ Q.leftSet ∧ Q'.rightSet ⊆ Q.rightSet ∧
        (∃ p : X × Y, (Q.inter (PiFam.rects i)).mem p.1 p.2 = true) ∧
        (∀ x y, Q'.mem x y = true → (PiFam.rects i).mem x y = false) ∧
        rectMass ρ Q - Real.sqrt δ < rectMass ρ Q' := by
    intro Q hQ_half
    have hQ_μ_pos := hpos_half Q hQ_half
    rcases hex_biased Q hQ_μ_pos with ⟨i, hwi, hnot_unb⟩
    let S := Q.inter (PiFam.rects i)
    have hS_ne : ∃ p : X × Y, S.mem p.1 p.2 = true := by
      by_contra hemp
      push Not at hemp
      change ¬IsMuUnbiased μ F S at hnot_unb
      apply hnot_unb
      have h0 : ∀ b, rectBitMass μ F S b = 0 := fun b =>
        Finset.sum_eq_zero fun p _ => by
          have hm : S.mem p.1 p.2 = false := by cases h : S.mem p.1 p.2 <;> simp_all
          simp [hm]
      unfold IsMuUnbiased
      rw [h0 true, h0 false]
      norm_num
    have hρS_lt : rectMass ρ S < δ := by
      by_contra hge; push Not at hge; exact hnot_unb (hunb S hge)
    let α_Q := ∑ x ∈ Q.leftSet, ρ_A x
    let β_Q := ∑ y ∈ Q.rightSet, ρ_B y
    let α_S := ∑ x ∈ S.leftSet, ρ_A x
    let β_S := ∑ y ∈ S.rightSet, ρ_B y
    have hαQ_le1 : α_Q ≤ 1 := by
      rw [← hρA.2]; exact Finset.sum_le_univ_sum_of_nonneg hρA.1
    have hβQ_le1 : β_Q ≤ 1 := by
      rw [← hρB.2]; exact Finset.sum_le_univ_sum_of_nonneg hρB.1
    have hαS_nn : 0 ≤ α_S := Finset.sum_nonneg fun x _ => hρA.1 x
    have hβS_nn : 0 ≤ β_S := Finset.sum_nonneg fun y _ => hρB.1 y
    have hor_sqrt : α_S < Real.sqrt δ ∨ β_S < Real.sqrt δ := by
      by_contra hboth
      push Not at hboth
      have hprod_ge : Real.sqrt δ * Real.sqrt δ ≤ α_S * β_S :=
        mul_le_mul hboth.1 hboth.2 (Real.sqrt_nonneg δ) hαS_nn
      rw [Real.mul_self_sqrt hδ_pos.le, ← hρ_fact S] at hprod_ge
      linarith
    rcases hor_sqrt with hα_lt | hβ_lt
    · let Q' : CommRect X Y := ⟨Q.leftSet \ S.leftSet, Q.rightSet⟩
      refine ⟨i, Q', hwi, Finset.sdiff_subset, Finset.Subset.refl _, hS_ne, ?_, ?_⟩
      · intro x y hm'
        simp only [Q', CommRect.mem, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff,
          S, CommRect.inter, Finset.mem_inter, not_and] at hm'
        have hnotL := hm'.1.2 hm'.1.1
        simp [CommRect.mem, hnotL]
      · rw [hρ_fact Q, hρ_fact Q']
        have hsub : S.leftSet ⊆ Q.leftSet := Finset.inter_subset_left
        have hsum_sdiff : (∑ x ∈ Q.leftSet \ S.leftSet, ρ_A x) + α_S = α_Q := by
          have hd : Disjoint (Q.leftSet \ S.leftSet) S.leftSet := disjoint_sdiff_self_left
          rw [← Finset.sum_union hd, Finset.sdiff_union_of_subset hsub]
        have hdrop : α_S * β_Q < Real.sqrt δ := by
          calc α_S * β_Q ≤ α_S * 1 := mul_le_mul_of_nonneg_left hβQ_le1 hαS_nn
            _ = α_S := mul_one _
            _ < Real.sqrt δ := hα_lt
        have heq_p : (∑ x ∈ Q.leftSet \ S.leftSet, ρ_A x) * β_Q = α_Q * β_Q - α_S * β_Q := by
          linarith [show ((∑ x ∈ Q.leftSet \ S.leftSet, ρ_A x) + α_S) * β_Q = α_Q * β_Q by
            rw [hsum_sdiff]]
        dsimp only [Q']
        linarith
    · let Q' : CommRect X Y := ⟨Q.leftSet, Q.rightSet \ S.rightSet⟩
      refine ⟨i, Q', hwi, Finset.Subset.refl _, Finset.sdiff_subset, hS_ne, ?_, ?_⟩
      · intro x y hm'
        simp only [Q', CommRect.mem, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff,
          S, CommRect.inter, Finset.mem_inter, not_and] at hm'
        have hnotR := hm'.2.2 hm'.2.1
        simp [CommRect.mem, hnotR]
      · rw [hρ_fact Q, hρ_fact Q']
        have hsub : S.rightSet ⊆ Q.rightSet := Finset.inter_subset_left
        have hsum_sdiff : (∑ y ∈ Q.rightSet \ S.rightSet, ρ_B y) + β_S = β_Q := by
          have hd : Disjoint (Q.rightSet \ S.rightSet) S.rightSet := disjoint_sdiff_self_left
          rw [← Finset.sum_union hd, Finset.sdiff_union_of_subset hsub]
        have hdrop : α_Q * β_S < Real.sqrt δ := by
          calc α_Q * β_S ≤ 1 * β_S := mul_le_mul_of_nonneg_right hαQ_le1 hβS_nn
            _ = β_S := one_mul _
            _ < Real.sqrt δ := hβ_lt
        have heq_p : α_Q * (∑ y ∈ Q.rightSet \ S.rightSet, ρ_B y) = α_Q * β_Q - α_Q * β_S := by
          linarith [show α_Q * ((∑ y ∈ Q.rightSet \ S.rightSet, ρ_B y) + β_S) = α_Q * β_Q by
            rw [hsum_sdiff]]
        dsimp only [Q']
        linarith
  have hchain : ∀ t : ℕ,
      1 < 2 * (t : ℝ) * Real.sqrt δ ∨
      ∃ (Q : CommRect X Y) (Used : Finset (Fin (2 ^ k))),
        Used.card = t ∧
        (∀ i ∈ Used, ∀ x y, Q.mem x y = true → (PiFam.rects i).mem x y = false) ∧
        1 - (t : ℝ) * Real.sqrt δ ≤ rectMass ρ Q := by
    intro t
    induction t with
    | zero =>
      right
      refine ⟨CommRect.univ X Y, ∅, rfl, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      rw [hρ_fact, CommRect.univ, hρA.2, hρB.2]
      simp
    | succ t ih =>
      rcases ih with hgt | ⟨Q, Used, hcard, hdisj, hmass⟩
      · left
        have hpos_s : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
        push_cast; linarith
      · by_cases hhalf : (1 / 2 : ℝ) ≤ rectMass ρ Q
        · rcases hpeel_one Q hhalf with ⟨i, Q', _, hsubL, hsubR, ⟨p₀, hp₀⟩, hdisj_i, hdrop⟩
          have hi_not_used : i ∉ Used := by
            intro hiU
            simp only [CommRect.mem_inter, Bool.and_eq_true] at hp₀
            have hfalse := hdisj i hiU p₀.1 p₀.2 hp₀.1
            rw [hp₀.2] at hfalse; cases hfalse
          right
          refine ⟨Q', insert i Used, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hi_not_used, hcard]
          · intro j hj x y hm'
            have hmQ : Q.mem x y = true := by
              simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm' ⊢
              exact ⟨hsubL hm'.1, hsubR hm'.2⟩
            rcases Finset.mem_insert.mp hj with rfl | hjU
            · exact hdisj_i x y hm'
            · exact hdisj j hjU x y hmQ
          · push_cast; linarith
        · left
          push Not at hhalf
          have hpos_s : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
          push_cast; linarith
  have h1 : 1 < 2 * (2 ^ k : ℝ) * Real.sqrt δ := by
    rcases hchain (2 ^ k) with hgt | ⟨Q, Used, hcard, hdisj, hmass⟩
    · simpa using hgt
    · have hUsed_univ : Used = Finset.univ :=
        Finset.eq_univ_of_card Used (by simpa using hcard)
      have hlt_half : rectMass ρ Q < 1 / 2 := by
        by_contra hge
        push Not at hge
        rcases hpeel_one Q hge with ⟨i, _, _, _, _, ⟨p₀, hp₀⟩, _, _⟩
        simp only [CommRect.mem_inter, Bool.and_eq_true] at hp₀
        have hiU : i ∈ Used := hUsed_univ ▸ Finset.mem_univ i
        have hf := hdisj i hiU p₀.1 p₀.2 hp₀.1
        rw [hp₀.2] at hf; cases hf
      push_cast at hmass
      linarith
  refine ⟨h1, ?_⟩
  have hsq : (1 : ℝ) ^ 2 < (2 * (2 ^ k : ℝ) * Real.sqrt δ) ^ 2 :=
    sq_lt_sq' (by linarith) h1
  rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt hδ_pos.le] at hsq
  have h4k : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
  rw [h4k] at hsq
  linarith

/-- **Unconditional `⊕P^cc ⊈ UPostBPP_□^cc` separation on `IP_{2m}`**: every `UPostBPP_□^cc`
protocol of parameter `k` for `ip2Func (2 * m)` satisfies `2 ^ m < 12 * 4 ^ k` (`m ≤ 2 * k + 3`),
while `ip2Func (2 * m) ∈ ⊕P^cc` whenever `2 * m ≤ 2 ^ k'`. -/
theorem ip2_parityP_vs_upostBPPRect_separation (m : ℕ) :
    (∀ {k' : ℕ} (hk' : 2 * m ≤ 2 ^ k'),
      ComputesParityP (interRectFamily hk') (CommProb.ofTotal (ip2Func (2 * m)))) ∧
    (∀ {k : ℕ} (w : Fin (2 ^ k) → ℝ)
        (PiFam : LabeledRectFamily (BitString (2 * m)) (BitString (2 * m)) k),
      ComputesUPostBPPRect w PiFam (CommProb.ofTotal (ip2Func (2 * m))) →
      2 ^ m < 12 * 4 ^ k ∧ m ≤ 2 * k + 3) := by
  let n := 2 * m
  have hip := ip2_discrepancy_and_parityP_vs_pp_separation n
  refine ⟨hip.1, fun {k} w PiFam hUPost => ?_⟩
  let ρA : BitString n → ℝ := fun _ => (1 : ℝ) / (2 ^ n : ℝ)
  have hρA : IsProbWeight ρA := by
    refine ⟨fun _ => by dsimp [ρA]; positivity, ?_⟩
    dsimp [ρA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    have hp : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    field_simp [hp.ne']
  have hprod_eq : prodWeight ρA ρA = unif2DWeight n := by
    funext ⟨x, y⟩
    dsimp [prodWeight, ρA, unif2DWeight]
    have h4 : (4 ^ n : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [h4]; ring
  let δ : ℝ := (3 : ℝ) / (2 ^ m : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hunb : ∀ R : CommRect (BitString n) (BitString n),
      δ ≤ rectMass (prodWeight ρA ρA) R →
      IsMuUnbiased (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R := by
    intro R hR_ge
    rw [hprod_eq] at hR_ge
    let m1 := rectBitMass (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R true
    let m0 := rectBitMass (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R false
    have hsum_m : m1 + m0 = rectMass (unif2DWeight n) R := by
      dsimp only [m1, m0, rectBitMass, rectMass]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hmR : R.mem p.1 p.2 = true
      · cases h : ip2Func n p.1 p.2 <;> simp [CommProb.ofTotal, hmR, h]
      · simp [hmR]
    have hdiff_m : |m1 - m0| = rectDisc (unif2DWeight n) (CommProb.ofTotal (ip2Func n)) R := by
      dsimp only [m1, m0, rectBitMass, rectDisc]
      rw [← abs_neg, neg_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hmR : R.mem p.1 p.2 = true
      · cases h : ip2Func n p.1 p.2 <;> simp [CommProb.ofTotal, BitString.signVal, hmR, h]
      · simp [hmR]
    have hdisc_le : |m1 - m0| ≤ (1 : ℝ) / (2 ^ m : ℝ) := by
      have hsq := hip.2.1 R
      rw [← hdiff_m] at hsq
      have hpow2 : (2 ^ n : ℝ) = ((2 ^ m : ℝ) ^ 2) := by
        dsimp [n]; rw [Nat.mul_comm 2 m, pow_mul, sq]
      rw [hpow2, ← one_div_pow] at hsq
      have habs_nn : 0 ≤ |m1 - m0| := abs_nonneg _
      have hrhs_nn : 0 ≤ (1 : ℝ) / (2 ^ m : ℝ) := by positivity
      nlinarith [sq_abs (m1 - m0)]
    have h3 : 3 * |m1 - m0| ≤ m1 + m0 := by
      calc 3 * |m1 - m0| ≤ 3 * ((1 : ℝ) / (2 ^ m : ℝ)) := by linarith
        _ = δ := by dsimp [δ]; ring
        _ ≤ rectMass (unif2DWeight n) R := hR_ge
        _ = m1 + m0 := hsum_m.symm
    have h1 : m1 - m0 ≤ |m1 - m0| := le_abs_self (m1 - m0)
    have h2 : m0 - m1 ≤ |m1 - m0| := by have hneg := neg_le_abs (m1 - m0); linarith
    exact ⟨by dsimp [m0, m1] at *; linarith, by dsimp [m0, m1] at *; linarith⟩
  have hpos_half : ∀ R : CommRect (BitString n) (BitString n),
      (1 / 2 : ℝ) ≤ rectMass (prodWeight ρA ρA) R → 0 < rectMass (unif2DWeight n) R := by
    intro R hR
    rw [hprod_eq] at hR
    linarith
  have hpeel := upostBPPRect_unbiased_peeling_lb (isProbWeight_unif2DWeight n)
    (fun _ hp => by simp [CommProb.ofTotal] at hp) hρA hρA hδ_pos hunb hpos_half hUPost
  have hlt_real : (2 ^ m : ℝ) < 12 * (4 ^ k : ℝ) := by
    have h2 := hpeel.2
    dsimp [δ] at h2
    have hpm : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hmul : 1 * (2 ^ m : ℝ) < (4 * (4 ^ k : ℝ) * (3 / (2 ^ m : ℝ))) * (2 ^ m : ℝ) :=
      mul_lt_mul_of_pos_right h2 hpm
    have hsimp : (4 * (4 ^ k : ℝ) * (3 / (2 ^ m : ℝ))) * (2 ^ m : ℝ) = 12 * (4 ^ k : ℝ) := by
      field_simp [hpm.ne']; ring
    linarith
  have hlt_nat : 2 ^ m < 12 * 4 ^ k := by exact_mod_cast hlt_real
  have hlt_16 : 2 ^ m < 2 ^ (2 * k + 4) := by
    have h4k : 16 * 4 ^ k = 2 ^ (2 * k + 4) := by
      rw [show 16 = 2 ^ 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    omega
  have hm_lt : m < 2 * k + 4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_16
  exact ⟨hlt_nat, by omega⟩

/-- Blockwise inner-product gadget map `x, y ↦ (i ↦ IP_b(x_i, y_i))`. -/
def confMajMap (m b : ℕ) (x y : Fin m → BitString b) : BitString m :=
  fun i => ip2Func b (x i) (y i)

/-- Composed majority function `MAJ_m ∘ IP_b^m` built on `Cslib.strictMajority`. -/
def confMajFunc (m b : ℕ) (x y : Fin m → BitString b) : Bool :=
  Cslib.strictMajority m (confMajMap m b x y)

/-- Explicit `PP^cc` protocol for `MAJ_{2t+1} ∘ IP_b^{2t+1}` over `Fin (2 ^ (r + 1))`
(`2 * t + 1 ≤ 2 ^ r`): picks a block `q = ω / 2`; if `q < 2 * t + 1`, Alice sends her `q`-th block
in `b` bits and Bob outputs `IP_b(x_q, y_q)` in `1` bit; otherwise outputs the unbiased coin
`ω % 2`. -/
def confMajPPProto (t b r : ℕ) (ω : Fin (2 ^ (r + 1))) :
    Protocol (Fin (2 * t + 1) → BitString b) (Fin (2 * t + 1) → BitString b) Bool :=
  if h : ω.val / 2 < 2 * t + 1 then
    Protocol.aliceSend b (fun x => x ⟨ω.val / 2, h⟩)
      (fun u => .bob (fun y => ip2Func b u (y ⟨ω.val / 2, h⟩)) (.output false) (.output true))
  else
    .output (decide (ω.val % 2 = 1))

/-- **`MAJ_{2t+1} ∘ IP_b^{2t+1} ∈ PP^cc ⊆ UPP_□^cc`** using `r + 1` coin bits and
depth `≤ b + 1`. -/
theorem confMaj_pp_upper (t b r : ℕ) (hm : 2 * t + 1 ≤ 2 ^ r) :
    ComputesPP (confMajPPProto t b r) (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) ∧
    ComputesUPPRect (unifCoinWeight (r + 1)) (confMajPPProto t b r)
      (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) ∧
    (∀ ω : Fin (2 ^ (r + 1)), (confMajPPProto t b r ω).depth ≤ b + 1) := by
  have hdepth : ∀ ω : Fin (2 ^ (r + 1)), (confMajPPProto t b r ω).depth ≤ b + 1 := by
    intro ω
    unfold confMajPPProto
    split_ifs with h
    · exact Protocol.depth_aliceSend_le (d := 1) fun _ => by simp
    · simp
  have hPP : ComputesPP (confMajPPProto t b r) (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) := by
    intro x y _
    let out := confMajFunc (2 * t + 1) b x y
    change 2 ^ (r + 1) < 2 * (Finset.univ.filter fun ω : Fin (2 ^ (r + 1)) =>
      (confMajPPProto t b r ω).run x y = out).card
    let pairToCoin : Fin (2 ^ r) × Bool → Fin (2 ^ (r + 1)) := fun ⟨q, bit⟩ =>
      ⟨2 * q.val + (if bit then 1 else 0), by
        have hq := q.isLt
        have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        cases bit <;> simp <;> omega⟩
    have hbij : Function.Bijective pairToCoin := by
      refine (Fintype.bijective_iff_injective_and_card pairToCoin).mpr ⟨?_, ?_⟩
      · rintro ⟨q1, b1⟩ ⟨q2, b2⟩ heq
        have hv : 2 * q1.val + (if b1 then 1 else 0) = 2 * q2.val + (if b2 then 1 else 0) :=
          Fin.mk.inj heq
        cases b1 <;> cases b2 <;> simp at hv
        · exact Prod.ext (Fin.ext (by omega)) rfl
        · omega
        · omega
        · exact Prod.ext (Fin.ext (by omega)) rfl
      · simp [pow_succ, Nat.mul_comm]
    have hrun_pair : ∀ (q : Fin (2 ^ r)) (bit : Bool),
        (confMajPPProto t b r (pairToCoin (q, bit))).run x y =
          if h : q.val < 2 * t + 1 then ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) else bit := by
      intro q bit
      have hdiv : (pairToCoin (q, bit)).val / 2 = q.val := by
        dsimp [pairToCoin]
        cases bit
        · simp
        · simp; omega
      have hmod : decide ((pairToCoin (q, bit)).val % 2 = 1) = bit := by
        dsimp [pairToCoin]; cases bit <;> simp
      unfold confMajPPProto
      by_cases h : q.val < 2 * t + 1
      · have h' : (pairToCoin (q, bit)).val / 2 < 2 * t + 1 := by omega
        simp only [h', h, ↓reduceDIte, Protocol.run_aliceSend, Protocol.run_bob]
        have hfin : (⟨(pairToCoin (q, bit)).val / 2, h'⟩ : Fin (2 * t + 1)) = ⟨q.val, h⟩ :=
          Fin.ext hdiv
        rw [hfin]
        cases ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) <;> simp
      · have h' : ¬((pairToCoin (q, bit)).val / 2 < 2 * t + 1) := by omega
        simp only [h', h, ↓reduceDIte, Protocol.run_output, hmod]
    have hcard_eq : (Finset.univ.filter fun ω : Fin (2 ^ (r + 1)) =>
          (confMajPPProto t b r ω).run x y = out).card =
        (Finset.univ.filter fun p : Fin (2 ^ r) × Bool =>
          (confMajPPProto t b r (pairToCoin p)).run x y = out).card := by
      symm
      refine Finset.card_bij (fun p _ => pairToCoin p)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => hbij.1 h) ?_
      intro ω hω
      rcases hbij.2 ω with ⟨p, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, rfl⟩
    rw [hcard_eq]
    have hprod_sum : (Finset.univ.filter fun p : Fin (2 ^ r) × Bool =>
          (confMajPPProto t b r (pairToCoin p)).run x y = out).card =
        ∑ q : Fin (2 ^ r), (Finset.univ.filter fun bit : Bool =>
          (confMajPPProto t b r (pairToCoin (q, bit))).run x y = out).card := by
      simp_rw [Finset.card_filter]
      exact Fintype.sum_prod_type _
    rw [hprod_sum]
    have hfib : ∀ q : Fin (2 ^ r),
        (Finset.univ.filter fun bit : Bool =>
          (confMajPPProto t b r (pairToCoin (q, bit))).run x y = out).card =
        if h : q.val < 2 * t + 1 then
          (if ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) = out then 2 else 0)
        else 1 := by
      intro q
      simp_rw [hrun_pair q]
      by_cases h : q.val < 2 * t + 1
      · simp only [h, ↓reduceDIte]
        by_cases heq : ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) = out <;> simp [heq]
      · simp only [h, ↓reduceDIte]
        cases out <;> decide
    simp_rw [hfib]
    let emb : Fin (2 * t + 1) ↪ Fin (2 ^ r) :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    let LowQ : Finset (Fin (2 ^ r)) := Finset.univ.map emb
    let HighQ : Finset (Fin (2 ^ r)) :=
      Finset.univ.filter fun q : Fin (2 ^ r) => ¬(q.val < 2 * t + 1)
    have hmem_LowQ : ∀ q : Fin (2 ^ r), q ∈ LowQ ↔ q.val < 2 * t + 1 := by
      intro q
      simp only [LowQ, Finset.mem_map, Finset.mem_univ, true_and, emb]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun h => ⟨⟨q.val, h⟩, Fin.ext rfl⟩⟩
    have hunionQ : LowQ ∪ HighQ = Finset.univ := by
      ext q
      simp only [Finset.mem_union, hmem_LowQ, HighQ, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact Decidable.em _
    have hdisjQ : Disjoint LowQ HighQ := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [hmem_LowQ] at h1
      simp only [HighQ, Finset.mem_filter] at h2
      exact h2.2 h1
    rw [← hunionQ, Finset.sum_union hdisjQ]
    have hLow_card : LowQ.card = 2 * t + 1 := by simp [LowQ]
    have hHigh_card : HighQ.card = 2 ^ r - (2 * t + 1) := by
      have htot : (LowQ ∪ HighQ).card = 2 ^ r := by rw [hunionQ, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisjQ, hLow_card] at htot
      omega
    have hLow_sum : (∑ q ∈ LowQ,
          if h : q.val < 2 * t + 1 then
            (if ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) = out then 2 else 0)
          else 1) =
        2 * (Finset.univ.filter fun i : Fin (2 * t + 1) =>
          ip2Func b (x i) (y i) = out).card := by
      dsimp only [LowQ]
      rw [Finset.sum_map]
      have hbody : ∀ i : Fin (2 * t + 1),
          (if h : (emb i).val < 2 * t + 1 then
            (if ip2Func b (x ⟨(emb i).val, h⟩) (y ⟨(emb i).val, h⟩) = out then 2 else 0)
          else 1) =
          if ip2Func b (x i) (y i) = out then 2 else 0 := by
        intro i
        have hi : (emb i).val < 2 * t + 1 := i.isLt
        simp only [hi, ↓reduceDIte]
        have hfin : (⟨(emb i).val, hi⟩ : Fin (2 * t + 1)) = i := Fin.ext rfl
        rw [hfin]
      rw [Finset.sum_congr rfl fun i _ => hbody i, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hHigh_sum : (∑ q ∈ HighQ,
          if h : q.val < 2 * t + 1 then
            (if ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) = out then 2 else 0)
          else 1) =
        2 ^ r - (2 * t + 1) := by
      have h1 : ∀ q ∈ HighQ,
          (if h : q.val < 2 * t + 1 then
            (if ip2Func b (x ⟨q.val, h⟩) (y ⟨q.val, h⟩) = out then 2 else 0)
          else 1) = 1 := by
        intro q hq
        have hnq : ¬(q.val < 2 * t + 1) := (Finset.mem_filter.mp hq).2
        simp [hnq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hHigh_card, smul_eq_mul, mul_one]
    rw [hLow_sum, hHigh_sum]
    let z := confMajMap (2 * t + 1) b x y
    let Ones := Finset.univ.filter fun i : Fin (2 * t + 1) => z i = true
    let Zeros := Finset.univ.filter fun i : Fin (2 * t + 1) => z i = false
    have hpart_z : Ones.card + Zeros.card = 2 * t + 1 := by
      have hu : Ones ∪ Zeros = Finset.univ := by
        ext i
        by_cases hz : z i = true
        · simp [Ones, Zeros, hz]
        · have hzf : z i = false := Bool.eq_false_iff.mpr hz
          simp [Ones, Zeros, hzf]
      have hd : Disjoint Ones Zeros := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        rw [h1] at h2
        cases h2
      have hc : (Ones ∪ Zeros).card = 2 * t + 1 := by rw [hu, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hd] at hc
      exact hc
    have hwt : BitString.weight z = Ones.card := rfl
    have hout_def : out = decide (t + 1 ≤ Ones.card) := by
      change Cslib.strictMajority (2 * t + 1) z = decide (t + 1 ≤ Ones.card)
      unfold Cslib.strictMajority Cslib.threshold
      rw [hwt]
      have hdiv : (2 * t + 1) / 2 + 1 = t + 1 := by omega
      rw [hdiv]
    have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    by_cases hmaj : t + 1 ≤ Ones.card
    · have hout_t : out = true := by rw [hout_def]; exact decide_eq_true hmaj
      have hmatch : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
          ip2Func b (x i) (y i) = out).card = Ones.card := by
        rw [hout_t]; rfl
      rw [hmatch]
      omega
    · have hout_f : out = false := by rw [hout_def]; exact decide_eq_false hmaj
      have hmatch : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
          ip2Func b (x i) (y i) = out).card = Zeros.card := by
        rw [hout_f]; rfl
      rw [hmatch]
      omega
  exact ⟨hPP, (randomized_and_ma_inclusion_chain _).2.2.2.2 _ hPP, hdepth⟩

/-- **Middle-layer conjunction binomial ratio**: for odd `m = 2 * t + 1` and a width-`d`
conjunction (`j ≤ d`, `10 * d ≤ 2 * t + 1`), the middle-layer extension counts
`C₀ = (2t + 1 - d).choose (t - j)` and `C₁ = (2t + 1 - d).choose (t + 1 - j)` lie within factor
`[3 / 4, 4 / 3]` of each other. -/
theorem confMaj_middleLayer_conjunction_ratio (t d j : ℕ)
    (hj : j ≤ d) (hd : 10 * d ≤ 2 * t + 1) :
    let C₀ := Nat.choose (2 * t + 1 - d) (t - j)
    let C₁ := Nat.choose (2 * t + 1 - d) (t + 1 - j)
    (t + 1 - j) * C₁ = (t + 1 - d + j) * C₀ ∧
    0 < C₀ ∧ 0 < C₁ ∧
    3 * C₀ ≤ 4 * C₁ ∧ 3 * C₁ ≤ 4 * C₀ ∧
    (2 / 3 : ℝ) < (1 - 1 / 100 : ℝ) ^ 2 * (3 / 4) ∧
    (1 / 3 : ℝ) < (2 / 5 : ℝ) * (1 - 1 / 100) := by
  have h5d : 5 * d ≤ t := by omega
  intro C₀ C₁
  have hk_succ : t + 1 - j = (t - j) + 1 := by omega
  have hN_sub : (2 * t + 1 - d) - (t - j) = t + 1 - d + j := by omega
  have hid : (t + 1 - j) * C₁ = (t + 1 - d + j) * C₀ := by
    dsimp only [C₀, C₁]
    rw [hk_succ, hN_sub.symm, Nat.mul_comm ((t - j) + 1), Nat.choose_succ_right_eq, Nat.mul_comm]
  have hpos0 : 0 < C₀ := Nat.choose_pos (by omega)
  have hpos1 : 0 < C₁ := Nat.choose_pos (by omega)
  have h34_a : 3 * C₀ ≤ 4 * C₁ := by
    have hp : 0 < t + 1 - d + j := by omega
    have hmul : (t + 1 - d + j) * (3 * C₀) ≤ (t + 1 - d + j) * (4 * C₁) := by
      have hl : (t + 1 - d + j) * (3 * C₀) = 3 * ((t + 1 - d + j) * C₀) := by ring
      have hr : (t + 1 - d + j) * (4 * C₁) = 4 * (t + 1 - d + j) * C₁ := by ring
      rw [hl, ← hid, hr]
      have hcoef : 3 * (t + 1 - j) ≤ 4 * (t + 1 - d + j) := by omega
      have h1 := Nat.mul_le_mul_right C₁ hcoef
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hp
  have h34_b : 3 * C₁ ≤ 4 * C₀ := by
    have hp : 0 < t + 1 - j := by omega
    have hmul : (t + 1 - j) * (3 * C₁) ≤ (t + 1 - j) * (4 * C₀) := by
      have hl : (t + 1 - j) * (3 * C₁) = 3 * ((t + 1 - j) * C₁) := by ring
      have hr : (t + 1 - j) * (4 * C₀) = 4 * (t + 1 - j) * C₀ := by ring
      rw [hl, hid, hr]
      have hcoef : 3 * (t + 1 - d + j) ≤ 4 * (t + 1 - j) := by omega
      have h1 := Nat.mul_le_mul_right C₀ hcoef
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hp
  exact ⟨hid, hpos0, hpos1, h34_a, h34_b, by norm_num, by norm_num⟩

/-- Exact decomposition `rectBitMass μ F R true + rectBitMass μ F R false = rectMass μ R` when
`μ` is supported on `dom(F)`. -/
theorem rectBitMass_true_add_false {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {μ : X × Y → ℝ} {F : CommProb X Y}
    (hsupp : ∀ p : X × Y, F.dom p.1 p.2 = false → μ p = 0) (R : CommRect X Y) :
    rectBitMass μ F R true + rectBitMass μ F R false = rectMass μ R := by
  unfold rectBitMass rectMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hm : R.mem p.1 p.2 = true
  · cases hd : F.dom p.1 p.2
    · simp [hm, hsupp p hd]
    · cases F.val p.1 p.2 <;> simp [hm]
  · simp [hm]

/-- Balanced-subrectangle packing property: every rectangle of `ρ`-mass `≥ 1 / 2` has positive
`μ`-mass, and every rectangle of `ρ`-mass `≥ δ` and positive `μ`-mass admits pairwise-disjoint
`[2 / 3, 3 / 2]`-balanced subrectangles capturing at least `99 / 100` of its `μ`-mass. -/
def HasBalancedSubrectPacking {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (F : CommProb X Y) (μ : X × Y → ℝ) (ρ_A : X → ℝ) (ρ_B : Y → ℝ) (δ : ℝ) : Prop :=
  (∀ R : CommRect X Y, (1 / 2 : ℝ) ≤ rectMass (prodWeight ρ_A ρ_B) R → 0 < rectMass μ R) ∧
  (∀ R : CommRect X Y, δ ≤ rectMass (prodWeight ρ_A ρ_B) R → 0 < rectMass μ R →
    ∃ (L : ℕ) (S : Fin L → CommRect X Y),
      (∀ r : Fin L, ∀ x y, (S r).mem x y = true → R.mem x y = true) ∧
      (∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x y, (S r₁).mem x y = true → (S r₂).mem x y = false) ∧
      (99 / 100 : ℝ) * rectMass μ R ≤ ∑ r : Fin L, rectMass μ (S r) ∧
      (∀ r : Fin L,
        2 * rectBitMass μ F (S r) false ≤ 3 * rectBitMass μ F (S r) true ∧
        2 * rectBitMass μ F (S r) true ≤ 3 * rectBitMass μ F (S r) false))

/-- A `[2 / 3, 3 / 2]`-balanced subrectangle packing covering `99 / 100` of `R`'s `μ`-mass implies
that `R` is `μ`-unbiased. -/
theorem packing_implies_muUnbiased {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {μ : X × Y → ℝ} {F : CommProb X Y}
    (hμ : IsProbWeight μ)
    (hsupp : ∀ p : X × Y, F.dom p.1 p.2 = false → μ p = 0)
    (R : CommRect X Y)
    (hpack : 0 < rectMass μ R →
      ∃ (L : ℕ) (S : Fin L → CommRect X Y),
        (∀ r : Fin L, ∀ x y, (S r).mem x y = true → R.mem x y = true) ∧
        (∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x y, (S r₁).mem x y = true → (S r₂).mem x y = false) ∧
        (99 / 100 : ℝ) * rectMass μ R ≤ ∑ r : Fin L, rectMass μ (S r) ∧
        (∀ r : Fin L,
          2 * rectBitMass μ F (S r) false ≤ 3 * rectBitMass μ F (S r) true ∧
          2 * rectBitMass μ F (S r) true ≤ 3 * rectBitMass μ F (S r) false)) :
    IsMuUnbiased μ F R := by
  have hsumR := rectBitMass_true_add_false hsupp R
  have hm1_nn : 0 ≤ rectBitMass μ F R true :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ.1 p; exact le_rfl]
  have hm0_nn : 0 ≤ rectBitMass μ F R false :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ.1 p; exact le_rfl]
  by_cases hpos : 0 < rectMass μ R
  · rcases hpack hpos with ⟨L, S, hsub, hdisj, hcover, hratio⟩
    have hbit_le : ∀ b : Bool,
        (∑ r : Fin L, rectBitMass μ F (S r) b) ≤ rectBitMass μ F R b := by
      intro b
      unfold rectBitMass
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : R.mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b
      · let Hit := Finset.univ.filter fun r : Fin L => (S r).mem p.1 p.2 = true
        have hrw : (∑ r : Fin L,
            if (S r).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b then
              μ p else 0) = (Hit.card : ℝ) * μ p := by
          have hf : ∀ r : Fin L,
              (if (S r).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b then
                μ p else 0) =
              if r ∈ Hit then μ p else 0 := by
            intro r
            by_cases hr : (S r).mem p.1 p.2 = true <;> simp [Hit, hr, hp.2.1, hp.2.2]
          simp_rw [hf, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        rw [hrw]
        simp only [hp, and_self, ↓reduceIte]
        have hcard_le1 : Hit.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
          by_contra hne
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hf := hdisj r₁ r₂ hne p.1 p.2 h1
          rw [h2] at hf; cases hf
        have hcard_real : (Hit.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
        calc (Hit.card : ℝ) * μ p ≤ 1 * μ p := mul_le_mul_of_nonneg_right hcard_real (hμ.1 p)
          _ = μ p := one_mul _
      · simp only [hp, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun r _ => ?_)
        have hnot : ¬((S r).mem p.1 p.2 = true ∧ F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = b) := by
          rintro ⟨hsr, hd, hv⟩
          exact hp ⟨hsub r p.1 p.2 hsr, hd, hv⟩
        simp [hnot]
    have h25_true : ∀ r : Fin L, (2 / 5 : ℝ) * rectMass μ (S r) ≤ rectBitMass μ F (S r) true := by
      intro r
      have hs := rectBitMass_true_add_false hsupp (S r)
      have hr := (hratio r).1
      linarith
    have h25_false : ∀ r : Fin L, (2 / 5 : ℝ) * rectMass μ (S r) ≤ rectBitMass μ F (S r) false := by
      intro r
      have hs := rectBitMass_true_add_false hsupp (S r)
      have hr := (hratio r).2
      linarith
    have htrue_ge : (198 / 500 : ℝ) * rectMass μ R ≤ rectBitMass μ F R true := by
      have h1 : (2 / 5 : ℝ) * (∑ r : Fin L, rectMass μ (S r)) ≤
          ∑ r : Fin L, rectBitMass μ F (S r) true := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ => h25_true r
      linarith [hbit_le true]
    have hfalse_ge : (198 / 500 : ℝ) * rectMass μ R ≤ rectBitMass μ F R false := by
      have h1 : (2 / 5 : ℝ) * (∑ r : Fin L, rectMass μ (S r)) ≤
          ∑ r : Fin L, rectBitMass μ F (S r) false := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ => h25_false r
      linarith [hbit_le false]
    exact ⟨by linarith, by linarith⟩
  · have hle0 : rectMass μ R ≤ 0 := not_lt.mp hpos
    exact ⟨by linarith, by linarith⟩

/-- **Composed-majority `UPostBPP_□^cc` lower bound from balanced-subrectangle packing**:
combines the `PP^cc` upper bound for `MAJ_{2t+1} ∘ IP_b^{2t+1}` with unbiased-rectangle peeling
under any `HasBalancedSubrectPacking` witness at threshold `δ > 0`. -/
theorem confMaj_upostBPPRect_lb_of_packing {t b r k : ℕ} (hm : 2 * t + 1 ≤ 2 ^ r)
    {μ : ((Fin (2 * t + 1) → BitString b) × (Fin (2 * t + 1) → BitString b)) → ℝ}
    {ρ_A ρ_B : (Fin (2 * t + 1) → BitString b) → ℝ} {δ : ℝ}
    (hμ : IsProbWeight μ) (hρA : IsProbWeight ρ_A) (hρB : IsProbWeight ρ_B)
    (hδ_pos : 0 < δ)
    (hpack : HasBalancedSubrectPacking (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) μ ρ_A ρ_B δ)
    {w : Fin (2 ^ k) → ℝ}
    {PiFam : LabeledRectFamily (Fin (2 * t + 1) → BitString b) (Fin (2 * t + 1) → BitString b) k}
    (hUPost : ComputesUPostBPPRect w PiFam (CommProb.ofTotal (confMajFunc (2 * t + 1) b))) :
    ComputesPP (confMajPPProto t b r) (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) ∧
    (∀ ω : Fin (2 ^ (r + 1)), (confMajPPProto t b r ω).depth ≤ b + 1) ∧
    1 < 2 * (2 ^ k : ℝ) * Real.sqrt δ ∧ 1 < 4 * (4 ^ k : ℝ) * δ := by
  have hpp := confMaj_pp_upper t b r hm
  have hsupp : ∀ p : (Fin (2 * t + 1) → BitString b) × (Fin (2 * t + 1) → BitString b),
      (CommProb.ofTotal (confMajFunc (2 * t + 1) b)).dom p.1 p.2 = false → μ p = 0 :=
    fun _ hp => by simp [CommProb.ofTotal] at hp
  have hunb : ∀ R : CommRect (Fin (2 * t + 1) → BitString b) (Fin (2 * t + 1) → BitString b),
      δ ≤ rectMass (prodWeight ρ_A ρ_B) R →
      IsMuUnbiased μ (CommProb.ofTotal (confMajFunc (2 * t + 1) b)) R :=
    fun R hR => packing_implies_muUnbiased hμ hsupp R (hpack.2 R hR)
  have hpeel := upostBPPRect_unbiased_peeling_lb hμ hsupp hρA hρB hδ_pos hunb hpack.1 hUPost
  exact ⟨hpp.1, hpp.2.2, hpeel.1, hpeel.2⟩

/-- **Unconditional non-vacuity witness for `HasBalancedSubrectPacking`**: at `t = 0, b = 2 * s`
(`MAJ_1 ∘ IP_{2s} = IP_{2s}`), `HasBalancedSubrectPacking` holds unconditionally for every `s : ℕ`
at `δ = 5 / 2^s`, yielding `2 ^ s < 20 * 4 ^ k` for every `UPostBPP_□^cc` protocol. -/
theorem confMaj_t0_unconditional_packing_witness (s : ℕ) :
    let X := Fin 1 → BitString (2 * s)
    let μ : X × X → ℝ := fun p => unif2DWeight (2 * s) (p.1 0, p.2 0)
    let ρA : X → ℝ := fun _ => (1 : ℝ) / (2 ^ (2 * s) : ℝ)
    IsProbWeight μ ∧ IsProbWeight ρA ∧
    HasBalancedSubrectPacking (CommProb.ofTotal (confMajFunc 1 (2 * s))) μ ρA ρA
      ((5 : ℝ) / (2 ^ s : ℝ)) ∧
    (∀ {k : ℕ} (w : Fin (2 ^ k) → ℝ) (PiFam : LabeledRectFamily X X k),
      ComputesUPostBPPRect w PiFam (CommProb.ofTotal (confMajFunc 1 (2 * s))) →
      2 ^ s < 20 * 4 ^ k) := by
  intro X μ ρA
  let eX : X ≃ BitString (2 * s) :=
    { toFun := fun x => x 0
      invFun := fun u _ => u
      left_inv := fun x => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  let eProd : X × X ≃ BitString (2 * s) × BitString (2 * s) := Equiv.prodCongr eX eX
  have hμ : IsProbWeight μ := by
    refine ⟨fun p => (isProbWeight_unif2DWeight (2 * s)).1 (p.1 0, p.2 0), ?_⟩
    have heq : (∑ p : X × X, μ p) =
        ∑ q : BitString (2 * s) × BitString (2 * s), unif2DWeight (2 * s) q :=
      Fintype.sum_equiv eProd μ (unif2DWeight (2 * s)) (fun _ => rfl)
    rw [heq, (isProbWeight_unif2DWeight (2 * s)).2]
  have hρA : IsProbWeight ρA := by
    refine ⟨fun _ => by dsimp [ρA]; positivity, ?_⟩
    have heq : (∑ x : X, ρA x) = ∑ _ : BitString (2 * s), ((1 : ℝ) / (2 ^ (2 * s) : ℝ)) :=
      Fintype.sum_equiv eX ρA _ (fun _ => rfl)
    rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    have hp : (0 : ℝ) < (2 ^ (2 * s) : ℝ) := by positivity
    field_simp [hp.ne']
  have hprod_eq : prodWeight ρA ρA = μ := by
    funext ⟨x, y⟩
    dsimp [prodWeight, ρA, μ, unif2DWeight]
    have h4 : (4 ^ (2 * s) : ℝ) = (2 ^ (2 * s) : ℝ) * (2 ^ (2 * s) : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [h4]; ring
  have hval_eq : ∀ x y : X, confMajFunc 1 (2 * s) x y = ip2Func (2 * s) (x 0) (y 0) := by
    intro x y
    unfold confMajFunc Cslib.strictMajority Cslib.threshold BitString.weight confMajMap
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    rw [huniv, Finset.filter_singleton]
    cases ip2Func (2 * s) (x 0) (y 0) <;> simp
  have hpack : HasBalancedSubrectPacking (CommProb.ofTotal (confMajFunc 1 (2 * s))) μ ρA ρA
      ((5 : ℝ) / (2 ^ s : ℝ)) := by
    refine ⟨fun R hR => by rw [hprod_eq] at hR; linarith, fun R hR _ => ?_⟩
    refine ⟨1, fun _ => R, fun _ _ _ h => h,
      fun r₁ r₂ hne => absurd (Subsingleton.elim r₁ r₂) hne, ?_, fun _ => ?_⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      linarith
    · let R0 : CommRect (BitString (2 * s)) (BitString (2 * s)) :=
        ⟨R.leftSet.map eX.toEmbedding, R.rightSet.map eX.toEmbedding⟩
      have hmemR0 : ∀ p : X × X, R0.mem (eProd p).1 (eProd p).2 = R.mem p.1 p.2 := by
        intro ⟨x, y⟩
        simp [R0, CommRect.mem, eProd]
      have hbit_eq : ∀ o : Bool,
          rectBitMass μ (CommProb.ofTotal (confMajFunc 1 (2 * s))) R o =
          rectBitMass (unif2DWeight (2 * s)) (CommProb.ofTotal (ip2Func (2 * s))) R0 o := by
        intro o
        unfold rectBitMass
        exact Fintype.sum_equiv eProd _ _ fun p => by
          by_cases hc : R0.mem (eProd p).1 (eProd p).2 = true ∧
              (CommProb.ofTotal (ip2Func (2 * s))).dom (eProd p).1 (eProd p).2 = true ∧
              (CommProb.ofTotal (ip2Func (2 * s))).val (eProd p).1 (eProd p).2 = o
          · have hc' : R.mem p.1 p.2 = true ∧
                (CommProb.ofTotal (confMajFunc 1 (2 * s))).dom p.1 p.2 = true ∧
                (CommProb.ofTotal (confMajFunc 1 (2 * s))).val p.1 p.2 = o := by
              dsimp only [CommProb.ofTotal] at hc ⊢
              rw [← hmemR0 p, hval_eq p.1 p.2]
              exact hc
            simp only [hc', hc]; rfl
          · have hc' : ¬(R.mem p.1 p.2 = true ∧
                (CommProb.ofTotal (confMajFunc 1 (2 * s))).dom p.1 p.2 = true ∧
                (CommProb.ofTotal (confMajFunc 1 (2 * s))).val p.1 p.2 = o) := by
              dsimp only [CommProb.ofTotal] at hc ⊢
              rw [← hmemR0 p, hval_eq p.1 p.2]
              exact hc
            simp only [hc', hc, ↓reduceIte]
      have hmass_eq : rectMass μ R = rectMass (unif2DWeight (2 * s)) R0 := by
        unfold rectMass
        exact Fintype.sum_equiv eProd _ _ fun p => by rw [hmemR0 p]; rfl
      rw [hbit_eq false, hbit_eq true]
      let m1 := rectBitMass (unif2DWeight (2 * s)) (CommProb.ofTotal (ip2Func (2 * s))) R0 true
      let m0 := rectBitMass (unif2DWeight (2 * s)) (CommProb.ofTotal (ip2Func (2 * s))) R0 false
      have hsum_m : m1 + m0 = rectMass (unif2DWeight (2 * s)) R0 :=
        rectBitMass_true_add_false (fun _ hp => by simp [CommProb.ofTotal] at hp) R0
      have hdiff_m : |m1 - m0| =
          rectDisc (unif2DWeight (2 * s)) (CommProb.ofTotal (ip2Func (2 * s))) R0 := by
        dsimp only [m1, m0, rectBitMass, rectDisc]
        rw [← abs_neg, neg_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hmR : R0.mem q.1 q.2 = true
        · cases h : ip2Func (2 * s) q.1 q.2 <;> simp [CommProb.ofTotal, BitString.signVal, hmR, h]
        · simp [hmR]
      have hip := (ip2_discrepancy_and_parityP_vs_pp_separation (2 * s)).2.1 R0
      have hdisc_le : |m1 - m0| ≤ (1 : ℝ) / (2 ^ s : ℝ) := by
        rw [← hdiff_m] at hip
        have hpow2 : (2 ^ (2 * s) : ℝ) = ((2 ^ s : ℝ) ^ 2) := by
          rw [Nat.mul_comm 2 s, pow_mul, sq]
        rw [hpow2, ← one_div_pow] at hip
        have habs_nn : 0 ≤ |m1 - m0| := abs_nonneg _
        have hrhs_nn : 0 ≤ (1 : ℝ) / (2 ^ s : ℝ) := by positivity
        nlinarith [sq_abs (m1 - m0)]
      rw [hprod_eq, hmass_eq, ← hsum_m] at hR
      have h5 : 5 * |m1 - m0| ≤ m1 + m0 := by
        calc 5 * |m1 - m0| ≤ 5 * ((1 : ℝ) / (2 ^ s : ℝ)) := by linarith
          _ = (5 : ℝ) / (2 ^ s : ℝ) := by ring
          _ ≤ m1 + m0 := hR
      have h1 : m1 - m0 ≤ |m1 - m0| := le_abs_self (m1 - m0)
      have h2 : m0 - m1 ≤ |m1 - m0| := by have := neg_le_abs (m1 - m0); linarith
      exact ⟨by dsimp [m0, m1] at *; linarith, by dsimp [m0, m1] at *; linarith⟩
  refine ⟨hμ, hρA, hpack, fun {k} w PiFam hUPost => ?_⟩
  have hthm := confMaj_upostBPPRect_lb_of_packing (t := 0) (b := 2 * s) (r := 0) (by norm_num)
    hμ hρA hρA (by positivity) hpack hUPost
  have h2 := hthm.2.2.2
  have hps : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have hmul : 1 * (2 ^ s : ℝ) < (4 * (4 ^ k : ℝ) * ((5 : ℝ) / (2 ^ s : ℝ))) * (2 ^ s : ℝ) :=
    mul_lt_mul_of_pos_right h2 hps
  have hsimp : (4 * (4 ^ k : ℝ) * ((5 : ℝ) / (2 ^ s : ℝ))) * (2 ^ s : ℝ) = 20 * (4 ^ k : ℝ) := by
    field_simp [hps.ne']; ring
  have hreal : (2 ^ s : ℝ) < 20 * (4 ^ k : ℝ) := by linarith
  exact_mod_cast hreal

end Cslib.Communication.Classes
