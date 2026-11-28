module

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle pseudorandomness for disjoint bitstring pairs via density increment

This module formalizes the coordinate-projection density-increment argument showing that any
combinatorial rectangle `X × Y ⊆ BitString n × BitString n` containing at least a `2 ^ (-c)`
fraction of all disjoint bitstring pairs must intersect the single-overlap set `D_i` on at least
`n - 2 c` coordinates `i : Fin n`.

## Main definitions

* `CslibFrontier.Computability.Communication.D0Set`,
  `CslibFrontier.Computability.Communication.DsingleSet`: coordinate-restricted disjoint and
  single-intersection sets (`|D0Set I| = 3 ^ |I|`).
* `CslibFrontier.Computability.Communication.rectDensity`: logarithmic density of a rectangle
  inside `D0Set I`.
* `CslibFrontier.Computability.Communication.projectRect`: coordinate projection of a rectangle
  fixing one side to `false`.
* `CslibFrontier.Computability.Communication.D0Full`,
  `CslibFrontier.Computability.Communication.DsingleFull`: full-space disjoint and
  single-intersection sets.

## Main results

* `CslibFrontier.Computability.Communication.projectRect_disjoint_Dsingle`: projection preserves
  avoidance of single-intersection sets on other coordinates.
* `CslibFrontier.Computability.Communication.projection_card_increment`,
  `CslibFrontier.Computability.Communication.projection_density_increment`: avoiding `D_i` forces
  one of the two projections to increase density by at least `1 / 2`.
* `CslibFrontier.Computability.Communication.rectangle_pseudorandom`: every rectangle with
  `|R ∩ D₀| ≥ |D₀| · 2 ^ (-c)` meets `D_i` on at least `n - 2 c` coordinates.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset
open Cslib (BitString)

/-! ## Disjoint sets `D₀^I`, `D_ℓ^I`, density, and rectangle projections -/

/-- The set `D₀^I = {(x, y) ∈ {0,1}^I × {0,1}^I : x ∧ y = 0^I}` of disjoint pairs on coordinates
`I ⊆ Fin n`. -/
def D0Set {n : ℕ} (I : Finset (Fin n)) : Finset ((I → Bool) × (I → Bool)) :=
  Finset.univ.filter fun p => ∀ j : I, !(p.1 j && p.2 j) = true

/-- The set `D_ℓ^I = {(x, y) ∈ {0,1}^I × {0,1}^I : x ∧ y = e_ℓ}` of pairs intersecting solely at
coordinate `ℓ ∈ I`. -/
def DsingleSet {n : ℕ} (I : Finset (Fin n)) (ℓ : I) : Finset ((I → Bool) × (I → Bool)) :=
  Finset.univ.filter fun p =>
    (p.1 ℓ && p.2 ℓ) = true ∧ ∀ j : I, j ≠ ℓ → !(p.1 j && p.2 j) = true

/-- `|D₀^I| = 3 ^ |I|`. -/
theorem card_D0Set {n : ℕ} (I : Finset (Fin n)) : #(D0Set I) = 3 ^ #I := by
  let encodePair : (I → Bool) × (I → Bool) → (I → Fin 3) := fun p j =>
    match p.1 j, p.2 j with
    | false, false => 0
    | false, true => 1
    | true, false => 2
    | true, true => 0
  let decodePair : (I → Fin 3) → (I → Bool) × (I → Bool) := fun f =>
    (fun j => decide (f j = 2), fun j => decide (f j = 1))
  have hbij : #(D0Set I) = #(Finset.univ : Finset (I → Fin 3)) := by
    refine Finset.card_nbij' encodePair decodePair
      (fun _ _ => Finset.mem_univ _)
      (fun f _ => ?_) (fun p hp => ?_) (fun f _ => ?_)
    · rw [Finset.mem_coe, D0Set, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      dsimp only [decodePair]
      have h3 : ∀ c : Fin 3, (!decide ((decide (c = 2) && decide (c = 1)) = true)) = true := by
        decide
      exact h3 (f j)
    · have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      · have hj := hp' j
        cases h1 : p.1 j <;> cases h2 : p.2 j <;> simp [encodePair, decodePair, h1, h2] at hj ⊢
    · funext j
      dsimp only [encodePair, decodePair]
      generalize f j = c
      fin_cases c <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- The density function `E^I(X × Y) = log₂(|(X × Y) ∩ D₀^I| / |D₀^I|)`. -/
noncomputable def rectDensity {n : ℕ} (I : Finset (Fin n))
    (X Y : Finset (I → Bool)) : ℝ :=
  Real.logb 2 ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ))

/-- Density of any rectangle is at most `0` (when the intersection with `D₀^I` is nonempty). -/
theorem rectDensity_le_zero {n : ℕ} (I : Finset (Fin n)) (X Y : Finset (I → Bool))
    (hne : ((X ×ˢ Y) ∩ D0Set I).Nonempty) :
    rectDensity I X Y ≤ 0 := by
  have hpos : (0 : ℝ) < (#((X ×ˢ Y) ∩ D0Set I) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hDpos : (0 : ℝ) < (#(D0Set I) : ℝ) := by
    rw [card_D0Set]; positivity
  have hle : (#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ) ≤ 1 := by
    rw [div_le_one hDpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  exact Real.logb_nonpos (by norm_num) (div_pos hpos hDpos).le hle

/-- Which side (`X` or `Y`) is fixed to `0` at coordinate `i` during projection. -/
inductive RectSide where
  /-- Fix `x_i = 0` on the `X` side (`C = X`). -/
  | left
  /-- Fix `y_i = 0` on the `Y` side (`C = Y`). -/
  | right
  deriving DecidableEq

/-- Restrict a bit vector on `I` to `I.erase i`. -/
def restrictErase {n : ℕ} {I : Finset (Fin n)} (i : Fin n) (x : I → Bool) :
    ↥(I.erase i) → Bool :=
  fun j => x ⟨j.1, Finset.mem_of_mem_erase j.2⟩

/-- Extend a bit vector `x'` on `I.erase i` to `I` by placing bit `b` at coordinate `i`. -/
def extendErase {n : ℕ} {I : Finset (Fin n)} (i : Fin n) (x' : ↥(I.erase i) → Bool)
    (b : Bool) : I → Bool :=
  fun j => if h : j.1 = i then b else x' ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩

@[simp] theorem restrictErase_extendErase {n : ℕ} {I : Finset (Fin n)} (i : Fin n)
    (x' : ↥(I.erase i) → Bool) (b : Bool) :
    restrictErase i (extendErase i x' b) = x' := by
  funext ⟨j, hj⟩
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [restrictErase, extendErase, hne]

@[simp] theorem extendErase_self {n : ℕ} {I : Finset (Fin n)} (i : I)
    (x' : ↥(I.erase i.1) → Bool) (b : Bool) :
    extendErase i.1 x' b i = b := by
  simp [extendErase]

theorem extendErase_restrictErase {n : ℕ} {I : Finset (Fin n)} (i : I) (x : I → Bool) :
    extendErase i.1 (restrictErase i.1 x) (x i) = x := by
  funext ⟨j, hj⟩
  by_cases hji : j = i.1
  · subst hji; simp [extendErase]
  · simp [extendErase, restrictErase, hji]

/-- Rectangle projection `Π_{i, C}(X × Y)`. -/
def projectRect {n : ℕ} {I : Finset (Fin n)} (i : I) (side : RectSide)
    (X Y : Finset (I → Bool)) :
    Finset (↥(I.erase i.1) → Bool) × Finset (↥(I.erase i.1) → Bool) :=
  match side with
  | .left =>
    ((X.filter fun x => x i = false).image (restrictErase i.1), Y.image (restrictErase i.1))
  | .right =>
    (X.image (restrictErase i.1), (Y.filter fun y => y i = false).image (restrictErase i.1))

/-- If `(X × Y) ∩ D_j^I = ∅` for `j ∈ I \ {i}`,
then `Π_{i, C}(X × Y) ∩ D_j^{I \ {i}} = ∅` for every side `C ∈ {X, Y}`. -/
theorem projectRect_disjoint_Dsingle {n : ℕ} {I : Finset (Fin n)} (i j : I) (hji : j ≠ i)
    (side : RectSide) (X Y : Finset (I → Bool))
    (hempty : (X ×ˢ Y) ∩ DsingleSet I j = ∅) :
    let P := projectRect i side X Y
    let j' : ↥(I.erase i.1) :=
      ⟨j.1, Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.2⟩⟩
    (P.1 ×ˢ P.2) ∩ DsingleSet (I.erase i.1) j' = ∅ := by
  intro P j'
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨x', y'⟩ hmem
  obtain ⟨hP, hD⟩ := Finset.mem_inter.mp hmem
  obtain ⟨hx', hy'⟩ := Finset.mem_product.mp hP
  obtain ⟨_, hDj, hDother⟩ := Finset.mem_filter.mp hD
  have hbuild : ∃ x ∈ X, ∃ y ∈ Y,
      restrictErase i.1 x = x' ∧ restrictErase i.1 y = y' ∧ (x i && y i) = false := by
    cases side with
    | left =>
      simp only [P, projectRect] at hx' hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨hxX, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨x, hxX, y, hyY, rfl, rfl, by simp [hxi]⟩
    | right =>
      simp only [P, projectRect] at hx' hy'
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨hyY, hyi⟩ := Finset.mem_filter.mp hy
      exact ⟨x, hxX, y, hyY, rfl, rfl, by simp [hyi]⟩
  obtain ⟨x, hxX, y, hyY, hx_eq, hy_eq, hxy_i⟩ := hbuild
  have hin : (x, y) ∈ (X ×ˢ Y) ∩ DsingleSet I j := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_⟩
    rw [DsingleSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only
      have hx_j : x j = x' j' := by rw [← hx_eq]; rfl
      have hy_j : y j = y' j' := by rw [← hy_eq]; rfl
      rwa [hx_j, hy_j]
    · intro k hkj
      dsimp only
      by_cases hki : k = i
      · subst hki; simp [hxy_i]
      · let k' : ↥(I.erase i.1) :=
          ⟨k.1, Finset.mem_erase.mpr ⟨fun h => hki (Subtype.ext h), k.2⟩⟩
        have hkj' : k' ≠ j' := fun h =>
          hkj (Subtype.ext (congrArg (Subtype.val : ↥(I.erase i.1) → Fin n) h))
        have hx_k : x k = x' k' := by rw [← hx_eq]; rfl
        have hy_k : y k = y' k' := by rw [← hy_eq]; rfl
        simpa only [hx_k, hy_k] using hDother k' hkj'
  rw [hempty] at hin
  exact Finset.notMem_empty _ hin

/-! ## Projection density-increment lemma -/

/-- Multiplicative form of the Projection Lemma:
if `(X × Y) ∩ D_i^I = ∅`, then there exists `side ∈ {left, right}` such that
`|(X × Y) ∩ D₀^I| ≤ 2 · |Π_{i, side}(X × Y) ∩ D₀^{I \ {i}}|`. -/
theorem projection_card_increment {n : ℕ} {I : Finset (Fin n)} (i : I)
    (X Y : Finset (I → Bool)) (hempty : (X ×ˢ Y) ∩ DsingleSet I i = ∅) :
    ∃ side : RectSide,
      #((X ×ˢ Y) ∩ D0Set I) ≤
        2 * #(((projectRect i side X Y).1 ×ˢ (projectRect i side X Y).2) ∩
          D0Set (I.erase i.1)) := by
  let I' := I.erase i.1
  let restr : ((I → Bool) × (I → Bool)) → ((I' → Bool) × (I' → Bool)) :=
    fun p => (restrictErase i.1 p.1, restrictErase i.1 p.2)
  let R0 := (X ×ˢ Y) ∩ D0Set I
  let L : Finset ((I' → Bool) × (I' → Bool)) := R0.image restr
  let extSet (p' : (I' → Bool) × (I' → Bool)) : Finset ((I → Bool) × (I → Bool)) :=
    R0.filter fun p => restr p = p'
  -- Step 1: every `p' ∈ L` lies in `D0Set I'`.
  have hL_sub_D0 : L ⊆ D0Set I' := by
    intro p' hp'
    obtain ⟨p, hpR0, rfl⟩ := Finset.mem_image.mp hp'
    have hpD0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hpR0).2).2
    rw [D0Set, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun j => by
      dsimp only [restr, restrictErase]
      exact hpD0 ⟨j.1, Finset.mem_of_mem_erase j.2⟩⟩
  -- Step 2: for every `p' ∈ L`, `1 ≤ #(extSet p') ≤ 2`.
  have hext_pos : ∀ p' ∈ L, 1 ≤ #(extSet p') := by
    intro p' hp'
    obtain ⟨p, hpR0, hpeq⟩ := Finset.mem_image.mp hp'
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpR0, hpeq⟩⟩
  have hext_le_two : ∀ p' ∈ L, #(extSet p') ≤ 2 := by
    intro p' hp'
    -- All elements of `extSet p'` are determined by `(p.1 i, p.2 i) ∈ {(F,F), (F,T), (T,F)}`.
    let bits : ((I → Bool) × (I → Bool)) → Bool × Bool := fun p => (p.1 i, p.2 i)
    have hinj : Set.InjOn bits (extSet p') := by
      intro p₁ hp₁ p₂ hp₂ hbits
      have hr₁ := (Finset.mem_filter.mp hp₁).2
      have hr₂ := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1 i = p₂.1 i := congrArg Prod.fst hbits
      have h2 : p₁.2 i = p₂.2 i := congrArg Prod.snd hbits
      have heq1 : p₁.1 = p₂.1 := by
        rw [← extendErase_restrictErase i p₁.1, ← extendErase_restrictErase i p₂.1,
          h1, show restrictErase i.1 p₁.1 = p'.1 from congrArg Prod.fst hr₁,
          show restrictErase i.1 p₂.1 = p'.1 from congrArg Prod.fst hr₂]
      have heq2 : p₁.2 = p₂.2 := by
        rw [← extendErase_restrictErase i p₁.2, ← extendErase_restrictErase i p₂.2,
          h2, show restrictErase i.1 p₁.2 = p'.2 from congrArg Prod.snd hr₁,
          show restrictErase i.1 p₂.2 = p'.2 from congrArg Prod.snd hr₂]
      exact Prod.ext heq1 heq2
    let S3 : Finset (Bool × Bool) := {(false, false), (false, true), (true, false)}
    have hsub3 : (extSet p').image bits ⊆ S3 := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      have hpD0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2).2 i
      cases h1 : p.1 i <;> cases h2 : p.2 i <;> simp [bits, S3, h1, h2] at hpD0 ⊢
    -- Show `(false, true)` and `(true, false)` cannot BOTH lie in `(extSet p').image bits`.
    have hnotboth : ¬ ((false, true) ∈ (extSet p').image bits ∧
        (true, false) ∈ (extSet p').image bits) := by
      rintro ⟨hft, htf⟩
      obtain ⟨p₁, hp₁, hb₁⟩ := Finset.mem_image.mp hft
      obtain ⟨p₂, hp₂, hb₂⟩ := Finset.mem_image.mp htf
      have hy1 : p₁.2 ∈ Y :=
        (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₁).1).1).2
      have hx2 : p₂.1 ∈ X :=
        (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₂).1).1).1
      have hp'D0 := (Finset.mem_filter.mp (hL_sub_D0 hp')).2
      have hbad : (p₂.1, p₁.2) ∈ (X ×ˢ Y) ∩ DsingleSet I i := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hx2, hy1⟩, ?_⟩
        rw [DsingleSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hx2i : p₂.1 i = true := congrArg Prod.fst hb₂
          have hy1i : p₁.2 i = true := congrArg Prod.snd hb₁
          simp [hx2i, hy1i]
        · intro k hki
          let k' : I' := ⟨k.1, Finset.mem_erase.mpr ⟨fun h => hki (Subtype.ext h), k.2⟩⟩
          have hxk : p₂.1 k = p'.1 k' :=
            congrFun (show restrictErase i.1 p₂.1 = p'.1 from
              congrArg Prod.fst (Finset.mem_filter.mp hp₂).2) k'
          have hyk : p₁.2 k = p'.2 k' :=
            congrFun (show restrictErase i.1 p₁.2 = p'.2 from
              congrArg Prod.snd (Finset.mem_filter.mp hp₁).2) k'
          dsimp only
          rw [hxk, hyk]
          exact hp'D0 k'
      rw [hempty] at hbad
      exact Finset.notMem_empty _ hbad
    rw [← Finset.card_image_of_injOn hinj]
    have hlt3 : #((extSet p').image bits) < #S3 := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub3, fun heq => ?_⟩)
      apply hnotboth
      rw [heq]
      decide
    have hS3card : #S3 = 3 := by decide
    omega
  -- Step 3: partition `L` into `A` (`|ext| = 2`) and `B` (`|ext| = 1`), and relate to projections.
  let Pleft := (projectRect i .left X Y).1 ×ˢ (projectRect i .left X Y).2
  let Pright := (projectRect i .right X Y).1 ×ˢ (projectRect i .right X Y).2
  let A := L.filter fun p' => #(extSet p') = 2
  let B := L.filter fun p' => #(extSet p') = 1
  have hA_in : ∀ p' ∈ A, p' ∈ Pleft ∧ p' ∈ Pright := by
    intro p' hp'
    have hp'L : p' ∈ L := (Finset.mem_filter.mp hp').1
    have hcard2 : #(extSet p') = 2 := (Finset.mem_filter.mp hp').2
    -- Since `#(extSet p') = 2`, there are two distinct elements `p₁, p₂ ∈ extSet p'`, and since
    -- `(F,T)` and `(T,F)` cannot both occur, `(F,F)` must be one of them!
    -- Even simpler: every element of `extSet p'` has `p.1 i = F` or `p.2 i = F`; if all had
    -- `p.1 i = T` then `p.2 i = F` for all, leaving at most 1 element, contradicting `# = 2`!
    have hex_left : ∃ p ∈ extSet p', p.1 i = false := by
      by_contra hno
      push Not at hno
      have hsub1 : #(extSet p') ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
        have hx1 : p₁.1 i = true := Bool.eq_true_of_not_eq_false (hno p₁ hp₁)
        have hx2 : p₂.1 i = true := Bool.eq_true_of_not_eq_false (hno p₂ hp₂)
        have hd1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₁).1).2).2 i
        have hd2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₂).1).2).2 i
        have hy1 : p₁.2 i = false := by cases h : p₁.2 i <;> simp [hx1, h] at hd1 ⊢
        have hy2 : p₂.2 i = false := by cases h : p₂.2 i <;> simp [hx2, h] at hd2 ⊢
        have hr₁ := (Finset.mem_filter.mp hp₁).2
        have hr₂ := (Finset.mem_filter.mp hp₂).2
        refine Prod.ext ?_ ?_
        · rw [← extendErase_restrictErase i p₁.1, ← extendErase_restrictErase i p₂.1,
            hx1, hx2, show restrictErase i.1 p₁.1 = p'.1 from congrArg Prod.fst hr₁,
            show restrictErase i.1 p₂.1 = p'.1 from congrArg Prod.fst hr₂]
        · rw [← extendErase_restrictErase i p₁.2, ← extendErase_restrictErase i p₂.2,
            hy1, hy2, show restrictErase i.1 p₁.2 = p'.2 from congrArg Prod.snd hr₁,
            show restrictErase i.1 p₂.2 = p'.2 from congrArg Prod.snd hr₂]
      omega
    have hex_right : ∃ p ∈ extSet p', p.2 i = false := by
      by_contra hno
      push Not at hno
      have hsub1 : #(extSet p') ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
        have hy1 : p₁.2 i = true := Bool.eq_true_of_not_eq_false (hno p₁ hp₁)
        have hy2 : p₂.2 i = true := Bool.eq_true_of_not_eq_false (hno p₂ hp₂)
        have hd1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₁).1).2).2 i
        have hd2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₂).1).2).2 i
        have hx1 : p₁.1 i = false := by cases h : p₁.1 i <;> simp [hy1, h] at hd1 ⊢
        have hx2 : p₂.1 i = false := by cases h : p₂.1 i <;> simp [hy2, h] at hd2 ⊢
        have hr₁ := (Finset.mem_filter.mp hp₁).2
        have hr₂ := (Finset.mem_filter.mp hp₂).2
        refine Prod.ext ?_ ?_
        · rw [← extendErase_restrictErase i p₁.1, ← extendErase_restrictErase i p₂.1,
            hx1, hx2, show restrictErase i.1 p₁.1 = p'.1 from congrArg Prod.fst hr₁,
            show restrictErase i.1 p₂.1 = p'.1 from congrArg Prod.fst hr₂]
        · rw [← extendErase_restrictErase i p₁.2, ← extendErase_restrictErase i p₂.2,
            hy1, hy2, show restrictErase i.1 p₁.2 = p'.2 from congrArg Prod.snd hr₁,
            show restrictErase i.1 p₂.2 = p'.2 from congrArg Prod.snd hr₂]
      omega
    obtain ⟨p₁, hp₁, h1f⟩ := hex_left
    obtain ⟨p₂, hp₂, h2f⟩ := hex_right
    have hp₁R := (Finset.mem_inter.mp (Finset.mem_filter.mp hp₁).1).1
    have hp₂R := (Finset.mem_inter.mp (Finset.mem_filter.mp hp₂).1).1
    have hr₁ := (Finset.mem_filter.mp hp₁).2
    have hr₂ := (Finset.mem_filter.mp hp₂).2
    have hr₁_1 : restrictErase i.1 p₁.1 = p'.1 := congrArg Prod.fst hr₁
    have hr₁_2 : restrictErase i.1 p₁.2 = p'.2 := congrArg Prod.snd hr₁
    have hr₂_1 : restrictErase i.1 p₂.1 = p'.1 := congrArg Prod.fst hr₂
    have hr₂_2 : restrictErase i.1 p₂.2 = p'.2 := congrArg Prod.snd hr₂
    constructor
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨p₁.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hp₁R).1, h1f⟩, hr₁_1⟩
      · exact Finset.mem_image.mpr ⟨p₁.2, (Finset.mem_product.mp hp₁R).2, hr₁_2⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨p₂.1, (Finset.mem_product.mp hp₂R).1, hr₂_1⟩
      · exact Finset.mem_image.mpr ⟨p₂.2, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hp₂R).2, h2f⟩, hr₂_2⟩
  have hB_in : ∀ p' ∈ B, p' ∈ Pleft ∨ p' ∈ Pright := by
    intro p' hp'
    obtain ⟨p, hpR0, hrp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp').1
    have hpR := (Finset.mem_inter.mp hpR0).1
    have hpD0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hpR0).2).2 i
    have hrp_1 : restrictErase i.1 p.1 = p'.1 := congrArg Prod.fst hrp
    have hrp_2 : restrictErase i.1 p.2 = p'.2 := congrArg Prod.snd hrp
    cases h1 : p.1 i
    · left
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hpR).1, h1⟩, hrp_1⟩
      · exact Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hpR).2, hrp_2⟩
    · right
      have h2 : p.2 i = false := by cases hb : p.2 i <;> simp [h1, hb] at hpD0 ⊢
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨p.1, (Finset.mem_product.mp hpR).1, hrp_1⟩
      · exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hpR).2, h2⟩, hrp_2⟩
  -- Step 4: count `#R0 = 2 * #A + #B` and `#(L ∩ Pleft) + #(L ∩ Pright) ≥ 2 * #A + #B`.
  have hR0_sum : #R0 = 2 * #A + #B := by
    have hfib : #R0 = ∑ p' ∈ L, #(extSet p') := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (s := R0) (t := L) (g := restr) (fun p hp => Finset.mem_image_of_mem restr hp)]
      exact Finset.sum_congr rfl fun p' _ => (Finset.card_eq_sum_ones _).symm
    have hpart : ∑ p' ∈ L, #(extSet p') = (∑ p' ∈ A, #(extSet p')) + ∑ p' ∈ B, #(extSet p') := by
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p' hA hB => by
        have h2 := (Finset.mem_filter.mp hA).2
        have h1 := (Finset.mem_filter.mp hB).2
        omega
      have hunion : A ∪ B = L := by
        ext p'
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp'
          have hpos := hext_pos p' hp'
          have hle := hext_le_two p' hp'
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr ⟨hp', by omega⟩
          · exact Or.inl ⟨hp', heq⟩
      rw [← hunion, Finset.sum_union hdisj]
    rw [hfib, hpart]
    have hAsum : ∑ p' ∈ A, #(extSet p') = 2 * #A := by
      rw [Finset.sum_congr rfl fun p' hp' => (Finset.mem_filter.mp hp').2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hBsum : ∑ p' ∈ B, #(extSet p') = #B := by
      rw [Finset.sum_congr rfl fun p' hp' => (Finset.mem_filter.mp hp').2,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [hAsum, hBsum]
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun p' hA hB => by
    have h2 := (Finset.mem_filter.mp hA).2
    have h1 := (Finset.mem_filter.mp hB).2
    omega
  have hB_cover : B ⊆ (B ∩ Pleft) ∪ (B ∩ Pright) := fun p' hp' => by
    rcases hB_in p' hp' with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp', h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp', h⟩)
  have hB_sum : #B ≤ #(B ∩ Pleft) + #(B ∩ Pright) :=
    (Finset.card_le_card hB_cover).trans (Finset.card_union_le _ _)
  have hleft_ge : #A + #(B ∩ Pleft) ≤ #(Pleft ∩ D0Set I') := by
    have hsub : A ∪ (B ∩ Pleft) ⊆ Pleft ∩ D0Set I' := by
      intro p' hp'
      rcases Finset.mem_union.mp hp' with hA | hBP
      · exact Finset.mem_inter.mpr ⟨(hA_in p' hA).1, hL_sub_D0 (Finset.mem_filter.mp hA).1⟩
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hBP).2,
            hL_sub_D0 (Finset.mem_filter.mp (Finset.mem_inter.mp hBP).1).1⟩
    have hdisj' : Disjoint A (B ∩ Pleft) :=
      Disjoint.mono_right Finset.inter_subset_left hAB_disj
    rw [← Finset.card_union_of_disjoint hdisj']
    exact Finset.card_le_card hsub
  have hright_ge : #A + #(B ∩ Pright) ≤ #(Pright ∩ D0Set I') := by
    have hsub : A ∪ (B ∩ Pright) ⊆ Pright ∩ D0Set I' := by
      intro p' hp'
      rcases Finset.mem_union.mp hp' with hA | hBP
      · exact Finset.mem_inter.mpr ⟨(hA_in p' hA).2, hL_sub_D0 (Finset.mem_filter.mp hA).1⟩
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hBP).2,
            hL_sub_D0 (Finset.mem_filter.mp (Finset.mem_inter.mp hBP).1).1⟩
    have hdisj' : Disjoint A (B ∩ Pright) :=
      Disjoint.mono_right Finset.inter_subset_left hAB_disj
    rw [← Finset.card_union_of_disjoint hdisj']
    exact Finset.card_le_card hsub
  have htot : #R0 ≤ #(Pleft ∩ D0Set I') + #(Pright ∩ D0Set I') := by omega
  by_cases hcmp : #(Pleft ∩ D0Set I') ≤ #(Pright ∩ D0Set I')
  · exact ⟨.right, show #R0 ≤ 2 * #(Pright ∩ D0Set I') by omega⟩
  · exact ⟨.left, show #R0 ≤ 2 * #(Pleft ∩ D0Set I') by omega⟩

/-- Density-increment projection bound: if `(X × Y) ∩ D₀^I` is nonempty and
`(X × Y) ∩ D_i^I = ∅`, then there exists `side ∈ {left, right}` such that
`E^{I \ {i}}(Π_{i, side}(X × Y)) ≥ E^I(X × Y) + 1 / 2`. -/
theorem projection_density_increment {n : ℕ} {I : Finset (Fin n)} (i : I)
    (X Y : Finset (I → Bool)) (hne : ((X ×ˢ Y) ∩ D0Set I).Nonempty)
    (hempty : (X ×ˢ Y) ∩ DsingleSet I i = ∅) :
    ∃ side : RectSide,
      rectDensity I X Y + 1 / 2 ≤
        rectDensity (I.erase i.1) (projectRect i side X Y).1 (projectRect i side X Y).2 := by
  obtain ⟨side, hcard⟩ := projection_card_increment i X Y hempty
  refine ⟨side, ?_⟩
  set P := projectRect i side X Y
  have hpos : (0 : ℝ) < (#((X ×ˢ Y) ∩ D0Set I) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hcard' : (#((X ×ˢ Y) ∩ D0Set I) : ℝ) ≤ 2 * (#((P.1 ×ˢ P.2) ∩ D0Set (I.erase i.1)) : ℝ) := by
    exact_mod_cast hcard
  have hPpos : (0 : ℝ) < (#((P.1 ×ˢ P.2) ∩ D0Set (I.erase i.1)) : ℝ) := by linarith
  have hcard_erase : #(I.erase i.1) + 1 = #I := by
    rw [Finset.card_erase_of_mem i.2, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i.1, i.2⟩)]
  have hD_rel : (#(D0Set I) : ℝ) = 3 * (#(D0Set (I.erase i.1)) : ℝ) := by
    rw [card_D0Set, card_D0Set, ← hcard_erase, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  have hD'pos : (0 : ℝ) < (#(D0Set (I.erase i.1)) : ℝ) := by
    rw [card_D0Set]; positivity
  have hDpos : (0 : ℝ) < (#(D0Set I) : ℝ) := by rw [hD_rel]; positivity
  have hratio : (3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ)) ≤
      (#((P.1 ×ˢ P.2) ∩ D0Set (I.erase i.1)) : ℝ) / (#(D0Set (I.erase i.1)) : ℝ) := by
    rw [hD_rel]
    have hmul : (3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (3 * (#(D0Set (I.erase i.1)) : ℝ))) =
        (#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (2 * (#(D0Set (I.erase i.1)) : ℝ)) := by
      field_simp
    rw [hmul, div_le_div_iff₀ (by positivity) hD'pos]
    nlinarith
  have hlog32 : (1 / 2 : ℝ) ≤ Real.logb 2 (3 / 2 : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
  unfold rectDensity
  have hmono : Real.logb 2 ((3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ))) ≤
      Real.logb 2 ((#((P.1 ×ˢ P.2) ∩ D0Set (I.erase i.1)) : ℝ) / (#(D0Set (I.erase i.1)) : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
  rw [Real.logb_mul (by norm_num) (div_pos hpos hDpos).ne'] at hmono
  linarith

/-! ## Rectangle pseudorandomness for disjoint pairs -/

/-- Inductive density-increment bound over any coordinate subset `I ⊆ Fin n`:
letting `good(I, X, Y) = {i ∈ I : (X × Y) ∩ D_i^I ≠ ∅}`, we have
`(3 / 2) ^ (|I| - |good|) * (|(X × Y) ∩ D₀^I| / |D₀^I|) ≤ 1`. -/
private theorem density_increment_induction {n : ℕ} :
    ∀ (m : ℕ) (I : Finset (Fin n)), #I = m →
      ∀ (X Y : Finset (I → Bool)),
        let good := I.attach.filter fun i => ((X ×ˢ Y) ∩ DsingleSet I i).Nonempty
        (3 / 2 : ℝ) ^ (#I - #good) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ)) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro I hI X Y
    have hI0 : #I = 0 := hI
    have hD : (#(D0Set I) : ℝ) = 1 := by rw [card_D0Set, hI0, pow_zero, Nat.cast_one]
    have hle : (#((X ×ˢ Y) ∩ D0Set I) : ℝ) ≤ (#(D0Set I) : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    simp only [hI0, Nat.zero_sub, pow_zero, one_mul, hD, div_one] at hle ⊢
    exact hle
  | succ m ih =>
    intro I hI X Y
    dsimp only
    set good := I.attach.filter fun i => ((X ×ˢ Y) ∩ DsingleSet I i).Nonempty
    by_cases hall : #good = #I
    · rw [hall, Nat.sub_self, pow_zero, one_mul]
      have hDpos : (0 : ℝ) < (#(D0Set I) : ℝ) := by rw [card_D0Set]; positivity
      rw [div_le_one hDpos]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    · have hgood_le : #good ≤ #I := by
        calc #good ≤ #(I.attach) := Finset.card_filter_le _ _
          _ = #I := Finset.card_attach
      have hgood_lt : #good < #I := Nat.lt_of_le_of_ne hgood_le hall
      have hnotall : ∃ i ∈ I.attach, i ∉ good := by
        by_contra hno
        push Not at hno
        have hsub : I.attach ⊆ good := fun i hi => hno i hi
        have := Finset.card_le_card hsub
        rw [Finset.card_attach] at this
        omega
      obtain ⟨i, _, hi_not⟩ := hnotall
      have hempty : (X ×ˢ Y) ∩ DsingleSet I i = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩)
      obtain ⟨side, hinc⟩ := projection_card_increment i X Y hempty
      set I' := I.erase i.1
      set P := projectRect i side X Y
      have hI'card : #I' = m := by
        rw [Finset.card_erase_of_mem i.2, hI, Nat.add_sub_cancel]
      have hstep := ih I' hI'card P.1 P.2
      dsimp only at hstep
      set good' := I'.attach.filter fun j => ((P.1 ×ˢ P.2) ∩ DsingleSet I' j).Nonempty
      -- By `projectRect_disjoint_Dsingle`, every `j ∈ good'` maps injectively into `good`.
      have hgood'_le : #good' ≤ #good := by
        let liftIdx : {x // x ∈ I'} → {x // x ∈ I} := fun j =>
          ⟨j.1, Finset.mem_of_mem_erase j.2⟩
        have hinj : Function.Injective liftIdx := fun j₁ j₂ h =>
          Subtype.ext (congrArg (Subtype.val : ↥I → Fin n) h)
        have hmaps : ∀ j ∈ good', liftIdx j ∈ good := by
          intro j hj
          have hne' := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hne_ji : liftIdx j ≠ i := fun h =>
            (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h)
          have hdisj := projectRect_disjoint_Dsingle i (liftIdx j) hne_ji side X Y hemp
          have hj_eq : (⟨(liftIdx j).1, Finset.mem_erase.mpr
              ⟨fun h => hne_ji (Subtype.ext h), (liftIdx j).2⟩⟩ : {x // x ∈ I'}) = j :=
            Subtype.ext rfl
          rw [hj_eq] at hdisj
          exact Finset.not_nonempty_iff_eq_empty.mpr hdisj hne'
        calc #good' = #(good'.image liftIdx) := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ #good := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      have hexp_le : #I - #good - 1 ≤ #I' - #good' := by omega
      have hpow_le : (3 / 2 : ℝ) ^ (#I - #good - 1) ≤ (3 / 2 : ℝ) ^ (#I' - #good') :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      have hD_rel : (#(D0Set I) : ℝ) = 3 * (#(D0Set I') : ℝ) := by
        rw [card_D0Set, card_D0Set, hI, hI'card, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      have hD'pos : (0 : ℝ) < (#(D0Set I') : ℝ) := by rw [card_D0Set]; positivity
      have hcard' : (#((X ×ˢ Y) ∩ D0Set I) : ℝ) ≤ 2 * (#((P.1 ×ˢ P.2) ∩ D0Set I') : ℝ) := by
        exact_mod_cast hinc
      have hdens : (3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ)) ≤
          (#((P.1 ×ˢ P.2) ∩ D0Set I') : ℝ) / (#(D0Set I') : ℝ) := by
        rw [hD_rel]
        have hrew : (3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (3 * (#(D0Set I') : ℝ))) =
            (#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (2 * (#(D0Set I') : ℝ)) := by field_simp
        rw [hrew, div_le_div_iff₀ (by positivity) hD'pos]
        nlinarith
      have hpow_split : (3 / 2 : ℝ) ^ (#I - #good) =
          (3 / 2 : ℝ) ^ (#I - #good - 1) * (3 / 2 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc (3 / 2 : ℝ) ^ (#I - #good) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ))
          = (3 / 2 : ℝ) ^ (#I - #good - 1) *
              ((3 / 2 : ℝ) * ((#((X ×ˢ Y) ∩ D0Set I) : ℝ) / (#(D0Set I) : ℝ))) := by
            rw [hpow_split, mul_assoc]
        _ ≤ (3 / 2 : ℝ) ^ (#I' - #good') *
              ((#((P.1 ×ˢ P.2) ∩ D0Set I') : ℝ) / (#(D0Set I') : ℝ)) :=
            mul_le_mul hpow_le hdens (by positivity) (by positivity)
        _ ≤ 1 := hstep

/-- Full-space disjoint pairs `D₀ ⊆ {0,1}^n × {0,1}^n`. -/
def D0Full (n : ℕ) : Finset (BitString n × BitString n) :=
  Finset.univ.filter fun p => ∀ i : Fin n, !(p.1 i && p.2 i) = true

/-- Full-space single-intersection pairs `D_ℓ ⊆ {0,1}^n × {0,1}^n`. -/
def DsingleFull (n : ℕ) (ℓ : Fin n) : Finset (BitString n × BitString n) :=
  Finset.univ.filter fun p =>
    (p.1 ℓ && p.2 ℓ) = true ∧ ∀ j : Fin n, j ≠ ℓ → !(p.1 j && p.2 j) = true

/-- **Rectangle pseudorandomness for disjoint pairs**:
Let `R = X × Y ⊆ {0,1}^n × {0,1}^n` be any rectangle with `|R ∩ D₀| ≥ |D₀| · 2^{-c}`.
Then there exists a subset `S ⊆ Fin n` of size `|S| ≥ n - 2 c` such that
`(X × Y) ∩ D_i` is nonempty for every `i ∈ S`. -/
theorem rectangle_pseudorandom {n : ℕ} (X Y : Finset (BitString n)) {c : ℝ}
    (hsize : (#(D0Full n) : ℝ) * (2 : ℝ) ^ (-c) ≤ (#((X ×ˢ Y) ∩ D0Full n) : ℝ)) :
    ∃ S : Finset (Fin n), (n : ℝ) - 2 * c ≤ (#S : ℝ) ∧
      ∀ i ∈ S, ((X ×ˢ Y) ∩ DsingleFull n i).Nonempty := by
  let U : Finset (Fin n) := Finset.univ
  let e : BitString n ≃ (U → Bool) :=
    { toFun := fun x j => x j.1
      invFun := fun x j => x ⟨j, Finset.mem_univ j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let X' : Finset (U → Bool) := X.image e
  let Y' : Finset (U → Bool) := Y.image e
  have hD0_card : #(D0Full n) = #(D0Set U) := by
    refine Finset.card_nbij' (fun p => (e p.1, e p.2)) (fun p => (e.symm p.1, e.symm p.2))
      (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [Finset.mem_coe, D0Set, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 j.1⟩
    · rw [Finset.mem_coe, D0Full, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun j =>
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 ⟨j, Finset.mem_univ j⟩⟩
  have hRD0_card : #((X ×ˢ Y) ∩ D0Full n) = #((X' ×ˢ Y') ∩ D0Set U) := by
    refine Finset.card_nbij' (fun p => (e p.1, e p.2)) (fun p => (e.symm p.1, e.symm p.2))
      (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    · obtain ⟨hXY, hD0⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hXY
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem e hx, Finset.mem_image_of_mem e hy⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp hD0).2 j.1⟩⟩)
    · obtain ⟨hXY, hD0⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hXY
      obtain ⟨x, hxX, hx_eq⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hyY, hy_eq⟩ := Finset.mem_image.mp hy
      have hx' : e.symm p.1 = x := by rw [← hx_eq]; rfl
      have hy' : e.symm p.2 = y := by rw [← hy_eq]; rfl
      refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
      · dsimp only; rwa [hx']
      · dsimp only; rwa [hy']
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp hD0).2 ⟨j, Finset.mem_univ j⟩⟩
  have hmain := density_increment_induction #U U rfl X' Y'
  dsimp only at hmain
  set good := U.attach.filter fun i => ((X' ×ˢ Y') ∩ DsingleSet U i).Nonempty
  let S : Finset (Fin n) := good.image Subtype.val
  have hScard : #S = #good := Finset.card_image_of_injective good Subtype.val_injective
  have hUcard : #U = n := by simp [U]
  have hDpos : (0 : ℝ) < (#(D0Set U) : ℝ) := by rw [card_D0Set]; positivity
  have hdens_ge : (2 : ℝ) ^ (-c) ≤ (#((X' ×ˢ Y') ∩ D0Set U) : ℝ) / (#(D0Set U) : ℝ) := by
    rw [le_div_iff₀ hDpos, ← hD0_card, ← hRD0_card, mul_comm]
    exact hsize
  have h32_bound : (3 / 2 : ℝ) ^ (n - #S) * (2 : ℝ) ^ (-c) ≤ 1 := by
    have hexp_eq : n - #S = #U - #good := by omega
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hdens_ge (by positivity)).trans hmain
  have h2_half : (2 : ℝ) ^ (((n - #S : ℕ) : ℝ) / 2) ≤ (3 / 2 : ℝ) ^ (n - #S) := by
    have hsq : ((2 : ℝ) ^ (((n - #S : ℕ) : ℝ) / 2)) ^ 2 ≤ ((3 / 2 : ℝ) ^ (n - #S)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (((n - #S : ℕ) : ℝ) / 2) * (2 : ℕ) = ((n - #S : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← pow_mul, mul_comm (n - #S) 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2) _
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((n - #S : ℕ) : ℝ) / 2),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (n - #S)]
  have hpow_le1 : (2 : ℝ) ^ (((n - #S : ℕ) : ℝ) / 2 - c) ≤ 1 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    exact (mul_le_mul_of_nonneg_right h2_half (by positivity)).trans h32_bound
  have hexp_le0 : ((n - #S : ℕ) : ℝ) / 2 - c ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt
    linarith
  have hSle : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcard_S : (n : ℝ) - 2 * c ≤ (#S : ℝ) := by
    rw [Nat.cast_sub hSle] at hexp_le0
    linarith
  refine ⟨S, hcard_S, ?_⟩
  intro i hiS
  obtain ⟨i', hi'good, rfl⟩ := Finset.mem_image.mp hiS
  obtain ⟨⟨x', y'⟩, hmem⟩ := (Finset.mem_filter.mp hi'good).2
  obtain ⟨hXY', hDs'⟩ := Finset.mem_inter.mp hmem
  obtain ⟨hx', hy'⟩ := Finset.mem_product.mp hXY'
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨_, hi_both, hother⟩ := Finset.mem_filter.mp hDs'
  refine ⟨(x, y), Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_⟩⟩
  rw [DsingleFull, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hi_both, fun j hji => ?_⟩
  exact hother ⟨j, Finset.mem_univ j⟩ (fun h => hji (congrArg Subtype.val h))


end CslibFrontier.Computability.Communication
