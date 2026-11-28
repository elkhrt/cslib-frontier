module

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric protection lemmas for real halfspaces on the Boolean hypercube

This module develops geometric protection properties of real linear halfspaces containing the
midpoint `(1/2, ..., 1/2)` of the Boolean hypercube `[0, 1]^n` (called *good* halfspaces) under
partial Boolean restrictions.

## Main definitions

* `Halfspace`: a real linear halfspace `{x | ∑ i, w i * x i ≥ c}` over a finite index type.
* `Halfspace.IsGood`: membership of the hypercube midpoint `fun _ => 1/2`.
* `PartialRestriction`: partial Boolean assignment to coordinates of a finite index type,
  with midpoint evaluation, restriction of halfspaces, and composition.
* `IsOnTwoFace`: membership in a two-dimensional subcube face of `[0, 1]^n`.

## Main results

* `exists_fix_one_good_of_good`: fixing a single coordinate preserves goodness for at least one
  Boolean value.
* `exists_point_on_twoFace_mem_halfspace`: any hyperplane passing through a point of `[0, 1]^n`
  meets a two-dimensional face of the hypercube.
* `exists_fix_good_of_twoFace`: two-face protection for pairs of good halfspaces.
* `exists_fix_pair_good_of_good`: midpoint protection when restricting variables to preserve
  goodness of two halfspaces simultaneously.
-/

public section

namespace CslibFrontier.Logics.Propositional.SemanticCuttingPlanes

open Finset

/-! ### Real Halfspaces and Partial Restrictions -/

/-- A real halfspace `H = {x ∈ ℝ^V | c ≤ ∑ v, w v * x v}`. -/
@[ext]
structure Halfspace (V : Type*) where
  /-- Normal weight vector. -/
  w : V → ℝ
  /-- Threshold constant. -/
  c : ℝ

/-- A partial Boolean restriction `ρ ∈ {0, 1, *}^V`, encoded as `V → Option Bool`. -/
abbrev PartialRestriction (V : Type*) := V → Option Bool

namespace Halfspace

variable {V : Type*}

/-- Membership `x ∈ H`: `H.c ≤ ∑ v, H.w v * x v`. -/
@[expose] def mem [Fintype V] (H : Halfspace V) (x : V → ℝ) : Prop :=
  H.c ≤ ∑ v : V, H.w v * x v

/-- the definition: a halfspace `H` is **good** if it contains `(1/2, ..., 1/2)`. -/
@[expose] def IsGood [Fintype V] (H : Halfspace V) : Prop :=
  H.mem (fun _ => (1 / 2 : ℝ))

/-- The trivial universal halfspace `0 ≤ 0` (`ℝ^V`), used at the root of a top-down sCP proof. -/
def univ (V : Type*) : Halfspace V := ⟨0, 0⟩

theorem mem_univ [Fintype V] (x : V → ℝ) : (Halfspace.univ V).mem x := by
  simp [Halfspace.univ, Halfspace.mem]

theorem isGood_univ [Fintype V] : (Halfspace.univ V).IsGood :=
  mem_univ _

end Halfspace

namespace PartialRestriction

variable {V : Type*}

/-- The empty partial restriction `* ^ V`. -/
def empty (V : Type*) : PartialRestriction V := fun _ => none

/-- The set of coordinates fixed by `ρ`. -/
def fix [Fintype V] (ρ : PartialRestriction V) : Finset V :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- The set of coordinates left free by `ρ`. -/
def free [Fintype V] (ρ : PartialRestriction V) : Finset V :=
  Finset.univ.filter fun v => (ρ v).isNone

/-- Real vector obtained by setting fixed coordinates to `0/1` and free coordinates to `1/2`. -/
noncomputable def evalMid (ρ : PartialRestriction V) (v : V) : ℝ :=
  match ρ v with
  | none => 1 / 2
  | some b => if b then 1 else 0

/-- Combine two partial restrictions `ρ` then `τ` (keeping `ρ v` when already fixed). -/
def comp (ρ τ : PartialRestriction V) : PartialRestriction V :=
  fun v => (ρ v).or (τ v)

/-- A total Boolean assignment `σ : V → Bool` extends `ρ`. -/
@[expose] def Extends (ρ : PartialRestriction V) (σ : V → Bool) : Prop :=
  ∀ v b, ρ v = some b → σ v = b

theorem mem_fix [Fintype V] {ρ : PartialRestriction V} {v : V} :
    v ∈ ρ.fix ↔ (ρ v).isSome = true := by
  simp [fix]

theorem mem_free [Fintype V] {ρ : PartialRestriction V} {v : V} :
    v ∈ ρ.free ↔ ρ v = none := by
  simp [free]

theorem fix_empty [Fintype V] : (empty V).fix = ∅ := by
  ext v; simp [fix, empty]

theorem fix_comp [Fintype V] [DecidableEq V] (ρ τ : PartialRestriction V) :
    (ρ.comp τ).fix = ρ.fix ∪ τ.fix := by
  ext v
  simp only [fix, comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases hρ : ρ v <;> cases hτ : τ v <;> simp [hρ, hτ]

theorem comp_empty_right (ρ : PartialRestriction V) : ρ.comp (empty V) = ρ := by
  funext v; unfold comp empty; cases ρ v <;> rfl

theorem comp_empty_left (ρ : PartialRestriction V) : (empty V).comp ρ = ρ := by
  funext v; rfl

theorem extends_empty (σ : V → Bool) : (empty V).Extends σ := by
  intro _ _ h; cases h

@[simp] theorem empty_apply (V : Type*) (v : V) : empty V v = none := by
  unfold empty; rfl

@[simp] theorem comp_apply (ρ τ : PartialRestriction V) (v : V) :
    ρ.comp τ v = (ρ v).or (τ v) := by
  unfold comp; rfl

@[simp] theorem evalMid_none {ρ : PartialRestriction V} {v : V} (h : ρ v = none) :
    ρ.evalMid v = 1 / 2 := by
  simp [evalMid, h]

@[simp] theorem evalMid_some_true {ρ : PartialRestriction V} {v : V} (h : ρ v = some true) :
    ρ.evalMid v = 1 := by
  simp [evalMid, h]

@[simp] theorem evalMid_some_false {ρ : PartialRestriction V} {v : V} (h : ρ v = some false) :
    ρ.evalMid v = 0 := by
  simp [evalMid, h]

@[simp] theorem evalMid_empty (V : Type*) : (empty V).evalMid = fun _ => (1 / 2 : ℝ) := by
  funext v; simp [evalMid, empty]

theorem extends_comp_iff {ρ τ : PartialRestriction V} {σ : V → Bool}
    (hdisj : ∀ v, (ρ v).isSome = true → τ v = none) :
    (ρ.comp τ).Extends σ ↔ ρ.Extends σ ∧ τ.Extends σ := by
  constructor
  · intro h
    refine ⟨fun v b hρ => h v b (by simp [comp, hρ]), fun v b hτ => ?_⟩
    cases hρ : ρ v with
    | none => exact h v b (by simp [comp, hρ, hτ])
    | some _ => exfalso; have := hdisj v (by simp [hρ]); rw [this] at hτ; cases hτ
  · rintro ⟨hρ, hτ⟩ v b hcomp
    cases hv : ρ v with
    | none => exact hτ v b (by simpa [comp, hv] using hcomp)
    | some b' =>
      have : b' = b := by simpa [comp, hv] using hcomp
      subst this; exact hρ v b' hv

end PartialRestriction

/-- The restricted halfspace `H ↾ ρ` on the free coordinates `{v // ρ v = none}`. -/
def Halfspace.restrict {V : Type*} [Fintype V] (H : Halfspace V) (ρ : PartialRestriction V) :
    Halfspace {v : V // ρ v = none} where
  w v := H.w v.1
  c := H.c - ∑ v ∈ ρ.fix, H.w v * (match ρ v with | some true => 1 | _ => 0)

@[simp] theorem Halfspace.restrict_w {V : Type*} [Fintype V] (H : Halfspace V)
    (ρ : PartialRestriction V) (u : {v : V // ρ v = none}) :
    (H.restrict ρ).w u = H.w u.1 := by
  unfold Halfspace.restrict; rfl

theorem Halfspace.restrict_c {V : Type*} [Fintype V] (H : Halfspace V)
    (ρ : PartialRestriction V) :
    (H.restrict ρ).c =
      H.c - ∑ v ∈ ρ.fix, H.w v * (match ρ v with | some true => 1 | _ => 0) := by
  unfold Halfspace.restrict; rfl

/-- Fundamental characterization: `H ↾ ρ` is good iff `H` contains `ρ.evalMid`! -/
theorem Halfspace.isGood_restrict_iff {V : Type*} [Fintype V] (H : Halfspace V)
    (ρ : PartialRestriction V) :
    (H.restrict ρ).IsGood ↔ H.mem ρ.evalMid := by
  classical
  unfold Halfspace.IsGood Halfspace.mem Halfspace.restrict
  dsimp only
  have hpart : ∑ v : V, H.w v * ρ.evalMid v =
      (∑ v ∈ ρ.fix, H.w v * (match ρ v with | some true => 1 | _ => 0)) +
      (∑ v : {v : V // ρ v = none}, H.w v.1 * (1 / 2 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => (ρ v).isSome = true)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hs : (ρ v).isSome = true := (Finset.mem_filter.1 hv).2
      cases hρ : ρ v with
      | none => simp [hρ] at hs
      | some b => cases b <;> simp [PartialRestriction.evalMid, hρ]
    · rw [← Finset.sum_coe_sort (Finset.univ.filter fun v : V => ¬(ρ v).isSome = true)]
      refine Finset.sum_bij (fun x _ => ⟨x.1, by
          have := (Finset.mem_filter.1 x.2).2; cases h : ρ x.1 <;> simp_all⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (Subtype.mk.inj h))
        (fun b _ => ⟨⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [b.2]⟩⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun a _ => ?_)
      have hnone : ρ a.1 = none := by
        have := (Finset.mem_filter.1 a.2).2; cases h : ρ a.1 <;> simp_all
      simp [PartialRestriction.evalMid, hnone]
  rw [hpart]
  constructor <;> intro h <;> linarith

/-! ### the protection lemma: Parity-Preserving Good Restrictions -/

/-- Let `H` be a good halfspace over `V`, `I ⊆ V` with `|I| ≥ 2`, and `b : Bool`.
Then there exists a partial restriction `ρ` with `fix ρ = I`, parity on `I` equal to `b`, and
`H ↾ ρ` good. -/
theorem exists_fix_one_good_of_good {V : Type*} [Fintype V] {H : Halfspace V}
    (hgood : H.IsGood) {I : Finset V} (hI : 2 ≤ I.card) (b : Bool) :
    ∃ ρ : PartialRestriction V,
      ρ.fix = I ∧
      (Cslib.parityOn I (fun v => (ρ v).getD false) = b) ∧
      (H.restrict ρ).IsGood := by
  classical
  have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v₀, hv₀I, hv₀min⟩ := Finset.exists_min_image I (fun v => |H.w v|) hIne
  have herase_ne : (I.erase v₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv₀I]; omega
  obtain ⟨v₁, hv₁E⟩ := herase_ne
  have hv₁I : v₁ ∈ I := Finset.mem_of_mem_erase hv₁E
  have hv₁ne : v₁ ≠ v₀ := Finset.ne_of_mem_erase hv₁E
  -- Greedy choice on `I.erase v₀`, parity-fixing bit on `v₀`.
  let greedy : V → Bool := fun v => decide (0 ≤ H.w v)
  let b₀ : Bool := b ^^ Cslib.parityOn (I.erase v₀) greedy
  let ρ : PartialRestriction V := fun v =>
    if v = v₀ then some b₀ else if v ∈ I then some (greedy v) else none
  have hfix : ρ.fix = I := by
    ext v
    simp only [PartialRestriction.fix, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
    split_ifs with h1 h2
    · subst h1; simp [hv₀I]
    · simp [h2]
    · simp [h2]
  have hparity : Cslib.parityOn I (fun v => (ρ v).getD false) = b := by
    have hIeq : I = insert v₀ (I.erase v₀) := (Finset.insert_erase hv₀I).symm
    rw [hIeq, Cslib.parityOn_insert (Finset.notMem_erase v₀ I)]
    have hval0 : (ρ v₀).getD false = b₀ := by simp [ρ]
    have hvalE : Cslib.parityOn (I.erase v₀) (fun v => (ρ v).getD false) =
        Cslib.parityOn (I.erase v₀) greedy := by
      refine Cslib.parityOn_congr fun v hv => ?_
      have hne : v ≠ v₀ := Finset.ne_of_mem_erase hv
      have hmem : v ∈ I := Finset.mem_of_mem_erase hv
      simp [ρ, hne, hmem]
    rw [hval0, hvalE]
    simp only [b₀]
    cases b <;> cases Cslib.parityOn (I.erase v₀) greedy <;> rfl
  refine ⟨ρ, hfix, hparity, (H.isGood_restrict_iff ρ).2 ?_⟩
  -- Show `∑ v, H.w v * (1 / 2) ≤ ∑ v, H.w v * ρ.evalMid v`.
  have hge : ∑ v : V, H.w v * (1 / 2 : ℝ) ≤ ∑ v : V, H.w v * ρ.evalMid v := by
    have hdiff_nonneg : 0 ≤ ∑ v : V, (H.w v * ρ.evalMid v - H.w v * (1 / 2 : ℝ)) := by
      -- Split off `{v₀, v₁}`: every other term is `≥ 0`, and the `{v₀, v₁}` pair has sum
      -- `≥ |H.w v₁| / 2 - |H.w v₀| / 2 ≥ 0`.
      let rest : Finset V := (Finset.univ.erase v₀).erase v₁
      have hv₁_in : v₁ ∈ Finset.univ.erase v₀ := Finset.mem_erase.2 ⟨hv₁ne, Finset.mem_univ _⟩
      have hsum_split : ∑ v : V, (H.w v * ρ.evalMid v - H.w v * (1 / 2 : ℝ)) =
          (H.w v₀ * ρ.evalMid v₀ - H.w v₀ * (1 / 2 : ℝ)) +
          (H.w v₁ * ρ.evalMid v₁ - H.w v₁ * (1 / 2 : ℝ)) +
          ∑ v ∈ rest, (H.w v * ρ.evalMid v - H.w v * (1 / 2 : ℝ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
          ← Finset.add_sum_erase (Finset.univ.erase v₀) _ hv₁_in, add_assoc]
      rw [hsum_split]
      have hrest : 0 ≤ ∑ v ∈ rest, (H.w v * ρ.evalMid v - H.w v * (1 / 2 : ℝ)) := by
        refine Finset.sum_nonneg fun v hv => ?_
        have hvne0 : v ≠ v₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
        by_cases hvI : v ∈ I
        · simp only [PartialRestriction.evalMid, ρ, hvne0, ↓reduceIte, hvI, greedy,
            decide_eq_true_eq]
          split_ifs with hw <;> linarith
        · simp [PartialRestriction.evalMid, ρ, hvne0, hvI]
      have hv₁_term : |H.w v₁| / 2 ≤ H.w v₁ * ρ.evalMid v₁ - H.w v₁ * (1 / 2 : ℝ) := by
        simp only [PartialRestriction.evalMid, ρ, hv₁ne, ↓reduceIte, hv₁I, greedy,
          decide_eq_true_eq]
        split_ifs with hw
        · rw [abs_of_nonneg hw]; linarith
        · rw [abs_of_neg (not_le.1 hw)]; linarith
      have hv₀_term : -(|H.w v₀| / 2) ≤ H.w v₀ * ρ.evalMid v₀ - H.w v₀ * (1 / 2 : ℝ) := by
        simp only [PartialRestriction.evalMid, ρ, ↓reduceIte]
        cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · linarith [le_abs_self (H.w v₀), neg_abs_le (H.w v₀)]
        · linarith [le_abs_self (H.w v₀), neg_abs_le (H.w v₀)]
      have hmin : |H.w v₀| ≤ |H.w v₁| := hv₀min v₁ hv₁I
      linarith
    rw [Finset.sum_sub_distrib] at hdiff_nonneg
    linarith
  exact hgood.trans hge

/-! ### the definition, the protection lemma, the protection lemma, and the protection lemma -/

/-- the definition (2-face membership): `v ∈ [-1, 1]^V` lies on a 2-face of `[-1, 1]^V` when
all but at most 2 of its coordinates lie in `{-1, 1}`. -/
@[expose] def IsOnTwoFace {V : Type*} [Fintype V] (v : V → ℝ) : Prop :=
  (∀ i : V, -1 ≤ v i ∧ v i ≤ 1) ∧
  (Finset.univ.filter fun i : V => v i ≠ -1 ∧ v i ≠ 1).card ≤ 2

/-- For any two vectors `w₁, w₂ : V → ℝ`, there exists `v ∈ [-1, 1]^V` orthogonal
to both `w₁` and `w₂` that lies on a 2-face of `[-1, 1]^V`. -/
theorem exists_point_on_twoFace_mem_halfspace {V : Type*} [Fintype V] (w₁ w₂ : V → ℝ) :
    ∃ v : V → ℝ, IsOnTwoFace v ∧
      (∑ i : V, w₁ i * v i = 0) ∧ (∑ i : V, w₂ i * v i = 0) := by
  classical
  -- Prove by strong induction on `k = freeCount v` starting from `v = 0`.
  suffices hstep : ∀ (k : ℕ) (v : V → ℝ),
      (∀ i, -1 ≤ v i ∧ v i ≤ 1) →
      (∑ i : V, w₁ i * v i = 0) →
      (∑ i : V, w₂ i * v i = 0) →
      (Finset.univ.filter fun i : V => v i ≠ -1 ∧ v i ≠ 1).card ≤ k →
      ∃ v' : V → ℝ, IsOnTwoFace v' ∧
        (∑ i : V, w₁ i * v' i = 0) ∧ (∑ i : V, w₂ i * v' i = 0) by
    exact hstep (Fintype.card V) 0 (fun _ => by norm_num) (by simp) (by simp)
      (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro v hv hw₁ hw₂ hcard
    exact ⟨v, ⟨hv, by omega⟩, hw₁, hw₂⟩
  | succ k ih =>
    intro v hv hw₁ hw₂ hcard
    set F : Finset V := Finset.univ.filter fun i : V => v i ≠ -1 ∧ v i ≠ 1
    by_cases hF2 : F.card ≤ 2
    · exact ⟨v, ⟨hv, hF2⟩, hw₁, hw₂⟩
    · -- `F.card ≥ 3`: find nonzero `u` supported on `F` orthogonal to `w₁` and `w₂`.
      let L : (F → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun u r =>
            match r with
            | ⟨0, _⟩ => ∑ i : F, w₁ i.1 * u i
            | ⟨1, _⟩ => ∑ i : F, w₂ i.1 * u i
          map_add' := fun u₁ u₂ => by
            funext r; fin_cases r <;> simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a u => by
            funext r
            fin_cases r <;>
              (simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum];
               refine Finset.sum_congr rfl fun i _ => by ring) }
      have hnotinj : ¬ Function.Injective L := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hle
        omega
      have hex_ker : ∃ u₀ : F → ℝ, u₀ ≠ 0 ∧ L u₀ = 0 := by
        by_contra! hall
        apply hnotinj
        rw [injective_iff_map_eq_zero]
        intro u₀ hu₀
        by_contra hne
        exact hall u₀ hne hu₀
      obtain ⟨u₀, hu₀ne, hLu₀⟩ := hex_ker
      let u : V → ℝ := fun i => if h : i ∈ F then u₀ ⟨i, h⟩ else 0
      have hu_w₁ : ∑ i : V, w₁ i * u i = 0 := by
        have h0 := congrFun hLu₀ 0
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
        rw [← h0]
        calc ∑ i : V, w₁ i * u i
            = ∑ i ∈ F, w₁ i * u i := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [u, hi]
          _ = ∑ i : F, w₁ i.1 * u₀ i := by
                rw [← Finset.sum_coe_sort F]
                refine Finset.sum_congr rfl fun i _ => by simp [u, i.2]
      have hu_w₂ : ∑ i : V, w₂ i * u i = 0 := by
        have h1 := congrFun hLu₀ 1
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
        rw [← h1]
        calc ∑ i : V, w₂ i * u i
            = ∑ i ∈ F, w₂ i * u i := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [u, hi]
          _ = ∑ i : F, w₂ i.1 * u₀ i := by
                rw [← Finset.sum_coe_sort F]
                refine Finset.sum_congr rfl fun i _ => by simp [u, i.2]
      let S : Finset V := F.filter fun i => u i ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hu₀ne
        exact ⟨i.1, Finset.mem_filter.2 ⟨i.2, by simpa [u, i.2] using hi⟩⟩
      let stepTime : V → ℝ := fun i => if 0 < u i then (1 - v i) / u i else (-1 - v i) / u i
      have hstep_pos : ∀ i ∈ S, 0 < stepTime i := by
        intro i hi
        have hiF : i ∈ F := (Finset.mem_filter.1 hi).1
        have hune : u i ≠ 0 := (Finset.mem_filter.1 hi).2
        have hvne := (Finset.mem_filter.1 hiF).2
        have hvb := hv i
        unfold stepTime
        split_ifs with hpos
        · exact div_pos (by exact lt_of_le_of_ne (by linarith) (fun h => hvne.2 (by linarith))) hpos
        · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hune
          exact div_pos_of_neg_of_neg
            (by exact lt_of_le_of_ne (by linarith) (fun h => hvne.1 (by linarith))) hneg
      obtain ⟨i₀, hi₀S, hi₀min⟩ := Finset.exists_min_image S stepTime hSne
      set α : ℝ := stepTime i₀
      have hαpos : 0 < α := hstep_pos i₀ hi₀S
      let v' : V → ℝ := fun i => v i + α * u i
      have hv' : ∀ i, -1 ≤ v' i ∧ v' i ≤ 1 := by
        intro i
        by_cases hiS : i ∈ S
        · have hle : α ≤ stepTime i := hi₀min i hiS
          have hune : u i ≠ 0 := (Finset.mem_filter.1 hiS).2
          have hvb := hv i
          unfold stepTime at hle
          simp only [v']
          split_ifs at hle with hpos
          · have h1 : α * u i ≤ 1 - v i := (le_div_iff₀ hpos).1 hle
            constructor <;> nlinarith
          · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hune
            have h1 : -1 - v i ≤ α * u i := (le_div_iff_of_neg hneg).1 hle
            constructor <;> nlinarith
        · have hu0 : u i = 0 := by
            by_cases hiF : i ∈ F
            · by_contra hne; exact hiS (Finset.mem_filter.2 ⟨hiF, hne⟩)
            · simp [u, hiF]
          simp [v', hu0, hv i]
      have hv'w₁ : ∑ i : V, w₁ i * v' i = 0 := by
        calc ∑ i : V, w₁ i * (v i + α * u i)
            = (∑ i : V, w₁ i * v i) + α * ∑ i : V, w₁ i * u i := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hw₁, hu_w₁]; ring
      have hv'w₂ : ∑ i : V, w₂ i * v' i = 0 := by
        calc ∑ i : V, w₂ i * (v i + α * u i)
            = (∑ i : V, w₂ i * v i) + α * ∑ i : V, w₂ i * u i := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hw₂, hu_w₂]; ring
      -- `F' ⊆ F.erase i₀`, so `F'.card < F.card ≤ k + 1`, hence `F'.card ≤ k`!
      set F' : Finset V := Finset.univ.filter fun i : V => v' i ≠ -1 ∧ v' i ≠ 1
      have hF'sub : F' ⊆ F.erase i₀ := by
        intro i hi
        have hv'ne := (Finset.mem_filter.1 hi).2
        have hi_ne_i₀ : i ≠ i₀ := by
          intro hi_eq
          rw [hi_eq] at hv'ne
          have hune : u i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
          have hval : v' i₀ = 1 ∨ v' i₀ = -1 := by
            simp only [v', α, stepTime]
            split_ifs
            · left; field_simp [hune]; ring
            · right; field_simp [hune]; ring
          rcases hval with h1 | h2
          · exact hv'ne.2 h1
          · exact hv'ne.1 h2
        have hiF : i ∈ F := by
          by_contra hnotF
          have hu0 : u i = 0 := by simp [u, hnotF]
          have hv'eq : v' i = v i := by simp [v', hu0]
          rw [hv'eq] at hv'ne
          exact hnotF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv'ne⟩)
        exact Finset.mem_erase.2 ⟨hi_ne_i₀, hiF⟩
      have hF'card : F'.card ≤ k := by
        have h1 := Finset.card_le_card hF'sub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hi₀S).1] at h1
        omega
      exact ih v' hv' hv'w₁ hv'w₂ hF'card

/-- **the protection lemma**: Let `H, H₁, H₂` be halfspaces in `ℝ^V` such that `0 ∈ H` and
`H ∩ {-1, 1}^V ⊆ H₁ ∪ H₂`. Then one of `H₁` or `H₂` contains a point `y ∈ {-1, 0, 1}^V` with at
most two nonzero coordinates. -/
theorem exists_fix_good_of_twoFace {V : Type*} [Fintype V] {H H₁ H₂ : Halfspace V}
    (h0 : H.mem 0)
    (hcov : ∀ x : V → ℝ, (∀ i, x i = -1 ∨ x i = 1) → H.mem x → H₁.mem x ∨ H₂.mem x) :
    ∃ y : V → ℝ, (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧
      (Finset.univ.filter fun i : V => y i ≠ 0).card ≤ 2 ∧
      (H₁.mem y ∨ H₂.mem y) := by
  classical
  -- Helper: given a single halfspace `K`, a vector `v ∈ [-1, 1]^V` orthogonal to `K.w` on a
  -- 2-face, and a corner `a ∈ {-1, 1}^V` in the same quadrant of the 2-face with `K.mem a`,
  -- produce `y ∈ {-1, 0, 1}^V` with `≤ 2` nonzero coords and `K.mem y`.
  have hbuild_y : ∀ (K : Halfspace V) (a v : V → ℝ),
      (∀ i, a i = -1 ∨ a i = 1) →
      (∀ i, |a i - v i| ≤ 1) →
      (Finset.univ.filter fun i : V => a i - v i ≠ 0).card ≤ 2 →
      (∑ i : V, K.w i * v i = 0) →
      K.mem a →
      ∃ y : V → ℝ, (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧
        (Finset.univ.filter fun i : V => y i ≠ 0).card ≤ 2 ∧ K.mem y := by
    intro K a v ha hquad hsupp horth hKa
    let d : V → ℝ := fun i => a i - v i
    have hKd : ∑ i : V, K.w i * d i = ∑ i : V, K.w i * a i := by
      calc ∑ i : V, K.w i * (a i - v i)
          = (∑ i : V, K.w i * a i) - ∑ i : V, K.w i * v i := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : V, K.w i * a i := by rw [horth, sub_zero]
    by_cases hnonpos : ∑ i : V, K.w i * d i ≤ 0
    · -- Case (i): `y = 0` lies in `K`!
      refine ⟨0, fun _ => Or.inr (Or.inl rfl), by simp, ?_⟩
      unfold Halfspace.mem at hKa ⊢
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      linarith
    · -- Case (ii): `∑ K.w d > 0`, scale by `α = 1 / max |d i| ≥ 1` and round remaining coord!
      push Not at hnonpos
      set S : Finset V := Finset.univ.filter fun i : V => d i ≠ 0
      have hSne : S.Nonempty := by
        by_contra hsemp
        rw [Finset.not_nonempty_iff_eq_empty] at hsemp
        have hd0 : ∀ i, d i = 0 := fun i => by
          by_contra hne; have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
          rw [hsemp] at this; exact Finset.notMem_empty _ this
        have : ∑ i : V, K.w i * d i = 0 := Finset.sum_eq_zero fun i _ => by simp [hd0 i]
        linarith
      obtain ⟨i₁, hi₁S, hi₁max⟩ := Finset.exists_max_image S (fun i => |d i|) hSne
      set M : ℝ := |d i₁|
      have hMpos : 0 < M := abs_pos.2 (Finset.mem_filter.1 hi₁S).2
      have hMle1 : M ≤ 1 := hquad i₁
      set α : ℝ := 1 / M
      have hαge1 : 1 ≤ α := by
        rw [one_le_div hMpos]; exact hMle1
      let z : V → ℝ := fun i => α * d i
      have hKz : K.mem z := by
        unfold Halfspace.mem at hKa ⊢
        have hsum : ∑ i : V, K.w i * z i = α * ∑ i : V, K.w i * d i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        nlinarith
      have hzi₁ : z i₁ = -1 ∨ z i₁ = 1 := by
        have habs : |z i₁| = 1 := by
          simp only [z, α, abs_mul, abs_of_pos (one_div_pos.2 hMpos)]
          exact one_div_mul_cancel (ne_of_gt hMpos)
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 habs with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      -- Round every `i ∈ S.erase i₁` to `+1` if `0 ≤ K.w i` else `-1`.
      let y : V → ℝ := fun i =>
        if i = i₁ then z i₁
        else if i ∈ S then (if 0 ≤ K.w i then 1 else -1)
        else 0
      have hy_vals : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1 := by
        intro i
        simp only [y]
        split_ifs
        · rcases hzi₁ with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hy_supp : (Finset.univ.filter fun i : V => y i ≠ 0).card ≤ 2 := by
        refine (Finset.card_le_card fun i hi => ?_).trans hsupp
        have hne := (Finset.mem_filter.1 hi).2
        simp only [y] at hne
        split_ifs at hne with h1 h2 _
        · subst h1; exact hi₁S
        · exact h2
        · exact h2
        · exact absurd rfl hne
      have hy_ge : ∑ i : V, K.w i * z i ≤ ∑ i : V, K.w i * y i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h1 : i = i₁
        · subst h1; simp [y]
        · by_cases hiS : i ∈ S
          · have hzi_abs : |z i| ≤ 1 := by
              rw [show |z i| = |d i| / M by
                simp only [z, α, one_div_mul_eq_div, abs_div, abs_of_pos hMpos]]
              exact (div_le_one hMpos).2 (hi₁max i hiS)
            have hzi_b := abs_le.1 hzi_abs
            simp only [y, h1, ↓reduceIte, hiS]
            split_ifs with hw
            · nlinarith
            · nlinarith
          · have hdi0 : d i = 0 := by
              by_contra hne; exact hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
            simp [y, z, h1, hiS, hdi0]
      exact ⟨y, hy_vals, hy_supp, hKz.trans hy_ge⟩
  -- Construct `(a, v)` on a 2-face via `exists_point_on_twoFace_mem_halfspace`.
  obtain ⟨v, ⟨hv_b, hv_f⟩, horth₁, horth₂⟩ := exists_point_on_twoFace_mem_halfspace H₁.w H₂.w
  let F : Finset V := Finset.univ.filter fun i : V => v i ≠ -1 ∧ v i ≠ 1
  let a₀ : V → ℝ := fun i => if i ∈ F then (if 0 ≤ v i then 1 else -1) else v i
  have ha₀ : ∀ i, a₀ i = -1 ∨ a₀ i = 1 := by
    intro i
    simp only [a₀]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · by_contra hnot
      push Not at hnot
      exact (by assumption : i ∉ F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
  have hquad₀ : ∀ i, |a₀ i - v i| ≤ 1 := by
    intro i
    have hvb := hv_b i
    simp only [a₀]
    split_ifs with hF hpos
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · simp
  have hsupp₀ : (Finset.univ.filter fun i : V => a₀ i - v i ≠ 0).card ≤ 2 := by
    refine (Finset.card_le_card fun i hi => ?_).trans hv_f
    have hne := (Finset.mem_filter.1 hi).2
    by_contra hnotF
    change i ∉ F at hnotF
    simp [a₀, hnotF] at hne
  -- Since `0 ∈ H`, either `a₀ ∈ H` or `-a₀ ∈ H`!
  have hmem_or : H.mem a₀ ∨ H.mem (-a₀) := by
    unfold Halfspace.mem at h0 ⊢
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at h0 ⊢
    rcases le_or_gt 0 (∑ i : V, H.w i * a₀ i) with h | h
    · left; linarith
    · right; linarith
  rcases hmem_or with hHa | hHna
  · rcases hcov a₀ ha₀ hHa with h1 | h2
    · obtain ⟨y, hy1, hy2, hy3⟩ := hbuild_y H₁ a₀ v ha₀ hquad₀ hsupp₀ horth₁ h1
      exact ⟨y, hy1, hy2, Or.inl hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := hbuild_y H₂ a₀ v ha₀ hquad₀ hsupp₀ horth₂ h2
      exact ⟨y, hy1, hy2, Or.inr hy3⟩
  · have hna : ∀ i, (-a₀) i = -1 ∨ (-a₀) i = 1 := fun i => by
      rcases ha₀ i with h | h <;> simp [h]
    have hquadn : ∀ i, |(-a₀) i - (-v) i| ≤ 1 := fun i => by
      have : (-a₀) i - (-v) i = -(a₀ i - v i) := by simp; ring
      rw [this, abs_neg]; exact hquad₀ i
    have hsuppn : (Finset.univ.filter fun i : V => (-a₀) i - (-v) i ≠ 0).card ≤ 2 := by
      have heq : (Finset.univ.filter fun i : V => (-a₀) i - (-v) i ≠ 0) =
          (Finset.univ.filter fun i : V => a₀ i - v i ≠ 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
        constructor <;> intro h heq <;> apply h <;> linarith
      rw [heq]; exact hsupp₀
    have horthn₁ : ∑ i : V, H₁.w i * (-v) i = 0 := by simp [horth₁]
    have horthn₂ : ∑ i : V, H₂.w i * (-v) i = 0 := by simp [horth₂]
    rcases hcov (-a₀) hna hHna with h1 | h2
    · obtain ⟨y, hy1, hy2, hy3⟩ := hbuild_y H₁ (-a₀) (-v) hna hquadn hsuppn horthn₁ h1
      exact ⟨y, hy1, hy2, Or.inl hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := hbuild_y H₂ (-a₀) (-v) hna hquadn hsuppn horthn₂ h2
      exact ⟨y, hy1, hy2, Or.inr hy3⟩

/-- **the protection lemma**: Let `H` be a good halfspace over `V`, and suppose
`H ∩ {0, 1}^V ⊆ H₁ ∪ H₂` for halfspaces `H₁, H₂`. Then there exists a partial restriction `ρ`
with `|fix ρ| ≤ 2` such that either `H₁ ↾ ρ` is good or `H₂ ↾ ρ` is good. -/
theorem exists_fix_pair_good_of_good {V : Type*} [Fintype V] {H H₁ H₂ : Halfspace V}
    (hgood : H.IsGood)
    (hcov : ∀ σ : V → Bool,
      H.mem (fun v => if σ v then 1 else 0) →
      H₁.mem (fun v => if σ v then 1 else 0) ∨ H₂.mem (fun v => if σ v then 1 else 0)) :
    ∃ ρ : PartialRestriction V, ρ.fix.card ≤ 2 ∧
      ((H₁.restrict ρ).IsGood ∨ (H₂.restrict ρ).IsGood) := by
  classical
  -- Transform each halfspace `K` under `x_i = (1 - z_i) / 2`
  -- (`z_i ∈ {-1, 0, 1} ↔ x_i ∈ {1, 1/2, 0}`):
  -- `∑ w_i * ((1 - z_i) / 2) ≥ c ↔ ∑ (-w_i / 2) * z_i ≥ c - ∑ w_i / 2`.
  let toPM (K : Halfspace V) : Halfspace V :=
    ⟨fun i => -K.w i / 2, K.c - ∑ i : V, K.w i / 2⟩
  have htoPM : ∀ (K : Halfspace V) (z : V → ℝ),
      (toPM K).mem z ↔ K.mem (fun i => (1 - z i) / 2) := by
    intro K z
    unfold Halfspace.mem toPM
    dsimp only
    have hsum : ∑ i : V, (-K.w i / 2) * z i + ∑ i : V, K.w i / 2 =
        ∑ i : V, K.w i * ((1 - z i) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    constructor <;> intro h <;> linarith
  have h0 : (toPM H).mem 0 := by
    rw [htoPM]
    simpa [Halfspace.IsGood] using hgood
  have hcov' : ∀ z : V → ℝ, (∀ i, z i = -1 ∨ z i = 1) → (toPM H).mem z →
      (toPM H₁).mem z ∨ (toPM H₂).mem z := by
    intro z hz hHz
    let σ : V → Bool := fun i => decide (z i = -1)
    have hzeq : (fun i => (1 - z i) / 2) = fun i => if σ i then (1 : ℝ) else 0 := by
      funext i
      rcases hz i with h1 | h2
      · simp [σ, h1]
      · simp [σ, h2]; norm_num
    rw [htoPM, hzeq] at hHz
    rw [htoPM, htoPM, hzeq]
    exact hcov σ hHz
  obtain ⟨y, hy_vals, hy_supp, hy_mem⟩ := exists_fix_good_of_twoFace h0 hcov'
  let ρ : PartialRestriction V := fun i =>
    if y i = -1 then some true else if y i = 1 then some false else none
  have hfix : ρ.fix.card ≤ 2 := by
    refine (Finset.card_le_card fun i hi => ?_).trans hy_supp
    have hs := (PartialRestriction.mem_fix.1 hi)
    simp only [ρ] at hs
    split_ifs at hs with h1 h2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
    · simp at hs
  have hevalMid : (fun i => (1 - y i) / 2) = ρ.evalMid := by
    funext i
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    rcases hy_vals i with h1 | h2 | h3
    · simp [PartialRestriction.evalMid, ρ, h1]
    · simp [PartialRestriction.evalMid, ρ, h2]
    · simp [PartialRestriction.evalMid, ρ, h3, hne]
  refine ⟨ρ, hfix, ?_⟩
  rw [Halfspace.isGood_restrict_iff, Halfspace.isGood_restrict_iff]
  rcases hy_mem with h1 | h2
  · left; rw [htoPM, hevalMid] at h1; exact h1
  · right; rw [htoPM, hevalMid] at h2; exact h2

end CslibFrontier.Logics.Propositional.SemanticCuttingPlanes
