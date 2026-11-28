module
-- upstream: candidate

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Linear and Affine Subspace Counting over Finite Fields

Canonical carriers and exact counting identities for finite-dimensional linear subspaces
(`LinSubspace F V k`) and nonempty affine subspaces (`AffSubspace F V k`) over a finite field `F`:

- `$q$-integers` `qNum q m` and ordered linearly independent frame counts `linFrameCount q n k`.
- Containment-preserving quotient equivalences (`linAboveEquivQuot`) and affine-to-linear
  equivalences for subspaces passing through a fixed point (`affThroughEquivLin`).
- Exact cardinality identities (`card_linSubspace_mul_linFrameCount`, `card_affSubspace`) and
  incidence-degree counting formulas.

## Main definitions

- `CslibFrontier.Combinatorics.Grassmann.LinSubspace`
- `CslibFrontier.Combinatorics.Grassmann.AffSubspace`
- `CslibFrontier.Combinatorics.Grassmann.linFrameCount`
- `CslibFrontier.Combinatorics.Grassmann.qNum`

## Main results

- `CslibFrontier.Combinatorics.Grassmann.card_linSubspace_mul_linFrameCount`
- `CslibFrontier.Combinatorics.Grassmann.linAboveEquivQuot`
- `CslibFrontier.Combinatorics.Grassmann.affThroughEquivLin`
- `CslibFrontier.Combinatorics.Grassmann.card_affSubspace`
-/

public section

namespace CslibFrontier.Combinatorics.Grassmann

open Finset Module

/-! ### 1. $q$-Integers and Frame Counts -/

/-- The $q$-integer $[m]_q = \sum_{i < m} q^i$. -/
def qNum (q m : ℕ) : ℕ := ∑ i ∈ range m, q ^ i

/-- The number of ordered linearly independent $k$-tuples in an $n$-dimensional space over a
$q$-element field: $\prod_{i=0}^{k-1} (q^n - q^i)$. -/
def linFrameCount (q n k : ℕ) : ℕ := ∏ i ∈ range k, (q ^ n - q ^ i)

@[simp]
theorem qNum_zero (q : ℕ) : qNum q 0 = 0 := by
  simp [qNum]

@[simp]
theorem qNum_one (q : ℕ) : qNum q 1 = 1 := by
  simp [qNum]

theorem qNum_succ (q m : ℕ) : qNum q (m + 1) = qNum q m + q ^ m := by
  simp [qNum, Finset.sum_range_succ]

theorem qNum_succ' (q m : ℕ) : qNum q (m + 1) = 1 + q * qNum q m := by
  induction m with
  | zero => simp [qNum]
  | succ m ih =>
    calc
      qNum q (m + 1 + 1) = qNum q (m + 1) + q ^ (m + 1) := qNum_succ q (m + 1)
      _ = (1 + q * qNum q m) + q ^ (m + 1) := by rw [ih]
      _ = 1 + q * (qNum q m + q ^ m) := by ring
      _ = 1 + q * qNum q (m + 1) := by rw [qNum_succ]

theorem qNum_two (q : ℕ) : qNum q 2 = 1 + q := by
  simp [qNum, Finset.sum_range_succ]

theorem qNum_three (q : ℕ) : qNum q 3 = 1 + q + q ^ 2 := by
  simp [qNum, Finset.sum_range_succ]

theorem qNum_mul_sub_one (q m : ℕ) (hq : 1 ≤ q) : qNum q m * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp [qNum]
  | succ m ih =>
    rw [qNum_succ, add_mul, ih]
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    zify [hq, h1, Nat.one_le_pow (m + 1) q hq]
    ring

theorem qNum_pos {q m : ℕ} (hm : 1 ≤ m) : 0 < qNum q m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [qNum_succ']
    omega

theorem pow_pred_le_qNum {q m : ℕ} (hm : 1 ≤ m) : q ^ (m - 1) ≤ qNum q m := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, qNum_succ]
    omega

theorem qNum_le_pow_of_two_le {q m : ℕ} (hq : 2 ≤ q) : qNum q m ≤ q ^ m := by
  have h := qNum_mul_sub_one q m (by omega)
  have h1 : 1 ≤ q - 1 := by omega
  calc
    qNum q m ≤ qNum q m * (q - 1) := Nat.le_mul_of_pos_right _ h1
    _ = q ^ m - 1 := h
    _ ≤ q ^ m := Nat.sub_le _ _

@[simp]
theorem linFrameCount_zero (q n : ℕ) : linFrameCount q n 0 = 1 := by
  simp [linFrameCount]

theorem linFrameCount_succ (q n k : ℕ) :
    linFrameCount q n (k + 1) = linFrameCount q n k * (q ^ n - q ^ k) := by
  simp [linFrameCount, Finset.prod_range_succ]

theorem linFrameCount_pos {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    0 < linFrameCount q n k := by
  unfold linFrameCount
  refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  have : q ^ i < q ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem linFrameCount_one (q n : ℕ) : linFrameCount q n 1 = q ^ n - 1 := by
  simp [linFrameCount]

/-! ### 2. Linear Subspaces of Fixed Dimension -/

/-- A `k`-dimensional linear subspace of a vector space `V` over `F`. -/
@[ext]
structure LinSubspace (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) where
  /-- The underlying submodule. -/
  carrier : Submodule F V
  /-- Dimension equals `k`. -/
  finrank_eq : Module.finrank F carrier = k

/-- Every finite-dimensional vector space over a finite field is finite. -/
private theorem finite_of_finDim (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] : Finite V := by
  have : Fintype F := Fintype.ofFinite F
  exact @Finite.of_fintype V (Module.fintypeOfFintype (Module.finBasis F V))

/-- `LinSubspace F V k` is finite whenever `F` is finite and `V` is finite-dimensional. -/
instance instFiniteLinSubspace {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) : Finite (LinSubspace F V k) := by
  have : Finite V := finite_of_finDim F V
  exact Finite.of_injective (fun W : LinSubspace F V k ↦ (W.carrier : Set V))
    (fun W₁ W₂ h ↦ LinSubspace.ext (SetLike.coe_injective h))

/-- Canonical `Fintype` instance on `LinSubspace F V k`. -/
noncomputable instance instFintypeLinSubspace {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    Fintype (LinSubspace F V k) :=
  Fintype.ofFinite _

section LinearSubspaceEquivs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A `LinearEquiv` induces a bijection on `k`-dimensional linear subspaces. -/
def linSubspaceCongr {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (k : ℕ) : LinSubspace F V k ≃ LinSubspace F V' k where
  toFun W := ⟨W.carrier.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, W.finrank_eq]⟩
  invFun W := ⟨W.carrier.map e.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, W.finrank_eq]⟩
  left_inv W := LinSubspace.ext <| by ext x; simp
  right_inv W := LinSubspace.ext <| by ext x; simp

/-- Containment-preserving bijection between `k`-dimensional linear subspaces contained in a
fixed submodule `W` and `LinSubspace F W k`. -/
def linBelowEquiv (W : Submodule F V) (k : ℕ) :
    {U : LinSubspace F V k // U.carrier ≤ W} ≃ LinSubspace F W k where
  toFun U := ⟨U.1.carrier.comap W.subtype, by
    rw [(Submodule.comapSubtypeEquivOfLe U.2).finrank_eq, U.1.finrank_eq]⟩
  invFun U := ⟨⟨U.carrier.map W.subtype, by
    rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype U.carrier).symm.finrank_eq,
      U.finrank_eq]⟩,
    Submodule.map_subtype_le W U.carrier⟩
  left_inv U := Subtype.ext <| LinSubspace.ext <| by
    change (U.1.carrier.comap W.subtype).map W.subtype = U.1.carrier
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr U.2]
  right_inv U := LinSubspace.ext <| by
    change (U.carrier.map W.subtype).comap W.subtype = U.carrier
    rw [Submodule.comap_map_eq_of_injective W.injective_subtype]

/-- Containment-preserving bijection between `k`-dimensional linear subspaces containing an
`r`-dimensional subspace `U` and `(k - r)`-dimensional linear subspaces of `V ⧸ U`. -/
def linAboveEquivQuot {r k : ℕ} (hrk : r ≤ k) (U : LinSubspace F V r) :
    {W : LinSubspace F V k // U.carrier ≤ W.carrier} ≃
      LinSubspace F (V ⧸ U.carrier) (k - r) where
  toFun W := ⟨W.1.carrier.map U.carrier.mkQ, by
    have h1 := Submodule.finrank_quotient_add_finrank (U.carrier.comap W.1.carrier.subtype)
    have h2 : Module.finrank F (U.carrier.comap W.1.carrier.subtype) = r := by
      rw [(Submodule.comapSubtypeEquivOfLe W.2).finrank_eq, U.finrank_eq]
    have h3 : Module.finrank F (W.1.carrier.map U.carrier.mkQ) =
        Module.finrank F (W.1.carrier ⧸ U.carrier.comap W.1.carrier.subtype) := by
      let e := Submodule.quotEquivOfEq (U.carrier.comap W.1.carrier.subtype)
        (LinearMap.ker (U.carrier.mkQ.comp W.1.carrier.subtype)) (by
          ext x
          simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
      have hrange : LinearMap.range (U.carrier.mkQ.comp W.1.carrier.subtype) =
          W.1.carrier.map U.carrier.mkQ := by
        ext y; simp [Submodule.mem_map]
      have hiso := (LinearMap.quotKerEquivRange (U.carrier.mkQ.comp W.1.carrier.subtype)).trans
        (LinearEquiv.ofEq _ _ hrange)
      exact (e.trans hiso).symm.finrank_eq
    rw [h3]; rw [W.1.finrank_eq, h2] at h1; omega⟩
  invFun Q := ⟨⟨Q.carrier.comap U.carrier.mkQ, by
    have hle : U.carrier ≤ Q.carrier.comap U.carrier.mkQ := by
      intro x hx
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact Q.carrier.zero_mem
    have hmap : (Q.carrier.comap U.carrier.mkQ).map U.carrier.mkQ = Q.carrier :=
      Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
    have h1 := Submodule.finrank_quotient_add_finrank
      (U.carrier.comap (Q.carrier.comap U.carrier.mkQ).subtype)
    have h2 : Module.finrank F (U.carrier.comap (Q.carrier.comap U.carrier.mkQ).subtype) = r := by
      rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, U.finrank_eq]
    have h3 : Module.finrank F ((Q.carrier.comap U.carrier.mkQ).map U.carrier.mkQ) =
        Module.finrank F ((Q.carrier.comap U.carrier.mkQ) ⧸
          U.carrier.comap (Q.carrier.comap U.carrier.mkQ).subtype) := by
      let e := Submodule.quotEquivOfEq (U.carrier.comap (Q.carrier.comap U.carrier.mkQ).subtype)
        (LinearMap.ker (U.carrier.mkQ.comp (Q.carrier.comap U.carrier.mkQ).subtype)) (by
          ext x
          simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
      have hrange : LinearMap.range (U.carrier.mkQ.comp (Q.carrier.comap U.carrier.mkQ).subtype) =
          (Q.carrier.comap U.carrier.mkQ).map U.carrier.mkQ := by
        ext y; simp [Submodule.mem_map]
      have hiso := (LinearMap.quotKerEquivRange
          (U.carrier.mkQ.comp (Q.carrier.comap U.carrier.mkQ).subtype)).trans
        (LinearEquiv.ofEq _ _ hrange)
      exact (e.trans hiso).symm.finrank_eq
    rw [hmap, Q.finrank_eq] at h3
    rw [← h3, h2] at h1
    omega⟩, by
    intro x hx
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Q.carrier.zero_mem⟩
  left_inv W := Subtype.ext <| LinSubspace.ext <| by
    change (W.1.carrier.map U.carrier.mkQ).comap U.carrier.mkQ = W.1.carrier
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr W.2]
  right_inv Q := LinSubspace.ext <| by
    change (Q.carrier.comap U.carrier.mkQ).map U.carrier.mkQ = Q.carrier
    exact Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)

/-- The `linAboveEquivQuot` map preserves intersections and shifts `finrank` by `-r`. -/
theorem finrank_inf_linAboveEquivQuot {r k : ℕ} (hrk : r ≤ k) (U : LinSubspace F V r)
    (W₁ W₂ : {W : LinSubspace F V k // U.carrier ≤ W.carrier}) :
    Module.finrank F ↥((linAboveEquivQuot hrk U W₁).carrier ⊓
        (linAboveEquivQuot hrk U W₂).carrier) + r =
      Module.finrank F ↥(W₁.1.carrier ⊓ W₂.1.carrier) := by
  have hmap_inf : (W₁.1.carrier ⊓ W₂.1.carrier).map U.carrier.mkQ =
      W₁.1.carrier.map U.carrier.mkQ ⊓ W₂.1.carrier.map U.carrier.mkQ := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxeq⟩⟩
      have hsub : x₂ - x₁ ∈ U.carrier := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hxeq
      have hx₁_in_W₂ : x₁ ∈ W₂.1.carrier := by
        have h := W₂.1.carrier.sub_mem hx₂ (W₂.2 hsub)
        simpa using h
      exact ⟨x₁, ⟨hx₁, hx₁_in_W₂⟩, rfl⟩
  change Module.finrank F ↥(W₁.1.carrier.map U.carrier.mkQ ⊓
      W₂.1.carrier.map U.carrier.mkQ) + r =
    Module.finrank F ↥(W₁.1.carrier ⊓ W₂.1.carrier)
  rw [← hmap_inf]
  have hle : U.carrier ≤ W₁.1.carrier ⊓ W₂.1.carrier := le_inf W₁.2 W₂.2
  have h1 := Submodule.finrank_quotient_add_finrank
    (U.carrier.comap (W₁.1.carrier ⊓ W₂.1.carrier).subtype)
  have h2 : Module.finrank F (U.carrier.comap (W₁.1.carrier ⊓ W₂.1.carrier).subtype) = r := by
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, U.finrank_eq]
  have h3 : Module.finrank F ((W₁.1.carrier ⊓ W₂.1.carrier).map U.carrier.mkQ) =
      Module.finrank F (↥(W₁.1.carrier ⊓ W₂.1.carrier) ⧸
        U.carrier.comap (W₁.1.carrier ⊓ W₂.1.carrier).subtype) := by
    let e := Submodule.quotEquivOfEq (U.carrier.comap (W₁.1.carrier ⊓ W₂.1.carrier).subtype)
      (LinearMap.ker (U.carrier.mkQ.comp (W₁.1.carrier ⊓ W₂.1.carrier).subtype)) (by
        ext x
        simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
    have hrange : LinearMap.range (U.carrier.mkQ.comp (W₁.1.carrier ⊓ W₂.1.carrier).subtype) =
        (W₁.1.carrier ⊓ W₂.1.carrier).map U.carrier.mkQ := by
      ext y; simp [Submodule.mem_map]
    have hiso := (LinearMap.quotKerEquivRange
        (U.carrier.mkQ.comp (W₁.1.carrier ⊓ W₂.1.carrier).subtype)).trans
      (LinearEquiv.ofEq _ _ hrange)
    exact (e.trans hiso).symm.finrank_eq
  omega

end LinearSubspaceEquivs

section LinearSubspaceCounts

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Any two finite-dimensional `F`-vector spaces of the same `finrank` have the same number of
`k`-dimensional linear subspaces. -/
theorem card_linSubspace_eq_of_finrank_eq [Finite F] {V' : Type*} [AddCommGroup V'] [Module F V']
    [FiniteDimensional F V'] (h : Module.finrank F V = Module.finrank F V') (k : ℕ) :
    Fintype.card (LinSubspace F V k) = Fintype.card (LinSubspace F V' k) :=
  Fintype.card_congr (linSubspaceCongr (LinearEquiv.ofFinrankEq V V' h) k)

omit [FiniteDimensional F V] in
/-- Linear independence of `Fin.snoc u w` in terms of `u` and `w ∉ span (range u)`. -/
private lemma linearIndependent_snoc_iff {k : ℕ} (u : Fin k → V) (w : V) :
    LinearIndependent F (Fin.snoc u w) ↔
      LinearIndependent F u ∧ w ∉ Submodule.span F (Set.range u) := by
  constructor
  · intro h
    refine ⟨by simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective k),
      fun hw ↦ ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    have h0 := Fintype.linearIndependent_iff.mp h (Fin.snoc c (-1)) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul, hc, add_neg_cancel])
    have hlast := h0 (Fin.last k)
    simp only [Fin.snoc_last, neg_eq_zero, one_ne_zero] at hlast
  · rintro ⟨hu, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      apply hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun j ↦ -(c (Fin.last k))⁻¹ * c j.castSucc, ?_⟩
      have h1 : c (Fin.last k) • w = -(∑ j : Fin k, c j.castSucc • u j) :=
        eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
      rw [h2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by
        dsimp only
        rw [neg_mul, neg_smul]
    rw [hlast, zero_smul, add_zero] at hc
    have hcast := Fintype.linearIndependent_iff.mp hu (c ∘ Fin.castSucc) hc
    intro i
    refine Fin.lastCases hlast (fun j ↦ hcast j) i

/-- The number of ordered linearly independent `k`-tuples in `V` equals
`linFrameCount (Fintype.card F) (Module.finrank F V) k`. -/
private theorem natCard_linearIndependent_fin [Fintype F] (k : ℕ) :
    Nat.card {v : Fin k → V // LinearIndependent F v} =
      linFrameCount (Fintype.card F) (Module.finrank F V) k := by
  classical
  have : Finite V := finite_of_finDim F V
  let _ : Fintype V := Fintype.ofFinite V
  induction k with
  | zero =>
    rw [linFrameCount_zero, Nat.card_eq_fintype_card]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, linearIndependent_empty_type⟩, fun ⟨v, _⟩ ↦ ?_⟩
    exact Subtype.ext (funext fun i ↦ i.elim0)
  | succ k ih =>
    rw [linFrameCount_succ, ← ih]
    let e : {v : Fin (k + 1) → V // LinearIndependent F v} ≃
        Σ (u : {u : Fin k → V // LinearIndependent F u}),
          {w : V // w ∉ Submodule.span F (Set.range u.1)} :=
      { toFun := fun v ↦
          ⟨⟨v.1 ∘ Fin.castSucc, v.2.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
            ⟨v.1 (Fin.last k), ((linearIndependent_snoc_iff (v.1 ∘ Fin.castSucc)
              (v.1 (Fin.last k))).mp (by
                convert v.2 using 1
                ext i
                refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)).2⟩⟩
        invFun := fun ⟨u, w⟩ ↦
          ⟨Fin.snoc u.1 w.1, (linearIndependent_snoc_iff u.1 w.1).mpr ⟨u.2, w.2⟩⟩
        left_inv := fun v ↦ Subtype.ext <| by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ by
          refine Sigma.ext (Subtype.ext (funext fun j ↦ by simp)) ?_
          refine (Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr (by simp)
          dsimp only
          have hcomp : Fin.snoc u w ∘ Fin.castSucc = u := funext fun j ↦ by simp
          rw [hcomp] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ u : {u : Fin k → V // LinearIndependent F u},
        Fintype.card {w : V // w ∉ Submodule.span F (Set.range u.1)} =
          Fintype.card F ^ Module.finrank F V - Fintype.card F ^ k := by
      intro u
      have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
        simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := V)
      have hspanDim : Module.finrank F (Submodule.span F (Set.range u.1)) = k := by
        rw [finrank_span_eq_card u.2, Fintype.card_fin]
      have hcardS : Fintype.card (Submodule.span F (Set.range u.1)) = Fintype.card F ^ k := by
        simpa [Nat.card_eq_fintype_card, hspanDim] using
          Module.natCard_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range u.1))
      have hcompl := Fintype.card_subtype_compl (fun w : V ↦ w ∈ Submodule.span F (Set.range u.1))
      omega
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact counting identity for `k`-dimensional linear subspaces of `V`:
`#(LinSubspace F V k) * linFrameCount q k k = linFrameCount q (finrank F V) k`. -/
theorem card_linSubspace_mul_linFrameCount [Fintype F] (k : ℕ) :
    Fintype.card (LinSubspace F V k) * linFrameCount (Fintype.card F) k k =
      linFrameCount (Fintype.card F) (Module.finrank F V) k := by
  classical
  have : Finite V := finite_of_finDim F V
  let _ : Fintype V := Fintype.ofFinite V
  rw [← natCard_linearIndependent_fin (F := F) (V := V) k]
  let e : {v : Fin k → V // LinearIndependent F v} ≃
      Σ (W : LinSubspace F V k), {u : Fin k → W.carrier // LinearIndependent F u} :=
    { toFun := fun v ↦
        ⟨⟨Submodule.span F (Set.range v.1), by rw [finrank_span_eq_card v.2, Fintype.card_fin]⟩,
          ⟨fun i ↦ ⟨v.1 i, Submodule.subset_span ⟨i, rfl⟩⟩,
            LinearIndependent.of_comp (Submodule.subtype _) v.2⟩⟩
      invFun := fun ⟨W, u⟩ ↦
        ⟨W.carrier.subtype ∘ u.1, u.2.map' W.carrier.subtype W.carrier.ker_subtype⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨W, u⟩ ↦ by
        have hli : LinearIndependent F (W.carrier.subtype ∘ u.1) :=
          u.2.map' W.carrier.subtype W.carrier.ker_subtype
        have hspan : Submodule.span F (Set.range (W.carrier.subtype ∘ u.1)) = W.carrier := by
          have hle : Submodule.span F (Set.range (W.carrier.subtype ∘ u.1)) ≤ W.carrier :=
            Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (u.1 i).2)
          have hdim : Module.finrank F (Submodule.span F (Set.range (W.carrier.subtype ∘ u.1))) =
              Module.finrank F W.carrier := by
            rw [finrank_span_eq_card hli, Fintype.card_fin, W.finrank_eq]
          exact Submodule.eq_of_le_of_finrank_eq hle hdim
        have hWeq : (⟨Submodule.span F (Set.range (W.carrier.subtype ∘ u.1)), by
            rw [finrank_span_eq_card hli, Fintype.card_fin]⟩ : LinSubspace F V k) = W :=
          LinSubspace.ext hspan
        refine Sigma.ext hWeq ?_
        have haux : ∀ (W' : LinSubspace F V k) (hW : W' = W)
            (u' : {v : Fin k → W'.carrier // LinearIndependent F v}),
            (∀ i, (u'.1 i : V) = (u.1 i : V)) → HEq u' u := by
          rintro W' rfl u' hu'
          exact heq_of_eq (Subtype.ext (funext fun i ↦ Subtype.ext (hu' i)))
        exact haux _ hWeq _ fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ W : LinSubspace F V k,
      Fintype.card {u : Fin k → W.carrier // LinearIndependent F u} =
        linFrameCount (Fintype.card F) k k := fun W ↦ by
    have h := natCard_linearIndependent_fin (F := F) (V := W.carrier) k
    rw [W.finrank_eq, Nat.card_eq_fintype_card] at h
    convert h
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact count of `0`-dimensional linear subspaces is `1`. -/
theorem card_linSubspace_zero [Finite F] : Fintype.card (LinSubspace F V 0) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have h := card_linSubspace_mul_linFrameCount (F := F) (V := V) 0
  simpa using h

/-- Exact count of `1`-dimensional linear subspaces is `[finrank F V]_q`. -/
theorem card_linSubspace_one [Fintype F] :
    Fintype.card (LinSubspace F V 1) = qNum (Fintype.card F) (Module.finrank F V) := by
  have h := card_linSubspace_mul_linFrameCount (F := F) (V := V) 1
  simp only [linFrameCount_one, pow_one] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqnum := qNum_mul_sub_one (Fintype.card F) (Module.finrank F V) (by omega)
  have hpos : 0 < Fintype.card F - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans hqnum.symm)

/-- When `k ≤ finrank F V`, there exists at least one `k`-dimensional linear subspace. -/
theorem card_linSubspace_pos [Finite F] {k : ℕ} (hk : k ≤ Module.finrank F V) :
    0 < Fintype.card (LinSubspace F V k) := by
  let _ : Fintype F := Fintype.ofFinite F
  have h := card_linSubspace_mul_linFrameCount (F := F) (V := V) k
  have hpos := linFrameCount_pos (Fintype.one_lt_card (α := F)) hk
  have hprod : 0 < Fintype.card (LinSubspace F V k) * linFrameCount (Fintype.card F) k k :=
    h.symm ▸ hpos
  exact Nat.pos_of_mul_pos_right hprod

/-- Exact number of `k`-subspaces containing a fixed `(k - 1)`-subspace `H` is
`[finrank F V - (k - 1)]_q`. -/
theorem card_linSubspace_above_pred [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (H : LinSubspace F V (k - 1))
    [DecidablePred fun W : LinSubspace F V k ↦ H.carrier ≤ W.carrier] :
    #(Finset.univ.filter fun W : LinSubspace F V k ↦ H.carrier ≤ W.carrier) =
      qNum (Fintype.card F) (Module.finrank F V - (k - 1)) := by
  have hcard : #(Finset.univ.filter fun W : LinSubspace F V k ↦ H.carrier ≤ W.carrier) =
      Fintype.card {W : LinSubspace F V k // H.carrier ≤ W.carrier} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (linAboveEquivQuot (Nat.sub_le k 1) H)]
  have hsub : k - (k - 1) = 1 := by omega
  have hdim : Module.finrank F (V ⧸ H.carrier) = Module.finrank F V - (k - 1) := by
    have h := Submodule.finrank_quotient_add_finrank H.carrier
    rw [H.finrank_eq] at h; omega
  rw [Fintype.card_congr (Equiv.cast (congrArg (LinSubspace F (V ⧸ H.carrier)) hsub)),
    card_linSubspace_one (F := F) (V := V ⧸ H.carrier), hdim]

/-- Exact number of `(k - 1)`-subspaces contained in a fixed `k`-subspace `W` is `[k]_q`. -/
theorem card_linSubspace_below_pred [Fintype F] {k : ℕ} (hk : 1 ≤ k) (W : LinSubspace F V k)
    [DecidablePred fun H : LinSubspace F V (k - 1) ↦ H.carrier ≤ W.carrier] :
    #(Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦ H.carrier ≤ W.carrier) =
      qNum (Fintype.card F) k := by
  have hcard : #(Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦ H.carrier ≤ W.carrier) =
      Fintype.card (LinSubspace F W.carrier (k - 1)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (linBelowEquiv W.carrier (k - 1))
  rw [hcard]
  have hmul := card_linSubspace_mul_linFrameCount (F := F) (V := W.carrier) (k - 1)
  rw [W.finrank_eq] at hmul
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos := linFrameCount_pos (q := Fintype.card F) hq (le_refl (k - 1))
  refine Nat.eq_of_mul_eq_mul_right hpos (hmul.trans ?_)
  have hmul_sub : qNum (Fintype.card F) k * (Fintype.card F - 1) = Fintype.card F ^ k - 1 :=
    qNum_mul_sub_one (Fintype.card F) k (by omega)
  have hframe_eq : linFrameCount (Fintype.card F) k (k - 1) * (Fintype.card F - 1) =
      (Fintype.card F ^ k - 1) * linFrameCount (Fintype.card F) (k - 1) (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, linFrameCount]
      have hshift :
          (∏ i ∈ range m, (Fintype.card F ^ (m + 1) - Fintype.card F ^ i)) *
            (Fintype.card F ^ (m + 1) - Fintype.card F ^ m) =
          (Fintype.card F ^ (m + 1) - 1) *
            ∏ i ∈ range m, (Fintype.card F ^ (m + 1) - Fintype.card F ^ (i + 1)) := by
        have h1 : ∏ i ∈ range (m + 1), (Fintype.card F ^ (m + 1) - Fintype.card F ^ i) =
            (∏ i ∈ range m, (Fintype.card F ^ (m + 1) - Fintype.card F ^ i)) *
              (Fintype.card F ^ (m + 1) - Fintype.card F ^ m) := Finset.prod_range_succ _ m
        have h2 : ∏ i ∈ range (m + 1), (Fintype.card F ^ (m + 1) - Fintype.card F ^ i) =
            (Fintype.card F ^ (m + 1) - Fintype.card F ^ 0) *
              ∏ i ∈ range m, (Fintype.card F ^ (m + 1) - Fintype.card F ^ (i + 1)) := by
          rw [Finset.prod_range_succ', mul_comm]
        rw [← h1, h2, pow_zero]
      have hpow_fac : ∀ i ∈ range m,
          Fintype.card F ^ (m + 1) - Fintype.card F ^ (i + 1) =
            Fintype.card F * (Fintype.card F ^ m - Fintype.card F ^ i) := fun i _ ↦ by
        rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
      have hprod_fac :
          ∏ i ∈ range m, (Fintype.card F ^ (m + 1) - Fintype.card F ^ (i + 1)) =
            Fintype.card F ^ m * ∏ i ∈ range m, (Fintype.card F ^ m - Fintype.card F ^ i) := by
        rw [Finset.prod_congr rfl hpow_fac, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      have hlast : Fintype.card F ^ (m + 1) - Fintype.card F ^ m =
          Fintype.card F ^ m * (Fintype.card F - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
      rw [hlast, hprod_fac] at hshift
      have hqm : 0 < Fintype.card F ^ m := pow_pos (by omega) m
      exact Nat.eq_of_mul_eq_mul_left hqm (by linarith)
  have hsub_pos : 0 < Fintype.card F - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hsub_pos
  calc
    linFrameCount (Fintype.card F) k (k - 1) * (Fintype.card F - 1)
        = (Fintype.card F ^ k - 1) * linFrameCount (Fintype.card F) (k - 1) (k - 1) := hframe_eq
    _ = qNum (Fintype.card F) k * (Fintype.card F - 1) *
          linFrameCount (Fintype.card F) (k - 1) (k - 1) := by rw [hmul_sub]
    _ = qNum (Fintype.card F) k * linFrameCount (Fintype.card F) (k - 1) (k - 1) *
          (Fintype.card F - 1) := by ring

/-- Exact count of `k`-dimensional subspaces in `Fin n → F` times `linFrameCount q k k`. -/
theorem card_linSubspace_fin_mul [Fintype F] (n k : ℕ) :
    Fintype.card (LinSubspace F (Fin n → F) k) * linFrameCount (Fintype.card F) k k =
      linFrameCount (Fintype.card F) n k := by
  simpa [Module.finrank_fin_fun] using
    card_linSubspace_mul_linFrameCount (F := F) (V := Fin n → F) k

/-- Ratio identity: `#Gr(n, k) * (q ^ k - 1) = #Gr(n - 1, k - 1) * (q ^ n - 1)`. -/
theorem card_linSubspace_mul_pow_sub_one [Fintype F] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (LinSubspace F (Fin n → F) k) * (Fintype.card F ^ k - 1) =
      Fintype.card (LinSubspace F (Fin (n - 1) → F) (k - 1)) * (Fintype.card F ^ n - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have h1 := card_linSubspace_fin_mul (F := F) (m + 1) (j + 1)
      have h2 := card_linSubspace_fin_mul (F := F) m j
      have hfac : ∀ a,
          linFrameCount (Fintype.card F) (a + 1) (j + 1) =
            (Fintype.card F ^ (a + 1) - 1) * Fintype.card F ^ j *
              linFrameCount (Fintype.card F) a j := fun a ↦ by
        unfold linFrameCount
        rw [Finset.prod_range_succ', mul_comm, pow_zero]
        have hpow : ∀ i ∈ range j,
            Fintype.card F ^ (a + 1) - Fintype.card F ^ (i + 1) =
              Fintype.card F * (Fintype.card F ^ a - Fintype.card F ^ i) := fun i _ ↦ by
          rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
        rw [Finset.prod_congr rfl hpow, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
        ring
      rw [hfac m, hfac j] at h1
      have hpos : 0 < Fintype.card F ^ j * linFrameCount (Fintype.card F) j j :=
        Nat.mul_pos (pow_pos (by omega) j) (linFrameCount_pos hq (le_refl j))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        Fintype.card (LinSubspace F (Fin (m + 1) → F) (j + 1)) * (Fintype.card F ^ (j + 1) - 1) *
            (Fintype.card F ^ j * linFrameCount (Fintype.card F) j j)
            = Fintype.card (LinSubspace F (Fin (m + 1) → F) (j + 1)) *
                ((Fintype.card F ^ (j + 1) - 1) * Fintype.card F ^ j *
                  linFrameCount (Fintype.card F) j j) := by ring
        _ = (Fintype.card F ^ (m + 1) - 1) * Fintype.card F ^ j *
              linFrameCount (Fintype.card F) m j := h1
        _ = (Fintype.card F ^ (m + 1) - 1) * Fintype.card F ^ j *
              (Fintype.card (LinSubspace F (Fin m → F) j) *
                linFrameCount (Fintype.card F) j j) := by rw [← h2]
        _ = Fintype.card (LinSubspace F (Fin m → F) j) * (Fintype.card F ^ (m + 1) - 1) *
              (Fintype.card F ^ j * linFrameCount (Fintype.card F) j j) := by ring

end LinearSubspaceCounts

/-! ### 3. Affine Subspaces of Fixed Dimension -/

/-- A nonempty `k`-dimensional affine subspace of `V` over `F`. Excluding `⊥` ensures that
`k = 0` corresponds strictly to singleton points. -/
@[ext]
structure AffSubspace (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) where
  /-- The underlying affine subspace. -/
  carrier : AffineSubspace F V
  /-- The subspace is nonempty. -/
  nonempty : (carrier : Set V).Nonempty
  /-- Dimension of its direction equals `k`. -/
  direction_finrank_eq : Module.finrank F carrier.direction = k

/-- `AffSubspace F V k` is finite whenever `F` is finite and `V` is finite-dimensional. -/
instance instFiniteAffSubspace {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) : Finite (AffSubspace F V k) := by
  have : Finite V := finite_of_finDim F V
  exact Finite.of_injective (fun W : AffSubspace F V k ↦ (W.carrier : Set V))
    (fun W₁ W₂ h ↦ AffSubspace.ext (SetLike.coe_injective h))

/-- Canonical `Fintype` instance on `AffSubspace F V k`. -/
noncomputable instance instFintypeAffSubspace {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    Fintype (AffSubspace F V k) :=
  Fintype.ofFinite _

section AffineSubspaceBasic

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Direction of a nonempty intersection of two affine subspaces equals the intersection of their
directions. -/
theorem direction_inf_of_nonempty {s₁ s₂ : AffineSubspace F V}
    (hne : ((s₁ ⊓ s₂ : AffineSubspace F V) : Set V).Nonempty) :
    (s₁ ⊓ s₂).direction = s₁.direction ⊓ s₂.direction := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  have hx : x ∈ s₁ ⊓ s₂ := ⟨hx₁, hx₂⟩
  ext v
  simp only [Submodule.mem_inf]
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx,
    ← AffineSubspace.vadd_mem_iff_mem_direction v hx₁,
    ← AffineSubspace.vadd_mem_iff_mem_direction v hx₂]
  rfl

/-- Direction of a nonempty comap of an affine subspace equals the comap of its direction along
the linear part. -/
theorem direction_comap_of_nonempty {V' : Type*} [AddCommGroup V'] [Module F V']
    {s : AffineSubspace F V} {φ : V' →ᵃ[F] V}
    (hne : ((s.comap φ : AffineSubspace F V') : Set V').Nonempty) :
    (s.comap φ).direction = s.direction.comap φ.linear := by
  obtain ⟨x, hx⟩ := hne
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx, Submodule.mem_comap,
    AffineSubspace.mem_comap, AffineMap.map_vadd,
    AffineSubspace.vadd_mem_iff_mem_direction (φ.linear v) hx]

/-- Containment-preserving bijection between `k`-dimensional affine subspaces containing a fixed
point `x` and `k`-dimensional linear subspaces of `V`. -/
def affThroughEquivLin (x : V) (k : ℕ) :
    {W : AffSubspace F V k // x ∈ W.carrier} ≃ LinSubspace F V k where
  toFun W := ⟨W.1.carrier.direction, W.1.direction_finrank_eq⟩
  invFun L :=
    ⟨⟨AffineSubspace.mk' x L.carrier, ⟨x, AffineSubspace.self_mem_mk' x L.carrier⟩, by
      rw [AffineSubspace.direction_mk', L.finrank_eq]⟩,
      AffineSubspace.self_mem_mk' x L.carrier⟩
  left_inv W := Subtype.ext <| AffSubspace.ext <| AffineSubspace.mk'_eq W.2
  right_inv L := LinSubspace.ext <| AffineSubspace.direction_mk' x L.carrier

/-- The carrier of `affThroughEquivLin x k W` is the direction of `W`. -/
theorem affThroughEquivLin_carrier {x : V} {k : ℕ}
    (W : {W : AffSubspace F V k // x ∈ W.carrier}) :
    (affThroughEquivLin x k W).carrier = W.1.carrier.direction := by
  rfl

/-- `affThroughEquivLin` preserves inclusion of affine subspaces through `x`. -/
theorem affThroughEquivLin_le_iff {x : V} {k₁ k₂ : ℕ}
    (W₁ : {W : AffSubspace F V k₁ // x ∈ W.carrier})
    (W₂ : {W : AffSubspace F V k₂ // x ∈ W.carrier}) :
    W₁.1.carrier ≤ W₂.1.carrier ↔
      (affThroughEquivLin x k₁ W₁).carrier ≤ (affThroughEquivLin x k₂ W₂).carrier := by
  constructor
  · exact AffineSubspace.direction_le
  · intro hdir y hy
    have hsub : y - x ∈ W₁.1.carrier.direction := AffineSubspace.vsub_mem_direction hy W₁.2
    have hadd := AffineSubspace.vadd_mem_of_mem_direction (hdir hsub) W₂.2
    simpa using hadd

/-- `affThroughEquivLin` preserves intersections of affine subspaces through `x`. -/
theorem affThroughEquivLin_direction_inf {x : V} {k₁ k₂ : ℕ}
    (W₁ : {W : AffSubspace F V k₁ // x ∈ W.carrier})
    (W₂ : {W : AffSubspace F V k₂ // x ∈ W.carrier}) :
    (W₁.1.carrier ⊓ W₂.1.carrier).direction =
      (affThroughEquivLin x k₁ W₁).carrier ⊓ (affThroughEquivLin x k₂ W₂).carrier :=
  direction_inf_of_nonempty ⟨x, W₁.2, W₂.2⟩

end AffineSubspaceBasic

section AffineSubspaceEquivs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- `AffSubspace F V k` decomposes by direction `L : LinSubspace F V k` with fiber `V ⧸ L`. -/
noncomputable def affSubspaceEquivSigma (k : ℕ) :
    AffSubspace F V k ≃ Σ (L : LinSubspace F V k), (V ⧸ L.carrier) where
  toFun W :=
    ⟨⟨W.carrier.direction, W.direction_finrank_eq⟩,
      Submodule.Quotient.mk W.nonempty.choose⟩
  invFun p :=
    ⟨AffineSubspace.mk' (Quotient.out p.2) p.1.carrier,
      ⟨Quotient.out p.2, AffineSubspace.self_mem_mk' _ _⟩, by
        rw [AffineSubspace.direction_mk', p.1.finrank_eq]⟩
  left_inv W := AffSubspace.ext <| by
    have hq : Submodule.Quotient.mk (p := W.carrier.direction)
        (Quotient.out (Submodule.Quotient.mk (p := W.carrier.direction) W.nonempty.choose)) =
        Submodule.Quotient.mk (p := W.carrier.direction) W.nonempty.choose := Quotient.out_eq _
    have hsub : Quotient.out (Submodule.Quotient.mk (p := W.carrier.direction) W.nonempty.choose) -
        W.nonempty.choose ∈ W.carrier.direction := by
      rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have hmem : Quotient.out (Submodule.Quotient.mk (p := W.carrier.direction) W.nonempty.choose) ∈
        W.carrier := by
      simpa using AffineSubspace.vadd_mem_of_mem_direction hsub W.nonempty.choose_spec
    exact AffineSubspace.mk'_eq hmem
  right_inv p := by
    rcases p with ⟨L, q⟩
    have hdir : (AffineSubspace.mk' (Quotient.out q) L.carrier).direction = L.carrier :=
      AffineSubspace.direction_mk' _ _
    have hLeq : (⟨(AffineSubspace.mk' (Quotient.out q) L.carrier).direction, by
        rw [hdir, L.finrank_eq]⟩ : LinSubspace F V k) = L := LinSubspace.ext hdir
    refine Sigma.ext hLeq ?_
    have hchoose : (⟨Quotient.out q, AffineSubspace.self_mem_mk' _ _⟩ :
        ((AffineSubspace.mk' (Quotient.out q) L.carrier : AffineSubspace F V) :
          Set V).Nonempty).choose - Quotient.out q ∈ L.carrier := by
      have hm : (⟨Quotient.out q, AffineSubspace.self_mem_mk' _ _⟩ :
          ((AffineSubspace.mk' (Quotient.out q) L.carrier : AffineSubspace F V) :
            Set V).Nonempty).choose ∈
          AffineSubspace.mk' (Quotient.out q) L.carrier :=
        Exists.choose_spec _
      have h1 := AffineSubspace.vsub_mem_direction hm (AffineSubspace.self_mem_mk' _ _)
      rwa [AffineSubspace.direction_mk'] at h1
    have haux : ∀ (L' : LinSubspace F V k) (hL : L' = L) (x : V),
        x - Quotient.out q ∈ L.carrier →
        HEq (Submodule.Quotient.mk (p := L'.carrier) x) q := by
      rintro L' rfl x hx
      refine heq_of_eq ?_
      rw [← Quotient.out_eq q]
      exact (Submodule.Quotient.eq (p := L'.carrier)).mpr hx
    exact haux _ hLeq _ hchoose

/-- Bijection between `k`-dimensional affine subspaces containing an `r`-dimensional affine
subspace `U` and `(k - r)`-dimensional linear subspaces of `V ⧸ U.direction`. -/
noncomputable def affAboveEquivQuot {r k : ℕ} (hrk : r ≤ k) (U : AffSubspace F V r) :
    {W : AffSubspace F V k // U.carrier ≤ W.carrier} ≃
      LinSubspace F (V ⧸ U.carrier.direction) (k - r) :=
  let x := U.nonempty.choose
  let hx : x ∈ U.carrier := U.nonempty.choose_spec
  let e1 : {W : AffSubspace F V k // U.carrier ≤ W.carrier} ≃
      {W : {W : AffSubspace F V k // x ∈ W.carrier} //
        U.carrier.direction ≤ W.1.carrier.direction} :=
    { toFun := fun W ↦ ⟨⟨W.1, W.2 hx⟩, AffineSubspace.direction_le W.2⟩
      invFun := fun W ↦ ⟨W.1.1, fun y hy ↦ by
        have hsub : y - x ∈ U.carrier.direction := AffineSubspace.vsub_mem_direction hy hx
        have hadd := AffineSubspace.vadd_mem_of_mem_direction (W.2 hsub) W.1.2
        simpa using hadd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {W : {W : AffSubspace F V k // x ∈ W.carrier} //
        U.carrier.direction ≤ W.1.carrier.direction} ≃
      {L : LinSubspace F V k // U.carrier.direction ≤ L.carrier} :=
    Equiv.subtypeEquiv (affThroughEquivLin x k) (fun _ ↦ Iff.rfl)
  e1.trans (e2.trans (linAboveEquivQuot hrk ⟨U.carrier.direction, U.direction_finrank_eq⟩))

/-- Membership characterization for the quotient subspace `affAboveEquivQuot hrk U W`:
a quotient class `mk v` belongs to `(affAboveEquivQuot hrk U W).carrier` iff `v ∈ W.direction`. -/
theorem mem_affAboveEquivQuot_carrier_iff {r k : ℕ} (hrk : r ≤ k) (U : AffSubspace F V r)
    (W : {W : AffSubspace F V k // U.carrier ≤ W.carrier}) (v : V) :
    Submodule.Quotient.mk (p := U.carrier.direction) v ∈ (affAboveEquivQuot hrk U W).carrier ↔
      v ∈ W.1.carrier.direction := by
  change Submodule.Quotient.mk (p := U.carrier.direction) v ∈
      W.1.carrier.direction.map U.carrier.direction.mkQ ↔ v ∈ W.1.carrier.direction
  simp only [Submodule.mem_map, Submodule.mkQ_apply]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hsub : v - w ∈ U.carrier.direction := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hwv.symm
    have hadd := W.1.carrier.direction.add_mem (AffineSubspace.direction_le W.2 hsub) hw
    simpa using hadd
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Bijection between `r`-dimensional affine subspaces inside a fixed `k`-dimensional affine
subspace `W` and `AffSubspace F W.direction r`. -/
noncomputable def affBelowEquiv {r k : ℕ} (W : AffSubspace F V k) :
    {U : AffSubspace F V r // U.carrier ≤ W.carrier} ≃ AffSubspace F W.carrier.direction r :=
  let x := W.nonempty.choose
  let hx : x ∈ W.carrier := W.nonempty.choose_spec
  let φ : W.carrier.direction →ᵃ[F] V :=
    { toFun := fun v ↦ v.1 + x
      linear := W.carrier.direction.subtype
      map_vadd' := fun p v ↦ by simp [add_assoc, add_comm, add_left_comm] }
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (add_right_cancel h)
  have hφ_range : ∀ y, y ∈ W.carrier ↔ ∃ v : W.carrier.direction, φ v = y := fun y ↦ by
    refine ⟨fun hy ↦ ⟨⟨y - x, AffineSubspace.vsub_mem_direction hy hx⟩, sub_add_cancel y x⟩, ?_⟩
    rintro ⟨v, rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction v.2 hx
  { toFun := fun U ↦
      have hne : ((U.1.carrier.comap φ : AffineSubspace F W.carrier.direction) :
          Set W.carrier.direction).Nonempty := by
        obtain ⟨y, hy⟩ := U.1.nonempty
        obtain ⟨v, rfl⟩ := (hφ_range y).mp (U.2 hy)
        exact ⟨v, hy⟩
      ⟨U.1.carrier.comap φ, hne, by
        rw [direction_comap_of_nonempty hne,
          (Submodule.comapSubtypeEquivOfLe (AffineSubspace.direction_le U.2)).finrank_eq,
          U.1.direction_finrank_eq]⟩
    invFun := fun U ↦
      ⟨⟨U.carrier.map φ,
        by
          obtain ⟨v, hv⟩ := U.nonempty
          exact ⟨φ v, AffineSubspace.mem_map.mpr ⟨v, hv, rfl⟩⟩,
        by
          rw [AffineSubspace.map_direction]
          exact ((Submodule.equivMapOfInjective W.carrier.direction.subtype
            W.carrier.direction.injective_subtype U.carrier.direction).symm.finrank_eq).trans
            U.direction_finrank_eq⟩,
        fun y hy ↦ by
          obtain ⟨v, _, rfl⟩ := AffineSubspace.mem_map.mp hy
          exact (hφ_range _).mpr ⟨v, rfl⟩⟩
    left_inv := fun U ↦ Subtype.ext <| AffSubspace.ext <| by
      ext y
      simp only [AffineSubspace.mem_map, AffineSubspace.mem_comap]
      exact ⟨fun ⟨_, hv, hvy⟩ ↦ hvy ▸ hv, fun hy ↦ by
        obtain ⟨v, rfl⟩ := (hφ_range y).mp (U.2 hy)
        exact ⟨v, hy, rfl⟩⟩
    right_inv := fun U ↦ AffSubspace.ext <| by
      ext v
      simp only [AffineSubspace.mem_comap, AffineSubspace.mem_map]
      exact ⟨fun ⟨_, hw, hEq⟩ ↦ hφ_inj hEq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩ }

end AffineSubspaceEquivs

section AffineSubspaceCounts

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every nonempty `k`-dimensional affine subspace has `q ^ k` points. -/
theorem natCard_affSubspace_points [Fintype F] {k : ℕ} (W : AffSubspace F V k) :
    Nat.card W.carrier = Fintype.card F ^ k := by
  obtain ⟨x, hx⟩ := W.nonempty
  let e : W.carrier ≃ W.carrier.direction :=
    { toFun := fun y ↦ ⟨y.1 - x, AffineSubspace.vsub_mem_direction y.2 hx⟩
      invFun := fun v ↦ ⟨v.1 + x, AffineSubspace.vadd_mem_of_mem_direction v.2 hx⟩
      left_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 x)
      right_inv := fun v ↦ Subtype.ext (add_sub_cancel_right v.1 x) }
  rw [Nat.card_congr e]
  simpa [Nat.card_eq_fintype_card, W.direction_finrank_eq] using
    Module.natCard_eq_pow_finrank (K := F) (V := W.carrier.direction)

/-- Exact cardinality of `AffSubspace F V k`:
`#AffSubspace F V k = q ^ (finrank F V - k) * #LinSubspace F V k`. -/
theorem card_affSubspace [Fintype F] (k : ℕ) :
    Fintype.card (AffSubspace F V k) =
      Fintype.card F ^ (Module.finrank F V - k) * Fintype.card (LinSubspace F V k) := by
  classical
  have : Finite V := finite_of_finDim F V
  let _ : ∀ L : LinSubspace F V k, Fintype (V ⧸ L.carrier) := fun L ↦
    @Fintype.ofFinite (V ⧸ L.carrier) (Quotient.finite _)
  rw [Fintype.card_congr (affSubspaceEquivSigma (F := F) (V := V) k), Fintype.card_sigma]
  have hfib : ∀ L : LinSubspace F V k,
      Fintype.card (V ⧸ L.carrier) = Fintype.card F ^ (Module.finrank F V - k) := fun L ↦ by
    have hdim : Module.finrank F (V ⧸ L.carrier) = Module.finrank F V - k := by
      have h := Submodule.finrank_quotient_add_finrank L.carrier
      rw [L.finrank_eq] at h; omega
    simpa [Nat.card_eq_fintype_card, hdim] using
      Module.natCard_eq_pow_finrank (K := F) (V := V ⧸ L.carrier)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- For `k ≤ finrank F V`, there exists at least one `k`-dimensional affine subspace. -/
theorem card_affSubspace_pos [Finite F] {k : ℕ} (hk : k ≤ Module.finrank F V) :
    0 < Fintype.card (AffSubspace F V k) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_affSubspace]
  exact Nat.mul_pos (pow_pos Fintype.card_pos _) (card_linSubspace_pos hk)

/-- Exact count of `r`-dimensional affine subspaces inside a fixed `k`-dimensional affine
subspace: `q ^ (k - r) * #LinSubspace F W.direction r`. -/
theorem card_affSubspace_below [Fintype F] {r k : ℕ} (W : AffSubspace F V k)
    [DecidablePred fun U : AffSubspace F V r ↦ U.carrier ≤ W.carrier] :
    #(Finset.univ.filter fun U : AffSubspace F V r ↦ U.carrier ≤ W.carrier) =
      Fintype.card F ^ (k - r) * Fintype.card (LinSubspace F W.carrier.direction r) := by
  have hcard : #(Finset.univ.filter fun U : AffSubspace F V r ↦ U.carrier ≤ W.carrier) =
      Fintype.card {U : AffSubspace F V r // U.carrier ≤ W.carrier} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (affBelowEquiv W), card_affSubspace, W.direction_finrank_eq]

/-- Exact count of `k`-dimensional affine subspaces containing a fixed `r`-dimensional affine
subspace `U` (`r ≤ k`). -/
theorem card_affSubspace_above [Finite F] {r k : ℕ} (hrk : r ≤ k) (U : AffSubspace F V r)
    [DecidablePred fun W : AffSubspace F V k ↦ U.carrier ≤ W.carrier] :
    #(Finset.univ.filter fun W : AffSubspace F V k ↦ U.carrier ≤ W.carrier) =
      Fintype.card (LinSubspace F (V ⧸ U.carrier.direction) (k - r)) := by
  have hcard : #(Finset.univ.filter fun W : AffSubspace F V k ↦ U.carrier ≤ W.carrier) =
      Fintype.card {W : AffSubspace F V k // U.carrier ≤ W.carrier} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (affAboveEquivQuot hrk U)]

end AffineSubspaceCounts

end CslibFrontier.Combinatorics.Grassmann
