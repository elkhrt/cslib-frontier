/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Grassmann subspace graphs over finite fields

For a finite-dimensional vector space `V` of dimension `n` over a finite field `F` of cardinality
`q`, the **Grassmann graph** `grassmannGraph F V k` has as vertices the `k`-dimensional
`F`-linear subspaces of `V` (`GrassmannVertex F V k`), with two subspaces `L₁` and `L₂` adjacent
when their intersection has dimension `k - 1` (equivalently, their sum has dimension `k + 1`).

## Main definitions

* `Cslib.PCP.qNat`: the `q`-integer `[m]_q = ∑_{i < m} q^i`.
* `Cslib.PCP.GrassmannVertex`: a `k`-dimensional `F`-linear subspace of `V`.
* `Cslib.PCP.grassmannGraph`: the Grassmann graph on `GrassmannVertex F V k`.
* `Cslib.PCP.GrassmannVertex.mapEquiv`: transport of `k`-subspaces along a linear equivalence.
* `Cslib.PCP.grassmannGraphIsoOfLinearEquiv`: the induced Grassmann graph isomorphism.
* `Cslib.PCP.grassmannLinkIso`: isomorphism between the link of an `r`-subspace `U` in
  `grassmannGraph F V k` and `grassmannGraph F (V ⧸ U) (k - r)`.

## Main results

* `Cslib.PCP.card_grassmannVertex_mul`: exact Gaussian binomial product identity for the number of
  `k`-dimensional subspaces of `V`.
* `Cslib.PCP.card_grassmannVertex_one`, `Cslib.PCP.card_grassmannVertex_sub_one`: there are
  `[n]_q` lines and `[n]_q` hyperplanes in an `n`-dimensional space over `F_q`.
* `Cslib.PCP.grassmannGraph_adj_iff_finrank_sup`: adjacency characterization via `L₁ ⊔ L₂`.
* `Cslib.PCP.grassmannGraph_isRegularOfDegree`: exact regularity of degree
  `q * [k]_q * [n - k]_q`.
* `Cslib.PCP.grassmannGraph_dist_eq`, `Cslib.PCP.grassmannGraph_connected`: exact graph distance
  `k - finrank (L₁ ⊓ L₂)` and connectivity for `k ≤ n`.
* `Cslib.PCP.grassmannGraph_arcTransitive`: `GL(V)` acts transitively on ordered adjacent pairs of
  `grassmannGraph F V k`.
-/

public section

namespace Cslib.PCP

open Finset Module SimpleGraph
open scoped BigOperators

/-! ### `q`-integers -/

/-- The `q`-integer `[m]_q = ∑_{i < m} q ^ i`, satisfying `(q - 1) * qNat q m = q ^ m - 1`. -/
@[expose] def qNat (q m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, q ^ i

@[simp]
theorem qNat_zero (q : ℕ) : qNat q 0 = 0 := by
  simp [qNat]

@[simp]
theorem qNat_one (q : ℕ) : qNat q 1 = 1 := by
  simp [qNat]

theorem qNat_succ (q m : ℕ) : qNat q (m + 1) = qNat q m + q ^ m := by
  simp [qNat, Finset.sum_range_succ]

theorem qNat_succ' (q m : ℕ) : qNat q (m + 1) = 1 + q * qNat q m := by
  simp only [qNat, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum, add_comm]

theorem qNat_succ_sub_one (q m : ℕ) : qNat q (m + 1) - 1 = q * qNat q m := by
  rw [qNat_succ', Nat.add_sub_cancel_left]

theorem qNat_pos {q m : ℕ} (hm : 0 < m) : 0 < qNat q m := by
  cases m with
  | zero => omega
  | succ m => rw [qNat_succ']; omega

theorem mul_qNat_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (q - 1) * qNat q m = q ^ m - 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  zify [hq, h1]
  rw [qNat, Nat.cast_sum]
  simp only [Nat.cast_pow, mul_comm ((q : ℤ) - 1), geom_sum_mul]

/-! ### Grassmann vertices -/

/-- A `k`-dimensional `F`-linear subspace of `V`, serving as a vertex of the Grassmann graph. -/
@[ext]
structure GrassmannVertex (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k : ℕ) where
  /-- The underlying `F`-linear subspace of `V`. -/
  subspace : Submodule F V
  /-- The dimension of `subspace` over `F` is `k`. -/
  finrank_eq : Module.finrank F subspace = k

namespace GrassmannVertex

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {k : ℕ}

instance : CoeOut (GrassmannVertex F V k) (Submodule F V) :=
  ⟨GrassmannVertex.subspace⟩

instance finite_of_finite [Finite V] : Finite (GrassmannVertex F V k) := by
  have hinj : Function.Injective (fun L : GrassmannVertex F V k => (L.subspace : Set V)) := by
    intro L₁ L₂ h
    exact GrassmannVertex.ext (SetLike.coe_injective h)
  exact Finite.of_injective _ hinj

/-- Classical `Fintype` instance on `GrassmannVertex F V k` when `V` is finite. -/
noncomputable instance fintypeOfFinite [Finite V] : Fintype (GrassmannVertex F V k) :=
  Fintype.ofFinite _

/-- The subspace of a `k`-dimensional Grassmann vertex has cardinality `|F| ^ k`. -/
theorem card_subspace [Fintype F] [Finite V] (L : GrassmannVertex F V k) :
    Nat.card L.subspace = (Fintype.card F) ^ k := by
  have : Fintype L.subspace := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := L.subspace),
    L.finrank_eq]

/-- Transport of `k`-dimensional subspaces along a linear equivalence `V ≃ₗ[F] W`. -/
@[expose] def mapEquiv (e : V ≃ₗ[F] W) : GrassmannVertex F V k ≃ GrassmannVertex F W k where
  toFun L :=
    ⟨L.subspace.map e.toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, L.finrank_eq]⟩
  invFun M :=
    ⟨M.subspace.map e.symm.toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, M.finrank_eq]⟩
  left_inv L := by
    ext x
    simp
  right_inv M := by
    ext y
    simp

@[simp]
theorem mapEquiv_subspace (e : V ≃ₗ[F] W) (L : GrassmannVertex F V k) :
    (mapEquiv e L).subspace = L.subspace.map e.toLinearMap :=
  rfl

@[simp]
theorem mapEquiv_refl (L : GrassmannVertex F V k) :
    mapEquiv (LinearEquiv.refl F V) L = L := by
  ext x
  simp

@[simp]
theorem mapEquiv_trans {U : Type*} [AddCommGroup U] [Module F U]
    (e₁ : V ≃ₗ[F] W) (e₂ : W ≃ₗ[F] U) (L : GrassmannVertex F V k) :
    mapEquiv (e₁.trans e₂) L = mapEquiv e₂ (mapEquiv e₁ L) := by
  ext x
  simp

end GrassmannVertex

/-! ### Existence and counting of `k`-subspaces -/

section Counting

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Every ambient space of dimension at least `k` admits a `k`-dimensional subspace. -/
theorem nonempty_grassmannVertex_of_le [FiniteDimensional F V] {k : ℕ}
    (hk : k ≤ Module.finrank F V) : Nonempty (GrassmannVertex F V k) := by
  let b := Module.finBasis F V
  let emb : Fin k ↪ Fin (Module.finrank F V) := Fin.castLEEmb hk
  let s : Fin k → V := b ∘ emb
  have hli : LinearIndependent F s := b.linearIndependent.comp emb emb.injective
  refine ⟨⟨Submodule.span F (Set.range s), ?_⟩⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- There is a unique `0`-dimensional subspace (`⊥`) of a finite-dimensional vector space. -/
instance uniqueGrassmannVertexZero [FiniteDimensional F V] : Unique (GrassmannVertex F V 0) where
  default := ⟨⊥, finrank_bot F V⟩
  uniq L := by
    ext x
    rw [Submodule.finrank_eq_zero.mp L.finrank_eq]

/-- Every vector `v` in a space of dimension at least `k ≥ 1` lies in some `k`-subspace. -/
theorem exists_grassmannVertex_mem [FiniteDimensional F V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F V) (v : V) :
    ∃ L : GrassmannVertex F V k, v ∈ L.subspace := by
  by_cases hv : v = 0
  · obtain ⟨L⟩ := nonempty_grassmannVertex_of_le (F := F) (V := V) hkn
    exact ⟨L, hv ▸ L.subspace.zero_mem⟩
  · let U : Submodule F V := Submodule.span F {v}
    have hU : Module.finrank F U = 1 := finrank_span_singleton hv
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    have hCdim : Module.finrank F C = Module.finrank F V - 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U C
      rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hU] at hsum
      omega
    obtain ⟨W⟩ := nonempty_grassmannVertex_of_le (F := F) (V := C) (k := k - 1) (by omega)
    let W' : Submodule F V := W.subspace.map C.subtype
    have hW'dim : Module.finrank F W' = k - 1 := by
      rw [Submodule.finrank_map_subtype_eq, W.finrank_eq]
    have hdisj : Disjoint U W' := by
      rw [Submodule.disjoint_def]
      intro x hxU hxW'
      have hxC : x ∈ C := by
        rcases Submodule.mem_map.mp hxW' with ⟨y, _, rfl⟩
        exact y.2
      exact Submodule.disjoint_def.mp hC.disjoint x hxU hxC
    refine ⟨⟨U ⊔ W', ?_⟩, Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W'
    rw [hdisj.eq_bot, finrank_bot, add_zero, hU, hW'dim] at hsum
    omega

/-- Any two vectors `u, v` in a space of dimension at least `k ≥ 2` lie in a common `k`-subspace. -/
theorem exists_grassmannVertex_mem_pair [FiniteDimensional F V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V) (u v : V) :
    ∃ L : GrassmannVertex F V k, u ∈ L.subspace ∧ v ∈ L.subspace := by
  let U : Submodule F V := Submodule.span F {u} ⊔ Submodule.span F {v}
  have hUle : Module.finrank F U ≤ 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F {u}) (Submodule.span F {v})
    have hu : Module.finrank F (Submodule.span F {u}) ≤ 1 := by
      by_cases h : u = 0
      · rw [h, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton h]
    have hv : Module.finrank F (Submodule.span F {v}) ≤ 1 := by
      by_cases h : v = 0
      · rw [h, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton h]
    change Module.finrank F ↥(Submodule.span F {u} ⊔ Submodule.span F {v}) ≤ 2
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hCdim : Module.finrank F C = Module.finrank F V - Module.finrank F U := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U C
    rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    omega
  obtain ⟨W⟩ := nonempty_grassmannVertex_of_le (F := F) (V := C)
    (k := k - Module.finrank F U) (by omega)
  let W' : Submodule F V := W.subspace.map C.subtype
  have hW'dim : Module.finrank F W' = k - Module.finrank F U := by
    rw [Submodule.finrank_map_subtype_eq, W.finrank_eq]
  have hdisj : Disjoint U W' := by
    rw [Submodule.disjoint_def]
    intro x hxU hxW'
    have hxC : x ∈ C := by
      rcases Submodule.mem_map.mp hxW' with ⟨y, _, rfl⟩
      exact y.2
    exact Submodule.disjoint_def.mp hC.disjoint x hxU hxC
  refine ⟨⟨U ⊔ W', ?_⟩,
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)),
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W'
  rw [hdisj.eq_bot, finrank_bot, add_zero, hW'dim] at hsum
  omega

private theorem heq_linearIndependent_of_val_eq {k : ℕ}
    {L₁ L₂ : GrassmannVertex F V k} (hL : L₁ = L₂)
    {t₁ : { t : Fin k → L₁.subspace // LinearIndependent F t }}
    {t₂ : { t : Fin k → L₂.subspace // LinearIndependent F t }}
    (ht : ∀ i, (t₁.1 i : V) = (t₂.1 i : V)) : HEq t₁ t₂ := by
  subst hL
  exact heq_of_eq (Subtype.ext (funext fun i => Subtype.ext (ht i)))

/-- Bijection between linearly independent `k`-tuples in `V` and pairs of a `k`-dimensional
subspace together with an ordered basis of that subspace. -/
private noncomputable def linearIndependentEquivSigma [FiniteDimensional F V] (k : ℕ) :
    { s : Fin k → V // LinearIndependent F s } ≃
      Σ L : GrassmannVertex F V k, { t : Fin k → L.subspace // LinearIndependent F t } where
  toFun s :=
    let L : GrassmannVertex F V k :=
      ⟨Submodule.span F (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
    ⟨L, ⟨fun i => ⟨s.1 i, Submodule.subset_span ⟨i, rfl⟩⟩,
      LinearIndependent.of_comp L.subspace.subtype s.2⟩⟩
  invFun p :=
    ⟨fun i => (p.2.1 i : V), p.2.2.map' p.1.subspace.subtype (Submodule.ker_subtype _)⟩
  left_inv _ := by
    ext i
    rfl
  right_inv p := by
    rcases p with ⟨L, ⟨t, ht⟩⟩
    have hspan_le : Submodule.span F (Set.range (fun i => (t i : V))) ≤ L.subspace := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (t i).2
    have hli : LinearIndependent F (fun i => (t i : V)) :=
      ht.map' L.subspace.subtype (Submodule.ker_subtype _)
    have hspan_eq : Submodule.span F (Set.range (fun i => (t i : V))) = L.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      rw [finrank_span_eq_card hli, Fintype.card_fin, L.finrank_eq]
    refine Sigma.ext (GrassmannVertex.ext hspan_eq) ?_
    exact heq_linearIndependent_of_val_eq (GrassmannVertex.ext hspan_eq) (fun _ => rfl)

/-- The denominator product `∏ i : Fin k, (q ^ k - q ^ i)` of the Gaussian binomial coefficient is
strictly positive for `2 ≤ q`. -/
theorem prod_pow_sub_pow_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    0 < ∏ i : Fin k, (q ^ k - q ^ i.val) := by
  refine Finset.prod_pos fun i _ => ?_
  have hlt : q ^ i.val < q ^ k := Nat.pow_lt_pow_right (by omega) i.isLt
  omega

/-- **Gaussian binomial identity** for `k`-dimensional subspaces: the number of `k`-dimensional
subspaces of `V` times the number of ordered bases of a `k`-dimensional space equals the number of
linearly independent `k`-tuples in `V`. -/
theorem card_grassmannVertex_mul [Fintype F] [Finite V] {k : ℕ}
    (hk : k ≤ Module.finrank F V) :
    Fintype.card (GrassmannVertex F V k) *
        (∏ i : Fin k, ((Fintype.card F) ^ k - (Fintype.card F) ^ i.val)) =
      ∏ i : Fin k, ((Fintype.card F) ^ Module.finrank F V - (Fintype.card F) ^ i.val) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  have htot := card_linearIndependent (K := F) (V := V) hk
  have hcard_eq :
      Nat.card { s : Fin k → V // LinearIndependent F s } =
        ∑ L : GrassmannVertex F V k,
          Nat.card { t : Fin k → L.subspace // LinearIndependent F t } := by
    rw [Nat.card_congr (linearIndependentEquivSigma (F := F) (V := V) k)]
    have (L : GrassmannVertex F V k) :
        Fintype { t : Fin k → L.subspace // LinearIndependent F t } := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun L _ => (Nat.card_eq_fintype_card).symm
  rw [hcard_eq] at htot
  have hfiber (L : GrassmannVertex F V k) :
      Nat.card { t : Fin k → L.subspace // LinearIndependent F t } =
        ∏ i : Fin k, ((Fintype.card F) ^ k - (Fintype.card F) ^ i.val) := by
    have hL := card_linearIndependent (K := F) (V := L.subspace) (k := k)
      (le_of_eq L.finrank_eq.symm)
    simpa only [L.finrank_eq] using hL
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  exact htot

/-- The number of `k`-dimensional subspaces depends only on the dimension of `V`. -/
theorem card_grassmannVertex_eq_of_finrank_eq {W : Type*} [AddCommGroup W] [Module F W]
    [Finite V] [Finite W] {k : ℕ} (h : Module.finrank F V = Module.finrank F W) :
    Fintype.card (GrassmannVertex F V k) = Fintype.card (GrassmannVertex F W k) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : FiniteDimensional F W := Module.Finite.of_finite
  exact Fintype.card_congr (GrassmannVertex.mapEquiv (LinearEquiv.ofFinrankEq V W h))

/-- There are `[n]_q` one-dimensional subspaces (lines) in an `n`-dimensional space over `F_q`. -/
theorem card_grassmannVertex_one [Fintype F] [Finite V] :
    Fintype.card (GrassmannVertex F V 1) = qNat (Fintype.card F) (Module.finrank F V) := by
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · rw [h0, qNat_zero, Fintype.card_eq_zero_iff]
    refine ⟨fun L => ?_⟩
    have : FiniteDimensional F V := Module.Finite.of_finite
    have hle : Module.finrank F L.subspace ≤ Module.finrank F V := Submodule.finrank_le L.subspace
    have hL : Module.finrank F L.subspace = 1 := L.finrank_eq
    omega
  · have hmul := card_grassmannVertex_mul (F := F) (V := V) (k := 1) hpos
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_one, pow_zero] at hmul
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hqnat := mul_qNat_eq_pow_sub_one (q := Fintype.card F) (by omega) (Module.finrank F V)
    rw [← hqnat, mul_comm (Fintype.card F - 1)] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private theorem qNat_mul_prod_pow_sub_pow {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    qNat q (r + 1) * (∏ i : Fin r, (q ^ r - q ^ i.val)) =
      ∏ i : Fin r, (q ^ (r + 1) - q ^ i.val) := by
  cases r with
  | zero => simp
  | succ m =>
    have h1 :
        ∏ i : Fin (m + 1), (q ^ (m + 2) - q ^ i.val) =
          (q ^ (m + 2) - 1) * (q ^ m * ∏ i : Fin m, (q ^ (m + 1) - q ^ i.val)) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      have hterm (i : Fin m) : q ^ (m + 2) - q ^ (i.val + 1) = q * (q ^ (m + 1) - q ^ i.val) := by
        rw [pow_succ' q (m + 1), pow_succ' q i.val, ← Nat.mul_sub_left_distrib]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 :
        ∏ i : Fin (m + 1), (q ^ (m + 1) - q ^ i.val) =
          (∏ i : Fin m, (q ^ (m + 1) - q ^ i.val)) * (q ^ m * (q - 1)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
    rw [h1, h2]
    have hqnat : (q - 1) * qNat q (m + 2) = q ^ (m + 2) - 1 :=
      mul_qNat_eq_pow_sub_one (by omega) (m + 2)
    calc qNat q (m + 2) * ((∏ i : Fin m, (q ^ (m + 1) - q ^ i.val)) * (q ^ m * (q - 1)))
        = ((q - 1) * qNat q (m + 2)) * (q ^ m * ∏ i : Fin m, (q ^ (m + 1) - q ^ i.val)) := by
          ring
      _ = (q ^ (m + 2) - 1) * (q ^ m * ∏ i : Fin m, (q ^ (m + 1) - q ^ i.val)) := by
          rw [hqnat]

/-- There are `[n]_q` hyperplanes (`(n - 1)`-dimensional subspaces) in an `n`-dimensional space
over `F_q` (for `1 ≤ n`). -/
theorem card_grassmannVertex_sub_one [Fintype F] [Finite V]
    (hn : 1 ≤ Module.finrank F V) :
    Fintype.card (GrassmannVertex F V (Module.finrank F V - 1)) =
      qNat (Fintype.card F) (Module.finrank F V) := by
  set n := Module.finrank F V
  obtain ⟨r, hr⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hmul := card_grassmannVertex_mul (F := F) (V := V) (k := r) (by omega)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have htel := qNat_mul_prod_pow_sub_pow hq2 r
  have hpos := prod_pow_sub_pow_pos hq2 r
  have hmul' : Fintype.card (GrassmannVertex F V r) *
      (∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ i.val)) =
      qNat (Fintype.card F) (r + 1) *
        (∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ i.val)) := by
    rw [htel]
    simpa [n, hr] using hmul
  have heq : Fintype.card (GrassmannVertex F V r) = qNat (Fintype.card F) (r + 1) :=
    Nat.eq_of_mul_eq_mul_right hpos hmul'
  simpa [n, hr] using heq

end Counting

/-! ### The Grassmann graph -/

/-- The **Grassmann graph** `grassmannGraph F V k` on `k`-dimensional subspaces of `V`: two
`k`-dimensional subspaces are adjacent when their intersection has dimension `k - 1` (written
`finrank (L₁ ⊓ L₂) + 1 = k` so that `k = 0` is automatically edgeless). -/
@[expose] def grassmannGraph (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k : ℕ) :
    SimpleGraph (GrassmannVertex F V k) where
  Adj L₁ L₂ := Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = k
  symm := ⟨fun _ _ h => by rwa [inf_comm]⟩
  loopless := ⟨fun L h => by
    rw [inf_idem, L.finrank_eq] at h
    omega⟩

section GrassmannGraphTheory

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {k r : ℕ}

/-- Two `k`-subspaces are adjacent in the Grassmann graph iff their sum has dimension `k + 1`. -/
theorem grassmannGraph_adj_iff_finrank_sup [FiniteDimensional F V]
    {L₁ L₂ : GrassmannVertex F V k} :
    (grassmannGraph F V k).Adj L₁ L₂ ↔ Module.finrank F ↥(L₁.subspace ⊔ L₂.subspace) = k + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.subspace L₂.subspace
  rw [L₁.finrank_eq, L₂.finrank_eq] at hsum
  simp only [grassmannGraph]
  omega

/-- The `1`-Grassmann graph (on lines) is the complete graph: any two distinct lines intersect in
`⊥`. -/
theorem grassmannGraph_one_adj_iff [FiniteDimensional F V] {L₁ L₂ : GrassmannVertex F V 1} :
    (grassmannGraph F V 1).Adj L₁ L₂ ↔ L₁ ≠ L₂ := by
  constructor
  · exact (grassmannGraph F V 1).ne_of_adj
  · intro hne
    have hlt : L₁.subspace ⊓ L₂.subspace < L₁.subspace := by
      refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
      have hle : L₁.subspace ≤ L₂.subspace := inf_eq_left.mp heq
      exact GrassmannVertex.ext (Submodule.eq_of_le_of_finrank_eq hle
        (L₁.finrank_eq.trans L₂.finrank_eq.symm))
    have hdim : Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) < 1 := by
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
      rw [L₁.finrank_eq] at hlt'
      exact hlt'
    change Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = 1
    omega

/-- A linear equivalence `V ≃ₗ[F] W` induces an isomorphism of Grassmann graphs. -/
@[expose] def grassmannGraphIsoOfLinearEquiv (e : V ≃ₗ[F] W) :
    grassmannGraph F V k ≃g grassmannGraph F W k where
  toEquiv := GrassmannVertex.mapEquiv e
  map_rel_iff' {L₁ L₂} := by
    change Module.finrank F ↥(L₁.subspace.map e.toLinearMap ⊓ L₂.subspace.map e.toLinearMap) + 1
        = k ↔
      Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = k
    have hinf : L₁.subspace.map e.toLinearMap ⊓ L₂.subspace.map e.toLinearMap =
        (L₁.subspace ⊓ L₂.subspace).map e.toLinearMap := by
      ext y
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩
        have hxeq : x₂ = x₁ := e.injective hx12
        exact ⟨x₁, ⟨hx₁, hxeq ▸ hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    rw [hinf, LinearEquiv.finrank_map_eq]

/-! ### Links and quotient isomorphism -/

private theorem finrank_map_mkQ_add [FiniteDimensional F V] (U L : Submodule F V) (hUL : U ≤ L) :
    Module.finrank F ↥(L.map U.mkQ) + Module.finrank F U = Module.finrank F L := by
  let f : L →ₗ[F] V ⧸ U := U.mkQ.domRestrict L
  have hrange : LinearMap.range f = L.map U.mkQ := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, f, LinearMap.domRestrict_apply,
      Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩
  have hker_map : (LinearMap.ker f).map L.subtype = U := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨y, _, hyU, hyx⟩ => hyx ▸ hyU, fun hxU => ⟨x, hUL hxU, hxU, rfl⟩⟩
  have hker : Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
    have hsub := Submodule.finrank_map_subtype_eq L (LinearMap.ker f)
    rw [hker_map] at hsub
    exact hsub.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  exact hrn

private theorem map_mkQ_inf_of_le (U L₁ L₂ : Submodule F V) (hU₁ : U ≤ L₁) :
    (L₁ ⊓ L₂).map U.mkQ = L₁.map U.mkQ ⊓ L₂.map U.mkQ := by
  apply le_antisymm (Submodule.map_inf_le U.mkQ)
  rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx21⟩⟩
  have hdiff : x₂ - x₁ ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change U.mkQ (x₂ - x₁) = 0
    rw [map_sub, hx21, sub_self]
  have hx₂L₁ : x₂ ∈ L₁ := by
    have hadd : x₂ = x₁ + (x₂ - x₁) := by abel
    rw [hadd]
    exact L₁.add_mem hx₁ (hU₁ hdiff)
  exact ⟨x₂, ⟨hx₂L₁, hx₂⟩, hx21⟩

/-- **Link isomorphism**: the induced subgraph of `grassmannGraph F V k` on `k`-subspaces
containing a fixed `r`-subspace `U` is isomorphic to `grassmannGraph F (V ⧸ U) (k - r)`. -/
noncomputable def grassmannLinkIso [FiniteDimensional F V] (U : Submodule F V)
    (hr : Module.finrank F U = r) (hrk : r ≤ k) :
    (grassmannGraph F V k).induce {L : GrassmannVertex F V k | U ≤ L.subspace} ≃g
      grassmannGraph F (V ⧸ U) (k - r) where
  toFun L :=
    ⟨L.1.subspace.map U.mkQ, by
      have h := finrank_map_mkQ_add U L.1.subspace L.2
      rw [hr, L.1.finrank_eq] at h
      omega⟩
  invFun W :=
    ⟨⟨W.subspace.comap U.mkQ, by
      have hUle : U ≤ W.subspace.comap U.mkQ := by
        intro x hx
        change U.mkQ x ∈ W.subspace
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
        exact W.subspace.zero_mem
      have hmap : (W.subspace.comap U.mkQ).map U.mkQ = W.subspace :=
        Submodule.map_comap_eq_self
          (by rw [LinearMap.range_eq_top.mpr U.mkQ_surjective]; exact le_top)
      have h := finrank_map_mkQ_add U (W.subspace.comap U.mkQ) hUle
      rw [hmap, W.finrank_eq, hr] at h
      omega⟩, by
      intro x hx
      change U.mkQ x ∈ W.subspace
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
      exact W.subspace.zero_mem⟩
  left_inv L := by
    apply Subtype.ext
    apply GrassmannVertex.ext
    change (L.1.subspace.map U.mkQ).comap U.mkQ = L.1.subspace
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr L.2]
  right_inv W := by
    apply GrassmannVertex.ext
    change (W.subspace.comap U.mkQ).map U.mkQ = W.subspace
    exact Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.mpr U.mkQ_surjective]; exact le_top)
  map_rel_iff' {L₁ L₂} := by
    change Module.finrank F ↥(L₁.1.subspace.map U.mkQ ⊓ L₂.1.subspace.map U.mkQ) + 1 = k - r ↔
      Module.finrank F ↥(L₁.1.subspace ⊓ L₂.1.subspace) + 1 = k
    rw [← map_mkQ_inf_of_le U L₁.1.subspace L₂.1.subspace L₁.2]
    have hUinf : U ≤ L₁.1.subspace ⊓ L₂.1.subspace := le_inf L₁.2 L₂.2
    have h := finrank_map_mkQ_add U (L₁.1.subspace ⊓ L₂.1.subspace) hUinf
    rw [hr] at h
    omega

@[simp]
theorem grassmannLinkIso_subspace [FiniteDimensional F V] (U : Submodule F V)
    (hr : Module.finrank F U = r) (hrk : r ≤ k)
    (L : {L : GrassmannVertex F V k // U ≤ L.subspace}) :
    (grassmannLinkIso U hr hrk L).subspace = L.1.subspace.map U.mkQ := by
  unfold grassmannLinkIso
  rfl

@[simp]
theorem grassmannLinkIso_symm_subspace [FiniteDimensional F V] (U : Submodule F V)
    (hr : Module.finrank F U = r) (hrk : r ≤ k)
    (W : GrassmannVertex F (V ⧸ U) (k - r)) :
    ((grassmannLinkIso U hr hrk).symm W).1.subspace = W.subspace.comap U.mkQ := by
  unfold grassmannLinkIso
  rfl

/-- The number of `k`-subspaces containing a fixed `r`-subspace `U` equals the number of
`(k - r)`-subspaces in `V ⧸ U` (and therefore depends only on `r`). -/
theorem card_grassmannVertex_containing [Finite V] (U : Submodule F V)
    (hr : Module.finrank F U = r) (hrk : r ≤ k) :
    Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} =
      Nat.card (GrassmannVertex F (V ⧸ U) (k - r)) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  exact Nat.card_congr (grassmannLinkIso U hr hrk).toEquiv

/-! ### Exact regularity of the Grassmann graph -/

/-- **Regularity of the Grassmann graph**: for `k ≤ n = finrank F V`, every vertex of
`grassmannGraph F V k` has exact degree `q * [k]_q * [n - k]_q`. -/
theorem grassmannGraph_isRegularOfDegree [Fintype F] [Finite V]
    (hk : k ≤ Module.finrank F V) :
    letI := Classical.decRel (grassmannGraph F V k).Adj
    (grassmannGraph F V k).IsRegularOfDegree
      (Fintype.card F * qNat (Fintype.card F) k *
        qNat (Fintype.card F) (Module.finrank F V - k)) := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  intro L
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [qNat_zero, mul_zero, zero_mul]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨L', hL'⟩ => ?_⟩
    change Module.finrank F ↥(L.subspace ⊓ L'.subspace) + 1 = 0 at hL'
    omega
  · let embed (U : GrassmannVertex F L.subspace (k - 1)) : Submodule F V :=
      U.subspace.map L.subspace.subtype
    have hembed_dim (U : GrassmannVertex F L.subspace (k - 1)) :
        Module.finrank F (embed U) = k - 1 := by
      rw [Submodule.finrank_map_subtype_eq, U.finrank_eq]
    have hembed_le (U : GrassmannVertex F L.subspace (k - 1)) : embed U ≤ L.subspace := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    let lQuot (U : GrassmannVertex F L.subspace (k - 1)) :
        GrassmannVertex F (V ⧸ embed U) (k - (k - 1)) :=
      grassmannLinkIso (embed U) (hembed_dim U) (Nat.sub_le k 1) ⟨L, hembed_le U⟩
    let mkU (L' : GrassmannVertex F V k) (hAdj : (grassmannGraph F V k).Adj L L') :
        GrassmannVertex F L.subspace (k - 1) :=
      ⟨(L.subspace ⊓ L'.subspace).comap L.subspace.subtype, by
        have hmap : ((L.subspace ⊓ L'.subspace).comap L.subspace.subtype).map
            L.subspace.subtype = L.subspace ⊓ L'.subspace := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
        have hdim := Submodule.finrank_map_subtype_eq L.subspace
          ((L.subspace ⊓ L'.subspace).comap L.subspace.subtype)
        rw [hmap] at hdim
        change Module.finrank F ↥(L.subspace ⊓ L'.subspace) + 1 = k at hAdj
        omega⟩
    have hmkU_embed (L' : GrassmannVertex F V k) (hAdj : (grassmannGraph F V k).Adj L L') :
        embed (mkU L' hAdj) = L.subspace ⊓ L'.subspace := by
      change ((L.subspace ⊓ L'.subspace).comap L.subspace.subtype).map
        L.subspace.subtype = L.subspace ⊓ L'.subspace
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    have hmkU_le (L' : GrassmannVertex F V k) (hAdj : (grassmannGraph F V k).Adj L L') :
        embed (mkU L' hAdj) ≤ L'.subspace :=
      (hmkU_embed L' hAdj) ▸ inf_le_right
    have heq_fiber :
        ∀ {U₁ U₂ : GrassmannVertex F L.subspace (k - 1)} (hU : U₁ = U₂)
          {x₁ : {W : GrassmannVertex F (V ⧸ embed U₁) (k - (k - 1)) // W ≠ lQuot U₁}}
          {x₂ : {W : GrassmannVertex F (V ⧸ embed U₂) (k - (k - 1)) // W ≠ lQuot U₂}},
          (hU ▸ x₁.1 = x₂.1) → HEq x₁ x₂ := by
      intro U₁ U₂ hU x₁ x₂ hx
      subst hU
      exact heq_of_eq (Subtype.ext hx)
    let equiv :
        (grassmannGraph F V k).neighborSet L ≃
          Σ U : GrassmannVertex F L.subspace (k - 1),
            {W : GrassmannVertex F (V ⧸ embed U) (k - (k - 1)) // W ≠ lQuot U} :=
      { toFun := fun ⟨L', hAdj⟩ =>
          let U := mkU L' hAdj
          let iso := grassmannLinkIso (embed U) (hembed_dim U) (Nat.sub_le k 1)
          ⟨U, ⟨iso ⟨L', hmkU_le L' hAdj⟩, fun heq => by
            have hLL' := iso.injective heq
            exact (grassmannGraph F V k).ne_of_adj hAdj (congrArg Subtype.val hLL').symm⟩⟩
        invFun := fun ⟨U, ⟨W, hWne⟩⟩ =>
          let iso := grassmannLinkIso (embed U) (hembed_dim U) (Nat.sub_le k 1)
          let L' := iso.symm W
          ⟨L'.1, by
            have hUle : embed U ≤ L.subspace ⊓ L'.1.subspace := le_inf (hembed_le U) L'.2
            have hne : L'.1 ≠ L := fun hEq => hWne (by
              have : L' = ⟨L, hembed_le U⟩ := Subtype.ext hEq
              rw [← iso.apply_symm_apply W]
              exact congrArg iso this)
            have hlt : L.subspace ⊓ L'.1.subspace < L.subspace := by
              refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
              have hle : L.subspace ≤ L'.1.subspace := inf_eq_left.mp heq
              exact GrassmannVertex.ext (Submodule.eq_of_le_of_finrank_eq hle
                (L.finrank_eq.trans L'.1.finrank_eq.symm)).symm
            have h1 : k - 1 ≤ Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) := by
              rw [← hembed_dim U]
              exact Submodule.finrank_mono hUle
            have h2 : Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) < k := by
              have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
              rw [L.finrank_eq] at hlt'
              exact hlt'
            change Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) + 1 = k
            omega⟩
        left_inv := fun ⟨L', hAdj⟩ => by
          apply Subtype.ext
          dsimp only
          have h := (grassmannLinkIso (embed (mkU L' hAdj)) (hembed_dim (mkU L' hAdj))
            (Nat.sub_le k 1)).left_inv ⟨L', hmkU_le L' hAdj⟩
          exact congrArg Subtype.val h
        right_inv := fun ⟨U, ⟨W, hWne⟩⟩ => by
          dsimp only
          let iso := grassmannLinkIso (embed U) (hembed_dim U) (Nat.sub_le k 1)
          let L' := iso.symm W
          have hAdj : (grassmannGraph F V k).Adj L L'.1 := by
            have hUle : embed U ≤ L.subspace ⊓ L'.1.subspace := le_inf (hembed_le U) L'.2
            have hne : L'.1 ≠ L := fun hEq => hWne (by
              have : L' = ⟨L, hembed_le U⟩ := Subtype.ext hEq
              rw [← iso.apply_symm_apply W]
              exact congrArg iso this)
            have hlt : L.subspace ⊓ L'.1.subspace < L.subspace := by
              refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
              have hle : L.subspace ≤ L'.1.subspace := inf_eq_left.mp heq
              exact GrassmannVertex.ext (Submodule.eq_of_le_of_finrank_eq hle
                (L.finrank_eq.trans L'.1.finrank_eq.symm)).symm
            have h1 : k - 1 ≤ Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) := by
              rw [← hembed_dim U]
              exact Submodule.finrank_mono hUle
            have h2 : Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) < k := by
              have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
              rw [L.finrank_eq] at hlt'
              exact hlt'
            change Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) + 1 = k
            omega
          have hUle : embed U ≤ L.subspace ⊓ L'.1.subspace := le_inf (hembed_le U) L'.2
          have hne : L'.1 ≠ L := (grassmannGraph F V k).ne_of_adj hAdj |>.symm
          have hlt : L.subspace ⊓ L'.1.subspace < L.subspace := by
            refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
            have hle : L.subspace ≤ L'.1.subspace := inf_eq_left.mp heq
            exact GrassmannVertex.ext (Submodule.eq_of_le_of_finrank_eq hle
              (L.finrank_eq.trans L'.1.finrank_eq.symm)).symm
          have hinf_eq : embed U = L.subspace ⊓ L'.1.subspace := by
            apply Submodule.eq_of_le_of_finrank_eq hUle
            have h1 := Submodule.finrank_mono hUle
            have h2 : Module.finrank F ↥(L.subspace ⊓ L'.1.subspace) < k := by
              have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
              rw [L.finrank_eq] at hlt'
              exact hlt'
            rw [hembed_dim U] at h1 ⊢
            omega
          have hUeq : mkU L'.1 hAdj = U := by
            apply GrassmannVertex.ext
            change (L.subspace ⊓ L'.1.subspace).comap L.subspace.subtype = U.subspace
            rw [← hinf_eq]
            exact Submodule.comap_map_eq_of_injective L.subspace.injective_subtype _
          refine Sigma.ext hUeq ?_
          apply heq_fiber hUeq
          have hW : iso L' = W := iso.apply_symm_apply W
          have hsub : ∀ (U' : GrassmannVertex F L.subspace (k - 1)) (hEq : U' = U)
              (hmem : embed U' ≤ L'.1.subspace),
              hEq ▸ (grassmannLinkIso (embed U') (hembed_dim U') (Nat.sub_le k 1)
                ⟨L'.1, hmem⟩) = W := by
            intro U' hEq hmem
            subst hEq
            exact hW
          exact hsub (mkU L'.1 hAdj) hUeq (hmkU_le L'.1 hAdj) }
    have hfinQuot (U : GrassmannVertex F L.subspace (k - 1)) : Finite (V ⧸ embed U) :=
      Finite.of_surjective _ (embed U).mkQ_surjective
    have hFintypeFiber (U : GrassmannVertex F L.subspace (k - 1)) :
        Fintype {W : GrassmannVertex F (V ⧸ embed U) (k - (k - 1)) // W ≠ lQuot U} := by
      have : Finite (V ⧸ embed U) := hfinQuot U
      exact Fintype.ofFinite _
    rw [Fintype.card_congr equiv, Fintype.card_sigma]
    have hfiber (U : GrassmannVertex F L.subspace (k - 1)) :
        Fintype.card {W : GrassmannVertex F (V ⧸ embed U) (k - (k - 1)) // W ≠ lQuot U} =
          Fintype.card F * qNat (Fintype.card F) (Module.finrank F V - k) := by
      have : Finite (V ⧸ embed U) := hfinQuot U
      have hk1 : k - (k - 1) = 1 := by omega
      have hqdim : Module.finrank F (V ⧸ embed U) = Module.finrank F V - k + 1 := by
        have h := Submodule.finrank_quotient_add_finrank (embed U)
        rw [hembed_dim U] at h
        omega
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      let e1 : GrassmannVertex F (V ⧸ embed U) (k - (k - 1)) ≃
          GrassmannVertex F (V ⧸ embed U) 1 :=
        { toFun := fun W => ⟨W.subspace, W.finrank_eq.trans hk1⟩
          invFun := fun W => ⟨W.subspace, W.finrank_eq.trans hk1.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e1, card_grassmannVertex_one, hqdim, qNat_succ_sub_one]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hLcard : Fintype.card (GrassmannVertex F L.subspace (k - 1)) =
        qNat (Fintype.card F) k := by
      have hsub := card_grassmannVertex_sub_one (F := F) (V := L.subspace)
        (by rw [L.finrank_eq]; exact hkpos)
      simpa only [L.finrank_eq] using hsub
    rw [hLcard]
    ring

/-! ### Exact graph distance and connectivity -/

private theorem finrank_inf_le_of_grassmannAdj [FiniteDimensional F V]
    {A B C : GrassmannVertex F V k} (hAB : (grassmannGraph F V k).Adj A B) :
    Module.finrank F ↥(B.subspace ⊓ C.subspace) ≤
      Module.finrank F ↥(A.subspace ⊓ C.subspace) + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (A.subspace ⊓ B.subspace)
    (B.subspace ⊓ C.subspace)
  have hsup_le : (A.subspace ⊓ B.subspace) ⊔ (B.subspace ⊓ C.subspace) ≤ B.subspace :=
    sup_le inf_le_right inf_le_left
  have hsup_dim :
      Module.finrank F ↥((A.subspace ⊓ B.subspace) ⊔ (B.subspace ⊓ C.subspace)) ≤ k := by
    have hmono := Submodule.finrank_mono hsup_le
    rw [B.finrank_eq] at hmono
    exact hmono
  have hinf_le : (A.subspace ⊓ B.subspace) ⊓ (B.subspace ⊓ C.subspace) ≤ A.subspace ⊓ C.subspace :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have hinf_dim :
      Module.finrank F ↥((A.subspace ⊓ B.subspace) ⊓ (B.subspace ⊓ C.subspace)) ≤
        Module.finrank F ↥(A.subspace ⊓ C.subspace) :=
    Submodule.finrank_mono hinf_le
  change Module.finrank F ↥(A.subspace ⊓ B.subspace) + 1 = k at hAB
  omega

private theorem sub_finrank_inf_le_walk_length [FiniteDimensional F V]
    {L₁ L₂ : GrassmannVertex F V k} (p : (grassmannGraph F V k).Walk L₁ L₂) :
    k - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) ≤ p.length := by
  induction p with
  | nil =>
    rename_i L
    rw [inf_idem, L.finrank_eq]
    simp
  | cons h p' ih =>
    rename_i A B C
    have hstep := finrank_inf_le_of_grassmannAdj h (C := C)
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_walk_of_sub_finrank_inf [FiniteDimensional F V] :
    ∀ (d : ℕ) (L₁ L₂ : GrassmannVertex F V k),
      k - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) = d →
      ∃ p : (grassmannGraph F V k).Walk L₁ L₂, p.length = d
  | 0, L₁, L₂, hd => by
    have hle : Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) ≤ k := by
      have hmono := Submodule.finrank_mono (inf_le_left (a := L₁.subspace) (b := L₂.subspace))
      rw [L₁.finrank_eq] at hmono
      exact hmono
    have heq : Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) = k := by omega
    have h1 : L₁.subspace ⊓ L₂.subspace = L₁.subspace :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans L₁.finrank_eq.symm)
    have h2 : L₁.subspace ⊓ L₂.subspace = L₂.subspace :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans L₂.finrank_eq.symm)
    have hL : L₁ = L₂ := GrassmannVertex.ext (h1.symm.trans h2)
    subst hL
    exact ⟨.nil, rfl⟩
  | d + 1, L₁, L₂, hd => by
    have hlt : Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) < k := by omega
    have hnotle : ¬ L₂.subspace ≤ L₁.subspace := by
      intro hle
      have hinf : L₁.subspace ⊓ L₂.subspace = L₂.subspace := inf_eq_right.mpr hle
      rw [hinf, L₂.finrank_eq] at hlt
      omega
    obtain ⟨v₂, hv₂L₂, hv₂nL₁⟩ : ∃ v₂ ∈ L₂.subspace, v₂ ∉ L₁.subspace :=
      Set.not_subset.mp hnotle
    let I : Submodule F L₁.subspace := (L₁.subspace ⊓ L₂.subspace).comap L₁.subspace.subtype
    have hImap : I.map L₁.subspace.subtype = L₁.subspace ⊓ L₂.subspace := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    have hIdim : Module.finrank F I = Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) := by
      rw [← hImap, Submodule.finrank_map_subtype_eq]
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl I
    have hCdim : Module.finrank F C = d + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq I C
      rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
        L₁.finrank_eq, hIdim] at hsum
      omega
    obtain ⟨Hc⟩ := nonempty_grassmannVertex_of_le (F := F) (V := C) (k := d) (by omega)
    let Hc' : Submodule F L₁.subspace := Hc.subspace.map C.subtype
    have hHc'dim : Module.finrank F Hc' = d := by
      rw [Submodule.finrank_map_subtype_eq, Hc.finrank_eq]
    have hdisjIC : Disjoint I Hc' := by
      rw [Submodule.disjoint_def]
      intro z hzI hzHc'
      rcases Submodule.mem_map.mp hzHc' with ⟨y, _, rfl⟩
      exact Submodule.disjoint_def.mp hC.disjoint y.1 hzI y.2
    let H : Submodule F V := (I ⊔ Hc').map L₁.subspace.subtype
    have hHdim : Module.finrank F H = k - 1 := by
      rw [Submodule.finrank_map_subtype_eq]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq I Hc'
      rw [hdisjIC.eq_bot, finrank_bot, add_zero, hIdim, hHc'dim] at hsum
      omega
    have hHleL₁ : H ≤ L₁.subspace := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hIleH : L₁.subspace ⊓ L₂.subspace ≤ H := by
      rw [← hImap]
      exact Submodule.map_mono le_sup_left
    have hv₂nH : v₂ ∉ H := fun h => hv₂nL₁ (hHleL₁ h)
    have hv₂ne : v₂ ≠ 0 := fun h0 => hv₂nL₁ (h0 ▸ L₁.subspace.zero_mem)
    have hdisjHv₂ : Disjoint H (Submodule.span F {v₂}) := by
      rw [Submodule.disjoint_def]
      intro x hxH hxv
      rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have : v₂ ∈ H := by
          have hmul := H.smul_mem c⁻¹ hxH
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmul
        exact hv₂nH this
    let L' : GrassmannVertex F V k :=
      ⟨H ⊔ Submodule.span F {v₂}, by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span F {v₂})
        rw [hdisjHv₂.eq_bot, finrank_bot, add_zero, hHdim, finrank_span_singleton hv₂ne] at hsum
        omega⟩
    have hAdj : (grassmannGraph F V k).Adj L₁ L' := by
      have hHleInf : H ≤ L₁.subspace ⊓ L'.subspace := le_inf hHleL₁ le_sup_left
      have hne : L₁.subspace ⊓ L'.subspace ≠ L₁.subspace := by
        intro heq
        have hle : L₁.subspace ≤ L'.subspace := inf_eq_left.mp heq
        have hL'eq : L₁.subspace = L'.subspace :=
          Submodule.eq_of_le_of_finrank_eq hle (L₁.finrank_eq.trans L'.finrank_eq.symm)
        exact hv₂nL₁ (hL'eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂))
      have h1 : k - 1 ≤ Module.finrank F ↥(L₁.subspace ⊓ L'.subspace) := by
        rw [← hHdim]
        exact Submodule.finrank_mono hHleInf
      have h2 : Module.finrank F ↥(L₁.subspace ⊓ L'.subspace) < k := by
        have hlt' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
        rw [L₁.finrank_eq] at hlt'
        exact hlt'
      change Module.finrank F ↥(L₁.subspace ⊓ L'.subspace) + 1 = k
      omega
    have hsub_le :
        (L₁.subspace ⊓ L₂.subspace) ⊔ Submodule.span F {v₂} ≤ L'.subspace ⊓ L₂.subspace :=
      sup_le (le_inf (hIleH.trans le_sup_left) inf_le_right)
        (le_inf le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂L₂)))
    have hdisjInf : Disjoint (L₁.subspace ⊓ L₂.subspace) (Submodule.span F {v₂}) :=
      hdisjHv₂.mono_left hIleH
    have hdim_ge :
        Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 ≤
          Module.finrank F ↥(L'.subspace ⊓ L₂.subspace) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L₁.subspace ⊓ L₂.subspace)
        (Submodule.span F {v₂})
      rw [hdisjInf.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₂ne] at hsum
      rw [← hsum]
      exact Submodule.finrank_mono hsub_le
    have hdim_le := finrank_inf_le_of_grassmannAdj hAdj (C := L₂)
    have hd' : k - Module.finrank F ↥(L'.subspace ⊓ L₂.subspace) = d := by omega
    obtain ⟨p', hp'⟩ := exists_walk_of_sub_finrank_inf d L' L₂ hd'
    exact ⟨SimpleGraph.Walk.cons hAdj p', by simp [hp']⟩

/-- Every two vertices of `grassmannGraph F V k` are connected by a walk. -/
theorem grassmannGraph_reachable [FiniteDimensional F V] (L₁ L₂ : GrassmannVertex F V k) :
    (grassmannGraph F V k).Reachable L₁ L₂ := by
  obtain ⟨p, _⟩ := exists_walk_of_sub_finrank_inf
    (k - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace)) L₁ L₂ rfl
  exact ⟨p⟩

/-- **Connectivity of the Grassmann graph**: `grassmannGraph F V k` is connected whenever
`k ≤ finrank F V`. -/
theorem grassmannGraph_connected [FiniteDimensional F V] (hk : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).Connected where
  preconnected := grassmannGraph_reachable
  nonempty := nonempty_grassmannVertex_of_le hk

/-- **Exact graph distance in the Grassmann graph**: the shortest-path distance between `L₁` and
`L₂` is `k - finrank (L₁ ⊓ L₂)`. -/
theorem grassmannGraph_dist_eq [FiniteDimensional F V] (L₁ L₂ : GrassmannVertex F V k) :
    (grassmannGraph F V k).dist L₁ L₂ = k - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_sub_finrank_inf
      (k - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace)) L₁ L₂ rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (grassmannGraph_reachable L₁ L₂).exists_walk_length_eq_dist
    exact hp ▸ sub_finrank_inf_le_walk_length p

/-- The diameter of `grassmannGraph F V k` is at most `min k (finrank F V - k)`. -/
theorem grassmannGraph_dist_le_min [FiniteDimensional F V] (L₁ L₂ : GrassmannVertex F V k) :
    (grassmannGraph F V k).dist L₁ L₂ ≤ min k (Module.finrank F V - k) := by
  rw [grassmannGraph_dist_eq, le_min_iff]
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.subspace L₂.subspace
  have hsup : Module.finrank F ↥(L₁.subspace ⊔ L₂.subspace) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  rw [L₁.finrank_eq, L₂.finrank_eq] at hsum
  omega

/-! ### Transitivity under `GL(V)` -/

/-- `GL(V)` acts transitively on vertices of `grassmannGraph F V k`. -/
theorem grassmannGraph_vertexTransitive [FiniteDimensional F V] (L₁ L₂ : GrassmannVertex F V k) :
    ∃ e : V ≃ₗ[F] V, GrassmannVertex.mapEquiv e L₁ = L₂ := by
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl L₁.subspace
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl L₂.subspace
  have hCdim : Module.finrank F C₁ = Module.finrank F C₂ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L₁.subspace C₁
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq L₂.subspace C₂
    rw [hC₁.codisjoint.eq_top, hC₁.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      L₁.finrank_eq] at h1
    rw [hC₂.codisjoint.eq_top, hC₂.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      L₂.finrank_eq] at h2
    omega
  let eL : L₁.subspace ≃ₗ[F] L₂.subspace :=
    LinearEquiv.ofFinrankEq _ _ (L₁.finrank_eq.trans L₂.finrank_eq.symm)
  let eC : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq _ _ hCdim
  let e : V ≃ₗ[F] V :=
    (Submodule.prodEquivOfIsCompl L₁.subspace C₁ hC₁).symm.trans
      ((LinearEquiv.prodCongr eL eC).trans (Submodule.prodEquivOfIsCompl L₂.subspace C₂ hC₂))
  have heL (x : L₁.subspace) : e x.1 = (eL x).1 := by
    have harg : (Submodule.prodEquivOfIsCompl L₁.subspace C₁ hC₁).symm x.1 = (x, 0) :=
      L₁.subspace.prodEquivOfIsCompl_symm_apply_left C₁ hC₁ x
    simp only [e, LinearEquiv.trans_apply, harg, LinearEquiv.prodCongr_apply, map_zero]
    change (eL x).1 + (0 : C₂).1 = (eL x).1
    simp
  refine ⟨e, GrassmannVertex.ext ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e x ∈ L₂.subspace
    rw [heL ⟨x, hx⟩]
    exact (eL ⟨x, hx⟩).2
  · intro hy
    refine ⟨(eL.symm ⟨y, hy⟩ : V), (eL.symm ⟨y, hy⟩).2, ?_⟩
    change e (eL.symm ⟨y, hy⟩ : V) = y
    rw [heL (eL.symm ⟨y, hy⟩)]
    simp

/-- Decompose `V` relative to an adjacent pair `(L₁, L₂)` in `grassmannGraph F V k` via a linear
equivalence `((L₁ ⊓ L₂) × F × F) × C ≃ₗ[F] V` carrying `(u, a, 0, 0)` onto `L₁` and
`(u, 0, b, 0)` onto `L₂`. -/
private theorem exists_adj_basis_equiv [FiniteDimensional F V]
    {L₁ L₂ : GrassmannVertex F V k} (hAdj : (grassmannGraph F V k).Adj L₁ L₂) :
    ∃ (C : Submodule F V)
      (φ : ((↥(L₁.subspace ⊓ L₂.subspace) × F × F) × C) ≃ₗ[F] V),
      Module.finrank F C = Module.finrank F V - (k + 1) ∧
      (∀ x : V, x ∈ L₁.subspace ↔
        ∃ (u : ↥(L₁.subspace ⊓ L₂.subspace)) (a : F), φ ((u, a, 0), 0) = x) ∧
      (∀ x : V, x ∈ L₂.subspace ↔
        ∃ (u : ↥(L₁.subspace ⊓ L₂.subspace)) (b : F), φ ((u, 0, b), 0) = x) := by
  change Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = k at hAdj
  have h1 : ¬ L₁.subspace ≤ L₁.subspace ⊓ L₂.subspace := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [L₁.finrank_eq] at this
    omega
  have h2 : ¬ L₂.subspace ≤ L₁.subspace ⊓ L₂.subspace := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [L₂.finrank_eq] at this
    omega
  obtain ⟨v₁, hv₁L₁, hv₁nI⟩ := Set.not_subset.mp h1
  obtain ⟨v₂, hv₂L₂, hv₂nI⟩ := Set.not_subset.mp h2
  have hv₁ne : v₁ ≠ 0 := fun h0 => hv₁nI (h0 ▸ (L₁.subspace ⊓ L₂.subspace).zero_mem)
  have hv₂ne : v₂ ≠ 0 := fun h0 => hv₂nI (h0 ▸ (L₁.subspace ⊓ L₂.subspace).zero_mem)
  have hv₂nL₁ : v₂ ∉ L₁.subspace := fun h => hv₂nI ⟨h, hv₂L₂⟩
  have hdisj1 : Disjoint (L₁.subspace ⊓ L₂.subspace) (Submodule.span F {v₁}) := by
    rw [Submodule.disjoint_def]
    intro x hxI hxv
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have := (L₁.subspace ⊓ L₂.subspace).smul_mem c⁻¹ hxI
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hv₁nI this
  have hdisj2 : Disjoint (L₁.subspace ⊓ L₂.subspace) (Submodule.span F {v₂}) := by
    rw [Submodule.disjoint_def]
    intro x hxI hxv
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have := (L₁.subspace ⊓ L₂.subspace).smul_mem c⁻¹ hxI
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hv₂nI this
  have hdisjL₁v₂ : Disjoint L₁.subspace (Submodule.span F {v₂}) := by
    rw [Submodule.disjoint_def]
    intro x hxL₁ hxv
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have := L₁.subspace.smul_mem c⁻¹ hxL₁
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hv₂nL₁ this
  have hL₁eq : L₁.subspace = (L₁.subspace ⊓ L₂.subspace) ⊔ Submodule.span F {v₁} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁L₁)))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L₁.subspace ⊓ L₂.subspace)
      (Submodule.span F {v₁})
    rw [hdisj1.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₁ne] at hsum
    rw [L₁.finrank_eq]
    omega
  have hL₂eq : L₂.subspace = (L₁.subspace ⊓ L₂.subspace) ⊔ Submodule.span F {v₂} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂L₂)))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L₁.subspace ⊓ L₂.subspace)
      (Submodule.span F {v₂})
    rw [hdisj2.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₂ne] at hsum
    rw [L₂.finrank_eq]
    omega
  have hsupDim : Module.finrank F ↥(L₁.subspace ⊔ L₂.subspace) = k + 1 :=
    grassmannGraph_adj_iff_finrank_sup.mp hAdj
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (L₁.subspace ⊔ L₂.subspace)
  have hCdim : Module.finrank F C = Module.finrank F V - (k + 1) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L₁.subspace ⊔ L₂.subspace) C
    rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      hsupDim] at hsum
    omega
  let f : ((↥(L₁.subspace ⊓ L₂.subspace) × F × F) × C) →ₗ[F] V :=
    { toFun := fun ((u, a, b), c) => u.1 + a • v₁ + b • v₂ + c.1
      map_add' := fun ((u₁, a₁, b₁), c₁) ((u₂, a₂, b₂), c₂) => by
        simp only [Submodule.coe_add, add_smul]
        abel
      map_smul' := fun r ((u, a, b), c) => by
        simp only [Prod.smul_mk, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
          smul_add, mul_smul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨u, a, b⟩, c⟩ h0
    have hmemSup : u.1 + a • v₁ + b • v₂ ∈ L₁.subspace ⊔ L₂.subspace := by
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · exact L₁.subspace.add_mem u.2.1 (L₁.subspace.smul_mem a hv₁L₁)
      · exact L₂.subspace.smul_mem b hv₂L₂
    have hc0 : c.1 = 0 := by
      have hneg : -c.1 = u.1 + a • v₁ + b • v₂ := by
        change u.1 + a • v₁ + b • v₂ + c.1 = 0 at h0
        exact (eq_neg_of_add_eq_zero_left h0).symm
      have hnegC : -c.1 ∈ C := C.neg_mem c.2
      have h0neg : -c.1 = 0 := Submodule.disjoint_def.mp hC.disjoint (-c.1) (hneg ▸ hmemSup) hnegC
      exact neg_eq_zero.mp h0neg
    have h3 : u.1 + a • v₁ + b • v₂ = 0 := by
      change u.1 + a • v₁ + b • v₂ + c.1 = 0 at h0
      simpa [hc0] using h0
    have hb0 : b = 0 := by
      have hmemL₁ : u.1 + a • v₁ ∈ L₁.subspace :=
        L₁.subspace.add_mem u.2.1 (L₁.subspace.smul_mem a hv₁L₁)
      have hneg : -(b • v₂) = u.1 + a • v₁ := (eq_neg_of_add_eq_zero_left h3).symm
      have hnegS : -(b • v₂) ∈ Submodule.span F {v₂} :=
        Submodule.neg_mem _ (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v₂))
      have hbv0 : -(b • v₂) = 0 :=
        Submodule.disjoint_def.mp hdisjL₁v₂ _ (hneg ▸ hmemL₁) hnegS
      exact (smul_eq_zero.mp (neg_eq_zero.mp hbv0)).resolve_right hv₂ne
    have h2' : u.1 + a • v₁ = 0 := by simpa [hb0] using h3
    have ha0 : a = 0 := by
      have hneg : -(a • v₁) = u.1 := (eq_neg_of_add_eq_zero_left h2').symm
      have hnegS : -(a • v₁) ∈ Submodule.span F {v₁} :=
        Submodule.neg_mem _ (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v₁))
      have hav0 : -(a • v₁) = 0 :=
        Submodule.disjoint_def.mp hdisj1 _ (hneg ▸ u.2) hnegS
      exact (smul_eq_zero.mp (neg_eq_zero.mp hav0)).resolve_right hv₁ne
    have hu0 : u.1 = 0 := by simpa [ha0] using h2'
    ext <;> simp [hu0, ha0, hb0, hc0]
  have hdimEq :
      Module.finrank F ((↥(L₁.subspace ⊓ L₂.subspace) × F × F) × C) = Module.finrank F V := by
    have hle : k + 1 ≤ Module.finrank F V := hsupDim ▸ Submodule.finrank_le _
    simp only [Module.finrank_prod, Module.finrank_self, hCdim]
    omega
  have hfsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimEq).mp hfinj
  let φ := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨C, φ, hCdim, ?_, ?_⟩
  · intro x
    have hxIff : x ∈ L₁.subspace ↔ x ∈ (L₁.subspace ⊓ L₂.subspace) ⊔ Submodule.span F {v₁} :=
      SetLike.ext_iff.mp hL₁eq x
    rw [hxIff, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
      refine ⟨⟨u, hu⟩, a, ?_⟩
      change u + a • v₁ + (0 : F) • v₂ + (0 : C).1 = u + a • v₁
      simp
    · rintro ⟨u, a, rfl⟩
      refine ⟨u.1, u.2, a • v₁, Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v₁), ?_⟩
      change u.1 + a • v₁ = u.1 + a • v₁ + (0 : F) • v₂ + (0 : C).1
      simp
  · intro x
    have hxIff : x ∈ L₂.subspace ↔ x ∈ (L₁.subspace ⊓ L₂.subspace) ⊔ Submodule.span F {v₂} :=
      SetLike.ext_iff.mp hL₂eq x
    rw [hxIff, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      refine ⟨⟨u, hu⟩, b, ?_⟩
      change u + (0 : F) • v₁ + b • v₂ + (0 : C).1 = u + b • v₂
      simp
    · rintro ⟨u, b, rfl⟩
      refine ⟨u.1, u.2, b • v₂, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v₂), ?_⟩
      change u.1 + b • v₂ = u.1 + (0 : F) • v₁ + b • v₂ + (0 : C).1
      simp

/-- **Arc-transitivity of the Grassmann graph**: `GL(V)` acts transitively on ordered adjacent
pairs `(L₁, L₂)` of `grassmannGraph F V k`. -/
theorem grassmannGraph_arcTransitive [FiniteDimensional F V]
    {L₁ L₂ M₁ M₂ : GrassmannVertex F V k}
    (hL : (grassmannGraph F V k).Adj L₁ L₂) (hM : (grassmannGraph F V k).Adj M₁ M₂) :
    ∃ e : V ≃ₗ[F] V,
      GrassmannVertex.mapEquiv e L₁ = M₁ ∧ GrassmannVertex.mapEquiv e L₂ = M₂ := by
  obtain ⟨C_L, φ_L, hCLdim, hL₁, hL₂⟩ := exists_adj_basis_equiv hL
  obtain ⟨C_M, φ_M, hCMdim, hM₁, hM₂⟩ := exists_adj_basis_equiv hM
  have hIdim : Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) =
      Module.finrank F ↥(M₁.subspace ⊓ M₂.subspace) := by
    change Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = k at hL
    change Module.finrank F ↥(M₁.subspace ⊓ M₂.subspace) + 1 = k at hM
    omega
  let eI : ↥(L₁.subspace ⊓ L₂.subspace) ≃ₗ[F] ↥(M₁.subspace ⊓ M₂.subspace) :=
    LinearEquiv.ofFinrankEq _ _ hIdim
  let eC : C_L ≃ₗ[F] C_M := LinearEquiv.ofFinrankEq _ _ (hCLdim.trans hCMdim.symm)
  let eMid := LinearEquiv.prodCongr
    (LinearEquiv.prodCongr eI (LinearEquiv.refl F (F × F))) eC
  let e : V ≃ₗ[F] V := φ_L.symm.trans (eMid.trans φ_M)
  refine ⟨e, GrassmannVertex.ext ?_, GrassmannVertex.ext ?_⟩
  · ext y
    rw [hM₁]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, a, rfl⟩ := (hL₁ x).mp hx
      refine ⟨eI u, a, ?_⟩
      simp [e, eMid]
    · rintro ⟨u', a, rfl⟩
      refine ⟨φ_L ((eI.symm u', a, 0), 0), (hL₁ _).mpr ⟨eI.symm u', a, rfl⟩, ?_⟩
      simp [e, eMid]
  · ext y
    rw [hM₂]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, b, rfl⟩ := (hL₂ x).mp hx
      refine ⟨eI u, b, ?_⟩
      simp [e, eMid]
    · rintro ⟨u', b, rfl⟩
      refine ⟨φ_L ((eI.symm u', 0, b), 0), (hL₂ _).mpr ⟨eI.symm u', b, rfl⟩, ?_⟩
      simp [e, eMid]

end GrassmannGraphTheory

end Cslib.PCP
