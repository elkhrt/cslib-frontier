module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.DicksonNormalForm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boyar--Find Quadratic-Gate Equivalence over `𝔽₂`

This module proves the Boyar--Find quadratic-gate decomposability theorem over `𝔽₂`: whenever two
Boolean functions `u, v : BoolANF ι` of algebraic degree at most `2` have product `u * v` of
algebraic degree at most `2`, the quadratic part `π₂(u * v)` equals a `ZMod 2`-linear
combination of `π₂(u)` and `π₂(v)` plus a single decomposable `2`-form `ℓ ∧ m`.

This provides an unconditional proof under standard Lean axioms of the quadratic-gate
decomposability equivalence over `𝔽₂`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.quadPart_mul_of_degLe_two`:
  Boyar--Find quadratic-gate
  decomposability theorem over `𝔽₂`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset Cslib.BitString

namespace BoolANF

section BoyarFindEquivalence

variable {ι : Type*}

private theorem zmod2_add_self3 (a : ZMod 2) : a + a = 0 := by revert a; decide
private theorem zmod2_eq_one_of_ne_zero3 {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by revert a ha; decide
private theorem zmod2_eq_of_add_eq_zero3 {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private def IsDecompMod [DecidableEq ι] (u v : BoolANF ι) : Prop :=
  ∃ (a b : ZMod 2) (ℓ m : ι → ZMod 2),
    quadPart (u * v) = a • quadPart u + b • quadPart v + wedge (linForm ℓ) (linForm m)

private theorem isDecompMod_symm [Finite ι] [DecidableEq ι] {u v : BoolANF ι}
    (h : IsDecompMod u v) : IsDecompMod v u := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a, b, ℓ, m, heq⟩ := h
  refine ⟨b, a, ℓ, m, ?_⟩
  rw [mul_comm, heq, add_comm (a • quadPart u)]

private theorem isDecompMod_of_transAut [DecidableEq ι]
    {u v : BoolANF ι} (hu : u ∈ degLe ι 2) (hv : v ∈ degLe ι 2) (huv : u * v ∈ degLe ι 2)
    [Fintype ι] (c : ι → ZMod 2)
    (h : IsDecompMod (transAut c u) (transAut c v)) : IsDecompMod u v := by
  obtain ⟨a, b, ℓ, m, heq⟩ := h
  refine ⟨a, b, ℓ, m, ?_⟩
  rw [← map_mul, quadPart_transAut c huv, quadPart_transAut c hu, quadPart_transAut c hv] at heq
  exact heq

private theorem isDecompMod_of_linAut [DecidableEq ι]
    {u v : BoolANF ι} (hu : u ∈ degLe ι 2) (hv : v ∈ degLe ι 2) (huv : u * v ∈ degLe ι 2)
    [Fintype ι] (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2))
    (h : IsDecompMod (linAut A u) (linAut A v)) : IsDecompMod u v := by
  obtain ⟨a, b, ℓ, m, heq⟩ := h
  have h1 := congr_arg (fun f ↦ quadPart (linAut A.symm f)) heq
  rw [← map_mul] at h1
  have hcancel : ∀ f : BoolANF ι, f ∈ degLe ι 2 →
      quadPart (linAut A.symm (quadPart (linAut A f))) = quadPart f := by
    intro f hf
    rw [quadPart_linAut_eq A hf]
    have hq := quadPart_linAut_symm_cancel A.symm (homogPart_mem_homogSpace 2 f)
    simpa using hq
  simp only [map_add, map_smul] at h1
  rw [hcancel (u * v) huv, hcancel u hu, hcancel v hv, quadPart_linAut_wedge_linForm] at h1
  exact ⟨a, b, _, _, h1⟩

private theorem isDecompMod_of_quadPart_left_zero [Finite ι] [DecidableEq ι]
    {u v : BoolANF ι} (hu : u ∈ degLe ι 2) (hv : v ∈ degLe ι 2) (huv : u * v ∈ degLe ι 2)
    (hqu : quadPart u = 0) : IsDecompMod u v := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hu_aff : u ∈ affSpace ι := by
    rw [eq_const_add_linForm_add_quadPart hu, hqu, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace _)
  have hu_dec := eq_const_add_linForm_of_mem_affSpace hu_aff
  have hv_dec := eq_const_add_linForm_add_quadPart hv
  by_cases hℓ : linVec u = 0
  · refine ⟨0, u.coeff ∅, 0, 0, ?_⟩
    conv_lhs => rw [hu_dec, hℓ]
    rw [linForm_zero, add_zero, smul_mul_assoc, one_mul, map_smul]
    simp
  · have h3 : homogPart 3 (u * v) = 0 := by
      ext S
      simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro hS
      exact (mem_degLe_iff.mp huv) S (by omega)
    have htop := homogPart_mul_top hu_aff hv
    rw [h3] at htop
    have h1u : homogPart 1 u = linForm (linVec u) := by
      conv_lhs => rw [hu_dec]
      rw [map_add, map_smul, homogPart_eq_self_of_mem (linForm_mem_linSpace _)]
      have h1z : homogPart 1 (1 : BoolANF ι) = 0 := by
        ext S
        by_cases hS : S = ∅
        · subst hS; simp
        · simp [hS]
      simp [h1z]
    rw [h1u] at htop
    obtain ⟨w, hQv⟩ := exists_eq_wedge_of_wedge_linForm_eq_zero
      (homogPart_mem_homogSpace 2 v) hℓ htop.symm
    let L : BoolANF ι := linForm (linVec u)
    let W : BoolANF ι := linForm w
    let A : BoolANF ι := L * W + quadPart v
    have hA_aff : A ∈ affSpace ι := by
      have hLW : L * W ∈ degLe ι 2 :=
        mul_mem_degLe (linForm_mem_affSpace _) (linForm_mem_affSpace _)
      have hA_deg : A ∈ degLe ι 2 :=
        Submodule.add_mem _ hLW (homogSpace_le_degLe 2 (homogPart_mem_homogSpace 2 v))
      have hA_quad : quadPart A = 0 := by
        dsimp only [A]
        rw [map_add, quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _),
          homogPart_eq_self_of_mem (homogPart_mem_homogSpace 2 v), ← hQv, add_self]
      rw [eq_const_add_linForm_add_quadPart hA_deg, hA_quad, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace _)
    have hLQv : L * quadPart v = quadPart v + A + L * A := by
      have hQv_eq : quadPart v = L * W + A := by
        dsimp only [A]; rw [← add_assoc, add_self, zero_add]
      calc L * quadPart v = L * (L * W + A) := by rw [hQv_eq]
        _ = (L * L) * W + L * A := by ring
        _ = L * W + L * A := by rw [mul_self]
        _ = L * W + (A + A) + L * A := by rw [add_self, add_zero]
        _ = (L * W + A) + A + L * A := by abel
        _ = quadPart v + A + L * A := by rw [← hQv_eq]
    have hq_aff : ∀ f : BoolANF ι, f ∈ affSpace ι → quadPart f = 0 := by
      intro f hf
      ext S
      simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro hS
      exact (mem_degLe_iff.mp hf) S (by omega)
    have hq_LA : quadPart (L * A) = wedge L (linForm (linVec A)) := by
      have hAdec := eq_const_add_linForm_of_mem_affSpace hA_aff
      conv_lhs => rw [hAdec]
      rw [mul_add, map_add, mul_smul_comm, mul_one, map_smul,
        hq_aff L (linForm_mem_affSpace _), smul_zero, zero_add]
      exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
    have hq_LQv : quadPart (L * quadPart v) = quadPart v + wedge L (linForm (linVec A)) := by
      rw [hLQv, map_add, map_add, homogPart_eq_self_of_mem (homogPart_mem_homogSpace 2 v),
        hq_aff A hA_aff, add_zero, hq_LA]
    have hmul : u * v =
        u.coeff ∅ • v + (v.coeff ∅ • L + L * linForm (linVec v) + L * quadPart v) := by
      calc u * v = (u.coeff ∅ • (1 : BoolANF ι) + L) * v := by rw [← hu_dec]
        _ = u.coeff ∅ • v + L * v := by rw [add_mul, smul_mul_assoc, one_mul]
        _ = u.coeff ∅ • v +
              L * (v.coeff ∅ • (1 : BoolANF ι) + linForm (linVec v) + quadPart v) := by
          rw [← hv_dec]
        _ = u.coeff ∅ • v + (v.coeff ∅ • L + L * linForm (linVec v) + L * quadPart v) := by
          rw [mul_add, mul_add, mul_smul_comm, mul_one]
    refine ⟨0, u.coeff ∅ + 1, linVec u, linVec v + linVec A, ?_⟩
    rw [hmul, map_add, map_add, map_add, map_smul, map_smul, hq_aff L (linForm_mem_affSpace _),
      smul_zero, zero_add, quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _),
      hq_LQv, hqu, smul_zero, zero_add, add_smul, one_smul]
    simp only [L, linForm_add, map_add]
    abel

private theorem monomial_pair_mul_eq_smul [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {f : BoolANF ι} (hdeg : monomial {i, j} * f ∈ degLe ι 2) :
    monomial {i, j} * f = (monomial {i, j} * f).coeff {i, j} • monomial {i, j} := by
  ext S
  rw [smul_coeff, monomial_coeff]
  by_cases hS : S = {i, j}
  · subst hS; simp
  · simp only [hS, ↓reduceIte, mul_zero]
    by_cases hsub : ({i, j} : Finset ι) ⊆ S
    · have hgt : 2 < S.card := by
        have hlt : ({i, j} : Finset ι) ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hS⟩
        have hc := Finset.card_lt_card hlt
        rw [Finset.card_pair hij] at hc
        exact hc
      exact (mem_degLe_iff.mp hdeg) S hgt
    · rw [mul_coeff]
      apply Finset.sum_eq_zero
      intro T hT
      have hne : T ≠ {i, j} := fun h ↦ hsub (h ▸ Finset.mem_powerset.mp hT)
      simp [hne]

private theorem pair_ne_of_disjoint_elem [DecidableEq ι] {p₁ q₁ p₂ q₂ : ι}
    (h : (p₁ ≠ p₂ ∧ p₁ ≠ q₂) ∨ (q₁ ≠ p₂ ∧ q₁ ≠ q₂)) : ({p₁, q₁} : Finset ι) ≠ {p₂, q₂} := by
  intro heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : p₁ ∈ ({p₂, q₂} : Finset ι) := heq ▸ Finset.mem_insert_self p₁ {q₁}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim h1 h2
  · have hm : q₁ ∈ ({p₂, q₂} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim h1 h2

private theorem wedge_quad_quad_coeff [DecidableEq ι] {Q C : BoolANF ι}
    (hQ : Q ∈ homogSpace ι 2) {a b c d : ι}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (wedge Q C).coeff {a, b, c, d} =
      Q.coeff {a, b} * C.coeff {c, d} + Q.coeff {a, c} * C.coeff {b, d} +
      Q.coeff {a, d} * C.coeff {b, c} + Q.coeff {b, c} * C.coeff {a, d} +
      Q.coeff {b, d} * C.coeff {a, c} + Q.coeff {c, d} * C.coeff {a, b} := by
  rw [wedge_coeff]
  let S : Finset ι := {a, b, c, d}
  let pairs : Finset (Finset ι) := {{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}}
  have hsub : pairs ⊆ S.powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  rw [← Finset.sum_subset hsub]
  · have hm1 : ({a, b} : Finset ι) ∉ ({{a, c}, {a, d}, {b, c}, {b, d}, {c, d}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pair_ne_of_disjoint_elem (Or.inr ⟨hab.symm, hbc⟩),
        pair_ne_of_disjoint_elem (Or.inr ⟨hab.symm, hbd⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hab, hac⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hab, had⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hac, had⟩)⟩
    have hm2 : ({a, c} : Finset ι) ∉ ({{a, d}, {b, c}, {b, d}, {c, d}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pair_ne_of_disjoint_elem (Or.inr ⟨hac.symm, hcd⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hab, hac⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hab, had⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hac, had⟩)⟩
    have hm3 : ({a, d} : Finset ι) ∉ ({{b, c}, {b, d}, {c, d}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pair_ne_of_disjoint_elem (Or.inl ⟨hab, hac⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hab, had⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hac, had⟩)⟩
    have hm4 : ({b, c} : Finset ι) ∉ ({{b, d}, {c, d}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pair_ne_of_disjoint_elem (Or.inr ⟨hbc.symm, hcd⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨hbc, hbd⟩)⟩
    have hm5 : ({b, d} : Finset ι) ∉ ({{c, d}} : Finset _) := by
      simp only [Finset.mem_singleton]
      exact pair_ne_of_disjoint_elem (Or.inl ⟨hbc, hbd⟩)
    simp only [pairs]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    have hs1 : S \ {a, b} = {c, d} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hac.symm, hbc.symm]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [had.symm, hbd.symm]⟩
    have hs2 : S \ {a, c} = {b, d} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hbc]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [had.symm, hcd.symm]⟩
    have hs3 : S \ {a, d} = {b, c} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hbd]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hac.symm, hcd]⟩
    have hs4 : S \ {b, c} = {a, d} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hab, hac]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hbd.symm, hcd.symm]⟩
    have hs5 : S \ {b, d} = {a, c} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hab, had]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hbc.symm, hcd]⟩
    have hs6 : S \ {c, d} = {a, b} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hac, had]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [hbc, hbd]⟩
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    ring
  · intro T hT hnot
    by_cases h2 : T.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hsub' := Finset.mem_powerset.mp hT
      have hx : x ∈ S := hsub' (Finset.mem_insert_self x {y})
      have hy : y ∈ S := hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      exfalso
      apply hnot
      simp only [pairs, Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))))
      · exact absurd rfl hxy
    · simp [(mem_homogSpace_iff.mp hQ) T h2]

private theorem dicksonSum_coeff_pair [DecidableEq ι] {r : ℕ} (p : Fin (2 * r) ↪ ι)
    {x y : ι} :
    (∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}).coeff {x, y} =
      if ∃ t : Fin r, ({x, y} : Finset ι) = {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}
      then 1 else 0 := by
  rw [sum_coeff]
  by_cases hex : ∃ t : Fin r, ({x, y} : Finset ι) =
      {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}
  · simp only [hex, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ := hex
    rw [Finset.sum_eq_single t₀]
    · simp [ht₀]
    · intro t _ htt₀
      simp only [monomial_coeff, ite_eq_right_iff]
      intro heq
      exfalso
      rw [ht₀] at heq
      have hm : p ⟨2 * t₀.1, by omega⟩ ∈
          ({p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} : Finset ι) :=
        heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · have hval : 2 * t₀.1 = 2 * t.1 := congr_arg Fin.val (p.injective h1)
        exact htt₀ (Fin.ext (by omega))
      · have hval : 2 * t₀.1 = 2 * t.1 + 1 := congr_arg Fin.val (p.injective h2)
        omega
    · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
  · simp only [hex, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro t _
    have hne : ({x, y} : Finset ι) ≠ {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} :=
      fun h ↦ hex ⟨t, h⟩
    simp [hne]

private theorem wedge_dickson_eq_zero_support [DecidableEq ι] {r : ℕ} (hr : 2 ≤ r)
    (p : Fin (2 * r) ↪ ι) {C : BoolANF ι} (hC : C ∈ homogSpace ι 2)
    (hw : wedge (∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}) C = 0) :
    (∀ {a b : ι}, a ≠ b → (∀ idx, p idx ≠ a) ∨ (∀ idx, p idx ≠ b) → C.coeff {a, b} = 0) ∧
    (3 ≤ r → C = C.coeff {p ⟨0, by omega⟩, p ⟨1, by omega⟩} •
      ∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}) := by
  let Q := ∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩}
  have hp_ne : ∀ {m n : ℕ} (hm : m < 2 * r) (hn : n < 2 * r), m ≠ n →
      p ⟨m, hm⟩ ≠ p ⟨n, hn⟩ := by
    intro m n hm hn hmn h
    have hval : m = n := congr_arg Fin.val (p.injective h)
    exact hmn hval
  have hQ_homog : Q ∈ homogSpace ι 2 := by
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [mem_homogSpace_iff]
    intro S hS
    have hne_pair : p ⟨2 * t.1, by omega⟩ ≠ p ⟨2 * t.1 + 1, by omega⟩ := hp_ne _ _ (by omega)
    have hne : S ≠ {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} :=
      fun h ↦ hS (by rw [h, Finset.card_pair hne_pair])
    simp [hne]
  have hQ_zero_of_outside : ∀ {u v : ι}, (∀ idx, p idx ≠ u) → Q.coeff {u, v} = 0 := by
    intro u v hu
    rw [dicksonSum_coeff_pair]
    simp only [ite_eq_right_iff]
    rintro ⟨t, ht⟩
    exfalso
    have hm : u ∈ ({p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} : Finset ι) :=
      ht ▸ Finset.mem_insert_self u {v}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim (fun h ↦ hu _ h.symm) (fun h ↦ hu _ h.symm)
  have hQ_pair_eq : ∀ (t : Fin r),
      Q.coeff {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} = 1 := by
    intro t
    rw [dicksonSum_coeff_pair]
    simp only [ite_eq_left_iff, not_exists]
    intro h; exact absurd rfl (h t)
  have hQ_diff_pair : ∀ (i j : Fin (2 * r)), i.1 / 2 ≠ j.1 / 2 → Q.coeff {p i, p j} = 0 := by
    intro i j hij
    rw [dicksonSum_coeff_pair]
    simp only [ite_eq_right_iff]
    rintro ⟨t, ht⟩
    exfalso
    have hi : p i ∈ ({p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} : Finset ι) :=
      ht ▸ Finset.mem_insert_self _ _
    have hj : p j ∈ ({p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} : Finset ι) :=
      ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    have hi' : i.1 / 2 = t.1 := by
      rcases hi with h | h
      · have hv : i.1 = 2 * t.1 := congr_arg Fin.val (p.injective h); omega
      · have hv : i.1 = 2 * t.1 + 1 := congr_arg Fin.val (p.injective h); omega
    have hj' : j.1 / 2 = t.1 := by
      rcases hj with h | h
      · have hv : j.1 = 2 * t.1 := congr_arg Fin.val (p.injective h); omega
      · have hv : j.1 = 2 * t.1 + 1 := congr_arg Fin.val (p.injective h); omega
    omega
  have hsupp : ∀ {a b : ι}, a ≠ b →
      (∀ idx, p idx ≠ a) ∨ (∀ idx, p idx ≠ b) → C.coeff {a, b} = 0 := by
    intro a b hab hout
    wlog ha : ∀ idx, p idx ≠ a generalizing a b
    · have hb : ∀ idx, p idx ≠ b := hout.resolve_left ha
      rw [Finset.pair_comm]
      exact this hab.symm (Or.inl hb) hb
    have hex_t : ∃ t : Fin r, p ⟨2 * t.1, by omega⟩ ≠ b ∧ p ⟨2 * t.1 + 1, by omega⟩ ≠ b := by
      by_cases hb0 : p ⟨0, by omega⟩ = b ∨ p ⟨1, by omega⟩ = b
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · intro h
          rcases hb0 with h0 | h1
          · exact hp_ne (m := 2) (n := 0) (by omega) (by omega) (by omega) (h.trans h0.symm)
          · exact hp_ne (m := 2) (n := 1) (by omega) (by omega) (by omega) (h.trans h1.symm)
        · intro h
          rcases hb0 with h0 | h1
          · exact hp_ne (m := 3) (n := 0) (by omega) (by omega) (by omega) (h.trans h0.symm)
          · exact hp_ne (m := 3) (n := 1) (by omega) (by omega) (by omega) (h.trans h1.symm)
      · push Not at hb0
        exact ⟨⟨0, by omega⟩, hb0.1, hb0.2⟩
    obtain ⟨t, ht0, ht1⟩ := hex_t
    let x := p ⟨2 * t.1, by omega⟩
    let y := p ⟨2 * t.1 + 1, by omega⟩
    have hxy : x ≠ y := hp_ne _ _ (by omega)
    have hxa : x ≠ a := ha _
    have hya : y ≠ a := ha _
    have hw4 := congr_arg (fun f : BoolANF ι ↦ f.coeff {x, y, a, b}) hw
    rw [wedge_quad_quad_coeff hQ_homog hxy hxa ht0 hya ht1 hab, zero_coeff] at hw4
    have hQxa : Q.coeff {x, a} = 0 := by rw [Finset.pair_comm]; exact hQ_zero_of_outside ha
    have hQya : Q.coeff {y, a} = 0 := by rw [Finset.pair_comm]; exact hQ_zero_of_outside ha
    have hQab : Q.coeff {a, b} = 0 := hQ_zero_of_outside ha
    have hQxb : Q.coeff {x, b} = 0 := by
      by_cases hbin : ∃ idx, p idx = b
      · obtain ⟨idx, rfl⟩ := hbin
        have hne : (2 * t.1) / 2 ≠ idx.1 / 2 := by
          intro hdiv
          have : idx.1 = 2 * t.1 ∨ idx.1 = 2 * t.1 + 1 := by omega
          rcases this with h | h
          · exact ht0 (congr_arg p (Fin.ext h.symm))
          · exact ht1 (congr_arg p (Fin.ext h.symm))
        exact hQ_diff_pair ⟨2 * t.1, by omega⟩ idx hne
      · push Not at hbin
        rw [Finset.pair_comm]
        exact hQ_zero_of_outside hbin
    have hQyb : Q.coeff {y, b} = 0 := by
      by_cases hbin : ∃ idx, p idx = b
      · obtain ⟨idx, rfl⟩ := hbin
        have hne : (2 * t.1 + 1) / 2 ≠ idx.1 / 2 := by
          intro hdiv
          have : idx.1 = 2 * t.1 ∨ idx.1 = 2 * t.1 + 1 := by omega
          rcases this with h | h
          · exact ht0 (congr_arg p (Fin.ext h.symm))
          · exact ht1 (congr_arg p (Fin.ext h.symm))
        exact hQ_diff_pair ⟨2 * t.1 + 1, by omega⟩ idx hne
      · push Not at hbin
        rw [Finset.pair_comm]
        exact hQ_zero_of_outside hbin
    rw [hQ_pair_eq t, hQxa, hQya, hQab, hQxb, hQyb] at hw4
    simpa using hw4
  refine ⟨hsupp, ?_⟩
  intro hr3
  have hcross : ∀ (i j : Fin (2 * r)), i.1 / 2 ≠ j.1 / 2 → C.coeff {p i, p j} = 0 := by
    intro i j hij
    have hex_t : ∃ t : Fin r, t.1 ≠ i.1 / 2 ∧ t.1 ≠ j.1 / 2 := by
      by_cases h0 : 0 ≠ i.1 / 2 ∧ 0 ≠ j.1 / 2
      · exact ⟨⟨0, by omega⟩, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ i.1 / 2 ∧ 1 ≠ j.1 / 2
        · exact ⟨⟨1, by omega⟩, h1.1, h1.2⟩
        · have hne2i : 2 ≠ i.1 / 2 := by
            rcases not_and_or.mp h0 with hi0 | hj0 <;> rcases not_and_or.mp h1 with hi1 | hj1 <;>
              omega
          have hne2j : 2 ≠ j.1 / 2 := by
            rcases not_and_or.mp h0 with hi0 | hj0 <;> rcases not_and_or.mp h1 with hi1 | hj1 <;>
              omega
          exact ⟨⟨2, by omega⟩, hne2i, hne2j⟩
    obtain ⟨t, hti, htj⟩ := hex_t
    let x := p ⟨2 * t.1, by omega⟩
    let y := p ⟨2 * t.1 + 1, by omega⟩
    have hxy : x ≠ y := hp_ne _ _ (by omega)
    have hxi : x ≠ p i := hp_ne _ i.2 (by omega)
    have hxj : x ≠ p j := hp_ne _ j.2 (by omega)
    have hyi : y ≠ p i := hp_ne _ i.2 (by omega)
    have hyj : y ≠ p j := hp_ne _ j.2 (by omega)
    have hij' : p i ≠ p j := hp_ne i.2 j.2 (by omega)
    have hw4 := congr_arg (fun f : BoolANF ι ↦ f.coeff {x, y, p i, p j}) hw
    rw [wedge_quad_quad_coeff hQ_homog hxy hxi hxj hyi hyj hij', zero_coeff] at hw4
    rw [hQ_pair_eq t,
      hQ_diff_pair ⟨2 * t.1, by omega⟩ i (show (2 * t.1) / 2 ≠ i.1 / 2 by omega),
      hQ_diff_pair ⟨2 * t.1, by omega⟩ j (show (2 * t.1) / 2 ≠ j.1 / 2 by omega),
      hQ_diff_pair ⟨2 * t.1 + 1, by omega⟩ i (show (2 * t.1 + 1) / 2 ≠ i.1 / 2 by omega),
      hQ_diff_pair ⟨2 * t.1 + 1, by omega⟩ j (show (2 * t.1 + 1) / 2 ≠ j.1 / 2 by omega),
      hQ_diff_pair i j hij] at hw4
    simpa using hw4
  have hdiag : ∀ (t : Fin r),
      C.coeff {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} =
      C.coeff {p ⟨0, by omega⟩, p ⟨1, by omega⟩} := by
    intro t
    by_cases ht0 : t.1 = 0
    · congr 1; ext z; simp [ht0]
    · let a := p ⟨0, by omega⟩
      let b := p ⟨1, by omega⟩
      let c := p ⟨2 * t.1, by omega⟩
      let d := p ⟨2 * t.1 + 1, by omega⟩
      have hab : a ≠ b := hp_ne _ _ (by omega)
      have hac : a ≠ c := hp_ne _ _ (by omega)
      have had : a ≠ d := hp_ne _ _ (by omega)
      have hbc : b ≠ c := hp_ne _ _ (by omega)
      have hbd : b ≠ d := hp_ne _ _ (by omega)
      have hcd : c ≠ d := hp_ne _ _ (by omega)
      have hw4 := congr_arg (fun f : BoolANF ι ↦ f.coeff {a, b, c, d}) hw
      rw [wedge_quad_quad_coeff hQ_homog hab hac had hbc hbd hcd, zero_coeff] at hw4
      have hQ0 : Q.coeff {a, b} = 1 := hQ_pair_eq ⟨0, by omega⟩
      have hQt : Q.coeff {c, d} = 1 := hQ_pair_eq t
      rw [hQ0, hQt,
        hQ_diff_pair ⟨0, by omega⟩ ⟨2 * t.1, by omega⟩ (show 0 / 2 ≠ (2 * t.1) / 2 by omega),
        hQ_diff_pair ⟨0, by omega⟩ ⟨2 * t.1 + 1, by omega⟩
          (show 0 / 2 ≠ (2 * t.1 + 1) / 2 by omega),
        hQ_diff_pair ⟨1, by omega⟩ ⟨2 * t.1, by omega⟩ (show 1 / 2 ≠ (2 * t.1) / 2 by omega),
        hQ_diff_pair ⟨1, by omega⟩ ⟨2 * t.1 + 1, by omega⟩
          (show 1 / 2 ≠ (2 * t.1 + 1) / 2 by omega)] at hw4
      simp only [one_mul, zero_mul, add_zero] at hw4
      exact zmod2_eq_of_add_eq_zero3 hw4
  ext S
  by_cases h2 : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [smul_coeff]
    by_cases ha : ∃ i, p i = a
    · by_cases hb : ∃ j, p j = b
      · obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        by_cases hdiv : i.1 / 2 = j.1 / 2
        · have hij : i ≠ j := fun h ↦ hab (congr_arg p h)
          let t : Fin r := ⟨i.1 / 2, by omega⟩
          have ht_val : t.1 = i.1 / 2 := rfl
          have hset : ({p i, p j} : Finset ι) =
              {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} := by
            have hi : i.1 = 2 * t.1 ∨ i.1 = 2 * t.1 + 1 := by omega
            have hj : j.1 = 2 * t.1 ∨ j.1 = 2 * t.1 + 1 := by omega
            rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
            · exact absurd (Fin.ext (by omega)) hij
            · have hi_eq : i = ⟨2 * t.1, by omega⟩ := Fin.ext hi1
              have hj_eq : j = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext hj2
              exact congr_arg₂ (fun a b ↦ ({a, b} : Finset ι))
                (congr_arg p hi_eq) (congr_arg p hj_eq)
            · have hj_eq : j = ⟨2 * t.1, by omega⟩ := Fin.ext hj1
              have hi_eq : i = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext hi2
              rw [Finset.pair_comm (p i) (p j)]
              exact congr_arg₂ (fun a b ↦ ({a, b} : Finset ι))
                (congr_arg p hj_eq) (congr_arg p hi_eq)
            · exact absurd (Fin.ext (by omega)) hij
          rw [hset, hQ_pair_eq t, mul_one, hdiag t]
        · rw [hcross i j hdiv, hQ_diff_pair i j hdiv, mul_zero]
      · push Not at hb
        rw [hsupp hab (Or.inr hb), Finset.pair_comm a b, hQ_zero_of_outside hb, mul_zero]
    · push Not at ha
      rw [hsupp hab (Or.inl ha), hQ_zero_of_outside ha, mul_zero]
  · rw [(mem_homogSpace_iff.mp hC) S h2, smul_coeff, (mem_homogSpace_iff.mp hQ_homog) S h2,
      mul_zero]

private theorem transAut_linForm_coeff_singleton [Fintype ι] [DecidableEq ι]
    (s w : ι → ZMod 2) (k : ι) : (transAut s (linForm w)).coeff {k} = w k := by
  rw [linForm_eq_sum_var, map_sum, sum_coeff, Finset.sum_eq_single k]
  · rw [map_smul, transAut_var, smul_coeff, add_coeff, var_coeff, smul_coeff, one_coeff]
    simp [Finset.singleton_ne_empty]
  · intro j _ hjk
    rw [map_smul, transAut_var, smul_coeff, add_coeff, var_coeff, smul_coeff, one_coeff]
    have hne : ({k} : Finset ι) ≠ {j} := fun h ↦ hjk (Finset.singleton_injective h).symm
    simp [hne, Finset.singleton_ne_empty]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem transAut_monomial_pair_coeff_singleton [Fintype ι] [DecidableEq ι]
    (s : ι → ZMod 2) {a b : ι} (hab : a ≠ b) (k : ι) :
    (transAut s (monomial {a, b})).coeff {k} =
      (if k = a then s b else 0) + (if k = b then s a else 0) := by
  rw [monomial_pair_eq_var_mul_var, map_mul, transAut_var, transAut_var]
  have hexp : (var a + s a • (1 : BoolANF ι)) * (var b + s b • 1) =
      monomial {a, b} + s b • var a + s a • var b + (s a * s b) • 1 := by
    rw [monomial_pair_eq_var_mul_var]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one,
      one_mul, mul_comm (s b) (s a)]
    abel
  rw [hexp, add_coeff, add_coeff, add_coeff, smul_coeff, smul_coeff, smul_coeff,
    var_coeff, var_coeff, one_coeff, monomial_coeff]
  have hne1 : ({k} : Finset ι) ≠ {a, b} := fun h ↦ by
    have hc := congr_arg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hab] at hc; omega
  simp only [hne1, ↓reduceIte, zero_add, Finset.singleton_ne_empty, mul_zero, add_zero]
  have hka : ({k} : Finset ι) = {a} ↔ k = a :=
    ⟨fun h ↦ Finset.singleton_injective h, fun h ↦ by rw [h]⟩
  have hkb : ({k} : Finset ι) = {b} ↔ k = b :=
    ⟨fun h ↦ Finset.singleton_injective h, fun h ↦ by rw [h]⟩
  simp [hka, hkb]

private theorem powerset_singleton [DecidableEq ι] (a : ι) :
    ({a} : Finset ι).powerset = {∅, {a}} := by
  ext W
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hW
    by_cases h : a ∈ W
    · right; ext x
      exact ⟨fun hx ↦ hW hx, fun hx ↦ by rw [Finset.mem_singleton.mp hx]; exact h⟩
    · left; ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact h (Finset.mem_singleton.mp (hW hx) ▸ hx)
  · rintro (rfl | rfl)
    · exact Finset.empty_subset _
    · exact Finset.Subset.rfl

private theorem isDecompMod_rank_two [Finite ι] [DecidableEq ι]
    {u' v' : BoolANF ι} (hu' : u' ∈ degLe ι 2) (hv' : v' ∈ degLe ι 2) (huv' : u' * v' ∈ degLe ι 2)
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (hQu1 : quadPart u' = monomial {i₀, j₀}) :
    IsDecompMod u' v' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let shift : ι → ZMod 2 := Pi.single i₀ (u'.coeff {j₀}) + Pi.single j₀ (u'.coeff {i₀})
  refine isDecompMod_of_transAut hu' hv' huv' shift ?_
  set u'' := transAut shift u'
  set v'' := transAut shift v'
  have hu'' : u'' ∈ degLe ι 2 := transAut_mem_degLe shift hu'
  have hv'' : v'' ∈ degLe ι 2 := transAut_mem_degLe shift hv'
  have huv'' : u'' * v'' ∈ degLe ι 2 := by rw [← map_mul]; exact transAut_mem_degLe shift huv'
  have hQu'' : quadPart u'' = monomial {i₀, j₀} := by
    rw [quadPart_transAut shift hu', hQu1]
  have hcoeff_single : ∀ k : ι, u''.coeff {k} =
      u'.coeff {k} + (if k = i₀ then shift j₀ else 0) + (if k = j₀ then shift i₀ else 0) := by
    intro k
    have hu'_dec := eq_const_add_linForm_add_quadPart hu'
    change (transAut shift u').coeff {k} = _
    conv_lhs => rw [hu'_dec, hQu1]
    rw [map_add, map_add, map_smul, map_one, add_coeff, add_coeff, smul_coeff, one_coeff,
      transAut_linForm_coeff_singleton, transAut_monomial_pair_coeff_singleton shift hij k]
    simp only [Finset.singleton_ne_empty, ↓reduceIte, mul_zero, zero_add, linVec_apply, add_assoc]
  have hu''_i : u''.coeff {i₀} = 0 := by
    rw [hcoeff_single i₀]
    simp only [↓reduceIte, hij, add_zero, shift, Pi.add_apply, Pi.single_apply, hij.symm, zero_add]
    exact zmod2_add_self3 _
  have hu''_j : u''.coeff {j₀} = 0 := by
    rw [hcoeff_single j₀]
    simp only [hij.symm, ↓reduceIte, add_zero, shift, Pi.add_apply, Pi.single_apply, hij]
    exact zmod2_add_self3 _
  have hqm : quadPart (monomial {i₀, j₀}) = monomial {i₀, j₀} :=
    homogPart_eq_self_of_mem (by
      rw [mem_homogSpace_iff]
      intro S hS
      have hne : S ≠ {i₀, j₀} := fun h ↦ hS (by rw [h, Finset.card_pair hij])
      simp [hne])
  by_cases hL : linVec u'' = 0
  · have hu_eq : u'' = u''.coeff ∅ • (1 : BoolANF ι) + monomial {i₀, j₀} := by
      have := eq_const_add_linForm_add_quadPart hu''
      rwa [hL, linForm_zero, add_zero, hQu''] at this
    have hmv_deg : monomial {i₀, j₀} * v'' ∈ degLe ι 2 := by
      have hEq : monomial {i₀, j₀} * v'' = u'' * v'' + u''.coeff ∅ • v'' := by
        calc monomial {i₀, j₀} * v''
            = (u''.coeff ∅ • (1 : BoolANF ι) + monomial {i₀, j₀}) * v'' + u''.coeff ∅ • v'' := by
              rw [add_mul, smul_mul_assoc, one_mul, add_comm (u''.coeff ∅ • v''), add_assoc,
                add_self, add_zero]
          _ = u'' * v'' + u''.coeff ∅ • v'' := by rw [← hu_eq]
      rw [hEq]
      exact Submodule.add_mem _ huv'' (Submodule.smul_mem _ _ hv'')
    have hmv := monomial_pair_mul_eq_smul hij hmv_deg
    refine ⟨(monomial {i₀, j₀} * v'').coeff {i₀, j₀}, u''.coeff ∅, 0, 0, ?_⟩
    conv_lhs =>
      rw [hu_eq, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, hmv, map_smul, hqm]
    rw [hQu'', linForm_zero, map_zero, add_zero, add_comm]
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hL
    have hk₀' : linVec u'' k₀ ≠ 0 := hk₀
    have hk₀1 : linVec u'' k₀ = 1 := zmod2_eq_one_of_ne_zero3 hk₀'
    have hk₀i : k₀ ≠ i₀ := fun h ↦ hk₀' (by rw [h, linVec_apply, hu''_i])
    have hk₀j : k₀ ≠ j₀ := fun h ↦ hk₀' (by rw [h, linVec_apply, hu''_j])
    let C := singlePivotEquiv k₀ (linVec u'') hk₀1
    refine isDecompMod_of_linAut hu'' hv'' huv'' C ?_
    set u₃ := linAut C u''
    set v₃ := linAut C v''
    have hu₃ : u₃ ∈ degLe ι 2 := linAut_mem_degLe C hu''
    have hv₃ : v₃ ∈ degLe ι 2 := linAut_mem_degLe C hv''
    have huv₃ : u₃ * v₃ ∈ degLe ι 2 := by rw [← map_mul]; exact linAut_mem_degLe C huv''
    have hu₃_eq : u₃ = u''.coeff ∅ • (1 : BoolANF ι) + var k₀ + monomial {i₀, j₀} := by
      have hdec := eq_const_add_linForm_add_quadPart hu''
      rw [hQu''] at hdec
      have hC_lin : linAut C (linForm (linVec u'')) = var k₀ := by
        rw [← linAut_singlePivot_var_eq k₀ (linVec u'') hk₀1]
        have hCs : C.symm = C := singlePivotEquiv_symm_eq k₀ (linVec u'') hk₀1
        simpa [hCs] using linAut_symm_cancel C (var k₀)
      have hC_mon : linAut C (monomial {i₀, j₀}) = monomial {i₀, j₀} := by
        rw [monomial_pair_eq_var_mul_var, map_mul, linAut_singlePivot_var_ne k₀ _ hk₀1 hk₀i.symm,
          linAut_singlePivot_var_ne k₀ _ hk₀1 hk₀j.symm, ← monomial_pair_eq_var_mul_var]
      change linAut C u'' = _
      conv_lhs => rw [hdec]
      rw [map_add, map_add, map_smul, map_one, hC_lin, hC_mon]
    let s₃ : ι → ZMod 2 := Pi.single k₀ (u''.coeff ∅)
    refine isDecompMod_of_transAut hu₃ hv₃ huv₃ s₃ ?_
    set u₄ := transAut s₃ u₃
    set v₄ := transAut s₃ v₃
    have huv₄ : u₄ * v₄ ∈ degLe ι 2 := by rw [← map_mul]; exact transAut_mem_degLe s₃ huv₃
    have hu₄_eq : u₄ = var k₀ + monomial {i₀, j₀} := by
      change transAut s₃ u₃ = _
      rw [hu₃_eq, map_add, map_add, map_smul, map_one, transAut_var, monomial_pair_eq_var_mul_var,
        map_mul, transAut_var, transAut_var]
      simp only [s₃, Pi.single_apply, ↓reduceIte, hk₀i.symm, hk₀j.symm, zero_smul, add_zero,
        ← monomial_pair_eq_var_mul_var]
      rw [add_comm (var k₀), ← add_assoc, add_self, zero_add]
    let v₀ : BoolANF ι := ⟨fun S ↦ if k₀ ∈ S then 0 else v₄.coeff S⟩
    let v₁ : BoolANF ι := ⟨fun S ↦ if k₀ ∈ S then 0 else v₄.coeff (insert k₀ S)⟩
    have hv₄_split : v₄ = v₀ + var k₀ * v₁ := by
      ext S
      rw [add_coeff, mul_coeff]
      by_cases hk : k₀ ∈ S
      · have hv0z : v₀.coeff S = 0 := by simp [v₀, hk]
        rw [hv0z, zero_add, Finset.sum_eq_single ({k₀} : Finset ι)]
        · simp only [var_coeff, ↓reduceIte, one_mul, powerset_singleton]
          rw [Finset.sum_insert (by simp), Finset.sum_singleton, Finset.union_empty]
          have hnot1 : k₀ ∉ S \ {k₀} := by simp
          have hins : insert k₀ (S \ {k₀}) = S := by
            rw [Finset.sdiff_singleton_eq_erase]; exact Finset.insert_erase hk
          simp [v₁, hnot1, hins]
        · intro T _ hTne; simp [hTne]
        · intro hnot
          exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hk)) hnot
      · have hmul0 : (∑ T ∈ S.powerset, (var k₀).coeff T *
            ∑ W ∈ T.powerset, v₁.coeff (S \ T ∪ W)) = 0 := by
          apply Finset.sum_eq_zero
          intro T hT
          have hTne : T ≠ {k₀} := fun h ↦
            hk (Finset.mem_powerset.mp hT (h ▸ Finset.mem_singleton_self k₀))
          simp [hTne]
        rw [hmul0, add_zero]
        simp [v₀, hk]
    let A := monomial {i₀, j₀} * v₀
    let B := v₀ + v₁ + monomial {i₀, j₀} * v₁
    have hprod_eq : u₄ * v₄ = A + var k₀ * B := by
      rw [hu₄_eq, hv₄_split]
      have h1 : (var k₀ + monomial {i₀, j₀}) * (v₀ + var k₀ * v₁) =
          monomial {i₀, j₀} * v₀ + var k₀ * v₀ + (var k₀ * var k₀) * v₁ +
          var k₀ * (monomial {i₀, j₀} * v₁) := by ring
      rw [h1, mul_self]
      dsimp only [A, B]
      ring
    have hno_k₀_mul : ∀ f : BoolANF ι, (∀ S, k₀ ∈ S → f.coeff S = 0) →
        ∀ S, k₀ ∈ S → (monomial {i₀, j₀} * f).coeff S = 0 := by
      intro f hf S hkS
      rw [mul_coeff]
      apply Finset.sum_eq_zero
      intro T _
      by_cases hTij : T = {i₀, j₀}
      · subst hTij
        have hsum0 : ∑ W ∈ ({i₀, j₀} : Finset ι).powerset, f.coeff (S \ {i₀, j₀} ∪ W) = 0 := by
          apply Finset.sum_eq_zero
          intro W _
          apply hf
          apply Finset.mem_union_left
          exact Finset.mem_sdiff.mpr ⟨hkS, by simp [hk₀i, hk₀j]⟩
        simp [hsum0]
      · simp [hTij]
    have hA_no : ∀ S, k₀ ∈ S → A.coeff S = 0 := hno_k₀_mul v₀ (fun S hk ↦ by simp [v₀, hk])
    have hB_no : ∀ S, k₀ ∈ S → B.coeff S = 0 := by
      intro S hk
      dsimp only [B]
      rw [add_coeff, add_coeff, hno_k₀_mul v₁ (fun T hT ↦ by simp [v₁, hT]) S hk]
      simp [v₀, v₁, hk]
    have hvar_mul_coeff : ∀ f : BoolANF ι, (∀ S, k₀ ∈ S → f.coeff S = 0) →
        (∀ S, k₀ ∉ S → (var k₀ * f).coeff S = 0) ∧
        (∀ S, k₀ ∉ S → (var k₀ * f).coeff (insert k₀ S) = f.coeff S) := by
      intro f hf
      constructor
      · intro S hk
        rw [mul_coeff]
        apply Finset.sum_eq_zero
        intro T hT
        have hTne : T ≠ {k₀} := fun h ↦
          hk (Finset.mem_powerset.mp hT (h ▸ Finset.mem_singleton_self k₀))
        simp [hTne]
      · intro S hk
        rw [mul_coeff, Finset.sum_eq_single ({k₀} : Finset ι)]
        · simp only [var_coeff, ↓reduceIte, one_mul, powerset_singleton]
          rw [Finset.sum_insert (by simp), Finset.sum_singleton, Finset.union_empty]
          have hsdiff : insert k₀ S \ {k₀} = S := by
            rw [Finset.sdiff_singleton_eq_erase]; exact Finset.erase_insert hk
          have hin : k₀ ∈ S ∪ {k₀} := by simp
          rw [hsdiff, hf _ hin, add_zero]
        · intro T _ hTne; simp [hTne]
        · intro hnot
          exact absurd (Finset.mem_powerset.mpr
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k₀ S))) hnot
    have hA_deg : A ∈ degLe ι 2 := by
      rw [mem_degLe_iff]
      intro S hS
      by_cases hk : k₀ ∈ S
      · exact hA_no S hk
      · have h0 := (mem_degLe_iff.mp huv₄) S hS
        rw [hprod_eq, add_coeff, (hvar_mul_coeff B hB_no).1 S hk, add_zero] at h0
        exact h0
    have hB_aff : B ∈ affSpace ι := by
      rw [mem_degLe_iff]
      intro S hS
      by_cases hk : k₀ ∈ S
      · exact hB_no S hk
      · have hcard : 2 < (insert k₀ S).card := by
          rw [Finset.card_insert_of_notMem hk]; omega
        have h0 := (mem_degLe_iff.mp huv₄) (insert k₀ S) hcard
        rw [hprod_eq, add_coeff, hA_no _ (Finset.mem_insert_self k₀ S), zero_add,
          (hvar_mul_coeff B hB_no).2 S hk] at h0
        exact h0
    have hA_eq : A = A.coeff {i₀, j₀} • monomial {i₀, j₀} :=
      monomial_pair_mul_eq_smul hij hA_deg
    have hQu₄ : quadPart u₄ = monomial {i₀, j₀} := by
      rw [quadPart_transAut s₃ hu₃, quadPart_linAut_eq C hu'', hQu'',
        monomial_pair_eq_var_mul_var, map_mul, linAut_singlePivot_var_ne k₀ _ hk₀1 hk₀i.symm,
        linAut_singlePivot_var_ne k₀ _ hk₀1 hk₀j.symm, ← monomial_pair_eq_var_mul_var, hqm]
    refine ⟨A.coeff {i₀, j₀}, 0, Pi.single k₀ 1, linVec B, ?_⟩
    conv_lhs => rw [hprod_eq, map_add, hA_eq, map_smul, hqm]
    rw [zero_smul, add_zero, hQu₄]
    have hvk : var k₀ = linForm (Pi.single k₀ 1) := by
      rw [linForm_eq_sum_var]; simp [Pi.single_apply]
    have hqB : quadPart (var k₀ * B) = wedge (linForm (Pi.single k₀ 1)) (linForm (linVec B)) := by
      have hBdec := eq_const_add_linForm_of_mem_affSpace hB_aff
      conv_lhs => rw [hBdec]
      rw [mul_add, map_add, mul_smul_comm, mul_one, map_smul, hvk]
      have hq1 : quadPart (linForm (Pi.single k₀ (1 : ZMod 2))) = 0 := by
        ext S
        simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro hS
        exact linForm_coeff_of_card_ne_one _ (by omega)
      rw [hq1, smul_zero, zero_add]
      exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
    rw [hqB]

/-- Helper 1 for the rank-4 case: linear terms outside `{p 0, p 1, p 2, p 3}` vanish. -/
private theorem rank_four_lin_outside_zero [DecidableEq ι]
    {u' v' : BoolANF ι} (hu' : u' ∈ degLe ι 2) (hv' : v' ∈ degLe ι 2) (huv' : u' * v' ∈ degLe ι 2)
    (p : Fin 4 ↪ ι) (hQu'_ne : quadPart u' ≠ 0) (hQv'_ne : quadPart v' ≠ 0)
    (hQu'v'_ne : quadPart u' ≠ quadPart v')
    (hQu2 : quadPart u' = monomial {p 0, p 1} + monomial {p 2, p 3})
    (hQv_supp : ∀ {a b : ι}, a ≠ b →
      (∀ idx : Fin 4, p idx ≠ a) ∨ (∀ idx : Fin 4, p idx ≠ b) → (quadPart v').coeff {a, b} = 0)
    {k : ι} (hk : ∀ idx : Fin 4, p idx ≠ k) :
    u'.coeff {k} = 0 ∧ v'.coeff {k} = 0 := by
  have hQu_no_k : ∀ T : Finset ι, T.card = 2 → k ∈ T → u'.coeff T = 0 := by
    intro T hT hkT
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hT
    have hq : (quadPart u').coeff {c, d} = u'.coeff {c, d} := by
      simp [homogPart_coeff, Finset.card_pair hcd]
    rw [← hq, hQu2, add_coeff, monomial_coeff, monomial_coeff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
    rcases hkT with rfl | rfl
    · simp [pair_ne_of_disjoint_elem (Or.inl ⟨(hk 0).symm, (hk 1).symm⟩),
        pair_ne_of_disjoint_elem (Or.inl ⟨(hk 2).symm, (hk 3).symm⟩)]
    · simp [pair_ne_of_disjoint_elem (Or.inr ⟨(hk 0).symm, (hk 1).symm⟩),
        pair_ne_of_disjoint_elem (Or.inr ⟨(hk 2).symm, (hk 3).symm⟩)]
  have hQv_no_k : ∀ T : Finset ι, T.card = 2 → k ∈ T → v'.coeff T = 0 := by
    intro T hT hkT
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hT
    have hq : (quadPart v').coeff {c, d} = v'.coeff {c, d} := by
      simp [homogPart_coeff, Finset.card_pair hcd]
    rw [← hq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
    rcases hkT with rfl | rfl
    · exact hQv_supp hcd (Or.inl hk)
    · exact hQv_supp hcd (Or.inr hk)
  have hcomb : u'.coeff {k} • quadPart v' + v'.coeff {k} • quadPart u' = 0 := by
    ext S
    rw [add_coeff, smul_coeff, smul_coeff, zero_coeff]
    by_cases h2 : S.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      by_cases ha : ∀ idx : Fin 4, p idx ≠ a
      · have hQa : (quadPart u').coeff {a, b} = 0 := by
          rw [hQu2, add_coeff, monomial_coeff, monomial_coeff]
          simp [pair_ne_of_disjoint_elem (Or.inl ⟨(ha 0).symm, (ha 1).symm⟩),
            pair_ne_of_disjoint_elem (Or.inl ⟨(ha 2).symm, (ha 3).symm⟩)]
        rw [hQv_supp hab (Or.inl ha), hQa]; simp
      · by_cases hb : ∀ idx : Fin 4, p idx ≠ b
        · have hQb : (quadPart u').coeff {a, b} = 0 := by
            rw [hQu2, add_coeff, monomial_coeff, monomial_coeff]
            simp [pair_ne_of_disjoint_elem (Or.inr ⟨(hb 0).symm, (hb 1).symm⟩),
              pair_ne_of_disjoint_elem (Or.inr ⟨(hb 2).symm, (hb 3).symm⟩)]
          rw [hQv_supp hab (Or.inr hb), hQb]; simp
        · push Not at ha hb
          obtain ⟨ia, hia⟩ := ha
          obtain ⟨ib, hib⟩ := hb
          have hka : k ≠ a := fun h ↦ hk ia (hia.trans h.symm)
          have hkb : k ≠ b := fun h ↦ hk ib (hib.trans h.symm)
          have h0 := (mem_degLe_iff.mp huv') {k, a, b} (by
            rw [Finset.card_insert_of_notMem (by simp [hka, hkb]), Finset.card_pair hab]; omega)
          rw [mul_coeff] at h0
          let S3 : Finset ι := {k, a, b}
          have hsub3 : ({({k} : Finset ι), {a, b}} : Finset (Finset ι)) ⊆ S3.powerset := by
            intro T hT
            rw [Finset.mem_powerset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with rfl | rfl
            · exact Finset.singleton_subset_iff.mpr (by simp [S3])
            · intro z hz; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          have hsum_eq :
              (∑ T ∈ S3.powerset, u'.coeff T * ∑ W ∈ T.powerset, v'.coeff (S3 \ T ∪ W)) =
              u'.coeff {k} * (quadPart v').coeff {a, b} +
              v'.coeff {k} * (quadPart u').coeff {a, b} := by
            rw [← Finset.sum_subset hsub3]
            · have hne_kab : ({k} : Finset ι) ≠ {a, b} := fun h ↦ by
                have hc := congr_arg Finset.card h
                rw [Finset.card_singleton, Finset.card_pair hab] at hc; omega
              rw [Finset.sum_insert (by simp [hne_kab]), Finset.sum_singleton]
              have hs_k : S3 \ {k} = {a, b} := by
                ext z; simp only [S3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hne⟩ <;> simp_all
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hka.symm⟩
                  · exact ⟨Or.inr (Or.inr rfl), hkb.symm⟩
              have hterm1 : ∑ W ∈ ({k} : Finset ι).powerset, v'.coeff (S3 \ {k} ∪ W) =
                  (quadPart v').coeff {a, b} := by
                rw [hs_k, Finset.sum_eq_single ∅]
                · simp [homogPart_coeff, Finset.card_pair hab]
                · intro W hW hWne
                  rw [powerset_singleton] at hW
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hW
                  rcases hW with rfl | rfl
                  · exact absurd rfl hWne
                  · apply (mem_degLe_iff.mp hv')
                    have h3c : ({a, b} ∪ {k} : Finset ι).card = 3 := by
                      rw [Finset.union_comm, Finset.singleton_union,
                        Finset.card_insert_of_notMem (by simp [hka, hkb]), Finset.card_pair hab]
                    omega
                · intro hnot; exact absurd (Finset.empty_mem_powerset _) hnot
              have hs_ab : S3 \ {a, b} = {k} := by
                ext z; simp only [S3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hne⟩ <;> simp_all
                · rintro rfl; exact ⟨Or.inl rfl, by simp [hka, hkb]⟩
              have hterm2 : ∑ W ∈ ({a, b} : Finset ι).powerset, v'.coeff (S3 \ {a, b} ∪ W) =
                  v'.coeff {k} := by
                rw [hs_ab, Finset.sum_eq_single ∅]
                · simp
                · intro W hW hWne
                  have hWsub := Finset.mem_powerset.mp hW
                  have hdisj : Disjoint ({k} : Finset ι) W :=
                    Finset.disjoint_singleton_left.mpr (fun h ↦ by
                      have := hWsub h
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      exact this.elim hka hkb)
                  have hcard_ge : 2 ≤ ({k} ∪ W : Finset ι).card := by
                    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
                    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWne)
                    omega
                  by_cases hc2 : ({k} ∪ W : Finset ι).card = 2
                  · exact hQv_no_k _ hc2 (Finset.mem_union_left W (Finset.mem_singleton_self k))
                  · exact (mem_degLe_iff.mp hv') _ (by omega)
                · intro hnot; exact absurd (Finset.empty_mem_powerset _) hnot
              rw [hterm1, hterm2]
              have hqu_ab : u'.coeff {a, b} = (quadPart u').coeff {a, b} := by
                simp [homogPart_coeff, Finset.card_pair hab]
              rw [hqu_ab, mul_comm (v'.coeff {k})]
            · intro T hT hnot
              have hTsub := Finset.mem_powerset.mp hT
              by_cases hT3 : 2 < T.card
              · simp [(mem_degLe_iff.mp hu') T hT3]
              · by_cases hT2 : T.card = 2
                · have hkT : k ∈ T := by
                    by_contra hnk
                    have hsubab : T ⊆ {a, b} := by
                      intro z hz
                      have hz3 := hTsub hz
                      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz3
                      rcases hz3 with rfl | h1 | h2
                      · exact absurd hz hnk
                      · simp [h1]
                      · simp [h2]
                    have heq : T = {a, b} :=
                      Finset.eq_of_subset_of_card_le hsubab (by rw [hT2, Finset.card_pair hab])
                    exact hnot (by simp [heq])
                  simp [hQu_no_k T hT2 hkT]
                · have hsum0 : ∑ W ∈ T.powerset, v'.coeff (S3 \ T ∪ W) = 0 := by
                    apply Finset.sum_eq_zero
                    intro W _
                    have hS3card : S3.card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [hka, hkb]), Finset.card_pair hab]
                    have hsdiff_card : (S3 \ T).card = 3 - T.card := by
                      have := Finset.card_sdiff_add_card_eq_card hTsub; omega
                    by_cases hT0 : T.card = 0
                    · exact (mem_degLe_iff.mp hv') _ (by
                        have hle : (S3 \ T).card ≤ (S3 \ T ∪ W).card :=
                          Finset.card_le_card Finset.subset_union_left
                        omega)
                    · have hT1 : T.card = 1 := by omega
                      have hknot : k ∉ T := by
                        intro hkT
                        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hT1
                        have hzk : z = k := (Finset.mem_singleton.mp hkT).symm
                        subst hzk; exact hnot (by simp)
                      have hkin : k ∈ S3 \ T ∪ W :=
                        Finset.mem_union_left W (Finset.mem_sdiff.mpr
                          ⟨Finset.mem_insert_self k _, hknot⟩)
                      have hcard_ge : 2 ≤ (S3 \ T ∪ W).card := by
                        have hle : (S3 \ T).card ≤ (S3 \ T ∪ W).card :=
                          Finset.card_le_card Finset.subset_union_left
                        omega
                      by_cases hc2 : (S3 \ T ∪ W).card = 2
                      · exact hQv_no_k _ hc2 hkin
                      · exact (mem_degLe_iff.mp hv') _ (by omega)
                  simp [hsum0]
          rw [hsum_eq] at h0
          exact h0
    · rw [(mem_homogSpace_iff.mp (homogPart_mem_homogSpace 2 v')) S h2,
        (mem_homogSpace_iff.mp (homogPart_mem_homogSpace 2 u')) S h2]
      simp
  rcases zmod2_eq_zero_or_one (u'.coeff {k}) with hu_k | hu_k <;>
    rcases zmod2_eq_zero_or_one (v'.coeff {k}) with hv_k | hv_k
  · exact ⟨hu_k, hv_k⟩
  · rw [hu_k, hv_k] at hcomb
    simp only [zero_smul, one_smul, zero_add] at hcomb
    exact absurd hcomb hQu'_ne
  · rw [hu_k, hv_k] at hcomb
    simp only [zero_smul, one_smul, add_zero] at hcomb
    exact absurd hcomb hQv'_ne
  · rw [hu_k, hv_k] at hcomb
    simp only [one_smul] at hcomb
    have heq : quadPart u' = quadPart v' := by
      have := congr_arg (fun f ↦ f + quadPart u') hcomb
      simpa [add_assoc] using this.symm
    exact absurd heq hQu'v'_ne

/-- Helper 2 for the rank-4 case: `transAut` preserves support inside a finite set `M`. -/
private theorem transAut_support_subset [Fintype ι] [DecidableEq ι] (s : ι → ZMod 2)
    (M : Finset ι) {f : BoolANF ι} (hf : ∀ S, ¬ S ⊆ M → f.coeff S = 0) :
    ∀ S, ¬ S ⊆ M → (transAut s f).coeff S = 0 := by
  intro S hSout
  rw [eq_sum_monomial f, map_sum, sum_coeff]
  apply Finset.sum_eq_zero
  intro T _
  by_cases hT : T ⊆ M
  · rw [map_smul, smul_coeff]
    have hsub_all : ∀ U : Finset ι, U ⊆ M → ∀ V, ¬ V ⊆ M →
        (transAut s (monomial U)).coeff V = 0 := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _ V hVout
        have hVne : V ≠ ∅ := fun h ↦ hVout (h ▸ Finset.empty_subset _)
        rw [monomial_empty, map_one, one_coeff]; simp [hVne]
      | insert z t hz ih =>
        intro hzt V hVout
        have hmon : monomial (insert z t) = var z * monomial t := by
          rw [var_eq_monomial, monomial_mul_monomial, Finset.singleton_union]
        have hz_in : z ∈ M := hzt (Finset.mem_insert_self z t)
        have ht_in : t ⊆ M := (Finset.subset_insert z t).trans hzt
        rw [hmon, map_mul, transAut_var, add_mul, smul_mul_assoc, one_mul, add_coeff,
          smul_coeff, ih ht_in V hVout, mul_zero, add_zero, mul_coeff]
        apply Finset.sum_eq_zero
        intro A _
        by_cases hAz : A = {z}
        · subst hAz
          have hsum0 : ∑ W ∈ ({z} : Finset ι).powerset,
              (transAut s (monomial t)).coeff (V \ {z} ∪ W) = 0 := by
            apply Finset.sum_eq_zero
            intro W _
            apply ih ht_in
            intro hsubM
            apply hVout
            intro q hqV
            by_cases hqz : q = z
            · exact hqz ▸ hz_in
            · exact hsubM (Finset.mem_union_left W (Finset.mem_sdiff.mpr ⟨hqV, by simp [hqz]⟩))
          simp [hsum0]
        · simp [hAz]
    simp [hsub_all T hT S hSout]
  · simp [hf T hT]

/-- Helper 3 for the rank-4 case: a degree-`≤ 2` function `w` supported in `{x₀, x₁, x₂, x₃}`
that vanishes whenever `u₀ = x₀x₁ + x₂x₃` vanishes has `quadPart w = c • u₀`. -/
private theorem rank_four_vanishing_quadPart [Finite ι] [DecidableEq ι]
    {x₀ x₁ x₂ x₃ : ι} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {v'' : BoolANF ι} (hv''_in4 : ∀ S, ¬ S ⊆ ({x₀, x₁, x₂, x₃} : Finset ι) → v''.coeff S = 0)
    (hw_deg : (monomial {x₀, x₁} + monomial {x₂, x₃}) * v'' ∈ degLe ι 2) :
    quadPart ((monomial {x₀, x₁} + monomial {x₂, x₃}) * v'') =
      ((monomial {x₀, x₁} + monomial {x₂, x₃}) * v'').coeff {x₀, x₁} •
        (monomial {x₀, x₁} + monomial {x₂, x₃}) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let P01 : Finset ι := {x₀, x₁}
  let P23 : Finset ι := {x₂, x₃}
  let M4 : Finset ι := {x₀, x₁, x₂, x₃}
  let u₀ : BoolANF ι := monomial P01 + monomial P23
  let w : BoolANF ι := u₀ * v''
  have hP01_ne_P23 : P01 ≠ P23 := pair_ne_of_disjoint_elem (Or.inl ⟨h02, h03⟩)
  have hP01_sub : P01 ⊆ M4 := by
    intro z hz; simp only [P01, M4, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  have hP23_sub : P23 ⊆ M4 := by
    intro z hz; simp only [P23, M4, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  have hM4_split : ∀ z ∈ M4, z ∈ P01 ∨ z ∈ P23 := by
    intro z hz; simp only [M4, P01, P23, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  have hdisj : ∀ {a b : ι}, a ∈ P01 → b ∈ P23 → a ≠ b := by
    intro a b ha hb
    simp only [P01, P23, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  have hpair_eq : ∀ {c d a b : ι}, a ≠ b → a ∈ ({c, d} : Finset ι) → b ∈ ({c, d} : Finset ι) →
      ({a, b} : Finset ι) = {c, d} := by
    intro c d a b hab ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Finset.pair_comm a b
    · exact absurd rfl hab
  have hw_in4 : ∀ S, ¬ S ⊆ M4 → w.coeff S = 0 := by
    intro S hSout
    dsimp only [w, u₀]
    rw [add_mul, add_coeff]
    have hpart : ∀ {P : Finset ι}, P ⊆ M4 → (monomial P * v'').coeff S = 0 := by
      intro P hP
      rw [mul_coeff]
      apply Finset.sum_eq_zero
      intro T _
      by_cases hT : T = P
      · rw [hT]
        have hsum0 : ∑ W ∈ P.powerset, v''.coeff (S \ P ∪ W) = 0 := by
          apply Finset.sum_eq_zero
          intro W _
          apply hv''_in4
          intro hsub4
          apply hSout
          intro z hz
          by_cases hzP : z ∈ P
          · exact hP hzP
          · exact hsub4 (Finset.mem_union_left W (Finset.mem_sdiff.mpr ⟨hz, hzP⟩))
        rw [hsum0, mul_zero]
      · simp [hT]
    rw [hpart hP01_sub, hpart hP23_sub, add_zero]
  have hw_eval_zero : ∀ S : Finset ι, eval u₀ (bitSupportEquiv.symm S) = 0 →
      ∑ T ∈ S.powerset, w.coeff T = 0 := by
    intro S hS
    have hev : eval w (bitSupportEquiv.symm S) = 0 := by
      dsimp only [w]; rw [eval_mul, hS, zero_mul]
    simpa [eval_eq_sum] using hev
  have hw_empty : w.coeff ∅ = 0 := by
    have h := hw_eval_zero ∅ (by
      have h1 : ¬ P01 ⊆ ∅ := fun h ↦ by
        have := Finset.card_le_card h; rw [Finset.card_pair h01, Finset.card_empty] at this; omega
      have h2 : ¬ P23 ⊆ ∅ := fun h ↦ by
        have := Finset.card_le_card h; rw [Finset.card_pair h23, Finset.card_empty] at this; omega
      simp [u₀, h1, h2])
    simpa using h
  have hw_sing : ∀ a : ι, w.coeff {a} = 0 := by
    intro a
    have h1 : ¬ P01 ⊆ {a} := fun h ↦ by
      have := Finset.card_le_card h; rw [Finset.card_pair h01, Finset.card_singleton] at this; omega
    have h2 : ¬ P23 ⊆ {a} := fun h ↦ by
      have := Finset.card_le_card h; rw [Finset.card_pair h23, Finset.card_singleton] at this; omega
    have h := hw_eval_zero {a} (by simp [u₀, h1, h2])
    rw [powerset_singleton, Finset.sum_insert (by simp), Finset.sum_singleton, hw_empty,
      zero_add] at h
    exact h
  have hw_cross : ∀ {a b : ι}, a ∈ P01 → b ∈ P23 → w.coeff {a, b} = 0 := by
    intro a b ha hb
    have hab : a ≠ b := hdisj ha hb
    have hne01 : ¬ P01 ⊆ {a, b} := by
      intro hsub
      have h0 : x₀ ∈ ({a, b} : Finset ι) := hsub (by simp [P01])
      have h1 : x₁ ∈ ({a, b} : Finset ι) := hsub (by simp [P01])
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      have hb0 : x₀ ≠ b := hdisj (by simp [P01]) hb
      have hb1 : x₁ ≠ b := hdisj (by simp [P01]) hb
      exact h01 ((h0.resolve_right hb0).trans (h1.resolve_right hb1).symm)
    have hne23 : ¬ P23 ⊆ {a, b} := by
      intro hsub
      have h2 : x₂ ∈ ({a, b} : Finset ι) := hsub (by simp [P23])
      have h3 : x₃ ∈ ({a, b} : Finset ι) := hsub (by simp [P23])
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
      have ha2 : x₂ ≠ a := (hdisj ha (by simp [P23])).symm
      have ha3 : x₃ ≠ a := (hdisj ha (by simp [P23])).symm
      exact h23 ((h2.resolve_left ha2).trans (h3.resolve_left ha3).symm)
    have h := hw_eval_zero {a, b} (by simp [u₀, hne01, hne23])
    rw [Finset.sum_eq_single ({a, b} : Finset ι)] at h
    · exact h
    · intro T hT hTne
      have hTsub := Finset.mem_powerset.mp hT
      have hTlt : T.card < 2 := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
        rwa [Finset.card_pair hab] at this
      by_cases hT0 : T = ∅
      · rw [hT0, hw_empty]
      · have hT1 : T.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0); omega
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hT1
        exact hw_sing z
    · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot
  have hw_diag : w.coeff P01 = w.coeff P23 := by
    have h := hw_eval_zero M4 (by
      simp only [u₀, eval_add, eval_monomial, bitSupport_bitSupportEquiv_symm, hP01_sub, hP23_sub,
        ↓reduceIte]
      exact zmod2_add_self3 1)
    have hsub2 : ({P01, P23} : Finset (Finset ι)) ⊆ M4.powerset := by
      intro T hT
      rw [Finset.mem_powerset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact hP01_sub
      · exact hP23_sub
    rw [← Finset.sum_subset hsub2] at h
    · rw [Finset.sum_insert (by simp [hP01_ne_P23]), Finset.sum_singleton] at h
      exact zmod2_eq_of_add_eq_zero3 h
    · intro T hT hnot
      have hTsub := Finset.mem_powerset.mp hT
      by_cases hgt : 2 < T.card
      · exact (mem_degLe_iff.mp hw_deg) T hgt
      · by_cases h0 : T = ∅
        · rw [h0, hw_empty]
        · by_cases h1 : T.card = 1
          · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
            exact hw_sing z
          · have h2 : T.card = 2 := by
              have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
            have ha := hM4_split a (hTsub (Finset.mem_insert_self a _))
            have hb := hM4_split b (hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
            rcases ha with ha01 | ha23 <;> rcases hb with hb01 | hb23
            · exact absurd
                (by rw [show ({a, b} : Finset ι) = P01 from hpair_eq hab ha01 hb01]; simp) hnot
            · exact hw_cross ha01 hb23
            · rw [Finset.pair_comm]; exact hw_cross hb01 ha23
            · exact absurd
                (by rw [show ({a, b} : Finset ι) = P23 from hpair_eq hab ha23 hb23]; simp) hnot
  ext S
  rw [homogPart_coeff, smul_coeff]
  change (if S.card = 2 then w.coeff S else 0) = w.coeff P01 * u₀.coeff S
  by_cases h2 : S.card = 2
  · simp only [h2, ↓reduceIte]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    by_cases h4 : ({a, b} : Finset ι) ⊆ M4
    · have ha := hM4_split a (h4 (Finset.mem_insert_self a _))
      have hb := hM4_split b (h4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rcases ha with ha01 | ha23 <;> rcases hb with hb01 | hb23
      · rw [show ({a, b} : Finset ι) = P01 from hpair_eq hab ha01 hb01]
        simp [u₀, hP01_ne_P23]
      · have hne1 : ({a, b} : Finset ι) ≠ P01 := fun h ↦ by
          have := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact hdisj this hb23 rfl
        have hne2 : ({a, b} : Finset ι) ≠ P23 := fun h ↦ by
          have := h ▸ Finset.mem_insert_self a _
          exact hdisj ha01 this rfl
        rw [hw_cross ha01 hb23]
        simp [u₀, hne1, hne2]
      · have hne1 : ({a, b} : Finset ι) ≠ P01 := fun h ↦ by
          have := h ▸ Finset.mem_insert_self a _
          exact hdisj this ha23 rfl
        have hne2 : ({a, b} : Finset ι) ≠ P23 := fun h ↦ by
          have := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact hdisj hb01 this rfl
        rw [Finset.pair_comm a b, hw_cross hb01 ha23, Finset.pair_comm b a]
        simp [u₀, hne1, hne2]
      · rw [show ({a, b} : Finset ι) = P23 from hpair_eq hab ha23 hb23, hw_diag]
        simp [u₀, hP01_ne_P23.symm]
    · rw [hw_in4 _ h4]
      have hne1 : ({a, b} : Finset ι) ≠ P01 := fun h ↦ h4 (h ▸ hP01_sub)
      have hne2 : ({a, b} : Finset ι) ≠ P23 := fun h ↦ h4 (h ▸ hP23_sub)
      simp [u₀, hne1, hne2]
  · simp only [h2, ↓reduceIte]
    have hne1 : S ≠ P01 := fun h ↦ h2 (by rw [h, Finset.card_pair h01])
    have hne2 : S ≠ P23 := fun h ↦ h2 (by rw [h, Finset.card_pair h23])
    simp [u₀, hne1, hne2]

private theorem isDecompMod_rank_four_core [Finite ι] [DecidableEq ι]
    {x₀ x₁ x₂ x₃ : ι} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {u'' v'' : BoolANF ι} (hv'' : v'' ∈ degLe ι 2) (huv'' : u'' * v'' ∈ degLe ι 2)
    (hv''_in4 : ∀ S, ¬ S ⊆ ({x₀, x₁, x₂, x₃} : Finset ι) → v''.coeff S = 0)
    (hu''_eq : u'' = u''.coeff ∅ • (1 : BoolANF ι) + (monomial {x₀, x₁} + monomial {x₂, x₃}))
    (hQu'' : quadPart u'' = monomial {x₀, x₁} + monomial {x₂, x₃}) :
    IsDecompMod u'' v'' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hw_deg : (monomial {x₀, x₁} + monomial {x₂, x₃}) * v'' ∈ degLe ι 2 := by
    have hEq : (monomial {x₀, x₁} + monomial {x₂, x₃}) * v'' = u'' * v'' + u''.coeff ∅ • v'' := by
      calc (monomial {x₀, x₁} + monomial {x₂, x₃}) * v''
          = (u''.coeff ∅ • (1 : BoolANF ι) + (monomial {x₀, x₁} + monomial {x₂, x₃})) * v'' +
              u''.coeff ∅ • v'' := by
            conv_rhs =>
              rw [add_mul, smul_mul_assoc, one_mul, add_comm (u''.coeff ∅ • v''), add_assoc,
                add_self, add_zero]
        _ = u'' * v'' + u''.coeff ∅ • v'' := by rw [← hu''_eq]
    rw [hEq]
    exact Submodule.add_mem _ huv'' (Submodule.smul_mem _ _ hv'')
  have hw_eq := rank_four_vanishing_quadPart h01 h02 h03 h12 h13 h23 hv''_in4 hw_deg
  refine ⟨((monomial {x₀, x₁} + monomial {x₂, x₃}) * v'').coeff {x₀, x₁}, u''.coeff ∅, 0, 0, ?_⟩
  conv_lhs => rw [hu''_eq, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, hw_eq]
  rw [hQu'', linForm_zero, map_zero, add_zero, add_comm]

private theorem rank_four_shift_eq [Fintype ι] [DecidableEq ι]
    {x₀ x₁ x₂ x₃ : ι} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {u' : BoolANF ι} (hu' : u' ∈ degLe ι 2)
    (hQu2 : quadPart u' = monomial {x₀, x₁} + monomial {x₂, x₃})
    (hu'_out : ∀ k : ι, k ≠ x₀ → k ≠ x₁ → k ≠ x₂ → k ≠ x₃ → u'.coeff {k} = 0)
    (s : ι → ZMod 2) (hs0 : s x₀ = u'.coeff {x₁}) (hs1 : s x₁ = u'.coeff {x₀})
    (hs2 : s x₂ = u'.coeff {x₃}) (hs3 : s x₃ = u'.coeff {x₂}) :
    transAut s u' =
      (transAut s u').coeff ∅ • (1 : BoolANF ι) + (monomial {x₀, x₁} + monomial {x₂, x₃}) := by
  have hlin_zero : ∀ k : ι, (transAut s u').coeff {k} = 0 := by
    intro k
    have hu'_dec := eq_const_add_linForm_add_quadPart hu'
    conv_lhs => rw [hu'_dec, hQu2]
    rw [map_add, map_add, map_add, map_smul, map_one, add_coeff, add_coeff, add_coeff,
      smul_coeff, one_coeff, transAut_linForm_coeff_singleton,
      transAut_monomial_pair_coeff_singleton s h01 k,
      transAut_monomial_pair_coeff_singleton s h23 k]
    simp only [Finset.singleton_ne_empty, ↓reduceIte, mul_zero, zero_add, linVec_apply]
    by_cases hk0 : k = x₀
    · subst hk0; simp only [↓reduceIte, h01, h02, h03, add_zero, hs1]; exact zmod2_add_self3 _
    · by_cases hk1 : k = x₁
      · subst hk1; simp only [↓reduceIte, h01.symm, h12, h13, zero_add, add_zero, hs0]
        exact zmod2_add_self3 _
      · by_cases hk2 : k = x₂
        · subst hk2; simp only [↓reduceIte, h02.symm, h12.symm, h23, zero_add, add_zero, hs3]
          exact zmod2_add_self3 _
        · by_cases hk3 : k = x₃
          · subst hk3
            simp only [↓reduceIte, h03.symm, h13.symm, h23.symm, zero_add, add_zero, hs2]
            exact zmod2_add_self3 _
          · simp [hk0, hk1, hk2, hk3, hu'_out k hk0 hk1 hk2 hk3]
  have hdec := eq_const_add_linForm_add_quadPart (transAut_mem_degLe s hu')
  have hlv : linVec (transAut s u') = 0 := funext fun k ↦ by rw [linVec_apply]; exact hlin_zero k
  rw [hlv, linForm_zero, add_zero, quadPart_transAut s hu', hQu2] at hdec
  exact hdec

private theorem isDecompMod_rank_four [Finite ι] [DecidableEq ι]
    {u' v' : BoolANF ι} (hu' : u' ∈ degLe ι 2) (hv' : v' ∈ degLe ι 2) (huv' : u' * v' ∈ degLe ι 2)
    (p : Fin 4 ↪ ι) (hQu'_ne : quadPart u' ≠ 0) (hQv'_ne : quadPart v' ≠ 0)
    (hQu'v'_ne : quadPart u' ≠ quadPart v')
    (hQu' : quadPart u' =
      ∑ t : Fin 2, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩})
    (hw4 : wedge (quadPart u') (quadPart v') = 0) :
    IsDecompMod u' v' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hp_ne : ∀ {a b : Fin 4}, a ≠ b → p a ≠ p b := fun h heq ↦ h (p.injective heq)
  have h01 : p 0 ≠ p 1 := hp_ne (by decide); have h02 : p 0 ≠ p 2 := hp_ne (by decide)
  have h03 : p 0 ≠ p 3 := hp_ne (by decide); have h12 : p 1 ≠ p 2 := hp_ne (by decide)
  have h13 : p 1 ≠ p 3 := hp_ne (by decide); have h23 : p 2 ≠ p 3 := hp_ne (by decide)
  have hmem : ∀ idx : Fin 4, p idx ∈ ({p 0, p 1, p 2, p 3} : Finset ι) := fun idx ↦ by
    fin_cases idx <;> simp
  have hQu2 : quadPart u' = monomial {p 0, p 1} + monomial {p 2, p 3} := by
    rw [hQu', Fin.sum_univ_two]; rfl
  have hQv_supp : ∀ {a b : ι}, a ≠ b →
      (∀ idx : Fin 4, p idx ≠ a) ∨ (∀ idx : Fin 4, p idx ≠ b) → (quadPart v').coeff {a, b} = 0 :=
    (wedge_dickson_eq_zero_support (r := 2) (by omega) p
      (homogPart_mem_homogSpace 2 v') (hQu' ▸ hw4)).1
  have hlin_out : ∀ k : ι, (∀ idx : Fin 4, p idx ≠ k) → u'.coeff {k} = 0 ∧ v'.coeff {k} = 0 :=
    fun k hk ↦ rank_four_lin_outside_zero hu' hv' huv' p hQu'_ne hQv'_ne hQu'v'_ne hQu2 hQv_supp hk
  let shift4 : ι → ZMod 2 :=
    Pi.single (p 0) (u'.coeff {p 1}) + Pi.single (p 1) (u'.coeff {p 0}) +
    Pi.single (p 2) (u'.coeff {p 3}) + Pi.single (p 3) (u'.coeff {p 2})
  have hv'_in4 : ∀ S, ¬ S ⊆ ({p 0, p 1, p 2, p 3} : Finset ι) → v'.coeff S = 0 := by
    intro S hSout
    by_cases hgt : 2 < S.card
    · exact (mem_degLe_iff.mp hv') S hgt
    · by_cases h0 : S = ∅
      · exact absurd (h0 ▸ Finset.empty_subset _) hSout
      · by_cases h1 : S.card = 1
        · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
          exact (hlin_out k fun idx heq ↦
            hSout (Finset.singleton_subset_iff.mpr (heq ▸ hmem idx))).2
        · have h2 : S.card = 2 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
          have hout : (∀ idx : Fin 4, p idx ≠ a) ∨ (∀ idx : Fin 4, p idx ≠ b) := by
            by_contra hnot; push Not at hnot; obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := hnot
            apply hSout; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hia ▸ hmem ia
            · exact hib ▸ hmem ib
          simpa [homogPart_coeff, Finset.card_pair hab] using hQv_supp hab hout
  have hs0 : shift4 (p 0) = u'.coeff {p 1} := by simp [shift4]
  have hs1 : shift4 (p 1) = u'.coeff {p 0} := by simp [shift4]
  have hs2 : shift4 (p 2) = u'.coeff {p 3} := by simp [shift4]
  have hs3 : shift4 (p 3) = u'.coeff {p 2} := by simp [shift4]
  have hu'_out : ∀ k, k ≠ p 0 → k ≠ p 1 → k ≠ p 2 → k ≠ p 3 → u'.coeff {k} = 0 :=
    fun k h0 h1 h2 h3 ↦ (hlin_out k fun idx h ↦ by
      have hm := hmem idx; rw [h] at hm; simp [h0, h1, h2, h3] at hm).1
  have huv_t : transAut shift4 u' * transAut shift4 v' ∈ degLe ι 2 := by
    rw [← map_mul]; exact transAut_mem_degLe shift4 huv'
  have hq_t : quadPart (transAut shift4 u') = monomial {p 0, p 1} + monomial {p 2, p 3} := by
    rw [quadPart_transAut shift4 hu', hQu2]
  have hshift_eq :=
    rank_four_shift_eq h01 h02 h03 h12 h13 h23 hu' hQu2 hu'_out shift4 hs0 hs1 hs2 hs3
  have hcore : IsDecompMod (transAut shift4 u') (transAut shift4 v') :=
    isDecompMod_rank_four_core h01 h02 h03 h12 h13 h23 (transAut_mem_degLe shift4 hv')
      huv_t (transAut_support_subset shift4 {p 0, p 1, p 2, p 3} hv'_in4) hshift_eq hq_t
  exact isDecompMod_of_transAut hu' hv' huv' shift4 hcore

/-- **Boyar--Find Quadratic-Gate Equivalence over `𝔽₂`**:
if `u, v : BoolANF ι` have algebraic degree at most `2` and their product `u * v` also has
algebraic degree at most `2`, then `π₂(u * v)` equals a `ZMod 2`-linear combination of `π₂(u)`
and `π₂(v)` plus a single decomposable `2`-form `linForm ℓ ∧ linForm m`. -/
theorem quadPart_mul_of_degLe_two [Finite ι] [DecidableEq ι] {u v : BoolANF ι}
    (hu : u ∈ degLe ι 2) (hv : v ∈ degLe ι 2) (huv : u * v ∈ degLe ι 2) :
    ∃ (a b : ZMod 2) (ℓ m : ι → ZMod 2),
      quadPart (u * v) = a • quadPart u + b • quadPart v + wedge (linForm ℓ) (linForm m) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  change IsDecompMod u v
  by_cases hqu0 : quadPart u = 0
  · exact isDecompMod_of_quadPart_left_zero hu hv huv hqu0
  by_cases hqv0 : quadPart v = 0
  · exact isDecompMod_symm
      (isDecompMod_of_quadPart_left_zero hv hu (mul_comm u v ▸ huv) hqv0)
  by_cases hquv : quadPart u = quadPart v
  · have hvu_q : quadPart (v + u) = 0 := by rw [map_add, ← hquv, add_self]
    have hvu_deg : v + u ∈ degLe ι 2 := Submodule.add_mem _ hv hu
    have huvu_deg : u * (v + u) ∈ degLe ι 2 := by
      have : u * (v + u) = u * v + u := by rw [mul_add, mul_self]
      rw [this]; exact Submodule.add_mem _ huv hu
    obtain ⟨a, b, ℓ, m, heq⟩ := isDecompMod_symm
      (isDecompMod_of_quadPart_left_zero hvu_deg hu (mul_comm u (v + u) ▸ huvu_deg) hvu_q)
    refine ⟨a + 1, 0, ℓ, m, ?_⟩
    have hmul : u * (v + u) = u * v + u := by rw [mul_add, mul_self]
    rw [hmul, map_add, hvu_q, smul_zero, add_zero] at heq
    have heq' := congr_arg (fun f ↦ f + quadPart u) heq
    simp only [add_assoc, add_self, add_zero] at heq'
    rw [heq', add_smul, one_smul, zero_smul, add_zero]
    abel
  obtain ⟨A, r, p, hAq⟩ := exists_dickson_normal_form (homogPart_mem_homogSpace 2 u)
  refine isDecompMod_of_linAut hu hv huv A ?_
  set u' := linAut A u
  set v' := linAut A v
  have hu' : u' ∈ degLe ι 2 := linAut_mem_degLe A hu
  have hv' : v' ∈ degLe ι 2 := linAut_mem_degLe A hv
  have huv' : u' * v' ∈ degLe ι 2 := by rw [← map_mul]; exact linAut_mem_degLe A huv
  have hQu' : quadPart u' =
      ∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} := by
    rw [quadPart_linAut_eq A hu, hAq]
  have hQu'_ne : quadPart u' ≠ 0 := by
    intro hz
    apply hqu0
    have hc := quadPart_linAut_symm_cancel A.symm (homogPart_mem_homogSpace 2 u)
    have hqeq : quadPart (linAut A (quadPart u)) = 0 := by
      rw [← quadPart_linAut_eq A hu]; exact hz
    simpa [hqeq] using hc.symm
  have hQv'_ne : quadPart v' ≠ 0 := by
    intro hz
    apply hqv0
    have hc := quadPart_linAut_symm_cancel A.symm (homogPart_mem_homogSpace 2 v)
    have hqeq : quadPart (linAut A (quadPart v)) = 0 := by
      rw [← quadPart_linAut_eq A hv]; exact hz
    simpa [hqeq] using hc.symm
  have hQu'v'_ne : quadPart u' ≠ quadPart v' := by
    intro heq
    apply hquv
    have h1 := quadPart_linAut_symm_cancel A.symm (homogPart_mem_homogSpace 2 u)
    have h2 := quadPart_linAut_symm_cancel A.symm (homogPart_mem_homogSpace 2 v)
    simp only [LinearEquiv.symm_symm] at h1 h2
    rw [← quadPart_linAut_eq A hu] at h1
    rw [← quadPart_linAut_eq A hv] at h2
    rw [← h1, ← h2, heq]
  have hw4 : wedge (quadPart u') (quadPart v') = 0 := by
    have htop := homogPart_mul_top hu' hv'
    rw [← htop]
    ext S
    simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro hS
    exact (mem_degLe_iff.mp huv') S (by omega)
  rcases r with _ | _ | _ | k
  · exfalso; apply hQu'_ne; simpa using hQu'
  · have hij : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congr_arg Fin.val (p.injective h); omega
    exact isDecompMod_rank_two hu' hv' huv' hij (by simpa using hQu')
  · exact isDecompMod_rank_four hu' hv' huv' p hQu'_ne hQv'_ne hQu'v'_ne hQu' hw4
  · exfalso
    have hmult := (wedge_dickson_eq_zero_support (by omega) p
      (homogPart_mem_homogSpace 2 v') (hQu' ▸ hw4)).2 (by omega)
    rw [← hQu'] at hmult
    rcases zmod2_eq_zero_or_one ((quadPart v').coeff {p ⟨0, by omega⟩, p ⟨1, by omega⟩})
      with hc | hc
    · rw [hc, zero_smul] at hmult
      exact hQv'_ne hmult
    · rw [hc, one_smul] at hmult
      exact hQu'v'_ne hmult.symm

end BoyarFindEquivalence

end BoolANF

end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
