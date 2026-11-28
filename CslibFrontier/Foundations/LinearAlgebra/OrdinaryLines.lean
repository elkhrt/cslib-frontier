module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quantitative Ordinary-Line Incidence and Dimension Bounds

This module establishes quantitative Sylvester–Gallai ordinary-line bounds over an arbitrary field
`F`. Given a finite *proper* set `S ⊂ F^n` (containing no zero vector and no pair of distinct
collinear vectors) and a finite linearly independent set `T ⊂ F^n`:

1. If no element of `T` spans an ordinary line into `S`, then `2 ^ (|T| - 1) ≤ |S|`, hence
   `|T| ≤ log₂ |S| + 1`.
2. Conversely, if `|S| < 2 ^ (|T| - 1)` (in particular when `|T| ≥ log₂ |S| + 2`), then the union
   of all ordinary lines from points of `T` into `S` spans a subspace containing `span S`.
3. Consequently, by averaging over `T`, there exists `t ∈ T` whose ordinary lines into `S` span a
   subspace of dimension at least `dim(span S) / (log₂ |S| + 2)`.

## Main definitions

- `IsProperSet`: projective properness of a point set in `F^n`.
- `IsOrdinaryLine`: ordinary line from a point `t` through `s ∈ S`.
- `ordinaryLines`: collection of all ordinary lines from `t` into `S`.
- `InInterior`: strict positive-support linear combination witness.

## Main results

- `exists_inInterior_of_no_ordinaryLine`: existence of interior points in `S` for every subset of
  the independent frame.
- `two_pow_sub_one_le_card_of_no_ordinaryLine`: exponential cardinality bound
  `2 ^ (|T| - 1) ≤ |S|`.
- `card_le_logb_add_one_of_no_ordinaryLine`: logarithmic bound `|T| ≤ log₂ |S| + 1`.
- `span_le_biSup_ordinaryLines`: span covering
  `span S ≤ ⨆ t ∈ T, ⨆ W ∈ ordinaryLines t S, W` when `|S| < 2 ^ (|T| - 1)`.
- `exists_finrank_ordinaryLines_ge`: dimension lower bound
  `dim(span S) / (log₂ |S| + 2) ≤ dim(⨆ W ∈ ordinaryLines t S, W)`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.OrdinaryLines

section Core

variable {F : Type*} [Field F] {n : ℕ}

/-- A set `S ⊂ F^n` is *proper* if `0 ∉ S` and no two distinct elements of `S` are scalar multiples
of one another. -/
@[expose]
def IsProperSet (S : Set (Fin n → F)) : Prop :=
  (0 : Fin n → F) ∉ S ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ c : F, u ≠ c • v

/-- Given `S ⊂ F^n`, `t ∈ F^n`, and `s ∈ S`, the 2-plane `span{t, s}` is an *ordinary line* from
`t` into `S` iff `t ∉ span{s}` and every point of `S ∩ span{t, s}` lies in `span{t} ∪ span{s}`. -/
@[expose]
def IsOrdinaryLine (S : Set (Fin n → F)) (t s : Fin n → F) : Prop :=
  s ∈ S ∧ t ∉ Submodule.span F ({s} : Set (Fin n → F)) ∧
    ∀ x ∈ S, x ∈ Submodule.span F ({t, s} : Set (Fin n → F)) →
      x ∈ Submodule.span F ({t} : Set (Fin n → F)) ∨
        x ∈ Submodule.span F ({s} : Set (Fin n → F))

/-- The set of 2-dimensional subspaces `span{t, s}` forming ordinary lines from `t` into `S`. -/
@[expose]
def ordinaryLines (t : Fin n → F) (S : Set (Fin n → F)) : Set (Submodule F (Fin n → F)) :=
  {W | ∃ s : Fin n → F, IsOrdinaryLine S t s ∧ W = Submodule.span F ({t, s} : Set (Fin n → F))}

/-- A vector `x` lies in the *interior* of `span({t_i | i ∈ P} ∪ {s})` if it can be written as a
linear combination of `s` and `{t_i | i ∈ P}` with all coefficients nonzero. -/
def InInterior {m : ℕ} (t : Fin m → (Fin n → F)) (s : Fin n → F) (P : Finset (Fin m))
    (x : Fin n → F) : Prop :=
  ∃ (a : F) (c : Fin m → F),
    a ≠ 0 ∧ (∀ i ∈ P, c i ≠ 0) ∧ x = a • s + ∑ i ∈ P, c i • t i

/-- If `S` is a proper set, `{s, t_0, ..., t_{m-1}}` is linearly independent, and no `t_i` has an
ordinary line into `S`, then for every subset `P ⊆ Fin m` there exists `x ∈ S` in the interior of
`span({t_i | i ∈ P} ∪ {s})`. -/
theorem exists_inInterior_of_no_ordinaryLine {m : ℕ} {S : Set (Fin n → F)} (_hS : IsProperSet S)
    {t : Fin m → (Fin n → F)} {s : Fin n → F} (hs : s ∈ S)
    (hli : LinearIndependent F (Fin.cons s t))
    (hno : ∀ i : Fin m, ∀ x ∈ S, ¬ IsOrdinaryLine S (t i) x)
    (P : Finset (Fin m)) :
    ∃ x ∈ S, InInterior t s P x := by
  classical
  induction P using Finset.induction with
  | empty =>
    exact ⟨s, hs, 1, fun _ => 0, one_ne_zero, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | @insert p R hp ih =>
    obtain ⟨x, hxS, a, c, ha, hc, rfl⟩ := ih
    have hnot_span : t p ∉ Submodule.span F ({a • s + ∑ i ∈ R, c i • t i} : Set (Fin n → F)) := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨μ, hμ⟩
      let w : Fin (m + 1) → F := Fin.cons (μ * a) (fun i =>
        if i = p then -1 else if i ∈ R then μ * c i else 0)
      have hsum : ∑ j : Fin (m + 1), w j • (Fin.cons s t : Fin (m + 1) → Fin n → F) j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ]
        have hsplit : ∑ i : Fin m, (if i = p then (-1 : F) else if i ∈ R then μ * c i else 0) •
            t i = (-1 : F) • t p + ∑ i ∈ R, (μ * c i) • t i := by
          have hp_mem : p ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
          rw [← Finset.add_sum_erase _ _ hp_mem]
          simp only [↓reduceIte]
          congr 1
          rw [← Finset.sum_subset (s₁ := R) (s₂ := Finset.univ.erase p)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hip : i ≠ p := fun h => hp (h ▸ hi)
            simp [hip, hi]
          · intro i hi
            exact Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hi), Finset.mem_univ i⟩
          · intro i hi hiR
            have hip : i ≠ p := (Finset.mem_erase.mp hi).1
            simp [hip, hiR]
        rw [hsplit]
        calc
          (μ * a) • s + ((-1 : F) • t p + ∑ i ∈ R, (μ * c i) • t i)
              = μ • (a • s + ∑ i ∈ R, c i • t i) - t p := by
                rw [smul_add, smul_smul, Finset.smul_sum]
                simp only [smul_smul, neg_one_smul]
                abel
          _ = t p - t p := by rw [hμ]
          _ = 0 := sub_self _
      have hzero := Fintype.linearIndependent_iff.mp hli w hsum
      have hp0 : w p.succ = 0 := hzero p.succ
      simp [w] at hp0
    have hnot_ord := hno p _ hxS
    unfold IsOrdinaryLine at hnot_ord
    push Not at hnot_ord
    obtain ⟨y, hyS, hy_span, hy_not_tp, hy_not_x⟩ := hnot_ord hxS hnot_span
    rw [Submodule.mem_span_pair] at hy_span
    obtain ⟨α, β, hy_eq⟩ := hy_span
    have hα : α ≠ 0 := by
      rintro rfl
      apply hy_not_x
      rw [Submodule.mem_span_singleton]
      exact ⟨β, by simpa using hy_eq⟩
    have hβ : β ≠ 0 := by
      rintro rfl
      apply hy_not_tp
      rw [Submodule.mem_span_singleton]
      exact ⟨α, by simpa using hy_eq⟩
    refine ⟨y, hyS, β * a, Function.update (fun i => β * c i) p α, mul_ne_zero hβ ha, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiR
      · simp [hα]
      · have hip : i ≠ p := fun h => hp (h ▸ hiR)
        simp [hip, mul_ne_zero hβ (hc i hiR)]
    · rw [Finset.sum_insert hp, Function.update_self, ← hy_eq, smul_add, smul_smul,
        Finset.smul_sum]
      have hsumR : ∑ i ∈ R, Function.update (fun j => β * c j) p α i • t i =
          ∑ i ∈ R, (β • (c i • t i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hip : i ≠ p := fun h => hp (h ▸ hi)
        simp [hip, smul_smul]
      rw [hsumR]
      abel

/-- Given a nonempty finite linearly independent set `T` and a nonzero vector `s`, dropping at most
one element of `T` yields a linearly independent family `Fin.cons s t` of size `T.card`. -/
private theorem exists_drop_one_li {T : Finset (Fin n → F)}
    (hT : LinearIndependent F ((↑) : T → (Fin n → F)))
    (hTne : T.Nonempty) {s : Fin n → F} (hs : s ≠ 0) :
    ∃ (t : Fin (T.card - 1) → (Fin n → F)),
      (∀ i, t i ∈ T) ∧ LinearIndependent F (Fin.cons s t) := by
  classical
  by_cases hs_span : s ∈ Submodule.span F (T : Set (Fin n → F))
  · rw [Submodule.mem_span_finset] at hs_span
    obtain ⟨c, _, hcs⟩ := hs_span
    have hex : ∃ x₀ ∈ T, c x₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hs
      rw [← hcs]
      exact Finset.sum_eq_zero fun x hx => by simp [h x hx]
    obtain ⟨x₀, hx₀T, hcx₀⟩ := hex
    let T' : Finset (Fin n → F) := T.erase x₀
    have hcard : T'.card = T.card - 1 := Finset.card_erase_of_mem hx₀T
    let e : Fin (T.card - 1) ≃ T' := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨fun i => (e i).1, fun i => Finset.mem_of_mem_erase (e i).2, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_succ] at hw
    simp only [Fin.cons_zero, Fin.cons_succ] at hw
    have hw_zero : w 0 = 0 := by
      let g : T → F := fun y =>
        w 0 * c y.1 + if hy : y.1 ∈ T' then w (e.symm ⟨y.1, hy⟩).succ else 0
      have hsumT : ∑ y : T, g y • y.1 = 0 := by
        have h1 : ∑ y : T, (w 0 * c y.1) • y.1 = w 0 • s := by
          rw [← hcs, Finset.smul_sum, ← Finset.sum_coe_sort T]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [smul_smul]
        have h2 : ∑ y : T, (if hy : y.1 ∈ T' then w (e.symm ⟨y.1, hy⟩).succ else 0) • y.1 =
            ∑ i : Fin (T.card - 1), w i.succ • (e i).1 := by
          rw [Finset.sum_coe_sort T (fun x =>
            (if hx : x ∈ T' then w (e.symm ⟨x, hx⟩).succ else 0) • x)]
          rw [← Finset.sum_subset (Finset.erase_subset x₀ T)]
          · rw [← Finset.sum_coe_sort T']
            refine Fintype.sum_equiv e.symm _ _ fun y => ?_
            simp [y.2]
          · intro x _ hxT'
            change x ∉ T' at hxT'
            simp [hxT']
        calc
          ∑ y : T, g y • y.1
              = ∑ y : T, (w 0 * c y.1) • y.1 +
                  ∑ y : T, (if hy : y.1 ∈ T' then w (e.symm ⟨y.1, hy⟩).succ else 0) • y.1 := by
                simp only [g, add_smul, Finset.sum_add_distrib]
          _ = w 0 • s + ∑ i : Fin (T.card - 1), w i.succ • (e i).1 := by rw [h1, h2]
          _ = 0 := hw
      have hg0 := Fintype.linearIndependent_iff.mp hT g hsumT ⟨x₀, hx₀T⟩
      have hx₀_not : x₀ ∉ T' := Finset.notMem_erase x₀ T
      simp only [g, hx₀_not, ↓reduceDIte, add_zero] at hg0
      exact (mul_eq_zero.mp hg0).resolve_right hcx₀
    intro j
    refine Fin.cases hw_zero (fun i => ?_) j
    rw [hw_zero, zero_smul, zero_add] at hw
    have hT'_li : LinearIndependent F (fun i : Fin (T.card - 1) => (e i).1) := by
      have hsub : LinearIndependent F (fun y : T' => y.1) :=
        hT.comp (fun y : T' => (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : T))
          (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
      exact hsub.comp e e.injective
    exact Fintype.linearIndependent_iff.mp hT'_li (fun k => w k.succ) hw i
  · obtain ⟨x₀, hx₀T⟩ := hTne
    let T' : Finset (Fin n → F) := T.erase x₀
    have hcard : T'.card = T.card - 1 := Finset.card_erase_of_mem hx₀T
    let e : Fin (T.card - 1) ≃ T' := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨fun i => (e i).1, fun i => Finset.mem_of_mem_erase (e i).2, ?_⟩
    have hT'_li : LinearIndependent F (fun i : Fin (T.card - 1) => (e i).1) := by
      have hsub : LinearIndependent F (fun y : T' => y.1) :=
        hT.comp (fun y : T' => (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : T))
          (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
      exact hsub.comp e e.injective
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_succ] at hw
    simp only [Fin.cons_zero, Fin.cons_succ] at hw
    have hw0 : w 0 = 0 := by
      by_contra h0
      apply hs_span
      have hs_eq : s = ∑ i : Fin (T.card - 1), (-(w 0)⁻¹ * w i.succ) • (e i).1 := by
        have h1 : w 0 • s = -(∑ i : Fin (T.card - 1), w i.succ • (e i).1) :=
          eq_neg_of_add_eq_zero_left hw
        calc
          s = (w 0)⁻¹ • (w 0 • s) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (w 0)⁻¹ • (-(∑ i : Fin (T.card - 1), w i.succ • (e i).1)) := by rw [h1]
          _ = ∑ i : Fin (T.card - 1), (-(w 0)⁻¹ * w i.succ) • (e i).1 := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, neg_mul, neg_smul]
      rw [hs_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_of_mem_erase (e i).2))
    rw [hw0, zero_smul, zero_add] at hw
    exact Fin.cases hw0 (Fintype.linearIndependent_iff.mp hT'_li (fun k => w k.succ) hw)

/-- If `S` is a nonempty finite proper set and `T` is a finite linearly independent set such that
no `t ∈ T` has an ordinary line into `S`, then `2 ^ (T.card - 1) ≤ S.card`. -/
theorem two_pow_sub_one_le_card_of_no_ordinaryLine {S T : Finset (Fin n → F)}
    (hS : IsProperSet (S : Set (Fin n → F))) (hSne : S.Nonempty)
    (hT : LinearIndependent F ((↑) : T → (Fin n → F)))
    (hno : ∀ t ∈ T, ∀ s ∈ S, ¬ IsOrdinaryLine (S : Set (Fin n → F)) t s) :
    2 ^ (T.card - 1) ≤ S.card := by
  classical
  by_cases hT0 : T.card = 0
  · simp [hT0, Finset.one_le_card.mpr hSne]
  have hTne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hT0)
  obtain ⟨s, hsS⟩ := hSne
  have hs0 : s ≠ 0 := fun h0 => hS.1 (h0 ▸ hsS)
  obtain ⟨t, htT, hli⟩ := exists_drop_one_li hT hTne hs0
  have hno' : ∀ i : Fin (T.card - 1), ∀ x ∈ (S : Set (Fin n → F)),
      ¬ IsOrdinaryLine (S : Set (Fin n → F)) (t i) x :=
    fun i x hx => hno (t i) (htT i) x hx
  let f : Finset (Fin (T.card - 1)) → (Fin n → F) :=
    fun P => (exists_inInterior_of_no_ordinaryLine hS hsS hli hno' P).choose
  have hf_mem : ∀ P, f P ∈ S :=
    fun P => (exists_inInterior_of_no_ordinaryLine hS hsS hli hno' P).choose_spec.1
  have hf_int : ∀ P, InInterior t s P (f P) :=
    fun P => (exists_inInterior_of_no_ordinaryLine hS hsS hli hno' P).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro P Q hPQ
    obtain ⟨a₁, c₁, _, hc₁, h₁⟩ := hf_int P
    obtain ⟨a₂, c₂, _, hc₂, h₂⟩ := hf_int Q
    have hdiff : (a₁ - a₂) • s +
        ∑ i : Fin (T.card - 1),
          ((if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0)) • t i = 0 := by
      have hP : ∑ i : Fin (T.card - 1), (if i ∈ P then c₁ i else 0) • t i =
          ∑ i ∈ P, c₁ i • t i := by
        rw [← Finset.sum_subset (Finset.subset_univ P)]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      have hQ : ∑ i : Fin (T.card - 1), (if i ∈ Q then c₂ i else 0) • t i =
          ∑ i ∈ Q, c₂ i • t i := by
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      calc
        (a₁ - a₂) • s + ∑ i : Fin (T.card - 1),
            ((if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0)) • t i
            = (a₁ • s + ∑ i ∈ P, c₁ i • t i) - (a₂ • s + ∑ i ∈ Q, c₂ i • t i) := by
              simp only [sub_smul, Finset.sum_sub_distrib, hP, hQ]
              abel
        _ = f P - f Q := by rw [← h₁, ← h₂]
        _ = 0 := sub_eq_zero.mpr hPQ
    let w : Fin ((T.card - 1) + 1) → F :=
      Fin.cons (a₁ - a₂) (fun i => (if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0))
    have hsum : ∑ j : Fin ((T.card - 1) + 1),
        w j • (Fin.cons s t : Fin ((T.card - 1) + 1) → Fin n → F) j = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [w] using hdiff
    have hw0 := Fintype.linearIndependent_iff.mp hli w hsum
    ext i
    have hi0 : (if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0) = 0 := hw0 i.succ
    constructor
    · intro hiP
      by_contra hiQ
      simp only [hiP, hiQ, ↓reduceIte, sub_zero] at hi0
      exact hc₁ i hiP hi0
    · intro hiQ
      by_contra hiP
      simp only [hiP, hiQ, ↓reduceIte, zero_sub, neg_eq_zero] at hi0
      exact hc₂ i hiQ hi0
  calc
    2 ^ (T.card - 1) = (Finset.univ : Finset (Finset (Fin (T.card - 1)))).card := by
      simp [Fintype.card_finset]
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun P _ => hf_mem P)

/-- Logarithmic form of `two_pow_sub_one_le_card_of_no_ordinaryLine`: if no element of a finite
linearly independent set `T` has an ordinary line into a nonempty finite proper set `S`, then
`|T| ≤ log₂ |S| + 1`. -/
theorem card_le_logb_add_one_of_no_ordinaryLine {S T : Finset (Fin n → F)}
    (hS : IsProperSet (S : Set (Fin n → F))) (hSne : S.Nonempty)
    (hT : LinearIndependent F ((↑) : T → (Fin n → F)))
    (hno : ∀ t ∈ T, ∀ s ∈ S, ¬ IsOrdinaryLine (S : Set (Fin n → F)) t s) :
    (T.card : ℝ) ≤ Real.logb 2 (S.card : ℝ) + 1 := by
  have hpow := two_pow_sub_one_le_card_of_no_ordinaryLine hS hSne hT hno
  by_cases hT0 : T.card = 0
  · have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hSne
    have hlog : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) hS1
    simp [hT0]
    linarith
  have h1 : (2 : ℝ) ^ (T.card - 1) ≤ (S.card : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (T.card - 1) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hsub : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero hT0), Nat.cast_one]
  rw [hsub] at hlog
  linarith

/-- If `S` is a finite proper set and `T` is a finite linearly independent set with
`S.card < 2 ^ (T.card - 1)` (in particular when `T.card ≥ log₂ S.card + 2`), then
`span S ≤ ⨆ t ∈ T, ⨆ W ∈ ordinaryLines t S, W`. -/
theorem span_le_biSup_ordinaryLines {S T : Finset (Fin n → F)}
    (hS : IsProperSet (S : Set (Fin n → F)))
    (hT : LinearIndependent F ((↑) : T → (Fin n → F)))
    (hsize : S.card < 2 ^ (T.card - 1)) :
    Submodule.span F (S : Set (Fin n → F)) ≤
      ⨆ t ∈ T, ⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W := by
  classical
  set V : Submodule F (Fin n → F) :=
    ⨆ t ∈ T, ⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W
  rw [Submodule.span_le]
  intro s hsS
  by_contra hsV
  have hs0 : s ≠ 0 := fun h0 => hS.1 (h0 ▸ hsS)
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty] at hsize
    have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨s, hsS⟩
    omega
  obtain ⟨t, htT, hli⟩ := exists_drop_one_li hT hTne hs0
  have hstep_in_V : ∀ (i : Fin (T.card - 1)) (x : Fin n → F),
      t i ∈ V → x ∈ S → x ∉ V →
      t i ∉ Submodule.span F ({x} : Set (Fin n → F)) →
      ∃ y ∈ S, y ∉ V ∧ y ∈ Submodule.span F ({t i, x} : Set (Fin n → F)) ∧
        y ∉ Submodule.span F ({t i} : Set (Fin n → F)) ∧
        y ∉ Submodule.span F ({x} : Set (Fin n → F)) := by
    intro i x htiV hxS hxV hnot_span
    have hnot_ordS : ¬ IsOrdinaryLine (S : Set (Fin n → F)) (t i) x := by
      intro hord
      apply hxV
      have hW_le : Submodule.span F ({t i, x} : Set (Fin n → F)) ≤ V := by
        refine le_iSup₂_of_le (t i) (htT i) ?_
        exact le_iSup₂_of_le (Submodule.span F {t i, x}) ⟨x, hord, rfl⟩ le_rfl
      exact hW_le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    unfold IsOrdinaryLine at hnot_ordS
    push Not at hnot_ordS
    obtain ⟨y, hyS, hy_span, hy_not_ti, hy_not_x⟩ := hnot_ordS hxS hnot_span
    have hyV : y ∉ V := by
      intro hy_in_V
      rw [Submodule.mem_span_pair] at hy_span
      obtain ⟨α, β, hy_eq⟩ := hy_span
      have hβ : β ≠ 0 := by
        rintro rfl
        apply hy_not_ti
        rw [Submodule.mem_span_singleton]
        exact ⟨α, by simpa using hy_eq⟩
      have hx_eq : x = β⁻¹ • (y - α • t i) := by
        rw [← hy_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ, one_smul]
      apply hxV
      rw [hx_eq]
      exact V.smul_mem β⁻¹ (V.sub_mem hy_in_V (V.smul_mem α htiV))
    exact ⟨y, hyS, hyV, hy_span, hy_not_ti, hy_not_x⟩
  have hstep_not_V : ∀ (i : Fin (T.card - 1)) (x : Fin n → F),
      t i ∉ V → x ∈ S →
      t i ∉ Submodule.span F ({x} : Set (Fin n → F)) →
      ∃ y ∈ S, y ∈ Submodule.span F ({t i, x} : Set (Fin n → F)) ∧
        y ∉ Submodule.span F ({t i} : Set (Fin n → F)) ∧
        y ∉ Submodule.span F ({x} : Set (Fin n → F)) := by
    intro i x htiV hxS hnot_span
    have hnot_ordS : ¬ IsOrdinaryLine (S : Set (Fin n → F)) (t i) x := by
      intro hord
      apply htiV
      have hW_le : Submodule.span F ({t i, x} : Set (Fin n → F)) ≤ V := by
        refine le_iSup₂_of_le (t i) (htT i) ?_
        exact le_iSup₂_of_le (Submodule.span F {t i, x}) ⟨x, hord, rfl⟩ le_rfl
      exact hW_le (Submodule.subset_span (Set.mem_insert _ _))
    unfold IsOrdinaryLine at hnot_ordS
    push Not at hnot_ordS
    exact hnot_ordS hxS hnot_span
  have hnot_span_int : ∀ {R : Finset (Fin (T.card - 1))} {p : Fin (T.card - 1)} {x : Fin n → F},
      p ∉ R → InInterior t s R x → t p ∉ Submodule.span F ({x} : Set (Fin n → F)) := by
    intro R p x hp ⟨a, c, _, _, hx⟩
    subst hx
    rw [Submodule.mem_span_singleton]
    rintro ⟨μ, hμ⟩
    let w : Fin ((T.card - 1) + 1) → F := Fin.cons (μ * a) (fun i =>
      if i = p then -1 else if i ∈ R then μ * c i else 0)
    have hsum : ∑ j : Fin ((T.card - 1) + 1),
        w j • (Fin.cons s t : Fin ((T.card - 1) + 1) → Fin n → F) j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      have hsplit : ∑ i : Fin (T.card - 1),
          (if i = p then (-1 : F) else if i ∈ R then μ * c i else 0) • t i =
          (-1 : F) • t p + ∑ i ∈ R, (μ * c i) • t i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        simp only [↓reduceIte]
        congr 1
        rw [← Finset.sum_subset (s₁ := R) (s₂ := Finset.univ.erase p)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ p := fun h => hp (h ▸ hi)
          simp [hip, hi]
        · intro i hi
          exact Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hi), Finset.mem_univ i⟩
        · intro i hi hiR
          simp [(Finset.mem_erase.mp hi).1, hiR]
      rw [hsplit]
      calc
        (μ * a) • s + ((-1 : F) • t p + ∑ i ∈ R, (μ * c i) • t i)
            = μ • (a • s + ∑ i ∈ R, c i • t i) - t p := by
              rw [smul_add, smul_smul, Finset.smul_sum]
              simp only [smul_smul, neg_one_smul]
              abel
        _ = t p - t p := by rw [hμ]
        _ = 0 := sub_self _
    have hp0 := Fintype.linearIndependent_iff.mp hli w hsum p.succ
    simp [w] at hp0
  have hlift_int : ∀ {R : Finset (Fin (T.card - 1))} {p : Fin (T.card - 1)} {x y : Fin n → F},
      p ∉ R → InInterior t s R x →
      y ∈ Submodule.span F ({t p, x} : Set (Fin n → F)) →
      y ∉ Submodule.span F ({t p} : Set (Fin n → F)) →
      y ∉ Submodule.span F ({x} : Set (Fin n → F)) →
      InInterior t s (insert p R) y := by
    intro R p x y hp ⟨a, c, ha, hc, hx⟩ hy_span hy_not_tp hy_not_x
    subst hx
    rw [Submodule.mem_span_pair] at hy_span
    obtain ⟨α, β, hy_eq⟩ := hy_span
    have hα : α ≠ 0 := by
      rintro rfl; apply hy_not_x; rw [Submodule.mem_span_singleton]
      exact ⟨β, by simpa using hy_eq⟩
    have hβ : β ≠ 0 := by
      rintro rfl; apply hy_not_tp; rw [Submodule.mem_span_singleton]
      exact ⟨α, by simpa using hy_eq⟩
    refine ⟨β * a, Function.update (fun i => β * c i) p α, mul_ne_zero hβ ha, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiR
      · simp [hα]
      · simp [show i ≠ p from fun h => hp (h ▸ hiR), mul_ne_zero hβ (hc i hiR)]
    · rw [Finset.sum_insert hp, Function.update_self, ← hy_eq, smul_add, smul_smul,
        Finset.smul_sum]
      have hsumR : ∑ i ∈ R, Function.update (fun j => β * c j) p α i • t i =
          ∑ i ∈ R, (β • (c i • t i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [show i ≠ p from fun h => hp (h ▸ hi), smul_smul]
      rw [hsumR]; abel
  have hstage1 : ∀ P₀ : Finset (Fin (T.card - 1)), (∀ i ∈ P₀, t i ∈ V) →
      ∃ x ∈ S, x ∉ V ∧ InInterior t s P₀ x := by
    intro P₀
    induction P₀ using Finset.induction with
    | empty =>
      intro _
      exact ⟨s, hsS, hsV, 1, fun _ => 0, one_ne_zero, fun _ h => (Finset.notMem_empty _ h).elim,
        by simp⟩
    | @insert p R hp ih =>
      intro hV
      obtain ⟨x, hxS, hxV, hxInt⟩ := ih fun i hi => hV i (Finset.mem_insert_of_mem hi)
      have hnot := hnot_span_int hp hxInt
      obtain ⟨y, hyS, hyV, hy_span, hy_nt, hy_nx⟩ :=
        hstep_in_V p x (hV p (Finset.mem_insert_self p R)) hxS hxV hnot
      exact ⟨y, hyS, hyV, hlift_int hp hxInt hy_span hy_nt hy_nx⟩
  have hstage2 : ∀ P : Finset (Fin (T.card - 1)), ∃ x ∈ S, InInterior t s P x := by
    intro P
    let P₀ := P.filter (fun i => t i ∈ V)
    let P₁ := P.filter (fun i => t i ∉ V)
    have hP_eq : P = P₀ ∪ P₁ := by
      ext i
      simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_left]
      intro i h0 h1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    rw [hP_eq]
    have hP₁_not : ∀ i ∈ P₁, t i ∉ V := fun i hi => (Finset.mem_filter.mp hi).2
    suffices ∀ Q : Finset (Fin (T.card - 1)), Disjoint P₀ Q → (∀ i ∈ Q, t i ∉ V) →
        ∃ x ∈ S, InInterior t s (P₀ ∪ Q) x from this P₁ hdisj hP₁_not
    intro Q
    induction Q using Finset.induction with
    | empty =>
      intro _ _
      rw [Finset.union_empty]
      obtain ⟨x, hxS, _, hxInt⟩ := hstage1 P₀ (fun i hi => (Finset.mem_filter.mp hi).2)
      exact ⟨x, hxS, hxInt⟩
    | @insert p R hp ih =>
      intro hdisjQ hQ_not
      have hdisjR : Disjoint P₀ R := Disjoint.mono_right (Finset.subset_insert p R) hdisjQ
      obtain ⟨x, hxS, hxInt⟩ := ih hdisjR (fun i hi => hQ_not i (Finset.mem_insert_of_mem hi))
      have hp_not_union : p ∉ P₀ ∪ R := by
        rw [Finset.mem_union]
        rintro (hp0 | hpR)
        · exact Finset.disjoint_left.mp hdisjQ hp0 (Finset.mem_insert_self p R)
        · exact hp hpR
      have hnot := hnot_span_int hp_not_union hxInt
      obtain ⟨y, hyS, hy_span, hy_nt, hy_nx⟩ :=
        hstep_not_V p x (hQ_not p (Finset.mem_insert_self p R)) hxS hnot
      rw [Finset.union_insert]
      exact ⟨y, hyS, hlift_int hp_not_union hxInt hy_span hy_nt hy_nx⟩
  let f : Finset (Fin (T.card - 1)) → (Fin n → F) := fun P => (hstage2 P).choose
  have hf_mem : ∀ P, f P ∈ S := fun P => (hstage2 P).choose_spec.1
  have hf_int : ∀ P, InInterior t s P (f P) := fun P => (hstage2 P).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro P Q hPQ
    obtain ⟨a₁, c₁, _, hc₁, h₁⟩ := hf_int P
    obtain ⟨a₂, c₂, _, hc₂, h₂⟩ := hf_int Q
    have hdiff : (a₁ - a₂) • s +
        ∑ i : Fin (T.card - 1),
          ((if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0)) • t i = 0 := by
      have hP : ∑ i : Fin (T.card - 1), (if i ∈ P then c₁ i else 0) • t i =
          ∑ i ∈ P, c₁ i • t i := by
        rw [← Finset.sum_subset (Finset.subset_univ P)]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      have hQ : ∑ i : Fin (T.card - 1), (if i ∈ Q then c₂ i else 0) • t i =
          ∑ i ∈ Q, c₂ i • t i := by
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      calc
        (a₁ - a₂) • s + ∑ i : Fin (T.card - 1),
            ((if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0)) • t i
            = (a₁ • s + ∑ i ∈ P, c₁ i • t i) - (a₂ • s + ∑ i ∈ Q, c₂ i • t i) := by
              simp only [sub_smul, Finset.sum_sub_distrib, hP, hQ]
              abel
        _ = f P - f Q := by rw [← h₁, ← h₂]
        _ = 0 := sub_eq_zero.mpr hPQ
    let w : Fin ((T.card - 1) + 1) → F :=
      Fin.cons (a₁ - a₂) (fun i => (if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0))
    have hsum : ∑ j : Fin ((T.card - 1) + 1),
        w j • (Fin.cons s t : Fin ((T.card - 1) + 1) → Fin n → F) j = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [w] using hdiff
    have hw0 := Fintype.linearIndependent_iff.mp hli w hsum
    ext i
    have hi0 : (if i ∈ P then c₁ i else 0) - (if i ∈ Q then c₂ i else 0) = 0 := hw0 i.succ
    constructor
    · intro hiP
      by_contra hiQ
      simp only [hiP, hiQ, ↓reduceIte, sub_zero] at hi0
      exact hc₁ i hiP hi0
    · intro hiQ
      by_contra hiP
      simp only [hiP, hiQ, ↓reduceIte, zero_sub, neg_eq_zero] at hi0
      exact hc₂ i hiQ hi0
  have hcard_le : 2 ^ (T.card - 1) ≤ S.card := by
    calc
      2 ^ (T.card - 1) = (Finset.univ : Finset (Finset (Fin (T.card - 1)))).card := by
        simp [Fintype.card_finset]
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun P _ => hf_mem P)
  omega

/-- Subadditivity of `Module.finrank` over finite suprema of submodules of `Fin n → F`. -/
private theorem finrank_biSup_le_sum {ι : Type*} (s : Finset ι)
    (W : ι → Submodule F (Fin n → F)) :
    Module.finrank F (⨆ i ∈ s, W i : Submodule F (Fin n → F)) ≤
      ∑ i ∈ s, Module.finrank F (W i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    calc
      Module.finrank F (W a ⊔ ⨆ i ∈ s, W i : Submodule F (Fin n → F))
          ≤ Module.finrank F (W a) + Module.finrank F (⨆ i ∈ s, W i : Submodule F (Fin n → F)) := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq (W a)
              (⨆ i ∈ s, W i : Submodule F (Fin n → F))
            omega
      _ ≤ Module.finrank F (W a) + ∑ i ∈ s, Module.finrank F (W i) := Nat.add_le_add_left ih _

/-- Given a nonempty finite proper set `S ⊂ F^n` and a finite linearly independent set `T ⊂ F^n`
of size at least `log₂ |S| + 2`, there exists `t ∈ T` whose ordinary lines into `S` span a subspace
of dimension at least `dim(span S) / (log₂ |S| + 2)`. -/
theorem exists_finrank_ordinaryLines_ge {S T : Finset (Fin n → F)}
    (hS : IsProperSet (S : Set (Fin n → F))) (hSne : S.Nonempty)
    (hT : LinearIndependent F ((↑) : T → (Fin n → F)))
    (hTcard : Real.logb 2 (S.card : ℝ) + 2 ≤ (T.card : ℝ)) :
    ∃ t ∈ T,
      (Module.finrank F (Submodule.span F (S : Set (Fin n → F))) : ℝ) /
        (Real.logb 2 (S.card : ℝ) + 2) ≤
      (Module.finrank F
        (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) : ℝ) := by
  classical
  let k : ℕ := Nat.log 2 S.card + 2
  have hk_le_real : (k : ℝ) ≤ Real.logb 2 (S.card : ℝ) + 2 := by
    have hlog_le : (Nat.log 2 S.card : ℝ) ≤ Real.logb 2 (S.card : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 S.card) ≤ (S.card : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hSne)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 S.card) := by positivity
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at this
    dsimp only [k]
    push_cast
    linarith
  have hk_le_T : k ≤ T.card := by
    have : (k : ℝ) ≤ (T.card : ℝ) := hk_le_real.trans hTcard
    exact_mod_cast this
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hk_le_T
  have hT₀_li : LinearIndependent F ((↑) : T₀ → (Fin n → F)) :=
    hT.comp (fun x : T₀ => (⟨x.1, hT₀sub x.2⟩ : T))
      (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
  have hlt : S.card < 2 ^ (T₀.card - 1) := by
    rw [hT₀card]
    change S.card < 2 ^ (Nat.log 2 S.card + 1)
    exact Nat.lt_pow_succ_log_self (by norm_num) S.card
  have hspan_le := span_le_biSup_ordinaryLines hS hT₀_li hlt
  have hdim_le : Module.finrank F (Submodule.span F (S : Set (Fin n → F))) ≤
      ∑ t ∈ T₀, Module.finrank F
        (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) :=
    (Submodule.finrank_mono hspan_le).trans (finrank_biSup_le_sum T₀ _)
  have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by rw [hT₀card]; omega)
  obtain ⟨t, htT₀, htmax⟩ := Finset.exists_max_image T₀
    (fun t => Module.finrank F
      (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F))) hT₀ne
  have hsum_le :
      ∑ u ∈ T₀, Module.finrank F
        (⨆ W ∈ ordinaryLines u (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) ≤
      T₀.card * Module.finrank F
        (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) := by
    calc
      ∑ u ∈ T₀, Module.finrank F
          (⨆ W ∈ ordinaryLines u (S : Set (Fin n → F)), W : Submodule F (Fin n → F))
          ≤ ∑ _u ∈ T₀, Module.finrank F
              (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) :=
            Finset.sum_le_sum fun u hu => htmax u hu
      _ = T₀.card * Module.finrank F
            (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) := by
            simp
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hSne
  have hdenom_pos : 0 < Real.logb 2 (S.card : ℝ) + 2 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hS1
    linarith
  refine ⟨t, hT₀sub htT₀, ?_⟩
  rw [div_le_iff₀ hdenom_pos]
  have hcast : (Module.finrank F (Submodule.span F (S : Set (Fin n → F))) : ℝ) ≤
      (k : ℝ) * (Module.finrank F
        (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) : ℝ) := by
    have hle := hdim_le.trans hsum_le
    rw [hT₀card] at hle
    exact_mod_cast hle
  calc
    (Module.finrank F (Submodule.span F (S : Set (Fin n → F))) : ℝ)
        ≤ (k : ℝ) * (Module.finrank F
            (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) : ℝ) :=
          hcast
    _ ≤ (Real.logb 2 (S.card : ℝ) + 2) *
          (Module.finrank F
            (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) : ℝ) :=
        mul_le_mul_of_nonneg_right hk_le_real (Nat.cast_nonneg _)
    _ = (Module.finrank F
          (⨆ W ∈ ordinaryLines t (S : Set (Fin n → F)), W : Submodule F (Fin n → F)) : ℝ) *
          (Real.logb 2 (S.card : ℝ) + 2) := mul_comm _ _

end Core

end CslibFrontier.Foundations.LinearAlgebra.OrdinaryLines
