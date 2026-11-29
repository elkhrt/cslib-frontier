module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Ky Fan Lemma and Octahedral Tucker Lemma

Purely combinatorial proof, via modulo-`2` double counting on signed permutations and alternating
chains without topological machinery, of Ky Fan's combinatorial parity lemma and Octahedral
Tucker's lemma (`octahedral_tucker`).

## Main declarations

* `CslibFrontier.Foundations.Combinatorics.Sign`: ternary signs `{-1, 0, +1}`.
* `CslibFrontier.Foundations.Combinatorics.SignVec`: ternary sign vectors `Fin N → Sign`, with
  antipodal negation (`SignVec.neg`), support (`SignVec.supp`), and face-extension order
  (`SignVec.Extends`).
* `CslibFrontier.Foundations.Combinatorics.octahedral_tucker`: Octahedral Tucker's lemma.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset

section OctahedralTuckerAndKyFan

/-- A ternary sign in `{-1, 0, +1}`. -/
inductive Sign : Type
  | neg : Sign
  | zero : Sign
  | pos : Sign
  deriving DecidableEq

/-- Negation of a `Sign`. -/
@[expose] def Sign.negOp : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

lemma Sign.negOp_negOp (s : Sign) : s.negOp.negOp = s := by
  cases s <;> rfl

/-- Negation of `Sign.pos` is `Sign.neg`. -/
theorem Sign.negOp_pos : Sign.pos.negOp = .neg := rfl

/-- Negation of `Sign.neg` is `Sign.pos`. -/
theorem Sign.negOp_neg : Sign.neg.negOp = .pos := rfl

/-- Negation of `Sign.zero` is `Sign.zero`. -/
theorem Sign.negOp_zero : Sign.zero.negOp = .zero := rfl

/-- A sign vector of length `N`. -/
abbrev SignVec (N : ℕ) : Type := Fin N → Sign

/-- Coordinatewise negation of a sign vector. -/
@[expose] def SignVec.neg {N : ℕ} (v : SignVec N) : SignVec N :=
  fun i => (v i).negOp

/-- Coordinatewise evaluation of `SignVec.neg`. -/
theorem SignVec.neg_apply {N : ℕ} (v : SignVec N) (i : Fin N) :
    v.neg i = (v i).negOp := rfl

/-- Support of a sign vector: coordinates where `v i ≠ .zero`. -/
@[expose] def SignVec.supp {N : ℕ} (v : SignVec N) : Finset (Fin N) :=
  Finset.univ.filter (fun i => v i ≠ .zero)

/-- Membership characterization for `SignVec.supp`. -/
theorem SignVec.mem_supp {N : ℕ} {v : SignVec N} {i : Fin N} :
    i ∈ v.supp ↔ v i ≠ .zero := by
  simp [SignVec.supp]

/-- Support-preserving extension order `u ⪯ v` on sign vectors: every nonzero coordinate of `u`
agrees with `v`. -/
@[expose] def SignVec.Extends {N : ℕ} (u v : SignVec N) : Prop :=
  ∀ i : Fin N, u i ≠ .zero → v i = u i

/-- A signed permutation on `Fin N`: a permutation `π` together with a sign assignment `ε`. -/
private abbrev SignedPerm (N : ℕ) := Equiv.Perm (Fin N) × (Fin N → Bool)

/-- The `r`-th vector (of support size `r + 1`) in the maximal chain associated to `(π, ε)`. -/
private def chainVec {N : ℕ} (sp : SignedPerm N) (r : Fin N) : SignVec N :=
  fun i => if (sp.1.symm i).val ≤ r.val then (if sp.2 i then .pos else .neg) else .zero

private lemma chainVec_supp_card {N : ℕ} (sp : SignedPerm N) (r : Fin N) :
    (chainVec sp r).supp.card = r.val + 1 := by
  have heq : (chainVec sp r).supp =
      (Finset.univ.filter (fun j : Fin N => j.val ≤ r.val)).image sp.1 := by
    ext i
    rw [SignVec.supp, Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hne
      dsimp only [chainVec] at hne
      have hle : (sp.1.symm i).val ≤ r.val := by
        by_contra hgt
        exact hne (ite_eq_right_iff.mpr fun h => (hgt h).elim)
      exact ⟨sp.1.symm i, hle, sp.1.apply_symm_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      dsimp only [chainVec]
      simp only [Equiv.symm_apply_apply]
      rw [ite_eq_left_iff.mpr fun h => (h hj).elim]
      have hbool : ∀ b : Bool, (if b = true then Sign.pos else Sign.neg) ≠ Sign.zero := by decide
      exact hbool (sp.2 (sp.1 j))
  rw [heq, Finset.card_image_of_injective _ sp.1.injective]
  have hbij : (Finset.univ.filter (fun j : Fin N => j.val ≤ r.val)).image Fin.val =
      Finset.range (r.val + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · intro ha; exact ⟨⟨a, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]

private lemma chainVec_nonempty {N : ℕ} (sp : SignedPerm N) (r : Fin N) :
    (chainVec sp r).supp.Nonempty := by
  rw [← Finset.card_pos, chainVec_supp_card]
  omega

private lemma chainVec_extends {N : ℕ} (sp : SignedPerm N) {r₁ r₂ : Fin N} (h : r₁.val ≤ r₂.val) :
    SignVec.Extends (chainVec sp r₁) (chainVec sp r₂) := by
  intro i hi
  dsimp only [chainVec] at hi ⊢
  by_cases h1 : (sp.1.symm i).val ≤ r₁.val
  · simp [h1, le_trans h1 h]
  · exfalso; simp [h1] at hi

private lemma chainVec_neg {N : ℕ} (sp : SignedPerm N) (r : Fin N) :
    chainVec (sp.1, fun i => !sp.2 i) r = (chainVec sp r).neg := by
  ext i
  dsimp only [chainVec, SignVec.neg]
  by_cases h : (sp.1.symm i).val ≤ r.val
  · simp only [h, ↓reduceIte]
    have hbool : ∀ b : Bool,
        (if (!b) = true then Sign.pos else Sign.neg) =
          (if b = true then Sign.pos else Sign.neg).negOp := by decide
    exact hbool (sp.2 i)
  · simp only [h, ↓reduceIte]
    rfl

/-- A function `f : Fin d → ℤ` is `(sign, d)`-alternating if all `f i` are nonzero, have pairwise
distinct absolute values, and when ordered by increasing absolute value their signs alternate
starting with `sign` (`true` = positive, `false` = negative). -/
private def IsAltTuple {d : ℕ} (startPos : Bool) (f : Fin d → ℤ) : Prop :=
  (∀ i, f i ≠ 0) ∧
  (∀ i j, i ≠ j → (f i).natAbs ≠ (f j).natAbs) ∧
  ∀ i : Fin d,
    let rank := (Finset.univ.filter (fun j : Fin d => (f j).natAbs < (f i).natAbs)).card
    if (rank % 2 = 0) = startPos then 0 < f i else f i < 0

private instance instDecidableIsAltTuple {d : ℕ} (startPos : Bool) (f : Fin d → ℤ) :
    Decidable (IsAltTuple startPos f) := by
  unfold IsAltTuple
  infer_instance

private lemma isAltTuple_neg {d : ℕ} (startPos : Bool) (f : Fin d → ℤ) :
    IsAltTuple (!startPos) (fun i => -f i) ↔ IsAltTuple startPos f := by
  unfold IsAltTuple
  constructor <;> rintro ⟨h0, hinj, hsign⟩
  · refine ⟨fun i => neg_ne_zero.mp (h0 i),
      fun i j hij => by simpa [Int.natAbs_neg] using hinj i j hij, fun i => ?_⟩
    have hi := hsign i
    simp only [Int.natAbs_neg] at hi
    cases startPos <;>
      by_cases hr : (Finset.univ.filter (fun j : Fin d =>
        (f j).natAbs < (f i).natAbs)).card % 2 = 0 <;>
      simp_all
  · refine ⟨fun i => neg_ne_zero.mpr (h0 i),
      fun i j hij => by simpa [Int.natAbs_neg] using hinj i j hij, fun i => ?_⟩
    have hi := hsign i
    simp only [Int.natAbs_neg]
    cases startPos <;>
      by_cases hr : (Finset.univ.filter (fun j : Fin d =>
        (f j).natAbs < (f i).natAbs)).card % 2 = 0 <;>
      simp_all

private lemma isAltTuple_comp_equiv {d : ℕ} (startPos : Bool) (f : Fin d → ℤ) (e : Fin d ≃ Fin d) :
    IsAltTuple startPos (f ∘ e) ↔ IsAltTuple startPos f := by
  unfold IsAltTuple
  constructor <;> rintro ⟨h0, hinj, hsign⟩
  · refine ⟨fun i => by simpa using h0 (e.symm i),
      fun i j hij => by
        simpa using hinj (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h)),
      fun i => ?_⟩
    have hi := hsign (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
    have hcard : (Finset.univ.filter (fun j : Fin d => (f (e j)).natAbs < (f i).natAbs)).card =
        (Finset.univ.filter (fun j : Fin d => (f j).natAbs < (f i).natAbs)).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj; simp_all
      · intro j₁ _ j₂ _ h; exact e.injective h
      · intro b hb; exact ⟨e.symm b, by simp_all, by simp⟩
    rwa [hcard] at hi
  · refine ⟨fun i => h0 (e i),
      fun i j hij => hinj (e i) (e j) (fun h => hij (e.injective h)),
      fun i => ?_⟩
    have hi := hsign (e i)
    have hcard : (Finset.univ.filter (fun j : Fin d => (f (e j)).natAbs < (f (e i)).natAbs)).card =
        (Finset.univ.filter (fun j : Fin d => (f j).natAbs < (f (e i)).natAbs)).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj; simp_all
      · intro j₁ _ j₂ _ h; exact e.injective h
      · intro b hb; exact ⟨e.symm b, by simp_all, by simp⟩
    simpa [Function.comp_apply, hcard] using hi

/-- Key finite parity lemma for Ky Fan's proof:
Given `f : Fin (d + 1) → ℤ` with all `f i ≠ 0` and NO opposite pair (`∀ i j, f i ≠ -f j`),
the number of indices `r : Fin (d + 1)` such that deleting `r` yields a `(+, d)`-alternating
tuple is odd if and only if `f` itself is `(+, d + 1)`-alternating or `(-, d + 1)`-alternating. -/
private lemma val_succAbove {d : ℕ} (a : Fin (d + 1)) (b : Fin d) :
    (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
  by_cases h : b.val < a.val
  · rw [Fin.succAbove_of_castSucc_lt a b (Fin.lt_def.mpr h)]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc a b (Fin.le_def.mpr (by simp; omega))]; simp [h]

private def finRemove {d : ℕ} (a x : Fin (d + 1)) (hx : x ≠ a) : Fin d :=
  if h : x.val < a.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private lemma succAbove_finRemove {d : ℕ} (a x : Fin (d + 1)) (hx : x ≠ a) :
    a.succAbove (finRemove a x hx) = x := by
  ext
  rw [val_succAbove]
  have hne : x.val ≠ a.val := fun heq => hx (Fin.ext heq)
  by_cases h : x.val < a.val
  · simp only [finRemove, h, ↓reduceDIte]; split_ifs <;> omega
  · simp only [finRemove, h, ↓reduceDIte]; split_ifs <;> omega

private lemma card_alt_deletions_mod_two {d : ℕ} (f : Fin (d + 1) → ℤ)
    (h0 : ∀ i, f i ≠ 0) (hno : ∀ i j, f i ≠ -f j) :
    (Finset.univ.filter (fun r : Fin (d + 1) => IsAltTuple true (f ∘ r.succAbove))).card % 2 =
      if IsAltTuple true f ∨ IsAltTuple false f then 1 else 0 := by
  by_cases hinj : ∀ i j : Fin (d + 1), i ≠ j → (f i).natAbs ≠ (f j).natAbs
  · -- All `d + 1` elements have distinct absolute values. Sort them by absolute value!
    let rank : Fin (d + 1) → Fin (d + 1) := fun i =>
      ⟨(Finset.univ.filter (fun j : Fin (d + 1) => (f j).natAbs < (f i).natAbs)).card, by
        have hlt : (Finset.univ.filter (fun j : Fin (d + 1) => (f j).natAbs < (f i).natAbs)).card <
            (Finset.univ : Finset (Fin (d + 1))).card := by
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro heq
          have : i ∈ Finset.univ.filter (fun j : Fin (d + 1) => (f j).natAbs < (f i).natAbs) :=
            heq.symm ▸ Finset.mem_univ i
          simp at this
        simpa using hlt⟩
    have hrank_mono : ∀ i j : Fin (d + 1), (f i).natAbs < (f j).natAbs →
        (rank i).val < (rank j).val := by
      intro i j hij
      dsimp only [rank]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lt_trans hk hij
      · intro heq
        have hi_mem :
            i ∈ Finset.univ.filter (fun k : Fin (d + 1) => (f k).natAbs < (f j).natAbs) := by
          simp [hij]
        rw [← heq] at hi_mem
        simp at hi_mem
    have hrank_inj : Function.Injective rank := by
      intro i j heq
      by_contra hne
      have habs := hinj i j hne
      rcases lt_or_gt_of_ne habs with hlt | hgt
      · exact ne_of_lt (hrank_mono i j hlt) (congrArg Fin.val heq)
      · exact ne_of_gt (hrank_mono j i hgt) (congrArg Fin.val heq)
    let e : Fin (d + 1) ≃ Fin (d + 1) :=
      Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
    let g : Fin (d + 1) → ℤ := f ∘ e.symm
    have hg_mono : ∀ a b : Fin (d + 1), a.val < b.val → (g a).natAbs < (g b).natAbs := by
      intro a b hab
      by_contra hge
      push Not at hge
      have hne : e.symm a ≠ e.symm b :=
        fun h => ne_of_lt hab (congrArg Fin.val (e.symm.injective h))
      have hlt : (g b).natAbs < (g a).natAbs :=
        lt_of_le_of_ne hge (hinj (e.symm b) (e.symm a) hne.symm)
      have hr := hrank_mono (e.symm b) (e.symm a) hlt
      have hea : rank (e.symm a) = a := e.apply_symm_apply a
      have heb : rank (e.symm b) = b := e.apply_symm_apply b
      rw [hea, heb] at hr
      omega
    have hg_rank : ∀ a : Fin (d + 1),
        (Finset.univ.filter (fun b : Fin (d + 1) => (g b).natAbs < (g a).natAbs)).card = a.val := by
      intro a
      have hfilt : Finset.univ.filter (fun b : Fin (d + 1) => (g b).natAbs < (g a).natAbs) =
          Finset.univ.filter (fun b : Fin (d + 1) => b.val < a.val) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [Fin.ext heq] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hg_mono a b hgt)
        · exact hg_mono b a
      rw [hfilt]
      have hbij : (Finset.univ.filter (fun b : Fin (d + 1) => b.val < a.val)).image Fin.val =
          Finset.range a.val := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    -- Characterize `IsAltTuple s f` in terms of `g`:
    have halt_iff : ∀ s : Bool, IsAltTuple s f ↔
        ∀ a : Fin (d + 1), if (a.val % 2 = 0) = s then 0 < g a else g a < 0 := by
      intro s
      rw [← isAltTuple_comp_equiv s f e.symm]
      unfold IsAltTuple
      constructor
      · rintro ⟨_, _, hsign⟩ a
        have ha := hsign a
        dsimp only [Function.comp_apply] at ha
        change if ((Finset.univ.filter (fun b : Fin (d + 1) =>
          (g b).natAbs < (g a).natAbs)).card % 2 = 0) = s then 0 < g a else g a < 0 at ha
        rwa [hg_rank a] at ha
      · intro hsign
        refine ⟨fun a => h0 (e.symm a),
          fun a b hab => hinj (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)),
          fun a => ?_⟩
        change if ((Finset.univ.filter (fun b : Fin (d + 1) =>
          (g b).natAbs < (g a).natAbs)).card % 2 = 0) = s then 0 < g a else g a < 0
        rw [hg_rank a]
        exact hsign a
    -- Characterize `IsAltTuple true (f ∘ r.succAbove)` via `a = e r`:
    have hdel_iff : ∀ a : Fin (d + 1),
        IsAltTuple true (g ∘ a.succAbove) ↔
          ∀ b : Fin d,
            if (b.val % 2 = 0) = true then 0 < g (a.succAbove b) else g (a.succAbove b) < 0 := by
      intro a
      unfold IsAltTuple
      have hrank_del : ∀ b : Fin d,
          (Finset.univ.filter (fun c : Fin d =>
            (g (a.succAbove c)).natAbs < (g (a.succAbove b)).natAbs)).card = b.val := by
        intro b
        have hfilt : Finset.univ.filter (fun c : Fin d =>
            (g (a.succAbove c)).natAbs < (g (a.succAbove b)).natAbs) =
            Finset.univ.filter (fun c : Fin d => c.val < b.val) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · rw [Fin.ext heq] at hlt; exact lt_irrefl _ hlt
            · exact lt_asymm hlt
                (hg_mono (a.succAbove b) (a.succAbove c) (Fin.succAbove_lt_succAbove_iff.mpr hgt))
          · intro hlt
            exact hg_mono (a.succAbove c) (a.succAbove b) (Fin.succAbove_lt_succAbove_iff.mpr hlt)
        rw [hfilt]
        have hbij : (Finset.univ.filter (fun c : Fin d => c.val < b.val)).image Fin.val =
            Finset.range b.val := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨c, hc, rfl⟩; exact hc
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      constructor
      · rintro ⟨_, _, hsign⟩ b
        simpa [Function.comp_apply, hrank_del b] using hsign b
      · intro hsign
        refine ⟨fun b => h0 (e.symm (a.succAbove b)),
          fun b c hbc => hinj _ _ (fun h => hbc (a.succAbove_right_injective (e.symm.injective h))),
          fun b => ?_⟩
        simpa [Function.comp_apply, hrank_del b] using hsign b
    -- Map `r` to `a = e r`:
    have hcard_eq :
        (Finset.univ.filter (fun r : Fin (d + 1) => IsAltTuple true (f ∘ r.succAbove))).card =
        (Finset.univ.filter (fun a : Fin (d + 1) => IsAltTuple true (g ∘ a.succAbove))).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        -- `f ∘ r.succAbove` and `g ∘ (e r).succAbove` differ by a permutation of `Fin d`!
        let emb1 : Fin d ↪ Fin (d + 1) := ⟨r.succAbove, Fin.succAbove_right_injective⟩
        let emb2 : Fin d ↪ Fin (d + 1) := ⟨(e r).succAbove, Fin.succAbove_right_injective⟩
        have hmem_iff : ∀ b : Fin d, e (r.succAbove b) ≠ e r := fun b h =>
          Fin.succAbove_ne r b (e.injective h)
        let perm : Fin d → Fin d := fun b => finRemove (e r) (e (r.succAbove b)) (hmem_iff b)
        have hperm_spec : ∀ b : Fin d, (e r).succAbove (perm b) = e (r.succAbove b) := fun b =>
          succAbove_finRemove (e r) (e (r.succAbove b)) (hmem_iff b)
        have hperm_inj : Function.Injective perm := by
          intro b₁ b₂ h
          have := congrArg (e r).succAbove h
          rw [hperm_spec, hperm_spec] at this
          exact Fin.succAbove_right_injective (e.injective this)
        let pe : Fin d ≃ Fin d :=
          Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hperm_inj)
        have hcomp : g ∘ (e r).succAbove ∘ pe = f ∘ r.succAbove := by
          ext b; simp [g, pe, hperm_spec]
        rw [← isAltTuple_comp_equiv true (g ∘ (e r).succAbove) pe]
        simpa [Function.comp_assoc, hcomp] using hr
      · intro r₁ _ r₂ _ h; exact e.injective h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        let r := e.symm a
        have ha_eq : e r = a := e.apply_symm_apply a
        have hmem_iff : ∀ b : Fin d, e (r.succAbove b) ≠ a := fun b h =>
          Fin.succAbove_ne r b (e.injective (h.trans ha_eq.symm))
        let perm : Fin d → Fin d := fun b => finRemove a (e (r.succAbove b)) (hmem_iff b)
        have hperm_spec : ∀ b : Fin d, a.succAbove (perm b) = e (r.succAbove b) := fun b =>
          succAbove_finRemove a (e (r.succAbove b)) (hmem_iff b)
        have hperm_inj : Function.Injective perm := by
          intro b₁ b₂ h
          have := congrArg a.succAbove h
          rw [hperm_spec, hperm_spec] at this
          exact Fin.succAbove_right_injective (e.injective this)
        let pe : Fin d ≃ Fin d :=
          Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hperm_inj)
        have hcomp : g ∘ a.succAbove ∘ pe = f ∘ r.succAbove := by
          ext b; simp [g, pe, hperm_spec]
        rw [← hcomp]
        exact (isAltTuple_comp_equiv true (g ∘ a.succAbove) pe).mpr ha
    rw [hcard_eq]
    -- Now count `a : Fin (d + 1)` such that deleting `a` from `g` is `(+, d)`-alternating!
    let sgn : Fin (d + 1) → Bool := fun a => decide (0 < g a)
    have hsgn_true : ∀ a, sgn a = true ↔ 0 < g a := fun a => by simp [sgn]
    have hsgn_false : ∀ a, sgn a = false ↔ g a < 0 := fun a => by
      have hne := h0 (e.symm a)
      simp only [sgn, decide_eq_false_iff_not, not_lt]
      constructor <;> intro h <;> (change g a ≠ 0 at hne; omega)
    have hdel_sgn : ∀ a : Fin (d + 1), IsAltTuple true (g ∘ a.succAbove) ↔
        ∀ b : Fin d, sgn (a.succAbove b) = decide (b.val % 2 = 0) := by
      intro a
      rw [hdel_iff a]
      constructor <;> intro h b
      · have hb := h b
        by_cases hev : b.val % 2 = 0
        · simpa [hev, hsgn_true] using hb
        · simpa [hev, hsgn_false] using hb
      · have hb := h b
        by_cases hev : b.val % 2 = 0
        · simpa [hev, hsgn_true] using hb
        · simpa [hev, hsgn_false] using hb
    by_cases hpos : IsAltTuple true f
    · simp only [Or.inl hpos, ↓reduceIte]
      have hg_pos : ∀ a : Fin (d + 1), sgn a = decide (a.val % 2 = 0) := by
        intro a
        have ha := (halt_iff true).mp hpos a
        by_cases hev : a.val % 2 = 0
        · simpa [hev, hsgn_true] using ha
        · simpa [hev, hsgn_false] using ha
      have hfilt : Finset.univ.filter (fun a : Fin (d + 1) => IsAltTuple true (g ∘ a.succAbove)) =
          {Fin.last d} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdel_sgn]
        constructor
        · intro h
          by_contra hne
          have halt_lt : a.val < d := by
            have : a.val ≠ d := fun h => hne (Fin.ext (by simpa [Fin.val_last] using h))
            omega
          let b : Fin d := ⟨a.val, halt_lt⟩
          have hb := h b
          have hsb : a.succAbove b = ⟨a.val + 1, by omega⟩ := by
            ext; rw [val_succAbove]; dsimp [b]; split_ifs <;> omega
          rw [hsb, hg_pos] at hb
          have : (a.val + 1) % 2 = 0 ↔ b.val % 2 ≠ 0 := by dsimp [b]; omega
          by_cases hev : b.val % 2 = 0 <;> simp_all
        · rintro rfl b
          have hsb : (Fin.last d).succAbove b = ⟨b.val, by omega⟩ := by
            ext; rw [val_succAbove]; simp [Fin.val_last]
          rw [hsb, hg_pos]
      rw [hfilt, Finset.card_singleton]
    · by_cases hneg : IsAltTuple false f
      · simp only [Or.inr hneg, ↓reduceIte]
        have hg_neg : ∀ a : Fin (d + 1), sgn a = decide (a.val % 2 = 1) := by
          intro a
          have ha := (halt_iff false).mp hneg a
          by_cases hev : a.val % 2 = 0
          · have h1 : a.val % 2 ≠ 1 := by omega
            simpa [hev, h1, hsgn_false] using ha
          · have h1 : a.val % 2 = 1 := by omega
            simpa [hev, h1, hsgn_true] using ha
        have hfilt : Finset.univ.filter (fun a : Fin (d + 1) => IsAltTuple true (g ∘ a.succAbove)) =
            {0} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdel_sgn]
          constructor
          · intro h
            by_contra hne
            have hpos_a : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            let b : Fin d := ⟨0, by omega⟩
            have hb := h b
            have hsb : a.succAbove b = 0 := by
              ext; rw [val_succAbove]; simp [b, hpos_a]
            rw [hsb, hg_neg] at hb
            simp [b] at hb
          · rintro rfl b
            have hsb : (0 : Fin (d + 1)).succAbove b = ⟨b.val + 1, by omega⟩ := by
              ext; rw [val_succAbove]; simp
            rw [hsb, hg_neg]
            have : (b.val + 1) % 2 = 1 ↔ b.val % 2 = 0 := by omega
            simp [this]
        rw [hfilt, Finset.card_singleton]
      · have hneither : ¬ (IsAltTuple true f ∨ IsAltTuple false f) := by tauto
        simp only [hneither, ↓reduceIte]
        -- Neither `(+)`-alt nor `(-)`-alt: there must be an adjacent equal-sign pair `r, r + 1`.
        have hex_adj : ∃ r : Fin d, sgn ⟨r.val, by omega⟩ = sgn ⟨r.val + 1, by omega⟩ := by
          by_contra hno_adj
          push Not at hno_adj
          have hstep : ∀ k : ℕ, (hk : k < d + 1) →
              sgn ⟨k, hk⟩ = if k % 2 = 0 then sgn 0 else !sgn 0 := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hne := hno_adj ⟨k, by omega⟩
              dsimp at hne
              cases h0s : sgn 0 <;> by_cases hev : k % 2 = 0
              · have h1 : (k + 1) % 2 ≠ 0 := by omega
                simp [hev] at hprev; simp [h1]
                cases hcur : sgn ⟨k + 1, hk⟩ <;> simp_all
              · have h1 : (k + 1) % 2 = 0 := by omega
                simp [hev] at hprev; simp [h1]
                cases hcur : sgn ⟨k + 1, hk⟩ <;> simp_all
              · have h1 : (k + 1) % 2 ≠ 0 := by omega
                simp [hev] at hprev; simp [h1]
                cases hcur : sgn ⟨k + 1, hk⟩ <;> simp_all
              · have h1 : (k + 1) % 2 = 0 := by omega
                simp [hev] at hprev; simp [h1]
                cases hcur : sgn ⟨k + 1, hk⟩ <;> simp_all
          cases h0s : sgn 0
          · apply hneg
            rw [halt_iff false]
            intro a
            have ha := hstep a.val a.isLt
            rw [h0s] at ha
            by_cases hev : a.val % 2 = 0
            · simpa [hev, hsgn_false] using ha
            · simpa [hev, hsgn_true] using ha
          · apply hpos
            rw [halt_iff true]
            intro a
            have ha := hstep a.val a.isLt
            rw [h0s] at ha
            by_cases hev : a.val % 2 = 0
            · simpa [hev, hsgn_true] using ha
            · simpa [hev, hsgn_false] using ha
        rcases hex_adj with ⟨r, hr_eq⟩
        let a₀ : Fin (d + 1) := ⟨r.val, by omega⟩
        let a₁ : Fin (d + 1) := ⟨r.val + 1, by omega⟩
        have honly : ∀ a : Fin (d + 1), IsAltTuple true (g ∘ a.succAbove) → a = a₀ ∨ a = a₁ := by
          intro a ha
          rw [hdel_sgn] at ha
          by_contra hne
          push Not at hne
          have ha_cases : a.val < r.val ∨ r.val + 1 < a.val := by
            have h1 : a.val ≠ r.val := fun h => hne.1 (Fin.ext h)
            have h2 : a.val ≠ r.val + 1 := fun h => hne.2 (Fin.ext h)
            omega
          rcases ha_cases with hlt | hgt
          · -- Both `a₀` and `a₁` survive at positions `r - 1` and `r`
            let b₀ : Fin d := ⟨r.val - 1, by omega⟩
            let b₁ : Fin d := ⟨r.val, by omega⟩
            have hsb0 : a.succAbove b₀ = a₀ := by
              ext; rw [val_succAbove]; dsimp [b₀, a₀]; split_ifs <;> omega
            have hsb1 : a.succAbove b₁ = a₁ := by
              ext; rw [val_succAbove]; dsimp [b₁, a₁]; split_ifs <;> omega
            have h0 := ha b₀
            have h1 := ha b₁
            rw [hsb0] at h0; rw [hsb1, ← hr_eq] at h1
            dsimp only [a₀, b₀, b₁] at h0 h1
            rw [h0] at h1
            have : (r.val - 1) % 2 = 0 ↔ r.val % 2 ≠ 0 := by omega
            by_cases hev : r.val % 2 = 0 <;> simp_all
          · -- Both `a₀` and `a₁` survive at positions `r` and `r + 1`
            let b₀ : Fin d := ⟨r.val, by omega⟩
            let b₁ : Fin d := ⟨r.val + 1, by omega⟩
            have hsb0 : a.succAbove b₀ = a₀ := by
              ext; rw [val_succAbove]; dsimp [b₀, a₀]; split_ifs <;> omega
            have hsb1 : a.succAbove b₁ = a₁ := by
              ext; rw [val_succAbove]; dsimp [b₁, a₁]; split_ifs; omega
            have h0 := ha b₀
            have h1 := ha b₁
            rw [hsb0] at h0; rw [hsb1, ← hr_eq] at h1
            dsimp only [a₀, b₀, b₁] at h0 h1
            rw [h0] at h1
            have : (r.val + 1) % 2 = 0 ↔ r.val % 2 ≠ 0 := by omega
            by_cases hev : r.val % 2 = 0 <;> simp_all
        have hequiv : IsAltTuple true (g ∘ a₀.succAbove) ↔ IsAltTuple true (g ∘ a₁.succAbove) := by
          rw [hdel_sgn, hdel_sgn]
          have hsame : ∀ b : Fin d, sgn (a₀.succAbove b) = sgn (a₁.succAbove b) := fun b => by
            by_cases hbr : b.val < r.val
            · have h0 : a₀.succAbove b = ⟨b.val, by omega⟩ := by
                ext; rw [val_succAbove]; dsimp [a₀]; split_ifs; omega
              have h1 : a₁.succAbove b = ⟨b.val, by omega⟩ := by
                ext; rw [val_succAbove]; dsimp [a₁]; split_ifs <;> omega
              rw [h0, h1]
            · by_cases hbeq : b.val = r.val
              · have h0 : a₀.succAbove b = a₁ := by
                  ext; rw [val_succAbove]; dsimp [a₀, a₁]; split_ifs; omega
                have h1 : a₁.succAbove b = a₀ := by
                  ext; rw [val_succAbove]; dsimp [a₀, a₁]; split_ifs <;> omega
                rw [h0, h1, hr_eq]
              · have h0 : a₀.succAbove b = ⟨b.val + 1, by omega⟩ := by
                  ext; rw [val_succAbove]; dsimp [a₀]; split_ifs; omega
                have h1 : a₁.succAbove b = ⟨b.val + 1, by omega⟩ := by
                  ext; rw [val_succAbove]; dsimp [a₁]; split_ifs <;> omega
                rw [h0, h1]
          simp_rw [hsame]
        by_cases ha0 : IsAltTuple true (g ∘ a₀.succAbove)
        · have hfilt :
              Finset.univ.filter (fun a : Fin (d + 1) => IsAltTuple true (g ∘ a.succAbove)) =
              {a₀, a₁} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨honly a, fun h => by
              rcases h with rfl | rfl
              · exact ha0
              · exact hequiv.mp ha0⟩
          have hne01 : a₀ ≠ a₁ := fun h => by
            have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
          rw [hfilt, Finset.card_pair hne01]
        · have hfilt : Finset.univ.filter
              (fun a : Fin (d + 1) => IsAltTuple true (g ∘ a.succAbove)) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro ha
            rcases honly a ha with rfl | rfl
            · exact ha0 ha
            · exact ha0 (hequiv.mpr ha)
          rw [hfilt, Finset.card_empty]
  · -- Not injective in absolute value: there exist `i ≠ j` with `|f i| = |f j|`, hence `f i = f j`!
    push Not at hinj
    rcases hinj with ⟨i, j, hij, habs⟩
    have hnot_alt : ¬ (IsAltTuple true f ∨ IsAltTuple false f) := by
      rintro (h | h) <;> exact h.2.1 i j hij habs
    simp only [hnot_alt, ↓reduceIte]
    have hfeq : f i = f j := by
      have hnoij := hno i j
      have : f i = f j ∨ f i = -f j := Int.natAbs_eq_natAbs_iff.mp habs
      exact this.resolve_right hnoij
    -- Every valid `r` must be `i` or `j`, and `r = i` iff `r = j`!
    have honly : ∀ r : Fin (d + 1), IsAltTuple true (f ∘ r.succAbove) → r = i ∨ r = j := by
      intro r hr
      by_contra hne
      push Not at hne
      let bi : Fin d := finRemove r i (Ne.symm hne.1)
      let bj : Fin d := finRemove r j (Ne.symm hne.2)
      have hsi : r.succAbove bi = i := succAbove_finRemove r i (Ne.symm hne.1)
      have hsj : r.succAbove bj = j := succAbove_finRemove r j (Ne.symm hne.2)
      have hbij_ne : bi ≠ bj := fun h => hij (by rw [← hsi, ← hsj, h])
      have := hr.2.1 bi bj hbij_ne
      simp only [Function.comp_apply, hsi, hsj] at this
      exact this habs
    have hequiv : IsAltTuple true (f ∘ i.succAbove) ↔ IsAltTuple true (f ∘ j.succAbove) := by
      have hne_j : ∀ b : Fin d, Equiv.swap i j (i.succAbove b) ≠ j := fun b h => by
        have h1 : i.succAbove b = i := by
          have h2 : Equiv.swap i j (i.succAbove b) = Equiv.swap i j i :=
            h.trans (Equiv.swap_apply_left i j).symm
          exact (Equiv.swap i j).injective h2
        exact Fin.succAbove_ne i b h1
      let perm : Fin d → Fin d := fun b =>
        finRemove j (Equiv.swap i j (i.succAbove b)) (hne_j b)
      have hspec : ∀ b : Fin d, j.succAbove (perm b) = Equiv.swap i j (i.succAbove b) := fun b =>
        succAbove_finRemove j (Equiv.swap i j (i.succAbove b)) (hne_j b)
      have hinj_p : Function.Injective perm := by
        intro b₁ b₂ h
        have := congrArg j.succAbove h
        rw [hspec, hspec] at this
        exact Fin.succAbove_right_injective ((Equiv.swap i j).injective this)
      let pe : Fin d ≃ Fin d := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hinj_p)
      have hcomp : (f ∘ j.succAbove) ∘ pe = f ∘ i.succAbove := by
        ext b
        simp only [Function.comp_apply, pe, Equiv.ofBijective_apply, hspec]
        by_cases hbj : i.succAbove b = j
        · rw [hbj, Equiv.swap_apply_right, hfeq]
        · have hbi : i.succAbove b ≠ i := Fin.succAbove_ne i b
          rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
      rw [← hcomp]
      exact isAltTuple_comp_equiv true (f ∘ j.succAbove) pe
    by_cases hi : IsAltTuple true (f ∘ i.succAbove)
    · have hfilt : Finset.univ.filter (fun r : Fin (d + 1) => IsAltTuple true (f ∘ r.succAbove)) =
          {i, j} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨honly r, fun h => by
          rcases h with rfl | rfl
          · exact hi
          · exact hequiv.mp hi⟩
      rw [hfilt, Finset.card_pair hij]
    · have hfilt :
          Finset.univ.filter (fun r : Fin (d + 1) => IsAltTuple true (f ∘ r.succAbove)) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hr
        rcases honly r hr with rfl | rfl
        · exact hi hr
        · exact hi (hequiv.mpr hr)
      rw [hfilt, Finset.card_empty]

/-- A fixed-point-free involution on a finite set implies its cardinality is even. -/
private lemma card_mod_two_eq_zero_of_fpf_invol {α : Type*} (s : Finset α)
    (ι : α → α) (hmem : ∀ a ∈ s, ι a ∈ s) (hinvol : ∀ a ∈ s, ι (ι a) = a)
    (hfpf : ∀ a ∈ s, ι a ≠ a) : s.card % 2 = 0 := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hemp : s = ∅
    · subst hemp; rw [Finset.card_empty] at hn; subst hn; rfl
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let b := ι a
      have hb : b ∈ s := hmem a ha
      have hab : a ≠ b := (hfpf a ha).symm
      let s' := (s.erase a).erase b
      have hcard_s' : s'.card + 2 = s.card := by
        have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
        have h2 : 2 ≤ s.card := by
          have : ({a, b} : Finset α) ⊆ s :=
            Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
          calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
            _ ≤ s.card := Finset.card_le_card this
        omega
      have hmem' : ∀ x ∈ s', ι x ∈ s' := by
        intro x hx
        have hx_er := Finset.mem_erase.mp hx
        have hx_s := Finset.mem_erase.mp hx_er.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx_s.2⟩⟩
        · intro heq
          have := congrArg ι heq
          rw [hinvol x hx_s.2, show ι b = a from hinvol a ha] at this
          exact hx_s.1 this
        · intro heq
          have := congrArg ι heq
          rw [hinvol x hx_s.2] at this
          exact hx_er.1 this
      have hmod := ih s'.card (by omega) s' hmem'
        (fun x hx => hinvol x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx)))
        (fun x hx => hfpf x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))) rfl
      omega

/-- **Ky Fan's Combinatorial Lemma** (parity form):
For any `N ≥ 1` and any antipodal nonzero labeling `lam : SignVec N → ℤ` with no complementary
extending pair (`u ⪯ v` with `lam u = -lam v`), the number of `(+, N)`-alternating signed
permutations is odd. -/
private theorem kyFan_card_posAlt_mod_two :
    ∀ N : ℕ, 1 ≤ N → ∀ lam : SignVec N → ℤ,
      (∀ v, v.supp.Nonempty → lam v ≠ 0) →
      (∀ v, v.supp.Nonempty → lam v.neg = -lam v) →
      (∀ u v, u.supp.Nonempty → v.supp.Nonempty → u.Extends v → lam u ≠ -lam v) →
      (Finset.univ.filter (fun sp : SignedPerm N =>
        IsAltTuple true (fun r : Fin N => lam (chainVec sp r)))).card % 2 = 1 := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro _ lam h0 hant hno
    cases N with
    | zero =>
      -- `N + 1 = 1`: `Equiv.Perm (Fin 1)` has 1 element (`1`), `Fin 1 → Bool` has 2 elements.
      let spT : SignedPerm 1 := (1, fun _ => true)
      let spF : SignedPerm 1 := (1, fun _ => false)
      have huniv : (Finset.univ : Finset (SignedPerm 1)) = {spT, spF} := by
        ext ⟨π, ε⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, spT, spF,
          Prod.mk.injEq]
        have hπ : π = 1 := Subsingleton.elim _ _
        cases hε : ε 0
        · right; refine ⟨hπ, ?_⟩; ext i; fin_cases i; exact hε
        · left; refine ⟨hπ, ?_⟩; ext i; fin_cases i; exact hε
      have hneTF : spT ≠ spF := by
        intro h; have := congrArg (fun p : SignedPerm 1 => p.2 0) h; simp [spT, spF] at this
      have hneg_vec : chainVec spF 0 = (chainVec spT 0).neg := by
        have := chainVec_neg spT 0
        simpa [spT, spF] using this
      have hlam_neg : lam (chainVec spF 0) = -lam (chainVec spT 0) := by
        rw [hneg_vec, hant _ (chainVec_nonempty spT 0)]
      have hlam_nz : lam (chainVec spT 0) ≠ 0 := h0 _ (chainVec_nonempty spT 0)
      have halt_iff1 : ∀ sp : SignedPerm 1,
          IsAltTuple true (fun r : Fin 1 => lam (chainVec sp r)) ↔ 0 < lam (chainVec sp 0) := by
        intro sp
        unfold IsAltTuple
        constructor
        · rintro ⟨_, _, hsign⟩
          have h := hsign 0
          have hcard0 : (Finset.univ.filter (fun j : Fin 1 =>
              (lam (chainVec sp j)).natAbs < (lam (chainVec sp 0)).natAbs)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; fin_cases j; exact lt_irrefl _
          dsimp only at h
          rw [hcard0] at h
          simpa using h
        · intro hpos
          refine ⟨fun r => by fin_cases r; change lam (chainVec sp 0) ≠ 0; omega,
            fun i j hij => by fin_cases i; fin_cases j; exact (hij rfl).elim,
            fun r => ?_⟩
          fin_cases r
          have hcard0 : (Finset.univ.filter (fun j : Fin 1 =>
              (lam (chainVec sp j)).natAbs < (lam (chainVec sp 0)).natAbs)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; fin_cases j; exact lt_irrefl _
          dsimp only
          change if ((Finset.univ.filter (fun j : Fin 1 =>
              (lam (chainVec sp j)).natAbs < (lam (chainVec sp 0)).natAbs)).card % 2 = 0) = true
            then 0 < lam (chainVec sp 0) else lam (chainVec sp 0) < 0
          rw [hcard0]; simpa using hpos
      by_cases hpos : 0 < lam (chainVec spT 0)
      · have hfilt : Finset.univ.filter (fun sp : SignedPerm 1 =>
            IsAltTuple true (fun r : Fin 1 => lam (chainVec sp r))) = {spT} := by
          ext sp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, halt_iff1]
          have hmem : sp ∈ ({spT, spF} : Finset (SignedPerm 1)) := huniv ▸ Finset.mem_univ sp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp [hpos]
          · simp [hneTF.symm, hlam_neg]; omega
        rw [hfilt, Finset.card_singleton]
      · have hposF : 0 < lam (chainVec spF 0) := by omega
        have hfilt : Finset.univ.filter (fun sp : SignedPerm 1 =>
            IsAltTuple true (fun r : Fin 1 => lam (chainVec sp r))) = {spF} := by
          ext sp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, halt_iff1]
          have hmem : sp ∈ ({spT, spF} : Finset (SignedPerm 1)) := huniv ▸ Finset.mem_univ sp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp [hneTF, hpos]
          · simp [hposF]
        rw [hfilt, Finset.card_singleton]
    | succ M =>
      -- Inductive step from `M + 1` to `M + 2`:
      let d := M + 1
      let Hpos : Finset (SignedPerm (d + 1)) :=
        Finset.univ.filter (fun sp => sp.2 (Fin.last d) = true)
      let Hneg : Finset (SignedPerm (d + 1)) :=
        Finset.univ.filter (fun sp => sp.2 (Fin.last d) = false)
      -- Count pairs `(sp, r)` with `sp ∈ Hpos` and `r`-deletion `(+, d)`-alt, modulo 2!
      let P : SignedPerm (d + 1) → Fin (d + 1) → Prop := fun sp r =>
        IsAltTuple true ((fun j : Fin (d + 1) => lam (chainVec sp j)) ∘ r.succAbove)
      -- Side 1: sum over `sp ∈ Hpos` first:
      have hLHS : (∑ sp ∈ Hpos, (Finset.univ.filter (fun r : Fin (d + 1) => P sp r)).card) % 2 =
          ((Hpos.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j)))).card +
           (Hpos.filter (fun sp => IsAltTuple false (fun j => lam (chainVec sp j)))).card) % 2 := by
        have hdisj : Disjoint
            (Hpos.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j))))
            (Hpos.filter (fun sp => IsAltTuple false (fun j => lam (chainVec sp j)))) := by
          rw [Finset.disjoint_left]
          intro sp h1 h2
          have ht := (Finset.mem_filter.mp h1).2
          have hf := (Finset.mem_filter.mp h2).2
          -- Element of rank 0 cannot be both `> 0` and `< 0`!
          have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
          obtain ⟨i₀, _, hmin⟩ := Finset.univ.exists_min_image
            (fun j : Fin (d + 1) => (lam (chainVec sp j)).natAbs) hne
          have hrank0 : (Finset.univ.filter (fun j : Fin (d + 1) =>
              (lam (chainVec sp j)).natAbs < (lam (chainVec sp i₀)).natAbs)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; exact not_lt.mpr (hmin j (Finset.mem_univ j))
          have hpos0 := ht.2.2 i₀
          have hneg0 := hf.2.2 i₀
          dsimp only at hpos0 hneg0
          rw [hrank0] at hpos0 hneg0
          simp at hpos0 hneg0
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion :
            Hpos.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j))) ∪
            Hpos.filter (fun sp => IsAltTuple false (fun j => lam (chainVec sp j))) =
            Hpos.filter (fun sp =>
              IsAltTuple true (fun j => lam (chainVec sp j)) ∨
              IsAltTuple false (fun j => lam (chainVec sp j))) := by
          ext sp; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [hunion, Finset.card_filter, Finset.sum_nat_mod,
          Finset.sum_nat_mod (f := fun sp => if IsAltTuple true (fun j => lam (chainVec sp j)) ∨
            IsAltTuple false (fun j => lam (chainVec sp j)) then 1 else 0)]
        congr 1
        refine Finset.sum_congr rfl fun sp _ => ?_
        have hstep := card_alt_deletions_mod_two (fun j => lam (chainVec sp j))
          (fun j => h0 _ (chainVec_nonempty sp j))
          (fun i j => by
            rcases le_total i.val j.val with hij | hji
            · exact hno _ _ (chainVec_nonempty sp i) (chainVec_nonempty sp j)
                (chainVec_extends sp hij)
            · intro heq
              exact hno _ _ (chainVec_nonempty sp j) (chainVec_nonempty sp i)
                (chainVec_extends sp hji) (by omega))
        split_ifs at hstep ⊢ <;> omega
      -- Side 2: sum over `r : Fin (d + 1)` first:
      -- For `r ≠ Fin.last d`, swapping `r, r + 1` is an fpf involution on `Hpos.filter (P · r)`.
      have hinner_even : ∀ r : Fin (d + 1), r ≠ Fin.last d →
          (Hpos.filter (fun sp => P sp r)).card % 2 = 0 := by
        intro r hr
        have hr_lt : r.val < d := by
          have : r.val ≠ d := fun h => hr (Fin.ext (by simpa [Fin.val_last] using h))
          omega
        let r' : Fin (d + 1) := ⟨r.val + 1, by omega⟩
        let ι : SignedPerm (d + 1) → SignedPerm (d + 1) := fun sp =>
          (sp.1 * Equiv.swap r r', sp.2)
        refine card_mod_two_eq_zero_of_fpf_invol _ ι ?_ ?_ ?_
        · intro sp hsp
          simp only [Hpos, Finset.mem_filter, Finset.mem_univ, true_and] at hsp ⊢
          refine ⟨hsp.1, ?_⟩
          -- `chainVec (ι sp) j = chainVec sp j` for all `j ≠ r`!
          have heq_fn : (fun j : Fin (d + 1) => lam (chainVec (ι sp) j)) ∘ r.succAbove =
              (fun j : Fin (d + 1) => lam (chainVec sp j)) ∘ r.succAbove := by
            ext b
            simp only [Function.comp_apply]
            congr 1
            ext i
            dsimp only [chainVec, ι]
            have hsymm : ((sp.1 * Equiv.swap r r').symm i) =
                (Equiv.swap r r') (sp.1.symm i) := by
              change ((sp.1 * Equiv.swap r r')⁻¹) i = _
              rw [mul_inv_rev, Equiv.Perm.mul_apply]
              simp
            rw [hsymm]
            have hiff : ((Equiv.swap r r') (sp.1.symm i)).val ≤ (r.succAbove b).val ↔
                (sp.1.symm i).val ≤ (r.succAbove b).val := by
              by_cases h1 : sp.1.symm i = r
              · rw [h1, Equiv.swap_apply_left]
                have hne : r.succAbove b ≠ r := Fin.succAbove_ne r b
                have : (r.succAbove b).val ≠ r.val := fun h => hne (Fin.ext h)
                dsimp [r']; omega
              · by_cases h2 : sp.1.symm i = r'
                · rw [h2, Equiv.swap_apply_right]
                  have hne : r.succAbove b ≠ r := Fin.succAbove_ne r b
                  have : (r.succAbove b).val ≠ r.val := fun h => hne (Fin.ext h)
                  dsimp [r']; omega
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            simp only [hiff]
          simpa only [P, heq_fn] using hsp.2
        · intro sp _
          ext <;> simp [ι]
        · intro sp _ heq
          have hperm : sp.1 * Equiv.swap r r' = sp.1 := congrArg Prod.fst heq
          have hsw : Equiv.swap r r' = 1 := by
            simpa using congrArg (fun τ => sp.1⁻¹ * τ) hperm
          have : r' = r := by
            have := congrArg (fun τ : Equiv.Perm (Fin (d + 1)) => τ r) hsw
            simpa using this
          have := congrArg Fin.val this
          dsimp [r'] at this
          omega
      -- For `r = Fin.last d`, split by `sp.1 (Fin.last d) = Fin.last d` vs `≠ Fin.last d`:
      let S_last := Hpos.filter (fun sp => P sp (Fin.last d))
      let S_int := S_last.filter (fun sp => sp.1 (Fin.last d) ≠ Fin.last d)
      let S_bdry := S_last.filter (fun sp => sp.1 (Fin.last d) = Fin.last d)
      have hS_int_even : S_int.card % 2 = 0 := by
        let ι : SignedPerm (d + 1) → SignedPerm (d + 1) := fun sp =>
          (sp.1, Function.update sp.2 (sp.1 (Fin.last d)) (!sp.2 (sp.1 (Fin.last d))))
        refine card_mod_two_eq_zero_of_fpf_invol _ ι ?_ ?_ ?_
        · intro sp hsp
          simp only [S_int, S_last, Hpos, Finset.mem_filter, Finset.mem_univ, true_and] at hsp ⊢
          refine ⟨⟨?_, ?_⟩, hsp.2⟩
          · dsimp only [ι]
            rw [Function.update_of_ne (Ne.symm hsp.2)]
            exact hsp.1.1
          · have heq_fn :
                (fun j : Fin (d + 1) => lam (chainVec (ι sp) j)) ∘ (Fin.last d).succAbove =
                (fun j : Fin (d + 1) => lam (chainVec sp j)) ∘ (Fin.last d).succAbove := by
              ext b
              simp only [Function.comp_apply]
              congr 1
              ext i
              dsimp only [chainVec, ι]
              by_cases hle : (sp.1.symm i).val ≤ ((Fin.last d).succAbove b).val
              · have hne : i ≠ sp.1 (Fin.last d) := by
                  intro heq
                  rw [heq, Equiv.symm_apply_apply, Fin.val_last] at hle
                  have hlt : ((Fin.last d).succAbove b).val < d := by
                    rw [val_succAbove]; simp [Fin.val_last]
                  omega
                simp only [hle, ↓reduceIte, Function.update_of_ne hne]
              · simp only [hle, ↓reduceIte]
            simpa only [P, heq_fn] using hsp.1.2
        · intro sp _
          dsimp only [ι]
          ext1
          · rfl
          · ext i
            by_cases hi : i = sp.1 (Fin.last d)
            · subst hi; simp
            · simp [Function.update_of_ne hi]
        · intro sp _ heq
          have h2 := congrFun (congrArg Prod.snd heq) (sp.1 (Fin.last d))
          simp [ι] at h2
      -- Restriction of `lam` to `SignVec d` (padding last coordinate with `.zero`):
      let liftVec : SignVec d → SignVec (d + 1) := fun v i =>
        if h : i.val < d then v ⟨i.val, h⟩ else .zero
      have hlift_supp : ∀ v : SignVec d, (liftVec v).supp.Nonempty ↔ v.supp.Nonempty := by
        intro v
        constructor
        · rintro ⟨i, hi⟩
          rw [SignVec.supp, Finset.mem_filter] at hi
          have hnz : liftVec v i ≠ .zero := hi.2
          dsimp only [liftVec] at hnz
          by_cases h : i.val < d
          · simp only [h, ↓reduceDIte] at hnz
            exact ⟨⟨i.val, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
          · simp only [h, ↓reduceDIte] at hnz; exact (hnz rfl).elim
        · rintro ⟨i, hi⟩
          rw [SignVec.supp, Finset.mem_filter] at hi
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [SignVec.supp, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [liftVec, i.isLt, hi.2]⟩
      have hlift_neg : ∀ v : SignVec d, liftVec v.neg = (liftVec v).neg := by
        intro v; ext i; dsimp only [liftVec, SignVec.neg]; split_ifs <;> rfl
      have hlift_ext : ∀ u v : SignVec d, u.Extends v → (liftVec u).Extends (liftVec v) := by
        intro u v huv i hi
        dsimp only [liftVec] at hi ⊢
        by_cases h : i.val < d
        · simp only [h, ↓reduceDIte] at hi ⊢; exact huv ⟨i.val, h⟩ hi
        · simp only [h, ↓reduceDIte] at hi; exact (hi rfl).elim
      let lam0 : SignVec d → ℤ := fun v => lam (liftVec v)
      have hih : (Finset.univ.filter (fun sp0 : SignedPerm d =>
          IsAltTuple true (fun r : Fin d => lam0 (chainVec sp0 r)))).card % 2 = 1 :=
        ih (by omega) lam0
          (fun v hv => h0 _ ((hlift_supp v).mpr hv))
          (fun v hv => by dsimp only [lam0]; rw [hlift_neg, hant _ ((hlift_supp v).mpr hv)])
          (fun u v hu hv huv => hno _ _ ((hlift_supp u).mpr hu) ((hlift_supp v).mpr hv)
            (hlift_ext u v huv))
      -- Bijection between `S_bdry` and `(+, d)`-alt signed permutations on `Fin d`:
      have hbdry_card : S_bdry.card =
          (Finset.univ.filter (fun sp0 : SignedPerm d =>
            IsAltTuple true (fun r : Fin d => lam0 (chainVec sp0 r)))).card := by
        let embedPerm : Equiv.Perm (Fin d) → Equiv.Perm (Fin (d + 1)) := fun π =>
          { toFun := fun i => if h : i.val < d then ⟨(π ⟨i.val, h⟩).val, by omega⟩ else Fin.last d
            invFun := fun i =>
              if h : i.val < d then ⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ else Fin.last d
            left_inv := fun i => by
              by_cases h : i.val < d
              · simp [h, (π ⟨i.val, h⟩).isLt]
              · have : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
                subst this; simp
            right_inv := fun i => by
              by_cases h : i.val < d
              · simp [h, (π.symm ⟨i.val, h⟩).isLt]
              · have : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
                subst this; simp }
        let embedSP : SignedPerm d → SignedPerm (d + 1) := fun sp0 =>
          (embedPerm sp0.1, fun i => if h : i.val < d then sp0.2 ⟨i.val, h⟩ else true)
        have hembed_vec : ∀ (sp0 : SignedPerm d) (b : Fin d),
            chainVec (embedSP sp0) ((Fin.last d).succAbove b) = liftVec (chainVec sp0 b) := by
          intro sp0 b
          ext i
          dsimp only [chainVec, embedSP, embedPerm, liftVec]
          have hsb : ((Fin.last d).succAbove b).val = b.val := by
            rw [val_succAbove]; simp [Fin.val_last]
          by_cases hi : i.val < d
          · simp only [Equiv.coe_fn_symm_mk, hi, ↓reduceDIte, hsb]
          · have hlast : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
            subst hlast
            simp only [Equiv.coe_fn_symm_mk, Fin.val_last, lt_self_iff_false, ↓reduceDIte, hsb]
            have hlt : ¬ (d ≤ b.val) := by omega
            simp only [hlt, ↓reduceIte]
        symm
        refine Finset.card_bij (fun sp0 _ => embedSP sp0) ?_ ?_ ?_
        · intro sp0 hsp0
          simp only [S_bdry, S_last, Hpos, Finset.mem_filter, Finset.mem_univ, true_and] at hsp0 ⊢
          refine ⟨⟨by simp [embedSP], ?_⟩, by simp [embedSP, embedPerm]⟩
          have hfn : (fun j : Fin (d + 1) => lam (chainVec (embedSP sp0) j)) ∘
              (Fin.last d).succAbove = fun b : Fin d => lam0 (chainVec sp0 b) := by
            ext b; simp only [Function.comp_apply, lam0]; rw [hembed_vec]
          simpa only [P, hfn] using hsp0
        · intro sp₁ _ sp₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          refine Prod.ext (Equiv.ext fun i => ?_) (funext fun i => ?_)
          · have hi := congrArg (fun τ : Equiv.Perm (Fin (d + 1)) =>
              (τ ⟨i.val, by omega⟩).val) h1
            simp only [embedSP, embedPerm, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at hi
            exact Fin.ext hi
          · have hi := congrFun h2 ⟨i.val, by omega⟩
            simpa [embedSP, i.isLt] using hi
        · intro sp hsp
          simp only [S_bdry, S_last, Hpos, Finset.mem_filter, Finset.mem_univ, true_and] at hsp
          have hfix : sp.1 (Fin.last d) = Fin.last d := hsp.2
          have hsymm_fix : sp.1.symm (Fin.last d) = Fin.last d :=
            sp.1.symm_apply_eq.mpr hfix.symm
          have hlt_to : ∀ i : Fin d, (sp.1 ⟨i.val, by omega⟩).val < d := fun i => by
            by_contra hge
            have heq : sp.1 ⟨i.val, by omega⟩ = Fin.last d :=
              Fin.ext (by simp [Fin.val_last]; omega)
            have := sp.1.injective (heq.trans hfix.symm)
            have := congrArg Fin.val this; simp at this; omega
          have hlt_inv : ∀ i : Fin d, (sp.1.symm ⟨i.val, by omega⟩).val < d := fun i => by
            by_contra hge
            have heq : sp.1.symm ⟨i.val, by omega⟩ = Fin.last d :=
              Fin.ext (by simp [Fin.val_last]; omega)
            have := sp.1.symm.injective (heq.trans hsymm_fix.symm)
            have := congrArg Fin.val this; simp at this; omega
          let π0 : Equiv.Perm (Fin d) :=
            { toFun := fun i => ⟨(sp.1 ⟨i.val, by omega⟩).val, hlt_to i⟩
              invFun := fun i => ⟨(sp.1.symm ⟨i.val, by omega⟩).val, hlt_inv i⟩
              left_inv := fun i => by ext; simp
              right_inv := fun i => by ext; simp }
          let sp0 : SignedPerm d := (π0, fun i => sp.2 ⟨i.val, by omega⟩)
          have heq_sp : embedSP sp0 = sp := by
            ext1
            · ext i
              by_cases hi : i.val < d
              · simp [embedSP, embedPerm, sp0, π0, hi]
              · have hlast : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
                subst hlast; simp [embedSP, embedPerm, hfix]
            · ext i
              by_cases hi : i.val < d
              · simp [embedSP, sp0, hi]
              · have hlast : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
                subst hlast; simp [embedSP, hsp.1.1]
          refine ⟨sp0, ?_, heq_sp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hfn : (fun j : Fin (d + 1) => lam (chainVec (embedSP sp0) j)) ∘
              (Fin.last d).succAbove = fun b : Fin d => lam0 (chainVec sp0 b) := by
            ext b; simp only [Function.comp_apply, lam0]; rw [hembed_vec]
          have hp0 := hsp.1.2
          rw [← heq_sp] at hp0
          simpa only [P, hfn] using hp0
      have hS_last_mod : S_last.card % 2 = 1 := by
        have hdisj : Disjoint S_int S_bdry := by
          rw [Finset.disjoint_left]
          intro sp h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : S_int ∪ S_bdry = S_last := by
          ext sp; simp only [S_int, S_bdry, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hbdry_card]
        omega
      -- Combine double-counting:
      have hdouble :
          ∑ sp ∈ Hpos, (Finset.univ.filter (fun r : Fin (d + 1) => P sp r)).card =
            ∑ r : Fin (d + 1), (Hpos.filter (fun sp => P sp r)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hRHS : (∑ r : Fin (d + 1), (Hpos.filter (fun sp => P sp r)).card) % 2 = 1 := by
        rw [Finset.sum_nat_mod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
        have hrest : ∑ r ∈ Finset.univ.erase (Fin.last d),
            (Hpos.filter (fun sp => P sp r)).card % 2 = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          exact hinner_even r (Finset.mem_erase.mp hr).1
        rw [hrest, add_zero]
        change (S_last.card % 2) % 2 = 1
        rw [hS_last_mod]
      -- Antipodal bijection `Hpos ∩ (-)-alt ≃ Hneg ∩ (+)-alt`:
      have hant_bij :
          (Hpos.filter (fun sp => IsAltTuple false (fun j => lam (chainVec sp j)))).card =
          (Hneg.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j)))).card := by
        refine Finset.card_bij (fun sp _ => (sp.1, fun i => !sp.2 i)) ?_ ?_ ?_
        · intro sp hsp
          simp only [Hpos, Hneg, Finset.mem_filter, Finset.mem_univ, true_and] at hsp ⊢
          refine ⟨by simp [hsp.1], ?_⟩
          have hfn : (fun j => lam (chainVec (sp.1, fun i => !sp.2 i) j)) =
              (fun j => -lam (chainVec sp j)) := by
            ext j; rw [chainVec_neg, hant _ (chainVec_nonempty sp j)]
          rw [hfn]
          exact (isAltTuple_neg false (fun j => lam (chainVec sp j))).mpr hsp.2
        · intro sp₁ _ sp₂ _ heq
          have h1 : sp₁.1 = sp₂.1 := (Prod.mk.inj heq).1
          have h2 : (fun i => !sp₁.2 i) = (fun i => !sp₂.2 i) := (Prod.mk.inj heq).2
          refine Prod.ext h1 (funext fun i => ?_)
          have := congrFun h2 i
          cases h1' : sp₁.2 i <;> cases h2' : sp₂.2 i <;> simp_all
        · intro sp hsp
          simp only [Hneg, Finset.mem_filter, Finset.mem_univ, true_and] at hsp
          refine ⟨(sp.1, fun i => !sp.2 i), ?_, ?_⟩
          · simp only [Hpos, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [hsp.1], ?_⟩
            have hfn : (fun j => lam (chainVec (sp.1, fun i => !sp.2 i) j)) =
                (fun j => -lam (chainVec sp j)) := by
              ext j; rw [chainVec_neg, hant _ (chainVec_nonempty sp j)]
            rw [hfn]
            exact (isAltTuple_neg true (fun j => lam (chainVec sp j))).mpr hsp.2
          · ext1
            · rfl
            · ext i; simp
      -- Finally `univ = Hpos ∪ Hneg` (disjoint):
      have hdisj_H : Disjoint
          (Hpos.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j))))
          (Hneg.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j)))) := by
        rw [Finset.disjoint_left]
        intro sp h1 h2
        have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        simp [h1'] at h2'
      have hunion_H :
          Hpos.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j))) ∪
          Hneg.filter (fun sp => IsAltTuple true (fun j => lam (chainVec sp j))) =
          Finset.univ.filter (fun sp : SignedPerm (d + 1) =>
            IsAltTuple true (fun j => lam (chainVec sp j))) := by
        ext sp
        simp only [Hpos, Hneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases sp.2 (Fin.last d) <;> tauto
      rw [← hunion_H, Finset.card_union_of_disjoint hdisj_H, ← hant_bij, ← hLHS, hdouble, hRHS]

/-- **Octahedral Tucker's Lemma**:
For any `N ≥ 1` and any antipodal labeling `lam : SignVec N → ℤ` whose values on nonzero sign
vectors lie in `{±1, ..., ±(N - 1)}`, there exist nonzero sign vectors `u ⪯ v` with
`lam u = -lam v`. -/
theorem octahedral_tucker {N : ℕ} (hN : 1 ≤ N) (lam : SignVec N → ℤ)
    (h0 : ∀ v, v.supp.Nonempty → lam v ≠ 0)
    (hbd : ∀ v, v.supp.Nonempty → (lam v).natAbs ≤ N - 1)
    (hant : ∀ v, v.supp.Nonempty → lam v.neg = -lam v) :
    ∃ u v : SignVec N, u.supp.Nonempty ∧ v.supp.Nonempty ∧ u.Extends v ∧ lam u = -lam v := by
  by_contra hno
  push Not at hno
  have hodd := kyFan_card_posAlt_mod_two N hN lam h0 hant hno
  have hne : (Finset.univ.filter (fun sp : SignedPerm N =>
      IsAltTuple true (fun r : Fin N => lam (chainVec sp r)))).Nonempty := by
    rw [← Finset.card_pos]; omega
  rcases hne with ⟨sp, hsp⟩
  have halt := (Finset.mem_filter.mp hsp).2
  -- The `N` values `(lam (chainVec sp r)).natAbs` are pairwise distinct in `Icc 1 (N - 1)`.
  let vals : Finset ℕ := Finset.univ.image (fun r : Fin N => (lam (chainVec sp r)).natAbs)
  have hcard : vals.card = N := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      by_contra hne
      exact halt.2.1 r₁ r₂ hne h
  have hsub : vals ⊆ Finset.Icc 1 (N - 1) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [Finset.mem_Icc]
    have hnz := h0 _ (chainVec_nonempty sp r)
    exact ⟨Int.natAbs_pos.mpr hnz, hbd _ (chainVec_nonempty sp r)⟩
  have hle : vals.card ≤ (Finset.Icc 1 (N - 1)).card := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at hle
  omega

end OctahedralTuckerAndKyFan

end CslibFrontier.Foundations.Combinatorics
