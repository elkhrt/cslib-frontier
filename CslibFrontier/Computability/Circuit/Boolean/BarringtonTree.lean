module
-- upstream: candidate

public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Barrington `S₅` Alternating-Tree Evaluation

Explicit computable `5`-cycles and conjugators in `Equiv.Perm (Fin 5)` satisfying the 9-slot
`AND`/`OR` identities, enabling streaming constant-memory evaluation of alternating Boolean trees
as an ordered group product over `9 ^ d` base-9 leaf addresses.

## Main definitions

* `CslibFrontier.Circuits.Boolean.BarringtonTree.barA`, `barB`, `barGamma`, `barP1`..`barP4`, `barQ`
* `CslibFrontier.Circuits.Boolean.BarringtonTree.barVal`, `evalOp`, `evenConst`, `evalAlt`
* `CslibFrontier.Circuits.Boolean.BarringtonTree.allBase9`, `barLeafElem`
* `CslibFrontier.Circuits.Boolean.BarringtonTree.base9DigitBits`, `base9ToBits`, `base9Val`,
  `incBase9`
* `CslibFrontier.Circuits.Boolean.BarringtonTree.fin5To3Bits`, `encS5`, `s5MulBits`

## Main results

* `CslibFrontier.Circuits.Boolean.BarringtonTree.bar_nine_slot`: the 9-slot `AND`/`OR` group
  product identity in `S₅`.
* `CslibFrontier.Circuits.Boolean.BarringtonTree.prod_allBase9_barLeafElem`: multiplying local
  leaf elements over all `9 ^ d` base-9 words evaluates an alternating Boolean tree of depth `d`.
* `CslibFrontier.Circuits.Boolean.BarringtonTree.barLeafElem_eq_explicit`: non-recursive
  characterization of each leaf element suitable for constant-depth circuit evaluation.
* `CslibFrontier.Circuits.Boolean.BarringtonTree.incBase9_getElem_allBase9`: carry-lookahead
  base-9 increment advances lexicographically through `allBase9 d`.
* `CslibFrontier.Circuits.Boolean.BarringtonTree.s5MulBits_encS5`: 15-bit bitwise multiplication
  faithfully implements permutation composition in `S₅`.
-/

public section

namespace CslibFrontier.Circuits.Boolean.BarringtonTree

/-- Computable 5-cycle `a = (0 1 2 3 4)` in `S₅`. -/
@[expose] def barA : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩

/-- Computable 5-cycle `b` in `S₅` whose commutator `[a, b]` is a nontrivial 5-cycle `γ`. -/
@[expose] def barB : Equiv.Perm (Fin 5) :=
  ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩

/-- Target non-identity 5-cycle `γ = a * b * a⁻¹ * b⁻¹` in `S₅`. -/
@[expose] def barGamma : Equiv.Perm (Fin 5) :=
  ⟨![4, 3, 0, 2, 1], ![2, 4, 3, 1, 0], by decide, by decide⟩

/-- Conjugator `p₁` satisfying `p₁ * γ * p₁⁻¹ = a`. -/
@[expose] def barP1 : Equiv.Perm (Fin 5) :=
  ⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2], by decide, by decide⟩

/-- Conjugator `p₂` satisfying `p₂ * γ * p₂⁻¹ = b`. -/
@[expose] def barP2 : Equiv.Perm (Fin 5) :=
  ⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩

/-- Conjugator `p₃` satisfying `p₃ * γ * p₃⁻¹ = a⁻¹`. -/
@[expose] def barP3 : Equiv.Perm (Fin 5) :=
  ⟨![0, 3, 1, 2, 4], ![0, 2, 3, 1, 4], by decide, by decide⟩

/-- Conjugator `p₄` satisfying `p₄ * γ * p₄⁻¹ = b⁻¹`. -/
@[expose] def barP4 : Equiv.Perm (Fin 5) :=
  ⟨![0, 4, 1, 3, 2], ![0, 2, 4, 3, 1], by decide, by decide⟩

/-- Involution conjugator `q` satisfying `q * γ⁻¹ * q⁻¹ = γ`. -/
@[expose] def barQ : Equiv.Perm (Fin 5) :=
  ⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩

/-- `barGamma` is distinct from the identity permutation. -/
theorem barGamma_ne_one : barGamma ≠ 1 := by decide

/-- Boolean value encoded in `S₅`: `true ↦ γ`, `false ↦ 1`. -/
@[expose] def barVal (b : Bool) : Equiv.Perm (Fin 5) :=
  if b then barGamma else 1

/-- Binary connective at a tree node: disjunction if `isEx = true`, conjunction if
`isEx = false`. -/
@[expose] def evalOp (isEx b0 b1 : Bool) : Bool :=
  if isEx then b0 || b1 else b0 && b1

/-- The five even-slot constant `S₅` elements for `AND` (`isEx = false`) and `OR`
(`isEx = true`) in the 9-slot Barrington expansion. -/
@[expose] def evenConst (isEx : Bool) (t : Fin 5) : Equiv.Perm (Fin 5) :=
  let gq := barGamma⁻¹ * barQ⁻¹
  if isEx then
    match t with
    | ⟨0, _⟩ => barQ * barP1 * barQ
    | ⟨1, _⟩ => gq * (barP1⁻¹ * barP2) * barQ
    | ⟨2, _⟩ => gq * (barP2⁻¹ * barP3) * barQ
    | ⟨3, _⟩ => gq * (barP3⁻¹ * barP4) * barQ
    | ⟨4, _⟩ => gq * barP4⁻¹ * gq
  else
    match t with
    | ⟨0, _⟩ => barP1
    | ⟨1, _⟩ => barP1⁻¹ * barP2
    | ⟨2, _⟩ => barP2⁻¹ * barP3
    | ⟨3, _⟩ => barP3⁻¹ * barP4
    | ⟨4, _⟩ => barP4⁻¹

/-- **9-slot Barrington `AND`/`OR` identity in `S₅`**: interleaving the five `evenConst` factors
with `(barVal b0, barVal b1, barVal b0, barVal b1)` yields `barVal (evalOp isEx b0 b1)`. -/
theorem bar_nine_slot (isEx b0 b1 : Bool) :
    evenConst isEx 0 * barVal b0 * evenConst isEx 1 * barVal b1 *
      evenConst isEx 2 * barVal b0 * evenConst isEx 3 * barVal b1 * evenConst isEx 4 =
      barVal (evalOp isEx b0 b1) := by
  revert isEx b0 b1; decide

/-- Alternating Boolean tree evaluation of depth `d`: level `l` uses `OR` if `isEx l` else `AND`. -/
@[expose] def evalAlt : ℕ → (List Bool → Bool) → (ℕ → Bool) → Bool
  | 0, M, _ => M []
  | d + 1, M, isEx =>
    evalOp (isEx 0)
      (evalAlt d (fun z => M (false :: z)) (fun l => isEx (l + 1)))
      (evalAlt d (fun z => M (true :: z)) (fun l => isEx (l + 1)))

/-- All `9 ^ d` base-9 words of length `d` in lexicographic order. -/
@[expose] def allBase9 : ℕ → List (List (Fin 9))
  | 0 => [[]]
  | d + 1 => (List.finRange 9).flatMap fun a => (allBase9 d).map (a :: ·)

/-- Length of `allBase9 d` is `9 ^ d`. -/
@[simp] theorem length_allBase9 (d : ℕ) : (allBase9 d).length = 9 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [allBase9, List.length_flatMap, List.length_map,
      ih, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
    rw [pow_succ']

/-- Every word in `allBase9 d` has length `d`. -/
theorem length_mem_allBase9 {d : ℕ} {w : List (Fin 9)} (hw : w ∈ allBase9 d) : w.length = d := by
  induction d generalizing w with
  | zero =>
    simp only [allBase9, List.mem_singleton] at hw
    subst hw; rfl
  | succ d ih =>
    simp only [allBase9, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨a, _, t, ht, rfl⟩ := hw
    simp [ih ht]

/-- `allBase9 d` is duplicate-free. -/
theorem nodup_allBase9 (d : ℕ) : (allBase9 d).Nodup := by
  induction d with
  | zero => simp [allBase9]
  | succ d ih =>
    rw [allBase9, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (List.nodup_finRange 9).imp fun hne w hw₁ hw₂ => by
      simp only [List.mem_map] at hw₁ hw₂
      obtain ⟨t₁, _, rfl⟩ := hw₁
      obtain ⟨t₂, _, hcons⟩ := hw₂
      exact hne (List.cons.inj hcons).1.symm

/-- `w ∈ allBase9 d` iff `w.length = d`. -/
theorem mem_allBase9_iff {d : ℕ} {w : List (Fin 9)} : w ∈ allBase9 d ↔ w.length = d := by
  refine ⟨length_mem_allBase9, fun h => ?_⟩
  induction d generalizing w with
  | zero => cases w with | nil => simp [allBase9] | cons _ _ => simp at h
  | succ d ih =>
    cases w with
    | nil => simp at h
    | cons a t =>
      simp only [allBase9, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨a, t, ih (by simpa using h), rfl⟩

/-- First element of `allBase9 d` is `List.replicate d 0`. -/
theorem getElem_allBase9_zero (d : ℕ) :
    (allBase9 d)[0]'(by rw [length_allBase9]; positivity) = List.replicate d 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h0 : 0 < (allBase9 d).length := by rw [length_allBase9]; positivity
    have hne : allBase9 d ≠ [] := List.ne_nil_of_length_pos h0
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have hhd : hd = List.replicate d 0 := by simpa [hcons] using ih
    simp [allBase9, List.finRange_succ, hcons, hhd, List.replicate_succ]

/-- Last element of `allBase9 d` is `List.replicate d 8`. -/
theorem getElem_allBase9_last (d : ℕ) :
    (allBase9 d)[9 ^ d - 1]'(by
      rw [length_allBase9]; have := Nat.pow_pos (a := 9) (n := d) (by omega); omega) =
      List.replicate d 8 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hpos : 0 < 9 ^ d := Nat.pow_pos (by omega)
    have hdecomp : allBase9 (d + 1) =
        ((List.finRange 8).map Fin.castSucc).flatMap (fun a => (allBase9 d).map (a :: ·)) ++
          (allBase9 d).map ((8 : Fin 9) :: ·) := by
      have h9 : List.finRange 9 = (List.finRange 8).map Fin.castSucc ++ [8] := by decide
      rw [allBase9, h9, List.flatMap_append, List.flatMap_singleton]
    have hpreLen :
        (((List.finRange 8).map Fin.castSucc).flatMap (fun a => (allBase9 d).map (a :: ·))).length =
          8 * 9 ^ d := by
      rw [List.length_flatMap, List.map_map]
      simp only [Function.comp_def, List.length_map, length_allBase9, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_finRange]
    have hEq : (allBase9 (d + 1))[9 ^ (d + 1) - 1]'(by
        rw [length_allBase9]; rw [pow_succ']; omega) =
        (((List.finRange 8).map Fin.castSucc).flatMap (fun a => (allBase9 d).map (a :: ·)) ++
          (allBase9 d).map ((8 : Fin 9) :: ·))[9 ^ (d + 1) - 1]'(by
            rw [← hdecomp, length_allBase9, pow_succ']; omega) := by
      congr 1
    rw [hEq, List.getElem_append_right (by rw [hpreLen, pow_succ']; omega), List.getElem_map]
    simp only [hpreLen, show 9 ^ (d + 1) - 1 - 8 * 9 ^ d = 9 ^ d - 1 by rw [pow_succ']; omega,
      ih, List.replicate_succ]

/-- Local `S₅` element emitted at a base-9 leaf `w : List (Fin 9)` in Barrington's 9-ary tree
expansion. -/
@[expose] def barLeafElem (M : List Bool → Bool) (isEx : ℕ → Bool) :
    List (Fin 9) → Equiv.Perm (Fin 5)
  | [] => barVal (M [])
  | a :: t =>
    if hodd : a.val % 2 = 1 then
      let b := decide (a.val = 3 ∨ a.val = 7)
      barLeafElem (fun z => M (b :: z)) (fun l => isEx (l + 1)) t
    else if t.all (· == 0) then
      evenConst (isEx 0) ⟨a.val / 2, by omega⟩
    else 1

private lemma foldl_mul_init {α G : Type*} [Monoid G] (l : List α) (f : α → G) (g : G) :
    l.foldl (fun acc x => acc * f x) g = g * l.foldl (fun acc x => acc * f x) 1 := by
  induction l generalizing g with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (g * f a), ih (f a), mul_assoc]

private lemma foldl_mul_eq_one {α G : Type*} [Monoid G] {l : List α} {f : α → G}
    (h : ∀ x ∈ l, f x = 1) : l.foldl (fun acc x => acc * f x) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.mem_cons_self ..), mul_one]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

/-- **Barrington base-9 product theorem**: multiplying `barLeafElem M isEx w` over all `9 ^ d`
base-9 words `w ∈ allBase9 d` yields `barVal (evalAlt d M isEx)`. -/
theorem prod_allBase9_barLeafElem (d : ℕ) (M : List Bool → Bool) (isEx : ℕ → Bool) :
    (allBase9 d).foldl (fun acc w => acc * barLeafElem M isEx w) 1 =
      barVal (evalAlt d M isEx) := by
  induction d generalizing M isEx with
  | zero => simp [allBase9, barLeafElem, evalAlt]
  | succ d ih =>
    have h9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    have hEven : ∀ (a : Fin 9), a.val % 2 = 0 →
        ((allBase9 d).map (a :: ·)).foldl (fun acc w => acc * barLeafElem M isEx w) 1 =
          evenConst (isEx 0) ⟨a.val / 2, by omega⟩ := by
      intro a ha
      have h0 : 0 < (allBase9 d).length := by rw [length_allBase9]; positivity
      have hne : allBase9 d ≠ [] := List.ne_nil_of_length_pos h0
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hhd : hd = List.replicate d 0 := by
        have := getElem_allBase9_zero d; simpa [hcons] using this
      have hnod : (allBase9 d).Nodup := nodup_allBase9 d
      rw [hcons, List.nodup_cons] at hnod
      rw [hcons, List.map_cons, List.foldl_cons, one_mul, foldl_mul_init]
      have hfirst : barLeafElem M isEx (a :: hd) = evenConst (isEx 0) ⟨a.val / 2, by omega⟩ := by
        unfold barLeafElem
        rw [dite_eq_right (by omega : a.val % 2 ≠ 1), hhd]
        simp
      have hrest : (tl.map (a :: ·)).foldl (fun acc w => acc * barLeafElem M isEx w) 1 = 1 := by
        refine foldl_mul_eq_one fun w hw => ?_
        rw [List.mem_map] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        have htLen : t.length = d :=
          length_mem_allBase9 (by rw [hcons]; exact List.mem_cons_of_mem hd ht)
        have htNe : t ≠ List.replicate d 0 := fun h => hnod.1 (hhd.symm ▸ h ▸ ht)
        have hallF : t.all (· == 0) = false := by
          rw [List.all_eq_false]
          by_contra hAll; push Not at hAll; apply htNe
          refine List.ext_getElem (by simp [htLen]) fun j hj₁ hj₂ => ?_
          have hmem := hAll t[j] (List.getElem_mem hj₁)
          simp at hmem; simp [hmem]
        unfold barLeafElem
        rw [dite_eq_right (by omega : a.val % 2 ≠ 1), hallF]; rfl
      rw [hfirst, hrest, mul_one]
    have hOdd : ∀ (a : Fin 9), a.val % 2 = 1 →
        ((allBase9 d).map (a :: ·)).foldl (fun acc w => acc * barLeafElem M isEx w) 1 =
          barVal (evalAlt d (fun z => M (decide (a.val = 3 ∨ a.val = 7) :: z))
            (fun l => isEx (l + 1))) := by
      intro a ha
      rw [List.foldl_map]
      have hcongr : (allBase9 d).foldl (fun acc t => acc * barLeafElem M isEx (a :: t)) 1 =
          (allBase9 d).foldl (fun acc t =>
            acc * barLeafElem (fun z => M (decide (a.val = 3 ∨ a.val = 7) :: z))
              (fun l => isEx (l + 1)) t) 1 := by
        congr 1; funext acc t; conv_lhs => unfold barLeafElem
        rw [dite_eq_left ha]
      rw [hcongr, ih]
    rw [allBase9, h9]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
    rw [foldl_mul_init ((allBase9 d).map ((8 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((7 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((6 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((5 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((4 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((3 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((2 : Fin 9) :: ·)),
      foldl_mul_init ((allBase9 d).map ((1 : Fin 9) :: ·))]
    rw [hEven 0 (by decide), hOdd 1 (by decide), hEven 2 (by decide), hOdd 3 (by decide),
      hEven 4 (by decide), hOdd 5 (by decide), hEven 6 (by decide), hOdd 7 (by decide),
      hEven 8 (by decide)]
    exact bar_nine_slot (isEx 0) _ _

/-- Non-recursive characterization of `barLeafElem` suitable for constant-depth circuit
evaluation. -/
theorem barLeafElem_eq_explicit (M : List Bool → Bool) (isEx : ℕ → Bool) (w : List (Fin 9)) :
    barLeafElem M isEx w =
      if w.all (fun a => a.val % 2 == 1) then
        barVal (M (w.map fun a => decide (a.val = 3 ∨ a.val = 7)))
      else
        match (List.range w.length).find? (fun l => (w.getD l 0).val % 2 == 0) with
        | none => 1
        | some l =>
          if (w.drop (l + 1)).all (· == 0) then
            evenConst (isEx l) ⟨(w.getD l 0).val / 2, by have := (w.getD l 0).isLt; omega⟩
          else 1 := by
  induction w generalizing M isEx with
  | nil => simp [barLeafElem]
  | cons a t ih =>
    unfold barLeafElem
    by_cases hodd : a.val % 2 = 1
    · rw [dite_eq_left hodd, ih]
      have haOdd : (a.val % 2 == 1) = true := by simp [hodd]
      have haNotEven : (a.val % 2 == 0) = false := by simp [hodd]
      simp only [List.all_cons, haOdd, Bool.true_and, List.map_cons]
      by_cases hall : t.all (fun x => x.val % 2 == 1) = true
      · simp [hall]
      · simp only [hall]
        rw [List.length_cons, List.range_succ_eq_map, List.find?_cons]
        simp only [List.getD_cons_zero, haNotEven, Bool.false_eq_true, ↓reduceIte,
          List.find?_map]
        have hcongr : (List.range t.length).find?
            ((fun l => ((a :: t).getD l 0).val % 2 == 0) ∘ (· + 1)) =
            (List.range t.length).find? (fun l => (t.getD l 0).val % 2 == 0) := by
          congr 1
        rw [hcongr]
        cases hfind : (List.range t.length).find? (fun l => (t.getD l 0).val % 2 == 0) with
        | none => rfl
        | some l => simp [List.drop_succ_cons]
    · rw [dite_eq_right hodd]
      have haEven : a.val % 2 = 0 := by omega
      simp only [List.all_cons, haEven, show (0 == 1) = false by decide, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.range_succ_eq_map, List.find?_cons,
        List.getD_cons_zero, beq_self_eq_true, List.drop_succ_cons, List.drop_zero]

/-- 4-bit MSB-first encoding of a base-9 digit `a : Fin 9`. -/
@[expose] def base9DigitBits (a : Fin 9) : List Bool :=
  [decide (a.val / 8 = 1), decide ((a.val / 4) % 2 = 1),
   decide ((a.val / 2) % 2 = 1), decide (a.val % 2 = 1)]

/-- Length of `base9DigitBits a` is `4`. -/
@[simp] theorem length_base9DigitBits (a : Fin 9) : (base9DigitBits a).length = 4 := rfl

/-- `base9DigitBits` is injective on `Fin 9`. -/
theorem base9DigitBits_inj : Function.Injective base9DigitBits := by
  intro a b h; revert a b h; decide

/-- Encode a base-9 word `w : List (Fin 9)` into `4 * w.length` bits. -/
@[expose] def base9ToBits (w : List (Fin 9)) : List Bool :=
  w.flatMap base9DigitBits

/-- Length of `base9ToBits w` is `4 * w.length`. -/
@[simp] theorem length_base9ToBits (w : List (Fin 9)) : (base9ToBits w).length = 4 * w.length := by
  simp [base9ToBits, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_comm]

/-- `base9ToBits` is injective. -/
theorem base9ToBits_inj : Function.Injective base9ToBits := by
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons a t => simp [base9ToBits, base9DigitBits] at h
  | cons a₁ t₁ ih =>
    cases w₂ with
    | nil => simp [base9ToBits, base9DigitBits] at h
    | cons a₂ t₂ =>
      simp only [base9ToBits, List.flatMap_cons] at h
      have hpair := List.append_inj h (by simp)
      rw [base9DigitBits_inj hpair.1, ih hpair.2]

/-- Base-9 numeric value of a base-9 word (MSB-first). -/
@[expose] def base9Val : List (Fin 9) → ℕ
  | [] => 0
  | a :: t => a.val * 9 ^ t.length + base9Val t

/-- `base9Val w < 9 ^ w.length`. -/
theorem base9Val_lt (w : List (Fin 9)) : base9Val w < 9 ^ w.length := by
  induction w with
  | nil => simp [base9Val]
  | cons a t ih =>
    simp only [base9Val, List.length_cons, pow_succ']
    have ha : a.val + 1 ≤ 9 := a.isLt
    have h1 : (a.val + 1) * 9 ^ t.length ≤ 9 * 9 ^ t.length := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at h1; omega

/-- `base9Val` is injective on words of equal length. -/
theorem base9Val_inj {w₁ w₂ : List (Fin 9)} (hlen : w₁.length = w₂.length)
    (hval : base9Val w₁ = base9Val w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      have ht : t₁.length = t₂.length := by simpa using hlen
      simp only [base9Val, ht] at hval
      have h1 := base9Val_lt t₁
      have h2 := base9Val_lt t₂
      rw [ht] at h1
      have ha : a₁.val = a₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (a₁.val + 1) * 9 ^ t₂.length ≤ a₂.val * 9 ^ t₂.length :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this; omega
        · have : (a₂.val + 1) * 9 ^ t₂.length ≤ a₁.val * 9 ^ t₂.length :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at this; omega
      have hta : a₁ = a₂ := Fin.ext ha
      subst hta
      exact congrArg (a₁ :: ·) (ih ht (by omega))

/-- `base9Val (allBase9 d)[i] = i` for all `i < 9 ^ d`. -/
theorem base9Val_getElem_allBase9 {d i : ℕ} (hi : i < 9 ^ d) :
    base9Val ((allBase9 d)[i]'(by rw [length_allBase9]; exact hi)) = i := by
  induction d generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ d ih =>
    have hpos : 0 < 9 ^ d := Nat.pow_pos (by omega)
    have hq : i / 9 ^ d < 9 := by
      rw [pow_succ'] at hi; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : i % 9 ^ d < 9 ^ d := Nat.mod_lt i hpos
    have hsplit : (allBase9 (d + 1))[i]'(by rw [length_allBase9]; exact hi) =
        ⟨i / 9 ^ d, hq⟩ :: (allBase9 d)[i % 9 ^ d]'(by rw [length_allBase9]; exact hr) := by
      have hflat : ∀ (as : List (Fin 9)) (k : ℕ) (hk : k < as.length * 9 ^ d),
          (as.flatMap fun a => (allBase9 d).map (a :: ·))[k]'(by
            simp only [List.length_flatMap, List.length_map, length_allBase9, List.map_const',
              List.sum_replicate, smul_eq_mul]
            exact hk) =
          as[k / 9 ^ d]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])) ::
            (allBase9 d)[k % 9 ^ d]'(by rw [length_allBase9]; exact Nat.mod_lt k hpos) := by
        intro as
        induction as with
        | nil => intro k hk; simp at hk
        | cons a rest ihA =>
          intro k hk
          simp only [List.flatMap_cons]
          by_cases hlt : k < 9 ^ d
          · rw [List.getElem_append_left (by simp [length_allBase9, hlt]), List.getElem_map]
            have hdiv : k / 9 ^ d = 0 := Nat.div_eq_of_lt hlt
            have hmod : k % 9 ^ d = k := Nat.mod_eq_of_lt hlt
            simp [hdiv, hmod]
          · rw [List.getElem_append_right (by simp [length_allBase9]; omega)]
            have hk' : k - 9 ^ d < rest.length * 9 ^ d := by
              simp only [List.length_cons, Nat.succ_mul] at hk; omega
            have hrec := ihA (k - 9 ^ d) hk'
            have hdiv : k / 9 ^ d = (k - 9 ^ d) / 9 ^ d + 1 := by
              have h1 : k = (k - 9 ^ d) + 9 ^ d := by omega
              conv_lhs => rw [h1, Nat.add_div_right _ hpos]
            have hmod : k % 9 ^ d = (k - 9 ^ d) % 9 ^ d := by
              have h1 : k = (k - 9 ^ d) + 9 ^ d := by omega
              conv_lhs => rw [h1, Nat.add_mod_right]
            simpa [length_allBase9, hdiv, hmod] using hrec
      have h := hflat (List.finRange 9) i (by
        simp only [List.length_finRange]; rw [pow_succ'] at hi; exact hi)
      simpa [allBase9] using h
    rw [hsplit, base9Val, length_mem_allBase9 (List.getElem_mem _), ih hr]
    exact Nat.div_add_mod' i (9 ^ d)

/-- Carry-lookahead base-9 increment on `List (Fin 9)` (wrapping `8^d` to `0^d`). -/
@[expose] def incBase9 (w : List (Fin 9)) : List (Fin 9) :=
  (List.range w.length).map fun l =>
    let d := w.getD l 0
    let carry := (List.range w.length).all fun j => decide (j ≤ l) || (w.getD j 0 == 8)
    if carry then if h : d.val + 1 < 9 then ⟨d.val + 1, h⟩ else 0
    else d

/-- Length of `incBase9 w` equals `w.length`. -/
@[simp] theorem length_incBase9 (w : List (Fin 9)) : (incBase9 w).length = w.length := by
  simp [incBase9]

/-- For every `i + 1 < 9 ^ d`, `incBase9 (allBase9 d)[i] = (allBase9 d)[i + 1]`. -/
theorem incBase9_getElem_allBase9 {d i : ℕ} (hi : i + 1 < 9 ^ d) :
    incBase9 ((allBase9 d)[i]'(by rw [length_allBase9]; omega)) =
      (allBase9 d)[i + 1]'(by rw [length_allBase9]; exact hi) := by
  set w := (allBase9 d)[i]'(by rw [length_allBase9]; omega)
  have hwLen : w.length = d := length_mem_allBase9 (List.getElem_mem _)
  have hwVal : base9Val w = i := base9Val_getElem_allBase9 (by omega)
  have hw1Val : base9Val ((allBase9 d)[i + 1]'(by rw [length_allBase9]; exact hi)) = i + 1 :=
    base9Val_getElem_allBase9 hi
  have hw1Len : ((allBase9 d)[i + 1]'(by rw [length_allBase9]; exact hi)).length = d :=
    length_mem_allBase9 (List.getElem_mem _)
  refine base9Val_inj (by rw [length_incBase9, hwLen, hw1Len]) ?_
  rw [hw1Val, ← hwVal]
  have hne : w ≠ List.replicate w.length 8 := by
    intro h
    have hval8 : ∀ m, base9Val (List.replicate m (8 : Fin 9)) = 9 ^ m - 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, base9Val, List.length_replicate, ih, pow_succ']
        have := Nat.pow_pos (a := 9) (n := m) (by omega)
        omega
    rw [h, hval8, hwLen] at hwVal
    omega
  suffices hmain : ∀ u : List (Fin 9), u ≠ List.replicate u.length 8 →
      base9Val (incBase9 u) = base9Val u + 1 from hmain w hne
  intro u hneU
  induction u with
  | nil => exact absurd rfl hneU
  | cons a t ih =>
    have hinc_cons : incBase9 (a :: t) =
        (if t.all (· == 8) then (if h : a.val + 1 < 9 then ⟨a.val + 1, h⟩ else 0) else a) ::
          incBase9 t := by
      refine List.ext_getElem (by simp) fun l hl₁ hl₂ => ?_
      have hlLt : l < t.length + 1 := by simpa using hl₁
      cases l with
      | zero =>
        simp only [incBase9, List.getElem_map, List.getElem_range, List.getD_cons_zero,
          List.getElem_cons_zero, List.length_cons]
        have hcar : ((List.range (t.length + 1)).all fun j =>
            decide (j ≤ 0) || ((a :: t).getD j 0 == 8)) = t.all (· == 8) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          constructor
          · intro h x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have h1 := h (j + 1) (List.mem_range.mpr (by omega))
            rw [decide_eq_false (by omega : ¬(j + 1 ≤ 0)), Bool.false_or,
              List.getD_cons_succ, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj, Option.getD_some] at h1
            exact h1
          · intro h j hj
            have hjLt : j < t.length + 1 := List.mem_range.mp hj
            cases j with
            | zero => simp
            | succ j' =>
              rw [decide_eq_false (by omega : ¬(j' + 1 ≤ 0)), Bool.false_or,
                List.getD_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact h _ (List.getElem_mem _)
        rw [hcar]
      | succ l' =>
        simp only [incBase9, List.getElem_map, List.getElem_range, List.getD_cons_succ,
          List.getElem_cons_succ, List.length_cons]
        have hcar : ((List.range (t.length + 1)).all fun j =>
            decide (j ≤ l' + 1) || ((a :: t).getD j 0 == 8)) =
            ((List.range t.length).all fun j => decide (j ≤ l') || (t.getD j 0 == 8)) := by
          rw [List.range_succ_eq_map, List.all_cons]
          simp only [Nat.zero_le, decide_true, Bool.true_or, Bool.true_and, List.all_map]
          rfl
        rw [hcar]
    rw [hinc_cons]
    by_cases htAll : t.all (· == 8) = true
    · have htRep : t = List.replicate t.length 8 := by
        refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
        have h := List.all_eq_true.mp htAll t[j] (List.getElem_mem hj₁)
        simp at h; simp [h]
      have haLt : a.val + 1 < 9 := by
        by_contra hge
        have ha8 : a = 8 := Fin.ext (by have := a.isLt; omega)
        apply hneU; rw [ha8, htRep]; simp [List.replicate_succ]
      have hincT : incBase9 t = List.replicate t.length 0 := by
        refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
        have hjLt : j < t.length := by simpa using hj₁
        have hget : ∀ u < t.length, t.getD u 0 = 8 := fun u hu => by
          rw [htRep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hu]),
            Option.getD_some, List.getElem_replicate]
        have hcar : ((List.range t.length).all fun u => decide (u ≤ j) || (t.getD u 0 == 8)) =
            true := by
          rw [List.all_eq_true]; intro u hu
          rw [hget u (List.mem_range.mp hu)]; simp
        simp only [incBase9, List.getElem_map, List.getElem_range, hcar, ↓reduceIte,
          hget j hjLt, List.getElem_replicate]
        rfl
      have hval0 : ∀ m, base9Val (List.replicate m (0 : Fin 9)) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, base9Val, ih]
      have hval8 : ∀ m, base9Val (List.replicate m (8 : Fin 9)) = 9 ^ m - 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ, base9Val, List.length_replicate, ih, pow_succ']
          have := Nat.pow_pos (a := 9) (n := m) (by omega); omega
      simp only [htAll, ↓reduceIte, haLt, ↓reduceDIte, hincT, base9Val, List.length_replicate,
        hval0, add_zero]
      conv_rhs => rw [htRep, List.length_replicate, hval8]
      rw [Nat.succ_mul]
      have := Nat.pow_pos (a := 9) (n := t.length) (by omega)
      omega
    · have htNe : t ≠ List.replicate t.length 8 := by
        intro h; apply htAll; rw [h]; simp
      rw [ite_eq_right htAll]
      simp only [base9Val, length_incBase9, ih htNe]
      omega

/-- 3-bit MSB-first encoding of a value in `Fin 5`. -/
@[expose] def fin5To3Bits (x : Fin 5) : List Bool :=
  [decide (x.val / 4 = 1), decide ((x.val / 2) % 2 = 1), decide (x.val % 2 = 1)]

/-- 15-bit encoding of a permutation `σ : Equiv.Perm (Fin 5)` as five 3-bit images. -/
@[expose] def encS5 (σ : Equiv.Perm (Fin 5)) : List Bool :=
  (List.finRange 5).flatMap fun i => fin5To3Bits (σ i)

/-- Length of `encS5 σ` is `15`. -/
@[simp] theorem length_encS5 (σ : Equiv.Perm (Fin 5)) : (encS5 σ).length = 15 := rfl

/-- Bitwise multiplication of two 15-bit `S₅` encodings (`encS5 σ` and `encS5 τ`), computing
`encS5 (σ * τ)`. -/
@[expose] def s5MulBits (u v : List Bool) : List Bool :=
  (List.range 5).flatMap fun i =>
    let v0 := v.getD (3 * i) false
    let v1 := v.getD (3 * i + 1) false
    let v2 := v.getD (3 * i + 2) false
    let j := (if v0 then 4 else 0) + (if v1 then 2 else 0) + (if v2 then 1 else 0)
    [u.getD (3 * j) false, u.getD (3 * j + 1) false, u.getD (3 * j + 2) false]

/-- Length of `s5MulBits u v` is `15`. -/
@[simp] theorem length_s5MulBits (u v : List Bool) : (s5MulBits u v).length = 15 := by
  simp [s5MulBits]

/-- `s5MulBits (encS5 σ) (encS5 τ) = encS5 (σ * τ)` for all `σ, τ : Equiv.Perm (Fin 5)`. -/
theorem s5MulBits_encS5 (σ τ : Equiv.Perm (Fin 5)) :
    s5MulBits (encS5 σ) (encS5 τ) = encS5 (σ * τ) := by
  have hval3 : ∀ x : Fin 5,
      (if decide (x.val / 4 = 1) then 4 else 0) +
      (if decide ((x.val / 2) % 2 = 1) then 2 else 0) +
      (if decide (x.val % 2 = 1) then 1 else 0) = x.val := by decide
  have hget : ∀ (π : Equiv.Perm (Fin 5)) (i : Fin 5),
      (encS5 π).getD (3 * i.val) false = decide ((π i).val / 4 = 1) ∧
      (encS5 π).getD (3 * i.val + 1) false = decide (((π i).val / 2) % 2 = 1) ∧
      (encS5 π).getD (3 * i.val + 2) false = decide ((π i).val % 2 = 1) := by
    intro π i
    fin_cases i <;> simp [encS5, fin5To3Bits, List.finRange_succ]
  have h5 : List.range 5 = (List.finRange 5).map Fin.val := by decide
  conv_lhs => unfold s5MulBits; rw [h5, List.flatMap_map]
  conv_rhs => unfold encS5
  congr 1; funext i
  simp only [(hget τ i).1, (hget τ i).2.1, (hget τ i).2.2, hval3 (τ i),
    (hget σ (τ i)).1, (hget σ (τ i)).2.1, (hget σ (τ i)).2.2]
  rfl

/-- `encS5` distinguishes `barGamma` from the identity permutation. -/
theorem encS5_barGamma_ne_one : encS5 barGamma ≠ encS5 1 := by decide

end CslibFrontier.Circuits.Boolean.BarringtonTree

end
