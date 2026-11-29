module


public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Pfaffians, Perfect-Matching Expansion, and Schur-Complement Reduction

Purely algebraic theory of the Pfaffian of an even-dimensional alternating skew-symmetric matrix:

* `IsSkewSym`: alternating skew-symmetric predicate (`∀ i, A i i = 0` and `∀ i j, A j i = -A i j`).
* `pfaffian`: recursive Laplace expansion along row `0`.
* `pfaffian_eq_sum_canonMatch` & `matchTerm_eq_of_invOfPerm_eq`: exact equivalence with the signed
  sum over all perfect matchings (fixed-point-free involutions), invariant under pairing order.
* `pfaffian_submatrix_perm`: `pfaffian (A.submatrix σ σ) = (Equiv.Perm.sign σ : K) * pfaffian A`.
* `pfaffian_shearCongr`: invariance under elementary skew-congruence `E_{i,j}(c) A E_{i,j}(c)ᵀ`.
* `pfaffian_schurSkew`: exact Schur-complement reduction
  `pfaffian A = (-1)^p * A 0 p.succ * pfaffian (schurSkew A p)`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra

open scoped Matrix BigOperators

/-! ### Skew-Symmetric Matrices and Recursive Pfaffian -/

/-- A square matrix `A` is alternating skew-symmetric (`A i i = 0` and `A j i = -A i j`). -/
@[expose] def IsSkewSym {ι K : Type*} [Ring K] (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A j i = -A i j)

theorem IsSkewSym.submatrix {ι κ K : Type*} [Ring K] {A : Matrix ι ι K} (hA : IsSkewSym A)
    (f : κ → ι) : IsSkewSym (A.submatrix f f) :=
  ⟨fun i => hA.1 (f i), fun i j => hA.2 (f i) (f j)⟩

/-- Strictly increasing map `Fin (2 * m) → Fin (2 * (m + 1))` skipping `0` and `p.succ`. -/
@[expose] def skipPair {m : ℕ} (p : Fin (2 * m + 1)) (k : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  (p.succAbove k).succ

theorem skipPair_val {m : ℕ} (p : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    (skipPair p k).val = if k.val < p.val then k.val + 1 else k.val + 2 := by
  simp only [skipPair, Fin.val_succ, Fin.succAbove]
  by_cases h : k.val < p.val
  · have h' : k.castSucc < p := Fin.lt_def.mpr h
    simp [h, h']
  · have h' : ¬ (k.castSucc < p) := fun hlt => h (Fin.lt_def.mp hlt)
    simp [h, h']

theorem skipPair_strictMono {m : ℕ} (p : Fin (2 * m + 1)) : StrictMono (skipPair p) := by
  intro a b hab
  rw [Fin.lt_def, skipPair_val, skipPair_val]
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  split_ifs <;> omega

theorem skipPair_injective {m : ℕ} (p : Fin (2 * m + 1)) : Function.Injective (skipPair p) :=
  (skipPair_strictMono p).injective

theorem skipPair_ne_zero {m : ℕ} (p : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipPair p k ≠ 0 := Fin.succ_ne_zero _

theorem skipPair_ne_succ {m : ℕ} (p : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipPair p k ≠ p.succ := fun h => Fin.succAbove_ne p k (Fin.succ_injective _ h)

theorem exists_skipPair_of_ne {m : ℕ} (p : Fin (2 * m + 1)) (x : Fin (2 * (m + 1)))
    (hx0 : x ≠ 0) (hxp : x ≠ p.succ) : ∃ k : Fin (2 * m), skipPair p k = x := by
  obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx0
  have hyp : y ≠ p := fun h => hxp (congrArg Fin.succ h)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hyp
  exact ⟨k, rfl⟩

/-- Recursive Laplace definition of the Pfaffian of a `(2 * m) × (2 * m)` matrix. -/
@[expose] def pfaffian {K : Type*} [CommRing K] :
    {m : ℕ} → Matrix (Fin (2 * m)) (Fin (2 * m)) K → K
  | 0, _ => 1
  | m + 1, A =>
      ∑ p : Fin (2 * m + 1),
        ((-1 : K) ^ p.val) * A 0 p.succ * pfaffian (A.submatrix (skipPair p) (skipPair p))

@[simp]
theorem pfaffian_zero {K : Type*} [CommRing K] (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) K) :
    pfaffian A = 1 := rfl

theorem pfaffian_succ {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) :
    pfaffian A =
      ∑ p : Fin (2 * m + 1),
        ((-1 : K) ^ p.val) * A 0 p.succ * pfaffian (A.submatrix (skipPair p) (skipPair p)) := rfl

theorem pfaffian_eq_zero_of_row_zero {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (h0 : ∀ p : Fin (2 * m + 1), A 0 p.succ = 0) :
    pfaffian A = 0 := by
  rw [pfaffian_succ]
  exact Finset.sum_eq_zero fun p _ => by simp [h0 p]

/-! ### Perfect-Matching Expansion and Permutation Congruence -/

/-- Canonical even pairing index `2 * k` inside `Fin (2 * m)`. -/
@[expose] def evenIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val, by omega⟩

/-- Canonical odd pairing index `2 * k + 1` inside `Fin (2 * m)`. -/
@[expose] def oddIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩

theorem evenIdx_ne_oddIdx {m : ℕ} (a b : Fin m) : evenIdx a ≠ oddIdx b := by
  intro h; have := congrArg Fin.val h; simp [evenIdx, oddIdx] at this; omega

theorem evenIdx_inj {m : ℕ} {a b : Fin m} (h : evenIdx a = evenIdx b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp [evenIdx] at this; omega)

theorem oddIdx_inj {m : ℕ} {a b : Fin m} (h : oddIdx a = oddIdx b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp [oddIdx] at this; omega)

/-- The fixed-point-free involution swapping `2 * k` and `2 * k + 1` in `Fin (2 * m)`. -/
@[expose] def pairSwap (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun i := if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  invFun i := if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext; by_cases h : i.val % 2 = 0
    · have h2 : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [h, h2]
    · have h2 : (i.val - 1) % 2 = 0 := by omega
      simp [h, h2]; omega
  right_inv i := by
    ext; by_cases h : i.val % 2 = 0
    · have h2 : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [h, h2]
    · have h2 : (i.val - 1) % 2 = 0 := by omega
      simp [h, h2]; omega

theorem pairSwap_evenIdx {m : ℕ} (k : Fin m) : pairSwap m (evenIdx k) = oddIdx k := by
  ext; simp [pairSwap, evenIdx, oddIdx]

theorem pairSwap_oddIdx {m : ℕ} (k : Fin m) : pairSwap m (oddIdx k) = evenIdx k := by
  ext; simp [pairSwap, evenIdx, oddIdx]

theorem pairSwap_sq (m : ℕ) : pairSwap m * pairSwap m = 1 := by
  apply Equiv.ext; intro i; exact (pairSwap m).left_inv i

theorem pairSwap_ne_self {m : ℕ} (i : Fin (2 * m)) : pairSwap m i ≠ i := by
  intro h; have := congrArg Fin.val h
  by_cases hp : i.val % 2 = 0
  · simp [pairSwap, hp] at this
  · simp [pairSwap, hp] at this; omega

theorem pairSwap_div_two {m : ℕ} (i : Fin (2 * m)) : (pairSwap m i).val / 2 = i.val / 2 := by
  by_cases hp : i.val % 2 = 0 <;> simp [pairSwap, hp] <;> omega

/-- Fixed-point-free involution associated with a permutation `π` of `Fin (2 * m)`. -/
@[expose] def invOfPerm {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m)) :=
  π * pairSwap m * π⁻¹

/-- Signed matching product associated with a permutation `π` of `Fin (2 * m)`. -/
@[expose] def matchTerm {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (π : Equiv.Perm (Fin (2 * m))) : K :=
  ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin m, A (π (evenIdx k)) (π (oddIdx k))

/-- Canonical perfect matching: `π(2k) < π(2k+1)` and `π(0) < π(2) < ⋯ < π(2m-2)`. -/
@[expose] def IsCanonMatch {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) : Prop :=
  (∀ k : Fin m, π (evenIdx k) < π (oddIdx k)) ∧
    (∀ k₁ k₂ : Fin m, k₁ < k₂ → π (evenIdx k₁) < π (evenIdx k₂))

instance instDecidableIsCanonMatch {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    Decidable (IsCanonMatch π) := by
  unfold IsCanonMatch; infer_instance

/-- Subtype of canonical perfect-matching permutations. -/
abbrev CanonMatch (m : ℕ) : Type := {π : Equiv.Perm (Fin (2 * m)) // IsCanonMatch π}

private def blockPerm {m : ℕ} (f : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun i := ⟨2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2, by
    have := (f ⟨i.val / 2, by omega⟩).isLt; omega⟩
  invFun i := ⟨2 * (f.symm ⟨i.val / 2, by omega⟩).val + i.val % 2, by
    have := (f.symm ⟨i.val / 2, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext
    have h1 : (2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
        (f ⟨i.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    dsimp only; rw [h2]
    have hfin : (⟨(2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by
        have := (f ⟨i.val / 2, by omega⟩).isLt; omega⟩ : Fin m) = f ⟨i.val / 2, by omega⟩ :=
      Fin.ext h1
    rw [hfin, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv i := by
    ext
    have h1 : (2 * (f.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
        (f.symm ⟨i.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (f.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    dsimp only; rw [h2]
    have hfin : (⟨(2 * (f.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by
        have := (f.symm ⟨i.val / 2, by omega⟩).isLt; omega⟩ : Fin m) =
        f.symm ⟨i.val / 2, by omega⟩ := Fin.ext h1
    rw [hfin, Equiv.apply_symm_apply]; dsimp only; omega

private theorem blockPerm_evenIdx {m : ℕ} (f : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPerm f (evenIdx k) = evenIdx (f k) := by
  ext; simp only [blockPerm, Equiv.coe_fn_mk, evenIdx, Fin.val_mk]
  have hk : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp)
  rw [hk]; omega

private theorem blockPerm_oddIdx {m : ℕ} (f : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPerm f (oddIdx k) = oddIdx (f k) := by
  ext; simp only [blockPerm, Equiv.coe_fn_mk, oddIdx, Fin.val_mk]
  have hk : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp; omega)
  rw [hk]; omega

private theorem blockPerm_one (m : ℕ) : blockPerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i; simp [blockPerm]; omega

private theorem blockPerm_mul {m : ℕ} (f g : Equiv.Perm (Fin m)) :
    blockPerm (f * g) = blockPerm f * blockPerm g := by
  ext i
  let k : Fin m := ⟨i.val / 2, by omega⟩
  by_cases he : i.val % 2 = 0
  · have hi : i = evenIdx k := Fin.ext (by simp [evenIdx, k]; omega)
    rw [hi, Equiv.Perm.mul_apply, blockPerm_evenIdx, blockPerm_evenIdx, blockPerm_evenIdx]; rfl
  · have hi : i = oddIdx k := Fin.ext (by simp [oddIdx, k]; omega)
    rw [hi, Equiv.Perm.mul_apply, blockPerm_oddIdx, blockPerm_oddIdx, blockPerm_oddIdx]; rfl

private theorem sign_blockPerm {m : ℕ} (f : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm f) = 1 := by
  induction f using Equiv.Perm.swap_induction_on with
  | one => rw [blockPerm_one, map_one]
  | swap_mul g a b hab ih =>
      rw [blockPerm_mul, map_mul, ih, mul_one]
      have hsw : blockPerm (Equiv.swap a b) =
          Equiv.swap (evenIdx a) (evenIdx b) * Equiv.swap (oddIdx a) (oddIdx b) := by
        ext i
        let k : Fin m := ⟨i.val / 2, by omega⟩
        by_cases he : i.val % 2 = 0
        · have hi : i = evenIdx k := Fin.ext (by simp [evenIdx, k]; omega)
          rw [hi, blockPerm_evenIdx, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx k a) (evenIdx_ne_oddIdx k b)]
          by_cases hka : k = a
          · subst hka; simp
          · by_cases hkb : k = b
            · subst hkb; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
                Equiv.swap_apply_of_ne_of_ne (fun h => hka (evenIdx_inj h))
                  (fun h => hkb (evenIdx_inj h))]
        · have hi : i = oddIdx k := Fin.ext (by simp [oddIdx, k]; omega)
          rw [hi, blockPerm_oddIdx, Equiv.Perm.mul_apply]
          by_cases hka : k = a
          · rw [hka, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a b).symm
                (evenIdx_ne_oddIdx b b).symm]
          · by_cases hkb : k = b
            · rw [hkb, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a a).symm
                  (evenIdx_ne_oddIdx b a).symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
                Equiv.swap_apply_of_ne_of_ne (fun h => hka (oddIdx_inj h))
                  (fun h => hkb (oddIdx_inj h)),
                Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a k).symm
                  (evenIdx_ne_oddIdx b k).symm]
      rw [hsw, map_mul,
        Equiv.Perm.sign_swap (fun h => hab (evenIdx_inj h)),
        Equiv.Perm.sign_swap (fun h => hab (oddIdx_inj h))]
      rfl

private def flipPerm {m : ℕ} (flips : Fin m → Bool) : Equiv.Perm (Fin (2 * m)) where
  toFun i := if flips ⟨i.val / 2, by omega⟩ then pairSwap m i else i
  invFun i := if flips ⟨i.val / 2, by omega⟩ then pairSwap m i else i
  left_inv i := by
    dsimp only
    by_cases hf : flips ⟨i.val / 2, by omega⟩ = true
    · rw [ite_eq_left hf]
      have hfin : (⟨(pairSwap m i).val / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (pairSwap_div_two i)
      rw [hfin, ite_eq_left hf]
      have hsq := congrArg (fun p => p i) (pairSwap_sq m)
      simpa using hsq
    · rw [ite_eq_right hf, ite_eq_right hf]
  right_inv i := by
    dsimp only
    by_cases hf : flips ⟨i.val / 2, by omega⟩ = true
    · rw [ite_eq_left hf]
      have hfin : (⟨(pairSwap m i).val / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (pairSwap_div_two i)
      rw [hfin, ite_eq_left hf]
      have hsq := congrArg (fun p => p i) (pairSwap_sq m)
      simpa using hsq
    · rw [ite_eq_right hf, ite_eq_right hf]

private theorem flipPerm_evenIdx {m : ℕ} (flips : Fin m → Bool) (k : Fin m) :
    flipPerm flips (evenIdx k) = if flips k then oddIdx k else evenIdx k := by
  change (if flips ⟨(2 * k.val) / 2, _⟩ = true then pairSwap m (evenIdx k) else evenIdx k) = _
  have hk : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp)
  rw [hk, pairSwap_evenIdx]

private theorem flipPerm_oddIdx {m : ℕ} (flips : Fin m → Bool) (k : Fin m) :
    flipPerm flips (oddIdx k) = if flips k then evenIdx k else oddIdx k := by
  change (if flips ⟨(2 * k.val + 1) / 2, _⟩ = true then pairSwap m (oddIdx k) else oddIdx k) = _
  have hk : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp; omega)
  rw [hk, pairSwap_oddIdx]

private theorem sign_flipPerm {m : ℕ} (flips : Fin m → Bool) :
    Equiv.Perm.sign (flipPerm flips) =
      ∏ k : Fin m, if flips k then (-1 : ℤˣ) else 1 := by
  have hprod : ∀ s : Finset (Fin m),
      Equiv.Perm.sign (flipPerm (fun k => decide (k ∈ s))) = ∏ k ∈ s, (-1 : ℤˣ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h1 : flipPerm (fun _ : Fin m => decide (False)) = 1 := by
          ext i; simp [flipPerm]
        simpa using congrArg Equiv.Perm.sign h1
    | insert a s ha ih =>
        have hmul : flipPerm (fun k => decide (k ∈ insert a s)) =
            Equiv.swap (evenIdx a) (oddIdx a) * flipPerm (fun k => decide (k ∈ s)) := by
          ext i
          let k : Fin m := ⟨i.val / 2, by omega⟩
          by_cases he : i.val % 2 = 0
          · have hi : i = evenIdx k := Fin.ext (by simp [evenIdx, k]; omega)
            rw [hi, Equiv.Perm.mul_apply, flipPerm_evenIdx, flipPerm_evenIdx]
            by_cases hka : k = a
            · subst hka; simp [ha]
            · have hne1 : evenIdx k ≠ evenIdx a := fun h => hka (evenIdx_inj h)
              have hne2 : oddIdx k ≠ oddIdx a := fun h => hka (oddIdx_inj h)
              by_cases hks : k ∈ s
              · simp [hka, hks, Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a k).symm hne2]
              · simp [hka, hks, Equiv.swap_apply_of_ne_of_ne hne1 (evenIdx_ne_oddIdx k a)]
          · have hi : i = oddIdx k := Fin.ext (by simp [oddIdx, k]; omega)
            rw [hi, Equiv.Perm.mul_apply, flipPerm_oddIdx, flipPerm_oddIdx]
            by_cases hka : k = a
            · subst hka; simp [ha]
            · have hne1 : evenIdx k ≠ evenIdx a := fun h => hka (evenIdx_inj h)
              have hne2 : oddIdx k ≠ oddIdx a := fun h => hka (oddIdx_inj h)
              by_cases hks : k ∈ s
              · simp [hka, hks, Equiv.swap_apply_of_ne_of_ne hne1 (evenIdx_ne_oddIdx k a)]
              · simp [hka, hks, Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a k).symm hne2]
        rw [hmul, map_mul, ih, Finset.prod_insert ha,
          Equiv.Perm.sign_swap (evenIdx_ne_oddIdx a a)]
  have heq : flips = fun k => decide (k ∈ Finset.univ.filter fun k => flips k = true) := by
    funext k; simp
  conv_lhs => rw [heq]
  rw [hprod, Finset.prod_filter]

/-- If two permutations induce the same perfect matching (`invOfPerm π₁ = invOfPerm π₂`),
their signed matching terms for any skew-symmetric matrix `A` are identical. -/
theorem matchTerm_eq_of_invOfPerm_eq {K : Type*} [CommRing K] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : IsSkewSym A)
    {π₁ π₂ : Equiv.Perm (Fin (2 * m))} (hinv : invOfPerm π₁ = invOfPerm π₂) :
    matchTerm A π₁ = matchTerm A π₂ := by
  let τ : Equiv.Perm (Fin (2 * m)) := π₁⁻¹ * π₂
  have hcomm : τ * pairSwap m = pairSwap m * τ := by
    have h1 : π₁ * pairSwap m * π₁⁻¹ = π₂ * pairSwap m * π₂⁻¹ := hinv
    have h2 : π₂ * pairSwap m = (π₁ * pairSwap m * π₁⁻¹) * π₂ := by rw [h1]; group
    change π₁⁻¹ * π₂ * pairSwap m = pairSwap m * (π₁⁻¹ * π₂)
    calc π₁⁻¹ * π₂ * pairSwap m = π₁⁻¹ * (π₂ * pairSwap m) := by group
      _ = π₁⁻¹ * ((π₁ * pairSwap m * π₁⁻¹) * π₂) := by rw [h2]
      _ = pairSwap m * (π₁⁻¹ * π₂) := by group
  let fFun (k : Fin m) : Fin m := ⟨(τ (evenIdx k)).val / 2, by omega⟩
  have hf_inj : Function.Injective fFun := by
    intro k₁ k₂ heq
    have hdiv : (τ (evenIdx k₁)).val / 2 = (τ (evenIdx k₂)).val / 2 := congrArg Fin.val heq
    have hcases : τ (evenIdx k₁) = τ (evenIdx k₂) ∨
        τ (evenIdx k₁) = pairSwap m (τ (evenIdx k₂)) := by
      by_cases hp : (τ (evenIdx k₂)).val % 2 = 0
      · by_cases h1 : (τ (evenIdx k₁)).val % 2 = 0
        · left; ext; omega
        · right; ext; simp [pairSwap, hp]; omega
      · by_cases h1 : (τ (evenIdx k₁)).val % 2 = 0
        · right; ext; simp [pairSwap, hp]; omega
        · left; ext; omega
    rcases hcases with h | h
    · exact evenIdx_inj (τ.injective h)
    · have h' : τ (evenIdx k₁) = τ (oddIdx k₂) := by
        rw [h]; have hc := congrArg (fun p => p (evenIdx k₂)) hcomm
        simp only [Equiv.Perm.mul_apply, pairSwap_evenIdx] at hc; exact hc.symm
      exact absurd (τ.injective h') (evenIdx_ne_oddIdx k₁ k₂)
  let f : Equiv.Perm (Fin m) :=
    Equiv.ofBijective fFun ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  let flips : Fin m → Bool := fun k => decide ((τ (evenIdx k)).val % 2 = 1)
  have hτ_eq : τ = blockPerm f * flipPerm flips := by
    apply Equiv.ext; intro i
    let k : Fin m := ⟨i.val / 2, by omega⟩
    have hf_val : (f k).val = (τ (evenIdx k)).val / 2 := rfl
    by_cases he : i.val % 2 = 0
    · have hi : i = evenIdx k := Fin.ext (by simp [evenIdx, k]; omega)
      rw [hi]
      conv_rhs => rw [Equiv.Perm.mul_apply, flipPerm_evenIdx]
      by_cases hfl : flips k = true
      · have hrem : (τ (evenIdx k)).val % 2 = 1 := by simpa [flips] using hfl
        rw [ite_eq_left hfl, blockPerm_oddIdx]
        ext; simp only [oddIdx, Fin.val_mk, hf_val]; omega
      · have hrem : (τ (evenIdx k)).val % 2 = 0 := by
          have : ¬ ((τ (evenIdx k)).val % 2 = 1) := by simpa [flips] using hfl
          omega
        rw [ite_eq_right hfl, blockPerm_evenIdx]
        ext
        change (τ (evenIdx k)).val = 2 * (f k).val
        rw [hf_val]; omega
    · have hi : i = oddIdx k := Fin.ext (by simp [oddIdx, k]; omega)
      have hodd : τ (oddIdx k) = pairSwap m (τ (evenIdx k)) := by
        have hc := congrArg (fun p => p (evenIdx k)) hcomm
        simp only [Equiv.Perm.mul_apply, pairSwap_evenIdx] at hc; exact hc
      rw [hi, hodd]
      conv_rhs => rw [Equiv.Perm.mul_apply, flipPerm_oddIdx]
      by_cases hfl : flips k = true
      · have hrem : (τ (evenIdx k)).val % 2 = 1 := by simpa [flips] using hfl
        have hrem0 : ¬ ((τ (evenIdx k)).val % 2 = 0) := by omega
        rw [ite_eq_left hfl, blockPerm_evenIdx]
        ext
        change (pairSwap m (τ (evenIdx k))).val = 2 * (f k).val
        rw [hf_val]; simp only [pairSwap, Equiv.coe_fn_mk, hrem0, ↓reduceDIte]; omega
      · have hrem : (τ (evenIdx k)).val % 2 = 0 := by
          have : ¬ ((τ (evenIdx k)).val % 2 = 1) := by simpa [flips] using hfl
          omega
        rw [ite_eq_right hfl, blockPerm_oddIdx]
        ext
        change (pairSwap m (τ (evenIdx k))).val = 2 * (f k).val + 1
        rw [hf_val]; simp only [pairSwap, Equiv.coe_fn_mk, hrem, ↓reduceDIte]; omega
  have hπ2 : π₂ = π₁ * τ := by simp [τ]
  have hsign : Equiv.Perm.sign π₂ =
      Equiv.Perm.sign π₁ * ∏ k : Fin m, if flips k then (-1 : ℤˣ) else 1 := by
    rw [hπ2, map_mul, hτ_eq, map_mul, sign_blockPerm, one_mul, sign_flipPerm]
  have hτ_ev_odd : ∀ k : Fin m,
      A (π₂ (evenIdx k)) (π₂ (oddIdx k)) =
        (if flips k then (-1 : K) else 1) * A (π₁ (evenIdx (f k))) (π₁ (oddIdx (f k))) := by
    intro k
    rw [hπ2, hτ_eq]
    simp only [Equiv.Perm.mul_apply, flipPerm_evenIdx, flipPerm_oddIdx]
    cases hfl : flips k
    · simp [blockPerm_evenIdx, blockPerm_oddIdx]
    · simp only [↓reduceIte, blockPerm_evenIdx, blockPerm_oddIdx, neg_one_mul]
      exact hA.2 _ _
  unfold matchTerm
  rw [hsign, Units.val_mul, Int.cast_mul]
  simp_rw [hτ_ev_odd, Finset.prod_mul_distrib]
  have hreidx : (∏ k : Fin m, A (π₁ (evenIdx (f k))) (π₁ (oddIdx (f k)))) =
      ∏ k : Fin m, A (π₁ (evenIdx k)) (π₁ (oddIdx k)) :=
    Equiv.prod_comp f (fun k => A (π₁ (evenIdx k)) (π₁ (oddIdx k)))
  rw [hreidx]
  have hsign_prod : ((↑(∏ k : Fin m, if flips k then (-1 : ℤˣ) else 1) : ℤ) : K) *
      (∏ k : Fin m, if flips k then (-1 : K) else 1) = 1 := by
    have hcoe : (↑(∏ k : Fin m, if flips k then (-1 : ℤˣ) else 1) : ℤ) =
        ∏ k : Fin m, ((if flips k then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) :=
      map_prod (Units.coeHom ℤ) _ _
    rw [hcoe, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    cases flips k <;> simp
  calc ((Equiv.Perm.sign π₁ : ℤ) : K) * ∏ k : Fin m, A (π₁ (evenIdx k)) (π₁ (oddIdx k))
      = ((Equiv.Perm.sign π₁ : ℤ) : K) * 1 *
          ∏ k : Fin m, A (π₁ (evenIdx k)) (π₁ (oddIdx k)) := by ring
    _ = ((Equiv.Perm.sign π₁ : ℤ) : K) *
          (((↑(∏ k : Fin m, if flips k then (-1 : ℤˣ) else 1) : ℤ) : K) *
            (∏ k : Fin m, if flips k then (-1 : K) else 1)) *
          ∏ k : Fin m, A (π₁ (evenIdx k)) (π₁ (oddIdx k)) := by rw [hsign_prod]
    _ = _ := by ring

/-! ### Recursive Bijection Between `CanonMatch m` and `FPFInv m` -/

private def shift2Perm {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) where
  toFun i := if h : i.val < 2 then i else ⟨(π ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  invFun i := if h : i.val < 2 then i else ⟨(π.symm ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  left_inv i := by
    ext; by_cases h : i.val < 2
    · simp [h]
    · have h2 : ¬ ((π ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      simp only [h, h2, ↓reduceDIte]
      have hfin : (⟨(π ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * m)) =
          π ⟨i.val - 2, by omega⟩ := Fin.ext (by simp)
      rw [hfin, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv i := by
    ext; by_cases h : i.val < 2
    · simp [h]
    · have h2 : ¬ ((π.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      simp only [h, h2, ↓reduceDIte]
      have hfin : (⟨(π.symm ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * m)) =
          π.symm ⟨i.val - 2, by omega⟩ := Fin.ext (by simp)
      rw [hfin, Equiv.apply_symm_apply]; dsimp only; omega

private theorem shift2Perm_lt {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (i : Fin (2 * (m + 1))) (hi : i.val < 2) : shift2Perm π i = i := by
  simp [shift2Perm, hi]

private theorem shift2Perm_add_two {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    shift2Perm π ⟨i.val + 2, by omega⟩ = ⟨(π i).val + 2, by omega⟩ := by
  apply Fin.ext
  have h : ¬ (i.val + 2 < 2) := by omega
  simp only [shift2Perm, Equiv.coe_fn_mk, h, ↓reduceDIte]
  have hfin : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp)
  rw [hfin]

private theorem sign_shift2Perm {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm.sign (shift2Perm π) = Equiv.Perm.sign π := by
  have h1 : shift2Perm (1 : Equiv.Perm (Fin (2 * m))) = 1 := by
    apply Equiv.ext; intro i
    by_cases h : i.val < 2
    · exact shift2Perm_lt 1 i h
    · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
      have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hi, shift2Perm_add_two]; ext; simp [j]
  have hmul : ∀ a b : Equiv.Perm (Fin (2 * m)),
      shift2Perm (a * b) = shift2Perm a * shift2Perm b := by
    intro a b; apply Equiv.ext; intro i
    by_cases h : i.val < 2
    · rw [Equiv.Perm.mul_apply, shift2Perm_lt b i h, shift2Perm_lt a i h, shift2Perm_lt _ i h]
    · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
      have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hi, Equiv.Perm.mul_apply, shift2Perm_add_two, shift2Perm_add_two, shift2Perm_add_two]; rfl
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [h1, map_one, map_one]
  | swap_mul g a b hab ih =>
      rw [hmul, map_mul, map_mul, ih]; congr 1
      let a' : Fin (2 * (m + 1)) := ⟨a.val + 2, by omega⟩
      let b' : Fin (2 * (m + 1)) := ⟨b.val + 2, by omega⟩
      have hsw : shift2Perm (Equiv.swap a b) = Equiv.swap a' b' := by
        apply Equiv.ext; intro i
        by_cases h : i.val < 2
        · have ha : i ≠ a' := fun heq => by have := congrArg Fin.val heq; simp [a'] at this; omega
          have hb : i ≠ b' := fun heq => by have := congrArg Fin.val heq; simp [b'] at this; omega
          rw [shift2Perm_lt _ i h, Equiv.swap_apply_of_ne_of_ne ha hb]
        · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
          have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hi, shift2Perm_add_two]
          by_cases hja : j = a
          · subst hja; simp [a', b']
          · by_cases hjb : j = b
            · subst hjb; simp [a', b']
            · have ha : (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ a' := fun heq =>
                hja (Fin.ext (by have := congrArg Fin.val heq; simp [a'] at this; omega))
              have hb : (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ b' := fun heq =>
                hjb (Fin.ext (by have := congrArg Fin.val heq; simp [b'] at this; omega))
              apply Fin.ext
              rw [Equiv.swap_apply_of_ne_of_ne ha hb]
              dsimp only; rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      rw [hsw, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap (fun h => hab (Fin.ext (by
          have := congrArg Fin.val h; simp [a', b'] at this; omega)))]

private def cycleShift {m : ℕ} (p : Fin (2 * m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) where
  toFun i :=
    if h0 : i.val = 0 then 0
    else if h1 : i.val = 1 then p.succ
    else skipPair p ⟨i.val - 2, by omega⟩
  invFun j :=
    if h0 : j.val = 0 then 0
    else if hp : j.val = p.val + 1 then ⟨1, by omega⟩
    else if hlt : j.val < p.val + 1 then ⟨j.val + 1, by omega⟩
    else j
  left_inv i := by
    ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
      · simp only [h0, h1, ↓reduceDIte]
        have hsp := skipPair_val p ⟨i.val - 2, by omega⟩
        dsimp only at hsp
        have hne0 : (skipPair p ⟨i.val - 2, by omega⟩).val ≠ 0 := by
          rw [hsp]; split_ifs <;> omega
        have hnep : (skipPair p ⟨i.val - 2, by omega⟩).val ≠ p.val + 1 := by
          rw [hsp]; split_ifs <;> omega
        simp only [hne0, hnep, ↓reduceDIte]
        by_cases hlt : (skipPair p ⟨i.val - 2, by omega⟩).val < p.val + 1
        · rw [dite_eq_left hlt]; dsimp only; rw [hsp] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
        · rw [dite_eq_right hlt]; rw [hsp] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
  right_inv j := by
    ext
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases hp : j.val = p.val + 1
      · simp [hp, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
      · by_cases hlt : j.val < p.val + 1
        · simp only [h0, hp, hlt, ↓reduceDIte]
          have hne0 : j.val + 1 ≠ 0 := by omega
          have hne1 : j.val + 1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte, skipPair_val]
          split_ifs <;> omega
        · simp only [h0, hp, hlt, ↓reduceDIte]
          have hne1 : j.val ≠ 1 := by omega
          simp only [hne1, ↓reduceDIte, skipPair_val]
          split_ifs <;> omega

private theorem cycleShift_zero {m : ℕ} (p : Fin (2 * m + 1)) : cycleShift p 0 = 0 := by
  simp [cycleShift]

private theorem cycleShift_one {m : ℕ} (p : Fin (2 * m + 1)) :
    cycleShift p ⟨1, by omega⟩ = p.succ := by
  simp [cycleShift, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]

private theorem cycleShift_add_two {m : ℕ} (p : Fin (2 * m + 1)) (i : Fin (2 * m)) :
    cycleShift p ⟨i.val + 2, by omega⟩ = skipPair p i := by
  have h0 : i.val + 2 ≠ 0 := by omega
  have h1 : i.val + 2 ≠ 1 := by omega
  simp only [cycleShift, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
  exact congrArg (skipPair p) (Fin.ext (by simp))

private theorem sign_cycleShift {m : ℕ} (p : Fin (2 * m + 1)) :
    Equiv.Perm.sign (cycleShift p) = (-1 : ℤˣ) ^ p.val := by
  suffices h : ∀ (k : ℕ) (hk : k < 2 * m + 1),
      Equiv.Perm.sign (cycleShift ⟨k, hk⟩) = (-1 : ℤˣ) ^ k from h p.val p.isLt
  intro k
  induction k with
  | zero =>
      intro hk
      have h1 : cycleShift (⟨0, hk⟩ : Fin (2 * m + 1)) = 1 := by
        apply Equiv.ext; intro i
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0; rw [hi, cycleShift_zero]; rfl
        · by_cases hi1 : i.val = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi, cycleShift_one]; ext; simp
          · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
            have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [hi, cycleShift_add_two]; ext; simp [skipPair_val, j]
      rw [h1, map_one, pow_zero]
  | succ k ih =>
      intro hk
      have hk' : k < 2 * m + 1 := by omega
      let a : Fin (2 * (m + 1)) := ⟨k + 1, by omega⟩
      let b : Fin (2 * (m + 1)) := ⟨k + 2, by omega⟩
      have hstep : cycleShift ⟨k + 1, hk⟩ = Equiv.swap a b * cycleShift ⟨k, hk'⟩ := by
        apply Equiv.ext; intro i
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0
          rw [hi, Equiv.Perm.mul_apply, cycleShift_zero, cycleShift_zero]
          have ha : (0 : Fin (2 * (m + 1))) ≠ a := fun h => by
            have := congrArg Fin.val h; simp [a] at this
          have hb : (0 : Fin (2 * (m + 1))) ≠ b := fun h => by
            have := congrArg Fin.val h; simp [b] at this
          rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        · by_cases h1 : i.val = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi, Equiv.Perm.mul_apply, cycleShift_one, cycleShift_one]
            have ha : (⟨k, hk'⟩ : Fin (2 * m + 1)).succ = a := Fin.ext (by simp [a])
            have hb : (⟨k + 1, hk⟩ : Fin (2 * m + 1)).succ = b := Fin.ext (by simp [b])
            rw [ha, hb, Equiv.swap_apply_left]
          · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
            have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [hi, Equiv.Perm.mul_apply, cycleShift_add_two, cycleShift_add_two]
            by_cases hlt : j.val < k
            · have hne1 : skipPair ⟨k, hk'⟩ j ≠ a := fun h => by
                have := congrArg Fin.val h; rw [skipPair_val] at this; simp [a, hlt] at this; omega
              have hne2 : skipPair ⟨k, hk'⟩ j ≠ b := fun h => by
                have := congrArg Fin.val h; rw [skipPair_val] at this; simp [b, hlt] at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              ext; rw [skipPair_val, skipPair_val]; simp [hlt, show j.val < k + 1 by omega]
            · by_cases heq : j.val = k
              · have hsp : skipPair ⟨k, hk'⟩ j = b := by
                  ext; rw [skipPair_val]; simp [b, heq]
                rw [hsp, Equiv.swap_apply_right]
                ext; rw [skipPair_val]; simp [a, heq]
              · have hne1 : skipPair ⟨k, hk'⟩ j ≠ a := fun h => by
                  have := congrArg Fin.val h; rw [skipPair_val] at this
                  simp [a, hlt] at this; omega
                have hne2 : skipPair ⟨k, hk'⟩ j ≠ b := fun h => by
                  have := congrArg Fin.val h; rw [skipPair_val] at this
                  simp [b, hlt] at this; omega
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                ext; rw [skipPair_val, skipPair_val]
                have hgt : ¬ (j.val < k + 1) := by omega
                simp [hlt, hgt]
      rw [hstep, map_mul, ih hk',
        Equiv.Perm.sign_swap (fun h => by have := congrArg Fin.val h; simp [a, b] at this),
        pow_succ']

private theorem embedPerm_even0 {m : ℕ} (p : Fin (2 * m + 1)) (π : Equiv.Perm (Fin (2 * m))) :
    (cycleShift p * shift2Perm π) (evenIdx (0 : Fin (m + 1))) = 0 := by
  have he : evenIdx (0 : Fin (m + 1)) = 0 := Fin.ext (by simp [evenIdx])
  rw [he, Equiv.Perm.mul_apply, shift2Perm_lt _ _ (by simp), cycleShift_zero]

private theorem embedPerm_odd0 {m : ℕ} (p : Fin (2 * m + 1)) (π : Equiv.Perm (Fin (2 * m))) :
    (cycleShift p * shift2Perm π) (oddIdx (0 : Fin (m + 1))) = p.succ := by
  have ho : oddIdx (0 : Fin (m + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [oddIdx, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)])
  rw [ho, Equiv.Perm.mul_apply, shift2Perm_lt _ _ (by simp), cycleShift_one]

private theorem embedPerm_add_two {m : ℕ} (p : Fin (2 * m + 1)) (π : Equiv.Perm (Fin (2 * m)))
    (i : Fin (2 * m)) :
    (cycleShift p * shift2Perm π) ⟨i.val + 2, by omega⟩ = skipPair p (π i) := by
  rw [Equiv.Perm.mul_apply, shift2Perm_add_two, cycleShift_add_two]

private theorem embedPerm_evenSucc {m : ℕ} (p : Fin (2 * m + 1)) (π : Equiv.Perm (Fin (2 * m)))
    (k : Fin m) :
    (cycleShift p * shift2Perm π) (evenIdx k.succ) = skipPair p (π (evenIdx k)) := by
  have h : evenIdx k.succ = ⟨(evenIdx k).val + 2, by omega⟩ := by
    ext; simp [evenIdx, Fin.val_succ]; omega
  rw [h, embedPerm_add_two]

private theorem embedPerm_oddSucc {m : ℕ} (p : Fin (2 * m + 1)) (π : Equiv.Perm (Fin (2 * m)))
    (k : Fin m) :
    (cycleShift p * shift2Perm π) (oddIdx k.succ) = skipPair p (π (oddIdx k)) := by
  have h : oddIdx k.succ = ⟨(oddIdx k).val + 2, by omega⟩ := by
    ext; simp [oddIdx, Fin.val_succ]; omega
  rw [h, embedPerm_add_two]

private def embedMatch {m : ℕ} (p : Fin (2 * m + 1)) (π : CanonMatch m) : CanonMatch (m + 1) :=
  ⟨cycleShift p * shift2Perm π.val, by
    constructor
    · intro k
      refine Fin.cases ?_ (fun k' => ?_) k
      · rw [embedPerm_even0, embedPerm_odd0]; exact Fin.succ_pos p
      · rw [embedPerm_evenSucc, embedPerm_oddSucc]; exact skipPair_strictMono p (π.property.1 k')
    · intro k₁ k₂
      refine Fin.cases ?_ (fun k₁' => ?_) k₁
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun k₂' _ => ?_) k₂
        rw [embedPerm_even0, embedPerm_evenSucc]
        exact Fin.pos_iff_ne_zero.mpr (skipPair_ne_zero p _)
      · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun k₂' hlt => ?_) k₂
        rw [embedPerm_evenSucc, embedPerm_evenSucc]
        exact skipPair_strictMono p (π.property.2 k₁' k₂' (Fin.succ_lt_succ_iff.mp hlt))⟩

private theorem canonMatch_zero_eq_zero {m : ℕ} (c : CanonMatch (m + 1)) :
    c.val (evenIdx (0 : Fin (m + 1))) = 0 := by
  by_contra hne
  let i := c.val.symm 0
  have hi : c.val i = 0 := c.val.apply_symm_apply 0
  let k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
  by_cases he : i.val % 2 = 0
  · have hik : i = evenIdx k := Fin.ext (by simp [evenIdx, k]; omega)
    rw [hik] at hi
    by_cases hk0 : k = 0
    · rw [hk0] at hi; exact hne hi
    · have := c.property.2 0 k (Fin.pos_iff_ne_zero.mpr hk0)
      rw [hi] at this; exact absurd this (Fin.not_lt_zero _)
  · have hik : i = oddIdx k := Fin.ext (by simp [oddIdx, k]; omega)
    rw [hik] at hi
    have := c.property.1 k
    rw [hi] at this; exact absurd this (Fin.not_lt_zero _)

private noncomputable def canonMatchSuccEquiv (m : ℕ) :
    (Fin (2 * m + 1) × CanonMatch m) ≃ CanonMatch (m + 1) :=
  Equiv.ofBijective (fun q => embedMatch q.1 q.2) ⟨by
    rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ heq
    have hval := congrArg Subtype.val heq
    have hp : p₁.succ = p₂.succ := by
      have h := congrArg (fun π => π (oddIdx (0 : Fin (m + 1)))) hval
      simpa [embedMatch, embedPerm_odd0] using h
    have hp' : p₁ = p₂ := Fin.succ_injective _ hp
    subst hp'
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun i => ?_))
    have h := congrArg (fun π => π ⟨i.val + 2, by omega⟩) hval
    change (cycleShift p₁ * shift2Perm c₁.val) ⟨i.val + 2, by omega⟩ =
      (cycleShift p₁ * shift2Perm c₂.val) ⟨i.val + 2, by omega⟩ at h
    rw [embedPerm_add_two, embedPerm_add_two] at h
    exact skipPair_injective p₁ h,
  by
    intro c
    have h0 := canonMatch_zero_eq_zero c
    have h1pos : c.val (oddIdx 0) ≠ 0 := by
      have := c.property.1 0; rw [h0] at this; exact Fin.ne_of_gt this
    obtain ⟨p, hp⟩ := Fin.exists_succ_eq.mpr h1pos
    have hrange : ∀ i : Fin (2 * m),
        ∃ y : Fin (2 * m), skipPair p y = c.val ⟨i.val + 2, by omega⟩ := fun i => by
      refine exists_skipPair_of_ne p _ ?_ ?_
      · intro h; have := c.val.injective (h.trans h0.symm)
        have := congrArg Fin.val this; simp [evenIdx] at this
      · intro h; have := c.val.injective (h.trans hp)
        have := congrArg Fin.val this
        simp [oddIdx, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)] at this
    let gFun (i : Fin (2 * m)) : Fin (2 * m) := (hrange i).choose
    have hgSpec (i : Fin (2 * m)) : skipPair p (gFun i) = c.val ⟨i.val + 2, by omega⟩ :=
      (hrange i).choose_spec
    have hgInj : Function.Injective gFun := fun i j hij => by
      have h := congrArg (skipPair p) hij
      rw [hgSpec, hgSpec] at h
      have := c.val.injective h
      exact Fin.ext (by have := congrArg Fin.val this; simpa using this)
    let g : Equiv.Perm (Fin (2 * m)) :=
      Equiv.ofBijective gFun ⟨hgInj, Finite.injective_iff_surjective.mp hgInj⟩
    have hg_eq : ∀ i, g i = gFun i := fun _ => rfl
    have hgCanon : IsCanonMatch g := by
      constructor
      · intro k
        have hlt := c.property.1 k.succ
        have he : skipPair p (g (evenIdx k)) = c.val (evenIdx k.succ) := by
          rw [hg_eq, hgSpec]
          exact congrArg c.val (Fin.ext (by simp [evenIdx, Fin.val_succ]; omega))
        have ho : skipPair p (g (oddIdx k)) = c.val (oddIdx k.succ) := by
          rw [hg_eq, hgSpec]
          exact congrArg c.val (Fin.ext (by simp [oddIdx, Fin.val_succ]; omega))
        exact (skipPair_strictMono p).lt_iff_lt.mp (by rw [he, ho]; exact hlt)
      · intro k₁ k₂ hlt
        have hlt' := c.property.2 k₁.succ k₂.succ (Fin.succ_lt_succ_iff.mpr hlt)
        have h1 : skipPair p (g (evenIdx k₁)) = c.val (evenIdx k₁.succ) := by
          rw [hg_eq, hgSpec]
          exact congrArg c.val (Fin.ext (by simp [evenIdx, Fin.val_succ]; omega))
        have h2 : skipPair p (g (evenIdx k₂)) = c.val (evenIdx k₂.succ) := by
          rw [hg_eq, hgSpec]
          exact congrArg c.val (Fin.ext (by simp [evenIdx, Fin.val_succ]; omega))
        exact (skipPair_strictMono p).lt_iff_lt.mp (by rw [h1, h2]; exact hlt')
    refine ⟨(p, ⟨g, hgCanon⟩), Subtype.ext (Equiv.ext fun i => ?_)⟩
    change (cycleShift p * shift2Perm g) i = c.val i
    by_cases hi0 : i.val = 0
    · have hi : i = evenIdx (0 : Fin (m + 1)) := Fin.ext (by simp [evenIdx, hi0])
      rw [hi, embedPerm_even0, h0]
    · by_cases hi1 : i.val = 1
      · have hi : i = oddIdx (0 : Fin (m + 1)) :=
          Fin.ext (by simp [oddIdx, hi1, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)])
        rw [hi, embedPerm_odd0, hp]
      · let j : Fin (2 * m) := ⟨i.val - 2, by omega⟩
        have hi : i = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
        rw [hi, embedPerm_add_two, hg_eq, hgSpec]⟩

/-- Equivalence between the recursive Laplace Pfaffian and the sum over canonical perfect
matchings (`CanonMatch m`). -/
theorem pfaffian_eq_sum_canonMatch {K : Type*} [CommRing K] :
    ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K),
      pfaffian A = ∑ c : CanonMatch m, matchTerm A c.val
  | 0, A => by
      have huniq : ∀ c : CanonMatch 0, c = ⟨1, by constructor <;> intro k <;> exact k.elim0⟩ :=
        fun c => Subtype.ext (Equiv.ext fun i => i.elim0)
      have hcard : Finset.univ = ({⟨1, by constructor <;> intro k <;> exact k.elim0⟩} :
          Finset (CanonMatch 0)) := by
        ext c; simp [huniq c]
      rw [pfaffian_zero, hcard, Finset.sum_singleton]
      simp [matchTerm]
  | m + 1, A => by
      rw [pfaffian_succ, ← Equiv.sum_comp (canonMatchSuccEquiv m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pfaffian_eq_sum_canonMatch (A.submatrix (skipPair p) (skipPair p)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ((-1 : K) ^ p.val) * A 0 p.succ *
          matchTerm (A.submatrix (skipPair p) (skipPair p)) c.val =
        matchTerm A (embedMatch p c).val
      unfold matchTerm
      have hsign : ((Equiv.Perm.sign (embedMatch p c).val : ℤ) : K) =
          ((-1 : K) ^ p.val) * ((Equiv.Perm.sign c.val : ℤ) : K) := by
        simp only [embedMatch, map_mul, sign_cycleShift, sign_shift2Perm, Units.val_mul,
          Int.cast_mul, Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one]
      have hprod : (∏ k : Fin (m + 1), A ((embedMatch p c).val (evenIdx k))
          ((embedMatch p c).val (oddIdx k))) =
          A 0 p.succ * ∏ k : Fin m,
            (A.submatrix (skipPair p) (skipPair p)) (c.val (evenIdx k)) (c.val (oddIdx k)) := by
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · change A ((cycleShift p * shift2Perm c.val) (evenIdx 0))
            ((cycleShift p * shift2Perm c.val) (oddIdx 0)) = A 0 p.succ
          rw [embedPerm_even0, embedPerm_odd0]
        · refine Finset.prod_congr rfl fun k _ => ?_
          change A ((cycleShift p * shift2Perm c.val) (evenIdx k.succ))
            ((cycleShift p * shift2Perm c.val) (oddIdx k.succ)) = _
          rw [embedPerm_evenSucc, embedPerm_oddSucc]; rfl
      rw [hsign, hprod]; ring

/-- Fixed-point-free involutions on `Fin (2 * m)`. -/
abbrev FPFInv (m : ℕ) : Type :=
  {ι : Equiv.Perm (Fin (2 * m)) // ι * ι = 1 ∧ ∀ x, ι x ≠ x}

theorem invOfPerm_isFPF {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    invOfPerm π * invOfPerm π = 1 ∧ ∀ x, invOfPerm π x ≠ x := by
  refine ⟨by simp only [invOfPerm]; calc
      π * pairSwap m * π⁻¹ * (π * pairSwap m * π⁻¹)
        = π * (pairSwap m * pairSwap m) * π⁻¹ := by group
      _ = 1 := by rw [pairSwap_sq, mul_one, mul_inv_cancel],
    fun x h => pairSwap_ne_self (π⁻¹ x) (π.injective (by
      simpa [invOfPerm, Equiv.Perm.mul_apply] using h))⟩

private theorem invOfPerm_embedMatch_zero {m : ℕ} (p : Fin (2 * m + 1)) (d : CanonMatch m) :
    invOfPerm (embedMatch p d).val 0 = p.succ := by
  have he : (embedMatch p d).val (evenIdx (0 : Fin (m + 1))) = 0 := embedPerm_even0 p d.val
  have ho : (embedMatch p d).val (oddIdx (0 : Fin (m + 1))) = p.succ := embedPerm_odd0 p d.val
  have h1 : (embedMatch p d).val⁻¹ 0 = evenIdx (0 : Fin (m + 1)) := by
    apply (embedMatch p d).val.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, he]
  simp only [invOfPerm, Equiv.Perm.mul_apply, h1, pairSwap_evenIdx, ho]

private theorem invOfPerm_embedMatch_skipPair {m : ℕ} (p : Fin (2 * m + 1)) (d : CanonMatch m)
    (y : Fin (2 * m)) :
    invOfPerm (embedMatch p d).val (skipPair p y) = skipPair p (invOfPerm d.val y) := by
  let z := d.val⁻¹ y
  have hz : d.val z = y := d.val.apply_symm_apply y
  have h1 : (embedMatch p d).val ⟨z.val + 2, by omega⟩ = skipPair p y := by
    change (cycleShift p * shift2Perm d.val) ⟨z.val + 2, by omega⟩ = skipPair p y
    rw [embedPerm_add_two, hz]
  have hps : pairSwap (m + 1) ⟨z.val + 2, by omega⟩ = ⟨(pairSwap m z).val + 2, by omega⟩ := by
    ext; by_cases hp : z.val % 2 = 0
    · have hp2 : (z.val + 2) % 2 = 0 := by omega
      simp [pairSwap, hp, hp2]
    · simp [pairSwap, hp]; omega
  have hinv : (embedMatch p d).val⁻¹ (skipPair p y) = ⟨z.val + 2, by omega⟩ := by
    apply (embedMatch p d).val.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, h1]
  simp only [invOfPerm, Equiv.Perm.mul_apply, hinv, hps]
  change (cycleShift p * shift2Perm d.val) ⟨(pairSwap m z).val + 2, by omega⟩ = _
  rw [embedPerm_add_two]

theorem canonMatch_fpf_bijective :
    ∀ m : ℕ, Function.Bijective (fun c : CanonMatch m =>
      (⟨invOfPerm c.val, invOfPerm_isFPF c.val⟩ : FPFInv m))
  | 0 => ⟨fun a b _ => Subtype.ext (Equiv.ext fun i => i.elim0),
      fun ι => ⟨⟨1, by constructor <;> intro k <;> exact k.elim0⟩,
        Subtype.ext (Equiv.ext fun i => i.elim0)⟩⟩
  | m + 1 => by
      have ih := canonMatch_fpf_bijective m
      constructor
      · intro c₁ c₂ hinv
        have hinv' : invOfPerm c₁.val = invOfPerm c₂.val := congrArg Subtype.val hinv
        obtain ⟨⟨p₁, d₁⟩, rfl⟩ := (canonMatchSuccEquiv m).surjective c₁
        obtain ⟨⟨p₂, d₂⟩, rfl⟩ := (canonMatchSuccEquiv m).surjective c₂
        have hp : p₁ = p₂ := Fin.succ_injective _ (by
          rw [← invOfPerm_embedMatch_zero p₁ d₁, ← invOfPerm_embedMatch_zero p₂ d₂]
          exact congrArg (fun q => q 0) hinv')
        subst hp
        congr 1
        refine Prod.ext rfl (ih.1 (Subtype.ext (Equiv.ext fun x => ?_)))
        exact skipPair_injective p₁ (by
          rw [← invOfPerm_embedMatch_skipPair p₁ d₁ x, ← invOfPerm_embedMatch_skipPair p₁ d₂ x]
          exact congrArg (fun q => q (skipPair p₁ x)) hinv')
      · intro ι
        have h0ne : ι.val 0 ≠ 0 := ι.property.2 0
        obtain ⟨p, hp⟩ := Fin.exists_succ_eq.mpr h0ne
        have hp0 : ι.val p.succ = 0 := by
          have := congrArg (fun q => q 0) ι.property.1
          simpa [Equiv.Perm.mul_apply, hp] using this
        have hrest : ∀ x : Fin (2 * m),
            ∃ y : Fin (2 * m), skipPair p y = ι.val (skipPair p x) := fun x => by
          refine exists_skipPair_of_ne p _ ?_ ?_
          · intro h; exact skipPair_ne_succ p x (ι.val.injective (h.trans hp0.symm))
          · intro h; exact skipPair_ne_zero p x (ι.val.injective (h.trans hp))
        let fFun (x : Fin (2 * m)) : Fin (2 * m) := (hrest x).choose
        have hfSpec (x : Fin (2 * m)) : skipPair p (fFun x) = ι.val (skipPair p x) :=
          (hrest x).choose_spec
        have hfSq : ∀ x, fFun (fFun x) = x := fun x => by
          apply skipPair_injective p
          rw [hfSpec, hfSpec]
          have := congrArg (fun q => q (skipPair p x)) ι.property.1
          simpa using this
        let ι' : Equiv.Perm (Fin (2 * m)) := ⟨fFun, fFun, hfSq, hfSq⟩
        have hι'_fpf : ι' * ι' = 1 ∧ ∀ x, ι' x ≠ x :=
          ⟨Equiv.ext hfSq, fun x hx => ι.property.2 (skipPair p x) (by
            rw [← hfSpec]; exact congrArg (skipPair p) hx)⟩
        obtain ⟨d, hd⟩ := ih.2 ⟨ι', hι'_fpf⟩
        refine ⟨embedMatch p d, Subtype.ext (Equiv.ext fun x => ?_)⟩
        by_cases hx0 : x = 0
        · subst hx0; exact (invOfPerm_embedMatch_zero p d).trans hp
        · by_cases hxp : x = p.succ
          · subst hxp
            have hsq := congrArg (fun q => q 0) (invOfPerm_isFPF (embedMatch p d).val).1
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
              invOfPerm_embedMatch_zero p d] at hsq
            exact hsq.trans hp0.symm
          · obtain ⟨k, rfl⟩ := exists_skipPair_of_ne p x hx0 hxp
            have hd' : invOfPerm d.val = ι' := congrArg Subtype.val hd
            rw [invOfPerm_embedMatch_skipPair p d k, hd']
            exact hfSpec k

/-- Equivalence between canonical matchings `CanonMatch m` and fixed-point-free involutions
`FPFInv m`. -/
@[expose] noncomputable def canonMatchEquivFPF (m : ℕ) : CanonMatch m ≃ FPFInv m :=
  Equiv.ofBijective _ (canonMatch_fpf_bijective m)

/-- **Permutation congruence of the Pfaffian**:
`pfaffian (A.submatrix σ σ) = (Equiv.Perm.sign σ : K) * pfaffian A` for every skew-symmetric
matrix `A` over any commutative ring `K`. -/
theorem pfaffian_submatrix_perm {K : Type*} [CommRing K] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : IsSkewSym A)
    (σ : Equiv.Perm (Fin (2 * m))) :
    pfaffian (A.submatrix σ σ) = ((Equiv.Perm.sign σ : ℤ) : K) * pfaffian A := by
  classical
  let conjFPF : FPFInv m ≃ FPFInv m :=
    { toFun := fun ι => ⟨σ * ι.val * σ⁻¹, by
        refine ⟨by calc
            σ * ι.val * σ⁻¹ * (σ * ι.val * σ⁻¹) = σ * (ι.val * ι.val) * σ⁻¹ := by group
            _ = 1 := by rw [ι.property.1, mul_one, mul_inv_cancel],
          fun x h => ι.property.2 (σ⁻¹ x) (σ.injective (by
            simpa [Equiv.Perm.mul_apply] using h))⟩⟩
      invFun := fun ι => ⟨σ⁻¹ * ι.val * σ, by
        refine ⟨by calc
            σ⁻¹ * ι.val * σ * (σ⁻¹ * ι.val * σ) = σ⁻¹ * (ι.val * ι.val) * σ := by group
            _ = 1 := by rw [ι.property.1, mul_one, inv_mul_cancel],
          fun x h => ι.property.2 (σ x) (σ⁻¹.injective (by
            simpa [Equiv.Perm.mul_apply] using h))⟩⟩
      left_inv := fun ι => Subtype.ext (by group)
      right_inv := fun ι => Subtype.ext (by group) }
  let φ : CanonMatch m ≃ CanonMatch m :=
    (canonMatchEquivFPF m).trans (conjFPF.trans (canonMatchEquivFPF m).symm)
  have hinv_φ : ∀ c : CanonMatch m, invOfPerm (φ c).val = invOfPerm (σ * c.val) := by
    intro c
    change ((canonMatchEquivFPF m) (φ c)).val = invOfPerm (σ * c.val)
    rw [show φ c = (canonMatchEquivFPF m).symm (conjFPF (canonMatchEquivFPF m c)) from rfl,
      Equiv.apply_symm_apply]
    change σ * invOfPerm c.val * σ⁻¹ = (σ * c.val) * pairSwap m * (σ * c.val)⁻¹
    simp only [invOfPerm, mul_inv_rev, mul_assoc]
  rw [pfaffian_eq_sum_canonMatch, pfaffian_eq_sum_canonMatch, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hterm : matchTerm (A.submatrix σ σ) c.val =
      ((Equiv.Perm.sign σ : ℤ) : K) * matchTerm A (σ * c.val) := by
    unfold matchTerm
    simp only [Matrix.submatrix_apply, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc ((Equiv.Perm.sign c.val : ℤ) : K) * ∏ k : Fin m, A (σ (c.val (evenIdx k)))
            (σ (c.val (oddIdx k)))
        = 1 * (((Equiv.Perm.sign c.val : ℤ) : K) *
            ∏ k : Fin m, A (σ (c.val (evenIdx k))) (σ (c.val (oddIdx k)))) := by ring
      _ = (((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K)) *
            (((Equiv.Perm.sign c.val : ℤ) : K) *
              ∏ k : Fin m, A (σ (c.val (evenIdx k))) (σ (c.val (oddIdx k)))) := by rw [hsq]
      _ = _ := by ring
  rw [hterm, matchTerm_eq_of_invOfPerm_eq hA (hinv_φ c).symm]

/-- A skew-symmetric matrix with two identical rows (`i ≠ j`) over a domain with `2 ≠ 0` has
Pfaffian `0`. -/
theorem pfaffian_eq_zero_of_eq_row {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : IsSkewSym A)
    {i j : Fin (2 * m)} (hij : i ≠ j) (hrow : ∀ k, A i k = A j k) :
    pfaffian A = 0 := by
  have hAij : A i j = 0 := by rw [hrow j, hA.1]
  have hAji : A j i = 0 := by rw [hA.2, hAij, neg_zero]
  have hcol : ∀ k, A k i = A k j := fun k => by rw [hA.2 i k, hA.2 j k, hrow k]
  have hsub : A.submatrix (Equiv.swap i j) (Equiv.swap i j) = A := by
    ext a b
    simp only [Matrix.submatrix_apply]
    by_cases hai : a = i
    · rw [hai, Equiv.swap_apply_left]
      by_cases hbi : b = i
      · rw [hbi, Equiv.swap_apply_left, hA.1, hA.1]
      · by_cases hbj : b = j
        · rw [hbj, Equiv.swap_apply_right, hAji, hAij]
        · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj, hrow b]
    · by_cases haj : a = j
      · rw [haj, Equiv.swap_apply_right]
        by_cases hbi : b = i
        · rw [hbi, Equiv.swap_apply_left, hAij, hAji]
        · by_cases hbj : b = j
          · rw [hbj, Equiv.swap_apply_right, hA.1, hA.1]
          · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj, ← hrow b]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
        by_cases hbi : b = i
        · rw [hbi, Equiv.swap_apply_left, hcol a]
        · by_cases hbj : b = j
          · rw [hbj, Equiv.swap_apply_right, ← hcol a]
          · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
  have hneg := pfaffian_submatrix_perm hA (Equiv.swap i j)
  rw [hsub, Equiv.Perm.sign_swap hij] at hneg
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hneg
  have h2 : (2 : K) * pfaffian A = 0 := by
    rw [two_mul]; nth_rw 2 [hneg]; ring
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

/-! ### Elementary Skew-Congruence and Schur-Complement Reduction -/

/-- Elementary skew-congruence `E_{i, j}(c) * A * E_{i, j}(c)ᵀ` adding `c` times row/col `j` to
row/col `i` (`i ≠ j`). -/
@[expose] def shearCongr {ι K : Type*} [Ring K] [DecidableEq ι] (A : Matrix ι ι K)
    (i j : ι) (c : K) : Matrix ι ι K :=
  fun a b => A a b + (if a = i then c * A j b else 0) + (if b = i then c * A a j else 0)

theorem isSkewSym_shearCongr {ι K : Type*} [CommRing K] [DecidableEq ι]
    {A : Matrix ι ι K} (hA : IsSkewSym A) (i j : ι) (c : K) :
    IsSkewSym (shearCongr A i j c) := by
  constructor
  · intro a
    simp only [shearCongr, hA.1 a, zero_add]
    by_cases h : a = i
    · subst h; simp only [↓reduceIte]; rw [hA.2 j a]; ring
    · simp [h]
  · intro a b
    simp only [shearCongr, hA.2 a b, hA.2 j a, hA.2 b j]
    split_ifs <;> ring

/-- **Invariance of the Pfaffian under elementary skew-congruence `E_{i, j}(c)`**. -/
theorem pfaffian_shearCongr {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : IsSkewSym A)
    {i j : Fin (2 * m)} (hij : i ≠ j) (c : K) :
    pfaffian (shearCongr A i j c) = pfaffian A := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
      have h01 : ∀ (B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K),
          IsSkewSym B → pfaffian (shearCongr B 0 ⟨1, by omega⟩ c) = pfaffian B := by
        intro B hB
        let D : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
          fun a b =>
            if a = 0 ∧ b = 0 then 0
            else if a = 0 then B ⟨1, by omega⟩ b
            else if b = 0 then B a ⟨1, by omega⟩
            else B a b
        have hD_skew : IsSkewSym D := by
          constructor
          · intro a; simp only [D]
            by_cases ha : a = 0
            · simp [ha]
            · simp [ha, hB.1 a]
          · intro a b; simp only [D]
            by_cases ha : a = 0 <;> by_cases hb : b = 0
            · simp [ha, hb]
            · simp only [ha, hb, and_false, false_and, ↓reduceIte]; exact hB.2 ⟨1, by omega⟩ b
            · simp only [ha, hb, and_false, false_and, ↓reduceIte]; exact hB.2 a ⟨1, by omega⟩
            · simp only [ha, hb, and_false, ↓reduceIte]; exact hB.2 a b
        have hD_zero : pfaffian D = 0 := by
          apply pfaffian_eq_zero_of_eq_row hD_skew (i := 0) (j := ⟨1, by omega⟩)
            (fun h => by have := congrArg Fin.val h; simp at this)
          intro k
          by_cases hk : k = 0
          · subst hk; simp [D, hB.1]
          · simp [D, hk]
        have hsub : ∀ p : Fin (2 * m + 1),
            (shearCongr B 0 ⟨1, by omega⟩ c).submatrix (skipPair p) (skipPair p) =
              B.submatrix (skipPair p) (skipPair p) := fun p => by
          ext a b
          simp [Matrix.submatrix_apply, shearCongr, skipPair_ne_zero]
        have hsubD : ∀ p : Fin (2 * m + 1),
            D.submatrix (skipPair p) (skipPair p) = B.submatrix (skipPair p) (skipPair p) :=
          fun p => by
            ext a b
            change D (skipPair p a) (skipPair p b) = B (skipPair p a) (skipPair p b)
            simp [D, skipPair_ne_zero]
        have hrow0 : ∀ p : Fin (2 * m + 1),
            shearCongr B 0 ⟨1, by omega⟩ c 0 p.succ = B 0 p.succ + c * D 0 p.succ := fun p => by
          simp [shearCongr, D, Fin.succ_ne_zero]
        rw [pfaffian_succ, pfaffian_succ]
        have hsplit : (∑ p : Fin (2 * m + 1), ((-1 : K) ^ p.val) *
            shearCongr B 0 ⟨1, by omega⟩ c 0 p.succ *
            pfaffian ((shearCongr B 0 ⟨1, by omega⟩ c).submatrix (skipPair p) (skipPair p))) =
            (∑ p : Fin (2 * m + 1), ((-1 : K) ^ p.val) * B 0 p.succ *
              pfaffian (B.submatrix (skipPair p) (skipPair p))) +
            c * (∑ p : Fin (2 * m + 1), ((-1 : K) ^ p.val) * D 0 p.succ *
              pfaffian (D.submatrix (skipPair p) (skipPair p))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hsub p, hsubD p, hrow0 p]; ring
        rw [hsplit, ← pfaffian_succ D, hD_zero, mul_zero, add_zero]
      let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
      let σ₁ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap 0 i
      let j' : Fin (2 * (m + 1)) := σ₁⁻¹ j
      have hσ₁_j' : σ₁ j' = j := by
        change (σ₁ * σ₁⁻¹) j = j; rw [mul_inv_cancel]; rfl
      have hj'0 : j' ≠ 0 := fun h => hij (by
        have h1 := congrArg σ₁ h
        rw [hσ₁_j'] at h1
        have h2 : σ₁ 0 = i := Equiv.swap_apply_left 0 i
        exact (h1.trans h2).symm)
      let σ : Equiv.Perm (Fin (2 * (m + 1))) := σ₁ * Equiv.swap i1 j'
      have hσ0 : σ 0 = i := by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        have h01' : (0 : Fin (2 * (m + 1))) ≠ i1 := fun h => by
          have := congrArg Fin.val h; simp [i1] at this
        simp [h01', hj'0.symm, σ₁]
      have hσ1 : σ i1 = j := by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ₁_j']
      have hcomm : (shearCongr A i j c).submatrix σ σ =
          shearCongr (A.submatrix σ σ) 0 i1 c := by
        ext a b
        simp only [Matrix.submatrix_apply, shearCongr]
        have ha : σ a = i ↔ a = 0 := by rw [← hσ0]; exact σ.injective.eq_iff
        have hb : σ b = i ↔ b = 0 := by rw [← hσ0]; exact σ.injective.eq_iff
        simp only [ha, hb, hσ1]
      have h1 := pfaffian_submatrix_perm (isSkewSym_shearCongr hA i j c) σ
      have h2 := pfaffian_submatrix_perm hA σ
      rw [hcomm, h01 (A.submatrix σ σ) (hA.submatrix σ), h2] at h1
      have hunit : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have h3 := congrArg (fun x => ((Equiv.Perm.sign σ : ℤ) : K) * x) h1
      exact (by simpa only [← mul_assoc, hunit, one_mul] using h3 :
        pfaffian A = pfaffian (shearCongr A i j c)).symm

/-- Schur-complement `(2 * m) × (2 * m)` skew-symmetric reduction eliminating rows/cols `0` and
`p.succ`. -/
@[expose] def schurSkew {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) (p : Fin (2 * m + 1)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun a b =>
    A (skipPair p a) (skipPair p b) -
      (A 0 (skipPair p a) * A p.succ (skipPair p b) -
       A p.succ (skipPair p a) * A 0 (skipPair p b)) / A 0 p.succ

theorem isSkewSym_schurSkew {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K} (hA : IsSkewSym A)
    (p : Fin (2 * m + 1)) : IsSkewSym (schurSkew A p) := by
  constructor
  · intro a; simp only [schurSkew, hA.1]; ring
  · intro a b; simp only [schurSkew, hA.2 (skipPair p a) (skipPair p b)]; ring

/-- **Schur-complement Pfaffian elimination theorem**: if `A` is skew-symmetric over a field `K`
with `2 ≠ 0` and `A 0 p.succ ≠ 0`, then
`pfaffian A = (-1)^p.val * A 0 p.succ * pfaffian (schurSkew A p)`. -/
theorem pfaffian_schurSkew {K : Type*} [Field K] [NeZero (2 : K)] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K} (hA : IsSkewSym A)
    (p : Fin (2 * m + 1)) (hp : A 0 p.succ ≠ 0) :
    pfaffian A = ((-1 : K) ^ p.val) * A 0 p.succ * pfaffian (schurSkew A p) := by
  let coeff (k : Fin (2 * m)) : K := -(A 0 (skipPair p k) / A 0 p.succ)
  let stage : ℕ → Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
    Nat.rec A (fun k B =>
      if hk : k < 2 * m then shearCongr B (skipPair p ⟨k, hk⟩) p.succ (coeff ⟨k, hk⟩) else B)
  have hinv : ∀ t : ℕ, t ≤ 2 * m →
      IsSkewSym (stage t) ∧ pfaffian (stage t) = pfaffian A ∧
      (∀ x, stage t p.succ x = A p.succ x) ∧
      (stage t 0 p.succ = A 0 p.succ) ∧
      (∀ k : Fin (2 * m), stage t 0 (skipPair p k) =
        if k.val < t then 0 else A 0 (skipPair p k)) ∧
      (∀ a b : Fin (2 * m), stage t (skipPair p a) (skipPair p b) =
        A (skipPair p a) (skipPair p b) +
        (if a.val < t then coeff a * A p.succ (skipPair p b) else 0) +
        (if b.val < t then coeff b * A (skipPair p a) p.succ else 0)) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨hA, rfl, fun _ => rfl, rfl, fun _ => by simp [stage], fun _ _ => by simp [stage]⟩
    | succ t ih =>
        intro htle
        obtain ⟨hskew, hpf, hrowp, h0p, hrow0, hsub⟩ := ih (by omega)
        have ht : t < 2 * m := by omega
        let kt : Fin (2 * m) := ⟨t, ht⟩
        have hst : stage (t + 1) = shearCongr (stage t) (skipPair p kt) p.succ (coeff kt) := by
          simp [stage, ht, kt]
        rw [hst]
        refine ⟨isSkewSym_shearCongr hskew _ _ _,
          (pfaffian_shearCongr hskew (skipPair_ne_succ p kt) _).trans hpf, ?_, ?_, ?_, ?_⟩
        · intro x
          have h1 : p.succ ≠ skipPair p kt := (skipPair_ne_succ p kt).symm
          simp only [shearCongr, h1, ↓reduceIte, add_zero, hrowp]
          split_ifs with hx
          · rw [hA.1 p.succ, mul_zero, add_zero]
          · rw [add_zero]
        · have h1 : (0 : Fin (2 * (m + 1))) ≠ skipPair p kt := (skipPair_ne_zero p kt).symm
          have h2 : p.succ ≠ skipPair p kt := (skipPair_ne_succ p kt).symm
          simp [shearCongr, h1, h2, h0p]
        · intro k
          have h1 : (0 : Fin (2 * (m + 1))) ≠ skipPair p kt := (skipPair_ne_zero p kt).symm
          simp only [shearCongr, h1, ↓reduceIte, add_zero, hrow0, h0p]
          by_cases hkeq : k = kt
          · subst hkeq
            have hlt : kt.val < t + 1 := by simp [kt]
            have hnlt : ¬ (kt.val < t) := by simp [kt]
            simp only [hlt, hnlt, ↓reduceIte, coeff]
            field_simp [hp]; ring
          · have hne : skipPair p k ≠ skipPair p kt := fun h => hkeq (skipPair_injective p h)
            have hiff : k.val < t + 1 ↔ k.val < t := by
              have : k.val ≠ t := fun h => hkeq (Fin.ext h); omega
            simp [hne, hiff]
        · intro a b
          simp only [shearCongr, hsub a b, hrowp]
          have hpa : stage t (skipPair p a) p.succ = A (skipPair p a) p.succ := by
            rw [hskew.2 p.succ (skipPair p a), hrowp, hA.2 p.succ (skipPair p a)]
          rw [hpa]
          have ha_eq : skipPair p a = skipPair p kt ↔ a = kt := (skipPair_injective p).eq_iff
          have hb_eq : skipPair p b = skipPair p kt ↔ b = kt := (skipPair_injective p).eq_iff
          simp only [ha_eq, hb_eq]
          by_cases ha : a = kt <;> by_cases hb : b = kt
          · subst ha; subst hb
            have hn : ¬ (kt.val < t) := by simp [kt]
            have hl : kt.val < t + 1 := by simp [kt]
            simp [hn, hl]
          · subst ha
            have hn : ¬ (kt.val < t) := by simp [kt]
            have hl : kt.val < t + 1 := by simp [kt]
            have hbi : b.val < t + 1 ↔ b.val < t := by
              have : b.val ≠ t := fun h => hb (Fin.ext h); omega
            simp [hn, hl, hb, hbi]; ring
          · subst hb
            have hn : ¬ (kt.val < t) := by simp [kt]
            have hl : kt.val < t + 1 := by simp [kt]
            have hai : a.val < t + 1 ↔ a.val < t := by
              have : a.val ≠ t := fun h => ha (Fin.ext h); omega
            simp [hn, hl, ha, hai]
          · have hai : a.val < t + 1 ↔ a.val < t := by
              have : a.val ≠ t := fun h => ha (Fin.ext h); omega
            have hbi : b.val < t + 1 ↔ b.val < t := by
              have : b.val ≠ t := fun h => hb (Fin.ext h); omega
            simp [ha, hb, hai, hbi]
  obtain ⟨_, hpf, _, h0p, hrow0, hsub⟩ := hinv (2 * m) le_rfl
  rw [← hpf, pfaffian_succ]
  have hsingle : (∑ q : Fin (2 * m + 1), ((-1 : K) ^ q.val) * stage (2 * m) 0 q.succ *
      pfaffian ((stage (2 * m)).submatrix (skipPair q) (skipPair q))) =
      ((-1 : K) ^ p.val) * stage (2 * m) 0 p.succ *
        pfaffian ((stage (2 * m)).submatrix (skipPair p) (skipPair p)) := by
    refine Finset.sum_eq_single p (fun q _ hqp => ?_) (fun hp' => absurd (Finset.mem_univ p) hp')
    obtain ⟨k, hk⟩ := exists_skipPair_of_ne p q.succ (Fin.succ_ne_zero q)
      (fun h => hqp (Fin.succ_injective _ h))
    rw [← hk, hrow0 k, ite_eq_left k.isLt, mul_zero, zero_mul]
  rw [hsingle, h0p]
  congr 1; congr 1
  ext a b
  simp only [Matrix.submatrix_apply, hsub a b, a.isLt, b.isLt, ↓reduceIte, schurSkew, coeff]
  rw [hA.2 p.succ (skipPair p a)]
  field_simp [hp]
  ring

end CslibFrontier.Foundations.LinearAlgebra
