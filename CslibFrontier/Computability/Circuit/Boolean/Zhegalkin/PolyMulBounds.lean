module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.CircuitFlag
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Polynomial Multiplication `Mul_n` and the Base Frontier (`n = 0, 1, 2, 3`)

Formalizes binary polynomial multiplication `mulBool n` / `mulTargetCoeff n` / `mulTargetSpace n`,
exact multiplicative complexity for small degrees (`MC(Mul_0) = 0`, `MC(Mul_1) = 1`,
`MC(Mul_2) = 3`), the `3 × 3` rank-one Hankel classification
(`mulTargetSpace_three_decomposable_iff`), and the exact value `MC(Mul_3) = 6`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset BoolANF Cslib.Circuits.Boolean.Zhegalkin

section PolyMulBase

/-- Input variable `a_i` (`0 ≤ i < n`) in the `2n`-variable ANF ring. -/
def aVar (n : ℕ) (i : Fin n) : BoolANF (Fin (2 * n)) :=
  var ⟨i.1, by omega⟩

/-- Coordinate formula for `aVar n i`. -/
theorem aVar_eq (n : ℕ) (i : Fin n) : aVar n i = var ⟨i.1, by omega⟩ := by
  rfl

/-- Input variable `b_j` (`0 ≤ j < n`) in the `2n`-variable ANF ring. -/
def bVar (n : ℕ) (j : Fin n) : BoolANF (Fin (2 * n)) :=
  var ⟨n + j.1, by omega⟩

/-- Coordinate formula for `bVar n j`. -/
theorem bVar_eq (n : ℕ) (j : Fin n) : bVar n j = var ⟨n + j.1, by omega⟩ := by
  rfl

/-- Target polynomial-multiplication coefficient `E_s = ∑_{i+j=s} a_i b_j` in `BoolANF (Fin (2*n))`
for `0 ≤ s < 2n - 1`. -/
def mulTargetCoeff (n : ℕ) (s : Fin (2 * n - 1)) : BoolANF (Fin (2 * n)) :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.1 + j.1 = s.1 then monomial ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset _) else 0

/-- Expansion of `mulTargetCoeff n s` as a double sum of pair monomials. -/
theorem mulTargetCoeff_eq_sum (n : ℕ) (s : Fin (2 * n - 1)) :
    mulTargetCoeff n s =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.1 + j.1 = s.1 then
          monomial ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset (Fin (2 * n)))
        else 0 := by
  rfl

/-- Target subspace `T_n = span{E_0, ..., E_{2n-2}} ≤ BoolANF (Fin (2*n))`. -/
def mulTargetSpace (n : ℕ) : Submodule (ZMod 2) (BoolANF (Fin (2 * n))) :=
  Submodule.span (ZMod 2) (Set.range (mulTargetCoeff n))

/-- Spanning description of `mulTargetSpace n`. -/
theorem mulTargetSpace_eq_span (n : ℕ) :
    mulTargetSpace n = Submodule.span (ZMod 2) (Set.range (mulTargetCoeff n)) := by
  rfl

/-- Vector-valued Boolean polynomial multiplication `Mul_n : (Fin (2n) → Bool) → Fin (2n-1) → Bool`,
defined by evaluating `mulTargetCoeff n`. For `n = 0`, `2 * 0 - 1 = 0`, giving the unique map
between zero-dimensional spaces. -/
def mulBool (n : ℕ) (x : Fin (2 * n) → Bool) (s : Fin (2 * n - 1)) : Bool :=
  evalBool (mulTargetCoeff n s) x

/-- Inverse Boolean evaluation recovers `mulTargetCoeff n s` from `mulBool n`. -/
theorem evalBoolEquiv_symm_mulBool (n : ℕ) (s : Fin (2 * n - 1)) :
    evalBoolEquiv.symm (fun x ↦ mulBool n x s) = mulTargetCoeff n s := by
  apply evalBoolEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [evalBoolEquiv_apply]
  rfl

/-- `F` computes `mulBool n` iff `mulTargetSpace n ≤ F.finalSpace`. -/
theorem computes_mulBool_iff {n r : ℕ} (F : XorAndFlag (2 * n) r) :
    F.Computes (mulBool n) ↔ mulTargetSpace n ≤ F.finalSpace := by
  simp only [XorAndFlag.computes_iff, evalBoolEquiv_symm_mulBool, mulTargetSpace, Submodule.span_le,
    Set.range_subset_iff, SetLike.mem_coe]

/-- Explicit coefficient formula for `mulTargetCoeff n s` on any pair `{a_i, b_j}`. -/
theorem mulTargetCoeff_coeff_ab (n : ℕ) (s : Fin (2 * n - 1)) (i j : Fin n) :
    (mulTargetCoeff n s).coeff ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset (Fin (2 * n))) =
      if i.1 + j.1 = s.1 then 1 else 0 := by
  unfold mulTargetCoeff
  rw [sum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [sum_coeff, Finset.sum_eq_single j]
    · split_ifs <;> simp [monomial_coeff]
    · intro j' _ hj'
      split_ifs with h
      · rw [monomial_coeff]
        have hne : ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset (Fin (2 * n))) ≠
            {⟨i.1, by omega⟩, ⟨n + j'.1, by omega⟩} := by
          intro heq
          have hm : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ∈
              ({⟨i.1, by omega⟩, ⟨n + j'.1, by omega⟩} : Finset (Fin (2 * n))) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
          rcases hm with h1 | h2
          · omega
          · exact hj' (Fin.ext (by omega))
        simp [hne]
      · simp
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · intro i' _ hi'
    rw [sum_coeff]
    apply Finset.sum_eq_zero
    intro j' _
    split_ifs with h
    · rw [monomial_coeff]
      have hne : ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset (Fin (2 * n))) ≠
          {⟨i'.1, by omega⟩, ⟨n + j'.1, by omega⟩} := by
        intro heq
        have hm : (⟨i.1, by omega⟩ : Fin (2 * n)) ∈
            ({⟨i'.1, by omega⟩, ⟨n + j'.1, by omega⟩} : Finset (Fin (2 * n))) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
        rcases hm with h1 | h2
        · exact hi' (Fin.ext h1.symm)
        · omega
      simp [hne]
    · simp
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Every `mulTargetCoeff n s` is homogeneous of degree `2`. -/
theorem mulTargetCoeff_mem_homogSpace (n : ℕ) (s : Fin (2 * n - 1)) :
    mulTargetCoeff n s ∈ homogSpace (Fin (2 * n)) 2 := by
  unfold mulTargetCoeff
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  split_ifs
  · rw [mem_homogSpace_iff]
    intro S hS
    have hne : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + j.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hSne : S ≠ {⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} :=
      fun h ↦ hS (by rw [h, Finset.card_pair hne])
    simp [monomial_coeff, hSne]
  · exact Submodule.zero_mem _

/-- `mulTargetSpace n` lies in the homogeneous quadratic subspace. -/
theorem mulTargetSpace_le_homogSpace (n : ℕ) :
    mulTargetSpace n ≤ homogSpace (Fin (2 * n)) 2 :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr (mulTargetCoeff_mem_homogSpace n))

/-- `mulTargetSpace n` meets `affSpace (Fin (2 * n))` trivially. -/
theorem mulTargetSpace_inf_affSpace (n : ℕ) :
    mulTargetSpace n ⊓ affSpace (Fin (2 * n)) = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hfT, hfA⟩
  have hf2 : f ∈ homogSpace (Fin (2 * n)) 2 := mulTargetSpace_le_homogSpace n hfT
  ext S
  rw [zero_coeff]
  by_cases h2 : S.card = 2
  · exact (mem_degLe_iff.mp hfA) S (by omega)
  · exact (mem_homogSpace_iff.mp hf2) S h2

/-- The `2n - 1` target coordinates `mulTargetCoeff n s` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_mulTargetCoeff (n : ℕ) :
    LinearIndependent (ZMod 2) (mulTargetCoeff n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hex : ∃ i j : Fin n, i.1 + j.1 = s.1 := by
    by_cases hs : s.1 < n
    · exact ⟨⟨s.1, hs⟩, ⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨n - 1, by omega⟩, ⟨s.1 - (n - 1), by omega⟩, by
        change (n - 1) + (s.1 - (n - 1)) = s.1; omega⟩
  obtain ⟨i, j, hij⟩ := hex
  have hcoeff := congr_arg
    (fun f : BoolANF (Fin (2 * n)) ↦
      f.coeff ({⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩} : Finset (Fin (2 * n)))) hc
  rw [sum_coeff, zero_coeff, Finset.sum_eq_single s] at hcoeff
  · simp only [smul_coeff, mulTargetCoeff_coeff_ab, hij, ↓reduceIte, mul_one] at hcoeff
    exact hcoeff
  · intro s' _ hs'
    rw [smul_coeff, mulTargetCoeff_coeff_ab]
    have hne : i.1 + j.1 ≠ s'.1 := fun h ↦ hs' (Fin.ext (by omega))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

/-- Dimension of `mulTargetSpace n` is `2 * n - 1`. -/
theorem finrank_mulTargetSpace (n : ℕ) :
    Module.finrank (ZMod 2) (mulTargetSpace n) = 2 * n - 1 := by
  rw [mulTargetSpace, finrank_span_eq_card (linearIndependent_mulTargetCoeff n), Fintype.card_fin]

/-- Universal target-dimension lower bound `2n - 1 ≤ MC(Mul_n)`. -/
theorem two_mul_sub_one_le_mc_mul (n : ℕ) :
    2 * n - 1 ≤ multiplicativeComplexity (mulBool n) := by
  have hex :=
    multiplicativeComplexity_le_iff_exists_flag.mp (le_refl (multiplicativeComplexity (mulBool n)))
  obtain ⟨F, hF⟩ := hex
  have hT := (computes_mulBool_iff F).mp hF
  have hdim := targetDim_finalSpace_eq_finrank F hT (mulTargetSpace_inf_affSpace n)
  have hle := targetDim_finalSpace_le (mulTargetSpace n) F
  rw [finrank_mulTargetSpace] at hdim
  omega

/-- Exact multiplicative complexity for `n = 0`: `MC(Mul_0) = 0`. -/
theorem mc_mul_zero : multiplicativeComplexity (mulBool 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [multiplicativeComplexity_le_iff_exists_flag]
  refine ⟨XorAndFlag.ofAffineFactors Fin.elim0 Fin.elim0 (fun k ↦ k.elim0) (fun k ↦ k.elim0), ?_⟩
  rw [XorAndFlag.computes_iff]
  intro s
  exact s.elim0

/-- Exact multiplicative complexity for `n = 1`: `MC(Mul_1) = 1`. -/
theorem mc_mul_one : multiplicativeComplexity (mulBool 1) = 1 := by
  apply le_antisymm _ (two_mul_sub_one_le_mc_mul 1)
  rw [multiplicativeComplexity_le_iff_exists_flag]
  let u : Fin 1 → BoolANF (Fin 2) := fun _ ↦ aVar 1 0
  let v : Fin 1 → BoolANF (Fin 2) := fun _ ↦ bVar 1 0
  let F : XorAndFlag (2 * 1) 1 :=
    XorAndFlag.ofAffineFactors u v (fun _ ↦ var_mem_affSpace _) (fun _ ↦ var_mem_affSpace _)
  refine ⟨F, (computes_mulBool_iff (n := 1) F).mpr ?_⟩
  rw [mulTargetSpace, Submodule.span_le, Set.range_subset_iff]
  intro s
  fin_cases s
  change mulTargetCoeff 1 0 ∈ F.finalSpace
  have heq : mulTargetCoeff 1 0 = F.gateOut 0 := by
    simp [mulTargetCoeff, F, u, v, aVar, bVar, monomial_pair_eq_var_mul_var]
  rw [heq]
  exact F.gateOut_mem_finalSpace 0

/-- Exact multiplicative complexity for `n = 2`: `MC(Mul_2) = 3`. -/
theorem mc_mul_two : multiplicativeComplexity (mulBool 2) = 3 := by
  apply le_antisymm _ (two_mul_sub_one_le_mc_mul 2)
  rw [multiplicativeComplexity_le_iff_exists_flag]
  let u : Fin 3 → BoolANF (Fin 4) := ![aVar 2 0, aVar 2 1, aVar 2 0 + aVar 2 1]
  let v : Fin 3 → BoolANF (Fin 4) := ![bVar 2 0, bVar 2 1, bVar 2 0 + bVar 2 1]
  have hu : ∀ k, u k ∈ affSpace (Fin 4) := fun k ↦ by
    fin_cases k
    · exact var_mem_affSpace _
    · exact var_mem_affSpace _
    · exact Submodule.add_mem _ (var_mem_affSpace _) (var_mem_affSpace _)
  have hv : ∀ k, v k ∈ affSpace (Fin 4) := fun k ↦ by
    fin_cases k
    · exact var_mem_affSpace _
    · exact var_mem_affSpace _
    · exact Submodule.add_mem _ (var_mem_affSpace _) (var_mem_affSpace _)
  let F : XorAndFlag (2 * 2) 3 := XorAndFlag.ofAffineFactors u v hu hv
  refine ⟨F, (computes_mulBool_iff (n := 2) F).mpr ?_⟩
  rw [mulTargetSpace, Submodule.span_le, Set.range_subset_iff]
  intro s
  have hg0 : F.gateOut 0 = monomial ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4)) := by
    simp [F, u, v, aVar, bVar, monomial_pair_eq_var_mul_var]
  have hg1 : F.gateOut 1 = monomial ({⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) := by
    simp [F, u, v, aVar, bVar, monomial_pair_eq_var_mul_var]
  have hg2 : F.gateOut 2 = F.gateOut 0 + F.gateOut 1 +
      monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) +
      monomial ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4)) := by
    rw [hg0, hg1]
    simp only [F, XorAndFlag.ofAffineFactors_gateOut, u, v, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, aVar, bVar, Fin.val_zero, Fin.val_one, monomial_pair_eq_var_mul_var]
    ring
  fin_cases s
  · change mulTargetCoeff 2 0 ∈ F.finalSpace
    have hE0 : mulTargetCoeff 2 0 = F.gateOut 0 := by
      rw [hg0]; simp [mulTargetCoeff, Fin.sum_univ_two]
    rw [hE0]; exact F.gateOut_mem_finalSpace 0
  · change mulTargetCoeff 2 1 ∈ F.finalSpace
    have hE1 : mulTargetCoeff 2 1 = F.gateOut 0 + F.gateOut 1 + F.gateOut 2 := by
      have hlhs : mulTargetCoeff 2 1 =
          monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) +
          monomial ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4)) := by
        simp [mulTargetCoeff, Fin.sum_univ_two]
      rw [hlhs, hg2]
      calc monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) +
              monomial ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4))
          = (F.gateOut 0 + F.gateOut 0) + (F.gateOut 1 + F.gateOut 1) +
              monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) +
              monomial ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4)) := by
            rw [add_self, add_self, zero_add, zero_add]
        _ = F.gateOut 0 + F.gateOut 1 +
              (F.gateOut 0 + F.gateOut 1 +
                monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) +
                monomial ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4))) := by
            abel
    rw [hE1]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (F.gateOut_mem_finalSpace 0) (F.gateOut_mem_finalSpace 1))
      (F.gateOut_mem_finalSpace 2)
  · change mulTargetCoeff 2 2 ∈ F.finalSpace
    have hE2 : mulTargetCoeff 2 2 = F.gateOut 1 := by
      rw [hg1]; simp [mulTargetCoeff, Fin.sum_univ_two]
    rw [hE2]; exact F.gateOut_mem_finalSpace 1

/-! ## The `3 × 3` rank-one Hankel classification and `MC(Mul_3) = 6` -/

/-- A decomposable element `t = ∑ c_s E_s ∈ mulTargetSpace 3` has cross matrix `H₃(c)` of rank at
most `1`, hence `t` is one of `0`, `E_0`, `E_4`, or `E_0 + E_1 + E_2 + E_3 + E_4`. -/
theorem mulTargetSpace_three_decomposable_iff {c : Fin 5 → ZMod 2} :
    IsDecomposable (∑ s : Fin 5, c s • mulTargetCoeff 3 s) ↔
      c = 0 ∨ c = ![1, 0, 0, 0, 0] ∨ c = ![0, 0, 0, 0, 1] ∨ c = ![1, 1, 1, 1, 1] := by
  let t : BoolANF (Fin (2 * 3)) := ∑ s : Fin 5, c s • mulTargetCoeff 3 s
  have hM_ab : ∀ (i j : Fin 3),
      altMatrix t ⟨i.1, by omega⟩ ⟨3 + j.1, by omega⟩ = c ⟨i.1 + j.1, by omega⟩ := by
    intro i j
    have hne : (⟨i.1, by omega⟩ : Fin (2 * 3)) ≠ ⟨3 + j.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [altMatrix_apply, hne, ↓reduceIte]
    dsimp only [t]
    rw [sum_coeff, Finset.sum_eq_single (⟨i.1 + j.1, by omega⟩ : Fin 5)]
    · rw [smul_coeff]
      have hc := mulTargetCoeff_coeff_ab 3 ⟨i.1 + j.1, by omega⟩ i j
      simp only [↓reduceIte] at hc
      rw [hc, mul_one]
    · intro s _ hs
      rw [smul_coeff, mulTargetCoeff_coeff_ab]
      have hne' : i.1 + j.1 ≠ s.1 := fun h ↦ hs (Fin.ext h.symm)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hM_aa : ∀ (i i' : Fin 3),
      altMatrix t ⟨i.1, by omega⟩ ⟨i'.1, by omega⟩ = 0 := by
    intro i i'
    by_cases h : i = i'
    · subst h; exact altMatrix_diag t _
    · have hne : (⟨i.1, by omega⟩ : Fin (2 * 3)) ≠ ⟨i'.1, by omega⟩ :=
        fun heq ↦ h (Fin.ext (congr_arg (Fin.val (n := 2 * 3)) heq))
      simp only [altMatrix_apply, hne, ↓reduceIte]
      dsimp only [t]
      rw [sum_coeff]
      apply Finset.sum_eq_zero
      intro s _
      rw [smul_coeff, mulTargetCoeff]
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
          if a.1 + b.1 = s.1 then
            monomial ({⟨a.1, by omega⟩, ⟨3 + b.1, by omega⟩} : Finset (Fin 6))
          else 0).coeff {⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} = 0 := by
        rw [sum_coeff]
        apply Finset.sum_eq_zero; intro a _
        rw [sum_coeff]
        apply Finset.sum_eq_zero; intro b _
        split_ifs
        · rw [monomial_coeff]
          have hpair : ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 6)) ≠
              {⟨a.1, by omega⟩, ⟨3 + b.1, by omega⟩} := by
            intro heq
            have hm : (⟨3 + b.1, by omega⟩ : Fin 6) ∈
                ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 6)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
            omega
          simp [hpair]
        · rfl
      rw [hsum, mul_zero]
  have hM_bb : ∀ (j j' : Fin 3),
      altMatrix t ⟨3 + j.1, by omega⟩ ⟨3 + j'.1, by omega⟩ = 0 := by
    intro j j'
    by_cases h : j = j'
    · subst h; exact altMatrix_diag t _
    · have hne : (⟨3 + j.1, by omega⟩ : Fin 6) ≠ ⟨3 + j'.1, by omega⟩ := by
        intro heq; apply h; apply Fin.ext; have := congr_arg Fin.val heq; dsimp at this; omega
      simp only [altMatrix_apply, hne, ↓reduceIte]
      dsimp only [t]
      rw [sum_coeff]
      apply Finset.sum_eq_zero
      intro s _
      rw [smul_coeff, mulTargetCoeff]
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
          if a.1 + b.1 = s.1 then
            monomial ({⟨a.1, by omega⟩, ⟨3 + b.1, by omega⟩} : Finset (Fin 6))
          else 0).coeff {⟨3 + j.1, by omega⟩, ⟨3 + j'.1, by omega⟩} = 0 := by
        rw [sum_coeff]
        apply Finset.sum_eq_zero; intro a _
        rw [sum_coeff]
        apply Finset.sum_eq_zero; intro b _
        split_ifs
        · rw [monomial_coeff]
          have hpair : ({⟨3 + j.1, by omega⟩, ⟨3 + j'.1, by omega⟩} : Finset (Fin 6)) ≠
              {⟨a.1, by omega⟩, ⟨3 + b.1, by omega⟩} := by
            intro heq
            have hm : (⟨a.1, by omega⟩ : Fin 6) ∈
                ({⟨3 + j.1, by omega⟩, ⟨3 + j'.1, by omega⟩} : Finset (Fin 6)) :=
              heq ▸ Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
            omega
          simp [hpair]
        · rfl
      rw [hsum, mul_zero]
  rw [isDecomposable_iff]
  constructor
  · rintro ⟨u, v, ht_eq⟩
    have hrel : ∀ i j : Fin (2 * 3), altMatrix t i j = u i * v j + u j * v i := fun i j ↦ by
      dsimp only [t]
      rw [ht_eq, altMatrix_wedge_linForm]
    have hdet : ∀ (i₁ i₂ j₁ j₂ : Fin 3),
        c ⟨i₁.1 + j₁.1, by omega⟩ * c ⟨i₂.1 + j₂.1, by omega⟩ +
        c ⟨i₁.1 + j₂.1, by omega⟩ * c ⟨i₂.1 + j₁.1, by omega⟩ = 0 := by
      intro i₁ i₂ j₁ j₂
      have haa := hM_aa i₁ i₂
      have hbb := hM_bb j₁ j₂
      rw [hrel] at haa hbb
      rw [← hM_ab i₁ j₁, ← hM_ab i₂ j₂, ← hM_ab i₁ j₂, ← hM_ab i₂ j₁,
        hrel, hrel, hrel, hrel]
      have hpoly :
          (u ⟨i₁.1, by omega⟩ * v ⟨3 + j₁.1, by omega⟩ +
            u ⟨3 + j₁.1, by omega⟩ * v ⟨i₁.1, by omega⟩) *
          (u ⟨i₂.1, by omega⟩ * v ⟨3 + j₂.1, by omega⟩ +
            u ⟨3 + j₂.1, by omega⟩ * v ⟨i₂.1, by omega⟩) +
          (u ⟨i₁.1, by omega⟩ * v ⟨3 + j₂.1, by omega⟩ +
            u ⟨3 + j₂.1, by omega⟩ * v ⟨i₁.1, by omega⟩) *
          (u ⟨i₂.1, by omega⟩ * v ⟨3 + j₁.1, by omega⟩ +
            u ⟨3 + j₁.1, by omega⟩ * v ⟨i₂.1, by omega⟩) =
          (u ⟨i₁.1, by omega⟩ * v ⟨i₂.1, by omega⟩ +
            u ⟨i₂.1, by omega⟩ * v ⟨i₁.1, by omega⟩) *
          (u ⟨3 + j₁.1, by omega⟩ * v ⟨3 + j₂.1, by omega⟩ +
            u ⟨3 + j₂.1, by omega⟩ * v ⟨3 + j₁.1, by omega⟩) := by
        have hchar : (2 : ZMod 2) = 0 := by decide
        ring_nf
        simp [hchar]
      rw [hpoly, haa, hbb, zero_mul]
    have hcase : ∀ (c0 c1 c2 c3 c4 : ZMod 2),
        c0 * c2 + c1 * c1 = 0 → c1 * c3 + c2 * c2 = 0 → c0 * c3 + c2 * c1 = 0 →
        c1 * c4 + c3 * c2 = 0 → c2 * c4 + c3 * c3 = 0 → c0 * c4 + c2 * c2 = 0 →
        (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
        (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
        (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 1) ∨
        (c0 = 1 ∧ c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1) := by
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      intro c0 c1 c2 c3 c4
      rcases hz2 c0 with rfl | rfl <;> rcases hz2 c1 with rfl | rfl <;>
        rcases hz2 c2 with rfl | rfl <;> rcases hz2 c3 with rfl | rfl <;>
        rcases hz2 c4 with rfl | rfl <;> decide
    rcases hcase (c 0) (c 1) (c 2) (c 3) (c 4) (hdet 0 1 0 1) (hdet 0 1 1 2)
      (hdet 0 1 0 2) (hdet 1 2 0 2) (hdet 1 2 1 2) (hdet 0 2 0 2) with
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
    · left; ext s; fin_cases s <;> assumption
    · right; left; ext s; fin_cases s <;> assumption
    · right; right; left; ext s; fin_cases s <;> assumption
    · right; right; right; ext s; fin_cases s <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, 0, by simp⟩
    · refine ⟨Pi.single ⟨0, by decide⟩ 1, Pi.single ⟨3, by decide⟩ 1, ?_⟩
      have hsum : ∑ s : Fin 5, (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s =
          monomial ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 6)) := by
        simp [Fin.sum_univ_five, mulTargetCoeff, Fin.sum_univ_three]
      have hlv : ∀ k : Fin 6, linForm (Pi.single k (1 : ZMod 2)) = var k := fun k ↦ by
        rw [linForm_eq_sum_var]; simp [Pi.single_apply]
      rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _), hlv, hlv,
        ← monomial_pair_eq_var_mul_var, ← hsum]
      exact (homogPart_eq_self_of_mem
        (Submodule.sum_mem _ fun s _ ↦
          Submodule.smul_mem _ _ (mulTargetCoeff_mem_homogSpace 3 s))).symm
    · refine ⟨Pi.single ⟨2, by decide⟩ 1, Pi.single ⟨5, by decide⟩ 1, ?_⟩
      have hsum : ∑ s : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s =
          monomial ({⟨2, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 6)) := by
        simp [Fin.sum_univ_five, mulTargetCoeff, Fin.sum_univ_three]
      have hlv : ∀ k : Fin 6, linForm (Pi.single k (1 : ZMod 2)) = var k := fun k ↦ by
        rw [linForm_eq_sum_var]; simp [Pi.single_apply]
      rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _), hlv, hlv,
        ← monomial_pair_eq_var_mul_var, ← hsum]
      exact (homogPart_eq_self_of_mem
        (Submodule.sum_mem _ fun s _ ↦
          Submodule.smul_mem _ _ (mulTargetCoeff_mem_homogSpace 3 s))).symm
    · let uA : Fin 6 → ZMod 2 := fun k ↦ if k.1 < 3 then 1 else 0
      let vB : Fin 6 → ZMod 2 := fun k ↦ if 3 ≤ k.1 then 1 else 0
      refine ⟨uA, vB, ?_⟩
      have huA : linForm uA = var ⟨0, by decide⟩ + var ⟨1, by decide⟩ + var ⟨2, by decide⟩ := by
        rw [linForm_eq_sum_var, Fin.sum_univ_six]; simp [uA]
      have hvB : linForm vB = var ⟨3, by decide⟩ + var ⟨4, by decide⟩ + var ⟨5, by decide⟩ := by
        rw [linForm_eq_sum_var, Fin.sum_univ_six]; simp [vB]
      have hprod : (var (⟨0, by decide⟩ : Fin 6) + var ⟨1, by decide⟩ + var ⟨2, by decide⟩) *
          (var ⟨3, by decide⟩ + var ⟨4, by decide⟩ + var ⟨5, by decide⟩) =
          ∑ s : Fin 5, (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s := by
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_smul,
          mulTargetCoeff, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
          monomial_pair_eq_var_mul_var]
        norm_num
        ring
      rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _), huA, hvB, hprod]
      symm
      exact homogPart_eq_self_of_mem
        (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (mulTargetCoeff_mem_homogSpace 3 s))

/-- Exact multiplicative complexity for `n = 3`:
the unrestricted Boolean multiplicative complexity of three-term binary polynomial multiplication is
`MC(Mul_3) = 6`. -/
theorem mc_mul_three : multiplicativeComplexity (mulBool 3) = 6 := by
  apply le_antisymm
  · rw [multiplicativeComplexity_le_iff_exists_flag]
    let u : Fin 6 → BoolANF (Fin 6) :=
      ![aVar 3 0, aVar 3 1, aVar 3 0 + aVar 3 1,
        aVar 3 2, aVar 3 0 + aVar 3 2, aVar 3 1 + aVar 3 2]
    let v : Fin 6 → BoolANF (Fin 6) :=
      ![bVar 3 0, bVar 3 1, bVar 3 0 + bVar 3 1,
        bVar 3 2, bVar 3 0 + bVar 3 2, bVar 3 1 + bVar 3 2]
    have hu : ∀ k, u k ∈ affSpace (Fin 6) := fun k ↦ by
      fin_cases k <;>
        first | exact var_mem_affSpace _
              | exact Submodule.add_mem _ (var_mem_affSpace _) (var_mem_affSpace _)
    have hv : ∀ k, v k ∈ affSpace (Fin 6) := fun k ↦ by
      fin_cases k <;>
        first | exact var_mem_affSpace _
              | exact Submodule.add_mem _ (var_mem_affSpace _) (var_mem_affSpace _)
    let F : XorAndFlag (2 * 3) 6 := XorAndFlag.ofAffineFactors u v hu hv
    refine ⟨F, (computes_mulBool_iff (n := 3) F).mpr ?_⟩
    rw [mulTargetSpace, Submodule.span_le, Set.range_subset_iff]
    intro s
    have hchar : (2 : BoolANF (Fin 6)) = 0 := by
      rw [← one_add_one_eq_two]; exact add_self 1
    have h0 : mulTargetCoeff 3 0 = F.gateOut 0 := by
      simp [mulTargetCoeff, Fin.sum_univ_three, F, u, v, aVar, bVar, monomial_pair_eq_var_mul_var]
    have h1 : mulTargetCoeff 3 1 = F.gateOut 0 + F.gateOut 1 + F.gateOut 2 := by
      simp only [mulTargetCoeff, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        XorAndFlag.ofAffineFactors_gateOut, F, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, aVar, bVar,
        monomial_pair_eq_var_mul_var]
      norm_num
      ring_nf; simp [hchar]
    have h2 : mulTargetCoeff 3 2 = F.gateOut 0 + F.gateOut 1 + F.gateOut 3 + F.gateOut 4 := by
      simp only [mulTargetCoeff, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        XorAndFlag.ofAffineFactors_gateOut, F, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        aVar, bVar, monomial_pair_eq_var_mul_var]
      norm_num
      ring_nf; simp [hchar]
    have h3 : mulTargetCoeff 3 3 = F.gateOut 1 + F.gateOut 3 + F.gateOut 5 := by
      simp only [mulTargetCoeff, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        XorAndFlag.ofAffineFactors_gateOut, F, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        aVar, bVar, monomial_pair_eq_var_mul_var]
      norm_num
      ring_nf; simp [hchar]
    have h4 : mulTargetCoeff 3 4 = F.gateOut 3 := by
      simp [mulTargetCoeff, Fin.sum_univ_three, F, u, v, aVar, bVar, monomial_pair_eq_var_mul_var]
    fin_cases s
    · change mulTargetCoeff 3 0 ∈ F.finalSpace
      rw [h0]; exact F.gateOut_mem_finalSpace 0
    · change mulTargetCoeff 3 1 ∈ F.finalSpace
      rw [h1]; exact Submodule.add_mem _
        (Submodule.add_mem _ (F.gateOut_mem_finalSpace 0) (F.gateOut_mem_finalSpace 1))
        (F.gateOut_mem_finalSpace 2)
    · change mulTargetCoeff 3 2 ∈ F.finalSpace
      rw [h2]; exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (F.gateOut_mem_finalSpace 0) (F.gateOut_mem_finalSpace 1))
          (F.gateOut_mem_finalSpace 3))
        (F.gateOut_mem_finalSpace 4)
    · change mulTargetCoeff 3 3 ∈ F.finalSpace
      rw [h3]; exact Submodule.add_mem _
        (Submodule.add_mem _ (F.gateOut_mem_finalSpace 1) (F.gateOut_mem_finalSpace 3))
        (F.gateOut_mem_finalSpace 5)
    · change mulTargetCoeff 3 4 ∈ F.finalSpace
      rw [h4]; exact F.gateOut_mem_finalSpace 3
  · by_contra hlt
    have hle5 : multiplicativeComplexity (mulBool 3) ≤ 5 := by omega
    obtain ⟨F, hF⟩ := multiplicativeComplexity_le_iff_exists_flag.mp hle5
    have hT := (computes_mulBool_iff F).mp hF
    have hdim : targetDim (mulTargetSpace 3) F.finalSpace = 5 := by
      rw [targetDim_finalSpace_eq_finrank F hT (mulTargetSpace_inf_affSpace 3),
        finrank_mulTargetSpace]
    have hall : ∀ k : Fin 5, F.IsUsefulGate (mulTargetSpace 3) k := by
      let S := @Finset.filter (Fin 5) (fun k ↦ k.1 < 5 ∧ F.IsUsefulGate (mulTargetSpace 3) k)
        (Classical.decPred _) Finset.univ
      have hcard : S.card = (Finset.univ : Finset (Fin 5)).card := by
        calc S.card = targetDim (mulTargetSpace 3) (F.wireSpace 5) :=
              (targetDim_wireSpace_eq_card_useful (mulTargetSpace 3) F 5 le_rfl).symm
          _ = targetDim (mulTargetSpace 3) F.finalSpace := by rw [F.finalSpace_eq_wireSpace]
          _ = 5 := hdim
          _ = (Finset.univ : Finset (Fin 5)).card := by simp
      have heq : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (le_of_eq hcard.symm)
      intro k
      have hk : k ∈ S := heq.symm ▸ Finset.mem_univ k
      exact (@Finset.mem_filter (Fin 5) (fun i ↦ i.1 < 5 ∧ F.IsUsefulGate (mulTargetSpace 3) i)
        (Classical.decPred _) Finset.univ k |>.mp hk).2.2
    have hquad : IsQuadraticFlag F := isQuadraticFlag_iff.mpr fun k ↦ by
      have hmem : F.gateOut k ∈ F.wireSpace 5 :=
        F.finalSpace_eq_wireSpace ▸ F.gateOut_mem_finalSpace k
      have hW := wireSpace_le_of_all_useful F hall 5 le_rfl hmem
      exact (sup_le (degLe_mono (by omega))
        ((mulTargetSpace_le_homogSpace 3).trans (homogSpace_le_degLe 2))) hW
    obtain ⟨ω, hω_dec, hω_span⟩ := exists_decomposable_span_of_isQuadraticFlag hquad
    have hT_le : mulTargetSpace 3 ≤ Submodule.span (ZMod 2) (Set.range ω) := by
      intro f hf
      have hf2 : f ∈ homogSpace (Fin 6) 2 := mulTargetSpace_le_homogSpace 3 hf
      rw [← homogPart_eq_self_of_mem hf2]
      exact hω_span f (hT hf)
    have hspan_le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ω)) ≤ 5 := by
      classical
      calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ω))
          ≤ Fintype.card (Fin 5) := finrank_span_le_card (Set.range ω) |>.trans
              (by simpa using Finset.card_image_le (f := ω) (s := Finset.univ))
        _ = 5 := Fintype.card_fin 5
    have hEq : mulTargetSpace 3 = Submodule.span (ZMod 2) (Set.range ω) :=
      Submodule.eq_of_le_of_finrank_le hT_le (by rw [finrank_mulTargetSpace]; exact hspan_le)
    let r0 : BoolANF (Fin 6) := mulTargetCoeff 3 0
    let rInf : BoolANF (Fin 6) := mulTargetCoeff 3 4
    let r1 : BoolANF (Fin 6) := ∑ s : Fin 5, mulTargetCoeff 3 s
    let R3 : Submodule (ZMod 2) (BoolANF (Fin 6)) := Submodule.span (ZMod 2) {r0, rInf, r1}
    have hω_in_R3 : ∀ k : Fin 5, ω k ∈ R3 := by
      intro k
      have hkT : ω k ∈ mulTargetSpace 3 := hEq ▸ Submodule.subset_span ⟨k, rfl⟩
      rw [mulTargetSpace, Submodule.mem_span_range_iff_exists_fun] at hkT
      obtain ⟨c, hc⟩ := hkT
      have hdec_c : IsDecomposable (∑ s : Fin 5, c s • mulTargetCoeff 3 s) := hc ▸ hω_dec k
      rw [← hc]
      rcases mulTargetSpace_three_decomposable_iff.mp hdec_c with rfl | rfl | rfl | rfl
      · simp
      · have : ∑ s : Fin 5, (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s = r0 := by
          simp [Fin.sum_univ_five, r0]
        rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)
      · have : ∑ s : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s = rInf := by
          simp [Fin.sum_univ_five, rInf]
        rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have : ∑ s : Fin 5, (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2) s • mulTargetCoeff 3 s = r1 := by
          simp [Fin.sum_univ_five, r1]
        rw [this]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hT_le_R3 : mulTargetSpace 3 ≤ R3 := by
      rw [hEq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hω_in_R3 k
    have hdim_R3 : Module.finrank (ZMod 2) R3 ≤ 3 := by
      classical
      calc Module.finrank (ZMod 2) R3
          ≤ ({r0, rInf, r1} : Finset (BoolANF (Fin 6))).card := by
            simpa [R3, Finset.coe_insert, Finset.coe_singleton] using
              finrank_span_le_card (R := ZMod 2) ({r0, rInf, r1} : Set (BoolANF (Fin 6)))
        _ ≤ 3 := by
            refine (Finset.card_insert_le _ _).trans ?_
            exact Nat.succ_le_succ Finset.card_le_two
    have h5le3 : 5 ≤ Module.finrank (ZMod 2) R3 := by
      have hmono := Submodule.finrank_mono hT_le_R3
      rw [finrank_mulTargetSpace] at hmono
      exact hmono
    omega

end PolyMulBase

end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
