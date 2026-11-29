module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Infrastructure for Parity Randomization of Low-Degree `𝔽₂`-Polynomials

This module builds the algebraic and Fourier-analytic primitives underlying the
re-randomization theorem for low-degree `𝔽₂`-polynomials:

- `signZ2`: the character `(-1)^z` for `z : ZMod 2`, with multiplicativity and character
  identification for linear forms `linForm`.
- `derivDir`, `iterDeriv`: directional and iterated derivatives on `BitString n → ZMod 2`,
  degree drop under `lowDegree (ZMod 2) (Fin n)`, and exact expansion of `derivDir (linComb u c)`
  into iterated derivatives of order `1 ≤ #T ≤ d`.
- `mask`, `avgOn`, `phiS`, `deltaS`: coordinate-subset averaging, local energy `Φ_S`, and local
  variance `Δ_S`, with Fourier representation, Parseval bounds, and seminorm subadditivity.
- `phiS_sq_le_expect_phiS_derivDir`: the subspace-derivative Cauchy–Schwarz inequality
  `Φ_S(F)² ≤ 𝔼_c Φ_S(F · (F ∘ T_{linComb u c}))` for every linear family `u : Fin ℓ → BitString n`.
- `InSubspaceBall`: the `ℓ₁`-ball `B(W, r)` of linear combinations of characters of polynomials in
  a subspace `W`, closed under multiplication with controlled `L∞`, `L₂`, and `Δ_S` norms.
-/

open scoped BigOperators
open Cslib Cslib.BitString Finset

namespace CslibFrontier.Foundations.BooleanAnalysis

public section

/-! ### Characters of `ZMod 2`-valued functions -/

/-- The real sign `(-1)^z` associated with `z : ZMod 2`: `1` at `0` and `-1` at `1`. -/
@[expose] def signZ2 (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- The sign function `x ↦ (-1)^{f(x)}` of an `𝔽₂`-valued function `f`. -/
@[expose] def charZ2 {n : ℕ} (f : BitString n → ZMod 2) : BitString n → ℝ :=
  fun x => signZ2 (f x)

/-- The bias `𝔼_x (-1)^{f(x)}` of an `𝔽₂`-valued function `f`. -/
noncomputable def biasZ2 {n : ℕ} (f : BitString n → ZMod 2) : ℝ :=
  𝔼 x : BitString n, charZ2 f x

@[simp] theorem signZ2_zero : signZ2 0 = 1 := by
  simp [signZ2]

@[simp] theorem signZ2_one : signZ2 1 = -1 := by
  simp [signZ2]

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [signZ2, CharTwo.add_self_eq_zero]

theorem signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]

theorem signZ2_sq (a : ZMod 2) : signZ2 a ^ 2 = 1 := by
  rw [sq, signZ2_mul_self]

theorem abs_signZ2 (a : ZMod 2) : |signZ2 a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]

theorem signZ2_bitVal (b : Bool) : signZ2 (bitVal (ZMod 2) b) = signVal b := by
  cases b <;> norm_num [signZ2, bitVal, signVal]

theorem signZ2_sum {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    signZ2 (∑ i ∈ s, g i) = ∏ i ∈ s, signZ2 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, signZ2_add, ih]

theorem charZ2_add {n : ℕ} (f g : BitString n → ZMod 2) (x : BitString n) :
    charZ2 (f + g) x = charZ2 f x * charZ2 g x :=
  signZ2_add (f x) (g x)

theorem charZ2_zero {n : ℕ} (x : BitString n) : charZ2 (0 : BitString n → ZMod 2) x = 1 :=
  signZ2_zero

theorem charZ2_sq {n : ℕ} (f : BitString n → ZMod 2) (x : BitString n) :
    charZ2 f x ^ 2 = 1 :=
  signZ2_sq (f x)

theorem abs_charZ2 {n : ℕ} (f : BitString n → ZMod 2) (x : BitString n) :
    |charZ2 f x| = 1 :=
  abs_signZ2 (f x)

theorem fourierCoeff_charZ2_empty {n : ℕ} (f : BitString n → ZMod 2) :
    BitString.fourierCoeff (charZ2 f) ∅ = biasZ2 f :=
  fourierCoeff_empty (charZ2 f)

/-- The linear form `x ↦ ∑ i ∈ T, x_i` over `ZMod 2`. -/
@[expose] def linForm {n : ℕ} (T : Finset (Fin n)) (x : BitString n) : ZMod 2 :=
  ∑ i ∈ T, bitVal (ZMod 2) (x i)

theorem linForm_mem_lowDegree {n : ℕ} (T : Finset (Fin n)) :
    linForm T ∈ lowDegree (ZMod 2) (Fin n) 1 := by
  have hfun : linForm T = ∑ i ∈ T, (fun x : BitString n => bitVal (ZMod 2) (x i)) := by
    funext x; simp [linForm]
  rw [hfun]
  exact sum_mem_lowDegree T (fun i _ => bitVal_mem_lowDegree i)

theorem charZ2_linForm {n : ℕ} (T : Finset (Fin n)) (x : BitString n) :
    charZ2 (linForm T) x = chi ℝ T x := by
  rw [charZ2, linForm, signZ2_sum, chi_eq_prod_signVal]
  exact prod_congr rfl fun i _ => signZ2_bitVal (x i)

theorem biasZ2_add_linForm {n : ℕ} (f : BitString n → ZMod 2) (T : Finset (Fin n)) :
    biasZ2 (f + linForm T) = BitString.fourierCoeff (charZ2 f) T := by
  simp only [biasZ2, BitString.fourierCoeff, charZ2_add, charZ2_linForm]

theorem biasZ2_comp_add {n : ℕ} (f : BitString n → ZMod 2) (x : BitString n) :
    𝔼 v : BitString n, charZ2 f (x + v) = biasZ2 f :=
  Fintype.expect_equiv (Equiv.addLeft x) (fun v => charZ2 f (x + v)) (charZ2 f) fun _ => rfl

theorem sum_fourierCoeff_sq_charZ2 {n : ℕ} (f : BitString n → ZMod 2) :
    ∑ T : Finset (Fin n), BitString.fourierCoeff (charZ2 f) T ^ 2 = 1 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  simp only [charZ2_sq]
  exact expect_const univ_nonempty 1

theorem bitVal_zmod2_add (a b : Bool) :
    bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

/-! ### Directional derivatives, linear combinations, and iterated derivatives -/

/-- The directional derivative `D_v f(x) = f(x + v) + f(x)` over `𝔽₂`. -/
@[expose] def derivDir {n : ℕ} (v : BitString n) (f : BitString n → ZMod 2) :
    BitString n → ZMod 2 :=
  fun x => f (x + v) + f x

theorem derivDir_zero {n : ℕ} (f : BitString n → ZMod 2) : derivDir 0 f = 0 := by
  funext x
  simp [derivDir, CharTwo.add_self_eq_zero]

theorem derivDir_add_fun {n : ℕ} (v : BitString n) (f g : BitString n → ZMod 2) :
    derivDir v (f + g) = derivDir v f + derivDir v g := by
  funext x
  simp only [derivDir, Pi.add_apply]
  ring

theorem derivDir_smul_fun {n : ℕ} (v : BitString n) (c : ZMod 2) (f : BitString n → ZMod 2) :
    derivDir v (c • f) = c • derivDir v f := by
  funext x
  simp only [derivDir, Pi.smul_apply, smul_eq_mul]
  ring

theorem charZ2_derivDir {n : ℕ} (v : BitString n) (f : BitString n → ZMod 2) (x : BitString n) :
    charZ2 (derivDir v f) x = charZ2 f (x + v) * charZ2 f x :=
  signZ2_add (f (x + v)) (f x)

/-- Taking a directional derivative drops the `𝔽₂`-degree by `1` (and annihilates degree `0`). -/
theorem derivDir_mem_lowDegree {n d : ℕ} (v : BitString n) {f : BitString n → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    (if d = 0 then derivDir v f = 0 else derivDir v f ∈ lowDegree (ZMod 2) (Fin n) (d - 1)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨M, hM, rfl⟩
    have hM' : #M ≤ d := hM
    split_ifs with hd0
    · subst hd0
      have hMe : M = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hM')
      subst hMe
      funext x
      simp [derivDir, CharTwo.add_self_eq_zero]
    · have hexp : derivDir v (monomial (ZMod 2) M) =
          ∑ T ∈ M.powerset.erase M, (monomial (ZMod 2) (M \ T) v) • monomial (ZMod 2) T := by
        funext x
        simp only [derivDir, monomial, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hprod : ∏ i ∈ M, bitVal (ZMod 2) (x i + v i) =
            ∑ T ∈ M.powerset, (∏ i ∈ T, bitVal (ZMod 2) (x i)) *
              (∏ i ∈ M \ T, bitVal (ZMod 2) (v i)) := by
          have h1 : ∏ i ∈ M, bitVal (ZMod 2) (x i + v i) =
              ∏ i ∈ M, (bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (v i)) :=
            prod_congr rfl fun i _ => bitVal_zmod2_add (x i) (v i)
          rw [h1, Finset.prod_add]
        rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self M)]
        simp only [Finset.sdiff_self, prod_empty, mul_one]
        rw [add_assoc, add_comm (∑ T ∈ M.powerset.erase M, _), ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
        exact sum_congr rfl fun T _ => mul_comm _ _
      rw [hexp]
      refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
      have hTsub : T ⊆ M := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
      have hTne : T ≠ M := Finset.ne_of_mem_erase hT
      have hTlt : #T < #M := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
      omega
  | zero =>
    split_ifs
    · funext x; simp [derivDir]
    · have h0 : derivDir v (0 : BitString n → ZMod 2) = 0 := by funext x; simp [derivDir]
      rw [h0]
      exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    split_ifs with hd0
    · simp only [hd0, ↓reduceIte] at ih₁ ih₂
      rw [derivDir_add_fun, ih₁, ih₂, add_zero]
    · simp only [hd0, ↓reduceIte] at ih₁ ih₂
      rw [derivDir_add_fun]
      exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    split_ifs with hd0
    · simp only [hd0, ↓reduceIte] at ih
      rw [derivDir_smul_fun, ih, smul_zero]
    · simp only [hd0, ↓reduceIte] at ih
      rw [derivDir_smul_fun]
      exact Submodule.smul_mem _ c ih

/-- Linear combination `∑ j ∈ T, u j` of bit strings in `BitString n`. -/
@[expose] def finsetSum {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ)) : BitString n :=
  ∑ j ∈ T, u j

/-- Linear combination `∑ j, if c j then u j else 0` indexed by a bit mask `c : BitString ℓ`. -/
@[expose] def linComb {ℓ n : ℕ} (u : Fin ℓ → BitString n) (c : BitString ℓ) : BitString n :=
  ∑ j : Fin ℓ, if c j then u j else 0

theorem linComb_zero {ℓ n : ℕ} (u : Fin ℓ → BitString n) : linComb u 0 = 0 := by
  simp [linComb, Bool.zero_eq_false]

theorem linComb_add {ℓ n : ℕ} (u : Fin ℓ → BitString n) (c₁ c₂ : BitString ℓ) :
    linComb u (c₁ + c₂) = linComb u c₁ + linComb u c₂ := by
  simp only [linComb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : (if (c₁ + c₂) j = true then u j else 0) =
      (if c₁ j = true then u j else 0) + (if c₂ j = true then u j else 0) := by
    change (if xor (c₁ j) (c₂ j) = true then u j else 0) = _
    cases c₁ j <;> cases c₂ j <;> simp
  exact hterm

theorem linComb_eq_finsetSum {ℓ n : ℕ} (u : Fin ℓ → BitString n) (c : BitString ℓ) :
    linComb u c = finsetSum u (Finset.univ.filter fun j => c j = true) := by
  simp [linComb, finsetSum, Finset.sum_filter]

/-- Closed-form iterated directional derivative `D_T f(x) = ∑_{U ⊆ T} f(x + ∑_{j ∈ U} u_j)`. -/
@[expose] def iterDeriv {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ))
    (f : BitString n → ZMod 2) : BitString n → ZMod 2 :=
  fun x => ∑ U ∈ T.powerset, f (x + finsetSum u U)

theorem iterDeriv_empty {ℓ n : ℕ} (u : Fin ℓ → BitString n) (f : BitString n → ZMod 2) :
    iterDeriv u ∅ f = f := by
  funext x
  simp [iterDeriv, finsetSum]

theorem iterDeriv_insert {ℓ n : ℕ} (u : Fin ℓ → BitString n) {a : Fin ℓ} {T : Finset (Fin ℓ)}
    (ha : a ∉ T) (f : BitString n → ZMod 2) :
    iterDeriv u (insert a T) f = derivDir (u a) (iterDeriv u T f) := by
  funext x
  have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun U hU₁ hU₂ => by
      rcases Finset.mem_image.mp hU₂ with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a V))
  have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset (Fin ℓ))) := by
    intro V₁ hV₁ V₂ hV₂ hEq
    have ha₁ : a ∉ V₁ := fun h => ha (Finset.mem_powerset.mp hV₁ h)
    have ha₂ : a ∉ V₂ := fun h => ha (Finset.mem_powerset.mp hV₂ h)
    ext j
    by_cases hj : j = a
    · subst hj; simp [ha₁, ha₂]
    · have := Finset.ext_iff.mp hEq j
      simpa [Finset.mem_insert, hj] using this
  simp only [iterDeriv, derivDir, Finset.powerset_insert]
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun V hV => ?_
  have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
  simp only [finsetSum, Finset.sum_insert haV]
  congr 1
  abel

theorem iterDeriv_add_fun {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ))
    (f g : BitString n → ZMod 2) :
    iterDeriv u T (f + g) = iterDeriv u T f + iterDeriv u T g := by
  funext x
  simp only [iterDeriv, Pi.add_apply, Finset.sum_add_distrib]

theorem iterDeriv_smul_fun {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ))
    (c : ZMod 2) (f : BitString n → ZMod 2) :
    iterDeriv u T (c • f) = c • iterDeriv u T f := by
  funext x
  simp only [iterDeriv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Iterated directional derivative as a `ZMod 2`-linear map. -/
def iterDerivLinear {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ)) :
    (BitString n → ZMod 2) →ₗ[ZMod 2] (BitString n → ZMod 2) where
  toFun := iterDeriv u T
  map_add' := iterDeriv_add_fun u T
  map_smul' := iterDeriv_smul_fun u T

theorem iterDerivLinear_apply {ℓ n : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ))
    (f : BitString n → ZMod 2) :
    iterDerivLinear u T f = iterDeriv u T f := by
  rfl

/-- Iterated derivative of order `#T ≤ d` lowers degree to `d - #T`, and order `> d` vanishes. -/
theorem iterDeriv_mem_lowDegree {ℓ n d : ℕ} (u : Fin ℓ → BitString n) (T : Finset (Fin ℓ))
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    if #T ≤ d then iterDeriv u T f ∈ lowDegree (ZMod 2) (Fin n) (d - #T)
    else iterDeriv u T f = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, iterDeriv_empty]
    exact hf
  | insert a T ha ih =>
    rw [iterDeriv_insert u ha, card_insert_of_notMem ha]
    by_cases hT : #T ≤ d
    · simp only [hT, ↓reduceIte] at ih
      by_cases hTd : #T + 1 ≤ d
      · simp only [hTd, ↓reduceIte]
        have hne : d - #T ≠ 0 := by omega
        have hdrop := derivDir_mem_lowDegree (u a) ih
        simp only [hne, ↓reduceIte] at hdrop
        simpa [Nat.sub_sub] using hdrop
      · simp only [hTd, ↓reduceIte]
        have heq : d - #T = 0 := by omega
        have hdrop := derivDir_mem_lowDegree (u a) ih
        simp only [heq, ↓reduceIte] at hdrop
        exact hdrop
    · simp only [hT, ↓reduceIte] at ih
      have hTd : ¬ (#T + 1 ≤ d) := by omega
      simp only [hTd, ↓reduceIte, ih]
      funext x; simp [derivDir]

theorem iterDeriv_eq_zero_of_card_gt {ℓ n d : ℕ} (u : Fin ℓ → BitString n) {T : Finset (Fin ℓ)}
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) (hT : d < #T) :
    iterDeriv u T f = 0 := by
  have h := iterDeriv_mem_lowDegree u T hf
  simp only [Nat.not_le.mpr hT, ↓reduceIte] at h
  exact h

/-- Key expansion identity: `D_{∑_{j ∈ A} u_j} f = ∑_{∅ ≠ T ⊆ A} iterDeriv u T f`. -/
theorem sum_iterDeriv_eq_derivDir {ℓ n : ℕ} (u : Fin ℓ → BitString n) (A : Finset (Fin ℓ))
    (f : BitString n → ZMod 2) :
    ∑ T ∈ A.powerset.erase ∅, iterDeriv u T f = derivDir (finsetSum u A) f := by
  induction A using Finset.induction_on with
  | empty =>
    simp [finsetSum, derivDir_zero]
  | insert a A ha ih =>
    have hsplit : (insert a A).powerset.erase ∅ =
        (A.powerset.erase ∅) ∪ (A.powerset.image (insert a)) := by
      ext T
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_image,
        Finset.powerset_insert]
      constructor
      · rintro ⟨hTne, hT | ⟨V, hVA, rfl⟩⟩
        · exact Or.inl ⟨hTne, hT⟩
        · exact Or.inr ⟨V, hVA, rfl⟩
      · rintro (⟨hTne, hT⟩ | ⟨V, hVA, rfl⟩)
        · exact ⟨hTne, Or.inl hT⟩
        · exact ⟨Finset.insert_ne_empty a V, Or.inr ⟨V, hVA, rfl⟩⟩
    have hdisj : Disjoint (A.powerset.erase ∅) (A.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT₁) (Finset.mem_insert_self a V))
    have hinj : Set.InjOn (insert a) (A.powerset : Set (Finset (Fin ℓ))) := by
      intro V₁ hV₁ V₂ hV₂ hEq
      have ha₁ : a ∉ V₁ := fun h => ha (Finset.mem_powerset.mp hV₁ h)
      have ha₂ : a ∉ V₂ := fun h => ha (Finset.mem_powerset.mp hV₂ h)
      ext j
      by_cases hj : j = a
      · subst hj; simp [ha₁, ha₂]
      · have := Finset.ext_iff.mp hEq j
        simpa [Finset.mem_insert, hj] using this
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_image hinj]
    have himg : ∑ V ∈ A.powerset, iterDeriv u (insert a V) f =
        derivDir (u a) f + derivDir (u a) (∑ V ∈ A.powerset.erase ∅, iterDeriv u V f) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)]
      have h1 : iterDeriv u (insert a ∅) f = derivDir (u a) f := by
        rw [iterDeriv_insert u (Finset.notMem_empty a), iterDeriv_empty]
      have h2 : ∑ V ∈ A.powerset.erase ∅, iterDeriv u (insert a V) f =
          derivDir (u a) (∑ V ∈ A.powerset.erase ∅, iterDeriv u V f) := by
        have hstep : ∀ V ∈ A.powerset.erase ∅,
            iterDeriv u (insert a V) f = derivDir (u a) (iterDeriv u V f) := fun V hV =>
          iterDeriv_insert u (fun h => ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hV) h)) f
        rw [Finset.sum_congr rfl hstep]
        funext x
        simp only [derivDir, Finset.sum_apply, Finset.sum_add_distrib]
      rw [h1, h2]
    rw [himg, ih]
    funext x
    simp only [derivDir, finsetSum, Finset.sum_insert ha, Pi.add_apply]
    have hx : x + (u a + ∑ j ∈ A, u j) = x + u a + ∑ j ∈ A, u j := by abel
    rw [hx]
    have hcancel : f (x + ∑ j ∈ A, u j) + f (x + ∑ j ∈ A, u j) = 0 := CharTwo.add_self_eq_zero _
    have hcancel2 : f x + f x = 0 := CharTwo.add_self_eq_zero _
    calc
      (f (x + ∑ j ∈ A, u j) + f x) + ((f (x + u a) + f x) +
          ((f (x + u a + ∑ j ∈ A, u j) + f (x + u a)) + (f (x + ∑ j ∈ A, u j) + f x)))
          = f (x + u a + ∑ j ∈ A, u j) + f x +
              (f (x + ∑ j ∈ A, u j) + f (x + ∑ j ∈ A, u j)) +
              (f x + f x) + (f (x + u a) + f (x + u a)) := by ring
      _ = f (x + u a + ∑ j ∈ A, u j) + f x := by
            rw [hcancel, hcancel2, CharTwo.add_self_eq_zero]; ring

/-- For `f ∈ lowDegree (ZMod 2) (Fin n) d`, `D_{linComb u c} f` lies in the span of
`iterDeriv u T f` over `1 ≤ #T ≤ d`. -/
theorem derivDir_linComb_mem_span {ℓ n d : ℕ} (u : Fin ℓ → BitString n) (c : BitString ℓ)
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    derivDir (linComb u c) f ∈
      Submodule.span (ZMod 2)
        ((Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d).image
          (fun T => iterDeriv u T f) : Set (BitString n → ZMod 2)) := by
  rw [linComb_eq_finsetSum, ← sum_iterDeriv_eq_derivDir]
  refine Submodule.sum_mem _ fun T hT => ?_
  by_cases hTd : #T ≤ d
  · refine Submodule.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨T, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (Finset.ne_of_mem_erase hT)), hTd⟩, rfl⟩
  · rw [iterDeriv_eq_zero_of_card_gt u hf (Nat.lt_of_not_le hTd)]
    exact Submodule.zero_mem _

/-! ### Masking, coordinate averaging `avgOn`, `phiS`, and `deltaS` -/

/-- Project `z : BitString n` onto coordinates in `S` (zeroing coordinates outside `S`). -/
@[expose] def mask {n : ℕ} (S : Finset (Fin n)) (z : BitString n) : BitString n :=
  fun i => if i ∈ S then z i else false

theorem mask_add {n : ℕ} (S : Finset (Fin n)) (z₁ z₂ : BitString n) :
    mask S (z₁ + z₂) = mask S z₁ + mask S z₂ := by
  funext i
  by_cases hi : i ∈ S <;> simp [mask, hi, Bool.zero_eq_false]

theorem mask_zero {n : ℕ} (S : Finset (Fin n)) : mask S 0 = 0 := by
  funext i
  by_cases hi : i ∈ S <;> simp [mask, hi, Bool.zero_eq_false]

/-- Average of `F : BitString n → ℝ` over the coordinates in `S`, keeping `Sᶜ` fixed to `x`. -/
noncomputable def avgOn {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) (x : BitString n) : ℝ :=
  𝔼 z : BitString n, F (x + mask S z)

/-- The `S`-local second moment `Φ_S(F) = 𝔼_x (avgOn S F x)²`. -/
noncomputable def phiS {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) : ℝ :=
  𝔼 x : BitString n, avgOn S F x ^ 2

/-- The `S`-local variance `Δ_S(F) = 𝔼_x (avgOn S F x - 𝔼 F)²`. -/
noncomputable def deltaS {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) : ℝ :=
  𝔼 x : BitString n, (avgOn S F x - 𝔼 y : BitString n, F y) ^ 2

theorem avgOn_eq_expect_piecewise {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ)
    (x : BitString n) :
    avgOn S F x = 𝔼 z : BitString n, F (S.piecewise z x) := by
  let e : BitString n ≃ BitString n :=
    { toFun := fun z i => if i ∈ S then x i + z i else z i
      invFun := fun z i => if i ∈ S then x i + z i else z i
      left_inv := fun z => by
        funext i
        by_cases hi : i ∈ S
        · simp [hi, ← add_assoc, BooleanRing.add_self]
        · simp [hi]
      right_inv := fun z => by
        funext i
        by_cases hi : i ∈ S
        · simp [hi, ← add_assoc, BooleanRing.add_self]
        · simp [hi] }
  refine Fintype.expect_equiv e _ _ fun z => ?_
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [e, mask, Finset.piecewise, hi]
  · simp [mask, Finset.piecewise, hi, Bool.zero_eq_false]

theorem avgOn_add {n : ℕ} (S : Finset (Fin n)) (F G : BitString n → ℝ) (x : BitString n) :
    avgOn S (fun y => F y + G y) x = avgOn S F x + avgOn S G x := by
  simp only [avgOn, expect_add_distrib]

theorem avgOn_const_mul {n : ℕ} (S : Finset (Fin n)) (c : ℝ) (F : BitString n → ℝ)
    (x : BitString n) :
    avgOn S (fun y => c * F y) x = c * avgOn S F x := by
  simp only [avgOn, mul_expect]

theorem expect_avgOn {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    𝔼 x : BitString n, avgOn S F x = 𝔼 x : BitString n, F x := by
  simp only [avgOn]
  rw [expect_comm]
  have hinner : ∀ z : BitString n, 𝔼 x : BitString n, F (x + mask S z) = 𝔼 x : BitString n, F x :=
    fun z => Fintype.expect_equiv (Equiv.addRight (mask S z)) _ _ (fun _ => rfl)
  simp only [hinner, expect_const univ_nonempty]

theorem deltaS_const {n : ℕ} (S : Finset (Fin n)) (c : ℝ) :
    deltaS S (fun _ => c) = 0 := by
  simp [deltaS, avgOn, expect_const univ_nonempty]

theorem card_filter_avgOn_sub_le_deltaS {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    (#(Finset.univ.filter fun x : BitString n =>
        c ≤ |avgOn S F x - 𝔼 y : BitString n, F y|) : ℝ) / (2 : ℝ) ^ n * c ^ 2 ≤
      deltaS S F := by
  classical
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  conv_rhs => rw [deltaS, Fintype.expect_eq_sum_div_card, hcard]
  rw [div_mul_eq_mul_div]
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  refine div_le_div_of_nonneg_right ?_ hpow_nn
  let bad : Finset (BitString n) :=
    Finset.univ.filter fun x : BitString n => c ≤ |avgOn S F x - 𝔼 y : BitString n, F y|
  calc
    (#bad : ℝ) * c ^ 2 = ∑ _x ∈ bad, c ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, (avgOn S F x - 𝔼 y : BitString n, F y) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hge := (Finset.mem_filter.mp hx).2
          have habs := abs_nonneg (avgOn S F x - 𝔼 y : BitString n, F y)
          have hsq := sq_le_sq' (by linarith) hge
          rwa [sq_abs] at hsq
    _ ≤ ∑ x : BitString n, (avgOn S F x - 𝔼 y : BitString n, F y) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Fourier coefficients of `avgOn S F`: keep `T` disjoint from `S`, zero out all others. -/
theorem fourierCoeff_avgOn {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ)
    (T : Finset (Fin n)) :
    BitString.fourierCoeff (avgOn S F) T =
      if Disjoint T S then BitString.fourierCoeff F T else 0 := by
  simp only [BitString.fourierCoeff, avgOn]
  have hcomm : (𝔼 x : BitString n, (𝔼 z : BitString n, F (x + mask S z)) * chi ℝ T x) =
      𝔼 z : BitString n, 𝔼 x : BitString n, F (x + mask S z) * chi ℝ T x := by
    simp_rw [expect_mul]
    exact Finset.expect_comm _ _ _
  rw [hcomm]
  have hshift : ∀ z : BitString n,
      (𝔼 x : BitString n, F (x + mask S z) * chi ℝ T x) =
        chi ℝ T (mask S z) * BitString.fourierCoeff F T := fun z => by
    rw [BitString.fourierCoeff, mul_expect]
    refine Fintype.expect_equiv (Equiv.addRight (mask S z)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, chi_add]
    linear_combination (-(F (x + mask S z) * chi ℝ T x)) * chi_mul_self (R := ℝ) T (mask S z)
  simp_rw [hshift, ← expect_mul]
  have hchi : ∀ z : BitString n, chi ℝ T (mask S z) = chi ℝ (T ∩ S) z := fun z => by
    simp only [chi, mask]
    rw [← prod_filter_mul_prod_filter_not T (fun i => i ∈ S)]
    have h1 : ∏ i ∈ T.filter (fun i => i ∈ S), (-1 : ℝ) ^ (if i ∈ S then z i else false).toNat =
        ∏ i ∈ T ∩ S, (-1 : ℝ) ^ (z i).toNat := by
      have hf : T.filter (fun i => i ∈ S) = T ∩ S := by ext i; simp
      rw [hf]
      exact prod_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
    have h2 : ∏ i ∈ T.filter (fun i => i ∉ S),
        (-1 : ℝ) ^ (if i ∈ S then z i else false).toNat = 1 :=
      prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  simp_rw [hchi, expect_chi]
  by_cases hdisj : Disjoint T S
  · simp [hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj, BitString.fourierCoeff]
  · have hne : T ∩ S ≠ ∅ := fun h => hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
    simp [hdisj, hne]

/-- Fourier characterization of `Φ_S(F)`: sum of squared Fourier coefficients disjoint from `S`. -/
theorem phiS_eq_sum_fourierCoeff_sq {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    phiS S F = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint T S),
      BitString.fourierCoeff F T ^ 2 := by
  rw [phiS, expect_sq_eq_sum_fourierCoeff_sq]
  simp only [fourierCoeff_avgOn]
  have hsq : ∀ T : Finset (Fin n),
      (if Disjoint T S then BitString.fourierCoeff F T else 0) ^ 2 =
        if Disjoint T S then BitString.fourierCoeff F T ^ 2 else 0 := fun T => by
    split_ifs <;> simp
  simp_rw [hsq]
  rw [← Finset.sum_filter]

/-- Fourier characterization of `Δ_S(F)`: sum of squared nonempty coefficients disjoint from `S`. -/
theorem deltaS_eq_sum_fourierCoeff_sq {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    deltaS S F = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ≠ ∅ ∧ Disjoint T S),
      BitString.fourierCoeff F T ^ 2 := by
  rw [deltaS, expect_sq_eq_sum_fourierCoeff_sq]
  have hfc : ∀ T : Finset (Fin n),
      BitString.fourierCoeff (fun x => avgOn S F x - 𝔼 y : BitString n, F y) T =
        if T ≠ ∅ ∧ Disjoint T S then BitString.fourierCoeff F T else 0 := fun T => by
    rw [fourierCoeff_sub, fourierCoeff_avgOn, fourierCoeff_const]
    by_cases hT : T = ∅
    · subst hT
      simp [fourierCoeff_empty]
    · simp [hT]
  simp_rw [hfc]
  have hsq : ∀ T : Finset (Fin n),
      (if T ≠ ∅ ∧ Disjoint T S then BitString.fourierCoeff F T else 0) ^ 2 =
        if T ≠ ∅ ∧ Disjoint T S then BitString.fourierCoeff F T ^ 2 else 0 := fun T => by
    split_ifs <;> simp
  simp_rw [hsq]
  rw [← Finset.sum_filter]

theorem phiS_eq_deltaS_add_sq_expect {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    phiS S F = deltaS S F + (𝔼 x : BitString n, F x) ^ 2 := by
  rw [phiS_eq_sum_fourierCoeff_sq, deltaS_eq_sum_fourierCoeff_sq]
  have hmem : (∅ : Finset (Fin n)) ∈
      Finset.univ.filter (fun T : Finset (Fin n) => Disjoint T S) := by simp
  rw [← Finset.add_sum_erase _ _ hmem, fourierCoeff_empty, add_comm]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext T
  simp [and_comm]

theorem deltaS_nonneg {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    0 ≤ deltaS S F :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem phiS_nonneg {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    0 ≤ phiS S F :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem deltaS_le_phiS {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    deltaS S F ≤ phiS S F := by
  rw [phiS_eq_deltaS_add_sq_expect]
  linarith [sq_nonneg (𝔼 x : BitString n, F x)]

theorem deltaS_le_expect_sq {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    deltaS S F ≤ 𝔼 x : BitString n, F x ^ 2 := by
  rw [deltaS_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem deltaS_mono {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) (F : BitString n → ℝ) :
    deltaS S₂ F ≤ deltaS S₁ F := by
  rw [deltaS_eq_sum_fourierCoeff_sq, deltaS_eq_sum_fourierCoeff_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  exact ⟨hT.1, Disjoint.mono_right hS hT.2⟩

/-- Cauchy–Schwarz for uniform expectations on a finite type:
`(𝔼 a * b)² ≤ (𝔼 a²) * (𝔼 b²)`. -/
theorem sq_expect_mul_le {α : Type*} [Fintype α] [Nonempty α] (a b : α → ℝ) :
    (𝔼 x : α, a x * b x) ^ 2 ≤ (𝔼 x : α, a x ^ 2) * (𝔼 x : α, b x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) a b
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- Jensen's inequality for squares: `(𝔼 a)² ≤ 𝔼 (a²)`. -/
theorem sq_expect_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (a : α → ℝ) :
    (𝔼 x : α, a x) ^ 2 ≤ 𝔼 x : α, a x ^ 2 := by
  have h := sq_expect_mul_le a (fun _ => (1 : ℝ))
  simpa [expect_const univ_nonempty] using h

/-- `L₂` triangle inequality for uniform expectations. -/
theorem sqrt_expect_sq_add_le {α : Type*} [Fintype α] [Nonempty α] (a b : α → ℝ) :
    Real.sqrt (𝔼 x : α, (a x + b x) ^ 2) ≤
      Real.sqrt (𝔼 x : α, a x ^ 2) + Real.sqrt (𝔼 x : α, b x ^ 2) := by
  have ha : 0 ≤ 𝔼 x : α, a x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ 𝔼 x : α, b x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hcs : 𝔼 x : α, a x * b x ≤ Real.sqrt (𝔼 x : α, a x ^ 2) * Real.sqrt (𝔼 x : α, b x ^ 2) := by
    calc
      𝔼 x : α, a x * b x ≤ |𝔼 x : α, a x * b x| := le_abs_self _
      _ = Real.sqrt ((𝔼 x : α, a x * b x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((𝔼 x : α, a x ^ 2) * (𝔼 x : α, b x ^ 2)) :=
            Real.sqrt_le_sqrt (sq_expect_mul_le a b)
      _ = Real.sqrt (𝔼 x : α, a x ^ 2) * Real.sqrt (𝔼 x : α, b x ^ 2) := Real.sqrt_mul ha _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hexp : (𝔼 x : α, (a x + b x) ^ 2) =
      (𝔼 x : α, a x ^ 2) + 2 * (𝔼 x : α, a x * b x) + (𝔼 x : α, b x ^ 2) := by
    have hpt : ∀ x : α, (a x + b x) ^ 2 = a x ^ 2 + 2 * (a x * b x) + b x ^ 2 := fun x => by ring
    simp_rw [hpt, expect_add_distrib, ← mul_expect]
  rw [hexp]
  have hsq : (Real.sqrt (𝔼 x : α, a x ^ 2) + Real.sqrt (𝔼 x : α, b x ^ 2)) ^ 2 =
      (𝔼 x : α, a x ^ 2) + 2 * (Real.sqrt (𝔼 x : α, a x ^ 2) * Real.sqrt (𝔼 x : α, b x ^ 2)) +
        (𝔼 x : α, b x ^ 2) := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    nlinarith
  linarith

/-- Seminorm subadditivity of `√(Δ_S)`. -/
theorem sqrt_deltaS_add_le {n : ℕ} (S : Finset (Fin n)) (F G : BitString n → ℝ) :
    Real.sqrt (deltaS S (fun x => F x + G x)) ≤
      Real.sqrt (deltaS S F) + Real.sqrt (deltaS S G) := by
  have hpt : ∀ x : BitString n,
      (avgOn S (fun y => F y + G y) x - 𝔼 y : BitString n, (F y + G y)) =
        (avgOn S F x - 𝔼 y : BitString n, F y) + (avgOn S G x - 𝔼 y : BitString n, G y) := by
    intro x
    rw [avgOn_add, expect_add_distrib]
    ring
  simpa only [deltaS, hpt] using sqrt_expect_sq_add_le
    (fun x => avgOn S F x - 𝔼 y : BitString n, F y)
    (fun x => avgOn S G x - 𝔼 y : BitString n, G y)

theorem sqrt_deltaS_const_mul {n : ℕ} (S : Finset (Fin n)) (c : ℝ) (F : BitString n → ℝ) :
    Real.sqrt (deltaS S (fun x => c * F x)) = |c| * Real.sqrt (deltaS S F) := by
  have hpt : ∀ x : BitString n,
      (avgOn S (fun y => c * F y) x - 𝔼 y : BitString n, c * F y) ^ 2 =
        c ^ 2 * (avgOn S F x - 𝔼 y : BitString n, F y) ^ 2 := by
    intro x
    rw [avgOn_const_mul, ← mul_expect]
    ring
  rw [deltaS, deltaS]
  simp_rw [hpt]
  rw [← mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem sqrt_deltaS_sum_le {α : Type*} {n : ℕ} (S : Finset (Fin n)) (s : Finset α)
    (F : α → BitString n → ℝ) :
    Real.sqrt (deltaS S (fun x => ∑ i ∈ s, F i x)) ≤ ∑ i ∈ s, Real.sqrt (deltaS S (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [deltaS, avgOn]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) =
        fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (sqrt_deltaS_add_le S (F a) _).trans (add_le_add_right ih _)

/-! ### The subspace-derivative Cauchy–Schwarz inequality -/

/-- Exact identity for `Φ_S` of a multiplicative translate `x ↦ F(x) F(x + v)`. -/
theorem phiS_mul_translate {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) (v : BitString n) :
    phiS S (fun x => F x * F (x + v)) =
      𝔼 w : BitString n, 𝔼 x : BitString n,
        (F x * F (x + mask S w)) * (F (x + v) * F (x + v + mask S w)) := by
  simp only [phiS, avgOn]
  have hsq : ∀ x : BitString n,
      (𝔼 z : BitString n, F (x + mask S z) * F (x + mask S z + v)) ^ 2 =
        𝔼 z : BitString n, 𝔼 z' : BitString n,
          (F (x + mask S z) * F (x + mask S z + v)) *
            (F (x + mask S z') * F (x + mask S z' + v)) := by
    intro x
    rw [sq, expect_mul]
    refine expect_congr rfl fun z _ => ?_
    rw [mul_expect]
  simp_rw [hsq]
  have hsub : ∀ x z : BitString n,
      (𝔼 z' : BitString n,
          (F (x + mask S z) * F (x + mask S z + v)) *
            (F (x + mask S z') * F (x + mask S z' + v))) =
        𝔼 w : BitString n,
          (F (x + mask S z) * F (x + mask S z + mask S w)) *
            (F (x + mask S z + v) * F (x + mask S z + v + mask S w)) := by
    intro x z
    refine Fintype.expect_equiv (Equiv.addLeft z) _ _ fun w => ?_
    have hz : z + (z + w) = w := by
      funext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases z i <;> cases w i <;> rfl
    have h1 : x + mask S z + mask S (z + w) = x + mask S w := by
      rw [add_assoc, ← mask_add, hz]
    have h2 : x + mask S z + v + mask S (z + w) = x + mask S w + v := by
      calc
        x + mask S z + v + mask S (z + w) = (x + mask S z + mask S (z + w)) + v := by abel
        _ = x + mask S w + v := by rw [h1]
    simp only [Equiv.coe_addLeft]
    rw [h1, h2]
    ring
  simp_rw [hsub]
  rw [expect_comm]
  have hcomm2 : ∀ z : BitString n,
      (𝔼 x : BitString n, 𝔼 w : BitString n,
        (F (x + mask S z) * F (x + mask S z + mask S w)) *
          (F (x + mask S z + v) * F (x + mask S z + v + mask S w))) =
      𝔼 w : BitString n, 𝔼 x : BitString n,
        (F x * F (x + mask S w)) * (F (x + v) * F (x + v + mask S w)) := by
    intro z
    rw [expect_comm]
    refine expect_congr rfl fun w _ => ?_
    refine Fintype.expect_equiv (Equiv.addRight (mask S z)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
  simp_rw [hcomm2, expect_const univ_nonempty]

/-- Exact representation of `Φ_S(F)` as an expectation over `w` of `𝔼_x [F(x) F(x + mask S w)]`. -/
theorem phiS_eq_expect_mul_mask {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    phiS S F = 𝔼 w : BitString n, 𝔼 x : BitString n, F x * F (x + mask S w) := by
  simp only [phiS, avgOn]
  have hsq : ∀ x : BitString n,
      (𝔼 z : BitString n, F (x + mask S z)) ^ 2 =
        𝔼 z : BitString n, 𝔼 w : BitString n,
          F (x + mask S z) * F (x + mask S z + mask S w) := by
    intro x
    rw [sq, expect_mul]
    refine expect_congr rfl fun z _ => ?_
    rw [mul_expect]
    refine (Fintype.expect_equiv (Equiv.addLeft z) _ _ fun w => ?_).symm
    have h1 : x + mask S (z + w) = x + mask S z + mask S w := by
      rw [mask_add, add_assoc]
    simp only [Equiv.coe_addLeft, h1]
  simp_rw [hsq]
  rw [expect_comm]
  have hinner : ∀ z : BitString n,
      (𝔼 x : BitString n, 𝔼 w : BitString n, F (x + mask S z) * F (x + mask S z + mask S w)) =
        𝔼 w : BitString n, 𝔼 x : BitString n, F x * F (x + mask S w) := by
    intro z
    rw [expect_comm]
    refine expect_congr rfl fun w _ =>
      Fintype.expect_equiv (Equiv.addRight (mask S z)) _ _ fun _ => rfl
  simp_rw [hinner, expect_const univ_nonempty]

/-- **Subspace-derivative Cauchy–Schwarz inequality**: for any function `F : BitString n → ℝ`,
any coordinate subset `S`, and any linear family `u : Fin ℓ → BitString n`,
`Φ_S(F)² ≤ 𝔼_{c : BitString ℓ} Φ_S(x ↦ F(x) F(x + linComb u c))`. -/
theorem phiS_sq_le_expect_phiS_mul_linComb {ℓ n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ)
    (u : Fin ℓ → BitString n) :
    phiS S F ^ 2 ≤
      𝔼 c : BitString ℓ, phiS S (fun x => F x * F (x + linComb u c)) := by
  let ψ : BitString n → BitString n → ℝ := fun w x => F x * F (x + mask S w)
  have hrhs : (𝔼 c : BitString ℓ, phiS S (fun x => F x * F (x + linComb u c))) =
      𝔼 w : BitString n, 𝔼 x : BitString n, (𝔼 c : BitString ℓ, ψ w (x + linComb u c)) ^ 2 := by
    simp_rw [phiS_mul_translate]
    rw [expect_comm]
    refine expect_congr rfl fun w _ => ?_
    have hstep : (𝔼 c : BitString ℓ, 𝔼 x : BitString n, ψ w x * ψ w (x + linComb u c)) =
        𝔼 c' : BitString ℓ, 𝔼 c : BitString ℓ, 𝔼 x : BitString n,
          ψ w (x + linComb u c') * ψ w (x + linComb u c' + linComb u c) := by
      have hconst : ∀ c' : BitString ℓ,
          (𝔼 c : BitString ℓ, 𝔼 x : BitString n,
            ψ w (x + linComb u c') * ψ w (x + linComb u c' + linComb u c)) =
          𝔼 c : BitString ℓ, 𝔼 x : BitString n, ψ w x * ψ w (x + linComb u c) := by
        intro c'
        refine expect_congr rfl fun c _ =>
          Fintype.expect_equiv (Equiv.addRight (linComb u c')) _ _ fun _ => rfl
      simp_rw [hconst, expect_const univ_nonempty]
    rw [hstep]
    have hchg : ∀ c' : BitString ℓ,
        (𝔼 c : BitString ℓ, 𝔼 x : BitString n,
          ψ w (x + linComb u c') * ψ w (x + linComb u c' + linComb u c)) =
        𝔼 c'' : BitString ℓ, 𝔼 x : BitString n,
          ψ w (x + linComb u c') * ψ w (x + linComb u c'') := by
      intro c'
      refine Fintype.expect_equiv (Equiv.addLeft c') _ _ fun c => ?_
      refine expect_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addLeft, linComb_add, add_assoc]
    simp_rw [hchg]
    have hcomm : (𝔼 c' : BitString ℓ, 𝔼 c'' : BitString ℓ, 𝔼 x : BitString n,
          ψ w (x + linComb u c') * ψ w (x + linComb u c'')) =
        𝔼 x : BitString n, 𝔼 c' : BitString ℓ, 𝔼 c'' : BitString ℓ,
          ψ w (x + linComb u c') * ψ w (x + linComb u c'') := by
      rw [Finset.expect_comm]
      have h1 : ∀ c'' : BitString ℓ,
          (𝔼 c' : BitString ℓ, 𝔼 x : BitString n,
            ψ w (x + linComb u c') * ψ w (x + linComb u c'')) =
          𝔼 x : BitString n, 𝔼 c' : BitString ℓ,
            ψ w (x + linComb u c') * ψ w (x + linComb u c'') := fun _ => Finset.expect_comm _ _ _
      simp_rw [h1]
      rw [Finset.expect_comm]
      refine expect_congr rfl fun x _ => Finset.expect_comm _ _ _
    rw [hcomm]
    refine expect_congr rfl fun x _ => ?_
    rw [sq, expect_mul]
    refine expect_congr rfl fun c' _ => ?_
    rw [mul_expect]
  rw [hrhs]
  have h1 : ∀ w : BitString n,
      (𝔼 x : BitString n, ψ w x) ^ 2 ≤
        𝔼 x : BitString n, (𝔼 c : BitString ℓ, ψ w (x + linComb u c)) ^ 2 := by
    intro w
    have hmean : (𝔼 x : BitString n, 𝔼 c : BitString ℓ, ψ w (x + linComb u c)) =
        𝔼 x : BitString n, ψ w x := by
      rw [expect_comm]
      have hsh : ∀ c : BitString ℓ,
          𝔼 x : BitString n, ψ w (x + linComb u c) = 𝔼 x : BitString n, ψ w x := fun c =>
        Fintype.expect_equiv (Equiv.addRight (linComb u c)) _ _ fun _ => rfl
      simp_rw [hsh, expect_const univ_nonempty]
    rw [← hmean]
    exact sq_expect_le_expect_sq (fun x => 𝔼 c : BitString ℓ, ψ w (x + linComb u c))
  calc
    phiS S F ^ 2 = (𝔼 w : BitString n, 𝔼 x : BitString n, ψ w x) ^ 2 := by
      rw [phiS_eq_expect_mul_mask]
    _ ≤ 𝔼 w : BitString n, (𝔼 x : BitString n, ψ w x) ^ 2 :=
      sq_expect_le_expect_sq (fun w => 𝔼 x : BitString n, ψ w x)
    _ ≤ 𝔼 w : BitString n, 𝔼 x : BitString n, (𝔼 c : BitString ℓ, ψ w (x + linComb u c)) ^ 2 :=
      expect_le_expect fun w _ => h1 w

/-- Specialized subspace-derivative bound for `F = charZ2 f`, separating the `c = 0` term. -/
theorem phiS_charZ2_sq_le_derivDir {ℓ n : ℕ} (S : Finset (Fin n)) (f : BitString n → ZMod 2)
    (u : Fin ℓ → BitString n) :
    phiS S (charZ2 f) ^ 2 ≤
      1 / (2 : ℝ) ^ ℓ +
        (1 / (2 : ℝ) ^ ℓ) * ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
          (deltaS S (charZ2 (derivDir (linComb u c) f)) +
            biasZ2 (derivDir (linComb u c) f) ^ 2) := by
  have hmain := phiS_sq_le_expect_phiS_mul_linComb S (charZ2 f) u
  have heq : (𝔼 c : BitString ℓ, phiS S (fun x => charZ2 f x * charZ2 f (x + linComb u c))) =
      𝔼 c : BitString ℓ, phiS S (charZ2 (derivDir (linComb u c) f)) := by
    refine expect_congr rfl fun c _ => ?_
    congr 1
    funext x
    rw [charZ2_derivDir, mul_comm]
  rw [heq] at hmain
  rw [Fintype.expect_eq_sum_div_card] at hmain
  have hcard : (Fintype.card (BitString ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by
    simp
  rw [hcard, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString ℓ))] at hmain
  have hzero : phiS S (charZ2 (derivDir (linComb u 0) f)) = 1 := by
    simp [linComb_zero, derivDir_zero, phiS, avgOn, charZ2_zero, expect_const univ_nonempty]
  rw [hzero] at hmain
  have hterms : ∀ c ∈ Finset.univ.erase (0 : BitString ℓ),
      phiS S (charZ2 (derivDir (linComb u c) f)) =
        deltaS S (charZ2 (derivDir (linComb u c) f)) +
          biasZ2 (derivDir (linComb u c) f) ^ 2 := fun c _ =>
    phiS_eq_deltaS_add_sq_expect S _
  rw [Finset.sum_congr rfl hterms] at hmain
  rw [add_div, one_div, div_eq_mul_inv, mul_comm _ ((2 : ℝ) ^ ℓ)⁻¹, ← one_div] at hmain
  exact hmain

/-- `𝔼_v [biasZ2 (derivDir v f)²] = ∑_T (f̂(T))⁴ ≤ (max_T |f̂(T)|)²`. -/
theorem expect_sq_biasZ2_derivDir_le {n : ℕ} (f : BitString n → ZMod 2) {η : ℝ}
    (hη : 0 ≤ η) (hmax : ∀ T : Finset (Fin n), |BitString.fourierCoeff (charZ2 f) T| ≤ η) :
    𝔼 v : BitString n, biasZ2 (derivDir v f) ^ 2 ≤ η ^ 2 := by
  have hbias : ∀ v : BitString n,
      biasZ2 (derivDir v f) =
        ∑ T : Finset (Fin n), BitString.fourierCoeff (charZ2 f) T ^ 2 * chi ℝ T v := by
    intro v
    simp only [biasZ2, charZ2_derivDir]
    rw [expect_mul_eq_sum_fourierCoeff_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_comp_add]
    ring
  have hsq_sum : (𝔼 v : BitString n, biasZ2 (derivDir v f) ^ 2) =
      ∑ T : Finset (Fin n), BitString.fourierCoeff (charZ2 f) T ^ 4 := by
    simp_rw [hbias]
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_sum_mul_chi]
    ring
  rw [hsq_sum]
  calc
    ∑ T : Finset (Fin n), BitString.fourierCoeff (charZ2 f) T ^ 4
        ≤ ∑ T : Finset (Fin n), η ^ 2 * BitString.fourierCoeff (charZ2 f) T ^ 2 := by
          refine Finset.sum_le_sum fun T _ => ?_
          have hsq : BitString.fourierCoeff (charZ2 f) T ^ 2 ≤ η ^ 2 := by
            rw [← sq_abs (BitString.fourierCoeff (charZ2 f) T)]
            have habs := abs_nonneg (BitString.fourierCoeff (charZ2 f) T)
            exact sq_le_sq' (by linarith) (hmax T)
          have hpow : BitString.fourierCoeff (charZ2 f) T ^ 4 =
              BitString.fourierCoeff (charZ2 f) T ^ 2 *
                BitString.fourierCoeff (charZ2 f) T ^ 2 := by
            ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = η ^ 2 * ∑ T : Finset (Fin n), BitString.fourierCoeff (charZ2 f) T ^ 2 := by
          rw [← Finset.mul_sum]
    _ = η ^ 2 := by rw [sum_fourierCoeff_sq_charZ2, mul_one]

/-! ### Balls around subspaces of low-degree polynomials -/

/-- The `ℓ₁`-ball `B(W, r)` of finite linear combinations of `charZ2 g` (`g ∈ W`) with
`∑ |c_i| ≤ r`. -/
@[expose] def InSubspaceBall {n : ℕ} (W : Submodule (ZMod 2) (BitString n → ZMod 2)) (r : ℝ)
    (G : BitString n → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (g : Fin m → BitString n → ZMod 2),
    (∀ i, g i ∈ W) ∧ (∑ i, |c i| ≤ r) ∧ ∀ x, G x = ∑ i, c i * charZ2 (g i) x

theorem inSubspaceBall_mono_radius {n : ℕ} {W : Submodule (ZMod 2) (BitString n → ZMod 2)}
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {G : BitString n → ℝ} (hG : InSubspaceBall W r₁ G) :
    InSubspaceBall W r₂ G := by
  rcases hG with ⟨m, c, g, hg, hc, hval⟩
  exact ⟨m, c, g, hg, hc.trans hr, hval⟩

theorem inSubspaceBall_mono_subspace {n : ℕ} {W₁ W₂ : Submodule (ZMod 2) (BitString n → ZMod 2)}
    (hW : W₁ ≤ W₂) {r : ℝ} {G : BitString n → ℝ} (hG : InSubspaceBall W₁ r G) :
    InSubspaceBall W₂ r G := by
  rcases hG with ⟨m, c, g, hg, hc, hval⟩
  exact ⟨m, c, g, fun i => hW (hg i), hc, hval⟩

theorem inSubspaceBall_one {n : ℕ} (W : Submodule (ZMod 2) (BitString n → ZMod 2)) :
    InSubspaceBall W 1 (fun _ => 1) := by
  refine ⟨1, fun _ => 1, fun _ => 0, fun _ => Submodule.zero_mem W, ?_, ?_⟩
  · simp
  · intro x; simp [charZ2_zero]

theorem inSubspaceBall_mul {n : ℕ} {W₁ W₂ : Submodule (ZMod 2) (BitString n → ZMod 2)}
    {r₁ r₂ : ℝ} {G₁ G₂ : BitString n → ℝ}
    (h₁ : InSubspaceBall W₁ r₁ G₁) (h₂ : InSubspaceBall W₂ r₂ G₂) :
    InSubspaceBall (W₁ ⊔ W₂) (r₁ * r₂) (fun x => G₁ x * G₂ x) := by
  rcases h₁ with ⟨m₁, c₁, g₁, hg₁, hc₁, hv₁⟩
  rcases h₂ with ⟨m₂, c₂, g₂, hg₂, hc₂, hv₂⟩
  refine ⟨m₁ * m₂,
    fun k => c₁ (finProdFinEquiv.symm k).1 * c₂ (finProdFinEquiv.symm k).2,
    fun k => g₁ (finProdFinEquiv.symm k).1 + g₂ (finProdFinEquiv.symm k).2,
    fun k => Submodule.add_mem _ (Submodule.mem_sup_left (hg₁ _))
      (Submodule.mem_sup_right (hg₂ _)), ?_, ?_⟩
  · have hsum : (∑ k : Fin (m₁ * m₂),
        |c₁ (finProdFinEquiv.symm k).1 * c₂ (finProdFinEquiv.symm k).2|) =
        (∑ i : Fin m₁, |c₁ i|) * (∑ j : Fin m₂, |c₂ j|) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [Equiv.symm_apply_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum]
    have hnn₁ : 0 ≤ ∑ i : Fin m₁, |c₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn₂ : 0 ≤ ∑ j : Fin m₂, |c₂ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact mul_le_mul hc₁ hc₂ hnn₂ (hnn₁.trans hc₁)
  · intro x
    dsimp only
    rw [hv₁ x, hv₂ x, Finset.sum_mul_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.symm_apply_apply, charZ2_add]
    ring

theorem inSubspaceBall_abs_le {n : ℕ} {W : Submodule (ZMod 2) (BitString n → ZMod 2)}
    {r : ℝ} {G : BitString n → ℝ} (hG : InSubspaceBall W r G) (x : BitString n) :
    |G x| ≤ r := by
  rcases hG with ⟨m, c, g, _, hc, hv⟩
  rw [hv x]
  calc
    |∑ i : Fin m, c i * charZ2 (g i) x|
        ≤ ∑ i : Fin m, |c i * charZ2 (g i) x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |c i| := by simp only [abs_mul, abs_charZ2, mul_one]
    _ ≤ r := hc

theorem sqrt_deltaS_le_of_inSubspaceBall {n : ℕ} {W : Submodule (ZMod 2) (BitString n → ZMod 2)}
    {r ε' : ℝ} {S : Finset (Fin n)} {G : BitString n → ℝ}
    (hG : InSubspaceBall W r G)
    (hW : ∀ g ∈ W, deltaS S (charZ2 g) ≤ ε') :
    Real.sqrt (deltaS S G) ≤ r * Real.sqrt ε' := by
  rcases hG with ⟨m, c, g, hg, hc, hv⟩
  have hfun : G = fun x => ∑ i : Fin m, c i * charZ2 (g i) x := funext hv
  rw [hfun]
  calc
    Real.sqrt (deltaS S (fun x => ∑ i : Fin m, c i * charZ2 (g i) x))
        ≤ ∑ i : Fin m, Real.sqrt (deltaS S (fun x => c i * charZ2 (g i) x)) :=
          sqrt_deltaS_sum_le S Finset.univ _
    _ = ∑ i : Fin m, |c i| * Real.sqrt (deltaS S (charZ2 (g i))) := by
          refine Finset.sum_congr rfl fun i _ => sqrt_deltaS_const_mul S (c i) _
    _ ≤ ∑ i : Fin m, |c i| * Real.sqrt ε' := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hW (g i) (hg i))) (abs_nonneg _)
    _ = (∑ i : Fin m, |c i|) * Real.sqrt ε' := by rw [← Finset.sum_mul]
    _ ≤ r * Real.sqrt ε' := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

/-- `L₂` error bound for multiplying two approximated characters `e(f₁) ≈ G₁`, `e(f₂) ≈ G₂`. -/
theorem sqrt_expect_sq_charZ2_add_sub_mul_le {n : ℕ} {f₁ f₂ : BitString n → ZMod 2}
    {G₁ G₂ : BitString n → ℝ} {δ₁ δ₂ r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    (hG₂ : ∀ x, |G₂ x| ≤ r₂)
    (h₁ : Real.sqrt (𝔼 x : BitString n, (charZ2 f₁ x - G₁ x) ^ 2) ≤ δ₁)
    (h₂ : Real.sqrt (𝔼 x : BitString n, (charZ2 f₂ x - G₂ x) ^ 2) ≤ δ₂) :
    Real.sqrt (𝔼 x : BitString n, (charZ2 (f₁ + f₂) x - G₁ x * G₂ x) ^ 2) ≤
      δ₂ + r₂ * δ₁ := by
  have hpt : ∀ x : BitString n,
      charZ2 (f₁ + f₂) x - G₁ x * G₂ x =
        charZ2 f₁ x * (charZ2 f₂ x - G₂ x) + (charZ2 f₁ x - G₁ x) * G₂ x := by
    intro x
    rw [charZ2_add]
    ring
  simp_rw [hpt]
  refine (sqrt_expect_sq_add_le _ _).trans (add_le_add ?_ ?_)
  · have hsq1 : ∀ x : BitString n,
        (charZ2 f₁ x * (charZ2 f₂ x - G₂ x)) ^ 2 = (charZ2 f₂ x - G₂ x) ^ 2 := fun x => by
      rw [mul_pow, charZ2_sq, one_mul]
    simp_rw [hsq1]
    exact h₂
  · have hsq2 : (𝔼 x : BitString n, ((charZ2 f₁ x - G₁ x) * G₂ x) ^ 2) ≤
        r₂ ^ 2 * 𝔼 x : BitString n, (charZ2 f₁ x - G₁ x) ^ 2 := by
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      rw [mul_pow, mul_comm (r₂ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs (G₂ x)]
      exact sq_le_sq' (by linarith [abs_nonneg (G₂ x)]) (hG₂ x)
    calc
      Real.sqrt (𝔼 x : BitString n, ((charZ2 f₁ x - G₁ x) * G₂ x) ^ 2)
          ≤ Real.sqrt (r₂ ^ 2 * 𝔼 x : BitString n, (charZ2 f₁ x - G₁ x) ^ 2) :=
            Real.sqrt_le_sqrt hsq2
      _ = r₂ * Real.sqrt (𝔼 x : BitString n, (charZ2 f₁ x - G₁ x) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg r₂), Real.sqrt_sq hr₂]
      _ ≤ r₂ * δ₁ := mul_le_mul_of_nonneg_left h₁ hr₂

end

end CslibFrontier.Foundations.BooleanAnalysis
