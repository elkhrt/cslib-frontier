module

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Primorial

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Chebyshev

/-!
# Extended Polynomial Calculus with Square Root and Binary Value Lower Bounds

This module develops bit-size complexity for Extended Polynomial Calculus with an optional
square root rule (`Ext-PC` and `Ext-PC√`), establishes soundness over integral domains and exact
compatibility with standard Polynomial Calculus (`Cslib.Logic.PL.PC.IsProof`), and proves an
exponential `Ω(2^n)` bit-size lower bound over the integers for refutations of the Binary Value
Principle `1 + ∑_{i < n} 2^i x_i = 0` under Boolean axioms `x_i^2 - x_i = 0`.

It also proves the divisibility lower bound for square-root-free extended polynomial calculus
derivations of a nonzero integer multiple of the Binary Value polynomial from its square.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.intBinSize`,
  `intPolySize`, `intProofSize`: binary bit-size measures for integers, integer multivariate
  polynomials, and polynomial derivation lists.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.IsPCDerivation`,
  `IsPCRefutation`: Polynomial Calculus derivations and refutations parameterized by a Boolean
  flag enabling the square root rule.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExtSystem`,
  `IsExtPCDerivation`, `IsExtPCRefutation`: acyclic extension variable systems and extended
  Polynomial Calculus derivations and refutations.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.bvpPoly`, `bvpSystem`,
  `bvpSqSystem`: the Binary Value Principle polynomial and its squared-axiom variant.

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.isPCDerivation_false_iff_cslib`:
  exact equivalence between square-root-free derivations and `Cslib.Logic.PL.PC.IsProof`.
* `IsExtPCRefutation.not_exists_common_zero`:
  soundness of extended Polynomial Calculus with square root over any integral domain.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.bvpPoly_eq_neg_subsetSumPoly`:
  compatibility of the Binary Value polynomial with `Cslib.Logic.PL.Algebraic.subsetSumPoly`.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.extPCSqrt_bvp_dvd_prime`:
  every prime `p < 2^n` divides the terminal integer constant of any integer `Ext-PC√` refutation
  of the Binary Value Principle.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.primorial_bit_lower_bound`:
  Chebyshev primorial lower bound showing that any positive integer bounded by `2^K` and divisible
  by `primorial (2^n - 1)` satisfies `K ≥ c * 2^n` for an absolute constant `c > 0`.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.extPCSqrt_int_bvp_lower_bound`:
  exponential `Ω(2^n)` bit-size lower bound for integer `Ext-PC√` refutations of the Binary Value
  Principle.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.extPC_bvpSq_dvd_range`:
  every positive integer `1 ≤ d ≤ 2^n` divides any nonzero integer multiplier `M` for which
  `M * BVP_n` is derivable without the square root rule from `BVP_n^2` and Boolean axioms.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus

open MvPolynomial

/-! ### Binary bit-size measures -/

/-- Binary bit size of an integer `z`: `1 + ⌈log₂(|z| + 1)⌉`. -/
@[expose] def intBinSize (z : ℤ) : ℕ :=
  1 + Nat.clog 2 (z.natAbs + 1)

@[simp] theorem intBinSize_zero : intBinSize 0 = 1 := by
  simp [intBinSize]

@[simp] theorem intBinSize_neg (z : ℤ) : intBinSize (-z) = intBinSize z := by
  simp [intBinSize]

theorem one_le_intBinSize (z : ℤ) : 1 ≤ intBinSize z :=
  Nat.le_add_right 1 _

theorem natAbs_add_one_le_two_pow_intBinSize (z : ℤ) :
    z.natAbs + 1 ≤ 2 ^ (intBinSize z - 1) := by
  simpa [intBinSize] using Nat.le_pow_clog (by decide : 1 < 2) (z.natAbs + 1)

/-- Bit size of an integer multivariate polynomial: sum of binary sizes of nonzero coefficients,
with the zero polynomial having size `1`. -/
noncomputable def intPolySize {V : Type*} (p : MvPolynomial V ℤ) : ℕ :=
  if p.support.card = 0 then 1 else ∑ m ∈ p.support, intBinSize (p.coeff m)

@[simp] theorem intPolySize_zero {V : Type*} : intPolySize (0 : MvPolynomial V ℤ) = 1 := by
  simp [intPolySize]

theorem intPolySize_eq_sum {V : Type*} {p : MvPolynomial V ℤ} (hp : p ≠ 0) :
    intPolySize p = ∑ m ∈ p.support, intBinSize (p.coeff m) := by
  have hne : p.support.card ≠ 0 := by
    rwa [ne_eq, Finset.card_eq_zero, MvPolynomial.support_eq_empty]
  simp [intPolySize, hne]

theorem one_le_intPolySize {V : Type*} (p : MvPolynomial V ℤ) : 1 ≤ intPolySize p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [intPolySize_eq_sum hp]
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
    exact (one_le_intBinSize (p.coeff m)).trans
      (Finset.single_le_sum (f := fun m => intBinSize (p.coeff m)) (fun _ _ => Nat.zero_le _) hm)

theorem intPolySize_C {V : Type*} (z : ℤ) :
    intPolySize (C z : MvPolynomial V ℤ) = intBinSize z := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  · have hne : (C z : MvPolynomial V ℤ) ≠ 0 := by simp [hz]
    rw [intPolySize_eq_sum hne, MvPolynomial.support_C, ite_eq_right_iff.mpr (fun h => absurd h hz),
      Finset.sum_singleton, MvPolynomial.coeff_C]
    simp

/-- Total bit size of a list of integer polynomials. -/
noncomputable def intProofSize {V : Type*} (ls : List (MvPolynomial V ℤ)) : ℕ :=
  (ls.map intPolySize).sum

@[simp] theorem intProofSize_nil {V : Type*} :
    intProofSize ([] : List (MvPolynomial V ℤ)) = 0 := by simp [intProofSize]

@[simp] theorem intProofSize_cons {V : Type*} (p : MvPolynomial V ℤ)
    (ls : List (MvPolynomial V ℤ)) :
    intProofSize (p :: ls) = intPolySize p + intProofSize ls := by simp [intProofSize]

theorem intPolySize_le_intProofSize {V : Type*} {p : MvPolynomial V ℤ}
    {ls : List (MvPolynomial V ℤ)} (hp : p ∈ ls) : intPolySize p ≤ intProofSize ls := by
  induction ls with
  | nil => simp at hp
  | cons q ls ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp only [intProofSize_cons]; omega
    · simp only [intProofSize_cons]; have := ih h; omega

/-! ### Polynomial Calculus with optional square root and acyclic extensions -/

/-- A Polynomial Calculus (`withSqrt = false`) or Polynomial Calculus with square root
(`withSqrt = true`) derivation from `Γ`, stored last line first. -/
inductive IsPCDerivation {V R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial V R)) : List (MvPolynomial V R) → Prop
  /-- The empty derivation. -/
  | nil : IsPCDerivation withSqrt Γ []
  /-- An initial axiom from `Γ`. -/
  | mem {ls p} (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ Γ) :
      IsPCDerivation withSqrt Γ (p :: ls)
  /-- A scalar linear combination `a * p + b * q` of two earlier lines. -/
  | linear {ls p q} (a b : R) (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls) (hq : q ∈ ls) :
      IsPCDerivation withSqrt Γ ((C a * p + C b * q) :: ls)
  /-- Multiplication of an earlier line by a variable `X v`. -/
  | mulVar {ls p} (v : V) (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls) :
      IsPCDerivation withSqrt Γ ((X v * p) :: ls)
  /-- Square root rule: derive `q` from an earlier line `p = q ^ 2` when `withSqrt = true`. -/
  | sqrt {ls p q} (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls)
      (hsq : q ^ 2 = p) (hw : withSqrt = true) :
      IsPCDerivation withSqrt Γ (q :: ls)

/-- Square-root-free derivations coincide with `Cslib.Logic.PL.PC.IsProof`. -/
theorem isPCDerivation_false_iff_cslib {V R : Type*} [CommRing R]
    {Γ ls : List (MvPolynomial V R)} :
    IsPCDerivation false Γ ls ↔ Cslib.Logic.PL.PC.IsProof Γ ls := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem hp
    | linear a b _ hp hq ih => exact ih.linear a b hp hq
    | mulVar v _ hp ih => exact ih.mulVar v hp
    | sqrt _ _ _ hw => simp at hw
  · intro h
    induction h with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem hp
    | linear a b _ hp hq ih => exact ih.linear a b hp hq
    | mulVar v _ hp ih => exact ih.mulVar v hp

namespace IsPCDerivation

variable {V R : Type*} [CommRing R]

/-- Soundness over an integral domain: every derived line vanishes at every common zero of `Γ`. -/
theorem eval_eq_zero [IsDomain R] {w : Bool} {Γ ls : List (MvPolynomial V R)}
    (h : IsPCDerivation w Γ ls) {x : V → R} (hx : ∀ f ∈ Γ, eval x f = 0) :
    ∀ p ∈ ls, eval x p = 0 := by
  induction h with
  | nil => simp
  | mem _ hp ih => exact List.forall_mem_cons.mpr ⟨hx _ hp, ih⟩
  | linear a b _ hp hq ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp, ih _ hq], ih⟩
  | mulVar v _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp], ih⟩
  | @sqrt _ _ q _ hp hsq _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have h0 : (eval x q) * (eval x q) = 0 := by
      rw [← sq, ← map_pow, hsq]
      exact ih _ hp
    exact mul_self_eq_zero.mp h0

/-- A derivation containing a nonzero constant witnesses that `Γ` has no common zero. -/
theorem exists_eval_ne_zero [IsDomain R] {w : Bool} {Γ ls : List (MvPolynomial V R)}
    (h : IsPCDerivation w Γ ls) {M : R} (hM : M ≠ 0) (hmem : C M ∈ ls) (x : V → R) :
    ∃ f ∈ Γ, eval x f ≠ 0 := by
  by_contra! hx
  have := h.eval_eq_zero hx (C M) hmem
  rw [eval_C] at this
  exact hM this

end IsPCDerivation

/-- A `PC` / `PC√` refutation of `Γ` is a derivation ending with a nonzero constant `C M`. -/
def IsPCRefutation {V R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial V R)) (ls : List (MvPolynomial V R)) : Prop :=
  IsPCDerivation withSqrt Γ ls ∧ ∃ M : R, M ≠ 0 ∧ ls.head? = some (C M)

/-- An acyclic system of `m` extension definitions over `n` base variables: the `j`-th defining
polynomial depends only on the base variables `Fin n` and earlier extension variables `Fin j`. -/
abbrev ExtSystem (n m : ℕ) (R : Type*) [CommRing R] :=
  (j : Fin m) → MvPolynomial (Fin n ⊕ Fin j.val) R

/-- Embed a polynomial in `Fin n ⊕ Fin j.val` into `Fin n ⊕ Fin m`. -/
noncomputable def liftExtPoly {n m : ℕ} {R : Type*} [CommRing R] (j : Fin m)
    (q : MvPolynomial (Fin n ⊕ Fin j.val) R) : MvPolynomial (Fin n ⊕ Fin m) R :=
  rename (Sum.map id (Fin.castLE j.isLt.le)) q

/-- Embed base-variable polynomials in `Fin n` into `Fin n ⊕ Fin m`. -/
noncomputable def liftOrig {n m : ℕ} {R : Type*} [CommRing R]
    (Γ : List (MvPolynomial (Fin n) R)) : List (MvPolynomial (Fin n ⊕ Fin m) R) :=
  Γ.map (rename Sum.inl)

theorem mem_liftOrig {n m : ℕ} {R : Type*} [CommRing R]
    {Γ : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n ⊕ Fin m) R} :
    p ∈ liftOrig Γ ↔ ∃ g ∈ Γ, rename Sum.inl g = p := by
  simp [liftOrig]

/-- The `j`-th extension axiom `y_j - Q_j(x, y_0, ..., y_{j-1})`. -/
noncomputable def extAxiom {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (j : Fin m) : MvPolynomial (Fin n ⊕ Fin m) R :=
  X (Sum.inr j) - liftExtPoly j (ext j)

/-- The list of all extension axioms `y_j - Q_j` for `j : Fin m`. -/
noncomputable def extAxioms {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) : List (MvPolynomial (Fin n ⊕ Fin m) R) :=
  (List.finRange m).map (extAxiom ext)

theorem mem_extAxioms {n m : ℕ} {R : Type*} [CommRing R] {ext : ExtSystem n m R}
    {p : MvPolynomial (Fin n ⊕ Fin m) R} :
    p ∈ extAxioms ext ↔ ∃ j : Fin m, extAxiom ext j = p := by
  simp [extAxioms]

/-- An `Ext-PC` (`withSqrt = false`) or `Ext-PC√` (`withSqrt = true`) derivation from `Γ` using
extension system `ext`. -/
def IsExtPCDerivation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (ext : ExtSystem n m R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsPCDerivation withSqrt (liftOrig Γ ++ extAxioms ext) ls

theorem isExtPCDerivation_iff {n m : ℕ} {R : Type*} [CommRing R] {withSqrt : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsExtPCDerivation withSqrt Γ ext ls ↔
      IsPCDerivation withSqrt (liftOrig Γ ++ extAxioms ext) ls := by rfl

/-- An `Ext-PC` or `Ext-PC√` refutation of `Γ`. -/
def IsExtPCRefutation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (ext : ExtSystem n m R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsPCRefutation withSqrt (liftOrig Γ ++ extAxioms ext) ls

theorem isExtPCRefutation_iff {n m : ℕ} {R : Type*} [CommRing R] {withSqrt : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsExtPCRefutation withSqrt Γ ext ls ↔
      IsExtPCDerivation withSqrt Γ ext ls ∧ ∃ M : R, M ≠ 0 ∧ ls.head? = some (C M) := by rfl

/-- Recursive evaluation of the first `k` extension variables at base assignment `b : Fin n → R`. -/
noncomputable def evalExtAux {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) : (k : ℕ) → (hk : k ≤ m) → Fin k → R
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    if h : i.val < k then
      evalExtAux ext b k (Nat.le_of_succ_le hk) ⟨i.val, h⟩
    else
      eval (Sum.elim b (evalExtAux ext b k (Nat.le_of_succ_le hk))) (ext ⟨k, hk⟩)

private theorem evalExtAux_of_lt {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m)
    (i : Fin k₁) :
    evalExtAux ext b k₂ hk₂ (Fin.castLE hk₁ i) =
      evalExtAux ext b k₁ (hk₁.trans hk₂) i := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.le_zero.mp hk₁
    subst this; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hk₁' : k₁ ≤ k := Nat.le_of_lt_succ hlt
      have hilt : i.val < k := lt_of_lt_of_le i.isLt hk₁'
      simp only [evalExtAux, Fin.val_castLE, hilt, ↓reduceDIte]
      exact ih hk₁' (Nat.le_of_succ_le hk₂)

/-- Complete assignment `Fin n ⊕ Fin m → R` extending `b : Fin n → R` across all extensions. -/
noncomputable def evalExt {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) : Fin n ⊕ Fin m → R :=
  Sum.elim b (evalExtAux ext b m le_rfl)

@[simp] theorem evalExt_inl {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) (i : Fin n) :
    evalExt ext b (Sum.inl i) = b i := by simp [evalExt]

theorem evalExt_extAxiom {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) (j : Fin m) :
    eval (evalExt ext b) (extAxiom ext j) = 0 := by
  unfold extAxiom liftExtPoly
  rw [map_sub, eval_X, eval_rename]
  have hj_eval : evalExt ext b (Sum.inr j) =
      eval (Sum.elim b (evalExtAux ext b j.val j.isLt.le)) (ext j) := by
    have h1 := evalExtAux_of_lt ext b (Nat.succ_le_of_lt j.isLt) le_rfl ⟨j.val, Nat.lt_succ_self _⟩
    simp only [evalExt, Sum.elim_inr]
    change evalExtAux ext b m le_rfl (Fin.castLE (Nat.succ_le_of_lt j.isLt)
      ⟨j.val, Nat.lt_succ_self _⟩) = _
    rw [h1]
    simp [evalExtAux]
  rw [hj_eval, sub_eq_zero]
  congr 2
  funext v
  cases v with
  | inl i => rfl
  | inr k =>
    simp only [Function.comp_apply, Sum.map_inr, evalExt, Sum.elim_inr]
    exact (evalExtAux_of_lt ext b j.isLt.le le_rfl k).symm

/-- Soundness of `Ext-PC` and `Ext-PC√` over any integral domain: if `Γ` has an extended
refutation then `Γ` has no common zero in `R^n`. -/
theorem IsExtPCRefutation.not_exists_common_zero {n m : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {w : Bool} {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)}
    (h : IsExtPCRefutation w Γ ext ls) (b : Fin n → R) :
    ∃ f ∈ Γ, eval b f ≠ 0 := by
  rcases h with ⟨hderiv, M, hM, hhead⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  obtain ⟨g, hg, hne⟩ := hderiv.exists_eval_ne_zero hM hmem (evalExt ext b)
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
    refine ⟨f, hf, ?_⟩
    simpa [eval_rename, Function.comp_def] using hne
  · rcases mem_extAxioms.mp hg with ⟨j, rfl⟩
    exact absurd (evalExt_extAxiom ext b j) hne

/-! ### Binary Value Principle and integer lower bounds -/

/-- The Binary Value Principle polynomial `1 + ∑_{i < n} 2^i x_i`. -/
noncomputable def bvpPoly (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  1 + ∑ i : Fin n, C ((2 : R) ^ i.val) * X i

theorem eval_bvpPoly {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    eval x (bvpPoly n R) = 1 + ∑ i : Fin n, (2 : R) ^ i.val * x i := by
  simp [bvpPoly]

/-- Compatibility of `bvpPoly` with `Cslib.Logic.PL.Algebraic.subsetSumPoly` over a field. -/
theorem bvpPoly_eq_neg_subsetSumPoly (n : ℕ) (F : Type*) [Field F] :
    bvpPoly n F =
      -Cslib.Logic.PL.Algebraic.subsetSumPoly (fun i : Fin n => (2 : F) ^ i.val) (-1) := by
  simp [bvpPoly, Cslib.Logic.PL.Algebraic.subsetSumPoly]
  ring

/-- The Binary Value Principle polynomial system `{1 + ∑ 2^i x_i = 0, x_i^2 - x_i = 0}`. -/
noncomputable def bvpSystem (n : ℕ) (R : Type*) [CommRing R] : List (MvPolynomial (Fin n) R) :=
  bvpPoly n R :: Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) R

theorem mem_bvpSystem_iff {n : ℕ} {R : Type*} [CommRing R] {p : MvPolynomial (Fin n) R} :
    p ∈ bvpSystem n R ↔
      p = bvpPoly n R ∨ ∃ i : Fin n, Cslib.Logic.PL.Algebraic.boolAxiom i = p := by
  simp [bvpSystem, Cslib.Logic.PL.Algebraic.mem_boolAxioms]

/-- The squared Binary Value Principle system `{(1 + ∑ 2^i x_i)^2 = 0, x_i^2 - x_i = 0}`. -/
noncomputable def bvpSqSystem (n : ℕ) (R : Type*) [CommRing R] : List (MvPolynomial (Fin n) R) :=
  (bvpPoly n R) ^ 2 :: Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) R

/-- `bvpPoly` has no Boolean solution over `ℤ`. -/
theorem bvpSystem_no_bool_solution_int (n : ℕ) (x : Fin n → Bool) :
    ¬ Cslib.Logic.PL.Algebraic.IsBoolSolution [bvpPoly n ℤ] x := by
  intro h
  have h0 := h (bvpPoly n ℤ) (List.mem_singleton_self _)
  simp only [bvpPoly, map_add, map_one, map_sum, map_mul, eval_C, eval_X] at h0
  have hnonneg : 0 ≤ ∑ i : Fin n, (2 : ℤ) ^ i.val * Cslib.BitString.bitPoint x i := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
    cases hxi : x i <;> simp [Cslib.BitString.bitPoint, Cslib.BitString.bitVal, hxi, hpow]
  omega

/-- Binary assignment `Fin n → ℤ` encoding `k < 2^n` via its binary digits. -/
def binAssign (n k : ℕ) : Fin n → ℤ :=
  fun i => if k.testBit i.val then 1 else 0

private theorem eval_boolAxiom_binAssign (n k : ℕ) (i : Fin n) :
    eval (binAssign n k) (Cslib.Logic.PL.Algebraic.boolAxiom i : MvPolynomial (Fin n) ℤ) = 0 := by
  simp only [Cslib.Logic.PL.Algebraic.boolAxiom, map_sub, map_pow, eval_X, binAssign]
  cases k.testBit i.val <;> norm_num

private theorem sum_two_pow_mul_binAssign (n : ℕ) :
    ∀ k < 2 ^ n, ∑ i : Fin n, (2 : ℤ) ^ i.val * binAssign n k i = (k : ℤ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    simp [hk0]
  | succ n ih =>
    intro k hk
    rw [Fin.sum_univ_succ]
    have hhalf : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hbit0 : binAssign (n + 1) k 0 = ((k % 2 : ℕ) : ℤ) := by
      simp only [binAssign, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hshift :
        ∑ i : Fin n, (2 : ℤ) ^ (i.succ : ℕ) * binAssign (n + 1) k i.succ =
          2 * ∑ i : Fin n, (2 : ℤ) ^ i.val * binAssign n (k / 2) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : k.testBit (i.val + 1) = (k / 2).testBit i.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, binAssign, htb, pow_succ']
      ring
    rw [hshift, ih (k / 2) hhalf, Fin.val_zero, pow_zero, one_mul, hbit0]
    have hdiv : k % 2 + 2 * (k / 2) = k := Nat.mod_add_div k 2
    exact_mod_cast hdiv

private theorem eval_bvpPoly_binAssign {n k : ℕ} (hk : k < 2 ^ n) :
    eval (binAssign n k) (bvpPoly n ℤ) = (k + 1 : ℤ) := by
  rw [eval_bvpPoly, sum_two_pow_mul_binAssign n k hk]
  ring

/-- In any integer `Ext-PC√` derivation from the Binary Value Principle, every prime `p < 2^n`
divides any derived constant `C M`. -/
theorem extPCSqrt_bvp_dvd_prime {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation true (bvpSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M ∈ ls) {p : ℕ} (hp : p.Prime) (hlt : p < 2 ^ n) :
    (p : ℤ) ∣ M := by
  have hk : p - 1 < 2 ^ n := by omega
  have hkp : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
    have := hp.one_le
    omega
  let x : Fin n ⊕ Fin m → ℤ := evalExt ext (binAssign n (p - 1))
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hall : ∀ f ∈ ls, (p : ℤ) ∣ eval x f := by
    clear hmem
    rw [isExtPCDerivation_iff] at hderiv
    induction hderiv with
    | nil => simp
    | mem _ hax ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      rcases List.mem_append.mp hax with hax | hax
      · rcases mem_liftOrig.mp hax with ⟨g, hg, rfl⟩
        have hcomp : eval x (rename Sum.inl g) = eval (binAssign n (p - 1)) g := by
          simp [x, eval_rename, Function.comp_def]
        rw [hcomp]
        rcases mem_bvpSystem_iff.mp hg with rfl | ⟨i, rfl⟩
        · rw [eval_bvpPoly_binAssign hk, hkp]
        · rw [eval_boolAxiom_binAssign]
          exact dvd_zero _
      · rcases mem_extAxioms.mp hax with ⟨j, rfl⟩
        rw [evalExt_extAxiom]
        exact dvd_zero _
    | linear a b _ hp1 hp2 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_add, map_mul, eval_C]
      exact dvd_add (dvd_mul_of_dvd_right (ih _ hp1) _) (dvd_mul_of_dvd_right (ih _ hp2) _)
    | mulVar v _ hp1 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_mul, eval_X]
      exact dvd_mul_of_dvd_right (ih _ hp1) _
    | @sqrt _ _ q _ hp1 hsq _ ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      have hdvd : (p : ℤ) ∣ (eval x q) ^ 2 := by
        rw [← map_pow, hsq]
        exact ih _ hp1
      exact hpZ.dvd_of_dvd_pow hdvd
  simpa using hall (C M) hmem

/-- If every prime `p ≤ N` divides `m`, then `primorial N` divides `m`. -/
theorem primorial_dvd_of_forall_prime_dvd {N m : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ m) : primorial N ∣ m := by
  unfold primorial
  refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact h p hp.2 (Nat.lt_succ_iff.mp hp.1)

private theorem exists_threshold_primorial_log_bound :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M K : ℕ), 0 < M → primorial (2 ^ n - 1) ∣ M → M ≤ 2 ^ K →
      (2 : ℝ) ^ n / 2 ≤ (K : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 * Cpos / Real.log 2)
  refine ⟨max 4 (2 * k₀), fun n hn M K hMpos hdvd hMK => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : 2 * k₀ ≤ n := le_trans (le_max_right _ _) hn
  have h2n_ge : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  let N : ℕ := 2 ^ n - 1
  have hN7 : 7 ≤ N := by omega
  have hpsi : (N : ℝ) * Real.log 2 ≤ Chebyshev.psi N := Chebyshev.psi_ge_of_seven_le hN7
  have hdiff : Chebyshev.psi N - Chebyshev.theta N ≤ C * Real.sqrt N := hC N
  have htheta_eq : Chebyshev.theta N = Real.log (primorial N) := by
    simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (N : ℝ)
  have hprim_le_M : (primorial N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hMpos hdvd
  have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hMK
  have hlog_le : Real.log (primorial N) ≤ (K : ℝ) * Real.log 2 := by
    calc Real.log (primorial N)
        ≤ Real.log (M : ℝ) := Real.log_le_log (by exact_mod_cast primorial_pos N) hprim_le_M
      _ ≤ Real.log ((2 : ℝ) ^ K) := Real.log_le_log (by exact_mod_cast hMpos) hM_le_pow
      _ = (K : ℝ) * Real.log 2 := Real.log_pow 2 K
  have hN_real : (N : ℝ) = (2 : ℝ) ^ n - 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp [N, Nat.cast_sub h1]
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq1 : (Real.sqrt (N : ℝ) * (2 : ℝ) ^ (n / 2)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ n := by rw [hN_real]; linarith
      have hpow_le : (2 : ℝ) ^ (n / 2 * 2) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (N : ℝ) * (2 : ℝ) ^ (n / 2 * 2)
          ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr
        _ = ((2 : ℝ) ^ n) ^ 2 := (sq _).symm
    exact le_of_sq_le_sq hsq1 (by positivity)
  have hpow_half : 4 * Cpos / Real.log 2 < (2 : ℝ) ^ (n / 2) := by
    have hk_le : k₀ ≤ n / 2 := by omega
    have hlt1 : (k₀ : ℝ) < (2 : ℝ) ^ k₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := k₀)
    have hpow_mono : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (n / 2) :=
      pow_le_pow_right₀ (by norm_num) hk_le
    linarith
  have hCsqrt : C * Real.sqrt (N : ℝ) ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
    have h1 : C * Real.sqrt (N : ℝ) ≤ Cpos * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)
    have h2 : Cpos * ((2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2)) ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h3 : 4 * Cpos < Real.log 2 * (2 : ℝ) ^ (n / 2) := by
        have htmp := (div_lt_iff₀ hlog2).mp hpow_half
        linarith
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt_le hCpos.le).trans h2)
  have hone_le : Real.log 2 ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (by omega : 4 ≤ 2 ^ n)
    nlinarith
  have hpsi' : ((2 : ℝ) ^ n - 1) * Real.log 2 ≤ Chebyshev.psi N := by
    rwa [← hN_real]
  have hfinal : ((2 : ℝ) ^ n / 2) * Real.log 2 ≤ (K : ℝ) * Real.log 2 := by
    linarith
  exact (mul_le_mul_iff_left₀ hlog2).mp hfinal

/-- Chebyshev primorial exponent lower bound: any positive integer `M ≤ 2^K` (`K ≥ 1`) divisible
by `primorial (2^n - 1)` satisfies `K ≥ c * 2^n` for an absolute constant `c > 0`. -/
theorem primorial_bit_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n M K : ℕ), 0 < M → 1 ≤ K →
      primorial (2 ^ n - 1) ∣ M → M ≤ 2 ^ K → c * (2 : ℝ) ^ n ≤ (K : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_primorial_log_bound
  refine ⟨min (1 / 2) (1 / (2 : ℝ) ^ n₀), by positivity, fun n M K hMpos hK1 hdvd hMK => ?_⟩
  by_cases hn : n₀ ≤ n
  · have h1 := hn₀ n hn M K hMpos hdvd hMK
    have hmin : min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) ≤ 1 / 2 := min_le_left _ _
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  · have hlt : n ≤ n₀ := by omega
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n₀ := pow_le_pow_right₀ (by norm_num) hlt
    have hmin : min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) ≤ 1 / (2 : ℝ) ^ n₀ := min_le_right _ _
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    calc min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n
        ≤ (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n₀ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 := by field_simp
      _ ≤ (K : ℝ) := hK_real

/-- Exponential `Ω(2^n)` bit-size lower bound for integer Extended Polynomial Calculus with
square root refutations of the Binary Value Principle. -/
theorem extPCSqrt_int_bvp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℤ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)),
      IsExtPCRefutation true (bvpSystem n ℤ) ext ls →
      c * (2 : ℝ) ^ n ≤ (intProofSize ls : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := primorial_bit_lower_bound
  refine ⟨c, hc, fun n m ext ls href => ?_⟩
  rcases isExtPCRefutation_iff.mp href with ⟨hderiv, M, hM, hhead⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  have hMpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM
  have hdvd : primorial (2 ^ n - 1) ∣ M.natAbs := by
    refine primorial_dvd_of_forall_prime_dvd fun p hp hle => ?_
    have hlt : p < 2 ^ n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    exact Int.natCast_dvd.mp (extPCSqrt_bvp_dvd_prime hderiv hmem hp hlt)
  have hS1 : 1 ≤ intProofSize ls :=
    (one_le_intPolySize (C M)).trans (intPolySize_le_intProofSize hmem)
  have hM_le : M.natAbs ≤ 2 ^ intProofSize ls := by
    have h1 : M.natAbs ≤ 2 ^ (intBinSize M - 1) :=
      (Nat.le_succ _).trans (natAbs_add_one_le_two_pow_intBinSize M)
    have h2 : intBinSize M - 1 ≤ intProofSize ls := by
      have := intPolySize_le_intProofSize hmem
      rw [intPolySize_C] at this
      omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  exact hbound n M.natAbs (intProofSize ls) hMpos hS1 hdvd hM_le

/-- Divisibility lower bound for square-root-free integer Extended Polynomial Calculus derivations
from the squared Binary Value Principle: every `1 ≤ k + 1 ≤ 2^n` divides any integer multiplier `M`
with `C M * bvpPoly n ℤ` derivable from `bvpSqSystem n ℤ`. -/
theorem extPC_bvpSq_dvd_range {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation false (bvpSqSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M * rename Sum.inl (bvpPoly n ℤ) ∈ ls)
    {k : ℕ} (hk : k < 2 ^ n) :
    ((k + 1 : ℕ) : ℤ) ∣ M := by
  let x : Fin n ⊕ Fin m → ℤ := evalExt ext (binAssign n k)
  let d : ℤ := ((k + 1 : ℕ) : ℤ)
  have hd_ne : d ≠ 0 := by positivity
  have hall : ∀ f ∈ ls, d ^ 2 ∣ eval x f := by
    clear hmem
    rw [isExtPCDerivation_iff] at hderiv
    induction hderiv with
    | nil => simp
    | mem _ hax ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      rcases List.mem_append.mp hax with hax | hax
      · rcases mem_liftOrig.mp hax with ⟨g, hg, rfl⟩
        have hcomp : eval x (rename Sum.inl g) = eval (binAssign n k) g := by
          simp [x, eval_rename, Function.comp_def]
        rw [hcomp]
        rcases List.mem_cons.mp hg with rfl | hbool
        · rw [map_pow, eval_bvpPoly_binAssign hk]
          exact dvd_refl _
        · rcases Cslib.Logic.PL.Algebraic.mem_boolAxioms.mp hbool with ⟨i, rfl⟩
          rw [eval_boolAxiom_binAssign]
          exact dvd_zero _
      · rcases mem_extAxioms.mp hax with ⟨j, rfl⟩
        rw [evalExt_extAxiom]
        exact dvd_zero _
    | linear a b _ hp1 hp2 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_add, map_mul, eval_C]
      exact dvd_add (dvd_mul_of_dvd_right (ih _ hp1) _) (dvd_mul_of_dvd_right (ih _ hp2) _)
    | mulVar v _ hp1 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_mul, eval_X]
      exact dvd_mul_of_dvd_right (ih _ hp1) _
    | sqrt _ _ _ hw => simp at hw
  have htarget := hall _ hmem
  have heval : eval x (C M * rename Sum.inl (bvpPoly n ℤ)) = M * d := by
    simp only [map_mul, eval_C, eval_rename, x, Function.comp_def, evalExt_inl]
    rw [eval_bvpPoly_binAssign hk]
    simp [d]
  rw [heval, sq] at htarget
  rcases htarget with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hcancel : (M - d * q) * d = 0 := by linarith
  rcases mul_eq_zero.mp hcancel with h0 | h0
  · linarith
  · exact absurd h0 hd_ne

end CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus
