module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Algebraic Selective Quantum Operations

This module formalizes operator-sum (Kraus) representations of selective quantum operations on
finite qubit registers with algebraic matrix entries, together with lifting maps
for tensoring with auxiliary qubits and standard constructions (identity, unitary, computational
projective measurement, reset-to-zero, fair coin flip, qubit embedding, and outcome remapping).

## Main definitions

* `CslibFrontier.Computability.QubitBasis`: computational basis `Fin k → Bool` for a `k`-qubit
  space.
* `CslibFrontier.Computability.zeroDensity`: pure zero density matrix `|0...0⟩⟨0...0|`.
* `CslibFrontier.Computability.liftQubitMatrix`: tensoring a `k₁`-qubit operator with identity up to
  `k₂`.
* `CslibFrontier.Computability.liftWorkOp`: lifting a `(k + 1)`-qubit operator to act on the
  `k`-qubit
  register and a designated work-tape qubit `j : Fin s`.
* `CslibFrontier.Computability.SelectiveQuantumOp`: Kraus representation with algebraic entries and
  trace-preservation condition `∑ τ j, K_{τ,j}ᴴ K_{τ,j} = 1`.

## Main results

* `CslibFrontier.Computability.liftQubitMatrix_mul`, `CslibFrontier.Computability.liftWorkOp_mul`:
  lifting preserves matrix multiplication, adjoints, sums, and identities.
* `CslibFrontier.Computability.SelectiveQuantumOp.idOp`, `ofUnitary`, `ofProjective`, `resetZero`,
  `fairCoin`, `embedQubits`, `mapOutcome`: standard algebraic selective quantum operations.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators Matrix ComplexOrder

/-- Computational basis of a `k`-qubit Hilbert space. -/
abbrev QubitBasis (k : ℕ) : Type := Fin k → Bool

/-- Pure zero density matrix `|0...0⟩⟨0...0|` on `k` qubits. -/
@[expose] def zeroDensity (k : ℕ) : Matrix (QubitBasis k) (QubitBasis k) ℂ :=
  Matrix.of fun x y => if x = (fun _ => false) ∧ y = (fun _ => false) then 1 else 0

@[simp]
theorem zeroDensity_apply (k : ℕ) (x y : QubitBasis k) :
    zeroDensity k x y = if x = (fun _ => false) ∧ y = (fun _ => false) then 1 else 0 := rfl

theorem trace_zeroDensity (k : ℕ) : (zeroDensity k).trace = 1 := by
  simp [Matrix.trace, zeroDensity]

theorem zeroDensity_posSemidef (k : ℕ) : (zeroDensity k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, zeroDensity_apply]
    split_ifs <;> simp_all
  · have hmul : (zeroDensity k *ᵥ x) = fun a =>
        if a = (fun _ => false) then x (fun _ => false) else 0 := by
      funext a
      by_cases ha : a = (fun _ => false) <;>
        simp [Matrix.mulVec, dotProduct, zeroDensity_apply, ha]
    rw [hmul, dotProduct]
    have hterm : ∑ i : QubitBasis k, star (x i) *
        (if i = (fun _ => false) then x (fun _ => false) else 0) =
        star (x (fun _ => false)) * x (fun _ => false) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Pi.star_apply]
    rw [hterm, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    constructor
    · simp only [neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · ring

theorem posSemidef_mul_conjTranspose_same {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (A : Matrix ι ι ℂ) :
    (A * ρ * Aᴴ).PosSemidef := by
  have h := hρ.conjTranspose_mul_mul_same Aᴴ
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h

private theorem complex_sum_nonneg {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := Complex.le_def.mp (hf a (Finset.mem_insert_self a s))
    have h2 := Complex.le_def.mp (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2 ⊢
    exact ⟨by simp [Complex.add_re]; linarith [h1.1, h2.1],
      by simp [Complex.add_im, ← h1.2, ← h2.2]⟩

theorem posSemidef_trace_nonneg {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace := by
  classical
  rw [Matrix.trace]
  refine complex_sum_nonneg Finset.univ (fun i => ρ.diag i) fun i _ => ?_
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i 1)
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single i (1 : ℂ)) = ρ i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [Matrix.diag_apply, hval] using h

theorem posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.le_def.mp (posSemidef_trace_nonneg hρ)).1

theorem posSemidef_trace_im_eq_zero {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : ρ.trace.im = 0 :=
  (Complex.le_def.mp (posSemidef_trace_nonneg hρ)).2.symm

theorem posSemidef_sum {ι α : Type*} [Finite ι] (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · induction s using Finset.induction_on with
    | empty => simp [Matrix.IsHermitian]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).1.add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  · have hsum : star x ⬝ᵥ ((∑ a ∈ s, f a) *ᵥ x) = ∑ a ∈ s, star x ⬝ᵥ (f a *ᵥ x) := by
      clear hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]
    rw [hsum]
    exact complex_sum_nonneg s (fun a => star x ⬝ᵥ (f a *ᵥ x))
      fun a ha => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hf a ha)).2 x

/-- Lift a `k₁`-qubit matrix to `k₂` qubits (`k₁ ≤ k₂`) by tensoring with the identity on the
remaining qubits `k₁, …, k₂ - 1`. -/
@[expose] def liftQubitMatrix {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    Matrix (QubitBasis k₂) (QubitBasis k₂) ℂ :=
  Matrix.of fun b' b =>
    if ∀ i : Fin k₂, k₁ ≤ i.val → b' i = b i then
      A (fun i => b' (Fin.castLE h i)) (fun i => b (Fin.castLE h i))
    else 0

@[simp]
theorem liftQubitMatrix_one {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    liftQubitMatrix h (1 : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) = 1 := by
  ext b' b
  simp only [liftQubitMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hhi : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = b i
  · simp only [eq_true hhi, ↓reduceIte]
    by_cases hlo : (fun i : Fin k₁ => b' (Fin.castLE h i)) = fun i => b (Fin.castLE h i)
    · have heq : b' = b := by
        funext i
        by_cases hi : i.val < k₁
        · exact congrFun hlo ⟨i.val, hi⟩
        · exact hhi i (Nat.le_of_not_lt hi)
      simp [heq]
    · have hne : b' ≠ b := fun heq => hlo (by subst heq; rfl)
      simp [hlo, hne]
  · have hne : b' ≠ b := fun heq => hhi (fun i _ => by subst heq; rfl)
    simp [eq_false hhi, hne]

theorem liftQubitMatrix_conjTranspose {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    (liftQubitMatrix h A)ᴴ = liftQubitMatrix h Aᴴ := by
  ext b' b
  simp only [Matrix.conjTranspose_apply, liftQubitMatrix, Matrix.of_apply]
  have hsymm : (∀ i : Fin k₂, k₁ ≤ i.val → b i = b' i) ↔
      (∀ i : Fin k₂, k₁ ≤ i.val → b' i = b i) :=
    ⟨fun h1 i hi => (h1 i hi).symm, fun h1 i hi => (h1 i hi).symm⟩
  by_cases hhi : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = b i
  · simp [eq_true hhi, eq_true (hsymm.mpr hhi)]
  · have hhi' : ¬ ∀ i : Fin k₂, k₁ ≤ i.val → b i = b' i := mt hsymm.mp hhi
    simp [eq_false hhi, eq_false hhi']

theorem liftQubitMatrix_mul {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A B : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    liftQubitMatrix h (A * B) = liftQubitMatrix h A * liftQubitMatrix h B := by
  ext b' b
  simp only [liftQubitMatrix, Matrix.of_apply, Matrix.mul_apply]
  by_cases hhi : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = b i
  · simp only [eq_true hhi, ↓reduceIte]
    let g : QubitBasis k₁ → QubitBasis k₂ := fun c i =>
      if hi : i.val < k₁ then c ⟨i.val, hi⟩ else b i
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ heq
      funext j
      have h1 := congrFun heq (Fin.castLE h j)
      simpa [g, j.isLt] using h1
    have hsum : ∑ x : QubitBasis k₂,
        (if ∀ i : Fin k₂, k₁ ≤ i.val → b' i = x i then
          A (fun i => b' (Fin.castLE h i)) (fun i => x (Fin.castLE h i)) else 0) *
        (if ∀ i : Fin k₂, k₁ ≤ i.val → x i = b i then
          B (fun i => x (Fin.castLE h i)) (fun i => b (Fin.castLE h i)) else 0) =
        ∑ c ∈ Finset.univ.image g,
        (if ∀ i : Fin k₂, k₁ ≤ i.val → b' i = c i then
          A (fun i => b' (Fin.castLE h i)) (fun i => c (Fin.castLE h i)) else 0) *
        (if ∀ i : Fin k₂, k₁ ≤ i.val → c i = b i then
          B (fun i => c (Fin.castLE h i)) (fun i => b (Fin.castLE h i)) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      by_cases hxb : ∀ i : Fin k₂, k₁ ≤ i.val → x i = b i
      · exfalso
        apply hx
        refine Finset.mem_image.mpr ⟨fun i => x (Fin.castLE h i), Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i.val < k₁
        · simp [g, hi]
        · simp [g, hi, (hxb i (Nat.le_of_not_lt hi)).symm]
      · simp [eq_false hxb]
    rw [hsum, Finset.sum_image (fun c₁ _ c₂ _ heq => hg_inj heq)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = g c i := by
      intro i hi
      simp [g, Nat.not_lt.mpr hi, hhi i hi]
    have h2 : ∀ i : Fin k₂, k₁ ≤ i.val → g c i = b i := by
      intro i hi
      simp [g, Nat.not_lt.mpr hi]
    have h3 : (fun i : Fin k₁ => g c (Fin.castLE h i)) = c := by
      funext i; simp [g, i.isLt]
    simp [eq_true h1, eq_true h2, h3]
  · simp only [eq_false hhi, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = x i
    · have h2 : ¬ ∀ i : Fin k₂, k₁ ≤ i.val → x i = b i := fun h2 =>
        hhi fun i hi => (h1 i hi).trans (h2 i hi)
      simp [eq_false h2]
    · simp [eq_false h1]

theorem liftQubitMatrix_add {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A B : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    liftQubitMatrix h (A + B) = liftQubitMatrix h A + liftQubitMatrix h B := by
  ext b' b
  simp only [liftQubitMatrix, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftQubitMatrix_sum {α : Type*} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (s : Finset α)
    (f : α → Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    liftQubitMatrix h (∑ a ∈ s, f a) = ∑ a ∈ s, liftQubitMatrix h (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext b' b
    simp [liftQubitMatrix]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, liftQubitMatrix_add, ih]

/-- Lift a `(k + 1)`-qubit operator to act on the `k`-qubit register and work qubit `j : Fin s`,
acting as the identity on all other work-tape qubits `i ≠ j`. -/
@[expose] def liftWorkOp {k s : ℕ} (j : Fin s)
    (A : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) :
    Matrix (QubitBasis k × QubitBasis s) (QubitBasis k × QubitBasis s) ℂ :=
  Matrix.of fun rt' rt =>
    if ∀ i : Fin s, i ≠ j → rt'.2 i = rt.2 i then
      A (Fin.snoc rt'.1 (rt'.2 j)) (Fin.snoc rt.1 (rt.2 j))
    else 0

@[simp]
theorem liftWorkOp_one {k s : ℕ} (j : Fin s) :
    liftWorkOp j (1 : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) = 1 := by
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [liftWorkOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hrest : ∀ i : Fin s, i ≠ j → t' i = t i
  · simp only [eq_true hrest, ↓reduceIte]
    by_cases hsnoc : Fin.snoc (α := fun _ => Bool) r' (t' j) = Fin.snoc r (t j)
    · have hr : r' = r := by
        funext i
        have hi := congrFun hsnoc (Fin.castSucc i)
        simpa [Fin.snoc_castSucc] using hi
      have htj : t' j = t j := by
        have hi := congrFun hsnoc (Fin.last k)
        simpa [Fin.snoc_last] using hi
      have ht : t' = t := by
        funext i
        by_cases hij : i = j
        · subst hij; exact htj
        · exact hrest i hij
      simp [hr, ht]
    · have hne : ¬ (r' = r ∧ t' = t) := by
        rintro ⟨rfl, rfl⟩; exact hsnoc rfl
      simp [hsnoc, hne]
  · have hne : ¬ (r' = r ∧ t' = t) := by
      rintro ⟨rfl, rfl⟩; exact hrest fun _ _ => rfl
    simp [eq_false hrest, hne]

theorem liftWorkOp_conjTranspose {k s : ℕ} (j : Fin s)
    (A : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) :
    (liftWorkOp j A)ᴴ = liftWorkOp j Aᴴ := by
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [Matrix.conjTranspose_apply, liftWorkOp, Matrix.of_apply]
  have hsymm : (∀ i : Fin s, i ≠ j → t i = t' i) ↔ (∀ i : Fin s, i ≠ j → t' i = t i) :=
    ⟨fun h1 i hi => (h1 i hi).symm, fun h1 i hi => (h1 i hi).symm⟩
  by_cases hrest : ∀ i : Fin s, i ≠ j → t' i = t i
  · simp [eq_true hrest, eq_true (hsymm.mpr hrest)]
  · have hrest' : ¬ ∀ i : Fin s, i ≠ j → t i = t' i := mt hsymm.mp hrest
    simp [eq_false hrest, eq_false hrest']

theorem liftWorkOp_mul {k s : ℕ} (j : Fin s)
    (A B : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) :
    liftWorkOp j (A * B) = liftWorkOp j A * liftWorkOp j B := by
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [liftWorkOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hrest : ∀ i : Fin s, i ≠ j → t' i = t i
  · simp only [eq_true hrest, ↓reduceIte]
    let g : QubitBasis (k + 1) → QubitBasis k × QubitBasis s := fun c =>
      (Fin.init c, Function.update t j (c (Fin.last k)))
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ heq
      have hinit : Fin.init c₁ = Fin.init c₂ := congrArg Prod.fst heq
      have hlast : c₁ (Fin.last k) = c₂ (Fin.last k) := by
        have hupd := congrFun (congrArg Prod.snd heq) j
        simpa [g] using hupd
      rw [← Fin.snoc_init_self c₁, ← Fin.snoc_init_self c₂, hinit, hlast]
    have hsum : ∑ x : QubitBasis k × QubitBasis s,
        (if ∀ i : Fin s, i ≠ j → t' i = x.2 i then
          A (Fin.snoc r' (t' j)) (Fin.snoc x.1 (x.2 j)) else 0) *
        (if ∀ i : Fin s, i ≠ j → x.2 i = t i then
          B (Fin.snoc x.1 (x.2 j)) (Fin.snoc r (t j)) else 0) =
        ∑ c ∈ Finset.univ.image g,
        (if ∀ i : Fin s, i ≠ j → t' i = c.2 i then
          A (Fin.snoc r' (t' j)) (Fin.snoc c.1 (c.2 j)) else 0) *
        (if ∀ i : Fin s, i ≠ j → c.2 i = t i then
          B (Fin.snoc c.1 (c.2 j)) (Fin.snoc r (t j)) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      by_cases hxt : ∀ i : Fin s, i ≠ j → x.2 i = t i
      · exfalso
        apply hx
        refine Finset.mem_image.mpr ⟨Fin.snoc x.1 (x.2 j), Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · simp [g]
        · funext i
          by_cases hij : i = j
          · subst hij; simp [g]
          · simp [g, hij, (hxt i hij).symm]
      · simp [eq_false hxt]
    rw [hsum, Finset.sum_image (fun c₁ _ c₂ _ heq => hg_inj heq)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : ∀ i : Fin s, i ≠ j → t' i = (g c).2 i := by
      intro i hi; simp [g, hi, hrest i hi]
    have h2 : ∀ i : Fin s, i ≠ j → (g c).2 i = t i := by
      intro i hi; simp [g, hi]
    have h3 : Fin.snoc (α := fun _ => Bool) (g c).1 ((g c).2 j) = c := by
      simp [g]
    simp [eq_true h1, eq_true h2, h3]
  · simp only [eq_false hrest, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ i : Fin s, i ≠ j → t' i = x.2 i
    · have h2 : ¬ ∀ i : Fin s, i ≠ j → x.2 i = t i := fun h2 =>
        hrest fun i hi => (h1 i hi).trans (h2 i hi)
      simp [eq_false h2]
    · simp [eq_false h1]

theorem liftWorkOp_add {k s : ℕ} (j : Fin s)
    (A B : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) :
    liftWorkOp j (A + B) = liftWorkOp j A + liftWorkOp j B := by
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [liftWorkOp, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftWorkOp_sum {α : Type*} {k s : ℕ} (j : Fin s) (S : Finset α)
    (f : α → Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ) :
    liftWorkOp j (∑ a ∈ S, f a) = ∑ a ∈ S, liftWorkOp j (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext ⟨r', t'⟩ ⟨r, t⟩
    simp [liftWorkOp]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, liftWorkOp_add, ih]

private theorem isAlgebraic_zero_C : IsAlgebraic ℚ (0 : ℂ) :=
  ⟨Polynomial.X, by intro h; have := congrArg (Polynomial.eval 1) h; simp at this, by simp⟩

private theorem isAlgebraic_one_C : IsAlgebraic ℚ (1 : ℂ) :=
  ⟨Polynomial.X - 1, by intro h; have := congrArg (Polynomial.eval 0) h; simp at this, by simp⟩

/-- Operator-sum (Kraus) representation of a selective quantum operation on `k` qubits with
classical outcome alphabet `T` and algebraic matrix entries.
-/
structure SelectiveQuantumOp (k : ℕ) (T : Type*) [Fintype T] [DecidableEq T] where
  /-- Number of Kraus operators per classical outcome. -/
  numKraus : ℕ
  /-- Kraus operators indexed by classical outcome `τ` and Kraus index `j`. -/
  kraus : T → Fin numKraus → Matrix (QubitBasis k) (QubitBasis k) ℂ
  /-- Every matrix entry is an algebraic number over `ℚ`. -/
  algebraic : ∀ (τ : T) (j : Fin numKraus) (x y : QubitBasis k), IsAlgebraic ℚ (kraus τ j x y)
  /-- Trace-preservation (completeness) condition `∑ τ j, K_{τ,j}ᴴ K_{τ,j} = I`. -/
  complete : ∑ τ : T, ∑ j : Fin numKraus, (kraus τ j)ᴴ * kraus τ j = 1

namespace SelectiveQuantumOp

/-- Identity selective quantum operation returning a fixed outcome `τ₀`. -/
@[expose] def idOp {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (τ₀ : T) :
    SelectiveQuantumOp k T where
  numKraus := 1
  kraus τ _ := if τ = τ₀ then 1 else 0
  algebraic τ _ x y := by
    by_cases hτ : τ = τ₀
    · simp only [hτ, ↓reduceIte, Matrix.one_apply]
      split_ifs
      · exact isAlgebraic_one_C
      · exact isAlgebraic_zero_C
    · simp [hτ, isAlgebraic_zero_C]
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_single τ₀]
    · simp
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Selective quantum operation given by a single algebraic unitary matrix with fixed outcome. -/
@[expose] def ofUnitary {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (τ₀ : T)
    (U : Matrix (QubitBasis k) (QubitBasis k) ℂ) (hU : Uᴴ * U = 1)
    (hAlg : ∀ x y, IsAlgebraic ℚ (U x y)) : SelectiveQuantumOp k T where
  numKraus := 1
  kraus τ _ := if τ = τ₀ then U else 0
  algebraic τ _ x y := by
    by_cases hτ : τ = τ₀
    · simpa [hτ] using hAlg x y
    · simp [hτ, isAlgebraic_zero_C]
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_single τ₀]
    · simpa using hU
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Computational-basis projective measurement classifying basis states by `f`. -/
@[expose] def ofProjective {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : QubitBasis k → T) : SelectiveQuantumOp k T where
  numKraus := 1
  kraus τ _ := Matrix.diagonal fun b => if f b = τ then (1 : ℂ) else 0
  algebraic τ _ x y := by
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact isAlgebraic_one_C
    · exact isAlgebraic_zero_C
    · exact isAlgebraic_zero_C
  complete := by
    ext x y
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single (f x)]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro τ _ hτ
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hbx : b = x
        · subst hbx; simp [Ne.symm hτ]
        · simp [hbx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hbx : b = x
      · subst hbx; simp [hxy]
      · simp [hbx]

/-- Selective quantum operation resetting any density matrix to `|0...0⟩⟨0...0|`
with outcome `τ₀`. -/
@[expose] noncomputable def resetZero {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (τ₀ : T) :
    SelectiveQuantumOp k T where
  numKraus := Fintype.card (QubitBasis k)
  kraus τ j :=
    if τ = τ₀ then
      Matrix.of fun x y =>
        if x = (fun _ => false) ∧ y = (Fintype.equivFin (QubitBasis k)).symm j then 1 else 0
    else 0
  algebraic τ j x y := by
    split_ifs
    · simp only [Matrix.of_apply]
      split_ifs
      · exact isAlgebraic_one_C
      · exact isAlgebraic_zero_C
    · exact isAlgebraic_zero_C
  complete := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single τ₀]
    · simp only [↓reduceIte, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single (Fintype.equivFin (QubitBasis k) x)]
        · rw [Finset.sum_eq_single (fun _ => false)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : x ≠ (Fintype.equivFin (QubitBasis k)).symm j := fun h =>
            hj (by rw [h, Equiv.apply_symm_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hx : x = (Fintype.equivFin (QubitBasis k)).symm j
        · have hy : y ≠ (Fintype.equivFin (QubitBasis k)).symm j := fun h => hxy (hx.trans h.symm)
          simp [hy]
        · simp [hx]
    · intro τ _ hτ
      simp [hτ]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem isAlgebraic_inv_sqrt_two : IsAlgebraic ℚ ((Real.sqrt 2 : ℂ)⁻¹) := by
  let p : Polynomial ℚ := 2 • Polynomial.X ^ 2 - 1
  have hp : p ≠ 0 := by
    intro h0
    have h := congrArg (Polynomial.eval 0) h0
    simp [p] at h
  refine ⟨p, hp, ?_⟩
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [p, map_sub, map_nsmul, map_pow, map_one, Polynomial.aeval_X, hsq]
  norm_num

/-- Fair coin flip yielding outcome `τ₀` or `τ₁` each with probability `1 / 2`, leaving the
quantum state unchanged. -/
@[expose] noncomputable def fairCoin {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) : SelectiveQuantumOp k T where
  numKraus := 1
  kraus τ _ := if τ = τ₀ ∨ τ = τ₁ then ((Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) else 0
  algebraic τ _ x y := by
    by_cases hτ : τ = τ₀ ∨ τ = τ₁
    · simp only [hτ, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa using isAlgebraic_inv_sqrt_two
      · simp [isAlgebraic_zero_C]
    · simp [hτ, isAlgebraic_zero_C]
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    let I : Matrix (QubitBasis k) (QubitBasis k) ℂ := 1
    have hpair : ∑ τ : T,
        (if τ = τ₀ ∨ τ = τ₁ then ((Real.sqrt 2 : ℂ)⁻¹) • I else 0)ᴴ *
        (if τ = τ₀ ∨ τ = τ₁ then ((Real.sqrt 2 : ℂ)⁻¹) • I else 0) =
        (((Real.sqrt 2 : ℂ)⁻¹) • I)ᴴ * (((Real.sqrt 2 : ℂ)⁻¹) • I) +
        (((Real.sqrt 2 : ℂ)⁻¹) • I)ᴴ * (((Real.sqrt 2 : ℂ)⁻¹) • I) := by
      rw [← Finset.sum_subset (s₁ := {τ₀, τ₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        simp
      · intro τ _ hτ
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
        simp [hτ.1, hτ.2]
    rw [hpair]
    dsimp only [I]
    ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, mul_one, hconj]
        have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hsq]
        norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxy, ↓reduceIte]
      have hzero : ∑ b : QubitBasis k,
          star ((Real.sqrt 2 : ℂ)⁻¹ * if b = x then 1 else 0) *
            ((Real.sqrt 2 : ℂ)⁻¹ * if b = y then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hbx : b = x
        · subst hbx; simp [hxy]
        · simp [hbx]
      rw [hzero, add_zero]

/-- Embed a `k₁`-qubit selective quantum operation into `k₂` qubits (`k₁ ≤ k₂`). -/
@[expose] def embedQubits {k₁ k₂ : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (h : k₁ ≤ k₂)
    (E : SelectiveQuantumOp k₁ T) : SelectiveQuantumOp k₂ T where
  numKraus := E.numKraus
  kraus τ j := liftQubitMatrix h (E.kraus τ j)
  algebraic τ j x y := by
    simp only [liftQubitMatrix, Matrix.of_apply]
    split_ifs
    · exact E.algebraic τ j _ _
    · exact isAlgebraic_zero_C
  complete := by
    calc
      ∑ τ : T, ∑ j : Fin E.numKraus,
          (liftQubitMatrix h (E.kraus τ j))ᴴ * liftQubitMatrix h (E.kraus τ j)
          = ∑ τ : T, ∑ j : Fin E.numKraus,
              liftQubitMatrix h ((E.kraus τ j)ᴴ * E.kraus τ j) := by
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => ?_
            rw [liftQubitMatrix_conjTranspose, ← liftQubitMatrix_mul]
      _ = liftQubitMatrix h (∑ τ : T, ∑ j : Fin E.numKraus, (E.kraus τ j)ᴴ * E.kraus τ j) := by
            rw [liftQubitMatrix_sum]
            exact Finset.sum_congr rfl fun τ _ => (liftQubitMatrix_sum h _ _).symm
      _ = 1 := by rw [E.complete, liftQubitMatrix_one]

/-- Map classical outcomes along `g : T → T'`. -/
@[expose] noncomputable def mapOutcome {k : ℕ} {T T' : Type*} [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T']
    (g : T → T') (E : SelectiveQuantumOp k T) : SelectiveQuantumOp k T' where
  numKraus := Fintype.card T * E.numKraus
  kraus τ' idx :=
    let p := (Fintype.equivFin T).symm (Fin.divNat idx)
    let j := Fin.modNat idx
    if g p = τ' then E.kraus p j else 0
  algebraic τ' idx x y := by
    dsimp only
    split_ifs
    · exact E.algebraic _ _ x y
    · exact isAlgebraic_zero_C
  complete := by
    -- Re-index `Fin (card T * numKraus)` as `T × Fin numKraus`.
    let e : Fin (Fintype.card T * E.numKraus) ≃ T × Fin E.numKraus :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin T).symm (Equiv.refl _))
    have hsplit : ∀ τ' : T',
        ∑ idx : Fin (Fintype.card T * E.numKraus),
          (if g ((Fintype.equivFin T).symm (Fin.divNat idx)) = τ' then
            E.kraus ((Fintype.equivFin T).symm (Fin.divNat idx)) (Fin.modNat idx) else 0)ᴴ *
          (if g ((Fintype.equivFin T).symm (Fin.divNat idx)) = τ' then
            E.kraus ((Fintype.equivFin T).symm (Fin.divNat idx)) (Fin.modNat idx) else 0) =
        ∑ pj : T × Fin E.numKraus,
          (if g pj.1 = τ' then (E.kraus pj.1 pj.2)ᴴ * E.kraus pj.1 pj.2 else 0) := by
      intro τ'
      refine Fintype.sum_equiv e _ _ fun idx => ?_
      have he1 : (e idx).1 = (Fintype.equivFin T).symm (Fin.divNat idx) := rfl
      have he2 : (e idx).2 = Fin.modNat idx := rfl
      rw [he1, he2]
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hinner : ∀ τ : T, ∀ j : Fin E.numKraus,
        ∑ τ' : T', (if g τ = τ' then (E.kraus τ j)ᴴ * E.kraus τ j else 0) =
          (E.kraus τ j)ᴴ * E.kraus τ j := by
      intro τ j
      rw [Finset.sum_eq_single (g τ)]
      · simp
      · intro τ' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [hinner] using E.complete

end SelectiveQuantumOp

end CslibFrontier.Computability
