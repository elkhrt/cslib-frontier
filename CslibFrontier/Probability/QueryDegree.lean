module

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Query-Degree Functionals and `k`-Wise Independent Expectations

Defines complex-valued functionals of bounded query degree on function spaces `X → Y`, proves
closure under linear combinations, complex conjugation, and multiplication (summing degrees), and
establishes exact expectation equivalence between any `k`-wise independent hash family and the
uniform distribution over all functions `X → Y` under standard Lean axioms.

## Main definitions

- `HasQueryDegree`: a functional `Φ : (X → Y) → ℂ` representable as a finite sum of terms each
  depending only on the restriction of its input function to a subset `T ⊆ X` of size at most `k`.

## Main results

- `hasQueryDegree_const`, `hasQueryDegree_single`, `HasQueryDegree.mono`: base cases and
  monotonicity.
- `HasQueryDegree.add`, `hasQueryDegree_finset_sum`, `HasQueryDegree.const_mul`,
  `HasQueryDegree.conj`, `HasQueryDegree.mul`: algebraic closure properties.
- `HasQueryDegree.expect_eq`: exact expectation identity `𝔼 i, Φ (h i) = 𝔼 f, Φ f` for every
  `k`-wise independent hash family `h` and every functional `Φ` of query degree at most `k`.
-/

public section

namespace CslibFrontier.Probability

open Finset Cslib.Probability
open scoped BigOperators

/-- A complex-valued functional `Φ : (X → Y) → ℂ` has **query degree at most `k`** if it can be
written as a finite sum of functions each depending on the restriction of `f` to a subset `T ⊆ X`
of cardinality at most `k`. -/
@[expose] def HasQueryDegree {X Y : Type*} (k : ℕ) (Φ : (X → Y) → ℂ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → Finset X), (∀ r : Fin m, #(T r) ≤ k) ∧
    ∃ G : ∀ r : Fin m, (T r → Y) → ℂ, ∀ f : X → Y, Φ f = ∑ r : Fin m, G r ((T r).restrict f)

/-- Constant functionals have query degree `0` (hence `≤ k` for every `k`). -/
theorem hasQueryDegree_const {X Y : Type*} (k : ℕ) (c : ℂ) :
    HasQueryDegree k (fun _ : X → Y => c) :=
  ⟨1, fun _ => ∅, fun _ => Nat.zero_le k, fun _ _ => c, fun _ => by simp⟩

/-- A functional depending on a single point `x : X` has query degree `≤ 1`. -/
theorem hasQueryDegree_single {X Y : Type*} (x : X) (g : Y → ℂ) :
    HasQueryDegree 1 (fun f : X → Y => g (f x)) :=
  ⟨1, fun _ => {x}, fun _ => by simp,
    fun _ v => g (v ⟨x, Finset.mem_singleton_self x⟩),
    fun _ => by simp [Finset.restrict]⟩

/-- Monotonicity of `HasQueryDegree` in the degree bound. -/
theorem HasQueryDegree.mono {X Y : Type*} {k k' : ℕ} (hk : k ≤ k')
    {Φ : (X → Y) → ℂ} (hΦ : HasQueryDegree k Φ) : HasQueryDegree k' Φ := by
  rcases hΦ with ⟨m, T, hT, G, hG⟩
  exact ⟨m, T, fun r => (hT r).trans hk, G, hG⟩

/-- `HasQueryDegree k` is closed under addition. -/
theorem HasQueryDegree.add {X Y : Type*} {k : ℕ} {Φ Ψ : (X → Y) → ℂ}
    (hΦ : HasQueryDegree k Φ) (hΨ : HasQueryDegree k Ψ) :
    HasQueryDegree k (fun f => Φ f + Ψ f) := by
  rcases hΦ with ⟨m₁, T₁, hT₁, G₁, hG₁⟩
  rcases hΨ with ⟨m₂, T₂, hT₂, G₂, hG₂⟩
  let T : Fin (m₁ + m₂) → Finset X :=
    fun r => if h : (r : ℕ) < m₁ then T₁ ⟨r, h⟩ else T₂ ⟨(r : ℕ) - m₁, by omega⟩
  refine ⟨m₁ + m₂, T, ?_, ?_, ?_⟩
  · intro r
    dsimp only [T]
    split_ifs with h
    · exact hT₁ _
    · exact hT₂ _
  · intro r v
    exact if h : (r : ℕ) < m₁ then
      G₁ ⟨r, h⟩ (fun x => v ⟨x.1, by simp [T, h]⟩)
    else
      G₂ ⟨(r : ℕ) - m₁, by omega⟩ (fun x => v ⟨x.1, by simp [T, h]⟩)
  · intro f
    dsimp only
    rw [hG₁ f, hG₂ f, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      have hlt : ((Fin.castAdd m₂ r₁ : Fin (m₁ + m₂)) : ℕ) < m₁ := r₁.isLt
      simp only [hlt, dite_true, Finset.restrict]
      rfl
    · refine Finset.sum_congr rfl fun r₂ _ => ?_
      have hge : ¬((Fin.natAdd m₁ r₂ : ℕ) < m₁) := by simp
      simp only [hge, dite_false, Finset.restrict]
      generalize_proofs h1 h2
      rw [show (⟨↑(Fin.natAdd m₁ r₂) - m₁, h1⟩ : Fin m₂) = r₂ by ext; simp]
      rfl

/-- `HasQueryDegree k` is closed under finite sums. -/
theorem hasQueryDegree_finset_sum {X Y α : Type*} {k : ℕ}
    (s : Finset α) (Φ : α → (X → Y) → ℂ) (hΦ : ∀ a ∈ s, HasQueryDegree k (Φ a)) :
    HasQueryDegree k (fun f => ∑ a ∈ s, Φ a f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasQueryDegree_const k (0 : ℂ)
  | insert a s ha ih =>
    have h1 := hΦ a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hΦ b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- `HasQueryDegree k` is closed under scalar multiplication. -/
theorem HasQueryDegree.const_mul {X Y : Type*} {k : ℕ} (c : ℂ)
    {Φ : (X → Y) → ℂ} (hΦ : HasQueryDegree k Φ) :
    HasQueryDegree k (fun f => c * Φ f) := by
  rcases hΦ with ⟨m, T, hT, G, hG⟩
  exact ⟨m, T, hT, fun r v => c * G r v, fun f => by dsimp only; rw [hG f, Finset.mul_sum]⟩

/-- `HasQueryDegree k` is closed under complex conjugation. -/
theorem HasQueryDegree.conj {X Y : Type*} {k : ℕ}
    {Φ : (X → Y) → ℂ} (hΦ : HasQueryDegree k Φ) :
    HasQueryDegree k (fun f => starRingEnd ℂ (Φ f)) := by
  rcases hΦ with ⟨m, T, hT, G, hG⟩
  exact ⟨m, T, hT, fun r v => starRingEnd ℂ (G r v), fun f => by dsimp only; rw [hG f, map_sum]⟩

/-- Multiplication adds query degrees: `HasQueryDegree k₁ Φ` and `HasQueryDegree k₂ Ψ` imply
`HasQueryDegree (k₁ + k₂) (Φ * Ψ)`. -/
theorem HasQueryDegree.mul {X Y : Type*} {k₁ k₂ : ℕ}
    {Φ Ψ : (X → Y) → ℂ} (hΦ : HasQueryDegree k₁ Φ) (hΨ : HasQueryDegree k₂ Ψ) :
    HasQueryDegree (k₁ + k₂) (fun f => Φ f * Ψ f) := by
  classical
  rcases hΦ with ⟨m₁, T₁, hT₁, G₁, hG₁⟩
  rcases hΨ with ⟨m₂, T₂, hT₂, G₂, hG₂⟩
  let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
  let T : Fin (m₁ * m₂) → Finset X := fun r => T₁ (e.symm r).1 ∪ T₂ (e.symm r).2
  refine ⟨m₁ * m₂, T, ?_, ?_, ?_⟩
  · intro r
    calc #(T r) ≤ #(T₁ (e.symm r).1) + #(T₂ (e.symm r).2) := Finset.card_union_le _ _
      _ ≤ k₁ + k₂ := Nat.add_le_add (hT₁ _) (hT₂ _)
  · intro r v
    exact G₁ (e.symm r).1 (fun x => v ⟨x.1, Finset.mem_union_left _ x.2⟩) *
      G₂ (e.symm r).2 (fun x => v ⟨x.1, Finset.mem_union_right _ x.2⟩)
  · intro f
    dsimp only
    rw [hG₁ f, hG₂ f, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.restrict]
    rw [e.symm_apply_apply]
    rfl

/-- Any functional of query degree `≤ k` has the exact same expectation over a `k`-wise
independent hash family `h` as over the uniform distribution on all functions `X → Y`. -/
theorem HasQueryDegree.expect_eq {ι X Y : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {k : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash k h)
    {Φ : (X → Y) → ℂ} (hΦ : HasQueryDegree k Φ) :
    (𝔼 i : ι, Φ (h i)) = 𝔼 f : X → Y, Φ f := by
  rcases hΦ with ⟨m, T, hT, G, hG⟩
  simp_rw [hG]
  have hid : IsKWiseIndependentHash k (id : (X → Y) → X → Y) := isKWiseIndependentHash_id k
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hh.expect_restrict (hT r) (G r), ← hid.expect_restrict (hT r) (G r)]
  rfl

end CslibFrontier.Probability
