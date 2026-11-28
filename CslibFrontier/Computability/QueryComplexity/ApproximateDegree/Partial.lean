module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Boolean Function Approximate Degree

This module defines bounded `ε`-approximate degree for partial Boolean functions on a promise
domain `D ⊆ BitString N`, together with its monotonicity, domain-extensionality, negation
invariance, coincidence with total approximate degree on `Set.univ`, and the quantum polynomial
method upper bound (`partialApproxDegree ε D f ≤ 2 * T`).

## Main definitions

- `CslibFrontier.Computability.QueryComplexity.IsBoundedApproxPoly`: predicate for a real
  function `p` on the Boolean cube approximating `f` within `ε` on `D` and staying in
  `[-ε, 1 + ε]` everywhere.
- `CslibFrontier.Computability.QueryComplexity.partialApproxDegree`: the bounded `ε`-approximate
  degree of `f` on promise domain `D`.
- `CslibFrontier.Computability.QueryComplexity.partialApproxDegreeStd`: the standard
  `(1 / 3)`-approximate degree of a partial Boolean function.

## Main results

- `CslibFrontier.Computability.QueryComplexity.exists_mem_lowDegree_partialApproxDegree`:
  attainment of the partial approximate degree for `0 ≤ ε`.
- `CslibFrontier.Computability.QueryComplexity.partialApproxDegree_univ_eq`: equality with total
  approximate degree when `D = Set.univ`.
- `CslibFrontier.Computability.QueryComplexity.partialApproxDegree_le_two_mul_quantum`: quantum
  polynomial method bound for partial Boolean functions.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Cslib Cslib.BitString
open scoped NNReal

/-- A real function `p : BitString N → ℝ` is a bounded `ε`-approximation to a partial Boolean
function `f` on promise domain `D ⊆ BitString N` if `|p x - f x| ≤ ε` for all `x ∈ D` and
`-ε ≤ p x ≤ 1 + ε` for all `x : BitString N`. -/
@[expose] def IsBoundedApproxPoly {N : ℕ} (D : Set (BitString N)) (f : BooleanFunction N)
    (ε : ℝ) (p : BitString N → ℝ) : Prop :=
  (∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε) ∧ (∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε)

/-- The `ε`-approximate degree of a partial Boolean function `f` on promise domain `D`:
the least total degree `d` of a polynomial `p ∈ lowDegree ℝ (Fin N) d` that is a bounded
`ε`-approximation to `f` on `D`. -/
noncomputable def partialApproxDegree {N : ℕ} (ε : ℝ) (D : Set (BitString N))
    (f : BooleanFunction N) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin N) d, IsBoundedApproxPoly D f ε p}

/-- The standard `(1 / 3)`-approximate degree of a partial Boolean function. -/
noncomputable abbrev partialApproxDegreeStd {N : ℕ} (D : Set (BitString N))
    (f : BooleanFunction N) : ℕ :=
  partialApproxDegree (1 / 3) D f

/-- A polynomial of degree at most `d` bounded-`ε`-approximating `f` on `D` bounds
`partialApproxDegree ε D f` by `d`. -/
theorem partialApproxDegree_le_of_mem_lowDegree {N d : ℕ} {ε : ℝ} {D : Set (BitString N)}
    {f : BooleanFunction N} {p : BitString N → ℝ} (hp : p ∈ lowDegree ℝ (Fin N) d)
    (happrox : IsBoundedApproxPoly D f ε p) :
    partialApproxDegree ε D f ≤ d :=
  Nat.sInf_le ⟨p, hp, happrox⟩

/-- For `0 ≤ ε`, the feasible set for `partialApproxDegree` is nonempty (witnessed by the
exact multilinear extension of `f`) and the infimum is attained. -/
theorem exists_mem_lowDegree_partialApproxDegree {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString N)) (f : BooleanFunction N) :
    ∃ p ∈ lowDegree ℝ (Fin N) (partialApproxDegree ε D f), IsBoundedApproxPoly D f ε p := by
  have hmem : N ∈ {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin N) d, IsBoundedApproxPoly D f ε p} := by
    refine ⟨fun x => bitVal ℝ (f x), ?_, ?_, ?_⟩
    · simpa only [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => bitVal ℝ (f x))
    · intro x _
      simpa using hε
    · intro x
      dsimp only
      cases f x <;> simp only [bitVal_false, bitVal_true] <;> constructor <;> linarith
  exact Nat.sInf_mem ⟨N, hmem⟩

/-- For `0 ≤ ε`, `partialApproxDegree ε D f ≤ N`. -/
theorem partialApproxDegree_le_card {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (D : Set (BitString N))
    (f : BooleanFunction N) : partialApproxDegree ε D f ≤ N := by
  refine partialApproxDegree_le_of_mem_lowDegree (p := fun x => bitVal ℝ (f x)) ?_
    ⟨fun x _ => by simpa using hε, fun x => ?_⟩
  · simpa only [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => bitVal ℝ (f x))
  · dsimp only
    cases f x <;> simp only [bitVal_false, bitVal_true] <;> constructor <;> linarith

/-- `partialApproxDegree` is antitone in the error tolerance `ε`. -/
theorem partialApproxDegree_antitone {N : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂)
    (D : Set (BitString N)) (f : BooleanFunction N) :
    partialApproxDegree ε₂ D f ≤ partialApproxDegree ε₁ D f := by
  obtain ⟨p, hp, hD, hB⟩ := exists_mem_lowDegree_partialApproxDegree hε₁ D f
  exact partialApproxDegree_le_of_mem_lowDegree hp
    ⟨fun x hx => (hD x hx).trans h,
      fun x => ⟨by linarith [(hB x).1], by linarith [(hB x).2]⟩⟩

/-- Partial approximate degree depends only on the values of `f` on the promise domain `D`. -/
theorem partialApproxDegree_congr {N : ℕ} {ε : ℝ} {D : Set (BitString N)}
    {f g : BooleanFunction N} (hfg : ∀ x ∈ D, f x = g x) :
    partialApproxDegree ε D f = partialApproxDegree ε D g := by
  refine congrArg sInf (Set.ext fun d => ?_)
  constructor <;> rintro ⟨p, hp, hD, hB⟩ <;> refine ⟨p, hp, fun x hx => ?_, hB⟩
  · rw [← hfg x hx]; exact hD x hx
  · rw [hfg x hx]; exact hD x hx

/-- Negating the output preserves `partialApproxDegree`. -/
theorem partialApproxDegree_not {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (D : Set (BitString N))
    (f : BooleanFunction N) :
    partialApproxDegree ε D (fun x => !f x) = partialApproxDegree ε D f := by
  have key (g : BooleanFunction N) :
      partialApproxDegree ε D g ≤ partialApproxDegree ε D (fun x => !g x) := by
    obtain ⟨p, hp, hD, hB⟩ := exists_mem_lowDegree_partialApproxDegree hε D (fun x => !g x)
    refine partialApproxDegree_le_of_mem_lowDegree (one_sub_mem_lowDegree hp) ⟨fun x hx => ?_, ?_⟩
    · have h1 := hD x hx
      rw [bitVal_not, ← abs_neg] at h1
      convert h1 using 2
      simp only [Pi.sub_apply, Pi.one_apply]
      ring
    · intro x
      simp only [Pi.sub_apply, Pi.one_apply]
      exact ⟨by linarith [(hB x).2], by linarith [(hB x).1]⟩
  refine le_antisymm ?_ (key f)
  simpa only [Bool.not_not] using key (fun x => !f x)

/-- On the total domain `Set.univ`, `partialApproxDegree` coincides with
`Cslib.QueryComplexity.approxDegree`. -/
theorem partialApproxDegree_univ_eq {N : ℕ} (ε : ℝ≥0) (f : BooleanFunction N) :
    partialApproxDegree (ε : ℝ) Set.univ f = Cslib.QueryComplexity.approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := Cslib.QueryComplexity.exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    refine partialApproxDegree_le_of_mem_lowDegree hp ⟨fun x _ => hpf x, fun x => ?_⟩
    have h := abs_le.mp (hpf x)
    cases hf : f x <;> simp only [hf, bitVal_false, bitVal_true] at h <;> constructor <;> linarith
  · obtain ⟨p, hp, hD, _⟩ := exists_mem_lowDegree_partialApproxDegree ε.2 Set.univ f
    exact Cslib.QueryComplexity.approxDegree_le_of_mem_lowDegree hp fun x => hD x (Set.mem_univ x)

/-- Polynomial method for partial Boolean functions: any `T`-query quantum algorithm with a unit
initial state that computes `f` on promise domain `D` with error at most `ε ≥ 0` satisfies
`partialApproxDegree ε D f ≤ 2 * T`. -/
theorem partialApproxDegree_le_two_mul_quantum {N : ℕ} {W : Type*} [Fintype W]
    {D : Set (BitString N)} {f : BooleanFunction N} {ε : ℝ} (hε : 0 ≤ ε)
    (U : ℕ → Quantum.State N W →ₗᵢ[ℂ] Quantum.State N W) {ψ₀ : Quantum.State N W}
    (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (S : Finset (Fin N × Bool × W))
    (h : ∀ x ∈ D, |Quantum.measureProb (Quantum.run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε) :
    partialApproxDegree ε D f ≤ 2 * T := by
  refine partialApproxDegree_le_of_mem_lowDegree
    (Quantum.measureProb_run_mem_lowDegree U ψ₀ T S) ⟨h, fun x => ?_⟩
  have h0 : 0 ≤ Quantum.measureProb (Quantum.run U ψ₀ x T) S := Quantum.measureProb_nonneg _ S
  have h1 : Quantum.measureProb (Quantum.run U ψ₀ x T) S ≤ 1 := by
    have hle := Quantum.measureProb_le_measureProb_univ (Quantum.run U ψ₀ x T) S
    rw [Quantum.measureProb_univ, Quantum.norm_run, hψ₀] at hle
    simpa using hle
  exact ⟨by linarith, by linarith⟩

end CslibFrontier.Computability.QueryComplexity
