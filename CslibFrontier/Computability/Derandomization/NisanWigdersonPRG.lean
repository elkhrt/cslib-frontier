/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Cardinality
import Mathlib.NumberTheory.Bertrand

/-!
# Combinatorial Designs, Nisan–Wigderson PRG, and Distinguisher-to-Predictor Reconstruction

This module develops the standalone theory of combinatorial `(ℓ, a)`-designs, explicit polynomial
and greedy design constructions with matching combinatorial upper bounds, the Nisan–Wigderson
pseudorandom generator, and the two-stage circuit reconstruction turning any deterministic or
randomized PRG distinguisher into a next-bit predictor circuit and then into a small circuit
approximating the hard Boolean function.

It composes directly with `Cslib.Crypto.PRG.NisanWigderson.Design`,
`Cslib.Crypto.PRG.NisanWigderson.generator`, `Cslib.Crypto.PRG.Generator.Secure`,
`Cslib.Crypto.PRG.IsCircuitTest`, and `Cslib.Circuits.Circuit` over the De Morgan basis.

## Main definitions

* `Cslib.Derandomization.NisanWigdersonPRG.disjointDesign`: the optimal pairwise-disjoint
  `(ℓ, 0)`-design of `m` blocks in `Fin (m * ℓ)`.
* `Cslib.Derandomization.NisanWigdersonPRG.evalPolyDesign`: the explicit row-major polynomial
  evaluation design over an arbitrary finite field `F` and `ℓ` distinct evaluation points,
  producing `|F| ^ (a + 1)` blocks of size `ℓ` in `Fin (ℓ * |F|)` with pairwise overlap at most `a`.
* `Cslib.Derandomization.NisanWigdersonPRG.greedyDesignOfBase`,
  `Cslib.Derandomization.NisanWigdersonPRG.greedyDesignLinear`: explicit greedy designs achieving
  `c ^ (a + 1)` blocks with universe size `O(c * ℓ ^ 2 / (a + 1))`.
* `Cslib.Derandomization.NisanWigdersonPRG.IsBalanced`: balancedness of a Boolean function on `ℓ`
  bits.
* `Cslib.Derandomization.NisanWigdersonPRG.nextBitPredictorCircuit`: the explicit De Morgan
  circuit implementing a fixed-randomness next-bit predictor from a circuit distinguisher with at
  most three additional gates.
* `Cslib.Derandomization.NisanWigdersonPRG.randomizedCircuitAdversary`: the randomized statistical
  test induced by a Boolean circuit with auxiliary uniform random coin wires.

## Main results

* `Cslib.Derandomization.NisanWigdersonPRG.packing_bound`: Johnson packing upper bound
  `m * ℓ.choose (a + 1) ≤ d.choose (a + 1)` for every `(ℓ, a)`-design of `m` blocks in `Fin d`.
* `Cslib.Derandomization.NisanWigdersonPRG.corradi_bound`,
  `Cslib.Derandomization.NisanWigdersonPRG.corradi_blockCount_mul_le`,
  `Cslib.Derandomization.NisanWigdersonPRG.corradi_seedLength_ge`: second-moment Cauchy–Schwarz
  lower bounds showing that large designs require universe size `Ω(ℓ ^ 2 / a)`.
* `Cslib.Derandomization.NisanWigdersonPRG.exists_polyDesign_of_isPrimePow`,
  `Cslib.Derandomization.NisanWigdersonPRG.exists_polyDesign_two_mul_sq`: polynomial design
  existence bounds with seed length `ℓ * q` for prime powers `q ≥ ℓ` and `2 * ℓ ^ 2` for all `ℓ`.
* `Cslib.Derandomization.NisanWigdersonPRG.pow_succ_le_length_greedyMasks`: generalized greedy
  existence bound `c ^ (a + 1) ≤ (greedyMasks d ℓ a).length` whenever
  `3 * c * ℓ ^ 2 ≤ (d - a) * (a + 1)`.
* `Cslib.Derandomization.NisanWigdersonPRG.isExpanding_generator_iff`: the Nisan–Wigderson
  generator expands iff `d < m`.
* `Cslib.Derandomization.NisanWigdersonPRG.outputDist_generator_of_disjoint_balanced`,
  `Cslib.Derandomization.NisanWigdersonPRG.secure_zero_generator_of_disjoint_balanced`: for
  pairwise-disjoint blocks (`a = 0`) and a balanced function, the generator output is exactly
  uniform.
* `Cslib.Derandomization.NisanWigdersonPRG.exists_nextBitPredictorCircuit_of_advantage`: hybrid
  argument turning any two-sided circuit distinguisher of size `S` and advantage `ε` into a
  next-bit predictor circuit of size at most `S + 3` with prediction probability at least
  `1 / 2 + ε / m`.
* `Cslib.Derandomization.NisanWigdersonPRG.exists_fixedCoinCircuit_of_randomized`: coin-fixing
  derandomization for two-sided randomized circuit distinguishers.
* `Cslib.Derandomization.NisanWigdersonPRG.exists_approximatorCircuit_of_nextBitPredictorCircuit`,
  `Cslib.Derandomization.NisanWigdersonPRG.nw_reconstruction_circuit`,
  `Cslib.Derandomization.NisanWigdersonPRG.nw_reconstruction_randomized_circuit`: full
  distinguisher-to-approximator reconstruction theorems yielding explicit De Morgan circuits
  approximating `f` on at least a `1 / 2 + ε / m` fraction of inputs.
* `Cslib.Derandomization.NisanWigdersonPRG.secure_generator_of_hardness`,
  `Cslib.Derandomization.NisanWigdersonPRG.secure_generator_of_isAverageCaseHard`,
  `Cslib.Derandomization.NisanWigdersonPRG.exists_expanding_secure_poly`,
  `Cslib.Derandomization.NisanWigdersonPRG.expanding_secure_greedy`:
  concrete PRG security theorems in `Cslib.Crypto.PRG.Generator.Secure` and end-to-end
  hardness-to-expanding-PRG constructions.
-/

public section

namespace Cslib.Derandomization.NisanWigdersonPRG

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
  Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-! ### Structural upper bounds for combinatorial designs -/

section DesignUpperBounds

variable {d ℓ a m : ℕ}

/-- **Johnson packing upper bound for combinatorial designs.** Every `(a + 1)`-element subset of
`Fin d` can be contained in at most one block of a `Design d ℓ a m`, so the `m` families of
`(a + 1)`-subsets of the blocks are pairwise disjoint subsets of `powersetCard (a + 1) univ`. -/
theorem packing_bound (D : Design d ℓ a m) :
    m * ℓ.choose (a + 1) ≤ d.choose (a + 1) := by
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin m))
      (fun i => powersetCard (a + 1) (D.block i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [mem_powersetCard] at hTi hTj
    have hsub : T ⊆ D.block i ∩ D.block j := subset_inter hTi.1 hTj.1
    have hle : a + 1 ≤ a := by
      calc a + 1 = #T := hTi.2.symm
        _ ≤ #(D.block i ∩ D.block j) := card_le_card hsub
        _ ≤ a := D.card_inter_le hij
    omega
  have hsub : (univ : Finset (Fin m)).biUnion (fun i => powersetCard (a + 1) (D.block i)) ⊆
      powersetCard (a + 1) (univ : Finset (Fin d)) := by
    intro T hT
    rcases mem_biUnion.mp hT with ⟨i, _, hTi⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hTi).2⟩
  calc m * ℓ.choose (a + 1)
      = ∑ i : Fin m, #(powersetCard (a + 1) (D.block i)) := by
        simp [card_powersetCard, D.card_block]
    _ = #((univ : Finset (Fin m)).biUnion (fun i => powersetCard (a + 1) (D.block i))) :=
        (card_biUnion hdisj).symm
    _ ≤ #(powersetCard (a + 1) (univ : Finset (Fin d))) := card_le_card hsub
    _ = d.choose (a + 1) := by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- **Corrádi second-moment bound for combinatorial designs.** Double-counting incidences and
ordered pairs of incidences, combined with Cauchy–Schwarz on element degrees, yields
`m * ℓ ^ 2 ≤ d * (ℓ + (m - 1) * a)` whenever `0 < m`. -/
theorem corradi_bound (D : Design d ℓ a m) (hm : 0 < m) :
    m * ℓ ^ 2 ≤ d * (ℓ + (m - 1) * a) := by
  let deg : Fin d → ℕ := fun u => #{i : Fin m | u ∈ D.block i}
  have hdeg_sum : ∑ u : Fin d, deg u = m * ℓ := by
    have h1 : ∀ u : Fin d, deg u = ∑ i : Fin m, if u ∈ D.block i then 1 else 0 := fun u => by
      simp [deg]
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ i : Fin m, ∑ u : Fin d, (if u ∈ D.block i then 1 else 0)
        = ∑ i : Fin m, #(D.block i) := by
          refine sum_congr rfl fun i _ => ?_
          simp
      _ = m * ℓ := by simp [D.card_block]
  have hdeg_sq : ∑ u : Fin d, deg u ^ 2 ≤ m * ℓ + m * (m - 1) * a := by
    have hsq_eq : ∑ u : Fin d, deg u ^ 2 = ∑ i : Fin m, ∑ j : Fin m, #(D.block i ∩ D.block j) := by
      have hterm : ∀ u : Fin d,
          deg u ^ 2 = ∑ i : Fin m, ∑ j : Fin m, if u ∈ D.block i ∩ D.block j then 1 else 0 := by
        intro u
        have h1 : deg u = ∑ i : Fin m, if u ∈ D.block i then 1 else 0 := by simp [deg]
        rw [sq, h1, Finset.sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases hi : u ∈ D.block i <;> by_cases hj : u ∈ D.block j <;> simp [hi, hj]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp
    rw [hsq_eq]
    have hsplit : ∀ i : Fin m,
        ∑ j : Fin m, #(D.block i ∩ D.block j) ≤ ℓ + (m - 1) * a := by
      intro i
      rw [← Finset.add_sum_erase _ _ (mem_univ i), inter_self, D.card_block i]
      refine Nat.add_le_add_left ?_ ℓ
      calc ∑ j ∈ univ.erase i, #(D.block i ∩ D.block j)
          ≤ ∑ _j ∈ univ.erase i, a :=
            sum_le_sum fun j hj => D.card_inter_le (ne_of_mem_erase hj).symm
        _ = (m - 1) * a := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]
    calc ∑ i : Fin m, ∑ j : Fin m, #(D.block i ∩ D.block j)
        ≤ ∑ _i : Fin m, (ℓ + (m - 1) * a) := sum_le_sum fun i _ => hsplit i
      _ = m * (ℓ + (m - 1) * a) := by simp
      _ = m * ℓ + m * (m - 1) * a := by ring
  have hcs : (∑ u : Fin d, deg u) ^ 2 ≤ d * ∑ u : Fin d, deg u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := fun u => (deg u : ℤ))
    simp only [card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  rw [hdeg_sum] at hcs
  have hmul : m * (m * ℓ ^ 2) ≤ m * (d * (ℓ + (m - 1) * a)) := by
    calc m * (m * ℓ ^ 2) = (m * ℓ) ^ 2 := by ring
      _ ≤ d * ∑ u : Fin d, deg u ^ 2 := hcs
      _ ≤ d * (m * ℓ + m * (m - 1) * a) := Nat.mul_le_mul_left d hdeg_sq
      _ = m * (d * (ℓ + (m - 1) * a)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hm

/-- **Corrádi / Johnson block-count inequality.** Whenever `0 < m` and `d * a < ℓ ^ 2`, every
`Design d ℓ a m` satisfies `m * (ℓ ^ 2 - d * a) ≤ d * (ℓ - a)`. -/
theorem corradi_blockCount_mul_le (D : Design d ℓ a m) (hm : 0 < m) (h : d * a < ℓ ^ 2) :
    m * (ℓ ^ 2 - d * a) ≤ d * (ℓ - a) := by
  have hℓd : ℓ ≤ d := by
    have := card_le_univ (D.block ⟨0, hm⟩)
    simpa only [D.card_block, card_univ, Fintype.card_fin] using this
  have haℓ : a ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    have : ℓ * ℓ ≤ d * a := Nat.mul_le_mul hℓd hlt.le
    rw [← sq] at this
    omega
  have hcb := corradi_bound D hm
  have h1 : m * (ℓ ^ 2 - d * a) + m * (d * a) = m * ℓ ^ 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h.le]
  have h2 : d * (ℓ + (m - 1) * a) + d * a = d * ℓ + m * (d * a) := by
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    calc d * (ℓ + (m - 1) * a) + d * a
        = d * ℓ + d * (((m - 1) + 1) * a) := by ring
      _ = d * ℓ + m * (d * a) := by rw [hm1]; ring
  have h3 : d * (ℓ - a) + d * a = d * ℓ := by
    rw [← Nat.mul_add, Nat.sub_add_cancel haℓ]
  omega

/-- **Corrádi lower bound on universe size.** For any nonempty design with `0 < ℓ`, the universe
size satisfies `m * ℓ ^ 2 / (ℓ + (m - 1) * a) ≤ d`. In particular, designs with `m` superlinear
in `ℓ` require `d = Ω(ℓ ^ 2 / a)`. -/
theorem corradi_seedLength_ge (D : Design d ℓ a m) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ((m : ℝ) * ℓ ^ 2) / (ℓ + (m - 1 : ℕ) * a) ≤ d := by
  have hden : (0 : ℝ) < (ℓ : ℝ) + ((m - 1 : ℕ) : ℝ) * a := by positivity
  rw [div_le_iff₀ hden]
  have hnat : ((m * ℓ ^ 2 : ℕ) : ℝ) ≤ ((d * (ℓ + (m - 1) * a) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (corradi_bound D hm)
  push_cast at hnat
  linarith

end DesignUpperBounds

/-! ### Explicit combinatorial design constructions and existence bounds -/

section DisjointDesign

/-- **Disjoint-block design (`a = 0`).** Partitions `Fin (m * ℓ)` into `m` pairwise-disjoint
contiguous blocks of size `ℓ` via `finProdFinEquiv`. -/
def disjointDesign (m ℓ : ℕ) : Design (m * ℓ) ℓ 0 m where
  block i := univ.map ⟨fun j : Fin ℓ => finProdFinEquiv (i, j),
    fun _ _ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  card_block i := by rw [card_map, card_univ, Fintype.card_fin]
  card_inter_le {i j} hij := by
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_inter, mem_map, mem_map] at hu
    rcases hu with ⟨⟨k₁, _, hk₁⟩, ⟨k₂, _, hk₂⟩⟩
    have hprod := finProdFinEquiv.injective (hk₁.trans hk₂.symm)
    exact hij (Prod.ext_iff.mp hprod).1

/-- Membership in block `i` of `disjointDesign m ℓ`. -/
@[simp]
theorem mem_block_disjointDesign {m ℓ : ℕ} (i : Fin m) (u : Fin (m * ℓ)) :
    u ∈ (disjointDesign m ℓ).block i ↔ (finProdFinEquiv.symm u).1 = i := by
  simp only [disjointDesign, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i
    rw [Equiv.symm_apply_apply]
  · intro h
    refine ⟨(finProdFinEquiv.symm u).2, ?_⟩
    change finProdFinEquiv (i, (finProdFinEquiv.symm u).2) = u
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Reading block `i` of `disjointDesign m ℓ` reads row `i` in increasing column order. -/
@[simp]
theorem restrict_disjointDesign {α : Type*} {m ℓ : ℕ} (i : Fin m) (z : Fin (m * ℓ) → α)
    (j : Fin ℓ) :
    (disjointDesign m ℓ).restrict i z j = z (finProdFinEquiv (i, j)) := by
  let f : Fin ℓ → Fin (m * ℓ) := fun k => finProdFinEquiv (i, k)
  have hmono : StrictMono f := fun k₁ k₂ hk => by
    simp only [f, Fin.lt_def, finProdFinEquiv_apply_val]
    omega
  have hmem : ∀ k : Fin ℓ, f k ∈ (disjointDesign m ℓ).block i := fun k => by
    simp [f]
  rw [Design.restrict_apply, ← orderEmbOfFin_unique _ hmem hmono]

end DisjointDesign

section PolynomialDesign

variable {F : Type*} [Field F] [Fintype F]

/-- The block of row-major points `(j, P_c(pts j))` in `Fin (ℓ * |F|)` for the polynomial with
coefficient vector `c : Fin (a + 1) → F` evaluated at `pts : Fin ℓ ↪ F`. -/
private noncomputable def evalPolyBlock {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ) (c : Fin (a + 1) → F) :
    Finset (Fin (ℓ * Fintype.card F)) :=
  univ.map ⟨fun j : Fin ℓ =>
      finProdFinEquiv (j, Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts j ^ (k : ℕ))),
    fun _ _ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1⟩

private theorem card_evalPolyBlock {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ) (c : Fin (a + 1) → F) :
    #(evalPolyBlock pts a c) = ℓ := by
  rw [evalPolyBlock, card_map, card_univ, Fintype.card_fin]

private theorem mem_evalPolyBlock {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ) (c : Fin (a + 1) → F)
    (p : Fin (ℓ * Fintype.card F)) :
    p ∈ evalPolyBlock pts a c ↔
      (finProdFinEquiv.symm p).2 =
        Fintype.equivFin F
          (∑ k : Fin (a + 1), c k * pts (finProdFinEquiv.symm p).1 ^ (k : ℕ)) := by
  simp only [evalPolyBlock, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    change (finProdFinEquiv.symm
      (finProdFinEquiv (j, Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts j ^ (k : ℕ))))).2 =
      Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts
        (finProdFinEquiv.symm (finProdFinEquiv
          (j, Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts j ^ (k : ℕ))))).1 ^ (k : ℕ))
    rw [Equiv.symm_apply_apply]
  · intro h
    refine ⟨(finProdFinEquiv.symm p).1, ?_⟩
    change finProdFinEquiv ((finProdFinEquiv.symm p).1,
      Fintype.equivFin F
        (∑ k : Fin (a + 1), c k * pts (finProdFinEquiv.symm p).1 ^ (k : ℕ))) = p
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem card_evalPolyBlock_inter_le {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ)
    {c c' : Fin (a + 1) → F} (hcc' : c ≠ c') :
    #(evalPolyBlock pts a c ∩ evalPolyBlock pts a c') ≤ a := by
  classical
  refine (card_le_card_of_injOn
    (fun p => (pts (finProdFinEquiv.symm p).1,
      (Fintype.equivFin F).symm (finProdFinEquiv.symm p).2))
    (fun p hp => ?_) (fun p _ p' _ hpp' => ?_)).trans
    (by simpa only [Nat.add_sub_cancel] using
      card_polynomialBlock_inter_le (F := F) (k := a + 1) hcc')
  · simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_evalPolyBlock,
      mem_polynomialBlock] at hp ⊢
    rw [hp.1, Equiv.symm_apply_apply]
    exact ⟨rfl, (Fintype.equivFin F).injective (hp.1.symm.trans hp.2)⟩
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hpp'
    exact finProdFinEquiv.symm.injective (Prod.ext hpp'.1 hpp'.2)

/-- **Explicit row-major polynomial evaluation design.** Given a finite field `F` of order `q`,
an injection `pts : Fin ℓ ↪ F` of `ℓ` distinct evaluation points, and a degree bound `a`, the
graphs of all `q ^ (a + 1)` polynomials of degree at most `a` over `F` restricted to `pts` form a
`Design (ℓ * q) ℓ a (q ^ (a + 1))`. -/
noncomputable def evalPolyDesign {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ) :
    Design (ℓ * Fintype.card F) ℓ a (Fintype.card F ^ (a + 1)) where
  block i := evalPolyBlock pts a
    ((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (a + 1) → F) =
      Fintype.card F ^ (a + 1))).symm i)
  card_block i := card_evalPolyBlock pts a _
  card_inter_le hij := card_evalPolyBlock_inter_le pts a (Equiv.symm_apply_eq _ |>.not.mpr (by
    simpa [Equiv.apply_symm_apply] using hij))

/-- Reading block `i` of `evalPolyDesign pts a` returns the seed bit at row `j` and column
`P_i(pts j)`. -/
theorem restrict_evalPolyDesign {α : Type*} {ℓ : ℕ} (pts : Fin ℓ ↪ F) (a : ℕ)
    (i : Fin (Fintype.card F ^ (a + 1))) (z : Fin (ℓ * Fintype.card F) → α) (j : Fin ℓ) :
    (evalPolyDesign pts a).restrict i z j =
      z (finProdFinEquiv (j, Fintype.equivFin F
        (∑ k : Fin (a + 1),
          ((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (a + 1) → F) =
            Fintype.card F ^ (a + 1))).symm i) k * pts j ^ (k : ℕ)))) := by
  let c := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (a + 1) → F) =
    Fintype.card F ^ (a + 1))).symm i
  let g : Fin ℓ → Fin (ℓ * Fintype.card F) :=
    fun r => finProdFinEquiv (r, Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts r ^ (k : ℕ)))
  have hmono : StrictMono g := fun r₁ r₂ hr => by
    simp only [g, Fin.lt_def, finProdFinEquiv_apply_val]
    have hlt := (Fintype.equivFin F (∑ k : Fin (a + 1), c k * pts r₁ ^ (k : ℕ))).isLt
    have hmul : Fintype.card F * (r₁ : ℕ) + Fintype.card F ≤ Fintype.card F * (r₂ : ℕ) :=
      Nat.mul_succ (Fintype.card F) r₁ ▸ Nat.mul_le_mul_left _ hr
    omega
  have hmem : ∀ r : Fin ℓ, g r ∈ (evalPolyDesign pts a).block i := fun r => by
    change g r ∈ evalPolyBlock pts a c
    rw [evalPolyBlock, mem_map]
    exact ⟨r, mem_univ _, rfl⟩
  rw [Design.restrict_apply, ← orderEmbOfFin_unique _ hmem hmono]

/-- **Polynomial design existence for arbitrary prime powers.** For any prime power `q ≥ ℓ` and any
overlap bound `a`, there exists a `Design (ℓ * q) ℓ a (q ^ (a + 1))`. -/
theorem exists_polyDesign_of_isPrimePow {q ℓ : ℕ} (hq : IsPrimePow q) (hℓq : ℓ ≤ q) (a : ℕ) :
    Nonempty (Design (ℓ * q) ℓ a (q ^ (a + 1))) := by
  classical
  obtain ⟨_⟩ := Fintype.nonempty_field_iff.2
    (by rwa [Fintype.card_fin] : IsPrimePow (Fintype.card (Fin q)))
  have hcard : Fintype.card (Fin q) = q := Fintype.card_fin q
  let pts : Fin ℓ ↪ Fin q := Fin.castLEEmb hℓq
  have D := evalPolyDesign (F := Fin q) pts a
  exact ⟨hcard ▸ D⟩

/-- **Polynomial design existence with seed length `2 * ℓ ^ 2`.** For all `ℓ` and `a`, there exists
a `Design (2 * ℓ ^ 2) ℓ a ((ℓ + 1) ^ (a + 1))`, obtained by choosing a prime `p` with
`ℓ < p ≤ 2 * ℓ` via Bertrand's postulate and restricting polynomial graphs to `ℓ` points. -/
theorem exists_polyDesign_two_mul_sq (ℓ a : ℕ) :
    Nonempty (Design (2 * ℓ ^ 2) ℓ a ((ℓ + 1) ^ (a + 1))) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨⟨fun _ => ∅, fun _ => card_empty, fun _ => by simp⟩⟩
  obtain ⟨p, hp, hℓp, hp2ℓ⟩ := Nat.exists_prime_lt_and_le_two_mul ℓ hℓ.ne'
  obtain ⟨D⟩ := exists_polyDesign_of_isPrimePow hp.prime.isPrimePow hℓp.le a
  refine ⟨D.castLE ?_ le_rfl le_rfl (Nat.pow_le_pow_left hℓp (a + 1))⟩
  calc ℓ * p ≤ ℓ * (2 * ℓ) := Nat.mul_le_mul_left ℓ hp2ℓ
    _ = 2 * ℓ ^ 2 := by ring

end PolynomialDesign

section GreedyDesign

/-- **Generalized greedy design size lower bound.** For any base `c`, if `a < ℓ` and
`3 * c * ℓ ^ 2 ≤ (d - a) * (a + 1)`, then the greedy design `greedyMasks d ℓ a` contains at least
`c ^ (a + 1)` blocks. -/
theorem pow_succ_le_length_greedyMasks {d ℓ a c : ℕ} (haℓ : a < ℓ)
    (hd : 3 * c * ℓ ^ 2 ≤ (d - a) * (a + 1)) :
    c ^ (a + 1) ≤ (greedyMasks d ℓ a).length := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  set k := a + 1
  have hℓd : ℓ ≤ d := by
    have h1 : 3 * ℓ * ℓ ≤ (d - a) * ℓ := by
      calc 3 * ℓ * ℓ = 3 * 1 * ℓ ^ 2 := by ring
        _ ≤ 3 * c * ℓ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hc)
        _ ≤ (d - a) * k := hd
        _ ≤ (d - a) * ℓ := Nat.mul_le_mul_left _ haℓ
    have h2 : 3 * ℓ ≤ d - a := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega
  have hpow : c ^ k * ℓ ^ (2 * k) * 3 ^ k ≤ (d - a) ^ k * k.factorial * 3 ^ k := by
    calc c ^ k * ℓ ^ (2 * k) * 3 ^ k
        = (3 * c * ℓ ^ 2) ^ k := by
          rw [mul_pow, mul_pow, pow_mul]
          ring
      _ ≤ ((d - a) * k) ^ k := Nat.pow_le_pow_left hd k
      _ = (d - a) ^ k * k ^ k := mul_pow _ _ _
      _ ≤ (d - a) ^ k * (3 ^ k * k.factorial) :=
          Nat.mul_le_mul_left _ (Nat.pow_self_le_three_pow_mul_factorial k)
      _ = (d - a) ^ k * k.factorial * 3 ^ k := by ring
  have hpow' : c ^ k * ℓ ^ (2 * k) ≤ (d - a) ^ k * k.factorial :=
    Nat.le_of_mul_le_mul_right hpow (by positivity)
  have hℓ_choose : ℓ.choose k * k.factorial ≤ ℓ ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow ℓ k
  have hd_choose : (d - a) ^ k ≤ d.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hsub := Nat.pow_sub_le_descFactorial d k
    rwa [show d + 1 - k = d - a by omega] at hsub
  have hchoose : c ^ k * ℓ.choose k ^ 2 ≤ d.choose k := by
    refine Nat.le_of_mul_le_mul_right (c := k.factorial * k.factorial) ?_ (by positivity)
    calc c ^ k * ℓ.choose k ^ 2 * (k.factorial * k.factorial)
        = c ^ k * (ℓ.choose k * k.factorial) ^ 2 := by ring
      _ ≤ c ^ k * (ℓ ^ k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ_choose 2)
      _ = c ^ k * ℓ ^ (2 * k) := by ring
      _ ≤ (d - a) ^ k * k.factorial := hpow'
      _ ≤ d.choose k * k.factorial * k.factorial := Nat.mul_le_mul_right _ hd_choose
      _ = d.choose k * (k.factorial * k.factorial) := by ring
  have hpos : 0 < ℓ.choose k ^ 2 := pow_pos (Nat.choose_pos haℓ) 2
  have hmax := choose_le_length_greedyMasks_mul (ℓ := d) (n := ℓ) (a := a) haℓ hℓd
  exact Nat.le_of_mul_le_mul_right (hchoose.trans hmax) hpos

/-- Explicit greedy design with `c ^ (a + 1)` blocks whenever `a < ℓ` and
`3 * c * ℓ ^ 2 ≤ (d - a) * (a + 1)`. -/
def greedyDesignOfBase {d ℓ a c : ℕ} (haℓ : a < ℓ) (hd : 3 * c * ℓ ^ 2 ≤ (d - a) * (a + 1)) :
    Design d ℓ a (c ^ (a + 1)) :=
  Design.greedy d ℓ a (c ^ (a + 1)) (pow_succ_le_length_greedyMasks haℓ hd)

/-- **Explicit greedy design with universe size `3 * c * ℓ ^ 2 / (a + 1) + a + 1`.** For any
`a < ℓ` and base `c`, this produces `c ^ (a + 1)` blocks in universe `O(c * ℓ ^ 2 / (a + 1))`,
giving linear seed length when `a = Θ(ℓ)`. -/
def greedyDesignLinear (ℓ a c : ℕ) (haℓ : a < ℓ) :
    Design (3 * c * ℓ ^ 2 / (a + 1) + a + 1) ℓ a (c ^ (a + 1)) :=
  greedyDesignOfBase haℓ (by
    set q := 3 * c * ℓ ^ 2 / (a + 1)
    have hsub : q + a + 1 - a = q + 1 := by
      rw [Nat.add_right_comm q a 1, Nat.add_sub_cancel]
    rw [hsub, Nat.add_mul, one_mul]
    have hlt : 3 * c * ℓ ^ 2 < q * (a + 1) + (a + 1) :=
      Nat.lt_div_mul_add (a := 3 * c * ℓ ^ 2) (b := a + 1) (Nat.succ_pos a)
    exact hlt.le)

end GreedyDesign

/-! ### Expansion and disjoint-block uniformity of the Nisan–Wigderson generator -/

section GeneratorProperties

variable {d ℓ a m : ℕ}

/-- The Nisan–Wigderson generator on `d`-bit seeds with `m`-bit outputs expands if and only if
`d < m`. -/
theorem isExpanding_generator_iff (D : Design d ℓ a m) (f : BooleanFunction ℓ) :
    (generator D f).IsExpanding ↔ d < m := by
  simp only [Generator.IsExpanding, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact Nat.pow_lt_pow_iff_right one_lt_two

/-- A Boolean function on `ℓ` bits is *balanced* when it outputs `true` on half of all inputs,
written without division as `2 * #{x | f x = true} = 2 ^ ℓ`. -/
@[expose] def IsBalanced (f : BooleanFunction ℓ) : Prop :=
  2 * #{x : BitString ℓ | f x = true} = 2 ^ ℓ

/-- A balanced Boolean function takes every output value `b : Bool` on half of all inputs. -/
theorem two_mul_card_eq_of_isBalanced {f : BooleanFunction ℓ} (hf : IsBalanced f) (b : Bool) :
    2 * #{x : BitString ℓ | f x = b} = 2 ^ ℓ := by
  cases b
  · have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString ℓ)))
      (fun x => f x = true)
    have hfalse : #{x : BitString ℓ | ¬ f x = true} = #{x : BitString ℓ | f x = false} := by
      refine congrArg _ (filter_congr fun x _ => ?_)
      cases f x <;> simp
    rw [hfalse, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hsplit
    unfold IsBalanced at hf
    omega
  · exact hf

/-- For a disjoint-block design (`a = 0`), the `m` blocks and the complement of their union
partition `Fin d` into `(Fin m × Fin ℓ) ⊕ {u // u ∉ ⋃ i, D.block i}`. -/
private noncomputable def disjointCoordEquiv (D : Design d ℓ 0 m) :
    (Fin m × Fin ℓ) ⊕ {u : Fin d // ∀ i : Fin m, u ∉ D.block i} ≃ Fin d := by
  let S : Finset (Fin d) := univ.biUnion D.block
  have hdisj : ∀ {i j : Fin m}, i ≠ j → Disjoint (D.block i) (D.block j) := by
    intro i j hij
    rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
    exact Nat.le_zero.mp (D.card_inter_le hij)
  let fBlock : Fin m × Fin ℓ → {u : Fin d // u ∈ S} := fun p =>
    ⟨(D.block p.1).orderEmbOfFin (D.card_block p.1) p.2,
      mem_biUnion.mpr ⟨p.1, mem_univ _, orderEmbOfFin_mem _ _ _⟩⟩
  have hfBlock : Function.Bijective fBlock := by
    constructor
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
      have hval : (D.block i₁).orderEmbOfFin (D.card_block i₁) k₁ =
          (D.block i₂).orderEmbOfFin (D.card_block i₂) k₂ := congrArg Subtype.val h
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (orderEmbOfFin_mem _ _ k₁)
          (hval ▸ orderEmbOfFin_mem _ _ k₂)
      subst hi
      exact Prod.ext rfl ((D.block i₁).orderEmbOfFin (D.card_block i₁) |>.injective hval)
    · rintro ⟨u, hu⟩
      rcases mem_biUnion.mp hu with ⟨i, _, hi⟩
      refine ⟨(i, ((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨u, hi⟩), Subtype.ext ?_⟩
      change ((D.block i).orderEmbOfFin (D.card_block i))
        (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨u, hi⟩) = u
      rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  let eBlock : Fin m × Fin ℓ ≃ {u : Fin d // u ∈ S} := Equiv.ofBijective fBlock hfBlock
  let eCompl : {u : Fin d // ∀ i : Fin m, u ∉ D.block i} ≃ {u : Fin d // u ∉ S} :=
    Equiv.subtypeEquivRight fun u => by simp [S]
  exact (Equiv.sumCongr eBlock eCompl).trans (Equiv.sumCompl (· ∈ S))

/-- **Exact uniformity of the disjoint-block Nisan–Wigderson generator.** If `D : Design d ℓ 0 m`
has pairwise-disjoint blocks and `f : BooleanFunction ℓ` is balanced, then `generator D f` maps
the uniform seed distribution to the exact uniform distribution on `BitString m`. -/
theorem outputDist_generator_of_disjoint_balanced (D : Design d ℓ 0 m) {f : BooleanFunction ℓ}
    (hf : IsBalanced f) :
    (generator D f).outputDist = uniformOfFintype (BitString m) := by
  classical
  let U := {u : Fin d // ∀ i : Fin m, u ∉ D.block i}
  let e : (Fin m × Fin ℓ) ⊕ U ≃ Fin d := disjointCoordEquiv D
  let eSeed : ((Fin m → BitString ℓ) × (U → Bool)) ≃ BitString d :=
    (Equiv.prodCongr (Equiv.curry (Fin m) (Fin ℓ) Bool).symm (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl Bool)))
  have hrestrict : ∀ (xs : Fin m → BitString ℓ) (r : U → Bool) (i : Fin m),
      D.restrict i (eSeed (xs, r)) = xs i := by
    intro xs r i
    funext k
    simp only [Design.restrict_apply, eSeed, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Function.comp_apply]
    have he_inv : e.symm ((D.block i).orderEmbOfFin (D.card_block i) k) = Sum.inl (i, k) := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [he_inv]
    rfl
  have hcard_sum : m * ℓ + Fintype.card U = d := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h
  ext y
  rw [Generator.outputDist, PMF.map_apply, uniformOfFintype_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilter : #{a : Fin d → Bool | y = generator D f a} =
      #{z : BitString d | generator D f z = y} :=
    congrArg Finset.card (Finset.ext fun z => by simp [eq_comm])
  rw [hfilter]
  have hcard_fiber : #{z : BitString d | generator D f z = y} =
      (∏ i : Fin m, #{x : BitString ℓ | f x = y i}) * 2 ^ Fintype.card U := by
    have h1 : #{z : BitString d | generator D f z = y} =
        #{p : (Fin m → BitString ℓ) × (U → Bool) | ∀ i : Fin m, f (p.1 i) = y i} := by
      refine card_equiv eSeed.symm fun z => ?_
      simp only [mem_filter, mem_univ, true_and]
      have hz : z = eSeed (eSeed.symm z) := (eSeed.apply_symm_apply z).symm
      constructor
      · intro h i
        have hi := congrFun h i
        rw [hz] at hi
        simpa only [generator_apply, hrestrict] using hi
      · intro h
        rw [hz]
        funext i
        simpa only [generator_apply, hrestrict] using h i
    rw [h1]
    have hprod :
        ({p : (Fin m → BitString ℓ) × (U → Bool) | ∀ i : Fin m, f (p.1 i) = y i} : Finset _) =
        ({xs : Fin m → BitString ℓ | ∀ i : Fin m, f (xs i) = y i} : Finset _) ×ˢ
          (univ : Finset (U → Bool)) := by
      ext ⟨xs, r⟩
      simp
    rw [hprod, card_product, card_univ, Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hpi : ({xs : Fin m → BitString ℓ | ∀ i : Fin m, f (xs i) = y i} : Finset _) =
        Fintype.piFinset fun i : Fin m => {x : BitString ℓ | f x = y i} := by
      ext xs
      simp
    rw [hpi, Fintype.card_piFinset]
  have hcount : 2 ^ m * #{z : BitString d | generator D f z = y} = 2 ^ d := by
    rw [hcard_fiber, ← mul_assoc]
    calc 2 ^ m * (∏ i : Fin m, #{x : BitString ℓ | f x = y i}) * 2 ^ Fintype.card U
        = (∏ i : Fin m, (2 * #{x : BitString ℓ | f x = y i})) * 2 ^ Fintype.card U := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      _ = (∏ _i : Fin m, 2 ^ ℓ) * 2 ^ Fintype.card U := by
          congr 1
          exact prod_congr rfl fun i _ => two_mul_card_eq_of_isBalanced hf (y i)
      _ = 2 ^ (m * ℓ + Fintype.card U) := by
          rw [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, mul_comm ℓ m]
      _ = 2 ^ d := by rw [hcard_sum]
  have hcountE : (2 ^ m : ℝ≥0∞) * (#{z : BitString d | generator D f z = y} : ℝ≥0∞) =
      (2 ^ d : ℝ≥0∞) := by
    exact_mod_cast hcount
  have h2m_ne0 : (2 ^ m : ℝ≥0∞) ≠ 0 := by positivity
  have h2m_top : (2 ^ m : ℝ≥0∞) ≠ ⊤ := by simp
  have h2d_ne0 : (2 ^ d : ℝ≥0∞) ≠ 0 := by positivity
  have h2d_top : (2 ^ d : ℝ≥0∞) ≠ ⊤ := by simp
  have hmul : (2 ^ m : ℝ≥0∞) * ((#{z : BitString d | generator D f z = y} : ℝ≥0∞) *
      (2 ^ d : ℝ≥0∞)⁻¹) = (2 ^ m : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹ := by
    rw [← mul_assoc, hcountE, ENNReal.mul_inv_cancel h2d_ne0 h2d_top,
      ENNReal.mul_inv_cancel h2m_ne0 h2m_top]
  exact (ENNReal.mul_right_inj h2m_ne0 h2m_top).mp hmul

/-- A disjoint-block Nisan–Wigderson generator on a balanced Boolean function has zero advantage
against all (even computationally unbounded) adversaries. -/
theorem secure_zero_generator_of_disjoint_balanced (D : Design d ℓ 0 m) {f : BooleanFunction ℓ}
    (hf : IsBalanced f) :
    (generator D f).Secure (fun _ => True) 0 := by
  intro adv _
  simp only [Generator.advantage, Generator.realExperiment, Generator.idealExperiment,
    outputDist_generator_of_disjoint_balanced D hf, sub_self, abs_zero, NNReal.coe_zero, le_refl]

end GeneratorProperties

/-! ### Hybrid argument: circuit distinguisher to next-bit predictor circuit -/

section DistinguisherToPredictor

/-- The density of inputs where a negated Boolean predicate holds is `1` minus the density where
the predicate holds. -/
private theorem dens_not_eq_one_sub {X : Type*} [Fintype X] [Nonempty X] (p : X → Bool) :
    (dens {x : X | (!p x) = true} : ℝ) = 1 - (dens {x : X | p x = true} : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hsum : #{x : X | p x = true} + #{x : X | (!p x) = true} = Fintype.card X := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => p x = true)
    have hneg : #{x : X | ¬ p x = true} = #{x : X | (!p x) = true} := by
      refine congrArg Finset.card (filter_congr fun x _ => ?_)
      cases p x <;> simp
    rw [hneg, card_univ] at h
    exact h
  rw [nnratCast_dens, nnratCast_dens, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast (add_comm _ _).trans hsum

variable {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m : ℕ}

/-- The substitution feeding the first `i` inputs from `Fin i`, input `i` from constant `r`,
and inputs after `i` from constants `u j`. -/
private def nextBitSubst (i : Fin m) (r : Bool) (u : BitString m) : Fin m → Fin i ⊕ Bool :=
  fun j => if h : (j : ℕ) < i then .inl ⟨j, h⟩ else if j = i then .inr r else .inr (u j)

private theorem substitute_nextBitSubst (i : Fin m) (r : Bool) (u : BitString m)
    (x : BitString i) :
    substitute (nextBitSubst i r u) x =
      fun j : Fin m => if h : (j : ℕ) < i then x ⟨j, h⟩ else if j = i then r else u j := by
  funext j
  by_cases hlt : (j : ℕ) < i
  · simp [substitute, nextBitSubst, hlt]
  · by_cases hji : j = i
    · simp [substitute, nextBitSubst, hji]
    · simp [substitute, nextBitSubst, hlt, hji]

/-- **Explicit next-bit predictor circuit.** Given a circuit distinguisher `C` on `m` bits, an
index `i : Fin m`, a candidate bit `r`, a sign bit `flip`, and suffix padding `u`, this circuit
hardwires the suffix bits `(r, u_{i+1}, ..., u_{m-1})` via two shared constant gates and applies
a single NOT gate when `r ^^ flip = false`. Its size is at most `C.size + 3`. -/
def nextBitPredictorCircuit (C : Circuit signature m 1) (i : Fin m) (r flip : Bool)
    (u : BitString m) : Circuit signature i 1 :=
  let base := C.comp (substituteCircuit (nextBitSubst i r u))
  if r ^^ flip then base
  else (Circuit.oneGate (σ := signature) .not fun _ => (0 : Fin 1)).comp base

/-- `nextBitPredictorCircuit` adds at most three gates to the distinguisher circuit `C`: two
shared constant gates for the hardwired suffix and at most one output negation gate. -/
theorem size_nextBitPredictorCircuit_le (C : Circuit signature m 1) (i : Fin m) (r flip : Bool)
    (u : BitString m) :
    (nextBitPredictorCircuit C i r flip u).size ≤ C.size + 3 := by
  unfold nextBitPredictorCircuit
  split_ifs <;> simp <;> omega

/-- `nextBitPredictorCircuit` computes `nextBitGuess` for the optionally negated distinguisher
`fun y => flip ^^ C.eval interpretation y 0`. -/
theorem eval_nextBitPredictorCircuit (C : Circuit signature m 1) (i : Fin m) (r flip : Bool)
    (u : BitString m) (x : BitString i) :
    (nextBitPredictorCircuit C i r flip u).eval interpretation x 0 =
      nextBitGuess (fun y => flip ^^ C.eval interpretation y 0) i r u x := by
  unfold nextBitPredictorCircuit nextBitGuess
  cases r <;> cases flip
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp,
      Circuit.eval_oneGate, interpretation, eval_substituteCircuit, substitute_nextBitSubst,
      Bool.not_false]
    cases C.eval interpretation _ 0 <;> rfl
  · simp only [Bool.false_xor, ↓reduceIte, Circuit.eval_comp, eval_substituteCircuit,
      substitute_nextBitSubst, Bool.true_xor, Bool.not_false]
    cases C.eval interpretation _ 0 <;> rfl
  · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Circuit.eval_comp,
      eval_substituteCircuit, substitute_nextBitSubst, Bool.false_xor, Bool.not_true]
    cases C.eval interpretation _ 0 <;> rfl
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp,
      Circuit.eval_oneGate, interpretation, eval_substituteCircuit, substitute_nextBitSubst]
    cases C.eval interpretation _ 0 <;> rfl

/-- The probability that a deterministic predictor succeeds in `Generator.predictionExperiment` is
the fraction of seeds on which its prediction matches the `i`-th output bit. -/
theorem toReal_predictionExperiment_pure (G : Generator Seed (BitString m)) (i : Fin m)
    (P : BitString i → Bool) :
    (G.predictionExperiment i (fun x => PMF.pure (P x)) true).toReal =
      (#{z : Seed | P (Fin.take i i.isLt.le (G z)) = G z i} : ℝ) / Fintype.card Seed := by
  have heq : G.predictionExperiment i (fun x => PMF.pure (P x)) =
      (uniformOfFintype Seed).map fun z => decide (P (Fin.take i i.isLt.le (G z)) = G z i) := by
    simp only [Generator.predictionExperiment_eq_bind, Generator.outputDist, monad_bind_eq_bind,
      PMF.bind_map, PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm
  rw [heq, toReal_uniformOfFintype_map_apply_true, nnratCast_dens]
  simp

/-- Negating a deterministic test flips the sign of `realExperiment - idealExperiment`. -/
private theorem toReal_realExperiment_sub_idealExperiment_not (G : Generator Seed (BitString m))
    (test : BitString m → Bool) :
    (G.realExperiment (fun y => PMF.pure (!test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal =
      -((G.realExperiment (fun y => PMF.pure (test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal) := by
  rw [Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure,
    Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure,
    dens_not_eq_one_sub (fun z => test (G z)), dens_not_eq_one_sub test]
  ring

/-- **Hybrid argument for Boolean circuits (Distinguisher to Next-Bit Predictor).** Let `G` be any
generator with `0 < m` output bits and `C` a De Morgan circuit distinguisher with two-sided
distinguishing advantage at least `ε`. Then there exist an index `i : Fin m` and an explicit
next-bit predictor circuit `P : Circuit signature i 1` of size at most `C.size + 3` that predicts
bit `i` of `G(z)` from the first `i` bits with probability at least `1 / 2 + ε / m`. -/
theorem exists_nextBitPredictorCircuit_of_advantage (G : Generator Seed (BitString m))
    (hm : 0 < m) (C : Circuit signature m 1) {ε : ℝ}
    (hε : ε ≤ G.advantage (fun y => PMF.pure (C.eval interpretation y 0))) :
    ∃ (i : Fin m) (P : Circuit signature i 1),
      P.size ≤ C.size + 3 ∧
      1 / 2 + ε / m ≤
        (#{z : Seed | P.eval interpretation (Fin.take i i.isLt.le (G z)) 0 = G z i} : ℝ) /
          Fintype.card Seed := by
  set test : BitString m → Bool := fun y => C.eval interpretation y 0
  have hflip : ∃ flip : Bool,
      ε ≤ (G.realExperiment (fun y => PMF.pure (flip ^^ test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (flip ^^ test y)) true).toReal := by
    rw [Generator.advantage] at hε
    rcases le_abs.mp hε with hpos | hneg
    · exact ⟨false, by simpa using hpos⟩
    · refine ⟨true, ?_⟩
      simpa only [Bool.true_xor, toReal_realExperiment_sub_idealExperiment_not G test] using hneg
  obtain ⟨flip, hε'⟩ := hflip
  set signedTest : BitString m → Bool := fun y => flip ^^ test y
  obtain ⟨i, hi⟩ := G.exists_half_add_div_le_predictionExperiment
    (fun y => PMF.pure (signedTest y)) hm hε'
  have hswap : G.predictionExperiment i (nextBitPredictor (fun y => PMF.pure (signedTest y)) i) =
      (do
        let r ← uniformOfFintype Bool
        let u ← uniformOfFintype (BitString m)
        (uniformOfFintype Seed).map fun z =>
          decide (nextBitGuess signedTest i r u (Fin.take i i.isLt.le (G z)) = G z i)) := by
    simp only [Generator.predictionExperiment_eq_bind, Generator.outputDist, nextBitPredictor_pure,
      monad_bind_eq_bind, ← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    pmf_swap
  rw [hswap] at hi
  obtain ⟨r, -, hr⟩ := exists_bind_apply_le (uniformOfFintype Bool) _ true
  obtain ⟨u, -, hu⟩ := exists_bind_apply_le (uniformOfFintype (BitString m)) _ true
  refine ⟨i, nextBitPredictorCircuit C i r flip u, size_nextBitPredictorCircuit_le C i r flip u, ?_⟩
  calc 1 / 2 + ε / m
      ≤ _ := hi
    _ ≤ (((uniformOfFintype Seed).map fun z =>
          decide (nextBitGuess signedTest i r u (Fin.take i i.isLt.le (G z)) = G z i))
          true).toReal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hr.trans hu)
    _ = (#{z : Seed | (nextBitPredictorCircuit C i r flip u).eval interpretation
          (Fin.take i i.isLt.le (G z)) 0 = G z i} : ℝ) / Fintype.card Seed := by
      rw [toReal_uniformOfFintype_map_apply_true, nnratCast_dens]
      simp only [decide_eq_true_eq, eval_nextBitPredictorCircuit, signedTest, test]

/-- The randomized statistical test induced by a Boolean circuit `C` taking `m` challenge bits and
`r` uniform random coin bits. -/
noncomputable def randomizedCircuitAdversary {m r : ℕ} (C : Circuit signature (m + r) 1) :
    Adversary (BitString m) := fun y =>
  (uniformOfFintype (BitString r)).map fun ρ => C.eval interpretation (Fin.append y ρ) 0

/-- **Coin-fixing for randomized circuit distinguishers.** Any randomized circuit distinguisher
`C : Circuit signature (m + r) 1` admits a fixed coin string `ρ` whose deterministic circuit
`C_ρ` of size `C.size + 2` attains at least the same two-sided distinguishing advantage. -/
theorem exists_fixedCoinCircuit_of_randomized {r : ℕ} (G : Generator Seed (BitString m))
    (C : Circuit signature (m + r) 1) :
    ∃ D : Circuit signature m 1, D.size = C.size + 2 ∧
      G.advantage (randomizedCircuitAdversary C) ≤
        G.advantage (fun y => PMF.pure (D.eval interpretation y 0)) := by
  let fixedCircuit : BitString r → Circuit signature m 1 :=
    fun ρ => C.comp (substituteCircuit (appendInputs ρ))
  have hreal : (G.realExperiment (randomizedCircuitAdversary C) true).toReal =
      𝔼 ρ : BitString r,
        (G.realExperiment (fun y => PMF.pure ((fixedCircuit ρ).eval interpretation y 0))
          true).toReal := by
    have hcomm : G.realExperiment (randomizedCircuitAdversary C) =
        (uniformOfFintype (BitString r)).bind fun ρ =>
          G.realExperiment (fun y => PMF.pure ((fixedCircuit ρ).eval interpretation y 0)) := by
      simp only [Generator.realExperiment, fixedCircuit, Circuit.eval_comp, eval_substituteCircuit,
        substitute_appendInputs]
      exact PMF.bind_comm _ _ _
    rw [hcomm, toReal_uniformOfFintype_bind_apply]
  have hideal : (Generator.idealExperiment (randomizedCircuitAdversary C) true).toReal =
      𝔼 ρ : BitString r,
        (Generator.idealExperiment (fun y => PMF.pure ((fixedCircuit ρ).eval interpretation y 0))
          true).toReal := by
    have hcomm : Generator.idealExperiment (randomizedCircuitAdversary C) =
        (uniformOfFintype (BitString r)).bind fun ρ =>
          Generator.idealExperiment
            (fun y => PMF.pure ((fixedCircuit ρ).eval interpretation y 0)) := by
      simp only [Generator.idealExperiment, fixedCircuit, Circuit.eval_comp, eval_substituteCircuit,
        substitute_appendInputs]
      exact PMF.bind_comm _ _ _
    rw [hcomm, toReal_uniformOfFintype_bind_apply]
  have havg : G.advantage (randomizedCircuitAdversary C) ≤
      𝔼 ρ : BitString r,
        G.advantage (fun y => PMF.pure ((fixedCircuit ρ).eval interpretation y 0)) := by
    rw [Generator.advantage, hreal, hideal, ← expect_sub_distrib]
    exact abs_expect_le _ _
  obtain ⟨ρ, -, hρ⟩ := exists_le_of_le_expect univ_nonempty havg
  refine ⟨fixedCircuit ρ, ?_, hρ⟩
  simp only [fixedCircuit, Circuit.size_comp, size_substituteCircuit]
  omega

end DistinguisherToPredictor

/-! ### Nisan–Wigderson reconstruction and PRG security against circuits -/

section ReconstructionAndSecurity

variable {d ℓ a m : ℕ}

/-- Every generator with zero output bits has distinguishing advantage zero against every
adversary. -/
private theorem advantage_eq_zero_of_zero_output (D : Design d ℓ a 0) (f : BooleanFunction ℓ)
    (adv : Adversary (BitString 0)) :
    (generator D f).advantage adv = 0 := by
  have hreal : (generator D f).realExperiment adv = adv Fin.elim0 := by
    simp only [Generator.realExperiment, Generator.outputDist, PMF.bind_map]
    have hconst : adv ∘ ⇑(generator D f) = fun _ => adv Fin.elim0 :=
      funext fun z => congrArg adv (Subsingleton.elim _ _)
    rw [hconst, PMF.bind_const]
  have hideal : Generator.idealExperiment adv = adv Fin.elim0 := by
    simp only [Generator.idealExperiment]
    have hconst : adv = fun _ => adv Fin.elim0 :=
      funext fun y => congrArg adv (Subsingleton.elim _ _)
    conv_lhs => rw [hconst]
    exact PMF.bind_const _ _
  rw [Generator.advantage, hreal, hideal, sub_self, abs_zero]

/-- **Stage 2 of Nisan–Wigderson reconstruction (Next-Bit Predictor to Approximator Circuit).**
Given a design `D : Design d ℓ a m`, a Boolean function `f : BooleanFunction ℓ`, an index
`i : Fin m`, and a next-bit predictor circuit `P : Circuit signature i 1` predicting bit `i` of
`generator D f` with probability at least `θ`, hardwiring the seed bits outside block `i` and
replacing each earlier output bit `j < i` by a truth-table circuit on the at most `a` overlap bits
yields a circuit `A : Circuit signature ℓ 1` of size at most
`P.size + i * (2 ^ a * (2 * a + 3) + 1)` agreeing with `f` on at least a `θ` fraction of inputs. -/
theorem exists_approximatorCircuit_of_nextBitPredictorCircuit (D : Design d ℓ a m)
    (f : BooleanFunction ℓ) (i : Fin m) (P : Circuit signature i 1) {θ : ℝ}
    (hP : θ ≤
      (#{z : BitString d | P.eval interpretation (Fin.take i i.isLt.le (generator D f z)) 0 =
        generator D f z i} : ℝ) / 2 ^ d) :
    ∃ A : Circuit signature ℓ 1,
      A.size ≤ P.size + (i : ℕ) * (2 ^ a * (2 * a + 3) + 1) ∧
      θ ≤ (#{x : BitString ℓ | A.eval interpretation x 0 = f x} : ℝ) / 2 ^ ℓ := by
  let pred : Adversary (BitString i) := fun prefixBits =>
    PMF.pure (P.eval interpretation prefixBits 0)
  have hpred : θ ≤ ((generator D f).predictionExperiment i pred true).toReal := by
    rw [toReal_predictionExperiment_pure]
    simpa [BitString] using hP
  obtain ⟨w, hw⟩ := exists_predictionExperiment_le_hardwiredExperiment D f i pred
  have hhard : θ ≤ (hardwiredExperiment D f i w pred true).toReal :=
    hpred.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hw)
  have hhard_map : hardwiredExperiment D f i w pred =
      (uniformOfFintype (BitString ℓ)).map fun x =>
        decide (P.eval interpretation (Fin.take i i.isLt.le (generator D f (D.extend i x w))) 0 =
          f x) := by
    simp only [hardwiredExperiment, pred, monad_bind_eq_bind, PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm
  have hhard_eq : (hardwiredExperiment D f i w pred true).toReal =
      (#{x : BitString ℓ |
        P.eval interpretation (Fin.take i i.isLt.le (generator D f (D.extend i x w))) 0 =
          f x} : ℝ) / 2 ^ ℓ := by
    rw [hhard_map, toReal_uniformOfFintype_map_apply_true, nnratCast_dens]
    simp [BitString]
  rw [hhard_eq] at hhard
  let prefixMap : BitString ℓ → BitString i :=
    fun x j => generator D f (D.extend i x w) (Fin.castLE i.isLt.le j)
  have hcomp_prefix :
      complexity interpretation prefixMap ≤ (i : ℕ) * (2 ^ a * (2 * a + 3) + 1) := by
    refine (complexity_pi_le (I := interpretation)
      (fun j : Fin i => fun x : BitString ℓ => prefixMap x j)).trans ?_
    calc ∑ j : Fin i, complexity interpretation (single fun x => prefixMap x j)
        ≤ ∑ _j : Fin i, (2 ^ a * (2 * a + 3) + 1) := by
          refine sum_le_sum fun j _ => ?_
          refine (complexity_le_of_dependsOn (dependsOn_generator_extend D f i _ w)).trans ?_
          have hov := D.card_overlap_le (Fin.ne_of_gt (show Fin.castLE i.isLt.le j < i from j.isLt))
          gcongr
      _ = (i : ℕ) * (2 ^ a * (2 * a + 3) + 1) := by simp
  obtain ⟨B, hBcomp, hBsize⟩ := complexity_le_iff.mp hcomp_prefix
  refine ⟨P.comp B, ?_, ?_⟩
  · rw [Circuit.size_comp]
    omega
  · have hcard : #{x : BitString ℓ | (P.comp B).eval interpretation x 0 = f x} =
        #{x : BitString ℓ |
          P.eval interpretation (Fin.take i i.isLt.le (generator D f (D.extend i x w))) 0 =
            f x} := by
      refine congrArg Finset.card (filter_congr fun x _ => ?_)
      simp only [Circuit.eval_comp, hBcomp x]
      rfl
    rwa [hcard]

/-- **Nisan–Wigderson circuit reconstruction theorem (two-sided deterministic distinguisher).**
Let `D : Design d ℓ a m` with `0 < m`, `f : BooleanFunction ℓ`, and let `C : Circuit signature m 1`
distinguish `generator D f` from uniform with two-sided advantage at least `ε`. Combining the
hybrid next-bit predictor circuit with block hardwiring and overlap truth tables yields an
explicit circuit `A : Circuit signature ℓ 1` of size at most
`C.size + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3` agreeing with `f` on at least a `1 / 2 + ε / m`
fraction of inputs. -/
theorem nw_reconstruction_circuit (D : Design d ℓ a m) (hm : 0 < m) (f : BooleanFunction ℓ)
    (C : Circuit signature m 1) {ε : ℝ}
    (hε : ε ≤ (generator D f).advantage (fun y => PMF.pure (C.eval interpretation y 0))) :
    ∃ A : Circuit signature ℓ 1,
      A.size ≤ C.size + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 ∧
      1 / 2 + ε / m ≤ (#{x : BitString ℓ | A.eval interpretation x 0 = f x} : ℝ) / 2 ^ ℓ := by
  obtain ⟨i, P, hPsize, hPacc⟩ :=
    exists_nextBitPredictorCircuit_of_advantage (generator D f) hm C hε
  have hPacc' : 1 / 2 + ε / m ≤
      (#{z : BitString d | P.eval interpretation (Fin.take i i.isLt.le (generator D f z)) 0 =
        generator D f z i} : ℝ) / 2 ^ d := by
    simpa [BitString] using hPacc
  obtain ⟨A, hAsize, hAagree⟩ :=
    exists_approximatorCircuit_of_nextBitPredictorCircuit D f i P hPacc'
  refine ⟨A, ?_, hAagree⟩
  have hi_le : (i : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt i.isLt
  have hmul : (i : ℕ) * (2 ^ a * (2 * a + 3) + 1) ≤ (m - 1) * (2 ^ a * (2 * a + 3) + 1) :=
    Nat.mul_le_mul_right _ hi_le
  omega

/-- **Nisan–Wigderson circuit reconstruction theorem (randomized circuit distinguisher).** Any
randomized circuit distinguisher `C : Circuit signature (m + r) 1` achieving two-sided advantage at
least `ε` yields an explicit approximating circuit `A : Circuit signature ℓ 1` of size at most
`C.size + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 5` agreeing with `f` on at least a `1 / 2 + ε / m`
fraction of inputs. -/
theorem nw_reconstruction_randomized_circuit {r : ℕ} (D : Design d ℓ a m) (hm : 0 < m)
    (f : BooleanFunction ℓ) (C : Circuit signature (m + r) 1) {ε : ℝ}
    (hε : ε ≤ (generator D f).advantage (randomizedCircuitAdversary C)) :
    ∃ A : Circuit signature ℓ 1,
      A.size ≤ C.size + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 5 ∧
      1 / 2 + ε / m ≤ (#{x : BitString ℓ | A.eval interpretation x 0 = f x} : ℝ) / 2 ^ ℓ := by
  obtain ⟨Cdet, hCdetSize, hCdetAdv⟩ := exists_fixedCoinCircuit_of_randomized (generator D f) C
  obtain ⟨A, hAsize, hAagree⟩ := nw_reconstruction_circuit D hm f Cdet (hε.trans hCdetAdv)
  exact ⟨A, by omega, hAagree⟩

/-- **PRG security of the Nisan–Wigderson generator against size-bounded circuits.** If every
De Morgan circuit of size at most `S + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3` agrees with `f` on
at most a `1 / 2 + ε / m` fraction of inputs, then `generator D f` is `ε`-secure against
`IsCircuitTest S`. No strict slack is required because a violating distinguisher has strictly larger
advantage `ε' > ε`. -/
theorem secure_generator_of_hardness (D : Design d ℓ a m) (f : BooleanFunction ℓ) {S : ℕ}
    {ε : ℝ≥0}
    (hf : ∀ A : Circuit signature ℓ 1,
      A.size ≤ S + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 →
        (#{x : BitString ℓ | A.eval interpretation x 0 = f x} : ℝ) / 2 ^ ℓ ≤ 1 / 2 + (ε : ℝ) / m) :
    (generator D f).Secure (IsCircuitTest S) ε := by
  intro adv hadv
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [advantage_eq_zero_of_zero_output]
    exact ε.coe_nonneg
  · by_contra hlt
    push Not at hlt
    obtain ⟨C, hCsize, rfl⟩ := (isCircuitTest_iff_exists_circuit adv).mp hadv
    obtain ⟨A, hAsize, hAagree⟩ :=
      nw_reconstruction_circuit D hm f C (ε := (generator D f).advantage
        (fun y => PMF.pure (C.eval interpretation y 0))) le_rfl
    have hbound := hf A (hAsize.trans (by omega))
    have hstrict : (ε : ℝ) / m < (generator D f).advantage
        (fun y => PMF.pure (C.eval interpretation y 0)) / m :=
      div_lt_div_of_pos_right hlt (by exact_mod_cast hm)
    linarith

/-- **PRG security from `IsAverageCaseHard`.** If `f` is average-case hard for size `s > 0`,
`S + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 ≤ s`, and `m ≤ ε * s`, then `generator D f` is
`ε`-secure against `IsCircuitTest S`. -/
theorem secure_generator_of_isAverageCaseHard (D : Design d ℓ a m) {f : BooleanFunction ℓ}
    {s S : ℕ} {ε : ℝ≥0} (hf : IsAverageCaseHard f s) (hs0 : 0 < s)
    (hs : S + (m - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 ≤ s)
    (hm : (m : ℝ) ≤ (ε : ℝ) * s) :
    (generator D f).Secure (IsCircuitTest S) ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · intro adv _
    rw [advantage_eq_zero_of_zero_output]
    exact ε.coe_nonneg
  · refine secure_generator_of_hardness D f fun A hAsize => ?_
    have hcomp : complexity interpretation (single fun x => A.eval interpretation x 0) ≤ s := by
      refine (complexity_le_of_computes A ?_).trans (hAsize.trans hs)
      intro x
      funext o
      exact congrArg (A.eval interpretation x) (Subsingleton.elim o 0)
    have hagree := hf (fun x => A.eval interpretation x 0) hcomp
    have hdiv : 1 / (s : ℝ) ≤ (ε : ℝ) / m := by
      rw [div_le_div_iff₀ (by exact_mod_cast hs0) (by exact_mod_cast hm0)]
      linarith
    linarith

/-- **End-to-end expanding secure PRG from polynomial designs and average-case hardness.** For
`2 ≤ ℓ` and `2 ≤ a`, an average-case hard function `f : BooleanFunction ℓ` yields a strictly
expanding (`2 * ℓ ^ 2 < (ℓ + 1) ^ (a + 1)`), circuit-secure Nisan–Wigderson PRG. -/
theorem exists_expanding_secure_poly {ℓ a s S : ℕ} {ε : ℝ≥0}
    (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a) {f : BooleanFunction ℓ} (hf : IsAverageCaseHard f s) (hs0 : 0 < s)
    (hs : S + ((ℓ + 1) ^ (a + 1) - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 ≤ s)
    (hm : (((ℓ + 1) ^ (a + 1) : ℕ) : ℝ) ≤ (ε : ℝ) * s) :
    ∃ D : Design (2 * ℓ ^ 2) ℓ a ((ℓ + 1) ^ (a + 1)),
      (generator D f).IsExpanding ∧ (generator D f).Secure (IsCircuitTest S) ε := by
  obtain ⟨D⟩ := exists_polyDesign_two_mul_sq ℓ a
  refine ⟨D, (isExpanding_generator_iff D f).mpr ?_,
    secure_generator_of_isAverageCaseHard D hf hs0 hs hm⟩
  calc 2 * ℓ ^ 2 < (ℓ + 1) ^ 3 := by nlinarith
    _ ≤ (ℓ + 1) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **End-to-end expanding secure PRG from linear-seed greedy designs and average-case hardness.**
Whenever `a < ℓ` and the greedy universe size `3 * c * ℓ ^ 2 / (a + 1) + a + 1` is strictly smaller
than `c ^ (a + 1)`, the explicit greedy design yields an expanding, circuit-secure Nisan–Wigderson
PRG. -/
theorem expanding_secure_greedy {ℓ a c s S : ℕ} {ε : ℝ≥0}
    (haℓ : a < ℓ) (hexp : 3 * c * ℓ ^ 2 / (a + 1) + a + 1 < c ^ (a + 1))
    {f : BooleanFunction ℓ} (hf : IsAverageCaseHard f s) (hs0 : 0 < s)
    (hs : S + (c ^ (a + 1) - 1) * (2 ^ a * (2 * a + 3) + 1) + 3 ≤ s)
    (hm : ((c ^ (a + 1) : ℕ) : ℝ) ≤ (ε : ℝ) * s) :
    (generator (greedyDesignLinear ℓ a c haℓ) f).IsExpanding ∧
      (generator (greedyDesignLinear ℓ a c haℓ) f).Secure (IsCircuitTest S) ε :=
  ⟨(isExpanding_generator_iff _ f).mpr hexp,
    secure_generator_of_isAverageCaseHard _ hf hs0 hs hm⟩

end ReconstructionAndSecurity

/-! ### Concrete non-vacuity examples and unconditional existence witnesses -/

section ConcreteWitnesses

/-- The disjoint-block design `disjointDesign 3 2 : Design 6 2 0 3` achieves equality in both the
Johnson packing bound and the Corrádi bound. -/
theorem example_disjointDesign_tight :
    let D := disjointDesign 3 2
    3 * (2 : ℕ).choose (0 + 1) = (6 : ℕ).choose (0 + 1) ∧
      3 * 2 ^ 2 = 6 * (2 + (3 - 1) * 0) ∧
      #(D.block 0) = 2 := by
  exact ⟨by decide, by decide, (disjointDesign 3 2).card_block 0⟩

/-- Explicit affine-plane design over `ZMod 3`: 9 blocks of size 3 in `Fin 9` with pairwise
intersection at most 1 (the 9 non-vertical lines of the affine plane over `GF(3)`). -/
noncomputable def example_affinePlaneDesign : Design 9 3 1 9 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let pts : Fin 3 ↪ ZMod 3 :=
    ⟨fun i => (i : ℕ), fun i j hij => by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ 3).mp hij
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
      exact Fin.ext h⟩
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  exact (by rw [hcard]; rfl :
    Design (3 * Fintype.card (ZMod 3)) 3 1 (Fintype.card (ZMod 3) ^ (1 + 1)) =
      Design 9 3 1 9) ▸ evalPolyDesign (F := ZMod 3) pts 1

/-- Explicit strictly expanding polynomial design over `ZMod 5`: 25 blocks of size 3 in `Fin 15`
with pairwise intersection at most 1, so `d = 15 < 25 = m` and `generator D f` is expanding for
every `f`. -/
theorem example_expandingPolyDesign (f : BooleanFunction 3) :
    ∃ D : Design 15 3 1 25, (generator D f).IsExpanding := by
  have h5 : IsPrimePow 5 := (by decide : Nat.Prime 5).isPrimePow
  obtain ⟨D⟩ := exists_polyDesign_of_isPrimePow h5 (by omega : 3 ≤ 5) 1
  exact ⟨D, (isExpanding_generator_iff D f).mpr (by omega)⟩

/-- Explicit strictly expanding greedy design from `greedyDesignLinear`: `ℓ = 10`, `a = 4`,
`c = 4` yields universe size `d = 245` and `m = 1024 > 245` blocks. -/
theorem example_expandingGreedyDesign (f : BooleanFunction 10) :
    (generator (greedyDesignLinear 10 4 4 (by omega)) f).IsExpanding :=
  (isExpanding_generator_iff _ f).mpr (by norm_num)

/-- Concrete zero-advantage witness: the 2-bit parity function on `disjointDesign 2 2` yields an
exact uniform output distribution and `0`-security against all adversaries. -/
theorem example_balancedDisjointNW_secure_zero :
    let f : BooleanFunction 2 := fun x => x 0 ^^ x 1
    (generator (disjointDesign 2 2) f).outputDist = uniformOfFintype (BitString 2) ∧
      (generator (disjointDesign 2 2) f).Secure (fun _ => True) 0 := by
  intro f
  have hbal : IsBalanced f := by
    unfold IsBalanced
    have hcard : #{x : BitString 2 | f x = true} = 2 := by
      let e : BitString 2 ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun x => by
            funext i
            fin_cases i <;> rfl
          right_inv := fun ⟨a, b⟩ => rfl }
      have h1 : #{x : BitString 2 | f x = true} =
          #{p : Bool × Bool | (p.1 ^^ p.2) = true} := by
        refine card_equiv e fun x => by simp [e, f]
      rw [h1]
      decide
    omega
  exact ⟨outputDist_generator_of_disjoint_balanced (disjointDesign 2 2) hbal,
    secure_zero_generator_of_disjoint_balanced (disjointDesign 2 2) hbal⟩

/-- Concrete distinguisher-to-approximator reconstruction witness: for `D = disjointDesign 2 2` and
the biased 2-bit conjunction `f x = x 0 && x 1`, the zero-gate projection circuit reading bit `0`
distinguishes `generator D f` from uniform with exact advantage `1 / 4`, and
`nw_reconstruction_circuit` produces a circuit of size at most `7` agreeing with `f` on at least
`5 / 8` of inputs. -/
theorem example_biasedNW_reconstruction :
    let D := disjointDesign 2 2
    let f : BooleanFunction 2 := fun x => x 0 && x 1
    let C : Circuit signature 2 1 := Circuit.wiring signature (fun _ => (0 : Fin 2))
    (generator D f).advantage (fun y => PMF.pure (C.eval interpretation y 0)) = 1 / 4 ∧
      ∃ A : Circuit signature 2 1,
        A.size ≤ 7 ∧
        5 / 8 ≤ (#{x : BitString 2 | A.eval interpretation x 0 = f x} : ℝ) / 2 ^ 2 := by
  intro D f C
  have hadv :
      (generator D f).advantage (fun y => PMF.pure (C.eval interpretation y 0)) = 1 / 4 := by
    rw [Generator.advantage_pure_eq]
    have hCeval : ∀ y : BitString 2, C.eval interpretation y 0 = y 0 := fun _ => rfl
    simp_rw [hCeval]
    have hseeds : #{z : BitString 4 | generator D f z 0 = true} = 4 := by
      let e4 : BitString 4 ≃ (Bool × Bool) × (Bool × Bool) :=
        { toFun := fun z => ((z 0, z 1), (z 2, z 3))
          invFun := fun p i => match i.1 with
            | 0 => p.1.1
            | 1 => p.1.2
            | 2 => p.2.1
            | _ => p.2.2
          left_inv := fun z => by
            funext i
            fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      have h1 : #{z : BitString 4 | generator D f z 0 = true} =
          #{p : (Bool × Bool) × (Bool × Bool) | (p.1.1 && p.1.2) = true} := by
        refine card_equiv e4 fun z => ?_
        simp only [mem_filter, mem_univ, true_and, generator_apply, D, f,
          restrict_disjointDesign, e4]
        rfl
      rw [h1]
      decide
    have hunif : #{y : BitString 2 | y 0 = true} = 2 := by
      let e2 : BitString 2 ≃ Bool × Bool :=
        { toFun := fun y => (y 0, y 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun y => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have h1 : #{y : BitString 2 | y 0 = true} = #{p : Bool × Bool | p.1 = true} :=
        card_equiv e2 fun y => by simp [e2]
      rw [h1]
      decide
    rw [hseeds, hunif]
    norm_num
  refine ⟨hadv, ?_⟩
  obtain ⟨A, hAsize, hAagree⟩ :=
    nw_reconstruction_circuit D (by omega : 0 < 2) f C (ε := 1 / 4) hadv.ge
  refine ⟨A, ?_, ?_⟩
  · simpa [C] using hAsize
  · linarith

/-- **Unconditional existence of an expanding, circuit-secure Nisan–Wigderson PRG.** Combining the
counting existence of average-case hard Boolean functions on `400` bits with the `2 * ℓ ^ 2`
polynomial design (`ℓ = 400`, `a = 2`) produces a design `D : Design 320000 400 2 64481201` and a
Boolean function `f : BooleanFunction 400` whose Nisan–Wigderson generator strictly expands
`320000` bits to `64481201` bits and is `(1 / 1000)`-secure against all De Morgan circuits of size
up to `10 ^ 9`. -/
theorem example_unconditional_expanding_secure_nwGenerator :
    ∃ (D : Design (2 * 400 ^ 2) 400 2 ((400 + 1) ^ (2 + 1))) (f : BooleanFunction 400),
      (generator D f).IsExpanding ∧
      (generator D f).Secure (IsCircuitTest (10 ^ 9)) (1 / 1000) := by
  obtain ⟨f, s, hs_ge, hhard⟩ := exists_forall_complexity_le_card_agree_lt (n := 400) le_rfl
  have havg : IsAverageCaseHard f s := fun g hg => (hhard g hg).le
  have hs_nat : 2 ^ 40 ≤ s := by
    have h40 : ((2 ^ 40 : ℕ) : ℝ) = (2 : ℝ) ^ ((400 : ℝ) / 10) := by
      rw [show (400 : ℝ) / 10 = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact_mod_cast h40.trans_le hs_ge
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs_nat
  have hS : 10 ^ 9 + ((400 + 1) ^ (2 + 1) - 1) * (2 ^ 2 * (2 * 2 + 3) + 1) + 3 ≤ s := by
    have : 10 ^ 9 + ((400 + 1) ^ (2 + 1) - 1) * (2 ^ 2 * (2 * 2 + 3) + 1) + 3 ≤ 2 ^ 40 := by
      norm_num
    exact this.trans hs_nat
  have hm : (((400 + 1) ^ (2 + 1) : ℕ) : ℝ) ≤ (((1 / 1000 : ℝ≥0) : ℝ)) * s := by
    have hsR : (2 ^ 40 : ℝ) ≤ s := by exact_mod_cast hs_nat
    norm_num
    linarith
  obtain ⟨D, hexp, hsec⟩ := exists_expanding_secure_poly
    (ℓ := 400) (a := 2) (S := 10 ^ 9) (ε := 1 / 1000) (by omega) (by omega) havg hs0 hS hm
  exact ⟨D, f, hexp, hsec⟩

end ConcreteWitnesses

end Cslib.Derandomization.NisanWigdersonPRG
