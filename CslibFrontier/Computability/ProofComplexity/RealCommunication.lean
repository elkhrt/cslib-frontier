/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Lifting.Volume
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real Communication Protocols and Index-Gadget Lifting

This module defines real communication protocols where each internal node compares two real-valued
functions of Alice's and Bob's inputs, and proves a query-to-real-communication lifting theorem
over the index gadget under standard Lean axioms.

## Main definitions

* `CslibFrontier.ProofComplexity.RealProtocol`: binary trees whose internal nodes compare real
  values computed privately by Alice and Bob and whose leaves output elements of a codomain.
* `CslibFrontier.ProofComplexity.RealProtocol.run`, `.depth`, `.Solves`: evaluation, depth, and
  correctness of real communication protocols.

## Main results

* `CslibFrontier.ProofComplexity.realProtocol_simulate`: decision-tree simulation theorem for real
  communication protocols over the index gadget.
* `CslibFrontier.ProofComplexity.realProtocol_depth_mul_logb_le`: explicit logarithmic depth lower
  bound `d * log2 m <= 4 * c` whenever `m >= 16` and `384 * n^2 * (floor(log2 m) + 1) <= sqrt m`.
-/

public section

namespace CslibFrontier.ProofComplexity

open Cslib Cslib.Communication Cslib.Communication.Lifting Finset

/-! ### 1. Real communication protocols -/

/-- A real communication protocol between Alice (holding `x : X`) and Bob (holding `y : Y`) with
outputs in `O`: at each internal node, Alice and Bob send real numbers `fA x` and `fB y` to a
referee who compares `fA x > fB y`, branching to `ifGt` if true and `ifLe` otherwise. -/
inductive RealProtocol (X Y O : Type*) where
  /-- Leaf outputting `o : O`. -/
  | output (o : O)
  /-- Internal comparison node: continue with `ifGt` if `fA x > fB y`, else `ifLe`. -/
  | cmp (fA : X → ℝ) (fB : Y → ℝ) (ifGt ifLe : RealProtocol X Y O)

namespace RealProtocol

variable {X Y O : Type*}

/-- Execute a real communication protocol on inputs `(x, y)`. -/
@[expose] noncomputable def run : RealProtocol X Y O → X → Y → O
  | output o, _, _ => o
  | cmp fA fB ifGt ifLe, x, y =>
    @ite _ (fB y < fA x) (Classical.dec _) (ifGt.run x y) (ifLe.run x y)

/-- The depth of a real communication protocol (longest root-to-leaf path). -/
@[expose] def depth : RealProtocol X Y O → ℕ
  | output _ => 0
  | cmp _ _ ifGt ifLe => max ifGt.depth ifLe.depth + 1

/-- The size of a real communication protocol (total number of tree nodes). -/
@[expose] def size : RealProtocol X Y O → ℕ
  | output _ => 1
  | cmp _ _ ifGt ifLe => ifGt.size + ifLe.size + 1

@[simp] theorem run_output (o : O) (x : X) (y : Y) :
    (output o : RealProtocol X Y O).run x y = o := rfl

@[simp] theorem depth_output (o : O) : (output o : RealProtocol X Y O).depth = 0 := rfl

@[simp] theorem depth_cmp (fA : X → ℝ) (fB : Y → ℝ) (p₁ p₂ : RealProtocol X Y O) :
    (cmp fA fB p₁ p₂).depth = max p₁.depth p₂.depth + 1 := rfl

@[simp] theorem size_output (o : O) : (output o : RealProtocol X Y O).size = 1 := rfl

@[simp] theorem size_cmp (fA : X → ℝ) (fB : Y → ℝ) (p₁ p₂ : RealProtocol X Y O) :
    (cmp fA fB p₁ p₂).size = p₁.size + p₂.size + 1 := rfl

/-- A real communication protocol solves relation `R` on `A × B`. -/
def Solves (p : RealProtocol X Y O) (R : X → Y → O → Prop) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, R x y (p.run x y)

/-- Monotonicity of `RealProtocol.Solves` under restricting input sets. -/
theorem Solves.mono {p : RealProtocol X Y O} {R : X → Y → O → Prop}
    {A A' : Set X} {B B' : Set Y} (hp : p.Solves R A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    p.Solves R A' B' :=
  fun x hx y hy => hp x (hA hx) y (hB hy)

/-- Embed any deterministic communication protocol into a real communication protocol of the same
depth. -/
def ofProtocol : Protocol X Y O → RealProtocol X Y O
  | .output o => .output o
  | .alice send p₀ p₁ => .cmp (fun x => if send x then 1 else 0) (fun _ => 0)
      (ofProtocol p₁) (ofProtocol p₀)
  | .bob send p₀ p₁ => .cmp (fun _ => 0) (fun y => if send y then -1 else 0)
      (ofProtocol p₁) (ofProtocol p₀)

/-- `ofProtocol` computes the same output as the original deterministic protocol. -/
theorem run_ofProtocol (p : Protocol X Y O) (x : X) (y : Y) :
    (ofProtocol p).run x y = p.run x y := by
  induction p with
  | output o => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [ofProtocol, run, Protocol.run_alice]
    cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [ofProtocol, run, Protocol.run_bob]
    cases send y <;> simp [ih₀, ih₁]

/-- `ofProtocol` preserves depth. -/
@[simp] theorem depth_ofProtocol (p : Protocol X Y O) :
    (ofProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [ofProtocol, ih₀, ih₁, max_comm]
  | bob _ _ _ ih₀ ih₁ => simp [ofProtocol, ih₀, ih₁, max_comm]

end RealProtocol

/-! ### 2. Real median splitting -/

/-- Every nonempty finite set `Y` equipped with a real-valued function `f : β → ℝ` admits a
threshold `M : ℝ` such that at least half of `Y` satisfies `f y ≤ M` and at least half satisfies
`M ≤ f y`. -/
theorem exists_median_half {β : Type*} (Y : Finset β) (hY : Y.Nonempty) (f : β → ℝ) :
    ∃ M : ℝ, (#Y : ℝ) ≤ 2 * #(Y.filter fun y => f y ≤ M) ∧
      (#Y : ℝ) ≤ 2 * #(Y.filter fun y => M ≤ f y) := by
  classical
  -- Consider all `y ∈ Y` with `#Y ≤ 2 * #(Y.filter (f · ≤ f y))`; this set contains the maximizer
  -- of `f` on `Y`, so it is nonempty. Pick an element `y₀` minimizing `f y₀` in this set.
  let C : Finset β := Y.filter fun y => #Y ≤ 2 * #(Y.filter fun z => f z ≤ f y)
  have hCne : C.Nonempty := by
    obtain ⟨ymax, hymax, hmax⟩ := exists_max_image Y f hY
    refine ⟨ymax, mem_filter.2 ⟨hymax, ?_⟩⟩
    have hfilt : Y.filter (fun z => f z ≤ f ymax) = Y :=
      filter_true_of_mem fun z hz => hmax z hz
    rw [hfilt]; omega
  obtain ⟨y₀, hy₀C, hy₀min⟩ := exists_min_image C f hCne
  refine ⟨f y₀, ?_, ?_⟩
  · exact_mod_cast (mem_filter.1 hy₀C).2
  · -- Every `z ∈ Y` with `f z < f y₀` fails the filter predicate of `C`
    have hlt_small : 2 * #(Y.filter fun z => f z < f y₀) < #Y := by
      by_cases hne : (Y.filter fun z => f z < f y₀).Nonempty
      · obtain ⟨y₁, hy₁, hy₁max⟩ := exists_max_image _ f hne
        obtain ⟨hy₁Y, hy₁lt⟩ := mem_filter.1 hy₁
        have hnotC : y₁ ∉ C := fun h => not_le_of_gt hy₁lt (hy₀min y₁ h)
        have hlt1 : 2 * #(Y.filter fun z => f z ≤ f y₁) < #Y := by
          have : ¬ (#Y ≤ 2 * #(Y.filter fun z => f z ≤ f y₁)) := fun h =>
            hnotC (mem_filter.2 ⟨hy₁Y, h⟩)
          omega
        have hsub : Y.filter (fun z => f z < f y₀) ⊆ Y.filter (fun z => f z ≤ f y₁) := by
          intro z hz
          exact mem_filter.2 ⟨(mem_filter.1 hz).1, hy₁max z hz⟩
        have hcard := card_le_card hsub
        omega
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, card_empty]
        have := card_pos.2 hY
        omega
    have hpart : #(Y.filter fun z => f z < f y₀) + #(Y.filter fun z => f y₀ ≤ f z) = #Y := by
      have hdisj : Disjoint (Y.filter fun z => f z < f y₀) (Y.filter fun z => f y₀ ≤ f z) :=
        disjoint_filter.2 fun z _ h1 h2 => not_le_of_gt h1 h2
      have hunion : (Y.filter fun z => f z < f y₀) ∪ (Y.filter fun z => f y₀ ≤ f z) = Y := by
        ext z
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases lt_or_ge (f z) (f y₀) with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr ⟨hz, h⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    have hge : #Y ≤ 2 * #(Y.filter fun z => f y₀ ≤ f z) := by omega
    exact_mod_cast hge

/-! ### 3. Real-protocol lifting simulation -/

section RealLifting

variable {n m : ℕ} {O : Type*}

/-- Simulation state for lifting a real communication protocol over `IND_m`. -/
private structure RealSimState (n m : ℕ) where
  J : Finset (Fin n)
  ρ : Fin n → Bool
  X : Finset (Fin n → Fin m)
  Y : Finset (Fin n → Fin m → Bool)
  t : ℕ

/-- Invariants maintained during real-protocol simulation. -/
private structure RealSimState.Good (τ : ℝ) (c : ℕ) (R : (Fin n → Bool) → O → Prop)
    (p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (st : RealSimState n m) : Prop where
  X_nonempty : st.X.Nonempty
  X_fixed : ∀ x ∈ st.X, ∀ x' ∈ st.X, ∀ i ∈ st.J, x i = x' i
  Y_fixed : ∀ y ∈ st.Y, ∀ y' ∈ st.Y, ∀ i ∈ st.J, y i = y' i
  ind_eq : ∀ x ∈ st.X, ∀ y ∈ st.Y, ∀ i ∈ st.J, y i (x i) = st.ρ i
  dense : IsDense τ st.Jᶜ st.X
  Y_large : (2 : ℝ) ^ (#st.Jᶜ * m) ≤ 2 ^ st.t * (4 * τ) ^ #st.J * #st.Y
  X_large : (m : ℝ) ^ #st.Jᶜ * (m / τ) ^ #st.J ≤ 4 ^ st.t * #st.X
  solves : p.Solves (lift R) st.X st.Y
  budget : st.t + p.depth ≤ c

private theorem RealSimState.Good.pow_le {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O} {st : RealSimState n m}
    (h : st.Good τ c R p) : ((m : ℝ) / τ) ^ #st.J ≤ 4 ^ st.t := by
  have hX : (#st.X : ℝ) ≤ (m : ℝ) ^ #st.Jᶜ := by exact_mod_cast card_le_pow_of_fixed h.X_fixed
  have hXpos : (0 : ℝ) < #st.X := by exact_mod_cast card_pos.mpr h.X_nonempty
  exact le_of_mul_le_mul_left (h.X_large.trans (mul_comm ((4 : ℝ) ^ st.t) _ ▸
    mul_le_mul_of_nonneg_left hX (by positivity))) (hXpos.trans_le hX)

private theorem RealSimState.Good.Y_nonempty {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O} {st : RealSimState n m}
    (h : st.Good τ c R p) : st.Y.Nonempty := by
  rw [← card_pos]
  by_contra h0
  have hY0 : (#st.Y : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h0
  have hYl := h.Y_large
  rw [hY0, mul_zero] at hYl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (#st.Jᶜ * m) := by positivity
  linarith

private theorem RealSimState.Good.two_pow_le {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O} {st : RealSimState n m}
    (h : st.Good τ c R p) (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) :
    (2 : ℝ) ^ (#st.Jᶜ * m) ≤ 2 ^ (5 * st.t) * #st.Y := by
  have h1 := h.pow_le
  have hτ0 : 0 < τ := by linarith only [hτ4]
  have h2 : 4 * τ ≤ ((m : ℝ) / τ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc 4 * τ * τ ^ 2 ≤ τ * τ * τ ^ 2 := by gcongr
      _ = (τ ^ 2) ^ 2 := by ring
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hτm 2
  have h3 : (4 * τ) ^ #st.J ≤ (16 : ℝ) ^ st.t := by
    calc (4 * τ) ^ #st.J ≤ (((m : ℝ) / τ) ^ 2) ^ #st.J :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = (((m : ℝ) / τ) ^ #st.J) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((4 : ℝ) ^ st.t) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 16 ^ st.t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (2 : ℝ) ^ (#st.Jᶜ * m) ≤ 2 ^ st.t * (4 * τ) ^ #st.J * #st.Y := h.Y_large
    _ ≤ 2 ^ st.t * 16 ^ st.t * #st.Y := by gcongr
    _ = 2 ^ (5 * st.t) * #st.Y := by rw [← mul_pow, pow_mul]; norm_num

private theorem RealSimState.Good.output {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    {st : RealSimState n m} {o : O} (h : st.Good τ c R (.output o)) (hτ4 : 4 ≤ τ)
    (hτm : τ ^ 2 ≤ m) (hτc : 64 * n * (5 * c + 3) ≤ τ) (z : Fin n → Bool)
    (hz : ∀ i ∈ st.J, z i = st.ρ i) : R z o := by
  have hτ0 : 0 < τ := by linarith only [hτ4]
  have hJ : (#st.Jᶜ : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  have ht : (st.t : ℝ) ≤ c := by exact_mod_cast (Nat.le_add_right _ _).trans h.budget
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_forall_eq_of_isDense (r := τ) (D := 5 * st.t) hτ0
    h.X_nonempty (fun x hx x' hx' i hi => h.X_fixed x hx x' hx' i (by simpa using hi)) h.dense
    (fun y hy y' hy' i hi => h.Y_fixed y hy y' hy' i (by simpa using hi)) (h.two_pow_le hτ4 hτm)
    (by
      have h1 : (16 : ℝ) * #st.Jᶜ * (5 * st.t + 1) ≤ 64 * n * (5 * c + 3) := by
        have h1' : (16 : ℝ) * #st.Jᶜ ≤ 64 * n := by linarith
        have h2' : (5 * (st.t : ℝ) + 1) ≤ 5 * c + 3 := by linarith
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      exact_mod_cast h1.trans hτc)
    fun _ => z
  have hind : ind x y = z := by
    funext i
    by_cases hi : i ∈ st.J
    · rw [ind_apply, h.ind_eq x hx y hy i hi, hz i hi]
    · exact hxy i (mem_compl.mpr hi)
  simpa [lift, hind] using h.solves x (mem_coe.mpr hx) y (mem_coe.mpr hy)

/-- One step of simulating a comparison node `cmp fA fB pGt pLe`: split `Y` at a median `M`,
choose the larger half of `X` against `M`, pick a good piece `q` of the density-restoring partition
of `X'`, and fix Bob's blocks on `q.I`. -/
private theorem RealSimState.Good.exists_cmp_step {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    {fA : (Fin n → Fin m) → ℝ} {fB : (Fin n → Fin m → Bool) → ℝ}
    {pGt pLe : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O} {st : RealSimState n m}
    (h : st.Good τ c R (.cmp fA fB pGt pLe)) (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m)
    (hτc : 64 * n * (5 * c + 3) ≤ τ) :
    ∃ (goGt : Bool) (I : Finset (Fin n)) (next : (Fin n → Bool) → RealSimState n m),
      I ⊆ st.Jᶜ ∧
      (∀ ρ', (next ρ').J = st.J ∪ I) ∧
      (∀ ρ', (next ρ').ρ = fun i => if i ∈ I then ρ' i else st.ρ i) ∧
      (∀ ρ', (next ρ').t = st.t + 1) ∧
      (∀ ρ', (next ρ').Good τ c R (cond goGt pGt pLe)) := by
  classical
  have hτ : 0 < τ := by linarith only [hτ4]
  obtain ⟨M, hYle, hYge⟩ := exists_median_half st.Y h.Y_nonempty fB
  let Xgt := st.X.filter fun x => M < fA x
  let Xle := st.X.filter fun x => fA x ≤ M
  have hXsum : #Xgt + #Xle = #st.X := by
    have hdisj : Disjoint Xgt Xle := disjoint_filter.2 fun x _ h1 h2 => not_le_of_gt h1 h2
    have hunion : Xgt ∪ Xle = st.X := by
      ext x
      simp only [Xgt, Xle, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_or_ge M (fA x) with hlt | hle
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hle⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  -- Pick the larger half `(goGt, X', Y')`
  have hbranch : ∃ (goGt : Bool) (X' : Finset (Fin n → Fin m))
      (Y' : Finset (Fin n → Fin m → Bool)),
      X' ⊆ st.X ∧ Y' ⊆ st.Y ∧
      (#st.X : ℝ) ≤ 2 * #X' ∧ (#st.Y : ℝ) ≤ 2 * #Y' ∧
      (cond goGt pGt pLe).Solves (lift R) X' Y' := by
    by_cases hgt : #st.X ≤ 2 * #Xgt
    · refine ⟨true, Xgt, st.Y.filter fun y => fB y ≤ M, filter_subset _ _, filter_subset _ _,
        by exact_mod_cast hgt, hYle, fun x hx y hy => ?_⟩
      obtain ⟨hxX, hxM⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyY, hyM⟩ := mem_filter.1 (mem_coe.1 hy)
      have hsol := h.solves x (mem_coe.2 hxX) y (mem_coe.2 hyY)
      have hlt : fB y < fA x := lt_of_le_of_lt hyM hxM
      simpa [RealProtocol.run, hlt] using hsol
    · have hle : #st.X ≤ 2 * #Xle := by omega
      refine ⟨false, Xle, st.Y.filter fun y => M ≤ fB y, filter_subset _ _, filter_subset _ _,
        by exact_mod_cast hle, hYge, fun x hx y hy => ?_⟩
      obtain ⟨hxX, hxM⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyY, hyM⟩ := mem_filter.1 (mem_coe.1 hy)
      have hsol := h.solves x (mem_coe.2 hxX) y (mem_coe.2 hyY)
      have hnlt : ¬ fB y < fA x := not_lt_of_ge (hxM.trans hyM)
      simpa [RealProtocol.run, hnlt] using hsol
  obtain ⟨goGt, X', Y', hX'sub, hY'sub, hX'half, hY'half, hsol'⟩ := hbranch
  have hXpos : (0 : ℝ) < #st.X := by exact_mod_cast card_pos.2 h.X_nonempty
  have hX'ne : X'.Nonempty := card_pos.1 (Nat.cast_pos.1 (by linarith : (0 : ℝ) < #X'))
  obtain ⟨L, hL⟩ := exists_pieces hτ st.Jᶜ X'
  have hY'def : (2 : ℝ) ^ (#st.Jᶜ * m) ≤ 2 ^ (5 * st.t + 1) * #Y' := by
    calc (2 : ℝ) ^ (#st.Jᶜ * m) ≤ 2 ^ (5 * st.t) * #st.Y := h.two_pow_le hτ4 hτm
      _ ≤ 2 ^ (5 * st.t) * (2 * #Y') := by gcongr
      _ = 2 ^ (5 * st.t + 1) * #Y' := by rw [pow_succ]; ring
  have hJ : (#st.Jᶜ : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  have ht : (st.t : ℝ) ≤ c := by exact_mod_cast (Nat.le_add_right _ _).trans h.budget
  obtain ⟨q, hqL, hqgood⟩ := exists_piece_forall_le_card_filter (X₀ := st.X) (D := 5 * st.t + 1)
    hτ hL hX'ne h.dense hX'sub hX'half
    (fun x hx x' hx' i hi => h.X_fixed x (hX'sub hx) x' (hX'sub hx') i (by simpa using hi))
    (fun y hy y' hy' i hi => h.Y_fixed y (hY'sub hy) y' (hY'sub hy') i (by simpa using hi))
    hY'def
    (by
      have h1 : (64 : ℝ) * #st.Jᶜ * (5 * st.t + 1 + 2) ≤ 64 * n * (5 * c + 3) := by
        have h1' : (64 : ℝ) * #st.Jᶜ ≤ 64 * n := by linarith
        have h2' : (5 * (st.t : ℝ) + 1 + 2) ≤ 5 * c + 3 := by linarith
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      exact_mod_cast h1.trans hτc)
  have hIJ : q.I ⊆ st.Jᶜ := hL.I_subset q hqL
  have hcardJ := card_union_of_disjoint (subset_compl_iff_disjoint_left.mp hIJ)
  have hcardc : #(st.J ∪ q.I)ᶜ + #q.I = #st.Jᶜ := by
    simpa only [compl_union, ← sdiff_eq_inter_compl] using card_sdiff_add_card_eq_card hIJ
  let merge : (Fin n → Bool) → Fin n → Bool := fun ρ' i => if i ∈ q.I then ρ' i else st.ρ i
  let η : (Fin n → Bool) → Fin n → Fin m → Bool := fun ρ' =>
    (exists_fix_blocks Y' q.I q.α (merge ρ')).choose
  let next : (Fin n → Bool) → RealSimState n m := fun ρ' =>
    ⟨st.J ∪ q.I, merge ρ', q.P, Y'.filter fun y => ∀ i ∈ q.I, y i = η ρ' i, st.t + 1⟩
  refine ⟨goGt, q.I, next, hIJ, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ρ' => ?_⟩
  have hηspec := (exists_fix_blocks Y' q.I q.α (merge ρ')).choose_spec
  have hPsub : q.P ⊆ st.X := (hL.subset q hqL).trans hX'sub
  have hPcard := hL.card_le q hqL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- X_nonempty
    rw [← card_pos]
    by_contra hP0
    rw [Nat.eq_zero_of_not_pos hP0, Nat.cast_zero, mul_zero, zero_mul] at hPcard
    linarith only [hXpos, hX'half, hPcard]
  · -- X_fixed
    intro x hx x' hx' i hi
    rcases mem_union.1 hi with hi | hi
    · exact h.X_fixed x (hPsub hx) x' (hPsub hx') i hi
    · rw [hL.fixed q hqL x hx i hi, hL.fixed q hqL x' hx' i hi]
  · -- Y_fixed
    intro y hy y' hy' i hi
    rcases mem_union.1 hi with hi | hi
    · exact h.Y_fixed y (hY'sub (filter_subset _ _ hy)) y' (hY'sub (filter_subset _ _ hy')) i hi
    · rw [(mem_filter.1 hy).2 i hi, (mem_filter.1 hy').2 i hi]
  · -- ind_eq
    intro x hx y hy i hi
    rcases mem_union.1 hi with hi | hi
    · have hiq : i ∉ q.I := fun h' => mem_compl.1 (hIJ h') hi
      simp only [next, merge, hiq, ↓reduceIte]
      exact h.ind_eq x (hPsub hx) y (hY'sub (filter_subset _ _ hy)) i hi
    · simp only [next, merge, hi, ↓reduceIte]
      rw [(mem_filter.1 hy).2 i hi, hL.fixed q hqL x hx i hi]
      simpa [merge, hi] using hηspec.1 i hi
  · -- dense
    simpa only [next, compl_union, ← sdiff_eq_inter_compl] using hL.dense q hqL
  · -- Y_large
    dsimp only [next]
    set Y'' := Y'.filter fun y => ∀ i ∈ q.I, y i = η ρ' i
    have h1 := h.Y_large
    rw [← hcardc, add_mul, pow_add, mul_comm #q.I m] at h1
    rw [hcardJ]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (m * #q.I))
    calc (2 : ℝ) ^ (#(st.J ∪ q.I)ᶜ * m) * 2 ^ (m * #q.I)
        ≤ 2 ^ st.t * (4 * τ) ^ #st.J * #st.Y := h1
      _ ≤ 2 ^ st.t * (4 * τ) ^ #st.J * (2 * #Y') := by gcongr
      _ ≤ 2 ^ st.t * (4 * τ) ^ #st.J *
            (2 * (#(allowing Y' q.I q.α (merge ρ')) * (4 * τ) ^ #q.I)) := by
          gcongr; exact hqgood (merge ρ')
      _ ≤ 2 ^ st.t * (4 * τ) ^ #st.J * (2 * (#Y'' * 2 ^ (m * #q.I) * (4 * τ) ^ #q.I)) := by
          gcongr; exact hηspec.2
      _ = 2 ^ (st.t + 1) * (4 * τ) ^ (#st.J + #q.I) * #Y'' * 2 ^ (m * #q.I) := by
          rw [pow_succ, pow_add]; ring
  · -- X_large
    dsimp only [next]
    have h1 := h.X_large
    rw [← hcardc, pow_add] at h1
    rw [hcardJ, pow_add]
    have hmτ : ((m : ℝ) / τ) ^ #q.I * τ ^ #q.I = (m : ℝ) ^ #q.I := by
      rw [← mul_pow, div_mul_cancel₀ _ hτ.ne']
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < τ ^ #q.I)
    calc (m : ℝ) ^ #(st.J ∪ q.I)ᶜ * (((m : ℝ) / τ) ^ #st.J * ((m : ℝ) / τ) ^ #q.I) * τ ^ #q.I
        = (m : ℝ) ^ #(st.J ∪ q.I)ᶜ * (m : ℝ) ^ #q.I * ((m : ℝ) / τ) ^ #st.J := by
          rw [← mul_assoc, mul_assoc _ _ (τ ^ #q.I), hmτ]; ring
      _ ≤ 4 ^ st.t * #st.X := h1
      _ ≤ 4 ^ st.t * (2 * (2 * #q.P * τ ^ #q.I)) := by gcongr; linarith only [hX'half, hPcard]
      _ = 4 ^ (st.t + 1) * #q.P * τ ^ #q.I := by rw [pow_succ]; ring
  · -- solves
    exact hsol'.mono (coe_subset.2 (hL.subset q hqL)) (coe_subset.2 (filter_subset _ _))
  · -- budget
    have hb := h.budget
    dsimp only [next]
    cases goGt <;> simp only [RealProtocol.depth, Bool.cond_true, Bool.cond_false] at hb ⊢ <;> omega

private theorem exists_sim_real {τ : ℝ} {c : ℕ} {R : (Fin n → Bool) → O → Prop}
    (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) (hτc : 64 * n * (5 * c + 3) ≤ τ) :
    ∀ (p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O) (st : RealSimState n m),
      st.Good τ c R p →
      ∃ t : DecisionTree (Fin n) O,
        (∀ z, (∀ i ∈ st.J, z i = st.ρ i) → R z (t.eval z)) ∧
        ((m : ℝ) / τ) ^ (#st.J + t.depth) ≤ 4 ^ (st.t + p.depth) := by
  classical
  have hτ : 0 < τ := by linarith only [hτ4]
  have hM : (1 : ℝ) ≤ m / τ := (one_le_div hτ).2
    ((le_mul_of_one_le_left hτ.le (by linarith only [hτ4])).trans (sq τ ▸ hτm))
  intro p
  induction p with
  | output o =>
    intro st h
    exact ⟨.leaf o, fun z hz => h.output hτ4 hτm hτc z hz, by simpa using h.pow_le⟩
  | cmp fA fB pGt pLe ihGt ihLe =>
    intro st h
    obtain ⟨goGt, I, next, hIJ, hJeq, hρeq, hteq, hgood⟩ := h.exists_cmp_step hτ4 hτm hτc
    have hbranch_ih : ∀ ρ', ∃ t : DecisionTree (Fin n) O,
        (∀ z, (∀ i ∈ (next ρ').J, z i = (next ρ').ρ i) → R z (t.eval z)) ∧
        ((m : ℝ) / τ) ^ (#(next ρ').J + t.depth) ≤
          4 ^ ((next ρ').t + (cond goGt pGt pLe).depth) := by
      intro ρ'
      cases goGt with
      | true => exact ihGt (next ρ') (hgood ρ')
      | false => exact ihLe (next ρ') (hgood ρ')
    choose tree htree_eval htree_depth using hbranch_ih
    let t := DecisionTree.graft I.toList tree st.ρ
    refine ⟨t, fun z hz => ?_, ?_⟩
    · simp only [t, DecisionTree.eval_graft]
      let ρ' : Fin n → Bool := fun j => if j ∈ I.toList then z j else st.ρ j
      refine htree_eval ρ' z fun i hi => ?_
      rw [hJeq ρ', mem_union] at hi
      rw [hρeq ρ']
      dsimp only
      split_ifs with hiI
      · simp [ρ', hiI]
      · exact hz i (hi.resolve_right hiI)
    · obtain ⟨ρ₀, -, hρ₀⟩ := exists_mem_eq_sup univ univ_nonempty fun ρ' => (tree ρ').depth
      have hdepth : t.depth ≤ #I + (tree ρ₀).depth := by
        have h := DecisionTree.depth_graft_le I.toList tree st.ρ (d := (tree ρ₀).depth)
          fun ρ' => hρ₀ ▸ le_sup (f := fun ρ' => (tree ρ').depth) (mem_univ ρ')
        simpa [t] using h
      have hJcard : #(next ρ₀).J = #st.J + #I := by
        rw [hJeq ρ₀]
        exact card_union_of_disjoint (subset_compl_iff_disjoint_left.mp hIJ)
      have hstep_le : (cond goGt pGt pLe).depth + 1 ≤ (RealProtocol.cmp fA fB pGt pLe).depth := by
        cases goGt <;> simp
      calc ((m : ℝ) / τ) ^ (#st.J + t.depth)
          ≤ ((m : ℝ) / τ) ^ (#st.J + #I + (tree ρ₀).depth) :=
            pow_le_pow_right₀ hM (by omega)
        _ = ((m : ℝ) / τ) ^ (#(next ρ₀).J + (tree ρ₀).depth) := by rw [hJcard]
        _ ≤ 4 ^ ((next ρ₀).t + (cond goGt pGt pLe).depth) := htree_depth ρ₀
        _ ≤ 4 ^ (st.t + (RealProtocol.cmp fA fB pGt pLe).depth) := by
            rw [hteq ρ₀]
            exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem sixtyFour_mul_depth_add_three_le {τ : ℝ} (hτ4 : 4 ≤ τ)
    (hτn : 384 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hc : (4 : ℝ) ^ p.depth < ((m : ℝ) / τ) ^ n) :
    64 * n * (5 * p.depth + 3) ≤ τ := by
  have hcn : 2 * p.depth ≤ n * (Nat.log 2 m + 1) := by
    have h1 : ((m : ℝ) / τ) ^ n ≤ (m : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (div_le_self (Nat.cast_nonneg m) (by linarith only [hτ4])) n
    have h2 : (m : ℝ) ^ n ≤ 2 ^ (n * (Nat.log 2 m + 1)) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m)
        (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) m).le) n
    have h3 : (2 : ℝ) ^ (2 * p.depth) < 2 ^ (n * (Nat.log 2 m + 1)) := by
      rw [pow_mul]; norm_num
      exact (hc.trans_le h1).trans_le h2
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3
    omega
  have h1 : 64 * n * (5 * p.depth + 3) ≤ 384 * n ^ 2 * (Nat.log 2 m + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc 64 * n * (5 * p.depth + 3) = 160 * n * (2 * p.depth) + 192 * n * 1 := by ring
        _ ≤ 160 * n * (n * (Nat.log 2 m + 1)) + 224 * n * (n * (Nat.log 2 m + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hcn)
              (Nat.mul_le_mul (by omega) (Nat.mul_pos hn (Nat.succ_pos _)))
        _ = 384 * n ^ 2 * (Nat.log 2 m + 1) := by ring
  exact le_trans (by exact_mod_cast h1) hτn

/-- **Real-Communication Lifting Theorem**.
Let `4 ≤ τ`, `τ ^ 2 ≤ m`, and `384 * n ^ 2 * (⌊log₂ m⌋ + 1) ≤ τ`. If a real communication protocol
of depth `c` solves `lift R` on all inputs, then there exists a decision tree of depth `d` solving
`R` with `(m / τ) ^ d ≤ 4 ^ c`. -/
theorem exists_decisionTree_of_realProtocol_solves {R : (Fin n → Bool) → O → Prop} {τ : ℝ}
    (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) (hτn : 384 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hp : p.Solves (lift R) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ ((m : ℝ) / τ) ^ t.depth ≤ 4 ^ p.depth := by
  have hτ : 0 < τ := by linarith only [hτ4]
  have hτm' : τ ≤ m := (le_mul_of_one_le_left hτ.le (by linarith only [hτ4])).trans (sq τ ▸ hτm)
  have hm : 0 < m := by exact_mod_cast hτ.trans_le hτm'
  have hM : (1 : ℝ) ≤ m / τ := (one_le_div hτ).2 hτm'
  by_cases hc : ((m : ℝ) / τ) ^ n ≤ 4 ^ p.depth
  · have htot : ∀ z, ∃ o, R z o := fun z =>
      ⟨_, hp (fun _ => ⟨0, hm⟩) trivial (fun i _ => z i) trivial⟩
    choose f hf using htot
    obtain ⟨t, ht, hdepth⟩ := DecisionTree.exists_computes f
    refine ⟨t, fun z => by rw [ht z]; exact hf z, ?_⟩
    rw [Fintype.card_fin] at hdepth
    exact (pow_le_pow_right₀ hM hdepth).trans hc
  · push Not at hc
    have hτc : 64 * n * (5 * p.depth + 3) ≤ τ :=
      sixtyFour_mul_depth_add_three_le hτ4 hτn hc
    let st₀ : RealSimState n m := ⟨∅, fun _ => false, univ, univ, 0⟩
    have hinit : st₀.Good τ p.depth R p :=
      ⟨univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩, by simp [st₀],
        by simp [st₀], by simp [st₀], isDense_univ hτ.le hτm' _,
        by simp [st₀, ← pow_mul, mul_comm], by simp [st₀],
        hp.mono (Set.subset_univ _) (Set.subset_univ _), by simp [st₀]⟩
    obtain ⟨t, ht, hd⟩ := exists_sim_real hτ4 hτm hτc p st₀ hinit
    exact ⟨t, fun z => ht z (by simp [st₀]), by simpa [st₀] using hd⟩

/-- **Real-Communication Lifting with `τ = √m`**: if `16 ≤ m` and
`384 * n ^ 2 * (⌊log₂ m⌋ + 1) ≤ √m`, then every real communication protocol of depth `c` solving
`lift R` yields a decision tree of depth `d` solving `R` with `d · log₂ m ≤ 4 · c`. -/
theorem realProtocol_depth_mul_logb_le {R : (Fin n → Bool) → O → Prop} (hm : 16 ≤ m)
    (hmn : 384 * n ^ 2 * (Nat.log 2 m + 1) ≤ Real.sqrt m)
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hp : p.Solves (lift R) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ t.depth * Real.logb 2 m ≤ 4 * p.depth := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have h4 : (4 : ℝ) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast show 4 ^ 2 ≤ m by omega)
  obtain ⟨t, ht, hdepth⟩ := exists_decisionTree_of_realProtocol_solves h4 hsq.le hmn hp
  refine ⟨t, ht, ?_⟩
  have hdiv : (m : ℝ) / Real.sqrt m = Real.sqrt m :=
    (div_eq_iff (by linarith only [h4] : Real.sqrt m ≠ 0)).mpr (sq (Real.sqrt m) ▸ hsq.symm)
  have h4pow : (4 : ℝ) ^ p.depth = 2 ^ (2 * p.depth) := by
    rw [pow_mul]; norm_num
  rw [hdiv, h4pow] at hdepth
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdepth
  rw [Real.logb_pow, Real.logb_two_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hsqrt : Real.logb 2 m = 2 * Real.logb 2 (Real.sqrt m) := by
    simpa only [Real.logb_pow, Nat.cast_ofNat] using congrArg (Real.logb 2) hsq.symm
  rw [hsqrt]
  linarith [hlog]

end RealLifting

end CslibFrontier.ProofComplexity
