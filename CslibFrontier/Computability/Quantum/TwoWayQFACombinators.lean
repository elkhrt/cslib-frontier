module

public import CslibFrontier.Computability.Quantum.TwoWayQFA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combinators for Two-Way Quantum Finite Automata

This module develops basic probability identities and compositional combinators for two-way
quantum finite automata (`CslibFrontier.Computability.TwoWayQFA`): deterministic two-way finite
automata (`TwoWayDFA.toTwoWayQFA`), and basic ensemble/convolution lemmas used by sequential
and loop combinators.

## Main definitions

* `CslibFrontier.Computability.TwoWayDFA`: a deterministic two-way finite automaton and its
  embedding
  `TwoWayDFA.toTwoWayQFA` into 2QCFAs.
* `CslibFrontier.Computability.TwoWayQFA.seq`: sequential composition of two 2QCFAs with quantum
  reset
  to `|0...0⟩⟨0...0|` and head rewind to `▷`.
* `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit`: geometric repeat-until-exit loop
  combining
  a check 2QCFA with an exit-condition 2QCFA.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt`:
  conservation of total probability `1` across accept, reject, and non-halting configurations.
* `CslibFrontier.Computability.TwoWayQFA.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top`:
  almost-sure halting from finite expected runtime.
* `CslibFrontier.Computability.TwoWayQFA.seq_acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.seq_expectedTime_le`: exact acceptance probability and
  expected-time bound for sequential composition.
* `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit_acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit_expectedTime_le`: exact acceptance
  probability and expected-time bound for repeat-until-exit loops.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

/-! ### Helper lemmas on `SelectiveQuantumOp` and density matrices -/

/-- Embed a `k₁`-qubit density matrix into `k₂` qubits (`k₁ ≤ k₂`) by zero-padding auxiliary
qubits `k₁, …, k₂ - 1` with `false`. -/
@[expose] def embedDensity {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (ρ : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    Matrix (QubitBasis k₂) (QubitBasis k₂) ℂ :=
  Matrix.of fun b' b =>
    if (∀ i : Fin k₂, k₁ ≤ i.val → b' i = false) ∧
        (∀ i : Fin k₂, k₁ ≤ i.val → b i = false) then
      ρ (fun i => b' (Fin.castLE h i)) (fun i => b (Fin.castLE h i))
    else 0

theorem embedDensity_zero {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    embedDensity h (0 : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) = 0 := by
  ext a b; simp [embedDensity]

theorem embedDensity_add {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A B : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    embedDensity h (A + B) = embedDensity h A + embedDensity h B := by
  ext a b; simp only [embedDensity, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem embedDensity_smul {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (c : ℂ)
    (A : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    embedDensity h (c • A) = c • embedDensity h A := by
  ext a b; simp only [embedDensity, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedDensity_sum {α : Type*} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (S : Finset α)
    (f : α → Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    embedDensity h (∑ a ∈ S, f a) = ∑ a ∈ S, embedDensity h (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [embedDensity_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedDensity_add, ih]

theorem embedDensity_zeroDensity {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    embedDensity h (zeroDensity k₁) = zeroDensity k₂ := by
  ext b' b
  simp only [embedDensity, zeroDensity, Matrix.of_apply]
  by_cases hhi' : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = false
  · by_cases hhi : ∀ i : Fin k₂, k₁ ≤ i.val → b i = false
    · have hiff' : b' = (fun _ => false) ↔ (fun i : Fin k₁ => b' (Fin.castLE h i)) =
          (fun _ => false) := by
        constructor
        · intro heq; funext i; simp [heq]
        · intro heq; funext i
          by_cases hi : i.val < k₁
          · exact congrFun heq ⟨i.val, hi⟩
          · exact hhi' i (Nat.le_of_not_lt hi)
      have hiff : b = (fun _ => false) ↔ (fun i : Fin k₁ => b (Fin.castLE h i)) =
          (fun _ => false) := by
        constructor
        · intro heq; funext i; simp [heq]
        · intro heq; funext i
          by_cases hi : i.val < k₁
          · exact congrFun heq ⟨i.val, hi⟩
          · exact hhi i (Nat.le_of_not_lt hi)
      simp only [eq_true hhi', eq_true hhi, and_self, ↓reduceIte, hiff', hiff]
    · have hne : b ≠ fun _ => false := fun heq => hhi fun i _ => by simp [heq]
      simp only [eq_false hhi, and_false, ↓reduceIte, hne, and_false]
  · have hne : b' ≠ fun _ => false := fun heq => hhi' fun i _ => by simp [heq]
    simp only [eq_false hhi', false_and, ↓reduceIte, hne]

theorem trace_embedDensity {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (ρ : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    (embedDensity h ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, embedDensity, Matrix.of_apply]
  let g : QubitBasis k₁ → QubitBasis k₂ := fun c i =>
    if hi : i.val < k₁ then c ⟨i.val, hi⟩ else false
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ heq
    funext i
    have hi := congrFun heq (Fin.castLE h i)
    simpa [g, i.isLt] using hi
  rw [← Finset.sum_subset (s₁ := Finset.univ.image g) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ heq => hg_inj heq)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hhi : ∀ i : Fin k₂, k₁ ≤ i.val → g c i = false := fun i hi => by
      simp [g, Nat.not_lt.mpr hi]
    have hlo : (fun i : Fin k₁ => g c (Fin.castLE h i)) = c := by funext i; simp [g, i.isLt]
    simp only [eq_true hhi, and_self, ↓reduceIte, hlo]
  · intro x _ hx
    by_cases hhi : ∀ i : Fin k₂, k₁ ≤ i.val → x i = false
    · exfalso
      apply hx
      refine Finset.mem_image.mpr ⟨fun i => x (Fin.castLE h i), Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i.val < k₁
      · simp [g, hi]
      · simp [g, hi, (hhi i (Nat.le_of_not_lt hi)).symm]
    · simp only [eq_false hhi, and_self, ↓reduceIte]

theorem liftQubitMatrix_conj_embedDensity {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A ρ : Matrix (QubitBasis k₁) (QubitBasis k₁) ℂ) :
    liftQubitMatrix h A * embedDensity h ρ * (liftQubitMatrix h A)ᴴ =
      embedDensity h (A * ρ * Aᴴ) := by
  let g : QubitBasis k₁ → QubitBasis k₂ := fun c i =>
    if hi : i.val < k₁ then c ⟨i.val, hi⟩ else false
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ heq
    funext i
    have hi := congrFun heq (Fin.castLE h i)
    simpa [g, i.isLt] using hi
  have hsum_g : ∀ f : QubitBasis k₂ → ℂ,
      (∀ y, (¬ ∀ i : Fin k₂, k₁ ≤ i.val → y i = false) → f y = 0) →
      ∑ y : QubitBasis k₂, f y = ∑ y₁ : QubitBasis k₁, f (g y₁) := by
    intro f hf
    rw [← Finset.sum_subset (s₁ := Finset.univ.image g) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ heq => hg_inj heq)]
    · intro y _ hy
      refine hf y fun hhi => hy ?_
      refine Finset.mem_image.mpr ⟨fun i => y (Fin.castLE h i), Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i.val < k₁
      · simp [g, hi]
      · simp [g, hi, (hhi i (Nat.le_of_not_lt hi)).symm]
  ext b' b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftQubitMatrix, embedDensity,
    Matrix.of_apply]
  by_cases hb' : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = false
  · by_cases hb : ∀ i : Fin k₂, k₁ ≤ i.val → b i = false
    · simp only [eq_true hb', eq_true hb, and_self, ↓reduceIte]
      rw [hsum_g]
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        have hgy_hi : ∀ i : Fin k₂, k₁ ≤ i.val → g y₁ i = false := fun i hi => by
          simp [g, Nat.not_lt.mpr hi]
        have hgy_lo : (fun i : Fin k₁ => g y₁ (Fin.castLE h i)) = y₁ := by
          funext i; simp [g, i.isLt]
        have hb_gy : ∀ i : Fin k₂, k₁ ≤ i.val → b i = g y₁ i := fun i hi => by
          rw [hb i hi, hgy_hi i hi]
        rw [hsum_g]
        · refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun x₁ _ => ?_)
            (by simp only [eq_true hb_gy, ↓reduceIte, hgy_lo])
          have hgx_hi : ∀ i : Fin k₂, k₁ ≤ i.val → g x₁ i = false := fun i hi => by
            simp [g, Nat.not_lt.mpr hi]
          have hgx_lo : (fun i : Fin k₁ => g x₁ (Fin.castLE h i)) = x₁ := by
            funext i; simp [g, i.isLt]
          have hb'_gx : ∀ i : Fin k₂, k₁ ≤ i.val → b' i = g x₁ i := fun i hi => by
            rw [hb' i hi, hgx_hi i hi]
          simp only [eq_true hb'_gx, eq_true hgx_hi, eq_true hgy_hi, and_self, ↓reduceIte,
            hgx_lo, hgy_lo]
        · intro x hx
          have h0 : ¬ ((∀ i : Fin k₂, k₁ ≤ i.val → x i = false) ∧
              ∀ i : Fin k₂, k₁ ≤ i.val → g y₁ i = false) := fun h1 => hx h1.1
          simp only [eq_false h0, ↓reduceIte, mul_zero]
      · intro y hy
        by_cases hby : ∀ i : Fin k₂, k₁ ≤ i.val → b i = y i
        · exfalso; apply hy; intro i hi; rw [← hby i hi, hb i hi]
        · simp only [eq_false hby, ↓reduceIte, star_zero, mul_zero]
    · simp only [eq_false hb, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hby : ∀ i : Fin k₂, k₁ ≤ i.val → b i = y i
      · have hyhi : ¬ ∀ i : Fin k₂, k₁ ≤ i.val → y i = false := fun h1 =>
          hb fun i hi => by rw [hby i hi, h1 i hi]
        have hzero : ∑ x : QubitBasis k₂,
            (if ∀ i : Fin k₂, k₁ ≤ i.val → b' i = x i then
              A (fun i => b' (Fin.castLE h i)) (fun i => x (Fin.castLE h i)) else 0) *
            (if (∀ i : Fin k₂, k₁ ≤ i.val → x i = false) ∧
                ∀ i : Fin k₂, k₁ ≤ i.val → y i = false then
              ρ (fun i => x (Fin.castLE h i)) (fun i => y (Fin.castLE h i)) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            simp only [eq_false hyhi, and_false, ↓reduceIte, mul_zero]
        rw [hzero, zero_mul]
      · simp only [eq_false hby, ↓reduceIte, star_zero, mul_zero]
  · simp only [eq_false hb', false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hzero : ∑ x : QubitBasis k₂,
        (if ∀ i : Fin k₂, k₁ ≤ i.val → b' i = x i then
          A (fun i => b' (Fin.castLE h i)) (fun i => x (Fin.castLE h i)) else 0) *
        (if (∀ i : Fin k₂, k₁ ≤ i.val → x i = false) ∧
            ∀ i : Fin k₂, k₁ ≤ i.val → y i = false then
          ρ (fun i => x (Fin.castLE h i)) (fun i => y (Fin.castLE h i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : ∀ i : Fin k₂, k₁ ≤ i.val → x i = false
      · have hne : ¬ ∀ i : Fin k₂, k₁ ≤ i.val → b' i = x i := fun h1 =>
          hb' fun i hi => by rw [h1 i hi, hx i hi]
        simp only [eq_false hne, ↓reduceIte, zero_mul]
      · simp only [eq_false hx, false_and, ↓reduceIte, mul_zero]
    rw [hzero, zero_mul]

theorem resetZero_conj {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (τ₀ τ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    ∑ j : Fin (SelectiveQuantumOp.resetZero (k := k) τ₀).numKraus,
      (SelectiveQuantumOp.resetZero (k := k) τ₀).kraus τ j * ρ *
        ((SelectiveQuantumOp.resetZero (k := k) τ₀).kraus τ j)ᴴ =
      if τ = τ₀ then ρ.trace • zeroDensity k else 0 := by
  by_cases hτ : τ = τ₀
  · subst hτ
    simp only [↓reduceIte]
    ext x y
    simp only [SelectiveQuantumOp.resetZero, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, zeroDensity_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, ↓reduceIte]
    by_cases hxy : x = (fun _ => false) ∧ y = (fun _ => false)
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one, true_and]
      have hterm : ∀ j : Fin (Fintype.card (QubitBasis k)),
          ∑ v : QubitBasis k,
            (∑ u : QubitBasis k,
              (if u = (Fintype.equivFin (QubitBasis k)).symm j then (1 : ℂ) else 0) * ρ u v) *
            star (if v = (Fintype.equivFin (QubitBasis k)).symm j then (1 : ℂ) else 0) =
          ρ ((Fintype.equivFin (QubitBasis k)).symm j)
            ((Fintype.equivFin (QubitBasis k)).symm j) := by
        intro j
        rw [Finset.sum_eq_single ((Fintype.equivFin (QubitBasis k)).symm j)]
        · rw [Finset.sum_eq_single ((Fintype.equivFin (QubitBasis k)).symm j)]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      exact Fintype.sum_equiv (Fintype.equivFin (QubitBasis k)).symm _ _ fun _ => rfl
    · simp only [hxy, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases hx : x = fun _ => false
      · have hy : y ≠ fun _ => false := fun hy => hxy ⟨hx, hy⟩
        simp [hy]
      · simp [hx]
  · simp [SelectiveQuantumOp.resetZero, hτ]

theorem mapOutcome_conj_inj {k : ℕ} {T T' : Type*} [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T'] {g : T → T'} (_hg : Function.Injective g)
    (E : SelectiveQuantumOp k T) (τ' : T') (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    ∑ j : Fin (E.mapOutcome g).numKraus,
      (E.mapOutcome g).kraus τ' j * ρ * ((E.mapOutcome g).kraus τ' j)ᴴ =
      ∑ τ : T, if g τ = τ' then ∑ j : Fin E.numKraus, E.kraus τ j * ρ * (E.kraus τ j)ᴴ else 0 := by
  let e : Fin (Fintype.card T * E.numKraus) ≃ T × Fin E.numKraus :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin T).symm (Equiv.refl _))
  have hre : ∑ idx : Fin (Fintype.card T * E.numKraus),
      (E.mapOutcome g).kraus τ' idx * ρ * ((E.mapOutcome g).kraus τ' idx)ᴴ =
      ∑ pj : T × Fin E.numKraus,
        (if g pj.1 = τ' then E.kraus pj.1 pj.2 * ρ * (E.kraus pj.1 pj.2)ᴴ else 0) := by
    refine Fintype.sum_equiv e _ _ fun idx => ?_
    have he1 : (e idx).1 = (Fintype.equivFin T).symm (Fin.divNat idx) := rfl
    have he2 : (e idx).2 = Fin.modNat idx := rfl
    simp only [SelectiveQuantumOp.mapOutcome, he1, he2]
    split_ifs <;> simp
  change ∑ idx : Fin (Fintype.card T * E.numKraus),
      (E.mapOutcome g).kraus τ' idx * ρ * ((E.mapOutcome g).kraus τ' idx)ᴴ = _
  rw [hre, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs
  · rfl
  · simp

/-! ### Basic probability identities for `TwoWayQFA` -/

namespace TwoWayQFA

variable {Q Γ T : Type*} [Fintype T] [DecidableEq T] {k : ℕ}

theorem trace_stepOp [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (E : TwoWayQFAEnsemble Q k w.length) :
    ∑ c' : TwoWayQFACfg Q w.length, (M.stepOp w E c').trace =
      ∑ c : TwoWayQFACfg Q w.length, (E c).trace := by
  unfold stepOp
  simp_rw [Matrix.trace_add, Finset.sum_add_distrib, Matrix.trace_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hhalt : c.1 = M.qAcc ∨ c.1 = M.qRej
  · simp [hhalt]
  · simp only [hhalt, ↓reduceIte, Matrix.trace_zero, zero_add]
    set op := M.deltaQ c.1 (inputTapeAt w c.2)
    have hswap : ∑ c' : TwoWayQFACfg Q w.length,
        (∑ τ : T, if M.nextCfg w c τ = c' then
          ∑ j : Fin op.numKraus, op.kraus τ j * E c * (op.kraus τ j)ᴴ else 0).trace =
        ∑ τ : T, ∑ j : Fin op.numKraus, (op.kraus τ j * E c * (op.kraus τ j)ᴴ).trace := by
      simp_rw [Matrix.trace_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_eq_single (M.nextCfg w c τ)]
      · simp [Matrix.trace_sum]
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hswap]
    have hcyc : ∀ τ : T, ∀ j : Fin op.numKraus,
        (op.kraus τ j * E c * (op.kraus τ j)ᴴ).trace =
        ((op.kraus τ j)ᴴ * op.kraus τ j * E c).trace := fun τ j => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul]
    rw [op.complete, one_mul]

theorem trace_ensembleAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : ∑ c : TwoWayQFACfg Q w.length, (M.ensembleAt w t c).trace = 1 := by
  induction t with
  | zero =>
    unfold ensembleAt initEnsemble
    rw [Finset.sum_eq_single (M.initCfg w.length)]
    · simp [trace_zeroDensity]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    unfold ensembleAt
    rw [M.trace_stepOp, ih]

theorem acceptProbAt_nonneg [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : 0 ≤ M.acceptProbAt w t :=
  Finset.sum_nonneg fun c _ => posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w t c)

theorem rejectProbAt_nonneg [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : 0 ≤ M.rejectProbAt w t :=
  Finset.sum_nonneg fun c _ => posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w t c)

theorem nonHaltProbAt_nonneg [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : 0 ≤ M.nonHaltProbAt w t :=
  Finset.sum_nonneg fun c _ => posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w t c)

theorem acceptProbAt_add_rejectProbAt_add_nonHaltProbAt [Fintype Q] [DecidableEq Q]
    (M : TwoWayQFA Q Γ T k) (w : List Γ) (t : ℕ) :
    M.acceptProbAt w t + M.rejectProbAt w t + M.nonHaltProbAt w t = 1 := by
  unfold acceptProbAt rejectProbAt nonHaltProbAt
  have hpart : ∀ f : TwoWayQFACfg Q w.length → ℝ,
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q w.length => c.1 = M.qAcc), f c) +
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q w.length => c.1 = M.qRej), f c) +
      (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg Q w.length => c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej), f c) =
      ∑ c : TwoWayQFACfg Q w.length, f c := by
    intro f
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases ha : c.1 = M.qAcc
    · simp [ha, M.hAccNeRej]
    · by_cases hr : c.1 = M.qRej
      · simp [hr, M.hAccNeRej.symm]
      · simp [ha, hr]
  rw [hpart]
  have htr := congrArg Complex.re (M.trace_ensembleAt w t)
  simpa [Complex.re_sum] using htr

theorem acceptProbAt_le_one [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : M.acceptProbAt w t ≤ 1 := by
  have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
  have hr := M.rejectProbAt_nonneg w t
  have hn := M.nonHaltProbAt_nonneg w t
  linarith

theorem rejectProbAt_le_one [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) : M.rejectProbAt w t ≤ 1 := by
  have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
  have ha := M.acceptProbAt_nonneg w t
  have hn := M.nonHaltProbAt_nonneg w t
  linarith

theorem acceptProbAt_mono [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    Monotone (M.acceptProbAt w) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [← M.toQTM_acceptProbAt w t, ← M.toQTM_acceptProbAt w (t + 1)]
  exact M.toQTM.acceptProbAt_mono w 1 one_pos t

theorem rejectProbAt_mono [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    Monotone (M.rejectProbAt w) := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold rejectProbAt
  refine Finset.sum_le_sum fun c hc => ?_
  have hrej : c.1 = M.qRej := (Finset.mem_filter.mp hc).2
  change (M.ensembleAt w t c).trace.re ≤ (M.stepOp w (M.ensembleAt w t) c).trace.re
  unfold stepOp
  simp only [hrej, or_true, ↓reduceIte, Matrix.trace_add, Complex.add_re, le_add_iff_nonneg_right]
  refine posSemidef_trace_re_nonneg (posSemidef_sum _ _ fun x _ => ?_)
  split_ifs
  · exact Matrix.PosSemidef.zero
  · refine posSemidef_sum _ _ fun τ _ => ?_
    split_ifs
    · refine posSemidef_sum _ _ fun j _ => ?_
      exact posSemidef_mul_conjTranspose_same (M.ensembleAt_posSemidef w t x) _
    · exact Matrix.PosSemidef.zero

theorem acceptProb_nonneg [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    0 ≤ M.acceptProb w :=
  le_ciSup_of_le ⟨1,
    Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩ 0 (M.acceptProbAt_nonneg w 0)

theorem acceptProb_le_one [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.acceptProb w ≤ 1 :=
  ciSup_le (M.acceptProbAt_le_one w)

theorem rejectProb_nonneg [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    0 ≤ M.rejectProb w :=
  le_ciSup_of_le ⟨1,
    Set.forall_mem_range.mpr (M.rejectProbAt_le_one w)⟩ 0 (M.rejectProbAt_nonneg w 0)

theorem rejectProb_le_one [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.rejectProb w ≤ 1 :=
  ciSup_le (M.rejectProbAt_le_one w)

theorem acceptProb_add_rejectProb_le_one [Fintype Q] [DecidableEq Q]
    (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.acceptProb w + M.rejectProb w ≤ 1 := by
  have ha : Filter.Tendsto (M.acceptProbAt w) Filter.atTop (nhds (M.acceptProb w)) :=
    tendsto_atTop_ciSup (M.acceptProbAt_mono w) ⟨1,
      Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩
  have hr : Filter.Tendsto (M.rejectProbAt w) Filter.atTop (nhds (M.rejectProb w)) :=
    tendsto_atTop_ciSup (M.rejectProbAt_mono w) ⟨1,
      Set.forall_mem_range.mpr (M.rejectProbAt_le_one w)⟩
  refine le_of_tendsto_of_tendsto' (ha.add hr) tendsto_const_nhds fun t => ?_
  have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
  have hn := M.nonHaltProbAt_nonneg w t
  linarith

theorem acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top [Fintype Q] [DecidableEq Q]
    (M : TwoWayQFA Q Γ T k) (w : List Γ) (hfin : M.expectedTime w ≠ ⊤) :
    M.acceptProb w + M.rejectProb w = 1 := by
  have ha : Filter.Tendsto (M.acceptProbAt w) Filter.atTop (nhds (M.acceptProb w)) :=
    tendsto_atTop_ciSup (M.acceptProbAt_mono w) ⟨1,
      Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩
  have hr : Filter.Tendsto (M.rejectProbAt w) Filter.atTop (nhds (M.rejectProb w)) :=
    tendsto_atTop_ciSup (M.rejectProbAt_mono w) ⟨1,
      Set.forall_mem_range.mpr (M.rejectProbAt_le_one w)⟩
  have hsum_fin : Summable (M.nonHaltProbAt w) := by
    have hlt : ∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w t) < ⊤ := lt_top_iff_ne_top.mpr hfin
    exact ENNReal.summable_toReal hfin |> fun hs => by
      refine hs.congr fun t => ?_
      exact ENNReal.toReal_ofReal (M.nonHaltProbAt_nonneg w t)
  have hnh : Filter.Tendsto (M.nonHaltProbAt w) Filter.atTop (nhds 0) :=
    hsum_fin.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun t => M.acceptProbAt w t + M.rejectProbAt w t + M.nonHaltProbAt w t)
      Filter.atTop (nhds (M.acceptProb w + M.rejectProb w + 0)) := (ha.add hr).add hnh
  have hconst : Filter.Tendsto (fun t => M.acceptProbAt w t + M.rejectProbAt w t +
    M.nonHaltProbAt w t)
      Filter.atTop (nhds 1) := by
    simp [M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w]
  have heq := tendsto_nhds_unique h1 hconst
  linarith

/-! ### Linear convolution helper for driven 2QCFA ensembles -/

/-- Convolution of a 2QCFA's evolution with a scalar arrival-mass sequence `a : ℕ → ℝ`. -/
@[expose] def drivenEnsemble [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (a : ℕ → ℝ) (t : ℕ) : TwoWayQFAEnsemble Q k w.length :=
  ∑ s ∈ Finset.range (t + 1), (a s : ℂ) • M.ensembleAt w (t - s)

theorem drivenEnsemble_zero [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (a : ℕ → ℝ) : M.drivenEnsemble w a 0 = (a 0 : ℂ) • M.initEnsemble w.length := by
  simp [drivenEnsemble, ensembleAt]

theorem drivenEnsemble_succ [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (a : ℕ → ℝ) (t : ℕ) :
    M.drivenEnsemble w a (t + 1) =
      M.stepOp w (M.drivenEnsemble w a t) + (a (t + 1) : ℂ) • M.initEnsemble w.length := by
  unfold drivenEnsemble
  rw [Finset.sum_range_succ]
  congr 1
  · have hstep : ∀ s ∈ Finset.range (t + 1),
        (a s : ℂ) • M.ensembleAt w (t + 1 - s) =
          M.stepOp w ((a s : ℂ) • M.ensembleAt w (t - s)) := by
      intro s hs
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [hsub, ensembleAt, M.stepOp_smul]
    rw [Finset.sum_congr rfl hstep]
    clear hstep
    induction (Finset.range (t + 1)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext c'
      simp [stepOp]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, M.stepOp_add, ih]
  · simp [ensembleAt]

/-- Convolution `iSup` identity for a nonnegative summable arrival sequence and a bounded monotone
probability sequence. -/
theorem iSup_convolution_eq_tsum_mul_iSup {a f : ℕ → ℝ}
    (ha0 : ∀ s, 0 ≤ a s) (ha : Summable a)
    (hf0 : ∀ t, 0 ≤ f t) (hf_mono : Monotone f) (hf_bdd : BddAbove (Set.range f)) :
    (⨆ t : ℕ, ∑ s ∈ Finset.range (t + 1), a s * f (t - s)) = (∑' s, a s) * (⨆ t, f t) := by
  have hsup_nonneg : 0 ≤ ⨆ t, f t := le_ciSup_of_le hf_bdd 0 (hf0 0)
  have htsum_nonneg : 0 ≤ ∑' s, a s := tsum_nonneg ha0
  have hle : ∀ t, ∑ s ∈ Finset.range (t + 1), a s * f (t - s) ≤ (∑' s, a s) * ⨆ u, f u := by
    intro t
    calc
      ∑ s ∈ Finset.range (t + 1), a s * f (t - s)
          ≤ ∑ s ∈ Finset.range (t + 1), a s * ⨆ u, f u :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (le_ciSup hf_bdd (t - s)) (ha0 s)
      _ = (∑ s ∈ Finset.range (t + 1), a s) * ⨆ u, f u := by rw [Finset.sum_mul]
      _ ≤ (∑' s, a s) * ⨆ u, f u :=
        mul_le_mul_of_nonneg_right (ha.sum_le_tsum _ fun s _ => ha0 s) hsup_nonneg
  have hbdd_conv : BddAbove (Set.range fun t => ∑ s ∈ Finset.range (t + 1), a s * f (t - s)) :=
    ⟨(∑' s, a s) * ⨆ u, f u, Set.forall_mem_range.mpr hle⟩
  apply le_antisymm
  · exact ciSup_le hle
  · -- For every `S` and `U`, evaluating at `t = S + U` gives `(∑_{s ≤ S} a s) * f U`.
    have hpart : ∀ S : ℕ, (∑ s ∈ Finset.range (S + 1), a s) * (⨆ u, f u) ≤
        ⨆ t, ∑ s ∈ Finset.range (t + 1), a s * f (t - s) := by
      intro S
      have hSU : ∀ U : ℕ, (∑ s ∈ Finset.range (S + 1), a s) * f U ≤
          ⨆ t, ∑ s ∈ Finset.range (t + 1), a s * f (t - s) := by
        intro U
        have h1 : (∑ s ∈ Finset.range (S + 1), a s) * f U ≤
            ∑ s ∈ Finset.range (S + U + 1), a s * f (S + U - s) := by
          rw [Finset.sum_mul]
          calc
            ∑ s ∈ Finset.range (S + 1), a s * f U
                ≤ ∑ s ∈ Finset.range (S + 1), a s * f (S + U - s) := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hsS : s ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              exact mul_le_mul_of_nonneg_left (hf_mono (by omega)) (ha0 s)
            _ ≤ ∑ s ∈ Finset.range (S + U + 1), a s * f (S + U - s) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                fun s _ _ => mul_nonneg (ha0 s) (hf0 _)
        exact h1.trans (le_ciSup hbdd_conv (S + U))
      by_cases hsum0 : ∑ s ∈ Finset.range (S + 1), a s = 0
      · rw [hsum0, zero_mul]
        exact (by simpa [hsum0] using hSU 0)
      · have hpos : 0 < ∑ s ∈ Finset.range (S + 1), a s :=
          lt_of_le_of_ne (Finset.sum_nonneg fun s _ => ha0 s) (Ne.symm hsum0)
        rw [← le_div_iff₀' hpos]
        exact ciSup_le fun U => (le_div_iff₀' hpos).mpr (hSU U)
    have htend : Filter.Tendsto (fun S => (∑ s ∈ Finset.range (S + 1), a s) * ⨆ u, f u)
        Filter.atTop (nhds ((∑' s, a s) * ⨆ u, f u)) :=
      ((ha.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).mul_const _)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpart)

/-- Convolution `ENNReal.tsum` identity for nonnegative sequences. -/
theorem ennreal_tsum_convolution {a g : ℕ → ℝ} (ha0 : ∀ s, 0 ≤ a s) (hg0 : ∀ t, 0 ≤ g t) :
    (∑' t : ℕ, ENNReal.ofReal (∑ s ∈ Finset.range (t + 1), a s * g (t - s))) =
      (∑' s : ℕ, ENNReal.ofReal (a s)) * (∑' u : ℕ, ENNReal.ofReal (g u)) := by
  have hterm : ∀ t : ℕ,
      ENNReal.ofReal (∑ s ∈ Finset.range (t + 1), a s * g (t - s)) =
        ∑' s : ℕ, if s ≤ t then ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) else 0 := by
    intro t
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (ha0 s) (hg0 _))]
    rw [tsum_eq_sum (s := Finset.range (t + 1))]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp [hst, ENNReal.ofReal_mul (ha0 s)]
    · intro s hs
      have hgt : ¬ s ≤ t := by
        simp only [Finset.mem_range, not_lt] at hs; omega
      simp [hgt]
  simp_rw [hterm]
  rw [tsum_comm]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  -- Shift `t = s + u` in `∑' t, if s ≤ t then a s * g (t - s) else 0`.
  have hshift : (∑' t : ℕ, if s ≤ t then ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) else 0) =
      ∑' u : ℕ, ENNReal.ofReal (a s) * ENNReal.ofReal (g u) := by
    rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
    apply le_antisymm
    · refine iSup_le fun S => ?_
      have h1 : (∑ t ∈ S, if s ≤ t then ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) else 0) =
          ∑ t ∈ S.filter (fun t => s ≤ t), ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) :=
        (Finset.sum_filter _ _).symm
      rw [h1]
      have h2 : ∑ t ∈ S.filter (fun t => s ≤ t),
            ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) =
          ∑ u ∈ (S.filter (fun t => s ≤ t)).image (· - s),
            ENNReal.ofReal (a s) * ENNReal.ofReal (g u) := by
        symm
        refine Finset.sum_image fun x hx y hy hxy => ?_
        have hxs : s ≤ x := (Finset.mem_filter.mp hx).2
        have hys : s ≤ y := (Finset.mem_filter.mp hy).2
        omega
      rw [h2]
      exact le_iSup (fun U : Finset ℕ => ∑ u ∈ U, ENNReal.ofReal (a s) * ENNReal.ofReal (g u)) _
    · refine iSup_le fun U => ?_
      have h1 : ∑ u ∈ U, ENNReal.ofReal (a s) * ENNReal.ofReal (g u) =
          ∑ t ∈ U.image (· + s),
            if s ≤ t then ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) else 0 := by
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.add_right_cancel hxy)]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [Nat.le_add_left s u]
      rw [h1]
      exact le_iSup (fun S : Finset ℕ =>
        ∑ t ∈ S, if s ≤ t then ENNReal.ofReal (a s) * ENNReal.ofReal (g (t - s)) else 0) _
  exact hshift

end TwoWayQFA

/-! ### Deterministic two-way finite automata (`TwoWayDFA`) -/

/-- A deterministic two-way finite automaton (2DFA) over input alphabet `Γ`. -/
structure TwoWayDFA (Q Γ : Type*) : Type _ where
  /-- Deterministic transition function `(q, σ) ↦ (q', d_I)`. -/
  delta : Q → TapeSym Γ → Q × HeadDir
  /-- Initial state. -/
  q0 : Q
  /-- Accepting state. -/
  qAcc : Q
  /-- Rejecting state. -/
  qRej : Q
  /-- Accept and reject states are distinct. -/
  hAccNeRej : qAcc ≠ qRej

namespace TwoWayDFA

variable {Q Γ : Type*}

/-- Deterministic configuration step of a 2DFA (halting states are absorbing). -/
@[expose] def stepCfg [DecidableEq Q] (D : TwoWayDFA Q Γ) (w : List Γ)
    (c : TwoWayQFACfg Q w.length) : TwoWayQFACfg Q w.length :=
  if c.1 = D.qAcc ∨ c.1 = D.qRej then c
  else
    let res := D.delta c.1 (inputTapeAt w c.2)
    (res.1, res.2.moveFinClamp c.2)

/-- Configuration of `D` on input `w` after `t` steps. -/
@[expose] def cfgAt [DecidableEq Q] (D : TwoWayDFA Q Γ) (w : List Γ) : ℕ → TwoWayQFACfg Q w.length
  | 0 => (D.q0, ⟨0, by omega⟩)
  | t + 1 => D.stepCfg w (D.cfgAt w t)

theorem cfgAt_eq_of_halt [DecidableEq Q] (D : TwoWayDFA Q Γ) (w : List Γ) {t : ℕ}
    (h : (D.cfgAt w t).1 = D.qAcc ∨ (D.cfgAt w t).1 = D.qRej) :
    ∀ u, t ≤ u → D.cfgAt w u = D.cfgAt w t := by
  intro u hu
  induction u with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero hu
    subst ht0; rfl
  | succ u ih =>
    by_cases htu : t ≤ u
    · have heq := ih htu
      simp only [cfgAt, heq, stepCfg, h, ↓reduceIte]
    · have heq : u + 1 = t := by omega
      rw [heq]

/-- Embed a deterministic 2DFA into a 1-qubit 2QCFA using `idOp` at every step. -/
@[expose] def toTwoWayQFA (D : TwoWayDFA Q Γ) : TwoWayQFA Q Γ Unit 1 where
  hk := one_pos
  deltaQ _ _ := SelectiveQuantumOp.idOp ()
  deltaC q σ _ := D.delta q σ
  q0 := D.q0
  tau0 := ()
  qAcc := D.qAcc
  qRej := D.qRej
  hAccNeRej := D.hAccNeRej

theorem toTwoWayQFA_ensembleAt [Fintype Q] [DecidableEq Q] (D : TwoWayDFA Q Γ) (w : List Γ)
    (t : ℕ) (c : TwoWayQFACfg Q w.length) :
    D.toTwoWayQFA.ensembleAt w t c = if c = D.cfgAt w t then zeroDensity 1 else 0 := by
  induction t generalizing c with
  | zero =>
    rfl
  | succ t ih =>
    have hqAcc : D.toTwoWayQFA.qAcc = D.qAcc := rfl
    have hqRej : D.toTwoWayQFA.qRej = D.qRej := rfl
    rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp, hqAcc, hqRej]
    simp_rw [ih]
    by_cases hhalt : (D.cfgAt w t).1 = D.qAcc ∨ (D.cfgAt w t).1 = D.qRej
    · have hnext : D.cfgAt w (t + 1) = D.cfgAt w t := by
        simp [cfgAt, stepCfg, hhalt]
      rw [hnext]
      have hsum0 : (∑ x : TwoWayQFACfg Q w.length,
          if x.1 = D.qAcc ∨ x.1 = D.qRej then 0 else
            ∑ τ : Unit, if D.toTwoWayQFA.nextCfg w x τ = c then
              ∑ j : Fin (D.toTwoWayQFA.deltaQ x.1 (inputTapeAt w x.2)).numKraus,
                (D.toTwoWayQFA.deltaQ x.1 (inputTapeAt w x.2)).kraus τ j *
                  (if x = D.cfgAt w t then zeroDensity 1 else 0) *
                  ((D.toTwoWayQFA.deltaQ x.1 (inputTapeAt w x.2)).kraus τ j)ᴴ
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = D.cfgAt w t
        · subst hx; simp [hhalt]
        · split_ifs
          · rfl
          · simp
      rw [hsum0, add_zero]
      by_cases hc : c = D.cfgAt w t
      · subst hc; simp [hhalt]
      · simp [hc]
    · have h1 : (if c.1 = D.qAcc ∨ c.1 = D.qRej then
          if c = D.cfgAt w t then zeroDensity 1 else 0 else 0) = 0 := by
        by_cases hc : c = D.cfgAt w t
        · subst hc; simp [hhalt]
        · simp [hc]
      rw [h1, zero_add]
      rw [Finset.sum_eq_single (D.cfgAt w t)]
      · simp only [hhalt, ↓reduceIte, Finset.univ_unique, Finset.sum_singleton]
        have hnc : D.toTwoWayQFA.nextCfg w (D.cfgAt w t) () = D.cfgAt w (t + 1) := by
          simp [TwoWayQFA.nextCfg, toTwoWayQFA, cfgAt, stepCfg, hhalt]
        rw [hnc]
        by_cases hc : D.cfgAt w (t + 1) = c
        · subst hc
          simp only [↓reduceIte]
          change ∑ _j : Fin 1, (1 : Matrix _ _ ℂ) * zeroDensity 1 * (1 : Matrix _ _ ℂ)ᴴ =
            zeroDensity 1
          simp
        · simp [hc, Ne.symm hc]
      · intro x _ hx
        split_ifs
        · rfl
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h

theorem toTwoWayQFA_acceptProb_of_accept [Fintype Q] [DecidableEq Q] (D : TwoWayDFA Q Γ)
    (w : List Γ) {t₀ : ℕ} (hacc : (D.cfgAt w t₀).1 = D.qAcc) :
    D.toTwoWayQFA.acceptProb w = 1 ∧ D.toTwoWayQFA.expectedTime w ≤ ENNReal.ofReal t₀ := by
  have hacc_at : ∀ t, t₀ ≤ t → D.toTwoWayQFA.acceptProbAt w t = 1 := by
    intro t ht
    have hcfg := D.cfgAt_eq_of_halt w (Or.inl hacc) t ht
    unfold TwoWayQFA.acceptProbAt
    simp_rw [D.toTwoWayQFA_ensembleAt w t]
    rw [Finset.sum_eq_single (D.cfgAt w t₀)]
    · simp [hcfg, trace_zeroDensity]
    · intro c _ hc; simp [hcfg, hc]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (D.cfgAt w t₀), hacc⟩) h
  have hnh_zero : ∀ t, t₀ ≤ t → D.toTwoWayQFA.nonHaltProbAt w t = 0 := by
    intro t ht
    have h := D.toTwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
    rw [hacc_at t ht] at h
    have hr := D.toTwoWayQFA.rejectProbAt_nonneg w t
    have hn := D.toTwoWayQFA.nonHaltProbAt_nonneg w t
    linarith
  constructor
  · apply le_antisymm (D.toTwoWayQFA.acceptProb_le_one w)
    exact le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr (D.toTwoWayQFA.acceptProbAt_le_one w)⟩ t₀
      (le_of_eq (hacc_at t₀ le_rfl).symm)
  · unfold TwoWayQFA.expectedTime
    rw [tsum_eq_sum (s := Finset.range t₀)]
    · calc
        ∑ t ∈ Finset.range t₀, ENNReal.ofReal (D.toTwoWayQFA.nonHaltProbAt w t)
            ≤ ∑ _t ∈ Finset.range t₀, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hle : D.toTwoWayQFA.nonHaltProbAt w t ≤ 1 := by
            have h := D.toTwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
            have ha := D.toTwoWayQFA.acceptProbAt_nonneg w t
            have hr := D.toTwoWayQFA.rejectProbAt_nonneg w t
            linarith
          exact ENNReal.ofReal_le_one.mpr hle
        _ = ENNReal.ofReal t₀ := by
          simp [ENNReal.ofReal_natCast]
    · intro t ht
      have hge : t₀ ≤ t := not_lt.mp (by simpa [Finset.mem_range] using ht)
      simp [hnh_zero t hge]

theorem toTwoWayQFA_acceptProb_of_reject [Fintype Q] [DecidableEq Q] (D : TwoWayDFA Q Γ)
    (w : List Γ) {t₀ : ℕ} (hrej : (D.cfgAt w t₀).1 = D.qRej) :
    D.toTwoWayQFA.acceptProb w = 0 ∧ D.toTwoWayQFA.expectedTime w ≤ ENNReal.ofReal t₀ := by
  have hrej_at : ∀ t, t₀ ≤ t → D.toTwoWayQFA.rejectProbAt w t = 1 := by
    intro t ht
    have hcfg := D.cfgAt_eq_of_halt w (Or.inr hrej) t ht
    unfold TwoWayQFA.rejectProbAt
    simp_rw [D.toTwoWayQFA_ensembleAt w t]
    rw [Finset.sum_eq_single (D.cfgAt w t₀)]
    · simp [hcfg, trace_zeroDensity]
    · intro c _ hc; simp [hcfg, hc]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (D.cfgAt w t₀), hrej⟩) h
  have hacc_zero : ∀ t, D.toTwoWayQFA.acceptProbAt w t = 0 := by
    intro t
    have hle : D.toTwoWayQFA.acceptProbAt w t ≤ D.toTwoWayQFA.acceptProbAt w (max t t₀) :=
      D.toTwoWayQFA.acceptProbAt_mono w (le_max_left t t₀)
    have hsum := D.toTwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (max t t₀)
    rw [hrej_at (max t t₀) (le_max_right t t₀)] at hsum
    have ha1 := D.toTwoWayQFA.acceptProbAt_nonneg w t
    have ha2 := D.toTwoWayQFA.acceptProbAt_nonneg w (max t t₀)
    have hn := D.toTwoWayQFA.nonHaltProbAt_nonneg w (max t t₀)
    linarith
  have hnh_zero : ∀ t, t₀ ≤ t → D.toTwoWayQFA.nonHaltProbAt w t = 0 := by
    intro t ht
    have h := D.toTwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
    rw [hrej_at t ht] at h
    have ha := D.toTwoWayQFA.acceptProbAt_nonneg w t
    have hn := D.toTwoWayQFA.nonHaltProbAt_nonneg w t
    linarith
  constructor
  · unfold TwoWayQFA.acceptProb
    simp [hacc_zero]
  · unfold TwoWayQFA.expectedTime
    rw [tsum_eq_sum (s := Finset.range t₀)]
    · calc
        ∑ t ∈ Finset.range t₀, ENNReal.ofReal (D.toTwoWayQFA.nonHaltProbAt w t)
            ≤ ∑ _t ∈ Finset.range t₀, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hle : D.toTwoWayQFA.nonHaltProbAt w t ≤ 1 := by
            have h := D.toTwoWayQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
            have ha := D.toTwoWayQFA.acceptProbAt_nonneg w t
            have hr := D.toTwoWayQFA.rejectProbAt_nonneg w t
            linarith
          exact ENNReal.ofReal_le_one.mpr hle
        _ = ENNReal.ofReal t₀ := by simp [ENNReal.ofReal_natCast]
    · intro t ht
      have hge : t₀ ≤ t := not_lt.mp (by simpa [Finset.mem_range] using ht)
      simp [hnh_zero t hge]

end TwoWayDFA

end CslibFrontier.Computability
