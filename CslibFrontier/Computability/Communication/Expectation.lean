module

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Cslib.Foundations.Data.BitString
import Cslib.Probability.PMF
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Nat.Log

/-!
# Expectation Communication Complexity and Nonnegative Rank

Randomized private-coin communication protocols that compute a nonnegative real matrix in
expectation, and their exact characterization via matrix nonnegative rank.

In an expectation protocol for a nonnegative real matrix `S : Matrix X Y ℝ`, Alice and Bob hold
inputs `x : X` and `y : Y` along with independent finite private randomness, exchange bits via a
communication tree, and Bob outputs a nonnegative real number whose expectation equals `S x y`.
Every depth-`d` protocol induces a nonnegative factorization of `S` of inner dimension at most
`2 ^ d`, yielding the lower bound `⌈log₂ rk₊(S)⌉ ≤ ecc(S)`. Conversely, any rank-`r` nonnegative
factorization yields a one-way protocol sending `⌈log₂(r + 1)⌉` bits, giving
`ecc(S) ≤ ⌈log₂(r + 1)⌉`. A rank-`1` counterexample shows that the additive `+ 1` inside the
logarithm is tight.

## Main definitions

* `CslibFrontier.Computability.Communication.ExpectationProtocol`: randomized private-coin
  communication protocol with finite randomness spaces outputting real values.
* `CslibFrontier.Computability.Communication.ExpectationProtocol.eval`: realized output on fixed
  inputs and coins.
* `CslibFrontier.Computability.Communication.ExpectationProtocol.expectedOutput`: expected output
  averaged over Alice's and Bob's independent private coins.
* `CslibFrontier.Computability.Communication.ExpectationProtocol.Computes`: predicate that a
  protocol produces nonnegative outputs with expectation equal to a matrix `S`.
* `CslibFrontier.Computability.Communication.expectationCC`: minimum communication depth of an
  expectation protocol computing `S`.

## Main results

* `CslibFrontier.Computability.Communication.nonnegRank_le_two_pow_depth_of_expectationProtocol`:
  any expectation protocol of depth `d` computing `S` witnesses `S.nonnegRank ≤ 2 ^ d`.
* `CslibFrontier.Computability.Communication.clog_nonnegRank_le_expectationCC`:
  `⌈log₂ r⌉ ≤ expectationCC S` whenever `S.nonnegRank = r`.
* `CslibFrontier.Computability.Communication.expectationCC_le_clog_succ`:
  `expectationCC S ≤ ⌈log₂(r + 1)⌉` whenever `S` has a nonnegative factorization of rank `r` and
  the row index type is finite.
* `CslibFrontier.Computability.Communication.expectationCC_rank_one_gap`:
  sharp rank-`1` separation showing `⌈log₂ rk₊(S)⌉ = 0 < 1 ≤ expectationCC S`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.Communication Finset Matrix
open scoped BigOperators ENNReal

/-- A randomized private-coin communication protocol with finite randomness spaces `(ΩA, μA)` and
`(ΩB, μB)` returning real-valued outputs computed by Bob at each transcript leaf. -/
structure ExpectationProtocol (X Y : Type*) where
  /-- Alice's finite private randomness space. -/
  ΩA : Type
  /-- Bob's finite private randomness space. -/
  ΩB : Type
  /-- Finiteness of Alice's randomness space. -/
  [finA : Fintype ΩA]
  /-- Finiteness of Bob's randomness space. -/
  [finB : Fintype ΩB]
  /-- Alice's private randomness distribution. -/
  μA : PMF ΩA
  /-- Bob's private randomness distribution. -/
  μB : PMF ΩB
  /-- Underlying deterministic protocol tree whose leaves output a function of Bob's state. -/
  proto : Protocol (X × ΩA) (Y × ΩB) ((Y × ΩB) → ℝ)

attribute [instance] ExpectationProtocol.finA ExpectationProtocol.finB

/-- Realized output of an `ExpectationProtocol` on inputs `(x, y)` and coins `(rA, rB)`. -/
def ExpectationProtocol.eval {X Y : Type*} (P : ExpectationProtocol X Y)
    (x : X) (rA : P.ΩA) (y : Y) (rB : P.ΩB) : ℝ :=
  P.proto.run (x, rA) (y, rB) (y, rB)

/-- Expected output of an `ExpectationProtocol` on inputs `(x, y)`. -/
noncomputable def ExpectationProtocol.expectedOutput {X Y : Type*} (P : ExpectationProtocol X Y)
    (x : X) (y : Y) : ℝ :=
  ∑ rA : P.ΩA, ∑ rB : P.ΩB, (P.μA rA).toReal * (P.μB rB).toReal * P.eval x rA y rB

/-- Predicate asserting that `P` always outputs nonnegative reals and equals `S` in expectation. -/
def ExpectationProtocol.Computes {X Y : Type*} (P : ExpectationProtocol X Y)
    (S : Matrix X Y ℝ) : Prop :=
  (∀ x rA y rB, 0 ≤ P.eval x rA y rB) ∧ ∀ x y, P.expectedOutput x y = S x y

/-- Expectation communication complexity `ecc(S)`: minimum depth of a private-coin nonnegative
expectation protocol computing `S`. -/
noncomputable def expectationCC {X Y : Type*} (S : Matrix X Y ℝ) : ℕ∞ :=
  ⨅ c : {c : ℕ // ∃ P : ExpectationProtocol X Y, P.Computes S ∧ P.proto.depth ≤ c}, (c.1 : ℕ∞)

/-- One-way protocol of depth `k` in which Alice transmits `k` bits `msg x` and the leaf returns
`out (msg x)`. -/
private def aliceSendBits {X Y Z : Type*} :
    {k : ℕ} → (X → BitString k) → (BitString k → Z) → Protocol X Y Z
  | 0, _, out => Protocol.output (out Fin.elim0)
  | _ + 1, msg, out =>
    Protocol.alice (fun x => msg x 0)
      (aliceSendBits (fun x i => msg x i.succ) (fun bs => out (Fin.cons false bs)))
      (aliceSendBits (fun x i => msg x i.succ) (fun bs => out (Fin.cons true bs)))

private theorem depth_aliceSendBits {X Y Z : Type*} :
    {k : ℕ} → (msg : X → BitString k) → (out : BitString k → Z) →
      (aliceSendBits (Y := Y) msg out).depth = k
  | 0, _, _ => rfl
  | k + 1, msg, out => by
    simp only [aliceSendBits, Protocol.depth]
    rw [depth_aliceSendBits, depth_aliceSendBits, max_self]

private theorem run_aliceSendBits {X Y Z : Type*} :
    {k : ℕ} → (msg : X → BitString k) → (out : BitString k → Z) → (x : X) → (y : Y) →
      (aliceSendBits msg out).run x y = out (msg x)
  | 0, msg, out, x, _ => by
    simp only [aliceSendBits, Protocol.run]
    congr 1; funext i; exact Fin.elim0 i
  | k + 1, msg, out, x, y => by
    simp only [aliceSendBits, Protocol.run]
    cases h : msg x 0
    · rw [Bool.cond_false, run_aliceSendBits]
      congr 1; funext i; refine Fin.cases ?_ (fun _ => rfl) i; exact h.symm
    · rw [Bool.cond_true, run_aliceSendBits]
      congr 1; funext i; refine Fin.cases ?_ (fun _ => rfl) i; exact h.symm

private noncomputable def aliceSendFinite {X Y Z α : Type*} [Fintype α] [Nonempty α]
    (msg : X → α) (out : α → Z) : Protocol X Y Z :=
  let e : α ↪ BitString (Nat.clog 2 (Fintype.card α)) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (BitString.card ▸ Nat.le_pow_clog one_lt_two _))
  aliceSendBits (fun x => e (msg x)) (fun bs => out (Function.invFun e bs))

private theorem depth_aliceSendFinite {X Y Z α : Type*} [Fintype α] [Nonempty α]
    (msg : X → α) (out : α → Z) :
    (aliceSendFinite (Y := Y) msg out).depth = Nat.clog 2 (Fintype.card α) :=
  depth_aliceSendBits _ _

private theorem run_aliceSendFinite {X Y Z α : Type*} [Fintype α] [Nonempty α]
    (msg : X → α) (out : α → Z) (x : X) (y : Y) :
    (aliceSendFinite msg out).run x y = out (msg x) := by
  dsimp only [aliceSendFinite]
  rw [run_aliceSendBits]
  congr 1
  exact Function.leftInverse_invFun
    (Classical.choice (Function.Embedding.nonempty_of_card_le
      (BitString.card ▸ Nat.le_pow_clog one_lt_two _))).injective (msg x)

private theorem hasNonnegFactorization_of_expectationProtocol_aux {X Y ΩA ΩB : Type*}
    [Fintype ΩA] [Fintype ΩB] (μA : PMF ΩA) (μB : PMF ΩB)
    (p : Protocol (X × ΩA) (Y × ΩB) ((Y × ΩB) → ℝ)) :
    ∀ (fA : X × ΩA → Prop) [DecidablePred fA] (fB : Y × ΩB → Prop) [DecidablePred fB],
      (∀ x rA y rB, fA (x, rA) → fB (y, rB) → 0 ≤ p.run (x, rA) (y, rB) (y, rB)) →
      (Matrix.of fun x y => ∑ rA : ΩA, ∑ rB : ΩB,
        if fA (x, rA) ∧ fB (y, rB) then
          (μA rA).toReal * (μB rB).toReal * p.run (x, rA) (y, rB) (y, rB)
        else 0).HasNonnegFactorization (Fin (2 ^ p.depth)) := by
  induction p with
  | output g =>
    intro fA _ fB _ hnn
    refine ⟨Matrix.of fun x (_ : Fin (2 ^ (Protocol.output g).depth)) =>
        ∑ rA : ΩA, if fA (x, rA) then (μA rA).toReal else 0,
      Matrix.of fun (_ : Fin (2 ^ (Protocol.output g).depth)) y =>
        ∑ rB : ΩB, if fB (y, rB) then (μB rB).toReal * max 0 (g (y, rB)) else 0,
      fun x _ => sum_nonneg fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg],
      fun _ y => sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (le_max_left _ _)
        · exact le_rfl,
      ?_⟩
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Protocol.run]
    have hsum1 : ∀ f : Fin (2 ^ (Protocol.output (X := X × ΩA) (Y := Y × ΩB) g).depth) → ℝ,
        ∑ k, f k = f ⟨0, by simp [Protocol.depth]⟩ := fun f =>
      Finset.sum_eq_single ⟨0, by simp [Protocol.depth]⟩
        (fun b _ hb =>
          absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa [Protocol.depth] using b.isLt))) hb)
        (fun h => absurd (mem_univ _) h)
    rw [hsum1, sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun rA _ => sum_congr rfl fun rB _ => ?_
    by_cases hA : fA (x, rA)
    · by_cases hB : fB (y, rB)
      · have h0 : 0 ≤ g (y, rB) := hnn x rA y rB hA hB
        simp [hA, hB, max_eq_right h0, mul_assoc]
      · simp [hA, hB]
    · simp [hA]
  | alice h l r ihl ihr =>
    intro fA _ fB _ hnn
    have hnn_l : ∀ x rA y rB, (fA (x, rA) ∧ h (x, rA) = false) → fB (y, rB) →
        0 ≤ l.run (x, rA) (y, rB) (y, rB) := fun x rA y rB h1 h2 => by
      have := hnn x rA y rB h1.1 h2
      simpa [Protocol.run, h1.2] using this
    have hnn_r : ∀ x rA y rB, (fA (x, rA) ∧ h (x, rA) = true) → fB (y, rB) →
        0 ≤ r.run (x, rA) (y, rB) (y, rB) := fun x rA y rB h1 h2 => by
      have := hnn x rA y rB h1.1 h2
      simpa [Protocol.run, h1.2] using this
    obtain ⟨Tl, Ul, hTl, hUl, hMl⟩ := ihl (fun q => fA q ∧ h q = false) fB hnn_l
    obtain ⟨Tr, Ur, hTr, hUr, hMr⟩ := ihr (fun q => fA q ∧ h q = true) fB hnn_r
    have hdl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right zero_lt_two (le_max_left _ _)
    have hdr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right zero_lt_two (le_max_right _ _)
    have hsum_pow : 2 ^ l.depth + 2 ^ r.depth ≤ 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ]; omega
    let T : Matrix X (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) ℝ := Matrix.of fun x k =>
      match k with | Sum.inl i => Tl x i | Sum.inr j => Tr x j
    let U : Matrix (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) Y ℝ := Matrix.of fun k y =>
      match k with | Sum.inl i => Ul i y | Sum.inr j => Ur j y
    have hfac : (Matrix.of fun x y => ∑ rA : ΩA, ∑ rB : ΩB,
        if fA (x, rA) ∧ fB (y, rB) then
          (μA rA).toReal * (μB rB).toReal * (Protocol.alice h l r).run (x, rA) (y, rB) (y, rB)
        else 0).HasNonnegFactorization (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) := by
      refine ⟨T, U, fun x k => by cases k with | inl i => exact hTl x i | inr j => exact hTr x j,
        fun k y => by cases k with | inl i => exact hUl i y | inr j => exact hUr j y, ?_⟩
      ext x y
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hl_xy := congrFun (congrFun hMl x) y
      have hr_xy := congrFun (congrFun hMr x) y
      simp only [Matrix.mul_apply, Matrix.of_apply] at hl_xy hr_xy
      simp only [T, U, Matrix.of_apply]
      rw [hl_xy, hr_xy, ← sum_add_distrib]
      refine sum_congr rfl fun rA _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun rB _ => ?_
      dsimp [Protocol.run]
      by_cases hA : fA (x, rA) <;> by_cases hB : fB (y, rB) <;> cases h (x, rA) <;>
        simp [hA, hB]
    let emb : (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) ↪ Fin (2 ^ (Protocol.alice h l r).depth) :=
      ⟨fun s => match s with
          | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.le_add_right _ _) hsum_pow)⟩
          | Sum.inr j => ⟨2 ^ l.depth + j.val,
              lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hsum_pow⟩,
        by
          rintro (i₁ | j₁) (i₂ | j₂) heq
          · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj heq))
          · exfalso; have := Fin.mk.inj heq; have := i₁.isLt; omega
          · exfalso; have := Fin.mk.inj heq; have := i₂.isLt; omega
          · exact congrArg Sum.inr (Fin.ext (by have := Fin.mk.inj heq; omega))⟩
    exact hfac.of_embedding emb
  | bob h l r ihl ihr =>
    intro fA _ fB _ hnn
    have hnn_l : ∀ x rA y rB, fA (x, rA) → (fB (y, rB) ∧ h (y, rB) = false) →
        0 ≤ l.run (x, rA) (y, rB) (y, rB) := fun x rA y rB h1 h2 => by
      have := hnn x rA y rB h1 h2.1
      simpa [Protocol.run, h2.2] using this
    have hnn_r : ∀ x rA y rB, fA (x, rA) → (fB (y, rB) ∧ h (y, rB) = true) →
        0 ≤ r.run (x, rA) (y, rB) (y, rB) := fun x rA y rB h1 h2 => by
      have := hnn x rA y rB h1 h2.1
      simpa [Protocol.run, h2.2] using this
    obtain ⟨Tl, Ul, hTl, hUl, hMl⟩ := ihl fA (fun q => fB q ∧ h q = false) hnn_l
    obtain ⟨Tr, Ur, hTr, hUr, hMr⟩ := ihr fA (fun q => fB q ∧ h q = true) hnn_r
    have hdl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right zero_lt_two (le_max_left _ _)
    have hdr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right zero_lt_two (le_max_right _ _)
    have hsum_pow : 2 ^ l.depth + 2 ^ r.depth ≤ 2 ^ (max l.depth r.depth + 1) := by
      rw [pow_succ]; omega
    let T : Matrix X (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) ℝ := Matrix.of fun x k =>
      match k with | Sum.inl i => Tl x i | Sum.inr j => Tr x j
    let U : Matrix (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) Y ℝ := Matrix.of fun k y =>
      match k with | Sum.inl i => Ul i y | Sum.inr j => Ur j y
    have hfac : (Matrix.of fun x y => ∑ rA : ΩA, ∑ rB : ΩB,
        if fA (x, rA) ∧ fB (y, rB) then
          (μA rA).toReal * (μB rB).toReal * (Protocol.bob h l r).run (x, rA) (y, rB) (y, rB)
        else 0).HasNonnegFactorization (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) := by
      refine ⟨T, U, fun x k => by cases k with | inl i => exact hTl x i | inr j => exact hTr x j,
        fun k y => by cases k with | inl i => exact hUl i y | inr j => exact hUr j y, ?_⟩
      ext x y
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hl_xy := congrFun (congrFun hMl x) y
      have hr_xy := congrFun (congrFun hMr x) y
      simp only [Matrix.mul_apply, Matrix.of_apply] at hl_xy hr_xy
      simp only [T, U, Matrix.of_apply]
      rw [hl_xy, hr_xy, ← sum_add_distrib]
      refine sum_congr rfl fun rA _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun rB _ => ?_
      dsimp [Protocol.run]
      by_cases hA : fA (x, rA) <;> by_cases hB : fB (y, rB) <;> cases h (y, rB) <;>
        simp [hA, hB]
    let emb : (Fin (2 ^ l.depth) ⊕ Fin (2 ^ r.depth)) ↪ Fin (2 ^ (Protocol.bob h l r).depth) :=
      ⟨fun s => match s with
          | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.le_add_right _ _) hsum_pow)⟩
          | Sum.inr j => ⟨2 ^ l.depth + j.val,
              lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hsum_pow⟩,
        by
          rintro (i₁ | j₁) (i₂ | j₂) heq
          · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj heq))
          · exfalso; have := Fin.mk.inj heq; have := i₁.isLt; omega
          · exfalso; have := Fin.mk.inj heq; have := i₂.isLt; omega
          · exact congrArg Sum.inr (Fin.ext (by have := Fin.mk.inj heq; omega))⟩
    exact hfac.of_embedding emb

/-- Any expectation protocol computing `S` gives `S.nonnegRank ≤ 2 ^ P.proto.depth`. -/
theorem nonnegRank_le_two_pow_depth_of_expectationProtocol {X Y : Type*}
    {S : Matrix X Y ℝ} {P : ExpectationProtocol X Y} (hP : P.Computes S) :
    S.nonnegRank ≤ (2 ^ P.proto.depth : ℕ) := by
  have hfac := hasNonnegFactorization_of_expectationProtocol_aux P.μA P.μB P.proto
    (fun _ => True) (fun _ => True) (fun x rA y rB _ _ => hP.1 x rA y rB)
  have hSeq : (Matrix.of fun x y => ∑ rA : P.ΩA, ∑ rB : P.ΩB,
      if True ∧ True then
        (P.μA rA).toReal * (P.μB rB).toReal * P.proto.run (x, rA) (y, rB) (y, rB)
      else 0) = S := by
    ext x y
    simpa [ExpectationProtocol.expectedOutput, ExpectationProtocol.eval] using hP.2 x y
  rw [hSeq] at hfac
  simpa using hfac.nonnegRank_le

/-- Lower bound on expectation communication complexity: `⌈log₂ r⌉ ≤ expectationCC S` whenever
`S.nonnegRank = r`. -/
theorem clog_nonnegRank_le_expectationCC {X Y : Type*} {S : Matrix X Y ℝ} {r : ℕ}
    (hr : S.nonnegRank = r) :
    (Nat.clog 2 r : ℕ∞) ≤ expectationCC S := by
  rw [expectationCC, le_iInf_iff]
  rintro ⟨c, P, hP, hd⟩
  have hle : (r : ℕ∞) ≤ ((2 ^ c : ℕ) : ℕ∞) := by
    rw [← hr]
    exact (nonnegRank_le_two_pow_depth_of_expectationProtocol hP).trans
      (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hd)
  have hnat : r ≤ 2 ^ c := by exact_mod_cast hle
  exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr hnat

/-- Upper bound on expectation communication complexity: any rank-`r` nonnegative factorization of
`S : Matrix X Y ℝ` with finite row index type `X` yields a one-way expectation protocol of depth
`⌈log₂(r + 1)⌉`. -/
theorem expectationCC_le_clog_succ {X Y : Type*} [Finite X] {S : Matrix X Y ℝ} {r : ℕ}
    (hfac : S.HasNonnegFactorization (Fin r)) :
    expectationCC S ≤ (Nat.clog 2 (r + 1) : ℕ) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨T, U, hT, hU, hTU⟩ := hfac
  set Mrow : ℝ := (∑ x : X, ∑ k : Fin r, T x k) + 1
  have hMrow_pos : 0 < Mrow := by
    dsimp [Mrow]
    have hnn : 0 ≤ ∑ x : X, ∑ k : Fin r, T x k :=
      sum_nonneg fun (x : X) _ => sum_nonneg fun (k : Fin r) _ => hT x k
    linarith
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let p : Fin (Fintype.card X) → PMF (Option (Fin r)) := fun i =>
    ⟨fun o => match o with
        | some k => ENNReal.ofReal (T (eX.symm i) k / Mrow)
        | none => ENNReal.ofReal (1 - (∑ k : Fin r, T (eX.symm i) k) / Mrow), by
      have hle1 : (∑ k : Fin r, T (eX.symm i) k) / Mrow ≤ 1 := by
        rw [div_le_one hMrow_pos]
        have h1 : ∑ k : Fin r, T (eX.symm i) k ≤ ∑ x' : X, ∑ k : Fin r, T x' k :=
          single_le_sum (f := fun x' : X => ∑ k : Fin r, T x' k)
            (fun x' _ => sum_nonneg fun k _ => hT x' k) (mem_univ (eX.symm i))
        dsimp [Mrow]; linarith
      have hsum : ∑ o : Option (Fin r),
          (match o with
            | some k => ENNReal.ofReal (T (eX.symm i) k / Mrow)
            | none => ENNReal.ofReal (1 - (∑ k : Fin r, T (eX.symm i) k) / Mrow)) = 1 := by
        rw [Fintype.sum_option,
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hT _ k) hMrow_pos.le),
          ← ENNReal.ofReal_add (by linarith)
            (sum_nonneg fun k _ => div_nonneg (hT _ k) hMrow_pos.le),
          ← sum_div]
        simp
      exact hsum ▸ hasSum_fintype _⟩
  let ΩA : Type := Fin (Fintype.card X) → Option (Fin r)
  let μA : PMF ΩA := Cslib.Probability.PMF.pi p
  let μB : PMF Unit := PMF.pure ()
  let msg : (X × ΩA) → Option (Fin r) := fun q => q.2 (eX q.1)
  let proto : Protocol (X × ΩA) (Y × Unit) ((Y × Unit) → ℝ) :=
    aliceSendFinite msg fun o q => match o with
      | none => 0
      | some k => Mrow * U k q.1
  let P : ExpectationProtocol X Y :=
    { ΩA := ΩA
      ΩB := Unit
      μA := μA
      μB := μB
      proto := proto }
  have hP_comp : P.Computes S := by
    refine ⟨fun x rA y rB => ?_, fun x y => ?_⟩
    · simp only [ExpectationProtocol.eval, P, proto, run_aliceSendFinite, msg]
      cases rA (eX x) with
      | none => exact le_rfl
      | some k => exact mul_nonneg hMrow_pos.le (hU k y)
    · simp only [ExpectationProtocol.expectedOutput, ExpectationProtocol.eval, P, proto, μB,
        Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, mul_one,
        run_aliceSendFinite, msg]
      have hmarg : ∀ o : Option (Fin r),
          ∑ rA ∈ univ.filter (fun rA : ΩA => rA (eX x) = o), (μA rA).toReal =
            (p (eX x) o).toReal := by
        intro o
        have hmap : μA.map (fun rA : ΩA => rA (eX x)) = p (eX x) :=
          Cslib.Probability.PMF.pi_map_eval p (eX x)
        have h1 : (p (eX x) o).toReal = ((μA.map fun rA : ΩA => rA (eX x)) o).toReal := by rw [hmap]
        rw [h1, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun rA _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        rw [sum_filter]
        refine sum_congr rfl fun rA _ => ?_
        by_cases h : rA (eX x) = o
        · simp [h]
        · simp [h, Ne.symm h]
      have hpart : ∑ rA : ΩA, (μA rA).toReal *
            (match rA (eX x) with | none => 0 | some k => Mrow * U k y) =
          ∑ o : Option (Fin r),
            (∑ rA ∈ univ.filter (fun rA : ΩA => rA (eX x) = o), (μA rA).toReal) *
              (match o with | none => 0 | some k => Mrow * U k y) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun rA : ΩA => rA (eX x))
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun o _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun rA hrA => by rw [(mem_filter.mp hrA).2]
      rw [hpart]
      simp_rw [hmarg, Fintype.sum_option, mul_zero, zero_add]
      have hT_eq : ∀ k : Fin r, (p (eX x) (some k)).toReal * (Mrow * U k y) = T x k * U k y :=
        fun k => by
        change (ENNReal.ofReal (T (eX.symm (eX x)) k / Mrow)).toReal * (Mrow * U k y) =
          T x k * U k y
        rw [eX.symm_apply_apply, ENNReal.toReal_ofReal (div_nonneg (hT x k) hMrow_pos.le)]
        field_simp [hMrow_pos.ne']
      simp_rw [hT_eq]
      rw [← hTU, Matrix.mul_apply]
  have hP_depth : P.proto.depth = Nat.clog 2 (r + 1) := by
    dsimp [P, proto]
    rw [depth_aliceSendFinite, Fintype.card_option, Fintype.card_fin]
  refine iInf_le_of_le ⟨Nat.clog 2 (r + 1), P, hP_comp, hP_depth.le⟩ le_rfl

/-- Sharpness of the `+ 1` term in `expectationCC_le_clog_succ`: the rank-`1` nonnegative matrix
`![![1, 0], ![0, 0]]` has `nonnegRank = 1` and `⌈log₂ 1⌉ = 0`, yet requires at least `1` bit of
communication. -/
theorem expectationCC_rank_one_gap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    S.nonnegRank = 1 ∧ Nat.clog 2 1 = 0 ∧ (1 : ℕ∞) ≤ expectationCC S := by
  intro S
  have hfac : S.HasNonnegFactorization (Fin 1) := by
    refine ⟨Matrix.of fun i _ => if i = 0 then (1 : ℝ) else 0,
      Matrix.of fun _ j => if j = 0 then (1 : ℝ) else 0,
      fun i _ => by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun _ j => by simp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  have hne0 : S ≠ 0 := fun h => by
    have := congrFun (congrFun h 0) 0
    simp [S] at this
  have hrk : S.nonnegRank = 1 := by
    refine le_antisymm (by simpa using hfac.nonnegRank_le) ?_
    cases h : S.nonnegRank with
    | top => exact le_top
    | coe k =>
      have hk0 : k ≠ 0 := fun hk => hne0 (Matrix.nonnegRank_eq_zero_iff.mp (by rw [h, hk]; rfl))
      exact_mod_cast (by omega : 1 ≤ k)
  refine ⟨hrk, by decide, ?_⟩
  rw [expectationCC, le_iInf_iff]
  rintro ⟨c, P, hP, hd⟩
  by_contra hlt
  have hc0 : c = 0 := by
    have : (c : ℕ∞) < (1 : ℕ) := by simpa using not_le.mp hlt
    have : c < 1 := by exact_mod_cast this
    omega
  have hd0 : P.proto.depth = 0 := Nat.eq_zero_of_le_zero (hc0 ▸ hd)
  have hindep : ∀ x₁ x₂ rA y rB, P.eval x₁ rA y rB = P.eval x₂ rA y rB := by
    dsimp [ExpectationProtocol.eval]
    cases h : P.proto with
    | output f => intro _ _ _ _ _; rfl
    | alice _ _ _ => rw [h] at hd0; simp [Protocol.depth] at hd0
    | bob _ _ _ => rw [h] at hd0; simp [Protocol.depth] at hd0
  have heq : P.expectedOutput 0 0 = P.expectedOutput 1 0 := by
    dsimp [ExpectationProtocol.expectedOutput]
    refine sum_congr rfl fun rA _ => sum_congr rfl fun rB _ => ?_
    rw [hindep 0 1 rA 0 rB]
  have h00 := hP.2 0 0
  have h10 := hP.2 1 0
  simp [S] at h00 h10
  linarith

end CslibFrontier.Computability.Communication
