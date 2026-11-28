/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous arithmetic DAGs, frontier identities, and depth-6 circuits

This module develops characteristic-independent structural tools for homogeneous arithmetic
circuits over arbitrary commutative semirings:

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.DepthSixCircuit`: layered DAG-shared depth-6
  arithmetic circuits with product fan-in and syntactic homogeneity predicates.
* `CslibFrontier.Computability.Circuit.Arithmetic.HomGateKind` and
  `CslibFrontier.Computability.Circuit.Arithmetic.HomDag`: syntactically homogeneous arithmetic
  DAGs with fan-in-2 multiplication gates whose left child is always the heavier factor.
* `CslibFrontier.Computability.Circuit.Arithmetic.HomAtom` and
  `CslibFrontier.Computability.Circuit.Arithmetic.HomProdDecomp`: atomic sub-polynomials (gates
  and gate quotients) and homogeneous sum-of-products decompositions with bounded factor degree.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.HomDag.poly_eq_sum_frontier` and
  `CslibFrontier.Computability.Circuit.Arithmetic.HomDag.quotPoly_eq_sum_frontier`: heavy-child
  frontier decomposition identities expressing every gate and gate quotient as a sum over frontier
  multiplication gates.
* `CslibFrontier.Computability.Circuit.Arithmetic.HomDag.exists_homProdDecomp`: recursive
  degree-splitting decomposition of any gate or gate quotient of degree `D` into a sum of at most
  `(M + 1) ^ (3 * (D / s))` homogeneous products of at most `4 * (D / s) + 1` atomic factors of
  degree at most `2 * s`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset

/-! ### Layered homogeneous depth-6 circuit model -/

section DepthSixModel

/-- A layered (DAG-shared) depth-6 ($\Sigma\Pi\Sigma\Pi\Sigma\Pi$) arithmetic circuit over `K` in
variables `σ`. -/
structure DepthSixCircuit (K σ : Type*) where
  /-- Number of bottom product gates (layer 1). -/
  botProd : ℕ
  /-- Fan-in of each bottom product gate. -/
  botArity : Fin botProd → ℕ
  /-- Variable inputs of each bottom product gate. -/
  botVars : (a : Fin botProd) → Fin (botArity a) → σ
  /-- Scalar coefficient of each bottom product gate. -/
  botCoeff : Fin botProd → K
  /-- Number of bottom sum gates (layer 2). -/
  botSum : ℕ
  /-- Fan-in of each bottom sum gate. -/
  botSumArity : Fin botSum → ℕ
  /-- Inputs of each bottom sum gate from layer 1. -/
  botSumInputs : (b : Fin botSum) → Fin (botSumArity b) → Fin botProd
  /-- Wire coefficients into each bottom sum gate. -/
  botSumCoeff : (b : Fin botSum) → Fin (botSumArity b) → K
  /-- Number of middle product gates (layer 3). -/
  midProd : ℕ
  /-- Fan-in of each middle product gate. -/
  midArity : Fin midProd → ℕ
  /-- Inputs of each middle product gate from layer 2. -/
  midInputs : (c : Fin midProd) → Fin (midArity c) → Fin botSum
  /-- Number of middle sum gates (layer 4). -/
  midSum : ℕ
  /-- Fan-in of each middle sum gate. -/
  midSumArity : Fin midSum → ℕ
  /-- Inputs of each middle sum gate from layer 3. -/
  midSumInputs : (e : Fin midSum) → Fin (midSumArity e) → Fin midProd
  /-- Wire coefficients into each middle sum gate. -/
  midSumCoeff : (e : Fin midSum) → Fin (midSumArity e) → K
  /-- Number of upper product gates (layer 5). -/
  upperProd : ℕ
  /-- Fan-in of each upper product gate. -/
  upperArity : Fin upperProd → ℕ
  /-- Inputs of each upper product gate from layer 4. -/
  upperInputs : (f : Fin upperProd) → Fin (upperArity f) → Fin midSum
  /-- Output wire coefficients into the top sum gate (layer 6). -/
  outCoeff : Fin upperProd → K

namespace DepthSixCircuit

variable {K σ : Type*}

/-- Total gate count of a depth-6 circuit across all 6 layers. -/
@[expose] def size (c : DepthSixCircuit K σ) : ℕ :=
  c.botProd + c.botSum + c.midProd + c.midSum + c.upperProd + 1

/-- Polynomial computed by the `a`-th bottom product gate (layer 1). -/
@[expose] noncomputable def botProdPoly [CommSemiring K] (c : DepthSixCircuit K σ)
    (a : Fin c.botProd) : MvPolynomial σ K :=
  C (c.botCoeff a) * ∏ j : Fin (c.botArity a), X (c.botVars a j)

/-- Polynomial computed by the `b`-th bottom sum gate (layer 2). -/
@[expose] noncomputable def botSumPoly [CommSemiring K] (c : DepthSixCircuit K σ)
    (b : Fin c.botSum) : MvPolynomial σ K :=
  ∑ j : Fin (c.botSumArity b), C (c.botSumCoeff b j) * c.botProdPoly (c.botSumInputs b j)

/-- Polynomial computed by the `p`-th middle product gate (layer 3). -/
@[expose] noncomputable def midProdPoly [CommSemiring K] (c : DepthSixCircuit K σ)
    (p : Fin c.midProd) : MvPolynomial σ K :=
  ∏ j : Fin (c.midArity p), c.botSumPoly (c.midInputs p j)

/-- Polynomial computed by the `e`-th middle sum gate (layer 4). -/
@[expose] noncomputable def midSumPoly [CommSemiring K] (c : DepthSixCircuit K σ)
    (e : Fin c.midSum) : MvPolynomial σ K :=
  ∑ j : Fin (c.midSumArity e), C (c.midSumCoeff e j) * c.midProdPoly (c.midSumInputs e j)

/-- Polynomial computed by the `f`-th upper product gate (layer 5). -/
@[expose] noncomputable def upperProdPoly [CommSemiring K] (c : DepthSixCircuit K σ)
    (f : Fin c.upperProd) : MvPolynomial σ K :=
  ∏ j : Fin (c.upperArity f), c.midSumPoly (c.upperInputs f j)

/-- Output polynomial computed by the depth-6 circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] (c : DepthSixCircuit K σ) :
    MvPolynomial σ K :=
  ∑ f : Fin c.upperProd, C (c.outCoeff f) * c.upperProdPoly f

/-- Every product gate across layers 1, 3, and 5 has fan-in at most `M`. -/
@[expose] def HasProdFanInLe (c : DepthSixCircuit K σ) (M : ℕ) : Prop :=
  (∀ a : Fin c.botProd, c.botArity a ≤ M) ∧
  (∀ p : Fin c.midProd, c.midArity p ≤ M) ∧
  (∀ f : Fin c.upperProd, c.upperArity f ≤ M)

/-- Syntactic homogeneity of exact formal degree `D`. -/
@[expose] def IsHomogeneous [Zero K] (c : DepthSixCircuit K σ) (D : ℕ) : Prop :=
  ∃ (botDeg : Fin c.botSum → ℕ) (midDeg : Fin c.midSum → ℕ),
    (∀ b j, c.botSumCoeff b j ≠ 0 → c.botArity (c.botSumInputs b j) = botDeg b) ∧
    (∀ e j, c.midSumCoeff e j ≠ 0 →
      ∑ i : Fin (c.midArity (c.midSumInputs e j)),
        botDeg (c.midInputs (c.midSumInputs e j) i) = midDeg e) ∧
    (∀ f, c.outCoeff f ≠ 0 →
      ∑ i : Fin (c.upperArity f), midDeg (c.upperInputs f i) = D)

/-- Component-wise syntactic homogeneity of formal degree `≤ D`: every layer-2, layer-4, and
layer-5 gate is syntactically homogeneous of degree `≤ D`. -/
@[expose] def IsHomogeneousLe [Zero K] (c : DepthSixCircuit K σ) (D : ℕ) : Prop :=
  ∃ (botDeg : Fin c.botSum → ℕ) (midDeg : Fin c.midSum → ℕ),
    (∀ b j, c.botSumCoeff b j ≠ 0 → c.botArity (c.botSumInputs b j) = botDeg b) ∧
    (∀ e j, c.midSumCoeff e j ≠ 0 →
      ∑ i : Fin (c.midArity (c.midSumInputs e j)),
        botDeg (c.midInputs (c.midSumInputs e j) i) = midDeg e) ∧
    (∀ f, c.outCoeff f ≠ 0 →
      ∑ i : Fin (c.upperArity f), midDeg (c.upperInputs f i) ≤ D)

end DepthSixCircuit

end DepthSixModel

/-! ### Homogeneous fan-in-2-multiplication DAG and VSBR / Tavenas frontier identities -/

section HomDagSection

/-- Gate kind at node `u` of a homogeneous fan-in-2-multiplication arithmetic DAG of size `M`. -/
inductive HomGateKind (K σ : Type*) [Zero K] (M : ℕ) (u : Fin M) where
  | const (a : K)
  | var (x : σ)
  | sum (coeff : Fin M → K) (hlt : ∀ v, coeff v ≠ 0 → v.1 < u.1)
  | mul (left right : Fin M) (hl : left.1 < u.1) (hr : right.1 < u.1)

/-- A syntactically homogeneous arithmetic DAG with fan-in-2 multiplication gates whose left child
is always the heavier child (`1 ≤ deg right ≤ deg left` and `deg left + deg right = deg u`). -/
structure HomDag (K σ : Type*) [Zero K] where
  /-- Number of gates in the DAG. -/
  numGates : ℕ
  /-- Formal degree of each gate. -/
  deg : Fin numGates → ℕ
  /-- Gate operation at each node. -/
  kind : (u : Fin numGates) → HomGateKind K σ numGates u
  /-- Formal degree invariant matching the gate kind. -/
  deg_ok : ∀ u : Fin numGates, match kind u with
    | .const _ => deg u = 0
    | .var _ => deg u = 1
    | .sum coeff _ => ∀ v, coeff v ≠ 0 → deg v = deg u
    | .mul L R _ _ => 1 ≤ deg R ∧ deg R ≤ deg L ∧ deg L + deg R = deg u

namespace HomDag

variable {K σ : Type*} [CommSemiring K]

/-- Polynomial computed by gate `u` in a `HomDag`, defined by strong recursion on `u.1`. -/
noncomputable def poly (G : HomDag K σ) (u : Fin G.numGates) : MvPolynomial σ K :=
  match G.kind u with
  | .const a => C a
  | .var x => X x
  | .sum coeff _ =>
    ∑ v : Fin G.numGates, if h : v.1 < u.1 then C (coeff v) * G.poly v else 0
  | .mul L R _hl _hr => G.poly L * G.poly R
termination_by u.1
decreasing_by
  · exact h
  · exact _hl
  · exact _hr

theorem poly_const (G : HomDag K σ) {u : Fin G.numGates} {a : K} (h : G.kind u = .const a) :
    G.poly u = C a := by
  rw [poly]; simp [h]

theorem poly_var (G : HomDag K σ) {u : Fin G.numGates} {x : σ} (h : G.kind u = .var x) :
    G.poly u = X x := by
  rw [poly]; simp [h]

theorem poly_sum (G : HomDag K σ) {u : Fin G.numGates} {coeff : Fin G.numGates → K}
    {hlt : ∀ v, coeff v ≠ 0 → v.1 < u.1} (h : G.kind u = .sum coeff hlt) :
    G.poly u = ∑ v : Fin G.numGates, C (coeff v) * G.poly v := by
  rw [poly]
  simp only [h]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hc : coeff v = 0
  · simp [hc]
  · simp [hlt v hc]

theorem poly_mul (G : HomDag K σ) {u : Fin G.numGates} {L R : Fin G.numGates}
    {hl : L.1 < u.1} {hr : R.1 < u.1} (h : G.kind u = .mul L R hl hr) :
    G.poly u = G.poly L * G.poly R := by
  rw [poly]; simp [h]

/-- Every gate `u` of a `HomDag` computes a homogeneous polynomial of degree `G.deg u`. -/
theorem isHomogeneous_poly (G : HomDag K σ) (u : Fin G.numGates) :
    (G.poly u).IsHomogeneous (G.deg u) := by
  rcases u with ⟨idx, hidx⟩
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    let u : Fin G.numGates := ⟨idx, hidx⟩
    have hok := G.deg_ok u
    cases hk : G.kind u with
    | const a =>
      rw [G.poly_const hk]; rw [hk] at hok; rw [hok]
      exact MvPolynomial.isHomogeneous_C _ a
    | var x =>
      rw [G.poly_var hk]; rw [hk] at hok; rw [hok]
      exact MvPolynomial.isHomogeneous_X _ x
    | sum coeff hlt =>
      rw [G.poly_sum hk]; rw [hk] at hok
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ => ?_
      by_cases hc : coeff v = 0
      · simp [hc, MvPolynomial.isHomogeneous_zero]
      · have hdeg : G.deg v = G.deg u := hok v hc
        have hv : (G.poly v).IsHomogeneous (G.deg v) := ih v.1 (hlt v hc) v.2
        simpa [hdeg] using (MvPolynomial.isHomogeneous_C σ (coeff v)).mul hv
    | mul L R hl hr =>
      rw [G.poly_mul hk]; rw [hk] at hok
      have hL := ih L.1 hl L.2
      have hR := ih R.1 hr R.2
      rw [← hok.2.2]
      exact hL.mul hR

/-- Heavy-path gate quotient `[u : v]` (VSBR / Tavenas): follows only the heavy child `L` at
multiplication gates, and vanishes whenever `G.deg u < G.deg v`. -/
noncomputable def quotPoly (G : HomDag K σ) (u v : Fin G.numGates) : MvPolynomial σ K :=
  if u = v then 1
  else if G.deg u < G.deg v then 0
  else match G.kind u with
  | .const _ => 0
  | .var _ => 0
  | .sum coeff _ =>
    ∑ w : Fin G.numGates, if h : w.1 < u.1 then C (coeff w) * G.quotPoly w v else 0
  | .mul L R _hl _ =>
    if G.deg v ≤ G.deg L then G.quotPoly L v * G.poly R else 0
termination_by u.1
decreasing_by
  · exact h
  · exact _hl

theorem quotPoly_self (G : HomDag K σ) (u : Fin G.numGates) : G.quotPoly u u = 1 := by
  rw [quotPoly]; simp

theorem quotPoly_of_deg_lt (G : HomDag K σ) {u v : Fin G.numGates} (hlt : G.deg u < G.deg v) :
    G.quotPoly u v = 0 := by
  have hne : u ≠ v := fun heq => by subst heq; omega
  rw [quotPoly]; simp [hne, hlt]

theorem quotPoly_sum (G : HomDag K σ) {u v : Fin G.numGates}
    {coeff : Fin G.numGates → K} {hlt : ∀ w, coeff w ≠ 0 → w.1 < u.1}
    (h : G.kind u = .sum coeff hlt) (hne : u ≠ v) (hle : G.deg v ≤ G.deg u) :
    G.quotPoly u v = ∑ w : Fin G.numGates, C (coeff w) * G.quotPoly w v := by
  have hnotlt : ¬ G.deg u < G.deg v := by omega
  rw [quotPoly]
  simp only [hne, ↓reduceIte, hnotlt, h]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hc : coeff w = 0
  · simp [hc]
  · simp [hlt w hc]

theorem quotPoly_mul (G : HomDag K σ) {u v L R : Fin G.numGates}
    {hl : L.1 < u.1} {hr : R.1 < u.1}
    (h : G.kind u = .mul L R hl hr) (hne : u ≠ v) :
    G.quotPoly u v = if G.deg v ≤ G.deg L then G.quotPoly L v * G.poly R else 0 := by
  have hok := G.deg_ok u
  rw [h] at hok
  by_cases hlt : G.deg u < G.deg v
  · rw [G.quotPoly_of_deg_lt hlt]
    have hnot : ¬ G.deg v ≤ G.deg L := by omega
    simp [hnot]
  · rw [quotPoly]
    simp only [hne, ↓reduceIte, hlt, h]

/-- `G.quotPoly u v` is homogeneous of degree `G.deg u - G.deg v`. -/
theorem isHomogeneous_quotPoly (G : HomDag K σ) (u v : Fin G.numGates) :
    (G.quotPoly u v).IsHomogeneous (G.deg u - G.deg v) := by
  rcases u with ⟨idx, hidx⟩
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    set u : Fin G.numGates := ⟨idx, hidx⟩
    by_cases huv : u = v
    · subst huv
      rw [G.quotPoly_self, Nat.sub_self]
      simpa using MvPolynomial.isHomogeneous_C σ (1 : K)
    · by_cases hlt : G.deg u < G.deg v
      · rw [G.quotPoly_of_deg_lt hlt]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · have hle : G.deg v ≤ G.deg u := by omega
        have hok := G.deg_ok u
        cases hk : G.kind u with
        | const _ =>
          rw [quotPoly]; simp [huv, hlt, hk, MvPolynomial.isHomogeneous_zero]
        | var _ =>
          rw [quotPoly]; simp [huv, hlt, hk, MvPolynomial.isHomogeneous_zero]
        | sum coeff hlt' =>
          rw [G.quotPoly_sum hk huv hle]
          rw [hk] at hok
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ => ?_
          by_cases hc : coeff w = 0
          · simp [hc, MvPolynomial.isHomogeneous_zero]
          · have hdw : G.deg w = G.deg u := hok w hc
            have hw := ih w.1 (hlt' w hc) w.2
            simpa [hdw] using (MvPolynomial.isHomogeneous_C σ (coeff w)).mul hw
        | mul L R hl hr =>
          rw [G.quotPoly_mul hk huv]
          rw [hk] at hok
          split_ifs with hvL
          · have hL := ih L.1 hl L.2
            have hR := G.isHomogeneous_poly R
            have hdeg : (G.deg L - G.deg v) + G.deg R = G.deg u - G.deg v := by omega
            rw [← hdeg]
            exact hL.mul hR
          · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Heavy-child frontier `F(m)`: multiplication gates `w` with `deg w > m` and `deg L_w ≤ m`. -/
def isFrontier (G : HomDag K σ) (m : ℕ) (w : Fin G.numGates) : Prop :=
  match G.kind w with
  | .mul L _ _ _ => m < G.deg w ∧ G.deg L ≤ m
  | _ => False

/-- Every frontier gate `w ∈ F(m)` satisfies `m < deg w ≤ 2 * m` and `2 ≤ deg w`. -/
theorem deg_bounds_of_isFrontier (G : HomDag K σ) {m : ℕ} {w : Fin G.numGates}
    (hw : G.isFrontier m w) : m < G.deg w ∧ G.deg w ≤ 2 * m ∧ 2 ≤ G.deg w := by
  have hok := G.deg_ok w
  unfold isFrontier at hw
  cases hk : G.kind w with
  | mul L R hl hr =>
    rw [hk] at hok hw
    omega
  | _ => rw [hk] at hw; exact False.elim hw

/-- **VSBR / Tavenas Frontier Identity I**: for any `m ≥ 1` and gate `u` with `deg u > m`,
`poly u = ∑_{w ∈ F(m), deg w ≤ deg u} quotPoly u w * poly w`. -/
theorem poly_eq_sum_frontier (G : HomDag K σ) (m : ℕ) [DecidablePred (G.isFrontier m)]
    (hm : 1 ≤ m) (u : Fin G.numGates) (hu : m < G.deg u) :
    G.poly u = ∑ w ∈ Finset.univ.filter (fun w => G.isFrontier m w ∧ G.deg w ≤ G.deg u),
      G.quotPoly u w * G.poly w := by
  have hfull : G.poly u = ∑ w ∈ Finset.univ.filter (G.isFrontier m),
      G.quotPoly u w * G.poly w := by
    rcases u with ⟨idx, hidx⟩
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      set u : Fin G.numGates := ⟨idx, hidx⟩
      have hok := G.deg_ok u
      cases hk : G.kind u with
      | const _ => rw [hk] at hok; omega
      | var _ => rw [hk] at hok; omega
      | sum coeff hlt =>
        rw [G.poly_sum hk]
        rw [hk] at hok
        have hstep : ∀ v : Fin G.numGates, C (coeff v) * G.poly v =
            ∑ w ∈ Finset.univ.filter (G.isFrontier m),
              C (coeff v) * (G.quotPoly v w * G.poly w) := by
          intro v
          by_cases hc : coeff v = 0
          · simp [hc]
          · have hdv : G.deg v = G.deg u := hok v hc
            rw [ih v.1 (hlt v hc) v.2 (by simpa using (show m < G.deg v by omega)),
              Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : u ≠ w := by
          intro heq; subst heq
          have hfw := (Finset.mem_filter.mp hw).2
          unfold isFrontier at hfw; simp [hk] at hfw
        by_cases hle : G.deg w ≤ G.deg u
        · rw [G.quotPoly_sum hk hne hle, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
        · have hltw : G.deg u < G.deg w := by omega
          rw [G.quotPoly_of_deg_lt hltw, zero_mul]
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hc : coeff v = 0
          · simp [hc]
          · have hdv : G.deg v = G.deg u := hok v hc
            rw [G.quotPoly_of_deg_lt (by omega : G.deg v < G.deg w), zero_mul, mul_zero]
      | mul L R hl hr =>
        rw [hk] at hok
        by_cases hLm : G.deg L ≤ m
        · have huF : G.isFrontier m u := by unfold isFrontier; rw [hk]; exact ⟨hu, hLm⟩
          rw [Finset.sum_eq_single u]
          · rw [G.quotPoly_self, one_mul]
          · intro w hw hwu
            have hwm := (G.deg_bounds_of_isFrontier (Finset.mem_filter.mp hw).2).1
            rw [G.quotPoly_mul hk hwu.symm]
            have hnot : ¬ G.deg w ≤ G.deg L := by omega
            simp [hnot]
          · intro hu_not
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huF⟩) hu_not
        · have hLm' : m < G.deg L := by omega
          have huNotF : ¬ G.isFrontier m u := by
            unfold isFrontier; rw [hk]; intro h; omega
          rw [G.poly_mul hk, ih L.1 hl L.2 hLm', Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwu : u ≠ w := fun heq => huNotF (heq ▸ (Finset.mem_filter.mp hw).2)
          rw [G.quotPoly_mul hk hwu]
          by_cases hwL : G.deg w ≤ G.deg L
          · simp only [hwL, ↓reduceIte]; ring
          · simp only [hwL, ↓reduceIte, zero_mul]
            rw [G.quotPoly_of_deg_lt (by omega : G.deg L < G.deg w), zero_mul, zero_mul]
  rw [hfull]
  symm
  refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
  · have hfw : G.isFrontier m w := (Finset.mem_filter.mp hw).2
    have hltw : G.deg u < G.deg w := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw, by omega⟩)
    rw [G.quotPoly_of_deg_lt hltw, zero_mul]

/-- **VSBR / Tavenas Frontier Identity II**: for any `m` and gates `u, v` with `deg v ≤ m < deg u`,
`quotPoly u v = ∑_{w ∈ F(m), deg w ≤ deg u} quotPoly u w * quotPoly w v`. -/
theorem quotPoly_eq_sum_frontier (G : HomDag K σ) (m : ℕ) [DecidablePred (G.isFrontier m)]
    (u v : Fin G.numGates) (hv : G.deg v ≤ m) (hu : m < G.deg u) :
    G.quotPoly u v =
      ∑ w ∈ Finset.univ.filter (fun w => G.isFrontier m w ∧ G.deg w ≤ G.deg u),
        G.quotPoly u w * G.quotPoly w v := by
  have hfull : G.quotPoly u v = ∑ w ∈ Finset.univ.filter (G.isFrontier m),
      G.quotPoly u w * G.quotPoly w v := by
    rcases u with ⟨idx, hidx⟩
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      set u : Fin G.numGates := ⟨idx, hidx⟩
      have huv : u ≠ v := fun heq => by rw [heq] at hu; omega
      have hok := G.deg_ok u
      cases hk : G.kind u with
      | const _ => rw [hk] at hok; omega
      | var _ =>
        rw [hk] at hok
        have hlt : ¬ G.deg u < G.deg v := by omega
        rw [quotPoly]
        simp only [huv, ↓reduceIte, hlt, hk]
        symm
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwm := (G.deg_bounds_of_isFrontier (Finset.mem_filter.mp hw).2).2.2
        rw [G.quotPoly_of_deg_lt (by omega : G.deg u < G.deg w), zero_mul]
      | sum coeff hlt =>
        rw [G.quotPoly_sum hk huv (by omega)]
        rw [hk] at hok
        have hstep : ∀ z : Fin G.numGates, C (coeff z) * G.quotPoly z v =
            ∑ w ∈ Finset.univ.filter (G.isFrontier m),
              C (coeff z) * (G.quotPoly z w * G.quotPoly w v) := by
          intro z
          by_cases hc : coeff z = 0
          · simp [hc]
          · have hdz : G.deg z = G.deg u := hok z hc
            rw [ih z.1 (hlt z hc) z.2 (by simpa using (show m < G.deg z by omega)),
              Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : u ≠ w := by
          intro heq; subst heq
          have hfw := (Finset.mem_filter.mp hw).2
          unfold isFrontier at hfw; simp [hk] at hfw
        by_cases hle : G.deg w ≤ G.deg u
        · rw [G.quotPoly_sum hk hne hle, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => by ring
        · have hltw : G.deg u < G.deg w := by omega
          rw [G.quotPoly_of_deg_lt hltw, zero_mul]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hc : coeff z = 0
          · simp [hc]
          · have hdz : G.deg z = G.deg u := hok z hc
            rw [G.quotPoly_of_deg_lt (by omega : G.deg z < G.deg w), zero_mul, mul_zero]
      | mul L R hl hr =>
        rw [hk] at hok
        by_cases hLm : G.deg L ≤ m
        · have huF : G.isFrontier m u := by unfold isFrontier; rw [hk]; exact ⟨hu, hLm⟩
          rw [Finset.sum_eq_single u]
          · rw [G.quotPoly_self, one_mul]
          · intro w hw hwu
            have hwm := (G.deg_bounds_of_isFrontier (Finset.mem_filter.mp hw).2).1
            rw [G.quotPoly_mul hk hwu.symm]
            have hnot : ¬ G.deg w ≤ G.deg L := by omega
            simp [hnot]
          · intro hu_not
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huF⟩) hu_not
        · have hLm' : m < G.deg L := by omega
          have huNotF : ¬ G.isFrontier m u := by
            unfold isFrontier; rw [hk]; intro h; omega
          rw [G.quotPoly_mul hk huv]
          have hvL : G.deg v ≤ G.deg L := by omega
          simp only [hvL, ↓reduceIte]
          rw [ih L.1 hl L.2 hLm', Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwu : u ≠ w := fun heq => huNotF (heq ▸ (Finset.mem_filter.mp hw).2)
          rw [G.quotPoly_mul hk hwu]
          by_cases hwL : G.deg w ≤ G.deg L
          · simp only [hwL, ↓reduceIte]; ring
          · simp only [hwL, ↓reduceIte, zero_mul]
            rw [G.quotPoly_of_deg_lt (by omega : G.deg L < G.deg w), zero_mul, zero_mul]
  rw [hfull]
  symm
  refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
  · have hfw : G.isFrontier m w := (Finset.mem_filter.mp hw).2
    have hltw : G.deg u < G.deg w := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw, by omega⟩)
    rw [G.quotPoly_of_deg_lt hltw, zero_mul]

end HomDag

end HomDagSection

/-! ### Recursive Tavenas degree-splitting decomposition -/

section TavenasSplitting

variable {K σ : Type*} [CommSemiring K]

/-- Atomic sub-polynomial of a `HomDag`: either a gate `G.poly u` or a gate quotient
`G.quotPoly u v`. -/
inductive HomAtom (G : HomDag K σ) where
  | gate (u : Fin G.numGates)
  | quot (u v : Fin G.numGates)

/-- Formal degree of a `HomAtom`. -/
@[expose] def HomAtom.deg {G : HomDag K σ} : HomAtom G → ℕ
  | .gate u => G.deg u
  | .quot u v => G.deg u - G.deg v

/-- Polynomial computed by a `HomAtom`. -/
@[expose] noncomputable def HomAtom.poly {G : HomDag K σ} : HomAtom G → MvPolynomial σ K
  | .gate u => G.poly u
  | .quot u v => G.quotPoly u v

theorem HomAtom.isHomogeneous_poly {G : HomDag K σ} (a : HomAtom G) :
    a.poly.IsHomogeneous a.deg := by
  cases a with
  | gate u => exact G.isHomogeneous_poly u
  | quot u v => exact G.isHomogeneous_quotPoly u v

/-- Explicit equivalence between `HomAtom G` and
`Fin G.numGates ⊕ (Fin G.numGates × Fin G.numGates)`. -/
def HomAtom.equivSum (G : HomDag K σ) :
    HomAtom G ≃ Fin G.numGates ⊕ (Fin G.numGates × Fin G.numGates) where
  toFun
    | .gate u => Sum.inl u
    | .quot u v => Sum.inr (u, v)
  invFun
    | Sum.inl u => .gate u
    | Sum.inr (u, v) => .quot u v
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with u | ⟨u, v⟩ <;> rfl

/-- `Fintype` instance on `HomAtom G`. -/
@[expose, instance_reducible]
def HomAtom.instFintype (G : HomDag K σ) : Fintype (HomAtom G) :=
  Fintype.ofEquiv _ (HomAtom.equivSum G).symm

theorem HomAtom.card_le (G : HomDag K σ) :
    @Fintype.card (HomAtom G) (HomAtom.instFintype G) ≤ (G.numGates + 1) ^ 2 := by
  rw [HomAtom.instFintype, Fintype.ofEquiv_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  nlinarith

/-- A homogeneous sum-of-products decomposition of a polynomial into `HomAtom G` factors of
bounded degree `≤ maxDeg`, with bounded number of terms and factors per term. -/
structure HomProdDecomp (G : HomDag K σ) (D maxDeg : ℕ) where
  /-- Number of product terms in the sum. -/
  numTerms : ℕ
  /-- Number of factors in each product term. -/
  arity : Fin numTerms → ℕ
  /-- Atomic factors of each product term. -/
  factors : (i : Fin numTerms) → Fin (arity i) → HomAtom G
  /-- Every atomic factor has degree `≤ maxDeg`. -/
  deg_le : ∀ i j, (factors i j).deg ≤ maxDeg
  /-- Each product term has exact formal degree `D`. -/
  deg_sum : ∀ i, ∑ j : Fin (arity i), (factors i j).deg = D

/-- Polynomial represented by a `HomProdDecomp`. -/
@[expose] noncomputable def HomProdDecomp.polynomial {G : HomDag K σ} {D maxDeg : ℕ}
    (d : HomProdDecomp G D maxDeg) : MvPolynomial σ K :=
  ∑ i : Fin d.numTerms, ∏ j : Fin (d.arity i), (d.factors i j).poly

/-- Empty (zero) product decomposition. -/
@[expose] def HomProdDecomp.zero {G : HomDag K σ} (D maxDeg : ℕ) : HomProdDecomp G D maxDeg where
  numTerms := 0
  arity := Fin.elim0
  factors i := Fin.elim0 i
  deg_le i := Fin.elim0 i
  deg_sum i := Fin.elim0 i

theorem HomProdDecomp.polynomial_zero {G : HomDag K σ} (D maxDeg : ℕ) :
    (HomProdDecomp.zero (G := G) D maxDeg).polynomial = 0 := by
  unfold HomProdDecomp.polynomial HomProdDecomp.zero
  simp

private def HomProdDecomp.single {G : HomDag K σ} {maxDeg : ℕ} (a : HomAtom G)
    (ha : a.deg ≤ maxDeg) : HomProdDecomp G a.deg maxDeg where
  numTerms := 1
  arity _ := 1
  factors _ _ := a
  deg_le _ _ := ha
  deg_sum _ := by simp

private theorem HomProdDecomp.polynomial_single {G : HomDag K σ} {maxDeg : ℕ} (a : HomAtom G)
    (ha : a.deg ≤ maxDeg) : (HomProdDecomp.single a ha).polynomial = a.poly := by
  unfold HomProdDecomp.polynomial HomProdDecomp.single
  simp

private def HomProdDecomp.mul {G : HomDag K σ} {D₁ D₂ maxDeg : ℕ}
    (d₁ : HomProdDecomp G D₁ maxDeg) (d₂ : HomProdDecomp G D₂ maxDeg) :
    HomProdDecomp G (D₁ + D₂) maxDeg where
  numTerms := d₁.numTerms * d₂.numTerms
  arity idx :=
    let p := finProdFinEquiv.symm idx
    d₁.arity p.1 + d₂.arity p.2
  factors idx j :=
    let p := finProdFinEquiv.symm idx
    Fin.addCases (d₁.factors p.1) (d₂.factors p.2) j
  deg_le idx j := by
    dsimp only
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simpa using d₁.deg_le _ j₁
    · simpa using d₂.deg_le _ j₂
  deg_sum idx := by
    dsimp only
    rw [Fin.sum_univ_add]
    simp [d₁.deg_sum, d₂.deg_sum]

private theorem HomProdDecomp.mul_arity_le {G : HomDag K σ} {D₁ D₂ maxDeg F₁ F₂ : ℕ}
    {d₁ : HomProdDecomp G D₁ maxDeg} {d₂ : HomProdDecomp G D₂ maxDeg}
    (h₁ : ∀ i, d₁.arity i ≤ F₁) (h₂ : ∀ i, d₂.arity i ≤ F₂) (i : Fin (d₁.mul d₂).numTerms) :
    (d₁.mul d₂).arity i ≤ F₁ + F₂ :=
  Nat.add_le_add (h₁ _) (h₂ _)

private theorem HomProdDecomp.polynomial_mul {G : HomDag K σ} {D₁ D₂ maxDeg : ℕ}
    (d₁ : HomProdDecomp G D₁ maxDeg) (d₂ : HomProdDecomp G D₂ maxDeg) :
    (d₁.mul d₂).polynomial = d₁.polynomial * d₂.polynomial := by
  rw [HomProdDecomp.polynomial, HomProdDecomp.polynomial, HomProdDecomp.polynomial,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun p _ => finProdFinEquiv p) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => finProdFinEquiv.injective h)
    (fun i _ => ⟨finProdFinEquiv.symm i, Finset.mem_univ _, finProdFinEquiv.apply_symm_apply i⟩)
    (fun p _ => ?_)
  dsimp only [HomProdDecomp.mul]
  have hterm : ∀ q : Fin d₁.numTerms × Fin d₂.numTerms, q = p →
      (∏ j : Fin (d₁.arity p.1), (d₁.factors p.1 j).poly) *
          (∏ j : Fin (d₂.arity p.2), (d₂.factors p.2 j).poly) =
        ∏ j : Fin (d₁.arity q.1 + d₂.arity q.2),
          (Fin.addCases (motive := fun _ => HomAtom G)
            (d₁.factors q.1) (d₂.factors q.2) j).poly := by
    rintro _ rfl
    rw [Fin.prod_univ_add]
    simp
  exact hterm (finProdFinEquiv.symm (finProdFinEquiv p)) (finProdFinEquiv.symm_apply_apply p)

private noncomputable def HomProdDecomp.finsetSum {G : HomDag K σ} {ι : Type*} {D maxDeg : ℕ}
    (S : Finset ι) (f : ι → HomProdDecomp G D maxDeg) :
    HomProdDecomp G D maxDeg := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let total : ℕ := ∑ k : Fin S.card, (f (e k).1).numTerms
  let sigmaEquiv : (Σ k : Fin S.card, Fin (f (e k).1).numTerms) ≃ Fin total :=
    finSigmaFinEquiv
  exact
    { numTerms := total
      arity := fun idx =>
        let p := sigmaEquiv.symm idx
        (f (e p.1).1).arity p.2
      factors := fun idx j =>
        let p := sigmaEquiv.symm idx
        (f (e p.1).1).factors p.2 j
      deg_le := fun idx j => (f (e (sigmaEquiv.symm idx).1).1).deg_le _ j
      deg_sum := fun idx => (f (e (sigmaEquiv.symm idx).1).1).deg_sum _ }

private theorem HomProdDecomp.finsetSum_numTerms_le {G : HomDag K σ} {ι : Type*} {D maxDeg T : ℕ}
    (S : Finset ι) (f : ι → HomProdDecomp G D maxDeg) (hT : ∀ x ∈ S, (f x).numTerms ≤ T) :
    (HomProdDecomp.finsetSum S f).numTerms ≤ S.card * T := by
  classical
  dsimp only [HomProdDecomp.finsetSum]
  calc ∑ k : Fin S.card, (f ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1).numTerms
      ≤ ∑ _k : Fin S.card, T := Finset.sum_le_sum fun k _ => hT _
        ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).2
    _ = S.card * T := by simp

private theorem HomProdDecomp.finsetSum_arity_le {G : HomDag K σ} {ι : Type*} {D maxDeg F : ℕ}
    (S : Finset ι) (f : ι → HomProdDecomp G D maxDeg)
    (hF : ∀ x ∈ S, ∀ i, (f x).arity i ≤ F) (idx : Fin (HomProdDecomp.finsetSum S f).numTerms) :
    (HomProdDecomp.finsetSum S f).arity idx ≤ F := by
  classical
  dsimp only [HomProdDecomp.finsetSum]
  exact hF _ ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm _).2 _

private theorem HomProdDecomp.polynomial_finsetSum {G : HomDag K σ} {ι : Type*} {D maxDeg : ℕ}
    (S : Finset ι) (f : ι → HomProdDecomp G D maxDeg) :
    (HomProdDecomp.finsetSum S f).polynomial = ∑ x ∈ S, (f x).polynomial := by
  classical
  rw [HomProdDecomp.polynomial]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σEquiv : Fin (HomProdDecomp.finsetSum S f).numTerms ≃
      (Σ k : Fin S.card, Fin (f (e k).1).numTerms) := finSigmaFinEquiv.symm
  rw [Fintype.sum_equiv σEquiv _ (fun p =>
      ∏ j : Fin ((f (e p.1).1).arity p.2), ((f (e p.1).1).factors p.2 j).poly)
    (fun idx => by dsimp only [HomProdDecomp.finsetSum, σEquiv, e]; rfl)]
  rw [Fintype.sum_sigma]
  change ∑ k : Fin S.card, (f (e k).1).polynomial = ∑ x ∈ S, (f x).polynomial
  rw [← Finset.sum_attach S fun x => (f x).polynomial]
  exact Fintype.sum_equiv e _ _ fun k => rfl

private def HomProdDecomp.castDeg {G : HomDag K σ} {D₁ D₂ maxDeg : ℕ} (h : D₁ = D₂)
    (d : HomProdDecomp G D₁ maxDeg) : HomProdDecomp G D₂ maxDeg where
  numTerms := d.numTerms
  arity := d.arity
  factors := d.factors
  deg_le := d.deg_le
  deg_sum i := (d.deg_sum i).trans h

private theorem HomProdDecomp.polynomial_castDeg {G : HomDag K σ} {D₁ D₂ maxDeg : ℕ} (h : D₁ = D₂)
    (d : HomProdDecomp G D₁ maxDeg) : (d.castDeg h).polynomial = d.polynomial := rfl

/-- **Two-tier Tavenas recursive degree splitting**: for any `HomDag G` (`M = G.numGates`), scale
`s ≥ 1`, and degree `D`:
1. Every gate `u` of degree `D` decomposes into a homogeneous sum of at most
   `(M + 1) ^ (if D ≤ 2 * s then 0 else 3 * (D / s) - 1)` products of at most
   `if D ≤ 2 * s then 1 else 4 * (D / s) - 1` atoms of degree `≤ 2 * s`.
2. Every gate quotient `quotPoly u v` (`deg v ≤ deg u`, `deg u - deg v = D`) decomposes into a
   homogeneous sum of at most `(M + 1) ^ (if D ≤ 2 * s then 0 else 3 * (D / s))` products of at
   most `if D ≤ 2 * s then 1 else 4 * (D / s) + 1` atoms of degree `≤ 2 * s`. -/
theorem HomDag.exists_homProdDecomp (G : HomDag K σ) (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    (∀ u : Fin G.numGates, G.deg u = D →
      ∃ d : HomProdDecomp G D (2 * s),
        d.polynomial = G.poly u ∧
        d.numTerms ≤ (G.numGates + 1) ^ (if D ≤ 2 * s then 0 else 3 * (D / s) - 1) ∧
        ∀ i, d.arity i ≤ if D ≤ 2 * s then 1 else 4 * (D / s) - 1) ∧
    (∀ u v : Fin G.numGates, G.deg v ≤ G.deg u → G.deg u - G.deg v = D →
      ∃ d : HomProdDecomp G D (2 * s),
        d.polynomial = G.quotPoly u v ∧
        d.numTerms ≤ (G.numGates + 1) ^ (if D ≤ 2 * s then 0 else 3 * (D / s)) ∧
        ∀ i, d.arity i ≤ if D ≤ 2 * s then 1 else 4 * (D / s) + 1) := by
  classical
  induction D using Nat.strongRecOn with
  | ind D ih =>
    -- Part (A): decompose `G.poly u` of degree `D`.
    have hA : ∀ u : Fin G.numGates, G.deg u = D →
        ∃ d : HomProdDecomp G D (2 * s),
          d.polynomial = G.poly u ∧
          d.numTerms ≤ (G.numGates + 1) ^ (if D ≤ 2 * s then 0 else 3 * (D / s) - 1) ∧
          ∀ i, d.arity i ≤ if D ≤ 2 * s then 1 else 4 * (D / s) - 1 := by
      intro u hu
      by_cases hsmall : D ≤ 2 * s
      · refine ⟨(HomProdDecomp.single (.gate u) (by simpa [HomAtom.deg, hu] using hsmall)).castDeg
          (show (HomAtom.gate u).deg = D from hu), ?_, ?_, ?_⟩
        · rw [HomProdDecomp.polynomial_castDeg, HomProdDecomp.polynomial_single]; rfl
        · simp only [hsmall, ↓reduceIte, pow_zero]
          exact le_rfl
        · intro i; simp only [hsmall, ↓reduceIte]
          exact le_rfl
      · have hgt : 2 * s < D := by omega
        have hsu : s < G.deg u := by omega
        set F := Finset.univ.filter (fun w : Fin G.numGates => G.isFrontier s w ∧ G.deg w ≤ G.deg u)
        have hcardF : F.card ≤ G.numGates := by
          simpa using Finset.card_le_univ F
        have hstep : ∀ w : Fin G.numGates,
            ∃ d : HomProdDecomp G D (2 * s),
              (w ∈ F → d.polynomial = G.quotPoly u w * G.poly w) ∧
              (w ∈ F → d.numTerms ≤ (G.numGates + 1) ^ (3 * (D / s) - 2)) ∧
              (w ∈ F → ∀ i, d.arity i ≤ 4 * (D / s) - 1) := by
          intro w
          by_cases hw : w ∈ F
          · have hfw : G.isFrontier s w := (Finset.mem_filter.mp hw).2.1
            have hwu : G.deg w ≤ G.deg u := (Finset.mem_filter.mp hw).2.2
            have hwb := G.deg_bounds_of_isFrontier hfw
            set D₁ := G.deg u - G.deg w
            have hD1_lt : D₁ < D := by omega
            have hD1_div : D₁ / s + 1 ≤ D / s := by
              have h1 : D₁ + s ≤ D := by omega
              calc D₁ / s + 1 = (D₁ + s) / s := (Nat.add_div_right D₁ (by omega)).symm
                _ ≤ D / s := Nat.div_le_div_right h1
            have hDs2 : 2 ≤ D / s := by
              have : 2 * s / s ≤ D / s := Nat.div_le_div_right hgt.le
              rwa [Nat.mul_div_cancel _ (by omega)] at this
            obtain ⟨d₁, hd1p, hd1T, hd1F⟩ := (ih D₁ hD1_lt).2 u w hwu rfl
            let d₂ := HomProdDecomp.single (G := G) (maxDeg := 2 * s) (.gate w)
              (show (HomAtom.gate w).deg ≤ 2 * s from hwb.2.1)
            have hsumD : D₁ + (HomAtom.gate w).deg = D := by dsimp [HomAtom.deg]; omega
            refine ⟨(d₁.mul d₂).castDeg hsumD, fun _ => ?_, fun _ => ?_, fun _ i => ?_⟩
            · rw [HomProdDecomp.polynomial_castDeg, HomProdDecomp.polynomial_mul, hd1p]
              dsimp only [d₂]
              rw [HomProdDecomp.polynomial_single]; rfl
            · have hnum : ((d₁.mul d₂).castDeg hsumD).numTerms = d₁.numTerms := by
                simp [HomProdDecomp.castDeg, HomProdDecomp.mul, d₂, HomProdDecomp.single]
              rw [hnum]
              refine hd1T.trans (Nat.pow_le_pow_right (by omega) ?_)
              split_ifs <;> omega
            · have h1 := HomProdDecomp.mul_arity_le hd1F (fun _ => le_rfl (a := 1)) i
              change (d₁.mul d₂).arity i ≤ 4 * (D / s) - 1
              split_ifs at h1 <;> omega
          · exact ⟨HomProdDecomp.zero D (2 * s), fun h => absurd h hw, fun h => absurd h hw,
              fun h => absurd h hw⟩
        choose df hdp hdT hdF using hstep
        refine ⟨HomProdDecomp.finsetSum F df, ?_, ?_, ?_⟩
        · rw [HomProdDecomp.polynomial_finsetSum, G.poly_eq_sum_frontier s hs u hsu]
          exact Finset.sum_congr rfl fun w hw => hdp w hw
        · simp only [hsmall, ↓reduceIte]
          have hT := HomProdDecomp.finsetSum_numTerms_le F df hdT
          have hDs2 : 2 ≤ D / s := by
            have : 2 * s / s ≤ D / s := Nat.div_le_div_right hgt.le
            rwa [Nat.mul_div_cancel _ (by omega)] at this
          calc (HomProdDecomp.finsetSum F df).numTerms
              ≤ F.card * (G.numGates + 1) ^ (3 * (D / s) - 2) := hT
            _ ≤ (G.numGates + 1) * (G.numGates + 1) ^ (3 * (D / s) - 2) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (G.numGates + 1) ^ (3 * (D / s) - 1) := by
                rw [← pow_succ']; congr 1; omega
        · intro i
          simp only [hsmall, ↓reduceIte]
          exact HomProdDecomp.finsetSum_arity_le F df hdF i
    refine ⟨hA, ?_⟩
    -- Part (B): decompose `G.quotPoly u v` of degree `D = deg u - deg v`.
    intro u v hvu hD
    by_cases hsmall : D ≤ 2 * s
    · refine ⟨(HomProdDecomp.single (.quot u v) (by simpa [HomAtom.deg, hD] using hsmall)).castDeg
        (show (HomAtom.quot u v).deg = D from hD), ?_, ?_, ?_⟩
      · rw [HomProdDecomp.polynomial_castDeg, HomProdDecomp.polynomial_single]; rfl
      · simp only [hsmall, ↓reduceIte, pow_zero]
        exact le_rfl
      · intro i; simp only [hsmall, ↓reduceIte]
        exact le_rfl
    · have hgt : 2 * s < D := by omega
      have hDs2 : 2 ≤ D / s := by
        have : 2 * s / s ≤ D / s := Nat.div_le_div_right hgt.le
        rwa [Nat.mul_div_cancel _ (by omega)] at this
      set m := G.deg v + s
      have hvm : G.deg v ≤ m := by omega
      have hmu : m < G.deg u := by omega
      set F := Finset.univ.filter (fun w : Fin G.numGates => G.isFrontier m w ∧ G.deg w ≤ G.deg u)
      have hcardF : F.card ≤ G.numGates := by
        simpa using Finset.card_le_univ F
      have hstep : ∀ w : Fin G.numGates,
          ∃ d : HomProdDecomp G D (2 * s),
            (w ∈ F → d.polynomial = G.quotPoly u w * G.quotPoly w v) ∧
            (w ∈ F → d.numTerms ≤ (G.numGates + 1) ^ (3 * (D / s) - 1)) ∧
            (w ∈ F → ∀ i, d.arity i ≤ 4 * (D / s) + 1) := by
        intro w
        by_cases hw : w ∈ F
        · have hfw : G.isFrontier m w := (Finset.mem_filter.mp hw).2.1
          have hwu : G.deg w ≤ G.deg u := (Finset.mem_filter.mp hw).2.2
          have hwm : m < G.deg w := (G.deg_bounds_of_isFrontier hfw).1
          have hokw := G.deg_ok w
          cases hkw : G.kind w with
          | const _ => unfold isFrontier at hfw; rw [hkw] at hfw; exact False.elim hfw
          | var _ => unfold isFrontier at hfw; rw [hkw] at hfw; exact False.elim hfw
          | sum _ _ => unfold isFrontier at hfw; rw [hkw] at hfw; exact False.elim hfw
          | mul L R hl hr =>
            rw [hkw] at hokw
            have hLm : G.deg L ≤ m := by unfold isFrontier at hfw; rw [hkw] at hfw; exact hfw.2
            have hwv : w ≠ v := fun heq => by subst heq; omega
            -- Check whether `G.deg v ≤ G.deg L`; if not, `quotPoly w v = 0`!
            by_cases hvL : G.deg v ≤ G.deg L
            · set D₁ := G.deg u - G.deg w
              have hD1_lt : D₁ < D := by omega
              have hD1_div : D₁ / s + 1 ≤ D / s := by
                have h1 : D₁ + s ≤ D := by omega
                calc D₁ / s + 1 = (D₁ + s) / s := (Nat.add_div_right D₁ (by omega)).symm
                  _ ≤ D / s := Nat.div_le_div_right h1
              obtain ⟨d₁, hd1p, hd1T, hd1F⟩ := (ih D₁ hD1_lt).2 u w hwu rfl
              by_cases hRs : G.deg R ≤ s
              · -- Case 1: `deg w - deg v ≤ 2 * s`, so `quot w v` is a single atom!
                have hdwv : G.deg w - G.deg v ≤ 2 * s := by omega
                let d₂ := HomProdDecomp.single (G := G) (maxDeg := 2 * s) (.quot w v)
                  (show (HomAtom.quot w v).deg ≤ 2 * s from hdwv)
                have hsumD : D₁ + (HomAtom.quot w v).deg = D := by dsimp [HomAtom.deg]; omega
                refine ⟨(d₁.mul d₂).castDeg hsumD, fun _ => ?_, fun _ => ?_, fun _ i => ?_⟩
                · rw [HomProdDecomp.polynomial_castDeg, HomProdDecomp.polynomial_mul, hd1p]
                  dsimp only [d₂]
                  rw [HomProdDecomp.polynomial_single]; rfl
                · have hnum : ((d₁.mul d₂).castDeg hsumD).numTerms = d₁.numTerms := by
                    simp [HomProdDecomp.castDeg, HomProdDecomp.mul, d₂, HomProdDecomp.single]
                  rw [hnum]
                  refine hd1T.trans (Nat.pow_le_pow_right (by omega) ?_)
                  split_ifs <;> omega
                · have h1 := HomProdDecomp.mul_arity_le hd1F (fun _ => le_rfl (a := 1)) i
                  change (d₁.mul d₂).arity i ≤ 4 * (D / s) + 1
                  split_ifs at h1 <;> omega
              · -- Case 2: `deg R > s`; split `quotPoly w v = quotPoly L v * poly R`.
                have hRgt : s < G.deg R := by omega
                set D₃ := G.deg R
                have hD3_le : D₃ ≤ D := by omega
                have hD13_le : D₁ + D₃ ≤ D := by omega
                have hD13_div : D₁ / s + D₃ / s ≤ D / s := by
                  have h2 : (D₁ / s) * s ≤ D₁ := Nat.div_mul_le_self D₁ s
                  have h3 : (D₃ / s) * s ≤ D₃ := Nat.div_mul_le_self D₃ s
                  have h4 : (D₁ / s + D₃ / s) * s ≤ D := by
                    calc (D₁ / s + D₃ / s) * s = (D₁ / s) * s + (D₃ / s) * s := by ring
                      _ ≤ D₁ + D₃ := Nat.add_le_add h2 h3
                      _ ≤ D := hD13_le
                  exact (Nat.le_div_iff_mul_le (by omega)).mpr h4
                have hD3_div1 : 1 ≤ D₃ / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                have hD3_div_le : D₃ / s ≤ D / s := Nat.div_le_div_right hD3_le
                obtain ⟨d₃, hd3p, hd3T, hd3F⟩ :=
                  if hlt3 : D₃ < D then (ih D₃ hlt3).1 R rfl
                  else (show D₃ = D by omega) ▸ hA R (by omega)
                have hdLv : G.deg L - G.deg v ≤ 2 * s := by omega
                let d₂ := HomProdDecomp.single (G := G) (maxDeg := 2 * s) (.quot L v)
                  (show (HomAtom.quot L v).deg ≤ 2 * s from hdLv)
                have hsumD : (D₁ + (HomAtom.quot L v).deg) + D₃ = D := by dsimp [HomAtom.deg]; omega
                refine ⟨((d₁.mul d₂).mul d₃).castDeg hsumD, fun _ => ?_, fun _ => ?_, fun _ i => ?_⟩
                · rw [HomProdDecomp.polynomial_castDeg, HomProdDecomp.polynomial_mul,
                    HomProdDecomp.polynomial_mul, hd1p, hd3p, G.quotPoly_mul hkw hwv]
                  dsimp only [d₂]
                  rw [HomProdDecomp.polynomial_single]
                  simp only [hvL, ↓reduceIte, HomAtom.poly]
                  ring
                · have hnum : (((d₁.mul d₂).mul d₃).castDeg hsumD).numTerms =
                      d₁.numTerms * d₃.numTerms := by
                    simp [HomProdDecomp.castDeg, HomProdDecomp.mul, d₂, HomProdDecomp.single]
                  rw [hnum]
                  calc d₁.numTerms * d₃.numTerms
                      ≤ (G.numGates + 1) ^ (if D₁ ≤ 2 * s then 0 else 3 * (D₁ / s)) *
                          (G.numGates + 1) ^ (if D₃ ≤ 2 * s then 0 else 3 * (D₃ / s) - 1) :=
                        Nat.mul_le_mul hd1T hd3T
                    _ = (G.numGates + 1) ^ ((if D₁ ≤ 2 * s then 0 else 3 * (D₁ / s)) +
                          (if D₃ ≤ 2 * s then 0 else 3 * (D₃ / s) - 1)) := (pow_add _ _ _).symm
                    _ ≤ (G.numGates + 1) ^ (3 * (D / s) - 1) := by
                        refine Nat.pow_le_pow_right (by omega) ?_
                        split_ifs <;> omega
                · have h12 : ∀ j, (d₁.mul d₂).arity j ≤
                      (if D₁ ≤ 2 * s then 1 else 4 * (D₁ / s) + 1) + 1 := fun j =>
                    HomProdDecomp.mul_arity_le hd1F (fun _ => le_rfl (a := 1)) j
                  have h123 := HomProdDecomp.mul_arity_le h12 hd3F i
                  change ((d₁.mul d₂).mul d₃).arity i ≤ 4 * (D / s) + 1
                  split_ifs at h123 <;> omega
            · refine ⟨HomProdDecomp.zero D (2 * s), fun _ => ?_, fun _ => Nat.zero_le _,
                fun _ i => Fin.elim0 i⟩
              rw [HomProdDecomp.polynomial_zero, G.quotPoly_mul hkw hwv]
              simp [hvL]
        · exact ⟨HomProdDecomp.zero D (2 * s), fun h => absurd h hw, fun h => absurd h hw,
            fun h => absurd h hw⟩
      choose df hdp hdT hdF using hstep
      refine ⟨HomProdDecomp.finsetSum F df, ?_, ?_, ?_⟩
      · rw [HomProdDecomp.polynomial_finsetSum, G.quotPoly_eq_sum_frontier m u v hvm hmu]
        exact Finset.sum_congr rfl fun w hw => hdp w hw
      · simp only [hsmall, ↓reduceIte]
        have hT := HomProdDecomp.finsetSum_numTerms_le F df hdT
        calc (HomProdDecomp.finsetSum F df).numTerms
            ≤ F.card * (G.numGates + 1) ^ (3 * (D / s) - 1) := hT
          _ ≤ (G.numGates + 1) * (G.numGates + 1) ^ (3 * (D / s) - 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (G.numGates + 1) ^ (3 * (D / s)) := by
              rw [← pow_succ']; congr 1; omega
      · intro i
        simp only [hsmall, ↓reduceIte]
        exact HomProdDecomp.finsetSum_arity_le F df hdF i

end TavenasSplitting

end CslibFrontier.Computability.Circuit.Arithmetic
