module

public import CslibFrontier.Computability.Circuit.Arithmetic.CliquePoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Parse-Tree Decomposition for Arithmetic Circuits

This module implements the homogeneous parse-tree decomposition of an arithmetic program `p`
over an arbitrary commutative ring `K` (with no characteristic restriction), used to reduce any
family in `VNP K` to a `p`-projection of the clique polynomial family (`CliqueVNPComplete`).

## Main definitions

* `homPart`: degree-`r` homogeneous component of a multivariate polynomial.
* `wireConst`, `linWt`: constant evaluation and linearized DAG path weight across `+` gates and
  degree-`0` sides of `×` gates.
* `TreeV`, `treeVCard`, `treeVEquiv`: vertex alphabet of size `2 + vM + s * (d + 1) * d` for each
  of the `2 * d - 1` pre-order binary parse-tree slots.
* `entryWt`, `treeTreeEdge`, `treeXProj`, `treeBoolEdge`, `ValidTree`, `subtreeWeight`: edge and
  vertex weights encoding valid binary parse trees inside a multipartite clique.

## Main results

* `sum_homPart_of_totalDegree_le`: decomposition of any polynomial of total degree `≤ d` into its
  homogeneous parts `0, …, d`.
* `homogeneousComponent_trace_one`, `homogeneousComponent_trace_ge_two`: linearized-path
  expansions of degree-`1` and degree-`≥ 2` homogeneous components of circuit wires.
* `sum_subtreeWeight_eq_homogeneous`: summing `subtreeWeight` over all pre-order configurations on
  `2 * r - 1` slots recovers the Boolean projection of `homPart r` of any wire `w`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

section CliqueParseTree

variable {K : Type*} [CommRing K]

/-- Constant term `eval 0` of wire `w` in an arithmetic program `p`. -/
@[expose] noncomputable def wireConst {m s : ℕ} (p : Program (arithSignature K) m s)
    (w : Wire m s) : K :=
  MvPolynomial.eval 0 (p.trace (arithInterpretationWith K C) X w)

/-- Left input wire of a multiplication gate `k` in `p`. -/
def mulLeft {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (h : (p.lines k).op = .mul) : Wire m s :=
  (p.lines k).wires ⟨0, by simp [h, ArithOp.arity]⟩

/-- Right input wire of a multiplication gate `k` in `p`. -/
def mulRight {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (h : (p.lines k).op = .mul) : Wire m s :=
  (p.lines k).wires ⟨1, by simp [h, ArithOp.arity]⟩

private def wireRank {m s : ℕ} : Wire m s → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

omit [CommRing K] in
private theorem wireRank_wire_lt {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (j : Fin ((arithSignature K).Arity (p.lines k).op)) :
    wireRank ((p.lines k).wires j) < wireRank (m := m) (Wire.gate k) := by
  cases hw : (p.lines k).wires j with
  | input _ => simp [wireRank]
  | gate g =>
    have hlt := p.lt_of_lines_wires_eq_gate k j g hw
    simp [wireRank, hlt]

/-- Linearized DAG path weight `linWt p w u : K` from wire `u` to wire `w`, propagating across
`+` gates and across the degree-`0` constant term of one side of each `×` gate. -/
noncomputable def linWt {m s : ℕ} (p : Program (arithSignature K) m s)
    (w u : Wire m s) : K :=
  match w with
  | .input i => if u = .input i then 1 else 0
  | .gate k =>
    match hop : (p.lines k).op with
    | .const _ => 0
    | .add =>
      linWt p ((p.lines k).wires ⟨0, by simp [hop, ArithOp.arity]⟩) u +
        linWt p ((p.lines k).wires ⟨1, by simp [hop, ArithOp.arity]⟩) u
    | .mul =>
      (if u = .gate k then 1 else 0) +
        wireConst p ((p.lines k).wires ⟨0, by simp [hop, ArithOp.arity]⟩) *
          linWt p ((p.lines k).wires ⟨1, by simp [hop, ArithOp.arity]⟩) u +
        wireConst p ((p.lines k).wires ⟨1, by simp [hop, ArithOp.arity]⟩) *
          linWt p ((p.lines k).wires ⟨0, by simp [hop, ArithOp.arity]⟩) u
termination_by wireRank w
decreasing_by all_goals exact wireRank_wire_lt p k _

private theorem linWt_input {m s : ℕ} (p : Program (arithSignature K) m s)
    (i : Fin m) (u : Wire m s) :
    linWt p (.input i) u = if u = .input i then 1 else 0 := by
  rw [linWt]

private theorem linWt_gate_const {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (a : K) (hop : (p.lines k).op = .const a) (u : Wire m s) :
    linWt p (.gate k) u = 0 := by
  conv_lhs => rw [linWt]
  dsimp only
  split
  · rfl
  · rename_i h; rw [hop] at h; cases h
  · rename_i h; rw [hop] at h; cases h

private theorem linWt_gate_add {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (hop : (p.lines k).op = .add) (u : Wire m s) :
    linWt p (.gate k) u =
      linWt p ((p.lines k).wires ⟨0, by simp [hop, ArithOp.arity]⟩) u +
      linWt p ((p.lines k).wires ⟨1, by simp [hop, ArithOp.arity]⟩) u := by
  conv_lhs => rw [linWt]
  dsimp only
  split
  · rename_i a h; rw [hop] at h; cases h
  · rfl
  · rename_i h; rw [hop] at h; cases h

private theorem linWt_gate_mul {m s : ℕ} (p : Program (arithSignature K) m s) (k : Fin s)
    (hop : (p.lines k).op = .mul) (u : Wire m s) :
    linWt p (.gate k) u =
      (if u = .gate k then 1 else 0) +
        wireConst p (mulLeft p k hop) * linWt p (mulRight p k hop) u +
        wireConst p (mulRight p k hop) * linWt p (mulLeft p k hop) u := by
  conv_lhs => rw [linWt]
  dsimp only
  split
  · rename_i a h; rw [hop] at h; cases h
  · rename_i h; rw [hop] at h; cases h
  · rfl

omit [CommRing K] in
private theorem line_wires_eq {m s : ℕ} {l : Line (arithSignature K) m s}
    {op : ArithOp K} {wires : Fin ((arithSignature K).Arity op) → Wire m s}
    (hl : l = ⟨op, wires⟩) (j : ℕ) (h1 : j < (arithSignature K).Arity l.op)
    (h2 : j < (arithSignature K).Arity op) :
    l.wires ⟨j, h1⟩ = wires ⟨j, h2⟩ := by
  subst hl; rfl

/-- Degree-`r` homogeneous component of `q`, defined directly by filtering monomials of total
degree `r`. -/
noncomputable def homPart {σ : Type*} (r : ℕ) (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ q.support.filter (fun m => m.sum (fun _ e => e) = r), monomial m (q.coeff m)

private theorem coeff_homPart {σ : Type*} (r : ℕ) (q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (homPart r q).coeff m = if m.sum (fun _ e => e) = r then q.coeff m else 0 := by
  classical
  unfold homPart
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hdeg : m.sum (fun _ e => e) = r
  · simp only [hdeg, ↓reduceIte]
    by_cases hmem : m ∈ q.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro a _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hdeg⟩) hnot
    · have hc0 : q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ m := fun h => hmem (h ▸ (Finset.mem_filter.mp ha).1)
      simp [hne]
  · simp only [hdeg, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : a ≠ m := fun h => hdeg (h ▸ (Finset.mem_filter.mp ha).2)
    simp [hne]

private theorem homPart_add {σ : Type*} (r : ℕ) (q₁ q₂ : MvPolynomial σ K) :
    homPart r (q₁ + q₂) = homPart r q₁ + homPart r q₂ := by
  ext m
  have hadd : ∀ a b : MvPolynomial σ K, (a + b).coeff m = a.coeff m + b.coeff m :=
    fun _ _ => by simp
  rw [hadd, coeff_homPart, coeff_homPart, coeff_homPart, hadd]
  split_ifs <;> simp

/-- Degree-`0` homogeneous component equals the constant evaluation at `0`. -/
theorem homPart_zero_eq_C_eval {σ : Type*} (q : MvPolynomial σ K) :
    homPart 0 q = C (MvPolynomial.eval 0 q) := by
  classical
  ext m
  rw [coeff_homPart, MvPolynomial.coeff_C]
  split_ifs with h1 h2 h3
  · rw [← h2, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  · exfalso
    apply h2
    ext i
    rw [Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    by_contra hi
    have hi' : m i ≠ 0 := Ne.symm hi
    exact hi' (h1 i (Finsupp.mem_support_iff.mpr hi'))
  · exfalso; exact h1 (by rw [← h3]; simp)
  · rfl

private theorem homPart_C {σ : Type*} (a : K) {r : ℕ} (hr : 1 ≤ r) :
    homPart r (C a : MvPolynomial σ K) = 0 := by
  classical
  ext m
  rw [coeff_homPart, MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero]
  split_ifs with h1 h2
  · rw [← h2] at h1; simp at h1; omega
  · rfl
  · rfl

private theorem homPart_X_one {σ : Type*} (i : σ) :
    homPart 1 (X i : MvPolynomial σ K) = X i := by
  classical
  ext m
  rw [coeff_homPart, MvPolynomial.coeff_X]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso; exact h1 (by rw [← h3]; simp)
  · rfl

private theorem homPart_X_ge_two {σ : Type*} (i : σ) {r : ℕ} (hr : 2 ≤ r) :
    homPart r (X i : MvPolynomial σ K) = 0 := by
  classical
  ext m
  rw [coeff_homPart, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs with h1 h2
  · rw [← h2] at h1; simp at h1; omega
  · rfl
  · rfl

private theorem homPart_mul_eq_sum {σ : Type*} (q₁ q₂ : MvPolynomial σ K) (r : ℕ) :
    homPart r (q₁ * q₂) =
      ∑ a ∈ Finset.range (r + 1), homPart a q₁ * homPart (r - a) q₂ := by
  classical
  ext m
  rw [coeff_homPart, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_homPart]
  rw [Finset.sum_comm]
  by_cases hm : m.sum (fun _ e => e) = r
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum_deg : ab.1.sum (fun _ e => e) + ab.2.sum (fun _ e => e) = r := by
      have hadd := Finset.mem_antidiagonal.mp hab
      rw [← hadd] at hm
      have hlin : (ab.1 + ab.2).sum (fun _ e => e) =
          ab.1.sum (fun _ e => e) + ab.2.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      omega
    rw [Finset.sum_eq_single (ab.1.sum fun _ e => e)]
    · have h2 : ab.2.sum (fun _ e => e) = r - ab.1.sum (fun _ e => e) := by omega
      simp [h2]
    · intro a _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hm, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun ab hab => Finset.sum_eq_zero fun a ha => ?_
    have hadd := Finset.mem_antidiagonal.mp hab
    have hlin : (ab.1 + ab.2).sum (fun _ e => e) =
        ab.1.sum (fun _ e => e) + ab.2.sum (fun _ e => e) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    split_ifs with h1 h2
    · exfalso
      have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      apply hm
      rw [← hadd, hlin, h1, h2]
      omega
    · simp
    · simp
    · simp

/-- Any polynomial of total degree `≤ d` equals the sum of its homogeneous parts `0, …, d`. -/
theorem sum_homPart_of_totalDegree_le {σ : Type*} {q : MvPolynomial σ K} {d : ℕ}
    (hdeg : q.totalDegree ≤ d) :
    (∑ r ∈ Finset.range (d + 1), homPart r q) = q := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_homPart]
  by_cases hmem : m ∈ q.support
  · have hmd : m.sum (fun _ e => e) ≤ d :=
      (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem).trans hdeg
    rw [Finset.sum_eq_single (m.sum fun _ e => e)]
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hc0 : q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hc0]
    refine Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl

/-- Degree-`1` homogeneous component of any wire `w` equals `∑ i, linWt p w (.input i) * X i`. -/
theorem homogeneousComponent_trace_one {m s : ℕ} (p : Program (arithSignature K) m s) :
    ∀ w : Wire m s,
      homPart 1 (p.trace (arithInterpretationWith K C) X w) =
        ∑ i : Fin m, C (linWt p w (.input i)) * X i := by
  refine p.wire_induction ?_ ?_
  · intro i
    rw [Program.trace_input, homPart_X_one, Finset.sum_eq_single i]
    · simp [linWt_input]
    · intro j _ hne
      have hne' : (Wire.input j : Wire m s) ≠ Wire.input i := fun h => hne (Wire.input.inj h)
      simp [linWt_input, hne']
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · intro k ih
    rw [p.trace_gate]
    generalize hl : p.lines k = line at ih ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | const a =>
      have hop : (p.lines k).op = .const a := congrArg Line.op hl
      have hval : arithInterpretationWith K C (.const a)
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) = C a := rfl
      rw [hval, homPart_C a le_rfl]; symm
      refine Finset.sum_eq_zero fun i _ => by rw [linWt_gate_const p k a hop, map_zero, zero_mul]
    | add =>
      have hop : (p.lines k).op = .add := congrArg Line.op hl
      have hw0 : (p.lines k).wires ⟨0, by simp [hop, ArithOp.arity]⟩ =
          wires ⟨0, by simp [ArithOp.arity]⟩ := line_wires_eq hl 0 _ _
      have hw1 : (p.lines k).wires ⟨1, by simp [hop, ArithOp.arity]⟩ =
          wires ⟨1, by simp [ArithOp.arity]⟩ := line_wires_eq hl 1 _ _
      have hval : arithInterpretationWith K C .add
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) =
          p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩) +
          p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩) := rfl
      rw [hval, homPart_add, ih ⟨0, by simp [ArithOp.arity]⟩,
        ih ⟨1, by simp [ArithOp.arity]⟩, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [linWt_gate_add p k hop, hw0, hw1, map_add, add_mul]
    | mul =>
      have hop : (p.lines k).op = .mul := congrArg Line.op hl
      have hw0 : mulLeft p k hop = wires ⟨0, by simp [ArithOp.arity]⟩ := line_wires_eq hl 0 _ _
      have hw1 : mulRight p k hop = wires ⟨1, by simp [ArithOp.arity]⟩ := line_wires_eq hl 1 _ _
      have hval : arithInterpretationWith K C .mul
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) =
          p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩) *
          p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩) := rfl
      rw [hval, homPart_mul_eq_sum]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
        Nat.sub_self, homPart_zero_eq_C_eval]
      have ih0 := ih ⟨0, by simp [ArithOp.arity]⟩
      have ih1 := ih ⟨1, by simp [ArithOp.arity]⟩
      change C (wireConst p (wires ⟨0, by simp [ArithOp.arity]⟩)) *
          homPart 1 (p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩)) +
        homPart 1 (p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩)) *
          C (wireConst p (wires ⟨1, by simp [ArithOp.arity]⟩)) = _
      rw [ih0, ih1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [linWt_gate_mul p k hop, hw0, hw1]
      have hne : (Wire.input i : Wire m s) ≠ Wire.gate k := by intro h; cases h
      simp only [hne, ↓reduceIte, zero_add, map_add, map_mul]
      ring

/-- Degree-`r` (`r ≥ 2`) homogeneous component of wire `w`, expanded over the highest
multiplication gate where degree splits strictly into `(q, r - q)`. -/
theorem homogeneousComponent_trace_ge_two {m s : ℕ} (p : Program (arithSignature K) m s) :
    ∀ r, 2 ≤ r → ∀ w : Wire m s,
      homPart r (p.trace (arithInterpretationWith K C) X w) =
        ∑ k : Fin s,
          @dite (MvPolynomial (Fin m) K) ((p.lines k).op = .mul) (Classical.propDecidable _)
            (fun hop =>
              C (linWt p w (.gate k)) *
                ∑ q ∈ Finset.Ico 1 r,
                  homPart q (p.trace (arithInterpretationWith K C) X (mulLeft p k hop)) *
                  homPart (r - q) (p.trace (arithInterpretationWith K C) X (mulRight p k hop)))
            (fun _ => 0) := by
  classical
  intro r hr
  refine p.wire_induction ?_ ?_
  · intro i
    rw [Program.trace_input, homPart_X_ge_two i hr]; symm
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hop
    · have hne : (Wire.gate k : Wire m s) ≠ Wire.input i := by intro h; cases h
      simp [linWt_input, hne]
    · rfl
  · intro k₀ ih
    rw [p.trace_gate]
    generalize hl : p.lines k₀ = line at ih ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | const a =>
      have hop₀ : (p.lines k₀).op = .const a := congrArg Line.op hl
      have hval : arithInterpretationWith K C (.const a)
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) = C a := rfl
      rw [hval, homPart_C a (by omega)]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hop
      · rw [linWt_gate_const p k₀ a hop₀, map_zero, zero_mul]
      · rfl
    | add =>
      have hop₀ : (p.lines k₀).op = .add := congrArg Line.op hl
      have hw0 : (p.lines k₀).wires ⟨0, by simp [hop₀, ArithOp.arity]⟩ =
          wires ⟨0, by simp [ArithOp.arity]⟩ := line_wires_eq hl 0 _ _
      have hw1 : (p.lines k₀).wires ⟨1, by simp [hop₀, ArithOp.arity]⟩ =
          wires ⟨1, by simp [ArithOp.arity]⟩ := line_wires_eq hl 1 _ _
      have hval : arithInterpretationWith K C .add
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) =
          p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩) +
          p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩) := rfl
      rw [hval, homPart_add, ih ⟨0, by simp [ArithOp.arity]⟩,
        ih ⟨1, by simp [ArithOp.arity]⟩, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hop
      · rw [linWt_gate_add p k₀ hop₀, hw0, hw1, map_add, add_mul]
      · simp
    | mul =>
      have hop₀ : (p.lines k₀).op = .mul := congrArg Line.op hl
      have hw0 : mulLeft p k₀ hop₀ = wires ⟨0, by simp [ArithOp.arity]⟩ := line_wires_eq hl 0 _ _
      have hw1 : mulRight p k₀ hop₀ = wires ⟨1, by simp [ArithOp.arity]⟩ := line_wires_eq hl 1 _ _
      have hval : arithInterpretationWith K C .mul
          (fun j => p.trace (arithInterpretationWith K C) X (wires j)) =
          p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩) *
          p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩) := rfl
      rw [hval, homPart_mul_eq_sum]
      have hsplit : ∑ q ∈ Finset.range (r + 1),
            homPart q (p.trace (arithInterpretationWith K C) X (wires ⟨0,
              by simp [ArithOp.arity]⟩)) *
            homPart (r - q)
              (p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩)) =
          C (wireConst p (wires ⟨0, by simp [ArithOp.arity]⟩)) *
            homPart r (p.trace (arithInterpretationWith K C) X (wires ⟨1,
              by simp [ArithOp.arity]⟩)) +
          C (wireConst p (wires ⟨1, by simp [ArithOp.arity]⟩)) *
            homPart r (p.trace (arithInterpretationWith K C) X (wires ⟨0,
              by simp [ArithOp.arity]⟩)) +
          ∑ q ∈ Finset.Ico 1 r,
            homPart q (p.trace (arithInterpretationWith K C) X (wires ⟨0,
              by simp [ArithOp.arity]⟩)) *
            homPart (r - q)
              (p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩)) := by
        rw [Finset.sum_range_succ, Nat.sub_self, homPart_zero_eq_C_eval]
        have hr1 : 1 ≤ r := by omega
        have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h0not : (0 : ℕ) ∉ Finset.Ico 1 r := by simp
        rw [hrange, Finset.sum_insert h0not, Nat.sub_zero, homPart_zero_eq_C_eval]
        dsimp only [wireConst]
        ring
      rw [hsplit]
      have ih0 := ih ⟨0, by simp [ArithOp.arity]⟩
      have ih1 := ih ⟨1, by simp [ArithOp.arity]⟩
      rw [ih0, ih1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsingle : (∑ q ∈ Finset.Ico 1 r,
          homPart q (p.trace (arithInterpretationWith K C) X (wires ⟨0, by simp [ArithOp.arity]⟩)) *
          homPart (r - q)
            (p.trace (arithInterpretationWith K C) X (wires ⟨1, by simp [ArithOp.arity]⟩))) =
          ∑ k : Fin s,
            if hop : (p.lines k).op = .mul then
              (if k = k₀ then (1 : MvPolynomial (Fin m) K) else 0) *
                ∑ q ∈ Finset.Ico 1 r,
                  homPart q (p.trace (arithInterpretationWith K C) X (mulLeft p k hop)) *
                  homPart (r - q) (p.trace (arithInterpretationWith K C) X (mulRight p k hop))
            else 0 := by
        rw [Finset.sum_eq_single k₀]
        · simp [hop₀, hw0, hw1]
        · intro k _ hne; split_ifs <;> simp
        · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hop : (p.lines k).op = .mul
      · simp only [hop, ↓reduceDIte]
        rw [linWt_gate_mul p k₀ hop₀, hw0, hw1]
        have hiff : (Wire.gate k : Wire m s) = Wire.gate k₀ ↔ k = k₀ :=
          ⟨fun h => Wire.gate.inj h, fun h => h ▸ rfl⟩
        simp only [hiff, map_add, map_mul]
        split_ifs <;> simp <;> ring
      · simp [hop]

/-- Vertex alphabet for each of the `2 * d - 1` tree-slot parts in the parse-tree encoding. -/
inductive TreeV (vM s d : ℕ) where
  | bot : TreeV vM s d
  | dead : TreeV vM s d
  | leaf (i : Fin vM) : TreeV vM s d
  | node (k : Fin s) (deg : Fin (d + 1)) (q : Fin d) : TreeV vM s d
  deriving DecidableEq

/-- Cardinality of `TreeV vM s d`. -/
@[expose] def treeVCard (vM s d : ℕ) : ℕ :=
  2 + vM + s * (d + 1) * d

theorem treeVCard_eq (vM s d : ℕ) : treeVCard vM s d = 2 + vM + s * (d + 1) * d := rfl

theorem two_le_treeVCard (vM s d : ℕ) : 2 ≤ treeVCard vM s d := by
  unfold treeVCard; omega

/-- Explicit equivalence `TreeV vM s d ≃ Fin (treeVCard vM s d)`. -/
def treeVEquiv (vM s d : ℕ) : TreeV vM s d ≃ Fin (treeVCard vM s d) :=
  let eNode : Fin s × Fin (d + 1) × Fin d ≃ Fin (s * (d + 1) * d) :=
    (Equiv.prodAssoc (Fin s) (Fin (d + 1)) (Fin d)).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv)
  let eSum : TreeV vM s d ≃ Fin 2 ⊕ (Fin vM ⊕ (Fin s × Fin (d + 1) × Fin d)) :=
    { toFun := fun
        | .bot => Sum.inl 0
        | .dead => Sum.inl 1
        | .leaf i => Sum.inr (Sum.inl i)
        | .node k deg q => Sum.inr (Sum.inr (k, deg, q))
      invFun := fun
        | Sum.inl ⟨0, _⟩ => .bot
        | Sum.inl ⟨1, _⟩ => .dead
        | Sum.inr (Sum.inl i) => .leaf i
        | Sum.inr (Sum.inr (k, deg, q)) => .node k deg q
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨a, ha⟩ | (i | ⟨k, deg, q⟩)
        · rcases a with _ | _ | a
          · rfl
          · rfl
          · omega
        · rfl
        · rfl }
  eSum.trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr (Equiv.refl (Fin vM)) eNode)).trans <|
      (((Equiv.refl (Fin 2)).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans
        (finCongr (by unfold treeVCard; omega))

instance (vM s d : ℕ) : Fintype (TreeV vM s d) :=
  Fintype.ofEquiv (Fin (treeVCard vM s d)) (treeVEquiv vM s d).symm

/-- Entry weight enforcing that a tree root vertex `u` matches target wire `w` at degree `r ≥ 1`. -/
noncomputable def entryWt {vM s d : ℕ} (p : Program (arithSignature K) vM s)
    (w : Wire vM s) (r : ℕ) (u : TreeV vM s d) : K :=
  if r = 1 then
    match u with
    | .leaf i => linWt p w (.input i)
    | _ => 0
  else
    match u with
    | .node k deg q =>
      @ite K (deg.val = r ∧ 1 ≤ q.val ∧ q.val < r ∧ (p.lines k).op = .mul)
        (Classical.propDecidable _) (linWt p w (.gate k)) 0
    | _ => 0

/-- Edge weight between two tree slots `t₁ < t₂` holding vertices `u₁, u₂ : TreeV`. -/
@[expose] noncomputable def treeTreeEdge {vM s d : ℕ} (p : Program (arithSignature K) vM s)
    (t₁ : ℕ) (u₁ : TreeV vM s d) (t₂ : ℕ) (u₂ : TreeV vM s d) : K :=
  match u₁ with
  | .node k deg q =>
    @dite K (2 ≤ deg.val ∧ 1 ≤ q.val ∧ q.val < deg.val ∧ (p.lines k).op = .mul)
      (Classical.propDecidable _)
      (fun h =>
        if t₂ = t₁ + 1 then entryWt p (mulLeft p k h.2.2.2) q.val u₂
        else if t₂ = t₁ + 2 * q.val then entryWt p (mulRight p k h.2.2.2) (deg.val - q.val) u₂
        else 1)
      (fun _ => 0)
  | .dead => 0
  | _ => 1

@[simp]
theorem treeTreeEdge_bot {vM s d : ℕ} (p : Program (arithSignature K) vM s)
    (t₁ t₂ : ℕ) (u₂ : TreeV vM s d) :
    treeTreeEdge p t₁ .bot t₂ u₂ = 1 :=
  rfl

@[simp]
theorem treeTreeEdge_leaf {vM s d : ℕ} (p : Program (arithSignature K) vM s)
    (t₁ : ℕ) (i : Fin vM) (t₂ : ℕ) (u₂ : TreeV vM s d) :
    treeTreeEdge p t₁ (.leaf i) t₂ u₂ = 1 :=
  rfl

theorem treeTreeEdge_node_of_gt {vM s d : ℕ} (p : Program (arithSignature K) vM s)
    (t₁ t₂ : ℕ) (k : Fin s) (deg : Fin (d + 1)) (q : Fin d) (u₂ : TreeV vM s d)
    (h : 2 ≤ deg.val ∧ 1 ≤ q.val ∧ q.val < deg.val ∧ (p.lines k).op = .mul)
    (h1 : t₂ ≠ t₁ + 1) (h2 : t₂ ≠ t₁ + 2 * q.val) :
    treeTreeEdge p t₁ (.node k deg q) t₂ u₂ = 1 := by
  simp only [treeTreeEdge, h.1, h.2.1, h.2.2.1, h.2.2.2, and_self, ↓reduceDIte, h1, h2, ↓reduceIte]

/-- Vertex projection `x_u` on a tree vertex `u : TreeV (v + M) s d`. -/
@[expose] def treeXProj {v M s d : ℕ} (u : TreeV (v + M) s d) : Fin v ⊕ K :=
  match u with
  | .leaf i => if h : i.val < v then Sum.inl ⟨i.val, h⟩ else Sum.inr 1
  | _ => Sum.inr 1

@[simp]
theorem treeXProj_bot {v M s d : ℕ} :
    (treeXProj (K := K) (.bot : TreeV (v + M) s d)) = Sum.inr 1 :=
  rfl

/-- Edge weight between a tree vertex `u : TreeV (v + M) s d` and Boolean part `B_j`. -/
@[expose] def treeBoolEdge {v M s d : ℕ} (u : TreeV (v + M) s d) (j : Fin M) (b : Bool) : K :=
  match u with
  | .leaf i => if i.val = v + j.val ∧ b = false then 0 else 1
  | _ => 1

@[simp]
theorem treeBoolEdge_bot {v M s d : ℕ} (j : Fin M) (b : Bool) :
    treeBoolEdge (K := K) (.bot : TreeV (v + M) s d) j b = 1 :=
  rfl

/-- Validity predicate for a pre-order binary parse tree on `2 * r - 1` slots. -/
def ValidTree {vM s d : ℕ} (p : Program (arithSignature K) vM s) :
    (r : ℕ) → (Fin (2 * r - 1) → TreeV vM s d) → Prop
  | 0, _ => False
  | 1, τ => ∃ i : Fin vM, τ ⟨0, by omega⟩ = .leaf i
  | r + 2, τ =>
    ∃ (k : Fin s) (deg : Fin (d + 1)) (q : Fin d) (_hq1 : 1 ≤ q.val) (_hqr : q.val < r + 2),
      deg.val = r + 2 ∧ (p.lines k).op = .mul ∧
      τ ⟨0, by omega⟩ = .node k deg q ∧
      ValidTree p q.val (fun a => τ ⟨1 + a.val, by omega⟩) ∧
      ValidTree p (r + 2 - q.val) (fun a => τ ⟨2 * q.val + a.val, by omega⟩)
termination_by r _ => r

omit [CommRing K] in
/-- Every slot in a valid pre-order parse tree is non-dead and its children lie inside the tree. -/
theorem validTree_bounds {vM s d : ℕ} (p : Program (arithSignature K) vM s) :
    ∀ (r : ℕ) (τ : Fin (2 * r - 1) → TreeV vM s d), ValidTree p r τ →
      ∀ a : Fin (2 * r - 1),
        τ a ≠ .dead ∧
        ∀ k deg q, τ a = .node k deg q →
          2 ≤ deg.val ∧ 1 ≤ q.val ∧ q.val < deg.val ∧ (p.lines k).op = .mul ∧
          a.val + 2 * q.val < 2 * r - 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro τ hvalid a
    match r with
    | 0 => rw [ValidTree] at hvalid; exact False.elim hvalid
    | 1 =>
      rw [ValidTree] at hvalid
      obtain ⟨i, hi⟩ := hvalid
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [ha0, hi]
      exact ⟨(by intro h; cases h), fun _ _ _ h => by cases h⟩
    | r' + 2 =>
      rw [ValidTree] at hvalid
      obtain ⟨k, deg, q, hq1, hqr, hdeg, hmul, hτ0, hL, hR⟩ := hvalid
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha, hτ0]
        refine ⟨(by intro h; cases h), fun k' deg' q' heq => ?_⟩
        cases heq
        exact ⟨by omega, hq1, by omega, hmul, by omega⟩
      · by_cases haL : a.val < 2 * q.val
        · let a' : Fin (2 * q.val - 1) := ⟨a.val - 1, by omega⟩
          have hsub := ih q.val (by omega) (fun b => τ ⟨1 + b.val, by omega⟩) hL a'
          have heq : (⟨1 + a'.val, by omega⟩ : Fin (2 * (r' + 2) - 1)) = a :=
            Fin.ext (by dsimp only [a']; omega)
          rw [heq] at hsub
          refine ⟨hsub.1, fun k' deg' q' hnode => ?_⟩
          have h := hsub.2 k' deg' q' hnode
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by dsimp only [a'] at h; omega⟩
        · let a' : Fin (2 * (r' + 2 - q.val) - 1) := ⟨a.val - 2 * q.val, by omega⟩
          have hsub := ih (r' + 2 - q.val) (by omega) (fun b => τ ⟨2 * q.val + b.val, by omega⟩)
            hR a'
          have heq : (⟨2 * q.val + a'.val, by omega⟩ : Fin (2 * (r' + 2) - 1)) = a :=
            Fin.ext (by dsimp only [a']; omega)
          rw [heq] at hsub
          refine ⟨hsub.1, fun k' deg' q' hnode => ?_⟩
          have h := hsub.2 k' deg' q' hnode
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by dsimp only [a'] at h; omega⟩

/-- Full weight of a single pre-order tree configuration `τ : Fin (2 * r - 1) → TreeV`. -/
@[expose] noncomputable def subtreeWeight {v M s d : ℕ} (p : Program (arithSignature K) (v + M) s)
    (e : Fin M → Bool) (w : Wire (v + M) s) (r t : ℕ) (hr : 1 ≤ r)
    (τ : Fin (2 * r - 1) → TreeV (v + M) s d) : MvPolynomial (Fin v) K :=
  C (entryWt p w r (τ ⟨0, by omega⟩)) *
    (∏ a : Fin (2 * r - 1), Sum.elim X (fun c => C c) (treeXProj (τ a))) *
    (∏ a : Fin (2 * r - 1), ∏ j : Fin M, C (treeBoolEdge (τ a) j (e j))) *
    (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun ab : Fin (2 * r - 1) × Fin (2 * r - 1) => ab.1 < ab.2),
      C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)))

theorem subtreeWeight_eq {v M s d : ℕ} (p : Program (arithSignature K) (v + M) s)
    (e : Fin M → Bool) (w : Wire (v + M) s) (r t : ℕ) (hr : 1 ≤ r)
    (τ : Fin (2 * r - 1) → TreeV (v + M) s d) :
    subtreeWeight p e w r t hr τ =
      C (entryWt p w r (τ ⟨0, by omega⟩)) *
        (∏ a : Fin (2 * r - 1), Sum.elim X (fun c => C c) (treeXProj (τ a))) *
        (∏ a : Fin (2 * r - 1), ∏ j : Fin M, C (treeBoolEdge (τ a) j (e j))) *
        (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun ab : Fin (2 * r - 1) × Fin (2 * r - 1) => ab.1 < ab.2),
          C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2))) :=
  rfl

/-- Invalid pre-order tree configurations have zero `subtreeWeight`. -/
theorem subtreeWeight_eq_zero_of_not_valid {v M s d : ℕ}
    (p : Program (arithSignature K) (v + M) s) (e : Fin M → Bool) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (w : Wire (v + M) s) (t : ℕ)
      (τ : Fin (2 * r - 1) → TreeV (v + M) s d),
      ¬ ValidTree p r τ → subtreeWeight p e w r t hr τ = 0 := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr w t τ hnot
    match r with
    | 0 => omega
    | 1 =>
      have h0 : entryWt p w 1 (τ ⟨0, by omega⟩) = 0 := by
        cases h : τ ⟨0, by omega⟩ with
        | leaf i => exact False.elim (hnot (by rw [ValidTree]; exact ⟨i, h⟩))
        | bot => simp [entryWt]
        | dead => simp [entryWt]
        | node _ _ _ => simp [entryWt]
      rw [subtreeWeight, h0, map_zero, zero_mul, zero_mul, zero_mul]
    | r' + 2 =>
      cases h0 : τ ⟨0, by omega⟩ with
      | bot =>
        rw [subtreeWeight, h0]
        have he : entryWt p w (r' + 2) (TreeV.bot : TreeV (v + M) s d) = 0 := by simp [entryWt]
        rw [he, map_zero, zero_mul, zero_mul, zero_mul]
      | dead =>
        rw [subtreeWeight, h0]
        have he : entryWt p w (r' + 2) (TreeV.dead : TreeV (v + M) s d) = 0 := by simp [entryWt]
        rw [he, map_zero, zero_mul, zero_mul, zero_mul]
      | leaf i =>
        rw [subtreeWeight, h0]
        have he : entryWt p w (r' + 2) (TreeV.leaf i : TreeV (v + M) s d) = 0 := by simp [entryWt]
        rw [he, map_zero, zero_mul, zero_mul, zero_mul]
      | node k deg q =>
        by_cases hcond : deg.val = r' + 2 ∧ 1 ≤ q.val ∧ q.val < r' + 2 ∧ (p.lines k).op = .mul
        · obtain ⟨hdeg, hq1, hqr, hmul⟩ := hcond
          let τL : Fin (2 * q.val - 1) → TreeV (v + M) s d := fun a => τ ⟨1 + a.val, by omega⟩
          let τR : Fin (2 * (r' + 2 - q.val) - 1) → TreeV (v + M) s d :=
            fun a => τ ⟨2 * q.val + a.val, by omega⟩
          have hLR_not : ¬ ValidTree p q.val τL ∨ ¬ ValidTree p (r' + 2 - q.val) τR := by
            by_contra hboth
            push Not at hboth
            exact hnot (by rw [ValidTree]; exact ⟨k, deg, q, hq1, hqr, hdeg, hmul, h0, hboth.1,
              hboth.2⟩)
          have hEdge_split (Pset : Finset (Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1)))
              (hsub : Pset ⊆ (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 < ab.2)) :
              (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) => ab.1 < ab.2),
                (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                  MvPolynomial (Fin v) K)) =
              (∏ ab ∈ Pset,
                (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                  MvPolynomial (Fin v) K)) *
              (∏ ab ∈ ((Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) => ab.1 < ab.2)) \ Pset,
                (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                  MvPolynomial (Fin v) K)) :=
            (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
          rcases hLR_not with hLnot | hRnot
          · have hL0 := ih q.val (by omega) hq1 (mulLeft p k hmul) (t + 1) τL hLnot
            let embL : Fin (2 * q.val - 1) → Fin (2 * (r' + 2) - 1) :=
              fun a => ⟨1 + a.val, by omega⟩
            have hembL_inj : Function.Injective embL := fun _ _ h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp only [embL] at this; omega)
            let edge01 : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) :=
              (⟨0, by omega⟩, ⟨1, by omega⟩)
            let edgesL : Finset (Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1)) :=
              ((Finset.univ ×ˢ Finset.univ).filter
                (fun ab : Fin (2 * q.val - 1) × Fin (2 * q.val - 1) => ab.1 < ab.2)).image
                (fun ab => (embL ab.1, embL ab.2))
            have h01_not : edge01 ∉ edgesL := by
              intro hm; obtain ⟨ab, _, hab⟩ := Finset.mem_image.mp hm
              have := congrArg (fun x => x.1.val) hab; dsimp only [edge01, embL] at this; omega
            have hsubE : insert edge01 edgesL ⊆
                (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 < ab.2) := by
              intro ab hab
              rcases Finset.mem_insert.mp hab with rfl | hmem
              · simp [edge01]
              · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hmem
                have hlt := (Finset.mem_filter.mp hcd).2
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                  Fin.lt_def, embL]; omega
            have hsubV : Finset.univ.image embL ⊆ Finset.univ := Finset.subset_univ _
            have hfac_eq : ∃ rest : MvPolynomial (Fin v) K,
                subtreeWeight p e w (r' + 2) t hr τ =
                  subtreeWeight p e (mulLeft p k hmul) q.val (t + 1) hq1 τL * rest := by
              unfold subtreeWeight
              rw [hEdge_split (insert edge01 edgesL) hsubE, Finset.prod_insert h01_not]
              rw [← Finset.prod_sdiff hsubV, ← Finset.prod_sdiff hsubV]
              rw [Finset.prod_image (fun _ _ _ _ h => hembL_inj h),
                Finset.prod_image (fun _ _ _ _ h => hembL_inj h)]
              rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hembL_inj (congrArg Prod.fst h))
                (hembL_inj (congrArg Prod.snd h)))]
              have he01 : treeTreeEdge p (t + edge01.1.val) (τ edge01.1)
                  (t + edge01.2.val) (τ edge01.2) =
                  entryWt p (mulLeft p k hmul) q.val (τL ⟨0, by omega⟩) := by
                simp only [edge01, h0, treeTreeEdge, show 2 ≤ deg.val ∧ 1 ≤ q.val ∧
                  q.val < deg.val ∧ (p.lines k).op = .mul from ⟨by omega, hq1, by omega, hmul⟩,
                  Nat.add_zero, ↓reduceIte, τL]
                rfl
              have hEL_eq : (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * q.val - 1) × Fin (2 * q.val - 1) => ab.1 < ab.2),
                  (C (treeTreeEdge p (t + (embL ab.1).val) (τ (embL ab.1))
                    (t + (embL ab.2).val) (τ (embL ab.2))) : MvPolynomial (Fin v) K)) =
                  ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * q.val - 1) × Fin (2 * q.val - 1) => ab.1 < ab.2),
                    (C (treeTreeEdge p (t + 1 + ab.1.val) (τL ab.1)
                      (t + 1 + ab.2.val) (τL ab.2)) : MvPolynomial (Fin v) K) := by
                refine Finset.prod_congr rfl fun ab _ => ?_
                simp only [embL, τL, ← Nat.add_assoc]
              have hXL : (∏ x : Fin (2 * q.val - 1),
                    (Sum.elim X (fun c => C c) (treeXProj (τ (embL x))) : MvPolynomial (Fin v) K)) =
                  ∏ a, Sum.elim X (fun c => C c) (treeXProj (τL a)) := rfl
              have hBL : (∏ x : Fin (2 * q.val - 1),
                    ∏ j : Fin M, (C (treeBoolEdge (τ (embL x)) j (e j)) : MvPolynomial (Fin v) K)) =
                  ∏ a, ∏ j, C (treeBoolEdge (τL a) j (e j)) := rfl
              rw [he01, hEL_eq, hXL, hBL]
              refine ⟨C (entryWt p w (r' + 2) (τ ⟨0, by omega⟩)) *
                (∏ x ∈ Finset.univ \ Finset.univ.image embL,
                  Sum.elim X (fun c => C c) (treeXProj (τ x))) *
                (∏ x ∈ Finset.univ \ Finset.univ.image embL,
                  ∏ j : Fin M, C (treeBoolEdge (τ x) j (e j))) *
                (∏ x ∈ ((Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) =>
                      ab.1 < ab.2)) \ insert edge01 edgesL,
                  C (treeTreeEdge p (t + x.1.val) (τ x.1) (t + x.2.val) (τ x.2))), ?_⟩
              ring
            obtain ⟨rest, hrest⟩ := hfac_eq
            rw [hrest, hL0, zero_mul]
          · have hR0 := ih (r' + 2 - q.val) (by omega) (by omega) (mulRight p k hmul)
              (t + 2 * q.val) τR hRnot
            let embR : Fin (2 * (r' + 2 - q.val) - 1) → Fin (2 * (r' + 2) - 1) :=
              fun a => ⟨2 * q.val + a.val, by omega⟩
            have hembR_inj : Function.Injective embR := fun _ _ h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp only [embR] at this; omega)
            let edge0R : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) :=
              (⟨0, by omega⟩, ⟨2 * q.val, by omega⟩)
            let edgesR : Finset (Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1)) :=
              ((Finset.univ ×ˢ Finset.univ).filter
                (fun ab : Fin (2 * (r' + 2 - q.val) - 1) × Fin (2 * (r' + 2 - q.val) - 1) =>
                  ab.1 < ab.2)).image (fun ab => (embR ab.1, embR ab.2))
            have h0R_not : edge0R ∉ edgesR := by
              intro hm; obtain ⟨ab, _, hab⟩ := Finset.mem_image.mp hm
              have := congrArg (fun x => x.1.val) hab; dsimp only [edge0R, embR] at this; omega
            have hsubE : insert edge0R edgesR ⊆
                (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 < ab.2) := by
              intro ab hab
              rcases Finset.mem_insert.mp hab with rfl | hmem
              · simp only [edge0R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and, Fin.lt_def]; omega
              · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hmem
                have hlt := (Finset.mem_filter.mp hcd).2
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                  Fin.lt_def, embR]; omega
            have hsubV : Finset.univ.image embR ⊆ Finset.univ := Finset.subset_univ _
            have hfac_eq : ∃ rest : MvPolynomial (Fin v) K,
                subtreeWeight p e w (r' + 2) t hr τ =
                  subtreeWeight p e (mulRight p k hmul) (r' + 2 - q.val) (t + 2 * q.val)
                    (by omega) τR * rest := by
              unfold subtreeWeight
              rw [hEdge_split (insert edge0R edgesR) hsubE, Finset.prod_insert h0R_not]
              rw [← Finset.prod_sdiff hsubV, ← Finset.prod_sdiff hsubV]
              rw [Finset.prod_image (fun _ _ _ _ h => hembR_inj h),
                Finset.prod_image (fun _ _ _ _ h => hembR_inj h)]
              rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hembR_inj (congrArg Prod.fst h))
                (hembR_inj (congrArg Prod.snd h)))]
              have h2q_ne : t + 2 * q.val ≠ t + 1 := by omega
              have he0R : treeTreeEdge p (t + edge0R.1.val) (τ edge0R.1)
                  (t + edge0R.2.val) (τ edge0R.2) =
                  entryWt p (mulRight p k hmul) (r' + 2 - q.val) (τR ⟨0, by omega⟩) := by
                simp only [edge0R, h0, treeTreeEdge, Nat.add_zero, h2q_ne, ↓reduceIte, hdeg, τR]
                rw [dite_eq_left ⟨by omega, hq1, hqr, hmul⟩]
              have hER_eq : (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * (r' + 2 - q.val) - 1) × Fin (2 * (r' + 2 - q.val) - 1) =>
                      ab.1 < ab.2),
                  (C (treeTreeEdge p (t + (embR ab.1).val) (τ (embR ab.1))
                    (t + (embR ab.2).val) (τ (embR ab.2))) : MvPolynomial (Fin v) K)) =
                  ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * (r' + 2 - q.val) - 1) × Fin (2 * (r' + 2 - q.val) - 1) =>
                      ab.1 < ab.2),
                    (C (treeTreeEdge p (t + 2 * q.val + ab.1.val) (τR ab.1)
                      (t + 2 * q.val + ab.2.val) (τR ab.2)) : MvPolynomial (Fin v) K) := by
                refine Finset.prod_congr rfl fun ab _ => ?_
                simp only [embR, τR, ← Nat.add_assoc]
              have hXR : (∏ x : Fin (2 * (r' + 2 - q.val) - 1),
                    (Sum.elim X (fun c => C c) (treeXProj (τ (embR x))) : MvPolynomial (Fin v) K)) =
                  ∏ a, Sum.elim X (fun c => C c) (treeXProj (τR a)) := rfl
              have hBR : (∏ x : Fin (2 * (r' + 2 - q.val) - 1),
                    ∏ j : Fin M, (C (treeBoolEdge (τ (embR x)) j (e j)) : MvPolynomial (Fin v) K)) =
                  ∏ a, ∏ j, C (treeBoolEdge (τR a) j (e j)) := rfl
              rw [he0R, hER_eq, hXR, hBR]
              refine ⟨C (entryWt p w (r' + 2) (τ ⟨0, by omega⟩)) *
                (∏ x ∈ Finset.univ \ Finset.univ.image embR,
                  Sum.elim X (fun c => C c) (treeXProj (τ x))) *
                (∏ x ∈ Finset.univ \ Finset.univ.image embR,
                  ∏ j : Fin M, C (treeBoolEdge (τ x) j (e j))) *
                (∏ x ∈ ((Finset.univ ×ˢ Finset.univ).filter
                    (fun ab : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) =>
                      ab.1 < ab.2)) \ insert edge0R edgesR,
                  C (treeTreeEdge p (t + x.1.val) (τ x.1) (t + x.2.val) (τ x.2))), ?_⟩
              ring
            obtain ⟨rest, hrest⟩ := hfac_eq
            rw [hrest, hR0, zero_mul]
        · have h0' : entryWt p w (r' + 2) (.node k deg q) = 0 := by
            simp only [entryWt, show r' + 2 ≠ 1 by omega, ↓reduceIte, hcond, ↓reduceIte]
          rw [subtreeWeight, h0, h0', map_zero, zero_mul, zero_mul, zero_mul]

/-- Key inductive identity: summing `subtreeWeight` over all tree configurations on `2 * r - 1`
slots equals `projection (booleanAssignment e)` of the degree-`r` homogeneous component of wire
`w`. -/
theorem sum_subtreeWeight_eq_homogeneous {v M s d : ℕ}
    (p : Program (arithSignature K) (v + M) s) (e : Fin M → Bool) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (_hrd : r ≤ d) (w : Wire (v + M) s) (t : ℕ),
      (∑ τ : Fin (2 * r - 1) → TreeV (v + M) s d, subtreeWeight p e w r t hr τ) =
        projection (booleanAssignment (K := K) e)
          (homPart r (p.trace (arithInterpretationWith K C) X w)) := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hrd w t
    match r with
    | 0 => omega
    | 1 =>
      rw [homogeneousComponent_trace_one p w, map_sum]
      let e1 : (Fin (2 * 1 - 1) → TreeV (v + M) s d) ≃ TreeV (v + M) s d :=
        { toFun := fun τ => τ ⟨0, by omega⟩
          invFun := fun u _ => u
          left_inv := fun τ => funext fun a => by
            dsimp only; congr 1; exact Fin.ext (by have := a.isLt; dsimp only; omega)
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e1.symm]
      have hzero_nonleaf : ∀ u : TreeV (v + M) s d,
          u ∉ Finset.univ.image TreeV.leaf → subtreeWeight p e w 1 t hr (e1.symm u) = 0 := by
        intro u hu
        refine subtreeWeight_eq_zero_of_not_valid p e 1 hr w t (e1.symm u) fun hval => ?_
        rw [ValidTree] at hval
        obtain ⟨i, hi⟩ := hval
        exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hzero_nonleaf u hu),
        Finset.sum_image (fun _ _ _ _ h => TreeV.leaf.inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hE_empty : ((Finset.univ ×ˢ Finset.univ).filter
          (fun ab : Fin (2 * 1 - 1) × Fin (2 * 1 - 1) => ab.1 < ab.2)) = ∅ := by
        ext ab; simp [Fin.lt_def]
      have huniv1 : (Finset.univ : Finset (Fin (2 * 1 - 1))) = {⟨0, by omega⟩} := by
        ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have := a.isLt; omega
      have he1s (a : Fin (2 * 1 - 1)) : e1.symm (TreeV.leaf i) a = TreeV.leaf i := rfl
      rw [subtreeWeight, hE_empty, Finset.prod_empty, mul_one, huniv1, Finset.prod_singleton,
        Finset.prod_singleton, he1s, map_mul, projection_C, projection_X, mul_assoc]
      simp only [entryWt, ↓reduceIte]
      congr 1
      by_cases hi : i.val < v
      · have hcast : i = Fin.castAdd M ⟨i.val, hi⟩ := Fin.ext rfl
        have hbool1 : (∏ j : Fin M, (C (treeBoolEdge (v := v) (M := M) (s := s) (d := d)
            (TreeV.leaf i) j (e j)) : MvPolynomial (Fin v) K)) = 1 :=
          Finset.prod_eq_one fun j _ => by
            simp only [treeBoolEdge, show ¬ (i.val = v + j.val ∧ e j = false) by omega,
              ↓reduceIte, map_one]
        rw [hbool1, mul_one, hcast, booleanAssignment, Fin.append_left]
        simp only [treeXProj, Fin.val_castAdd, hi, ↓reduceDIte, Sum.elim_inl]
      · let j₀ : Fin M := ⟨i.val - v, by omega⟩
        have hiv : i.val = v + j₀.val := by dsimp only [j₀]; omega
        have hnat : i = Fin.natAdd v j₀ := Fin.ext (by simp [Fin.natAdd, hiv])
        have hbool : (∏ j : Fin M, (C (treeBoolEdge (v := v) (M := M) (s := s) (d := d)
            (TreeV.leaf i) j (e j)) : MvPolynomial (Fin v) K)) = C (bif e j₀ then 1 else 0) := by
          rw [Finset.prod_eq_single j₀]
          · cases he : e j₀ <;> simp [treeBoolEdge, hiv]
          · intro j _ hne
            have hnev : i.val ≠ v + j.val := fun h => hne (Fin.ext (by dsimp only [j₀]; omega))
            simp [treeBoolEdge, hnev]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        rw [hbool, hnat, booleanAssignment, Fin.append_right]
        have hnotlt : ¬ (Fin.natAdd v j₀).val < v := by simp [Fin.natAdd]
        simp only [treeXProj, hnotlt, ↓reduceDIte, Sum.elim_inr, map_one, one_mul]
    | r' + 2 =>
      rw [homogeneousComponent_trace_ge_two p (r' + 2) (by omega) w, map_sum]
      let splitRoot : (Fin (2 * (r' + 2) - 1) → TreeV (v + M) s d) ≃
          TreeV (v + M) s d × (Fin (2 * (r' + 2) - 2) → TreeV (v + M) s d) :=
        { toFun := fun τ => (τ ⟨0, by omega⟩, fun a => τ ⟨1 + a.val, by omega⟩)
          invFun := fun ⟨u, tail⟩ a => if h : a.val = 0 then u else tail ⟨a.val - 1, by omega⟩
          left_inv := fun τ => by
            funext a; dsimp only; split_ifs with h
            · congr 1; exact Fin.ext h.symm
            · congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨u, tail⟩ => by
            refine Prod.ext (by simp) (funext fun a => by simp) }
      rw [← Equiv.sum_comp splitRoot.symm, Fintype.sum_prod_type]
      let validRoots : Finset (TreeV (v + M) s d) :=
        ((Finset.univ : Finset (Fin s)) ×ˢ Finset.Ico 1 (r' + 2)).biUnion fun kq =>
          if h : (p.lines kq.1).op = .mul ∧ kq.2 < d then
            {TreeV.node kq.1 ⟨r' + 2, by omega⟩ ⟨kq.2, h.2⟩}
          else ∅
      have hzero_root : ∀ u : TreeV (v + M) s d, u ∉ validRoots →
          ∑ tail : Fin (2 * (r' + 2) - 2) → TreeV (v + M) s d,
            subtreeWeight p e w (r' + 2) t hr (splitRoot.symm (u, tail)) = 0 := by
        intro u hu
        refine Finset.sum_eq_zero fun tail _ => ?_
        refine subtreeWeight_eq_zero_of_not_valid p e (r' + 2) hr w t _ fun hval => ?_
        rw [ValidTree] at hval
        obtain ⟨k, deg, q, hq1, hqr, hdeg, hmul, hτ0, _, _⟩ := hval
        change u = .node k deg q at hτ0
        apply hu
        rw [Finset.mem_biUnion]
        refine ⟨(k, q.val),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hq1, hqr⟩⟩, ?_⟩
        simp only [hmul, q.isLt, and_self, ↓reduceDIte, Finset.mem_singleton]
        rw [hτ0]
        congr 1
        exact Fin.ext hdeg
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hzero_root u hu)]
      have hdisj_vr : Set.PairwiseDisjoint
          (↑((Finset.univ : Finset (Fin s)) ×ˢ Finset.Ico 1 (r' + 2)))
          (fun kq : Fin s × ℕ =>
            if h : (p.lines kq.1).op = .mul ∧ kq.2 < d then
              ({TreeV.node kq.1 ⟨r' + 2, by omega⟩ ⟨kq.2, h.2⟩} : Finset (TreeV (v + M) s d))
            else ∅) := by
        intro a _ b _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        split_ifs at hu1 with ha
        · split_ifs at hu2 with hb
          · rw [Finset.mem_singleton] at hu1 hu2
            have heq := hu1.symm.trans hu2
            obtain ⟨h1, _, h3⟩ := TreeV.node.inj heq
            exact hne (Prod.ext h1 (congrArg Fin.val h3))
          · simp at hu2
        · simp at hu1
      rw [Finset.sum_biUnion hdisj_vr, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hmul
      · rw [map_mul, projection_C, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        have hqr : q < r' + 2 := (Finset.mem_Ico.mp hq).2
        have hqd : q < d := by omega
        simp only [hmul, hqd, and_self, ↓reduceDIte, Finset.sum_singleton, map_mul]
        rw [← ih q (by omega) hq1 (by omega) (mulLeft p k hmul) (t + 1),
          ← ih (r' + 2 - q) (by omega) (by omega) (by omega) (mulRight p k hmul) (t + 2 * q)]
        let splitLR : (Fin (2 * (r' + 2) - 2) → TreeV (v + M) s d) ≃
            (Fin (2 * q - 1) → TreeV (v + M) s d) ×
            (Fin (2 * (r' + 2 - q) - 1) → TreeV (v + M) s d) :=
          { toFun := fun tail =>
              (fun a => tail ⟨a.val, by omega⟩, fun a => tail ⟨2 * q - 1 + a.val, by omega⟩)
            invFun := fun ⟨τL, τR⟩ a =>
              if h : a.val < 2 * q - 1 then τL ⟨a.val, h⟩ else τR ⟨a.val - (2 * q - 1), by omega⟩
            left_inv := fun tail => by
              funext a; dsimp only; split_ifs with h
              · rfl
              · congr 1; exact Fin.ext (by dsimp only; omega)
            right_inv := fun ⟨τL, τR⟩ => by
              refine Prod.ext (funext fun a => by simp [a.isLt])
                (funext fun a => by
                  dsimp only
                  have hnot : ¬ 2 * q - 1 + a.val < 2 * q - 1 := by omega
                  simp only [hnot, ↓reduceDIte]
                  congr 1; exact Fin.ext (by dsimp only; omega)) }
        rw [← Equiv.sum_comp splitLR.symm, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τL _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τR _ => ?_
        let τ := splitRoot.symm (TreeV.node k ⟨r' + 2, by omega⟩ ⟨q, hqd⟩, splitLR.symm (τL, τR))
        by_cases hvalid : ValidTree p q τL ∧ ValidTree p (r' + 2 - q) τR
        · have hL_b := validTree_bounds p q τL hvalid.1
          let embL : Fin (2 * q - 1) → Fin (2 * (r' + 2) - 1) := fun a => ⟨1 + a.val, by omega⟩
          let embR : Fin (2 * (r' + 2 - q) - 1) → Fin (2 * (r' + 2) - 1) :=
            fun a => ⟨2 * q + a.val, by omega⟩
          have hτ0 : τ ⟨0, by omega⟩ = .node k ⟨r' + 2, by omega⟩ ⟨q, hqd⟩ := by
            simp [τ, splitRoot]
          have hτL (a : Fin (2 * q - 1)) : τ (embL a) = τL a := by
            simp [τ, splitRoot, splitLR, embL, a.isLt]
          have hτR (a : Fin (2 * (r' + 2 - q) - 1)) : τ (embR a) = τR a := by
            simp only [τ, splitRoot, splitLR, embR, Equiv.coe_fn_symm_mk]
            have hne0 : 2 * q + a.val ≠ 0 := by omega
            have hnotL : ¬ (2 * q + a.val - 1 < 2 * q - 1) := by omega
            simp only [hne0, ↓reduceDIte, hnotL]
            congr 1; exact Fin.ext (by dsimp only; omega)
          have hentry : entryWt p w (r' + 2) (τ ⟨0, by omega⟩) = linWt p w (.gate k) := by
            rw [hτ0]
            simp [entryWt, show r' + 2 ≠ 1 by omega, hq1, hqr, hmul]
          have hpartV (F : Fin (2 * (r' + 2) - 1) → MvPolynomial (Fin v) K) :
              (∏ a : Fin (2 * (r' + 2) - 1), F a) =
                F ⟨0, by omega⟩ * (∏ a : Fin (2 * q - 1), F (embL a)) *
                (∏ a : Fin (2 * (r' + 2 - q) - 1), F (embR a)) := by
            let s0 : Finset (Fin (2 * (r' + 2) - 1)) := {⟨0, by omega⟩}
            let sL : Finset (Fin (2 * (r' + 2) - 1)) := Finset.univ.image embL
            let sR : Finset (Fin (2 * (r' + 2) - 1)) := Finset.univ.image embR
            have hd0L : Disjoint s0 sL := by
              rw [Finset.disjoint_singleton_left, Finset.mem_image]
              rintro ⟨a, _, ha⟩; have := congrArg Fin.val ha; dsimp only [embL] at this; omega
            have hd0R : Disjoint s0 sR := by
              rw [Finset.disjoint_singleton_left, Finset.mem_image]
              rintro ⟨a, _, ha⟩; have := congrArg Fin.val ha; dsimp only [embR] at this; omega
            have hdLR : Disjoint sL sR := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
              obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
              have := congrArg Fin.val hb; dsimp only [embL, embR] at this; omega
            have hun : s0 ∪ sL ∪ sR = Finset.univ := by
              ext a; simp only [s0, sL, sR, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and, iff_true]
              by_cases h0 : a.val = 0
              · exact Or.inl (Or.inl (Fin.ext h0))
              · by_cases hL : a.val < 2 * q
                · exact Or.inl (Or.inr ⟨⟨a.val -
                  1, by omega⟩, Fin.ext (by dsimp only [embL]; omega)⟩)
                · exact Or.inr ⟨⟨a.val - 2 * q, by omega⟩, Fin.ext (by dsimp only [embR]; omega)⟩
            rw [← hun, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd0R, hdLR⟩),
              Finset.prod_union hd0L, Finset.prod_singleton,
              Finset.prod_image (fun _ _ _ _ h => Fin.ext (by
                have := congrArg Fin.val h; dsimp only [embL] at this; omega)),
              Finset.prod_image (fun _ _ _ _ h => Fin.ext (by
                have := congrArg Fin.val h; dsimp only [embR] at this; omega))]
          have hX_split := hpartV (fun a => Sum.elim X (fun c => C c) (treeXProj (τ a)))
          have hB_split := hpartV (fun a => ∏ j : Fin M, C (treeBoolEdge (τ a) j (e j)))
          have hX0 : (Sum.elim X (fun c => C c) (treeXProj (τ ⟨0, by omega⟩)) :
              MvPolynomial (Fin v) K) = 1 := by
            rw [hτ0]; simp [treeXProj]
          have hB0 : (∏ j : Fin M, (C (treeBoolEdge (τ ⟨0, by omega⟩) j (e j)) :
              MvPolynomial (Fin v) K)) = 1 :=
            Finset.prod_eq_one fun j _ => by rw [hτ0]; simp [treeBoolEdge]
          let allE := (Finset.univ ×ˢ Finset.univ).filter
            (fun ab : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) => ab.1 < ab.2)
          let e01 : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) :=
            (⟨0, by omega⟩, ⟨1, by omega⟩)
          let e0R : Fin (2 * (r' + 2) - 1) × Fin (2 * (r' + 2) - 1) :=
            (⟨0, by omega⟩, ⟨2 * q, by omega⟩)
          let eL := ((Finset.univ ×ˢ Finset.univ).filter
            (fun ab : Fin (2 * q - 1) × Fin (2 * q - 1) => ab.1 < ab.2)).image
            (fun ab => (embL ab.1, embL ab.2))
          let eR := ((Finset.univ ×ˢ Finset.univ).filter
            (fun ab : Fin (2 * (r' + 2 - q) - 1) × Fin (2 * (r' + 2 - q) - 1) => ab.1 < ab.2)).image
            (fun ab => (embR ab.1, embR ab.2))
          let coreE := ({e01, e0R} : Finset _) ∪ eL ∪ eR
          have hcore_sub : coreE ⊆ allE := by
            intro ab hab
            simp only [coreE, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hab
            rcases hab with ((rfl | rfl) | hmem) | hmem
            · simp [allE, e01]
            · simp only [allE, e0R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and, Fin.lt_def]; omega
            · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hmem
              have hlt := (Finset.mem_filter.mp hcd).2
              simp only [allE, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                Fin.lt_def, embL]; omega
            · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hmem
              have hlt := (Finset.mem_filter.mp hcd).2
              simp only [allE, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                Fin.lt_def, embR]; omega
          have hrest_one : ∀ ab ∈ allE, ab ∉ coreE →
              C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) =
                (1 : MvPolynomial (Fin v) K) := by
            intro ab hab hnot
            have hlt : ab.1.val < ab.2.val := (Finset.mem_filter.mp hab).2
            by_cases ha0 : ab.1.val = 0
            · have ha : ab.1 = ⟨0, by omega⟩ := Fin.ext ha0
              have hne1 : ab.2.val ≠ 1 := fun h => hnot (Finset.mem_union_left _
                (Finset.mem_union_left _ (by
                  have : ab = e01 := Prod.ext ha (Fin.ext h); simp [this])))
              have hne2q : ab.2.val ≠ 2 * q := fun h => hnot (Finset.mem_union_left _
                (Finset.mem_union_left _ (by
                  have : ab = e0R := Prod.ext ha (Fin.ext h); simp [this])))
              rw [ha, hτ0]
              simp only [treeTreeEdge, Nat.add_zero, show t + ab.2.val ≠ t + 1 by omega,
                show t + ab.2.val ≠ t + 2 * q by omega, ↓reduceIte]
              rw [dite_eq_left ⟨by omega, hq1, hqr, hmul⟩, map_one]
            · by_cases haL : ab.1.val < 2 * q
              · have hbR : 2 * q ≤ ab.2.val := by
                  by_contra hbL
                  push Not at hbL
                  apply hnot
                  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  refine Finset.mem_image.mpr
                    ⟨(⟨ab.1.val - 1, by omega⟩, ⟨ab.2.val - 1, by omega⟩),
                      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
                        Finset.mem_univ _⟩,
                        by simp only [Fin.lt_def]; omega⟩,
                      Prod.ext (Fin.ext (by dsimp only [embL]; omega))
                        (Fin.ext (by dsimp only [embL]; omega))⟩
                let a' : Fin (2 * q - 1) := ⟨ab.1.val - 1, by omega⟩
                have haeq : ab.1 = embL a' := Fin.ext (by dsimp only [embL, a']; omega)
                rw [haeq, hτL a']
                have hbnd := hL_b a'
                cases hu : τL a' with
                | bot => simp [treeTreeEdge]
                | dead => exact False.elim (hbnd.1 hu)
                | leaf _ => simp [treeTreeEdge]
                | node k' deg' q' =>
                  have hn := hbnd.2 k' deg' q' hu
                  have hne1 : t + ab.2.val ≠ t + (embL a').val + 1 := by
                    dsimp only [embL, a'] at hn ⊢; omega
                  have hne2 : t + ab.2.val ≠ t + (embL a').val + 2 * q'.val := by
                    dsimp only [embL, a'] at hn ⊢; omega
                  simp only [treeTreeEdge, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, and_self,
                    ↓reduceDIte, hne1, hne2, ↓reduceIte, map_one]
              · exfalso
                apply hnot
                refine Finset.mem_union_right _ ?_
                refine Finset.mem_image.mpr
                  ⟨(⟨ab.1.val - 2 * q, by omega⟩, ⟨ab.2.val - 2 * q, by omega⟩),
                    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
                      Finset.mem_univ _⟩,
                      by simp only [Fin.lt_def]; omega⟩,
                    Prod.ext (Fin.ext (by dsimp only [embR]; omega))
                      (Fin.ext (by dsimp only [embR]; omega))⟩
          have hd_0_L : Disjoint ({e01, e0R} : Finset _) eL := by
            rw [Finset.disjoint_left]; intro ab h1 h2
            obtain ⟨cd, _, rfl⟩ := Finset.mem_image.mp h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h <;>
              (have := congrArg (fun x => x.1.val) h; dsimp only [e01, e0R, embL] at this; omega)
          have hd_0_R : Disjoint ({e01, e0R} : Finset _) eR := by
            rw [Finset.disjoint_left]; intro ab h1 h2
            obtain ⟨cd, _, rfl⟩ := Finset.mem_image.mp h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h <;>
              (have := congrArg (fun x => x.1.val) h; dsimp only [e01, e0R, embR] at this; omega)
          have hd_L_R : Disjoint eL eR := by
            rw [Finset.disjoint_left]; intro ab h1 h2
            obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨c2, _, hc2⟩ := Finset.mem_image.mp h2
            have := congrArg (fun x => x.1.val) hc2; dsimp only [embL, embR] at this; omega
          have hne01R : e01 ≠ e0R := by
            intro h; have := congrArg (fun x => x.2.val) h; dsimp only [e01, e0R] at this; omega
          have hE_eq : (∏ ab ∈ allE,
                (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                  MvPolynomial (Fin v) K)) =
              C (entryWt p (mulLeft p k hmul) q (τL ⟨0, by omega⟩)) *
              C (entryWt p (mulRight p k hmul) (r' + 2 - q) (τR ⟨0, by omega⟩)) *
              (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * q - 1) × Fin (2 * q - 1) => ab.1 < ab.2),
                C (treeTreeEdge p (t + 1 + ab.1.val) (τL ab.1) (t + 1 + ab.2.val) (τL ab.2))) *
              (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * (r' + 2 - q) - 1) × Fin (2 * (r' + 2 - q) - 1) => ab.1 < ab.2),
                C (treeTreeEdge p (t + 2 * q + ab.1.val) (τR ab.1)
                  (t + 2 * q + ab.2.val) (τR ab.2))) := by
            rw [← Finset.prod_subset hcore_sub hrest_one]
            dsimp only [coreE]
            rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd_0_R, hd_L_R⟩),
              Finset.prod_union hd_0_L, Finset.prod_pair hne01R]
            have he01 : treeTreeEdge p (t + e01.1.val) (τ e01.1) (t + e01.2.val) (τ e01.2) =
                entryWt p (mulLeft p k hmul) q (τL ⟨0, by omega⟩) := by
              have h1eq : (⟨1, by omega⟩ : Fin (2 * (r' + 2) - 1)) = embL ⟨0, by omega⟩ :=
                Fin.ext (by simp [embL])
              simp only [e01, hτ0, h1eq, hτL, treeTreeEdge, Nat.add_zero, ↓reduceIte]
              rw [dite_eq_left ⟨by omega, hq1, hqr, hmul⟩]
            have he0R : treeTreeEdge p (t + e0R.1.val) (τ e0R.1) (t + e0R.2.val) (τ e0R.2) =
                entryWt p (mulRight p k hmul) (r' + 2 - q) (τR ⟨0, by omega⟩) := by
              have hReq : (⟨2 * q, by omega⟩ : Fin (2 * (r' + 2) - 1)) = embR ⟨0, by omega⟩ :=
                Fin.ext (by simp [embR])
              simp only [e0R, hτ0, hReq, hτR, treeTreeEdge, Nat.add_zero,
                show t + 2 * q ≠ t + 1 by omega, ↓reduceIte]
              rw [dite_eq_left ⟨by omega, hq1, hqr, hmul⟩]
            have hLprod : (∏ ab ∈ eL,
                  (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                    MvPolynomial (Fin v) K)) =
                ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * q - 1) × Fin (2 * q - 1) => ab.1 < ab.2),
                  C (treeTreeEdge p (t + 1 + ab.1.val) (τL ab.1) (t + 1 + ab.2.val) (τL ab.2)) := by
              rw [Finset.prod_image (fun a _ b _ h => Prod.ext
                (Fin.ext (by
                  have h1 := congrArg (fun x => x.1.val) h
                  dsimp only [embL] at h1; omega))
                (Fin.ext (by
                  have h2 := congrArg (fun x => x.2.val) h
                  dsimp only [embL] at h2; omega)))]
              refine Finset.prod_congr rfl fun ab _ => ?_
              rw [hτL, hτL]; simp only [embL, ← Nat.add_assoc]
            have hRprod : (∏ ab ∈ eR,
                  (C (treeTreeEdge p (t + ab.1.val) (τ ab.1) (t + ab.2.val) (τ ab.2)) :
                    MvPolynomial (Fin v) K)) =
                ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                  (fun ab : Fin (2 * (r' + 2 - q) - 1) × Fin (2 * (r' + 2 - q) - 1) => ab.1 < ab.2),
                  C (treeTreeEdge p (t + 2 * q + ab.1.val) (τR ab.1)
                    (t + 2 * q + ab.2.val) (τR ab.2)) := by
              rw [Finset.prod_image (fun a _ b _ h => Prod.ext
                (Fin.ext (by
                  have h1 := congrArg (fun x => x.1.val) h
                  dsimp only [embR] at h1; omega))
                (Fin.ext (by
                  have h2 := congrArg (fun x => x.2.val) h
                  dsimp only [embR] at h2; omega)))]
              refine Finset.prod_congr rfl fun ab _ => ?_
              rw [hτR, hτR]; simp only [embR, ← Nat.add_assoc]
            rw [he01, he0R, hLprod, hRprod]
          change subtreeWeight p e w (r' + 2) t hr τ = _
          unfold subtreeWeight
          rw [hentry, hX_split, hX0, one_mul, hB_split, hB0, one_mul]
          have hXL : (∏ a : Fin (2 * q - 1),
                (Sum.elim X (fun c => C c) (treeXProj (τ (embL a))) : MvPolynomial (Fin v) K)) =
              ∏ a : Fin (2 * q - 1), Sum.elim X (fun c => C c) (treeXProj (τL a)) :=
            Finset.prod_congr rfl fun a _ => by rw [hτL]
          have hXR : (∏ a : Fin (2 * (r' + 2 - q) - 1),
                (Sum.elim X (fun c => C c) (treeXProj (τ (embR a))) : MvPolynomial (Fin v) K)) =
              ∏ a : Fin (2 * (r' + 2 - q) - 1), Sum.elim X (fun c => C c) (treeXProj (τR a)) :=
            Finset.prod_congr rfl fun a _ => by rw [hτR]
          have hBL : (∏ a : Fin (2 * q - 1),
                ∏ j : Fin M, (C (treeBoolEdge (τ (embL a)) j (e j)) : MvPolynomial (Fin v) K)) =
              ∏ a : Fin (2 * q - 1), ∏ j : Fin M, C (treeBoolEdge (τL a) j (e j)) :=
            Finset.prod_congr rfl fun a _ => by rw [hτL]
          have hBR : (∏ a : Fin (2 * (r' + 2 - q) - 1),
                ∏ j : Fin M, (C (treeBoolEdge (τ (embR a)) j (e j)) : MvPolynomial (Fin v) K)) =
              ∏ a : Fin (2 * (r' + 2 - q) - 1), ∏ j : Fin M, C (treeBoolEdge (τR a) j (e j)) :=
            Finset.prod_congr rfl fun a _ => by rw [hτR]
          rw [hXL, hXR, hBL, hBR, hE_eq]
          ring
        · rw [not_and_or] at hvalid
          have hτ_not : ¬ ValidTree p (r' + 2) τ := by
            intro hv
            rw [ValidTree] at hv
            obtain ⟨k', deg', q', _, _, _, _, h0', hL', hR'⟩ := hv
            have hτ0 : τ ⟨0, by omega⟩ = .node k ⟨r' + 2, by omega⟩ ⟨q, hqd⟩ := by
              simp [τ, splitRoot]
            rw [hτ0] at h0'
            obtain ⟨rfl, _, rfl⟩ := TreeV.node.inj h0'
            have hLeq : (fun a : Fin (2 * q - 1) => τ ⟨1 + a.val, by omega⟩) = τL :=
              funext fun a => by
                simp [τ, splitRoot, splitLR, a.isLt]
            have hReq : (fun a : Fin (2 * (r' + 2 - q) - 1) => τ ⟨2 * q + a.val, by omega⟩) = τR :=
              funext fun a => by
                simp only [τ, splitRoot, splitLR, Equiv.coe_fn_symm_mk]
                have hne0 : 2 * q + a.val ≠ 0 := by omega
                have hnotL : ¬ (2 * q + a.val - 1 < 2 * q - 1) := by omega
                simp only [hne0, ↓reduceDIte, hnotL]
                congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hLeq] at hL'; rw [hReq] at hR'
            rcases hvalid with hLn | hRn
            · exact hLn hL'
            · exact hRn hR'
          rw [subtreeWeight_eq_zero_of_not_valid p e (r' + 2) hr w t τ hτ_not]
          rcases hvalid with hLn | hRn
          · rw [subtreeWeight_eq_zero_of_not_valid p e q hq1 (mulLeft p k hmul) (t + 1) τL hLn,
              zero_mul, mul_zero]
          · rw [subtreeWeight_eq_zero_of_not_valid p e (r' + 2 - q) (by omega)
              (mulRight p k hmul) (t + 2 * q) τR hRn, mul_zero, mul_zero]
      · simp only [hmul, false_and, ↓reduceDIte, Finset.sum_empty, Finset.sum_const_zero,
          map_zero]

end CliqueParseTree

end CslibFrontier.Computability.Circuit.Arithmetic
