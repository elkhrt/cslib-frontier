/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.UniversalPairing
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Syntactic multilinear formulas, balanced product decompositions, and superpolynomial lower bounds

This module proves the balanced log-product decomposition theorem for syntactically multilinear
arithmetic formulas, the hypergeometric anticoncentration bound for disjoint blocks under
balanced variable partitions, the resulting superpolynomial lower bound against syntactically
multilinear formulas computing any polynomial that achieves full partial-derivative matrix rank
under every balanced partition, and the unconditional strict separation
`MultilinearNC1 K ⊂ MultilinearNC2 K` over every field `K`.

## Main definitions

* `Cslib.Circuits.Arithmetic.weightX`: the number of distinct `X`-variables occurring syntactically
  in a formula.
* `Cslib.Circuits.Arithmetic.IsLogChain`: inductive witness that a list of factor variable sets
  arises by balanced `(1/3, 2/3)` peeling steps and variable drops.
* `Cslib.Circuits.Arithmetic.BalancedProduct`: a product of variable-disjoint multilinear
  polynomials equipped with a balanced log-product chain witness.
* `Cslib.Circuits.Arithmetic.examplePairingFormula`, `Cslib.Circuits.Arithmetic.singleVarFamily`:
  concrete non-vacuity witnesses for syntactic multilinearity, full matrix rank, and
  `MultilinearNC1`.

## Main results

* `Cslib.Circuits.Arithmetic.Formula.exists_balanced_cut`: single balanced `(1/3, 2/3)`
  subformula cut `F = F₀ + Fp * v`.
* `Cslib.Circuits.Arithmetic.Formula.IsSyntacticMultilinear.exists_logProduct_decomp`: every
  syntactically multilinear formula of size `S = F.nodeCount` is a sum of at most `S` balanced
  products of variable-disjoint multilinear polynomials.
* `Cslib.Circuits.Arithmetic.choose_sq_mul_succ_le_four_pow`: exact binomial bound
  `(v + 1) * Nat.choose v a ^ 2 ≤ 4 ^ v`.
* `Cslib.Circuits.Arithmetic.card_lowImbalance_partitions_mul_pow_le`: hypergeometric
  anticoncentration bound for `r` pairwise disjoint large blocks under balanced partitions.
* `Cslib.Circuits.Arithmetic.Formula.IsSyntacticMultilinear.exists_low_rank_partition`,
  `Cslib.Circuits.Arithmetic.Formula.IsSyntacticMultilinear.lowerBound_of_fullRank`,
  `Cslib.Circuits.Arithmetic.Formula.IsSyntacticMultilinear.eventually_superpoly_of_fullRank`:
  non-asymptotic and superpolynomial (`2 ^ ((Nat.log 2 m) ^ 2 / 32)`) lower bounds against
  syntactically multilinear formulas.
* `Cslib.Circuits.Arithmetic.universalPairing_formula_lowerBound`,
  `Cslib.Circuits.Arithmetic.universalPairing_eventually_superpoly_vars`,
  `Cslib.Circuits.Arithmetic.universalPairingFamily_not_mem_multilinearFormulaPoly`,
  `Cslib.Circuits.Arithmetic.universalPairingFamily_not_mem_multilinearNC1`,
  `Cslib.Circuits.Arithmetic.multilinearNC1_ssubset_multilinearNC2`: superpolynomial formula lower
  bounds and unconditional strict separation `MultilinearNC1 K ⊂ MultilinearNC2 K` over every
  field `K`.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Filter

universe u

/-! ### Balanced log-product decomposition of syntactically multilinear formulas -/

section LogProductDecomp

variable {K : Type u} {n : ℕ}

/-- The number of distinct variables from `X` appearing syntactically in `F`. -/
def weightX {σ : Signature} (X : Finset (Fin n)) (F : Formula σ n) : ℕ :=
  (F.varSet ∩ X).card

/-- A formula's `X`-weight is at most its number of `X`-leaves. -/
theorem weightX_le_leafSizeIn {σ : Signature} (X : Finset (Fin n)) (F : Formula σ n) :
    weightX X F ≤ F.leafSizeIn X :=
  Formula.card_varSet_inter_le_leafSizeIn X F

/-- An input leaf has `X`-weight at most `1`. -/
theorem weightX_input_le_one {σ : Signature} (X : Finset (Fin n)) (i : Fin n) :
    weightX X (Formula.input i : Formula σ n) ≤ 1 := by
  unfold weightX
  exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)

/-- A constant gate has `X`-weight `0`. -/
@[simp] theorem weightX_const (X : Finset (Fin n)) (c : K)
    (args : Fin 0 → Formula (arithSignature K) n) :
    weightX X (Formula.gate (σ := arithSignature K) (ArithOp.const c) args) = 0 := by
  simp [weightX]

/-- Single balanced cut below a threshold `T`: for any syntactically multilinear formula `F` with
`1 ≤ T < weightX X F`, there exist syntactically multilinear formulas `F₀`, `Fp`, `v` such that
`F = F₀ + Fp * v`, `weightX X v ≤ T < 2 * weightX X v`, `Fp` and `v` have disjoint variable sets
inside `F.varSet`, and `F₀.leafSizeIn X + v.leafSizeIn X ≤ F.leafSizeIn X` with
`0 < v.leafSizeIn X < F.leafSizeIn X`. -/
private theorem exists_balanced_cut_below [CommSemiring K] (X : Finset (Fin n)) {T : ℕ}
    (hT1 : 1 ≤ T) :
    ∀ F : Formula (arithSignature K) n, F.IsSyntacticMultilinear → T < weightX X F →
      ∃ F₀ Fp v : Formula (arithSignature K) n,
        F₀.IsSyntacticMultilinear ∧ Fp.IsSyntacticMultilinear ∧ v.IsSyntacticMultilinear ∧
        F.arithPoly = F₀.arithPoly + Fp.arithPoly * v.arithPoly ∧
        weightX X v ≤ T ∧ T < 2 * weightX X v ∧
        Disjoint Fp.varSet v.varSet ∧
        Fp.varSet ∪ v.varSet ⊆ F.varSet ∧
        F₀.varSet ⊆ F.varSet ∧
        F₀.leafSizeIn X + v.leafSizeIn X ≤ F.leafSizeIn X ∧
        0 < v.leafSizeIn X ∧ v.leafSizeIn X < F.leafSizeIn X := by
  intro F hF hTF
  induction F with
  | input i =>
    have := weightX_input_le_one (σ := arithSignature K) X i
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      have := weightX_const X c args
      omega
    | add =>
      obtain ⟨h0, h1⟩ := hF
      have hsub : weightX X (Formula.gate (σ := arithSignature K) ArithOp.add args) ≤
          weightX X (args 0) + weightX X (args 1) := by
        unfold weightX
        rw [Formula.varSet_add, Finset.union_inter_distrib_right]
        exact Finset.card_union_le _ _
      have hleaf : (Formula.gate (σ := arithSignature K) ArithOp.add args).leafSizeIn X =
          (args 0).leafSizeIn X + (args 1).leafSizeIn X := by
        simp [Formula.leafSizeIn_gate, Fin.sum_univ_two]
      by_cases hcmp : weightX X (args 1) ≤ weightX X (args 0)
      · have h2 : T < 2 * weightX X (args 0) := by omega
        by_cases hle : weightX X (args 0) ≤ T
        · have hpos1 : 0 < weightX X (args 1) := by omega
          have hleaf1 : 0 < (args 1).leafSizeIn X :=
            lt_of_lt_of_le hpos1 (weightX_le_leafSizeIn X (args 1))
          have hleaf0 : 0 < (args 0).leafSizeIn X :=
            lt_of_lt_of_le (by omega) (weightX_le_leafSizeIn X (args 0))
          refine ⟨args 1, Formula.gate (σ := arithSignature K) (.const 1) Fin.elim0, args 0,
            h1, trivial, h0, ?_, hle, h2, by simp, ?_, ?_, ?_, hleaf0, ?_⟩
          · simp [Formula.arithPoly_add, add_comm]
          · rw [Formula.varSet_const, Finset.empty_union, Formula.varSet_add]
            exact Finset.subset_union_left
          · rw [Formula.varSet_add]
            exact Finset.subset_union_right
          · rw [hleaf]; omega
          · rw [hleaf]; omega
        · obtain ⟨A₀, Ap, v, hA₀, hAp, hv, hpoly, hvle, hv2, hdisj, hsub0, hsubA₀,
            hleafSum, hvpos, hvlt⟩ := ih 0 h0 (by omega)
          let F₀ : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.add ![A₀, args 1]
          have hF₀ml : F₀.IsSyntacticMultilinear := ⟨hA₀, h1⟩
          have hF₀poly : F₀.arithPoly = A₀.arithPoly + (args 1).arithPoly := rfl
          have hF₀var : F₀.varSet = A₀.varSet ∪ (args 1).varSet :=
            Formula.varSet_add ![A₀, args 1]
          have hF₀leaf : F₀.leafSizeIn X = A₀.leafSizeIn X + (args 1).leafSizeIn X := by
            simp [F₀, Formula.leafSizeIn_gate, Fin.sum_univ_two]
          refine ⟨F₀, Ap, v, hF₀ml, hAp, hv, ?_, hvle, hv2, hdisj, ?_, ?_, ?_, hvpos, ?_⟩
          · rw [Formula.arithPoly_add, hpoly, hF₀poly]
            ring
          · rw [Formula.varSet_add]
            exact hsub0.trans Finset.subset_union_left
          · rw [hF₀var, Formula.varSet_add]
            exact Finset.union_subset_union_left hsubA₀
          · rw [hF₀leaf, hleaf]; omega
          · rw [hleaf]; omega
      · have h2 : T < 2 * weightX X (args 1) := by omega
        by_cases hle : weightX X (args 1) ≤ T
        · have hpos0 : 0 < weightX X (args 0) := by omega
          have hleaf0 : 0 < (args 0).leafSizeIn X :=
            lt_of_lt_of_le hpos0 (weightX_le_leafSizeIn X (args 0))
          have hleaf1 : 0 < (args 1).leafSizeIn X :=
            lt_of_lt_of_le (by omega) (weightX_le_leafSizeIn X (args 1))
          refine ⟨args 0, Formula.gate (σ := arithSignature K) (.const 1) Fin.elim0, args 1,
            h0, trivial, h1, ?_, hle, h2, by simp, ?_, ?_, ?_, hleaf1, ?_⟩
          · simp [Formula.arithPoly_add]
          · rw [Formula.varSet_const, Finset.empty_union, Formula.varSet_add]
            exact Finset.subset_union_right
          · rw [Formula.varSet_add]
            exact Finset.subset_union_left
          · rw [hleaf]
          · rw [hleaf]; omega
        · obtain ⟨A₀, Ap, v, hA₀, hAp, hv, hpoly, hvle, hv2, hdisj, hsub1, hsubA₀,
            hleafSum, hvpos, hvlt⟩ := ih 1 h1 (by omega)
          let F₀ : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.add ![args 0, A₀]
          have hF₀ml : F₀.IsSyntacticMultilinear := ⟨h0, hA₀⟩
          have hF₀poly : F₀.arithPoly = (args 0).arithPoly + A₀.arithPoly := rfl
          have hF₀var : F₀.varSet = (args 0).varSet ∪ A₀.varSet :=
            Formula.varSet_add ![args 0, A₀]
          have hF₀leaf : F₀.leafSizeIn X = (args 0).leafSizeIn X + A₀.leafSizeIn X := by
            simp [F₀, Formula.leafSizeIn_gate, Fin.sum_univ_two]
          refine ⟨F₀, Ap, v, hF₀ml, hAp, hv, ?_, hvle, hv2, hdisj, ?_, ?_, ?_, hvpos, ?_⟩
          · rw [Formula.arithPoly_add, hpoly, hF₀poly]
            ring
          · rw [Formula.varSet_add]
            exact hsub1.trans Finset.subset_union_right
          · rw [hF₀var, Formula.varSet_add]
            exact Finset.union_subset_union_right hsubA₀
          · rw [hF₀leaf, hleaf]; omega
          · rw [hleaf]; omega
    | mul =>
      obtain ⟨h0, h1, hdisj01⟩ := hF
      have hsub : weightX X (Formula.gate (σ := arithSignature K) ArithOp.mul args) ≤
          weightX X (args 0) + weightX X (args 1) := by
        unfold weightX
        rw [Formula.varSet_mul, Finset.union_inter_distrib_right]
        exact Finset.card_union_le _ _
      have hleaf : (Formula.gate (σ := arithSignature K) ArithOp.mul args).leafSizeIn X =
          (args 0).leafSizeIn X + (args 1).leafSizeIn X := by
        simp [Formula.leafSizeIn_gate, Fin.sum_univ_two]
      by_cases hcmp : weightX X (args 1) ≤ weightX X (args 0)
      · have h2 : T < 2 * weightX X (args 0) := by omega
        by_cases hle : weightX X (args 0) ≤ T
        · have hpos1 : 0 < weightX X (args 1) := by omega
          have hleaf1 : 0 < (args 1).leafSizeIn X :=
            lt_of_lt_of_le hpos1 (weightX_le_leafSizeIn X (args 1))
          have hleaf0 : 0 < (args 0).leafSizeIn X :=
            lt_of_lt_of_le (by omega) (weightX_le_leafSizeIn X (args 0))
          refine ⟨Formula.gate (σ := arithSignature K) (.const 0) Fin.elim0, args 1, args 0,
            trivial, h1, h0, ?_, hle, h2, hdisj01.symm, ?_, by simp, ?_, hleaf0, ?_⟩
          · simp [Formula.arithPoly_mul, mul_comm]
          · rw [Formula.varSet_mul, Finset.union_comm]
          · rw [hleaf]; simp
          · rw [hleaf]; omega
        · obtain ⟨A₀, Ap, v, hA₀, hAp, hv, hpoly, hvle, hv2, hdisj, hsub0, hsubA₀,
            hleafSum, hvpos, hvlt⟩ := ih 0 h0 (by omega)
          have hAp_sub : Ap.varSet ⊆ (args 0).varSet :=
            Finset.subset_union_left.trans hsub0
          have hv_sub : v.varSet ⊆ (args 0).varSet :=
            Finset.subset_union_right.trans hsub0
          let F₀ : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.mul ![A₀, args 1]
          let Fp : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.mul ![Ap, args 1]
          have hF₀ml : F₀.IsSyntacticMultilinear :=
            ⟨hA₀, h1, hdisj01.mono_left hsubA₀⟩
          have hFpml : Fp.IsSyntacticMultilinear :=
            ⟨hAp, h1, hdisj01.mono_left hAp_sub⟩
          have hFpvar : Fp.varSet = Ap.varSet ∪ (args 1).varSet :=
            Formula.varSet_mul ![Ap, args 1]
          have hF₀var : F₀.varSet = A₀.varSet ∪ (args 1).varSet :=
            Formula.varSet_mul ![A₀, args 1]
          have hF₀leaf : F₀.leafSizeIn X = A₀.leafSizeIn X + (args 1).leafSizeIn X := by
            simp [F₀, Formula.leafSizeIn_gate, Fin.sum_univ_two]
          refine ⟨F₀, Fp, v, hF₀ml, hFpml, hv, ?_, hvle, hv2, ?_, ?_, ?_, ?_, hvpos, ?_⟩
          · change (args 0).arithPoly * (args 1).arithPoly =
              A₀.arithPoly * (args 1).arithPoly + (Ap.arithPoly * (args 1).arithPoly) * v.arithPoly
            rw [hpoly]
            ring
          · rw [hFpvar, Finset.disjoint_union_left]
            exact ⟨hdisj, (hdisj01.mono_left hv_sub).symm⟩
          · rw [hFpvar, Formula.varSet_mul]
            exact Finset.union_subset
              (Finset.union_subset (hAp_sub.trans Finset.subset_union_left)
                Finset.subset_union_right)
              (hv_sub.trans Finset.subset_union_left)
          · rw [hF₀var, Formula.varSet_mul]
            exact Finset.union_subset_union_left hsubA₀
          · rw [hF₀leaf, hleaf]; omega
          · rw [hleaf]; omega
      · have h2 : T < 2 * weightX X (args 1) := by omega
        by_cases hle : weightX X (args 1) ≤ T
        · have hpos0 : 0 < weightX X (args 0) := by omega
          have hleaf0 : 0 < (args 0).leafSizeIn X :=
            lt_of_lt_of_le hpos0 (weightX_le_leafSizeIn X (args 0))
          have hleaf1 : 0 < (args 1).leafSizeIn X :=
            lt_of_lt_of_le (by omega) (weightX_le_leafSizeIn X (args 1))
          refine ⟨Formula.gate (σ := arithSignature K) (.const 0) Fin.elim0, args 0, args 1,
            trivial, h0, h1, ?_, hle, h2, hdisj01, ?_, by simp, ?_, hleaf1, ?_⟩
          · simp [Formula.arithPoly_mul]
          · rw [Formula.varSet_mul]
          · rw [hleaf]; simp
          · rw [hleaf]; omega
        · obtain ⟨A₀, Ap, v, hA₀, hAp, hv, hpoly, hvle, hv2, hdisj, hsub1, hsubA₀,
            hleafSum, hvpos, hvlt⟩ := ih 1 h1 (by omega)
          have hAp_sub : Ap.varSet ⊆ (args 1).varSet :=
            Finset.subset_union_left.trans hsub1
          have hv_sub : v.varSet ⊆ (args 1).varSet :=
            Finset.subset_union_right.trans hsub1
          let F₀ : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.mul ![args 0, A₀]
          let Fp : Formula (arithSignature K) n :=
            Formula.gate (σ := arithSignature K) ArithOp.mul ![args 0, Ap]
          have hF₀ml : F₀.IsSyntacticMultilinear :=
            ⟨h0, hA₀, hdisj01.mono_right hsubA₀⟩
          have hFpml : Fp.IsSyntacticMultilinear :=
            ⟨h0, hAp, hdisj01.mono_right hAp_sub⟩
          have hFpvar : Fp.varSet = (args 0).varSet ∪ Ap.varSet :=
            Formula.varSet_mul ![args 0, Ap]
          have hF₀var : F₀.varSet = (args 0).varSet ∪ A₀.varSet :=
            Formula.varSet_mul ![args 0, A₀]
          have hF₀leaf : F₀.leafSizeIn X = (args 0).leafSizeIn X + A₀.leafSizeIn X := by
            simp [F₀, Formula.leafSizeIn_gate, Fin.sum_univ_two]
          refine ⟨F₀, Fp, v, hF₀ml, hFpml, hv, ?_, hvle, hv2, ?_, ?_, ?_, ?_, hvpos, ?_⟩
          · change (args 0).arithPoly * (args 1).arithPoly =
              (args 0).arithPoly * A₀.arithPoly + ((args 0).arithPoly * Ap.arithPoly) * v.arithPoly
            rw [hpoly]
            ring
          · rw [hFpvar, Finset.disjoint_union_left]
            exact ⟨hdisj01.mono_right hv_sub, hdisj⟩
          · rw [hFpvar, Formula.varSet_mul]
            exact Finset.union_subset
              (Finset.union_subset Finset.subset_union_left
                (hAp_sub.trans Finset.subset_union_right))
              (hv_sub.trans Finset.subset_union_right)
          · rw [hF₀var, Formula.varSet_mul]
            exact Finset.union_subset_union_right hsubA₀
          · rw [hF₀leaf, hleaf]; omega
          · rw [hleaf]; omega

/-- **Balanced subformula cut**: any syntactically multilinear formula `F` with `weightX X F ≥ 2`
splits as `F = F₀ + Fp * v` where `weightX X F < 3 * weightX X v` and
`3 * weightX X v ≤ 2 * weightX X F`. -/
theorem Formula.exists_balanced_cut [CommSemiring K] (X : Finset (Fin n))
    {F : Formula (arithSignature K) n} (hF : F.IsSyntacticMultilinear) (h2 : 2 ≤ weightX X F) :
    ∃ F₀ Fp v : Formula (arithSignature K) n,
      F₀.IsSyntacticMultilinear ∧ Fp.IsSyntacticMultilinear ∧ v.IsSyntacticMultilinear ∧
      F.arithPoly = F₀.arithPoly + Fp.arithPoly * v.arithPoly ∧
      weightX X F < 3 * weightX X v ∧ 3 * weightX X v ≤ 2 * weightX X F ∧
      Disjoint Fp.varSet v.varSet ∧
      Fp.varSet ∪ v.varSet ⊆ F.varSet ∧
      F₀.varSet ⊆ F.varSet ∧
      F₀.leafSizeIn X + v.leafSizeIn X ≤ F.leafSizeIn X ∧
      0 < v.leafSizeIn X ∧ v.leafSizeIn X < F.leafSizeIn X := by
  obtain ⟨F₀, Fp, v, hF₀, hFp, hv, hpoly, hvle, hv2, hdisj, hsub, hsub0, hleaf, hvpos, hvlt⟩ :=
    exists_balanced_cut_below X (T := 2 * weightX X F / 3) (by omega) F hF (by omega)
  exact ⟨F₀, Fp, v, hF₀, hFp, hv, hpoly, by omega, by omega, hdisj, hsub, hsub0, hleaf, hvpos, hvlt⟩

/-- A list of factor variable sets `Vs` forms a *balanced log-product chain* starting from
`X`-variable count `a` with `u` dropped `X`-variables. -/
inductive IsLogChain (X : Finset (Fin n)) : ℕ → ℕ → List (Finset (Fin n)) → Prop
  /-- Base case: a single factor containing at most one `X`-variable. -/
  | base {V : Finset (Fin n)} (hV : (V ∩ X).card ≤ 1) :
      IsLogChain X (V ∩ X).card 0 [V]
  /-- Drop step: discarding `d` variables of `X` (e.g., in an additive residual branch). -/
  | drop {a d u : ℕ} {Vs : List (Finset (Fin n))} (h : IsLogChain X a u Vs) :
      IsLogChain X (a + d) (u + d) Vs
  /-- Balanced peel step: peeling a disjoint factor `V`, reducing the remaining `X`-count from
  `a` to `a'` with `a / 3 < a' ≤ 2 * a / 3` and charging `m = a - |(V ∩ X)| - a'` to dropped
  variables. -/
  | peel {a a' m u : ℕ} {V : Finset (Fin n)} {Vs : List (Finset (Fin n))}
      (hlo : a < 3 * a') (hhi : 3 * a' ≤ 2 * a)
      (hbal : (V ∩ X).card + m + a' = a)
      (hrest : IsLogChain X a' u Vs) :
      IsLogChain X a (u + m) (V :: Vs)

/-- Exact variable-count conservation along a balanced log-product chain. -/
theorem IsLogChain.sum_card_add_dropped {X : Finset (Fin n)} {a u : ℕ}
    {Vs : List (Finset (Fin n))} (h : IsLogChain X a u Vs) :
    u + (Vs.map fun V => (V ∩ X).card).sum = a := by
  induction h with
  | base _ => simp
  | drop _ ih => omega
  | peel _ _ hbal _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Extracting `r` large balanced factors**: along a balanced log-product chain starting at
`X`-count `a` with at most `u ≤ Δ` dropped `X`-variables, if `2 * Δ ≤ s`, `1 ≤ s`, and
`4 ^ r * (6 * s) ≤ a - u`, then the chain contains a sublist of `r` factor sets each containing
at least `s` variables from `X`. -/
theorem IsLogChain.exists_sublist_large {X : Finset (Fin n)} {a u : ℕ}
    {Vs : List (Finset (Fin n))} (h : IsLogChain X a u Vs) :
    ∀ {r s Δ : ℕ}, u ≤ Δ → 2 * Δ ≤ s → 1 ≤ s → 4 ^ r * (6 * s) ≤ a - u →
      ∃ Ws : List (Finset (Fin n)), Ws.Sublist Vs ∧ Ws.length = r ∧
        ∀ W ∈ Ws, s ≤ (W ∩ X).card := by
  induction h with
  | base hV =>
    intro r s Δ _ _ hs hbound
    cases r with
    | zero => exact ⟨[], List.nil_sublist _, rfl, fun _ h => nomatch h⟩
    | succ r =>
      have hpow : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by omega)
      have : 4 ^ (r + 1) * (6 * s) ≥ 24 := by
        rw [pow_succ]
        nlinarith
      omega
  | drop h ih =>
    intro r s Δ hu hΔ hs hbound
    exact ih (by omega) hΔ hs (by omega)
  | @peel a a' m u V Vs hlo hhi hbal _ ih =>
    intro r s Δ hu hΔ hs hbound
    cases r with
    | zero => exact ⟨[], List.nil_sublist _, rfl, fun _ h => nomatch h⟩
    | succ r =>
      have hpow : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by omega)
      have ha_big : 4 * (4 ^ r * (6 * s)) ≤ a - (u + m) := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hbound
      have hV_large : s ≤ (V ∩ X).card := by
        have ha_le : 4 * (4 ^ r * (6 * s)) ≤ a := ha_big.trans (Nat.sub_le _ _)
        have h24 : 24 * s ≤ a := by nlinarith
        omega
      have ha'_bound : 4 ^ r * (6 * s) ≤ a' - u := by
        have h6s : 6 * s ≤ 4 ^ r * (6 * s) := Nat.le_mul_of_pos_left _ hpow
        omega
      obtain ⟨Ws, hsub, hlen, hlarge⟩ := ih (by omega) hΔ hs ha'_bound
      refine ⟨V :: Ws, List.Sublist.cons_cons V hsub, by simp [hlen], fun W hW => ?_⟩
      rcases List.mem_cons.mp hW with rfl | hW'
      · exact hV_large
      · exact hlarge W hW'

/-- A balanced product of variable-disjoint multilinear polynomials relative to `X`. -/
structure BalancedProduct (K : Type u) [CommSemiring K] (n : ℕ) (X : Finset (Fin n)) where
  /-- The list of `(variableSet, factor)` pairs. -/
  factors : List (Finset (Fin n) × MvPolynomial (Fin n) K)
  /-- Each factor is multilinear on its declared variable set. -/
  multilinear : ∀ p ∈ factors, IsMultilinearOn p.1 p.2
  /-- The declared variable sets of the factors are pairwise disjoint. -/
  disjoint : (factors.map Prod.fst).Pairwise Disjoint
  /-- The union of all declared variable sets lies inside a bounding set `boundSet`. -/
  boundSet : Finset (Fin n)
  /-- Every factor's variable set lies inside `boundSet`. -/
  subset_bound : ∀ p ∈ factors, p.1 ⊆ boundSet
  /-- Number of dropped `X`-variables relative to `boundSet ∩ X`. -/
  dropped : ℕ
  /-- Witness that the factor sets form a balanced log-product chain from `(boundSet ∩ X).card`. -/
  chain : IsLogChain X (boundSet ∩ X).card dropped (factors.map Prod.fst)

/-- The polynomial represented by a `BalancedProduct`: the product of its factors. -/
noncomputable def BalancedProduct.poly [CommSemiring K] {X : Finset (Fin n)}
    (t : BalancedProduct K n X) : MvPolynomial (Fin n) K :=
  (t.factors.map Prod.snd).prod

/-- Prepend a disjoint multilinear factor to a `BalancedProduct`, advancing the balanced chain by
one peel step. -/
private def BalancedProduct.consFactor [CommSemiring K] {X : Finset (Fin n)}
    {V_outer : Finset (Fin n)} (V : Finset (Fin n)) (g : MvPolynomial (Fin n) K)
    (hg : IsMultilinearOn V g) (t : BalancedProduct K n X)
    (hdisj : Disjoint V t.boundSet) (hsub : V ∪ t.boundSet ⊆ V_outer)
    (hlo : (V_outer ∩ X).card < 3 * (t.boundSet ∩ X).card)
    (hhi : 3 * (t.boundSet ∩ X).card ≤ 2 * (V_outer ∩ X).card) :
    BalancedProduct K n X where
  factors := (V, g) :: t.factors
  multilinear := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hg
    · exact t.multilinear p hp'
  disjoint := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun W hW => ?_, t.disjoint⟩
    rcases List.mem_map.mp hW with ⟨q, hq, rfl⟩
    exact hdisj.mono_right (t.subset_bound q hq)
  boundSet := V_outer
  subset_bound := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Finset.subset_union_left.trans hsub
    · exact (t.subset_bound p hp').trans (Finset.subset_union_right.trans hsub)
  dropped := t.dropped + ((V_outer ∩ X).card - (V ∩ X).card - (t.boundSet ∩ X).card)
  chain := by
    have hdisjX : Disjoint (V ∩ X) (t.boundSet ∩ X) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion : (V ∩ X) ∪ (t.boundSet ∩ X) ⊆ V_outer ∩ X := by
      rw [← Finset.union_inter_distrib_right]
      exact Finset.inter_subset_inter_right hsub
    have hle : (V ∩ X).card + (t.boundSet ∩ X).card ≤ (V_outer ∩ X).card := by
      rw [← Finset.card_union_of_disjoint hdisjX]
      exact Finset.card_le_card hunion
    have hbal : (V ∩ X).card + ((V_outer ∩ X).card - (V ∩ X).card - (t.boundSet ∩ X).card) +
        (t.boundSet ∩ X).card = (V_outer ∩ X).card := by omega
    exact IsLogChain.peel hlo hhi hbal t.chain

/-- Widen the bounding set of a `BalancedProduct`, charging the extra `X`-variables to `dropped`. -/
private def BalancedProduct.widen [CommSemiring K] {X : Finset (Fin n)}
    (t : BalancedProduct K n X) {V_outer : Finset (Fin n)} (hsub : t.boundSet ⊆ V_outer) :
    BalancedProduct K n X where
  factors := t.factors
  multilinear := t.multilinear
  disjoint := t.disjoint
  boundSet := V_outer
  subset_bound := fun p hp => (t.subset_bound p hp).trans hsub
  dropped := t.dropped + ((V_outer ∩ X).card - (t.boundSet ∩ X).card)
  chain := by
    have hle : (t.boundSet ∩ X).card ≤ (V_outer ∩ X).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hsub)
    have h := IsLogChain.drop (d := (V_outer ∩ X).card - (t.boundSet ∩ X).card) t.chain
    rwa [Nat.add_sub_of_le hle] at h

private theorem list_mul_sum {R : Type*} [Semiring R] (a : R) (l : List R) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

/-- **Balanced Log-Product Decomposition Theorem (leaf-count form)**: every syntactically
multilinear formula `F` can be written as a sum of at most `max 1 (F.leafSizeIn X)` balanced
products of variable-disjoint multilinear polynomials, each with bounding set `F.varSet`. -/
theorem Formula.IsSyntacticMultilinear.exists_logProduct_decomp_leafSizeIn [CommSemiring K]
    (X : Finset (Fin n)) (F : Formula (arithSignature K) n) (hF : F.IsSyntacticMultilinear) :
    ∃ terms : List (BalancedProduct K n X),
      terms.length ≤ max 1 (F.leafSizeIn X) ∧
      (∀ t ∈ terms, t.boundSet = F.varSet) ∧
      F.arithPoly = (terms.map BalancedProduct.poly).sum := by
  suffices h : ∀ L : ℕ, ∀ F : Formula (arithSignature K) n,
      F.leafSizeIn X = L → F.IsSyntacticMultilinear →
      ∃ terms : List (BalancedProduct K n X),
        terms.length ≤ max 1 (F.leafSizeIn X) ∧
        (∀ t ∈ terms, t.boundSet = F.varSet) ∧
        F.arithPoly = (terms.map BalancedProduct.poly).sum from
    h (F.leafSizeIn X) F rfl hF
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro F hL hF
    by_cases hsmall : weightX X F ≤ 1
    · refine ⟨[{
        factors := [(F.varSet, F.arithPoly)]
        multilinear := fun p hp => by
          rcases List.mem_singleton.mp hp with rfl
          exact hF.isMultilinearOn
        disjoint := by simp
        boundSet := F.varSet
        subset_bound := fun p hp => by
          rcases List.mem_singleton.mp hp with rfl
          exact Finset.Subset.refl _
        dropped := 0
        chain := IsLogChain.base hsmall
      }], by simp, fun t ht => by
        rcases List.mem_singleton.mp ht with rfl
        rfl, by simp [BalancedProduct.poly]⟩
    · have h2 : 2 ≤ weightX X F := by omega
      obtain ⟨F₀, Fp, v, hF₀, hFp, hv, hpoly, hlo, hhi, hdisj, hsub, hsub0,
        hleafSum, hvpos, hvlt⟩ := Formula.exists_balanced_cut X hF h2
      have hL_ge2 : 2 ≤ F.leafSizeIn X := h2.trans (weightX_le_leafSizeIn X F)
      have hF₀lt : F₀.leafSizeIn X < L := by omega
      have hvltL : v.leafSizeIn X < L := by omega
      obtain ⟨terms₀, hlen₀, hbound₀, hsum₀⟩ := ih (F₀.leafSizeIn X) hF₀lt F₀ rfl hF₀
      obtain ⟨termsV, hlenV, hboundV, hsumV⟩ := ih (v.leafSizeIn X) hvltL v rfl hv
      let leftTerms' : List (BalancedProduct K n X) :=
        terms₀.attach.map fun ⟨t, ht⟩ => t.widen (hbound₀ t ht ▸ hsub0)
      let rightTerms' : List (BalancedProduct K n X) :=
        termsV.attach.map fun ⟨t, ht⟩ =>
          t.consFactor Fp.varSet Fp.arithPoly hFp.isMultilinearOn
            (hboundV t ht ▸ hdisj) (hboundV t ht ▸ hsub)
            (hboundV t ht ▸ hlo) (hboundV t ht ▸ hhi)
      refine ⟨leftTerms' ++ rightTerms', ?_, ?_, ?_⟩
      · have hlenL : leftTerms'.length = terms₀.length := by simp [leftTerms']
        have hlenR : rightTerms'.length = termsV.length := by simp [rightTerms']
        rw [List.length_append, hlenL, hlenR]
        by_cases h0 : F₀.leafSizeIn X = 0
        · have : terms₀.length ≤ 1 := by simpa [h0] using hlen₀
          have : termsV.length ≤ v.leafSizeIn X := by omega
          omega
        · have : terms₀.length ≤ F₀.leafSizeIn X := by omega
          have : termsV.length ≤ v.leafSizeIn X := by omega
          omega
      · intro t ht
        rcases List.mem_append.mp ht with htL | htR
        · rcases List.mem_map.mp htL with ⟨⟨t', ht'⟩, _, rfl⟩
          rfl
        · rcases List.mem_map.mp htR with ⟨⟨t', ht'⟩, _, rfl⟩
          rfl
      · rw [List.map_append, List.sum_append]
        have hsumL : (leftTerms'.map BalancedProduct.poly).sum = F₀.arithPoly := by
          rw [hsum₀]
          have hmap : leftTerms'.map BalancedProduct.poly =
              terms₀.map BalancedProduct.poly := by
            refine List.ext_getElem (by simp [leftTerms']) fun i hi₁ hi₂ => ?_
            simp [leftTerms', BalancedProduct.poly, BalancedProduct.widen]
          rw [hmap]
        have hsumR : (rightTerms'.map BalancedProduct.poly).sum =
            Fp.arithPoly * v.arithPoly := by
          rw [hsumV, list_mul_sum]
          have hmap : rightTerms'.map BalancedProduct.poly =
              (termsV.map BalancedProduct.poly).map (Fp.arithPoly * ·) := by
            refine List.ext_getElem (by simp [rightTerms']) fun i hi₁ hi₂ => ?_
            simp [rightTerms', BalancedProduct.poly, BalancedProduct.consFactor]
          rw [hmap]
        rw [hsumL, hsumR, hpoly]

/-- **Balanced Log-Product Decomposition Theorem (node-count form)**: every syntactically
multilinear formula `F` of size `S = F.nodeCount` is a sum of at most `S` balanced products of
variable-disjoint multilinear polynomials, each with a balanced log-product chain from
`X.card`. -/
theorem Formula.IsSyntacticMultilinear.exists_logProduct_decomp [CommSemiring K]
    (X : Finset (Fin n)) (F : Formula (arithSignature K) n) (hF : F.IsSyntacticMultilinear) :
    ∃ terms : List (BalancedProduct K n X),
      terms.length ≤ F.nodeCount ∧
      (∀ t ∈ terms, t.boundSet = Finset.univ) ∧
      F.arithPoly = (terms.map BalancedProduct.poly).sum := by
  obtain ⟨terms, hlen, _, hsum⟩ :=
    Formula.IsSyntacticMultilinear.exists_logProduct_decomp_leafSizeIn X F hF
  refine ⟨terms.map fun t => t.widen (Finset.subset_univ _), ?_, ?_, ?_⟩
  · rw [List.length_map]
    have hpos : 1 ≤ F.nodeCount := Formula.nodeCount_pos F
    have hleaf : F.leafSizeIn X ≤ F.nodeCount :=
      (F.leafSizeIn_le_leafSize X).trans (by rw [Formula.nodeCount]; omega)
    exact hlen.trans (max_le hpos hleaf)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t', _, rfl⟩
    rfl
  · rw [List.map_map]
    exact hsum

end LogProductDecomp

/-! ### Hypergeometric anticoncentration under balanced variable partitions -/

section Anticoncentration

/-- Absorption identity for binomial coefficients:
`(n + 1) * C(n, k) = C(n + 1, k + 1) * (k + 1)`. -/
private theorem succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := ih k
      have h2 : (n + 1) * Nat.choose n (k + 1) =
          Nat.choose (n + 1) (k + 2) * (k + 2) := ih (k + 1)
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      have h4 : Nat.choose (n + 2) (k + 2) =
          Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
              Nat.choose (n + 1) (k + 1) := by rw [h3]; ring
        _ = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 2) * (k + 2) +
              Nat.choose (n + 1) (k + 1) := by rw [h1, h2]
        _ = (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) * (k + 2) := by ring
        _ = Nat.choose (n + 2) (k + 2) * (k + 2) := by rw [h4]

/-- Exact central binomial upper bound: `(2 * t + 1) * Nat.choose (2 * t) t ^ 2 ≤ 4 ^ (2 * t)`. -/
theorem central_choose_sq_mul_le (t : ℕ) :
    (2 * t + 1) * Nat.choose (2 * t) t ^ 2 ≤ 4 ^ (2 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hrec : (t + 1) * Nat.choose (2 * t + 2) (t + 1) =
        2 * (2 * t + 1) * Nat.choose (2 * t) t := by
      have h1 : (2 * t + 2) * Nat.choose (2 * t + 1) t =
          Nat.choose (2 * t + 2) (t + 1) * (t + 1) :=
        succ_mul_choose_eq (2 * t + 1) t
      have h2 : (2 * t + 1) * Nat.choose (2 * t) t =
          Nat.choose (2 * t + 1) (t + 1) * (t + 1) :=
        succ_mul_choose_eq (2 * t) t
      have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
        have := Nat.choose_symm (show t ≤ 2 * t + 1 by omega)
        rw [show 2 * t + 1 - t = t + 1 by omega] at this
        exact this.symm
      rw [hsym] at h1
      linarith
    have hsq : (t + 1) ^ 2 * ((2 * t + 3) * Nat.choose (2 * t + 2) (t + 1) ^ 2) ≤
        (t + 1) ^ 2 * 4 ^ (2 * (t + 1)) := by
      have hmul_sq : (t + 1) ^ 2 * Nat.choose (2 * t + 2) (t + 1) ^ 2 =
          4 * (2 * t + 1) ^ 2 * Nat.choose (2 * t) t ^ 2 := by
        calc (t + 1) ^ 2 * Nat.choose (2 * t + 2) (t + 1) ^ 2
            = ((t + 1) * Nat.choose (2 * t + 2) (t + 1)) ^ 2 := by ring
          _ = (2 * (2 * t + 1) * Nat.choose (2 * t) t) ^ 2 := by rw [hrec]
          _ = 4 * (2 * t + 1) ^ 2 * Nat.choose (2 * t) t ^ 2 := by ring
      have hstep : 4 * (2 * t + 3) * (2 * t + 1) ≤ 16 * (t + 1) ^ 2 := by nlinarith
      calc (t + 1) ^ 2 * ((2 * t + 3) * Nat.choose (2 * t + 2) (t + 1) ^ 2)
          = (2 * t + 3) * ((t + 1) ^ 2 * Nat.choose (2 * t + 2) (t + 1) ^ 2) := by ring
        _ = 4 * (2 * t + 3) * (2 * t + 1) * ((2 * t + 1) * Nat.choose (2 * t) t ^ 2) := by
            rw [hmul_sq]; ring
        _ ≤ 4 * (2 * t + 3) * (2 * t + 1) * 4 ^ (2 * t) := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (t + 1) ^ 2 * 4 ^ (2 * t) := Nat.mul_le_mul_right _ hstep
        _ = (t + 1) ^ 2 * 4 ^ (2 * (t + 1)) := by
            rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hsq (Nat.pow_pos (Nat.succ_pos t))

/-- Exact universal binomial upper bound: `(v + 1) * Nat.choose v a ^ 2 ≤ 4 ^ v` for all
natural numbers `v` and `a`. -/
theorem choose_sq_mul_succ_le_four_pow (v a : ℕ) :
    (v + 1) * Nat.choose v a ^ 2 ≤ 4 ^ v := by
  have hmid : Nat.choose v a ≤ Nat.choose v (v / 2) := Nat.choose_le_middle a v
  refine (Nat.mul_le_mul_left (v + 1) (Nat.pow_le_pow_left hmid 2)).trans ?_
  rcases Nat.even_or_odd v with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h2 : (t + t) / 2 = t := by omega
    rw [h2, ← two_mul]
    exact central_choose_sq_mul_le t
  · have h2 : (2 * t + 1) / 2 = t := by omega
    rw [h2]
    have hdbl : 2 * Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 2) (t + 1) := by
      have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
        have := Nat.choose_symm (show t ≤ 2 * t + 1 by omega)
        rw [show 2 * t + 1 - t = t + 1 by omega] at this
        exact this.symm
      rw [Nat.choose_succ_succ (2 * t + 1) t, ← hsym]
      omega
    have h4 : 4 * ((2 * t + 1 + 1) * Nat.choose (2 * t + 1) t ^ 2) ≤ 4 * 4 ^ (2 * t + 1) := by
      calc 4 * ((2 * t + 1 + 1) * Nat.choose (2 * t + 1) t ^ 2)
          = (2 * t + 2) * (2 * Nat.choose (2 * t + 1) t) ^ 2 := by ring
        _ = (2 * t + 2) * Nat.choose (2 * t + 2) (t + 1) ^ 2 := by rw [hdbl]
        _ ≤ (2 * t + 3) * Nat.choose (2 * t + 2) (t + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (t + 1)) := central_choose_sq_mul_le (t + 1)
        _ = 4 * 4 ^ (2 * t + 1) := by
            rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Elementary lower bound on the central binomial coefficient:
`2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m`. -/
theorem two_pow_le_mul_central_choose (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  calc 2 ^ (2 * m)
      = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k := (Nat.sum_range_choose (2 * m)).symm
    _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
        Finset.sum_le_sum fun k _ => by
          simpa [Nat.mul_div_cancel_left m (by omega : 0 < 2)] using
            Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

variable {σ : Type*} [DecidableEq σ]

/-- Counting balanced subsets `Y ∈ X.powersetCard m` with prescribed intersection sizes
`#(Y ∩ W i) = a i` on `r` pairwise disjoint blocks `W : Fin r → Finset σ` inside `X`. -/
theorem card_powersetCard_filter_inter_le {X : Finset σ} {m r : ℕ}
    (W : Fin r → Finset σ)
    (hWdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W)
    (a : Fin r → ℕ) :
    ((X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i).card ≤
      (∏ i : Fin r, Nat.choose (W i).card (a i)) *
        Nat.choose (X \ Finset.univ.biUnion W).card (m - ∑ i : Fin r, a i) := by
  set U := X \ Finset.univ.biUnion W
  set F := (X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i
  let Target := ((i : Fin r) → {T : Finset σ // T ∈ (W i).powersetCard (a i)}) ×
    {T : Finset σ // T ∈ U.powersetCard (m - ∑ i : Fin r, a i)}
  let f : {Y : Finset σ // Y ∈ F} → Target := fun Y =>
    (fun i => ⟨Y.1 ∩ W i, Finset.mem_powersetCard.mpr
        ⟨Finset.inter_subset_right, (Finset.mem_filter.mp Y.2).2 i⟩⟩,
     ⟨Y.1 ∩ U, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
        have hYmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp Y.2).1
        have hYa := (Finset.mem_filter.mp Y.2).2
        have hdisj_bi : Disjoint (Y.1 ∩ U) (Finset.univ.biUnion fun i => Y.1 ∩ W i) := by
          rw [Finset.disjoint_biUnion_right]
          intro i _
          rw [Finset.disjoint_left]
          intro x hxU hxW
          have hx1 := (Finset.mem_inter.mp hxU).2
          have hx2 := (Finset.mem_inter.mp hxW).2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx2⟩)
        have hunion : (Y.1 ∩ U) ∪ Finset.univ.biUnion (fun i => Y.1 ∩ W i) = Y.1 := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          constructor
          · rintro (⟨hxY, _⟩ | ⟨_, hxY, _⟩) <;> exact hxY
          · intro hxY
            by_cases hxB : x ∈ Finset.univ.biUnion W
            · rcases Finset.mem_biUnion.mp hxB with ⟨i, _, hxi⟩
              exact Or.inr ⟨i, hxY, hxi⟩
            · exact Or.inl ⟨hxY, Finset.mem_sdiff.mpr ⟨hYmem.1 hxY, hxB⟩⟩
        have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
            (fun i => Y.1 ∩ W i) := fun i hi j hj hij =>
          (hWdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
        have hcard_eq : (Y.1 ∩ U).card + ∑ i : Fin r, a i = m := by
          calc (Y.1 ∩ U).card + ∑ i : Fin r, a i
              = (Y.1 ∩ U).card + ∑ i : Fin r, (Y.1 ∩ W i).card := by
                congr 1
                exact Finset.sum_congr rfl fun i _ => (hYa i).symm
            _ = (Y.1 ∩ U).card + (Finset.univ.biUnion fun i => Y.1 ∩ W i).card := by
                rw [Finset.card_biUnion (fun i hi j hj hij => hpw hi hj hij)]
            _ = ((Y.1 ∩ U) ∪ Finset.univ.biUnion (fun i => Y.1 ∩ W i)).card :=
                (Finset.card_union_of_disjoint hdisj_bi).symm
            _ = Y.1.card := by rw [hunion]
            _ = m := hYmem.2
        omega⟩⟩)
  have hfinj : Function.Injective f := by
    intro Y₁ Y₂ heq
    apply Subtype.ext
    have hY₁sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp Y₁.2).1).1
    have hY₂sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp Y₂.2).1).1
    have hUeq : Y₁.1 ∩ U = Y₂.1 ∩ U := congrArg (fun t => t.2.1) heq
    have hWeq : ∀ i : Fin r, Y₁.1 ∩ W i = Y₂.1 ∩ W i := fun i =>
      congrArg (fun t => (t.1 i).1) heq
    ext x
    by_cases hxB : x ∈ Finset.univ.biUnion W
    · rcases Finset.mem_biUnion.mp hxB with ⟨i, _, hxi⟩
      have hx := Finset.ext_iff.mp (hWeq i) x
      simp only [Finset.mem_inter, hxi, and_true] at hx
      exact hx
    · by_cases hxX : x ∈ X
      · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxX, hxB⟩
        have hx := Finset.ext_iff.mp hUeq x
        simp only [Finset.mem_inter, hxU, and_true] at hx
        exact hx
      · exact ⟨fun h => absurd (hY₁sub h) hxX, fun h => absurd (hY₂sub h) hxX⟩
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe] at hcard
  refine hcard.trans_eq ?_
  simp only [Target, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Finset.card_powersetCard]

/-- Single-fiber anticoncentration bound: if `X.card = 2 * m` and `W : Fin r → Finset σ` are
pairwise disjoint blocks inside `X` each of size at least `2 ^ (2 * q)`, then every fiber `a`
satisfies `F_a.card * 2 ^ (q * r) ≤ 2 ^ (2 * m)`. -/
theorem card_powersetCard_filter_inter_mul_pow_le {X : Finset σ} {m r q : ℕ}
    (hX : X.card = 2 * m) (W : Fin r → Finset σ) (hWsub : ∀ i, W i ⊆ X)
    (hWdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W)
    (hWsize : ∀ i, 2 ^ (2 * q) ≤ (W i).card) (a : Fin r → ℕ) :
    ((X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i).card * 2 ^ (q * r) ≤
      2 ^ (2 * m) := by
  set U := X \ Finset.univ.biUnion W
  set F := (X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i
  have hsum_card : (∑ i : Fin r, (W i).card) + U.card = 2 * m := by
    have hbi_sub : Finset.univ.biUnion W ⊆ X := Finset.biUnion_subset.mpr fun i _ => hWsub i
    have hbi_card : (Finset.univ.biUnion W).card = ∑ i : Fin r, (W i).card :=
      Finset.card_biUnion (fun i hi j hj hij => hWdisj hi hj hij)
    have hsdiff := Finset.card_sdiff_add_card_eq_card hbi_sub
    change U.card + (Finset.univ.biUnion W).card = X.card at hsdiff
    omega
  have hF_le := card_powersetCard_filter_inter_le (X := X) (m := m) W hWdisj a
  refine (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp ?_
  have hpow_prod : (2 ^ (q * r)) ^ 2 ≤ (∏ i : Fin r, ((W i).card + 1)) * (U.card + 1) := by
    have h1 : (2 ^ (q * r)) ^ 2 = ∏ _i : Fin r, 2 ^ (2 * q) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h1]
    have h2 : (∏ _i : Fin r, 2 ^ (2 * q)) ≤ ∏ i : Fin r, ((W i).card + 1) :=
      Finset.prod_le_prod fun i _ => (hWsize i).trans (Nat.le_succ _)
    exact h2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  calc (F.card * 2 ^ (q * r)) ^ 2
      = F.card ^ 2 * (2 ^ (q * r)) ^ 2 := by ring
    _ ≤ ((∏ i : Fin r, Nat.choose (W i).card (a i)) *
          Nat.choose U.card (m - ∑ i : Fin r, a i)) ^ 2 *
          ((∏ i : Fin r, ((W i).card + 1)) * (U.card + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hF_le 2) hpow_prod
    _ = (∏ i : Fin r, ((W i).card + 1) * Nat.choose (W i).card (a i) ^ 2) *
          ((U.card + 1) * Nat.choose U.card (m - ∑ i : Fin r, a i) ^ 2) := by
        rw [mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]
        ring
    _ ≤ (∏ i : Fin r, 4 ^ (W i).card) * 4 ^ U.card :=
        Nat.mul_le_mul
          (Finset.prod_le_prod fun i _ =>
            choose_sq_mul_succ_le_four_pow (W i).card (a i))
          (choose_sq_mul_succ_le_four_pow U.card (m - ∑ i : Fin r, a i))
    _ = 4 ^ ((∑ i : Fin r, (W i).card) + U.card) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    _ = (2 ^ (2 * m)) ^ 2 := by
        rw [hsum_card, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring

/-- **Hypergeometric anticoncentration for balanced partitions**: given `r` pairwise disjoint
blocks `W : Fin r → Finset σ` inside `X` (`#X = 2 * m`), each of size at least `2 ^ (2 * q)`,
the number of balanced partitions `Y ∈ X.powersetCard m` with total imbalance
`∑ i, natAbsDiff #(Y ∩ W i) #((X \ Y) ∩ W i) < Δ` satisfies
`#Bad * 2 ^ (q * r) ≤ (Δ + 1) ^ r * 2 ^ (2 * m)`. -/
theorem card_lowImbalance_partitions_mul_pow_le {X : Finset σ} {m r q Δ : ℕ}
    (hX : X.card = 2 * m) (W : Fin r → Finset σ) (hWsub : ∀ i, W i ⊆ X)
    (hWdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W)
    (hWsize : ∀ i, 2 ^ (2 * q) ≤ (W i).card) :
    ((X.powersetCard m).filter fun Y =>
        (∑ i : Fin r, natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card) < Δ).card * 2 ^ (q * r) ≤
      (Δ + 1) ^ r * 2 ^ (2 * m) := by
  set Bad := (X.powersetCard m).filter fun Y =>
    (∑ i : Fin r, natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card) < Δ
  let box : Fin r → Finset ℕ := fun i =>
    Finset.Icc (((W i).card - Δ) / 2) (((W i).card + Δ) / 2)
  let Tuples : Finset (Fin r → ℕ) := Fintype.piFinset box
  have hcover : Bad ⊆ Tuples.biUnion fun a =>
      (X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i := by
    intro Y hY
    obtain ⟨hYmem, hYimb⟩ := Finset.mem_filter.mp hY
    rw [Finset.mem_biUnion]
    refine ⟨fun i => (Y ∩ W i).card, ?_, Finset.mem_filter.mpr ⟨hYmem, fun _ => rfl⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hi_le : natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card ≤ Δ := by
      have hsingle : natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card ≤
          ∑ j : Fin r, natAbsDiff (Y ∩ W j).card ((X \ Y) ∩ W j).card :=
        Finset.single_le_sum (f := fun j => natAbsDiff (Y ∩ W j).card ((X \ Y) ∩ W j).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hsplit : (Y ∩ W i).card + ((X \ Y) ∩ W i).card = (W i).card := by
      have hdisj_i : Disjoint (Y ∩ W i) ((X \ Y) ∩ W i) :=
        Finset.sdiff_disjoint.symm.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_union_of_disjoint hdisj_i, ← Finset.union_inter_distrib_right,
        Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hYmem).1,
        Finset.inter_eq_right.mpr (hWsub i)]
    rw [Finset.mem_Icc]
    unfold natAbsDiff at hi_le
    omega
  have hbox_card : ∀ i : Fin r, (box i).card ≤ Δ + 1 := by
    intro i
    simp only [box, Nat.card_Icc]
    omega
  have hTuples_card : Tuples.card ≤ (Δ + 1) ^ r := by
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin r, (box i).card
        ≤ ∏ _i : Fin r, (Δ + 1) := Finset.prod_le_prod fun i _ => hbox_card i
      _ = (Δ + 1) ^ r := by simp
  calc Bad.card * 2 ^ (q * r)
      ≤ (Tuples.biUnion fun a =>
          (X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i).card *
          2 ^ (q * r) := Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
    _ ≤ (∑ a ∈ Tuples,
          ((X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i).card) *
          2 ^ (q * r) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ a ∈ Tuples,
          ((X.powersetCard m).filter fun Y => ∀ i : Fin r, (Y ∩ W i).card = a i).card *
          2 ^ (q * r) := Finset.sum_mul _ _ _
    _ ≤ ∑ _a ∈ Tuples, 2 ^ (2 * m) :=
        Finset.sum_le_sum fun a _ =>
          card_powersetCard_filter_inter_mul_pow_le hX W hWsub hWdisj hWsize a
    _ = Tuples.card * 2 ^ (2 * m) := by simp
    _ ≤ (Δ + 1) ^ r * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hTuples_card

end Anticoncentration

/-! ### Master multilinear formula rank-deficiency and superpolynomial lower bound -/

section LowerBound

variable {K : Type u} [Field K] {n : ℕ}

/-- Monotonicity of list sums along a sublist. -/
private theorem list_sum_le_of_sublist {α : Type*} (f : α → ℕ) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons_cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- After substituting scalars outside `X` (`partialEvalX X α`), a balanced product `t` still
achieves partial-derivative matrix rank at most `2 ^ (m - deficiency / 2)`. -/
private theorem rank_partialDerivMatrix_partialEvalX_balancedProduct
    {X Y : Finset (Fin n)} {m : ℕ} (hX : X.card = 2 * m) (hYX : Y ⊆ X)
    (t : BalancedProduct K n X) (hbound : t.boundSet = Finset.univ) (α : Fin n → K) :
    (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank ≤
      2 ^ (m - (t.dropped + (t.factors.map fun p =>
        natAbsDiff (Y ∩ p.1).card ((X \ Y) ∩ p.1).card).sum) / 2) := by
  let fs' : List (Finset (Fin n) × MvPolynomial (Fin n) K) :=
    t.factors.map fun p => (p.1 ∩ X, partialEvalX X α p.2)
  have hprod_eq : partialEvalX X α t.poly = (fs'.map Prod.snd).prod := by
    rw [BalancedProduct.poly, map_list_prod]
    simp [fs', List.map_map, Function.comp_def]
  have hdisj' : (fs'.map Prod.fst).Pairwise Disjoint := by
    have hmap : fs'.map Prod.fst = (t.factors.map Prod.fst).map (· ∩ X) := by
      simp [fs', List.map_map, Function.comp_def]
    rw [hmap]
    exact t.disjoint.map (· ∩ X) fun _ _ h =>
      h.mono Finset.inter_subset_left Finset.inter_subset_left
  have hml' : ∀ q ∈ fs', IsMultilinearOn q.1 q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact (t.multilinear p hp).map_partialEvalX α
  have hsum_card : t.dropped + (fs'.map fun q => (q.1 ∩ X).card).sum = 2 * m := by
    have hch := t.chain.sum_card_add_dropped
    rw [hbound, Finset.univ_inter, hX] at hch
    have hmap : (fs'.map fun q => (q.1 ∩ X).card) =
        (t.factors.map Prod.fst).map fun V => (V ∩ X).card := by
      simp [fs', List.map_map, Function.comp_def]
    rw [hmap]
    exact hch
  have hrank := rank_partialDerivMatrix_list_prod_deficiency
    (X := X) (Y := Y) (Z := X \ Y) (m := m) (u := t.dropped)
    Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hYX) hdisj' hml' hsum_card
  rw [← hprod_eq] at hrank
  have himb_eq : (fs'.map fun q => natAbsDiff (Y ∩ q.1).card ((X \ Y) ∩ q.1).card) =
      t.factors.map fun p => natAbsDiff (Y ∩ p.1).card ((X \ Y) ∩ p.1).card := by
    simp only [fs', List.map_map]
    refine List.map_congr_left fun p _ => ?_
    have hY : Y ∩ (p.1 ∩ X) = Y ∩ p.1 := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hYX h1⟩⟩
    have hZ : (X \ Y) ∩ (p.1 ∩ X) = (X \ Y) ∩ p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨⟨hxX, hxY⟩, h2⟩ => ⟨⟨hxX, hxY⟩, h2, hxX⟩⟩
    simp only [Function.comp_def, hY, hZ]
  rwa [himb_eq] at hrank

/-- **Existence of a universally low-rank balanced partition for small multilinear formulas**:
given `X ⊆ Fin n` of size `2 * m` and parameters `q, r, Δ` satisfying the balance and union-bound
conditions, any syntactically multilinear formula `F` with `F.nodeCount < 2 ^ (Δ / 2)` admits a
balanced partition `(Y, X \ Y)` of `X` on which `partialEvalX X α F.arithPoly` has
partial-derivative matrix rank strictly below `2 ^ m` for *every* scalar substitution `α` on the
variables outside `X`. -/
theorem Formula.IsSyntacticMultilinear.exists_low_rank_partition
    {X : Finset (Fin n)} {m q r Δ : ℕ} (hX : X.card = 2 * m)
    (hΔs : 2 * Δ ≤ 2 ^ (2 * q))
    (hchain : 4 ^ r * (6 * 2 ^ (2 * q)) ≤ 2 * m - Δ)
    (hunion : 2 ^ (Δ / 2) * (Δ + 1) ^ r * (2 * m + 1) ≤ 2 ^ (q * r))
    (hΔm : Δ / 2 ≤ m)
    {F : Formula (arithSignature K) n} (hF : F.IsSyntacticMultilinear)
    (hsize : F.nodeCount < 2 ^ (Δ / 2)) :
    ∃ Y ∈ X.powersetCard m, ∀ α : Fin n → K,
      (partialDerivMatrix Y (X \ Y) (partialEvalX X α F.arithPoly)).rank < 2 ^ m := by
  obtain ⟨terms, hlen, hbound, hsum⟩ :=
    Formula.IsSyntacticMultilinear.exists_logProduct_decomp X F hF
  -- For each term `t`, define the set of balanced partitions on which `t` fails deficiency `Δ`.
  let badTerm (t : BalancedProduct K n X) : Finset (Finset (Fin n)) :=
    (X.powersetCard m).filter fun Y =>
      t.dropped + (t.factors.map fun p =>
        natAbsDiff (Y ∩ p.1).card ((X \ Y) ∩ p.1).card).sum < Δ
  have hbad_bound : ∀ t ∈ terms,
      (badTerm t).card * 2 ^ (q * r) ≤ (Δ + 1) ^ r * 2 ^ (2 * m) := by
    intro t ht
    by_cases hdrop : Δ ≤ t.dropped
    · have hempty : badTerm t = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro Y _
        omega
      simp [hempty]
    · have hdrop_lt : t.dropped < Δ := by omega
      have hch := t.chain
      rw [hbound t ht, Finset.univ_inter, hX] at hch
      have hbound_a : 4 ^ r * (6 * 2 ^ (2 * q)) ≤ 2 * m - t.dropped := by omega
      obtain ⟨Ws, hsubWs, hlenWs, hlargeWs⟩ :=
        hch.exists_sublist_large (r := r) (s := 2 ^ (2 * q)) (Δ := Δ)
          (by omega) hΔs (Nat.one_le_two_pow) hbound_a
      let W : Fin r → Finset (Fin n) := fun i => Ws[i.1]'(by omega) ∩ X
      have hWsub : ∀ i : Fin r, W i ⊆ X := fun i => Finset.inter_subset_right
      have hWdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W := by
        have hpwWs : Ws.Pairwise Disjoint := t.disjoint.sublist hsubWs
        intro i _ j _ hij
        dsimp only [Function.onFun, W]
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hpwWs i.1 j.1 (by omega) (by omega) hlt).mono
            Finset.inter_subset_left Finset.inter_subset_left
        · exact (List.pairwise_iff_getElem.mp hpwWs j.1 i.1 (by omega) (by omega) hgt).symm.mono
            Finset.inter_subset_left Finset.inter_subset_left
      have hWsize : ∀ i : Fin r, 2 ^ (2 * q) ≤ (W i).card := fun i =>
        hlargeWs (Ws[i.1]'(by omega)) (List.getElem_mem (by omega))
      have hsub_bad : badTerm t ⊆ (X.powersetCard m).filter fun Y =>
          (∑ i : Fin r, natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card) < Δ := by
        intro Y hY
        obtain ⟨hYmem, hYdef⟩ := Finset.mem_filter.mp hY
        have hYX : Y ⊆ X := (Finset.mem_powersetCard.mp hYmem).1
        refine Finset.mem_filter.mpr ⟨hYmem, ?_⟩
        have hfin_eq : (∑ i : Fin r, natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card) =
            (Ws.map fun V => natAbsDiff (Y ∩ V).card ((X \ Y) ∩ V).card).sum := by
          have hW_eq : ∀ i : Fin r,
              natAbsDiff (Y ∩ W i).card ((X \ Y) ∩ W i).card =
                natAbsDiff (Y ∩ Ws[i.1]'(by omega)).card ((X \ Y) ∩ Ws[i.1]'(by omega)).card := by
            intro i
            have h1 : Y ∩ W i = Y ∩ Ws[i.1]'(by omega) := by
              ext x; simp only [W, Finset.mem_inter]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hYX h1⟩⟩
            have h2 : (X \ Y) ∩ W i = (X \ Y) ∩ Ws[i.1]'(by omega) := by
              ext x; simp only [W, Finset.mem_inter, Finset.mem_sdiff]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨⟨hxX, hxY⟩, h2⟩ => ⟨⟨hxX, hxY⟩, h2, hxX⟩⟩
            rw [h1, h2]
          simp_rw [hW_eq]
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [hlenWs]) fun i hi₁ hi₂ => ?_
          simp
        have hsub_sum :
            (Ws.map fun V => natAbsDiff (Y ∩ V).card ((X \ Y) ∩ V).card).sum ≤
              ((t.factors.map Prod.fst).map fun V =>
                natAbsDiff (Y ∩ V).card ((X \ Y) ∩ V).card).sum :=
          list_sum_le_of_sublist _ hsubWs
        rw [List.map_map] at hsub_sum
        change (Ws.map fun V => natAbsDiff (Y ∩ V).card ((X \ Y) ∩ V).card).sum ≤
          (t.factors.map fun p => natAbsDiff (Y ∩ p.1).card ((X \ Y) ∩ p.1).card).sum at hsub_sum
        omega
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_bad)).trans
        (card_lowImbalance_partitions_mul_pow_le hX W hWsub hWdisj hWsize)
  -- Union bound over all `t ∈ terms`.
  let allBad : Finset (Finset (Fin n)) := terms.foldr (fun t acc => badTerm t ∪ acc) ∅
  have hallBad_card : allBad.card * 2 ^ (q * r) ≤
      terms.length * ((Δ + 1) ^ r * 2 ^ (2 * m)) := by
    have haux : ∀ l : List (BalancedProduct K n X),
        (∀ t ∈ l, (badTerm t).card * 2 ^ (q * r) ≤ (Δ + 1) ^ r * 2 ^ (2 * m)) →
        (l.foldr (fun t acc => badTerm t ∪ acc) ∅).card * 2 ^ (q * r) ≤
          l.length * ((Δ + 1) ^ r * 2 ^ (2 * m)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.foldr_cons, List.length_cons]
        have h1 := Finset.card_union_le (badTerm t) (l.foldr (fun t acc => badTerm t ∪ acc) ∅)
        have h2 := hl t List.mem_cons_self
        have h3 := ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
        calc (badTerm t ∪ l.foldr (fun t acc => badTerm t ∪ acc) ∅).card * 2 ^ (q * r)
            ≤ ((badTerm t).card + (l.foldr (fun t acc => badTerm t ∪ acc) ∅).card) *
                2 ^ (q * r) := Nat.mul_le_mul_right _ h1
          _ = (badTerm t).card * 2 ^ (q * r) +
                (l.foldr (fun t acc => badTerm t ∪ acc) ∅).card * 2 ^ (q * r) := add_mul _ _ _
          _ ≤ (Δ + 1) ^ r * 2 ^ (2 * m) + l.length * ((Δ + 1) ^ r * 2 ^ (2 * m)) :=
              Nat.add_le_add h2 h3
          _ = (l.length + 1) * ((Δ + 1) ^ r * 2 ^ (2 * m)) := by ring
    exact haux terms hbad_bound
  have hlt_all : allBad.card < (X.powersetCard m).card := by
    rw [Finset.card_powersetCard, hX]
    have hpos : 0 < 2 ^ (q * r) := Nat.two_pow_pos _
    have hlen_lt : terms.length < 2 ^ (Δ / 2) := lt_of_le_of_lt hlen hsize
    have hstrict : allBad.card * 2 ^ (q * r) < Nat.choose (2 * m) m * 2 ^ (q * r) := by
      have h2m_pos : 0 < (Δ + 1) ^ r * 2 ^ (2 * m) :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos Δ)) (Nat.two_pow_pos _)
      calc allBad.card * 2 ^ (q * r)
          ≤ terms.length * ((Δ + 1) ^ r * 2 ^ (2 * m)) := hallBad_card
        _ < 2 ^ (Δ / 2) * ((Δ + 1) ^ r * 2 ^ (2 * m)) :=
            Nat.mul_lt_mul_of_pos_right hlen_lt h2m_pos
        _ = 2 ^ (Δ / 2) * (Δ + 1) ^ r * 2 ^ (2 * m) := by ring
        _ ≤ 2 ^ (Δ / 2) * (Δ + 1) ^ r * ((2 * m + 1) * Nat.choose (2 * m) m) :=
            Nat.mul_le_mul_left _ (two_pow_le_mul_central_choose m)
        _ = Nat.choose (2 * m) m * (2 ^ (Δ / 2) * (Δ + 1) ^ r * (2 * m + 1)) := by ring
        _ ≤ Nat.choose (2 * m) m * 2 ^ (q * r) := Nat.mul_le_mul_left _ hunion
    exact Nat.lt_of_mul_lt_mul_right hstrict
  have hne_sdiff : (X.powersetCard m \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : X.powersetCard m ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨Y, hYsdiff⟩ := hne_sdiff
  obtain ⟨hYmem, hYnotBad⟩ := Finset.mem_sdiff.mp hYsdiff
  have hYX : Y ⊆ X := (Finset.mem_powersetCard.mp hYmem).1
  refine ⟨Y, hYmem, fun α => ?_⟩
  have hnot_mem : ∀ t ∈ terms, Y ∉ badTerm t := by
    have haux : ∀ l : List (BalancedProduct K n X),
        Y ∉ l.foldr (fun t acc => badTerm t ∪ acc) ∅ → ∀ t ∈ l, Y ∉ badTerm t := by
      intro l hl t ht
      induction l with
      | nil => cases ht
      | cons t' l ih =>
        simp only [List.foldr_cons, Finset.mem_union, not_or] at hl
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hl.1
        · exact ih hl.2 ht'
    exact haux terms hYnotBad
  have hpoly_eval : partialEvalX X α F.arithPoly =
      (terms.map fun t => partialEvalX X α t.poly).sum := by
    rw [hsum, map_list_sum, List.map_map]
    rfl
  rw [hpoly_eval]
  have hsum_rank := rank_partialDerivMatrix_list_sum_le (K := K) Y (X \ Y)
    (terms.map fun t => partialEvalX X α t.poly)
  rw [List.map_map] at hsum_rank
  have hterm_rank : ∀ t ∈ terms,
      (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank ≤ 2 ^ (m - Δ / 2) := by
    intro t ht
    have hdef_ge : Δ ≤ t.dropped + (t.factors.map fun p =>
        natAbsDiff (Y ∩ p.1).card ((X \ Y) ∩ p.1).card).sum := by
      have hnb := hnot_mem t ht
      simp only [badTerm, Finset.mem_filter, hYmem, true_and, not_lt] at hnb
      exact hnb
    refine (rank_partialDerivMatrix_partialEvalX_balancedProduct hX hYX t (hbound t ht) α).trans ?_
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (Nat.div_le_div_right hdef_ge) m)
  have hsum_le :
      (terms.map fun t => (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank).sum ≤
        terms.length * 2 ^ (m - Δ / 2) := by
    have haux : ∀ l : List (BalancedProduct K n X),
        (∀ t ∈ l, (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank ≤
          2 ^ (m - Δ / 2)) →
        (l.map fun t => (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank).sum ≤
          l.length * 2 ^ (m - Δ / 2) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl t List.mem_cons_self
        have h2 := ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
        linarith
    exact haux terms hterm_rank
  have hlen_lt : terms.length < 2 ^ (Δ / 2) := lt_of_le_of_lt hlen hsize
  calc (partialDerivMatrix Y (X \ Y) (terms.map fun t => partialEvalX X α t.poly).sum).rank
      ≤ (terms.map fun t =>
          (partialDerivMatrix Y (X \ Y) (partialEvalX X α t.poly)).rank).sum := hsum_rank
    _ ≤ terms.length * 2 ^ (m - Δ / 2) := hsum_le
    _ < 2 ^ (Δ / 2) * 2 ^ (m - Δ / 2) :=
        Nat.mul_lt_mul_of_pos_right hlen_lt (Nat.two_pow_pos _)
    _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hΔm]

/-- **Master non-asymptotic multilinear formula lower bound**: if a polynomial `f` achieves full
partial-derivative matrix rank `2 ^ m` under every balanced partition of a `2 * m`-variable
subset `X` (after an appropriate scalar substitution outside `X`), then every syntactically
multilinear formula computing `f` has at least `2 ^ (Δ / 2)` nodes. -/
theorem Formula.IsSyntacticMultilinear.lowerBound_of_fullRank
    {X : Finset (Fin n)} {m q r Δ : ℕ} (hX : X.card = 2 * m)
    (hΔs : 2 * Δ ≤ 2 ^ (2 * q))
    (hchain : 4 ^ r * (6 * 2 ^ (2 * q)) ≤ 2 * m - Δ)
    (hunion : 2 ^ (Δ / 2) * (Δ + 1) ^ r * (2 * m + 1) ≤ 2 ^ (q * r))
    (hΔm : Δ / 2 ≤ m)
    {f : MvPolynomial (Fin n) K}
    (hfull : ∀ Y ∈ X.powersetCard m, ∃ α : Fin n → K,
      (partialDerivMatrix Y (X \ Y) (partialEvalX X α f)).rank = 2 ^ m)
    {F : Formula (arithSignature K) n} (hF : F.IsSyntacticMultilinear)
    (hcomp : F.arithPoly = f) :
    2 ^ (Δ / 2) ≤ F.nodeCount := by
  by_contra hlt
  push Not at hlt
  obtain ⟨Y, hY, hlow⟩ :=
    Formula.IsSyntacticMultilinear.exists_low_rank_partition hX hΔs hchain hunion hΔm hF hlt
  obtain ⟨α, hα⟩ := hfull Y hY
  have := hlow α
  rw [hcomp, hα] at this
  exact lt_irrefl _ this

/-- **Master asymptotic superpolynomial lower bound**: for all sufficiently large `m`, any
polynomial achieving full partial-derivative matrix rank under every balanced partition of a
`2 * m`-element variable set `X` requires syntactic multilinear formulas of node count at least
`2 ^ ((Nat.log 2 m) ^ 2 / 32)`. -/
theorem Formula.IsSyntacticMultilinear.eventually_superpoly_of_fullRank (K : Type u) [Field K] :
    ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} (X : Finset (Fin n)) (f : MvPolynomial (Fin n) K)
      (F : Formula (arithSignature K) n),
      X.card = 2 * m →
      (∀ Y ∈ X.powersetCard m, ∃ α : Fin n → K,
        (partialDerivMatrix Y (X \ Y) (partialEvalX X α f)).rank = 2 ^ m) →
      F.IsSyntacticMultilinear → F.arithPoly = f →
      2 ^ ((Nat.log 2 m) ^ 2 / 32) ≤ F.nodeCount := by
  -- Use `PolynomiallyBounded.eventually_lt_two_pow` so `Δ + 1 ≤ 2 ^ (L / 64)`.
  have hpoly1 : PolynomiallyBounded (fun t : ℕ => (64 * t + 64) ^ 2) := by
    rw [polynomiallyBounded_iff_le]
    exact ⟨64 ^ 2, 2, fun t => by ring_nf; omega⟩
  have hpoly2 : PolynomiallyBounded (fun t : ℕ => (2 * t + 2) ^ 2) := by
    rw [polynomiallyBounded_iff_le]
    exact ⟨4, 2, fun t => by ring_nf; omega⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hpoly1.eventually_lt_two_pow
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hpoly2.eventually_lt_two_pow
  let L₀ : ℕ := max 128 (max (64 * T₁ + 64) (2 * T₂ + 2))
  refine eventually_atTop.mpr ⟨2 ^ L₀, fun m hm n X f F hX hfull hF hcomp => ?_⟩
  set L := Nat.log 2 m
  have hL : L₀ ≤ L := Nat.le_log_of_pow_le one_lt_two hm
  have hL128 : 128 ≤ L := (le_max_left _ _).trans hL
  have h2L : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by
    have := Nat.two_pow_pos L₀
    omega)
  have hm2L : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  set q := L / 4
  set r := L / 4 - 2
  set Δ := L ^ 2 / 16
  have hΔ_div : Δ / 2 = L ^ 2 / 32 := by
    simp only [Δ, Nat.div_div_eq_div_mul]
  rw [← hΔ_div]
  refine Formula.IsSyntacticMultilinear.lowerBound_of_fullRank (q := q) (r := r) (Δ := Δ)
    hX ?_ ?_ ?_ ?_ hfull hF hcomp
  · -- `2 * Δ ≤ 2 ^ (2 * q)`.
    have h2q : T₂ ≤ 2 * q := by
      have : 2 * T₂ + 2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
      omega
    have hlt := hT₂ (2 * q) h2q
    have hLle : L ≤ 2 * (2 * q) + 3 := by omega
    have hsq : 2 * Δ ≤ (2 * (2 * q) + 2) ^ 2 := by
      have h1 : 2 * Δ ≤ L ^ 2 / 8 := by omega
      have h2 : L ^ 2 ≤ (2 * (2 * q) + 3) ^ 2 := Nat.pow_le_pow_left hLle 2
      have h3 : (2 * (2 * q) + 3) ^ 2 ≤ 8 * (2 * (2 * q) + 2) ^ 2 := by nlinarith
      have h4 : L ^ 2 / 8 ≤ (2 * (2 * q) + 2) ^ 2 := by omega
      exact h1.trans h4
    exact hsq.trans hlt.le
  · -- `4 ^ r * (6 * 2 ^ (2 * q)) ≤ 2 * m - Δ`.
    have hexp : 2 * r + 2 * q + 4 ≤ L := by omega
    have hpow4 : 4 ^ r * (6 * 2 ^ (2 * q)) ≤ m := by
      have h4eq : 4 ^ r = 2 ^ (2 * r) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4eq]
      calc 2 ^ (2 * r) * (6 * 2 ^ (2 * q))
          = 6 * 2 ^ (2 * r + 2 * q) := by rw [pow_add]; ring
        _ ≤ 16 * 2 ^ (2 * r + 2 * q) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * r + 2 * q + 4) := by rw [pow_add]; ring
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ m := h2L
    have hΔ_le_m : Δ ≤ m := by
      have h2q : T₂ ≤ 2 * q := by
        have : 2 * T₂ + 2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
        omega
      have hlt := hT₂ (2 * q) h2q
      have h2qL : 2 * q ≤ L := by omega
      have hLle : L ≤ 2 * (2 * q) + 3 := by omega
      have h1 : Δ ≤ (2 * (2 * q) + 2) ^ 2 := by
        have h2 : L ^ 2 ≤ (2 * (2 * q) + 3) ^ 2 := Nat.pow_le_pow_left hLle 2
        have h3 : (2 * (2 * q) + 3) ^ 2 ≤ 16 * (2 * (2 * q) + 2) ^ 2 := by nlinarith
        omega
      exact h1.trans (hlt.le.trans ((Nat.pow_le_pow_right (by omega) h2qL).trans h2L))
    omega
  · -- `2 ^ (Δ / 2) * (Δ + 1) ^ r * (2 * m + 1) ≤ 2 ^ (q * r)`.
    have hT₁le : T₁ ≤ L / 64 := by
      have : 64 * T₁ + 64 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
      omega
    have hΔ1 : Δ + 1 ≤ 2 ^ (L / 64) := by
      have hlt := hT₁ (L / 64) hT₁le
      have hLle : L ≤ 64 * (L / 64) + 64 := by omega
      have hsq : Δ + 1 ≤ (64 * (L / 64) + 64) ^ 2 := by
        have h1 : L ^ 2 ≤ (64 * (L / 64) + 64) ^ 2 := Nat.pow_le_pow_left hLle 2
        have h2 : 16 ≤ (64 * (L / 64) + 64) ^ 2 := by nlinarith
        omega
      exact hsq.trans hlt.le
    have h2m1 : 2 * m + 1 ≤ 2 ^ (L + 2) := by
      rw [pow_succ, pow_succ] at *
      omega
    have hpow_Δ1 : (Δ + 1) ^ r ≤ 2 ^ ((L / 64) * r) := by
      calc (Δ + 1) ^ r ≤ (2 ^ (L / 64)) ^ r := Nat.pow_le_pow_left hΔ1 r
        _ = 2 ^ ((L / 64) * r) := by rw [← pow_mul]
    have hexp_le : Δ / 2 + (L / 64) * r + (L + 2) ≤ q * r := by
      have h1 : 32 * (Δ / 2) ≤ L ^ 2 := by omega
      have h2 : 256 * ((L / 64) * r) ≤ L ^ 2 := by
        have ha : L / 64 * 64 ≤ L := Nat.div_mul_le_self L 64
        have hb : r * 4 ≤ L := by omega
        nlinarith
      have h3 : L ^ 2 ≤ 16 * (q * r) + 16 * L := by
        have hq4 : L ≤ 4 * q + 3 := by omega
        have hr4 : L ≤ 4 * r + 11 := by omega
        have hqle : 4 * q ≤ L := by omega
        have hrle : 4 * r ≤ L := by omega
        nlinarith
      nlinarith
    calc 2 ^ (Δ / 2) * (Δ + 1) ^ r * (2 * m + 1)
        ≤ 2 ^ (Δ / 2) * 2 ^ ((L / 64) * r) * 2 ^ (L + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow_Δ1) h2m1
      _ = 2 ^ (Δ / 2 + (L / 64) * r + (L + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (q * r) := Nat.pow_le_pow_right (by omega) hexp_le
  · -- `Δ / 2 ≤ m`.
    have h2q : T₂ ≤ 2 * q := by
      have : 2 * T₂ + 2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
      omega
    have hlt := hT₂ (2 * q) h2q
    have h2qL : 2 * q ≤ L := by omega
    have hLle : L ≤ 2 * (2 * q) + 3 := by omega
    have h1 : Δ / 2 ≤ (2 * (2 * q) + 2) ^ 2 := by
      have h2 : L ^ 2 ≤ (2 * (2 * q) + 3) ^ 2 := Nat.pow_le_pow_left hLle 2
      have h3 : (2 * (2 * q) + 3) ^ 2 ≤ 32 * (2 * (2 * q) + 2) ^ 2 := by nlinarith
      omega
    exact h1.trans (hlt.le.trans ((Nat.pow_le_pow_right (by omega) h2qL).trans h2L))

end LowerBound

/-! ### Superpolynomial lower bounds and strict `multilinear-NC^1 ⊂ multilinear-NC^2` separation -/

section Separation

/-- Any polynomial function of `m` is eventually strictly beaten by
`2 ^ ((Nat.log 2 m) ^ 2 / 32)`. -/
private theorem eventually_lt_two_pow_log_sq_div {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∀ᶠ m : ℕ in atTop, s m < 2 ^ ((Nat.log 2 m) ^ 2 / 32) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hs
  let L₀ : ℕ := max 64 (32 * (Nat.log 2 (c + 1) + 2 * d + 2))
  refine eventually_atTop.mpr ⟨2 ^ L₀, fun m hm => ?_⟩
  set L := Nat.log 2 m
  have hL : L₀ ≤ L := Nat.le_log_of_pow_le one_lt_two hm
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have hc_lt : c < 2 ^ (Nat.log 2 (c + 1) + 1) := by
    have := Nat.lt_pow_succ_log_self one_lt_two (c + 1)
    omega
  have hm1_le : m + 1 ≤ 2 ^ (L + 1) := by omega
  have hpow_le : (m + 1) ^ d ≤ 2 ^ ((L + 1) * d) := by
    calc (m + 1) ^ d ≤ (2 ^ (L + 1)) ^ d := Nat.pow_le_pow_left hm1_le d
      _ = 2 ^ ((L + 1) * d) := by rw [← pow_mul]
  have hsm_lt : s m < 2 ^ (Nat.log 2 (c + 1) + 1 + (L + 1) * d) := by
    calc s m ≤ c * (m + 1) ^ d := hcd m
      _ < 2 ^ (Nat.log 2 (c + 1) + 1) * (m + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.succ_pos m))
      _ ≤ 2 ^ (Nat.log 2 (c + 1) + 1) * 2 ^ ((L + 1) * d) :=
          Nat.mul_le_mul_left _ hpow_le
      _ = 2 ^ (Nat.log 2 (c + 1) + 1 + (L + 1) * d) := by rw [← pow_add]
  have hexp : Nat.log 2 (c + 1) + 1 + (L + 1) * d ≤ L ^ 2 / 32 := by
    have hL64 : 64 ≤ L := (le_max_left _ _).trans hL
    have hLlin : 32 * (Nat.log 2 (c + 1) + 2 * d + 2) ≤ L := (le_max_right _ _).trans hL
    have h1 : (L + 1) * d ≤ 2 * L * d := by nlinarith
    have h2 : 32 * (Nat.log 2 (c + 1) + 1 + 2 * L * d) ≤ L ^ 2 := by nlinarith
    omega
  exact hsm_lt.trans_le (Nat.pow_le_pow_right (by omega) hexp)

/-- **Superpolynomial lower bound for `universalPairingPoly`**: over every field `K`, for all
sufficiently large `m`, every syntactically multilinear arithmetic formula computing
`universalPairingPoly K m` has node count at least `2 ^ ((Nat.log 2 m) ^ 2 / 32)`. -/
theorem universalPairing_formula_lowerBound (K : Type u) [Field K] :
    ∀ᶠ m : ℕ in atTop, ∀ F : Formula (arithSignature K) (universalPairingVars m),
      F.IsSyntacticMultilinear → F.arithPoly = universalPairingPoly K m →
      2 ^ ((Nat.log 2 m) ^ 2 / 32) ≤ F.nodeCount := by
  filter_upwards [Formula.IsSyntacticMultilinear.eventually_superpoly_of_fullRank K] with m hm
  intro F hml hcomp
  exact hm (mainVars m) (universalPairingPoly K m) F (card_mainVars m)
    (exists_partialEvalX_fullRank_universalPairingPoly K m) hml hcomp

/-- Over every field `K` and for every constant exponent `c`, every syntactically multilinear
formula computing `universalPairingPoly K m` eventually has node count strictly greater than
`(universalPairingVars m) ^ c` (superpolynomial in the total number of variables). -/
theorem universalPairing_eventually_superpoly_vars (K : Type u) [Field K] (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ F : Formula (arithSignature K) (universalPairingVars m),
      F.IsSyntacticMultilinear → F.arithPoly = universalPairingPoly K m →
      (universalPairingVars m) ^ c < F.nodeCount := by
  have hpoly : PolynomiallyBounded (fun m => (universalPairingVars m) ^ c) := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨15000 ^ c, 7 * c, fun m => ?_⟩
    calc (universalPairingVars m) ^ c
        ≤ (15000 * (m + 1) ^ 7) ^ c := Nat.pow_le_pow_left (universalPairingVars_le m) c
      _ = 15000 ^ c * (m + 1) ^ (7 * c) := by rw [mul_pow, ← pow_mul]
  filter_upwards [universalPairing_formula_lowerBound K,
    eventually_lt_two_pow_log_sq_div hpoly] with m hlb hlt
  intro F hml hcomp
  exact hlt.trans_le (hlb F hml hcomp)

/-- Over every field `K`, the universal pairing family has no polynomial-size syntactically
multilinear formulas. -/
theorem universalPairingFamily_not_mem_multilinearFormulaPoly (K : Type u) [Field K] :
    universalPairingFamily K ∉ MultilinearFormulaPoly K := by
  rintro ⟨s, hs, hF⟩
  have hev : ∀ᶠ m : ℕ in atTop,
      (∀ F : Formula (arithSignature K) (universalPairingVars m),
        F.IsSyntacticMultilinear → F.arithPoly = universalPairingPoly K m →
        2 ^ ((Nat.log 2 m) ^ 2 / 32) ≤ F.nodeCount) ∧
      s m < 2 ^ ((Nat.log 2 m) ^ 2 / 32) :=
    (universalPairing_formula_lowerBound K).and (eventually_lt_two_pow_log_sq_div hs)
  obtain ⟨m, hlb, hlt⟩ := hev.exists
  obtain ⟨F, hml, hpoly, hnode⟩ := hF m
  exact (hlt.trans_le (hlb F hml hpoly)).not_ge hnode

/-- Over every field `K`, the universal pairing family does not belong to `MultilinearNC1 K`. -/
theorem universalPairingFamily_not_mem_multilinearNC1 (K : Type u) [Field K] :
    universalPairingFamily K ∉ MultilinearNC1 K := fun h =>
  universalPairingFamily_not_mem_multilinearFormulaPoly K
    (multilinearNC1_subset_multilinearFormulaPoly h)

/-- **Strict separation `multilinear-NC^1 ⊂ multilinear-NC^2`**: over every field `K`,
`MultilinearNC1 K` is a strict subset of `MultilinearNC2 K`, witnessed by
`universalPairingFamily K`. -/
theorem multilinearNC1_ssubset_multilinearNC2 (K : Type u) [Field K] :
    MultilinearNC1 K ⊂ MultilinearNC2 K :=
  ⟨multilinearNC1_subset_multilinearNC2, fun hsub =>
    universalPairingFamily_not_mem_multilinearNC1 K
      (hsub (universalPairingFamily_mem_multilinearNC2 K))⟩

end Separation

/-! ### Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete syntactic multilinear formula computing `1 + X 0 * X 1` in two variables. -/
def examplePairingFormula (K : Type u) [CommSemiring K] : Formula (arithSignature K) 2 :=
  Formula.gate ArithOp.add
    ![Formula.gate (ArithOp.const 1) Fin.elim0,
      Formula.gate ArithOp.mul ![Formula.input 0, Formula.input 1]]

theorem examplePairingFormula_isSyntacticMultilinear (K : Type u) [CommSemiring K] :
    (examplePairingFormula K).IsSyntacticMultilinear := by
  refine ⟨trivial, trivial, trivial, ?_⟩
  simp

theorem examplePairingFormula_arithPoly (K : Type u) [CommSemiring K] :
    (examplePairingFormula K).arithPoly =
      (1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := by
  simp [examplePairingFormula, Formula.arithPoly]

/-- Over every field `K`, `1 + X 0 * X 1` has full partial-derivative matrix rank `2` under the
partition `({0}, {1})`. -/
theorem examplePairingFormula_rank_partialDerivMatrix (K : Type u) [Field K] :
    (partialDerivMatrix ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)}
      (examplePairingFormula K).arithPoly).rank = 2 := by
  let e : ({(0 : Fin 2)} : Finset (Fin 2)) ≃ ({(1 : Fin 2)} : Finset (Fin 2)) :=
    { toFun := fun _ => ⟨1, Finset.mem_singleton_self 1⟩
      invFun := fun _ => ⟨0, Finset.mem_singleton_self 0⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_singleton.mp hy).symm }
  have hpoly : (examplePairingFormula K).arithPoly =
      (pairingPoly ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)} e : MvPolynomial (Fin 2) K) := by
    rw [examplePairingFormula_arithPoly, pairingPoly]
    have huniv : (Finset.univ : Finset ({(0 : Fin 2)} : Finset (Fin 2))) =
        {⟨0, Finset.mem_singleton_self 0⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hx
    rw [huniv, Finset.prod_singleton]
    rfl
  rw [hpoly, rank_partialDerivMatrix_pairingPoly (by decide : Disjoint ({(0 : Fin 2)} : Finset _)
    {(1 : Fin 2)}) e]
  simp

/-- Over every field `K`, `1 + X 0 * X 1` also has full Boolean evaluation matrix rank `2`. -/
theorem examplePairingFormula_rank_evalMatrix (K : Type u) [Field K] :
    (evalMatrix ({(0 : Fin 2)} : Finset (Fin 2)) {(1 : Fin 2)}
      (examplePairingFormula K).arithPoly).rank = 2 := by
  have hml : IsMultilinearOn ({(0 : Fin 2)} ∪ {(1 : Fin 2)})
      (examplePairingFormula K).arithPoly := by
    rw [examplePairingFormula_arithPoly]
    exact (isMultilinearOn_one _).add
      ((isMultilinearOn_X (Finset.mem_singleton_self 0)).mul
        (isMultilinearOn_X (Finset.mem_singleton_self 1)) (by decide))
  rw [rank_evalMatrix_eq_rank_partialDerivMatrix (by decide) hml]
  exact examplePairingFormula_rank_partialDerivMatrix K

/-- Concrete single-variable polynomial family `X 0` witnessing that `MultilinearNC1 K` is
nonempty over every commutative semiring `K`. -/
noncomputable def singleVarFamily (K : Type u) [CommSemiring K] : PolynomialFamily K where
  vars _ := 1
  poly _ := MvPolynomial.X 0

theorem singleVarFamily_mem_multilinearNC1 (K : Type u) [CommSemiring K] :
    singleVarFamily K ∈ MultilinearNC1 K := by
  refine ⟨fun _ => 0, 0, 0, ?_, fun _ => ?_⟩
  · rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => le_rfl⟩
  · exact ⟨Circuit.wiring (arithSignature K) id, trivial, rfl, le_rfl,
      (Circuit.depth_le_iff _).2 fun _ => Nat.zero_le _⟩

end ConcreteWitnesses

end Cslib.Circuits.Arithmetic
