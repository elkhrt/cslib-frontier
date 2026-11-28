module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Comb
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Slice
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formula Characterization of `VNP`

Self-contained proof that over any commutative ring `K`, every polynomial family in Valiant's
class `VNP K` can be written as a Boolean sum of a polynomial-size family of arithmetic formulas,
via Strassen homogenization and an interval-split binary parse-tree sum.

## Main results

* `Cslib.Circuits.Arithmetic.exists_formula_booleanSum_of_circuit`: every bounded-degree circuit
  polynomial is a Boolean sum of a polynomial-size arithmetic formula.
* `Cslib.Circuits.Arithmetic.exists_formula_booleanSum_of_mem_VNP`: every `g ∈ VNP K` is a
  Boolean sum of a polynomial-size family of arithmetic formulas.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

section ParseTreeFormula

variable {K : Type*} [CommRing K]

/-- Boolean variable index type for the degree `k + 2` parse-tree formula on `wCard` wires. -/
private abbrev TreeVar (wCard k : ℕ) :=
  ((Fin (k + 1) × Fin (k + 2)) ⊕ (Fin (k + 1) × Fin (k + 2))) ⊕
    ((Fin (k + 1) × Fin wCard) ⊕ (Fin (k + 2) × Fin wCard))

/-- Exact count of Boolean variables for the degree `k + 2` parse-tree formula. -/
private def treeVarCount (wCard k : ℕ) : ℕ :=
  ((k + 1) * (k + 2) + (k + 1) * (k + 2)) + ((k + 1) * wCard + (k + 2) * wCard)

private def treeVarEquiv (wCard k : ℕ) : TreeVar wCard k ≃ Fin (treeVarCount wCard k) :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv) |>.trans finSumFinEquiv

private theorem treeVarCount_mono {wCard k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    treeVarCount wCard k₁ ≤ treeVarCount wCard k₂ := by
  unfold treeVarCount
  nlinarith

private def ptWEq (N s : ℕ) : Fin (N + s) ≃ Wire N s :=
  finSumFinEquiv.symm.trans (Wire.equiv N s).symm

private def ptVarL (N s k : ℕ) (m : Fin (k + 1)) (a : Fin (k + 2)) :
    Fin (N + treeVarCount (N + s) k) :=
  Fin.natAdd N (treeVarEquiv (N + s) k (Sum.inl (Sum.inl (m, a))))

private def ptVarR (N s k : ℕ) (m : Fin (k + 1)) (b : Fin (k + 2)) :
    Fin (N + treeVarCount (N + s) k) :=
  Fin.natAdd N (treeVarEquiv (N + s) k (Sum.inl (Sum.inr (m, b))))

private def ptVarW (N s k : ℕ) (m : Fin (k + 1)) (u : Fin (N + s)) :
    Fin (N + treeVarCount (N + s) k) :=
  Fin.natAdd N (treeVarEquiv (N + s) k (Sum.inr (Sum.inl (m, u))))

private def ptVarLeaf (N s k : ℕ) (i : Fin (k + 2)) (u : Fin (N + s)) :
    Fin (N + treeVarCount (N + s) k) :=
  Fin.natAdd N (treeVarEquiv (N + s) k (Sum.inr (Sum.inr (i, u))))

private def ptGuardL (N s k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fProdFin (k + 1) fun m =>
    fMul (fOneHot (fun a : Fin (k + 2) => ptVarL N s k m a))
      (fProdFin (k + 2) fun a =>
        if m.1 < a.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarL N s k m a)))
        else fConst 1)

private def ptGuardR (N s k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fProdFin (k + 1) fun m =>
    fMul (fOneHot (fun b : Fin (k + 2) => ptVarR N s k m b))
      (fProdFin (k + 2) fun b =>
        if b.1 ≤ m.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarR N s k m b)))
        else fConst 1)

private def ptGuardW (N s k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fProdFin (k + 1) fun m => fOneHot (fun u : Fin (N + s) => ptVarW N s k m u)

private def ptGuardLeaf (N s k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fProdFin (k + 2) fun i => fOneHot (fun u : Fin (N + s) => ptVarLeaf N s k i u)

private def ptGuard (N s k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fMul (fMul (ptGuardL (K := K) N s k) (ptGuardR N s k))
    (fMul (ptGuardW N s k) (ptGuardLeaf N s k))

private def ptRootInd (N s k : ℕ) (a b : Fin (k + 2)) (u : Fin (N + s)) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  if a = b then .input (ptVarLeaf N s k a u)
  else
    fSumFin (k + 1) fun m =>
      if a.1 ≤ m.1 ∧ m.1 < b.1 then
        fMul (.input (ptVarL N s k m a))
          (fMul (.input (ptVarR N s k m b)) (.input (ptVarW N s k m u)))
      else fConst 0

private noncomputable def ptNode {N s : ℕ} (p : Program (arithSignature K) N s) (k : ℕ)
    (m : Fin (k + 1)) : Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fSumFin (k + 2) fun a => fSumFin (k + 2) fun b =>
    if a.1 ≤ m.1 ∧ m.1 < b.1 then
      fMul (fMul (.input (ptVarL N s k m a)) (.input (ptVarR N s k m b)))
        (fSumFin (N + s) fun w => fMul (.input (ptVarW N s k m w))
          (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
            (fSumFin (N + s) fun v =>
              fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                (ptWEq N s u) (ptWEq N s v)))
                (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v))))
    else fConst 0

private noncomputable def ptLeafVal {N s : ℕ} (p : Program (arithSignature K) N s) (k : ℕ)
    (i : Fin (k + 2)) : Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fSumFin (N + s) fun u =>
    fMul (.input (ptVarLeaf N s k i u))
      (fSumFin N fun j =>
        fMul (fConst (progAlpha p (ptWEq N s u) j))
          (.input (Fin.castAdd (treeVarCount (N + s) k) j)))

/-- Degree `k + 2` parse-tree arithmetic formula for wire `wOut` of program `p`, in
`N + treeVarCount (N + s) k` variables. -/
private noncomputable def parseTreeFormula {N s : ℕ}
    (p : Program (arithSignature K) N s) (wOut : Wire N s) (k : ℕ) :
    Formula (arithSignature K) (N + treeVarCount (N + s) k) :=
  fMul (ptGuard (K := K) N s k)
    (fMul (ptRootInd N s k ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ((ptWEq N s).symm wOut))
      (fMul (fProdFin (k + 1) (ptNode p k)) (fProdFin (k + 2) (ptLeafVal p k))))

private theorem size_ptGuardL (N s k : ℕ) :
    (ptGuardL (K := K) N s k).size ≤ 35 * (N + s + k + 2) ^ 3 := by
  set M := N + s + k + 2
  have hk2 : k + 2 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  unfold ptGuardL
  refine (size_fProdFin (k + 1) _).trans ?_
  have hstep (m : Fin (k + 1)) :
      (fMul (fOneHot (K := K) (fun a : Fin (k + 2) => ptVarL N s k m a))
        (fProdFin (k + 2) fun a =>
          if m.1 < a.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarL N s k m a)))
          else fConst 1)).size ≤ 30 * M ^ 2 := by
    rw [size_fMul]
    have h1 := size_fOneHot (K := K) (fun a : Fin (k + 2) => ptVarL N s k m a)
    have h2 : (fProdFin (K := K) (k + 2) fun a =>
        if m.1 < a.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarL N s k m a)))
        else fConst 1).size ≤ 1 + 5 * (k + 2) := by
      refine (size_fProdFin (k + 2) _).trans ?_
      have hle : ∑ a : Fin (k + 2),
          (if m.1 < a.1 then fAdd (fConst (K := K) 1)
              (fMul (fConst (-1)) (.input (ptVarL N s k m a)))
            else fConst 1).size ≤ ∑ _a : Fin (k + 2), 4 :=
        Finset.sum_le_sum fun a _ => by
          split_ifs <;> simp [size_fAdd, size_fMul, size_fConst, Formula.size]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    have hk3 : k + 2 + 1 ≤ M + 1 := by omega
    have hsq : (k + 2 + 1) ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left hk3 2
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin (k + 1)) _ => hstep m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  nlinarith

private theorem size_ptGuardR (N s k : ℕ) :
    (ptGuardR (K := K) N s k).size ≤ 35 * (N + s + k + 2) ^ 3 := by
  set M := N + s + k + 2
  have hk2 : k + 2 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  unfold ptGuardR
  refine (size_fProdFin (k + 1) _).trans ?_
  have hstep (m : Fin (k + 1)) :
      (fMul (fOneHot (K := K) (fun b : Fin (k + 2) => ptVarR N s k m b))
        (fProdFin (k + 2) fun b =>
          if b.1 ≤ m.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarR N s k m b)))
          else fConst 1)).size ≤ 30 * M ^ 2 := by
    rw [size_fMul]
    have h1 := size_fOneHot (K := K) (fun b : Fin (k + 2) => ptVarR N s k m b)
    have h2 : (fProdFin (K := K) (k + 2) fun b =>
        if b.1 ≤ m.1 then fAdd (fConst 1) (fMul (fConst (-1)) (.input (ptVarR N s k m b)))
        else fConst 1).size ≤ 1 + 5 * (k + 2) := by
      refine (size_fProdFin (k + 2) _).trans ?_
      have hle : ∑ b : Fin (k + 2),
          (if b.1 ≤ m.1 then fAdd (fConst (K := K) 1)
              (fMul (fConst (-1)) (.input (ptVarR N s k m b)))
            else fConst 1).size ≤ ∑ _b : Fin (k + 2), 4 :=
        Finset.sum_le_sum fun b _ => by
          split_ifs <;> simp [size_fAdd, size_fMul, size_fConst, Formula.size]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    have hk3 : k + 2 + 1 ≤ M + 1 := by omega
    have hsq : (k + 2 + 1) ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left hk3 2
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin (k + 1)) _ => hstep m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  nlinarith

private theorem size_ptGuardW (N s k : ℕ) :
    (ptGuardW (K := K) N s k).size ≤ 20 * (N + s + k + 2) ^ 3 := by
  set M := N + s + k + 2
  have hM2 : 2 ≤ M := by omega
  unfold ptGuardW
  refine (size_fProdFin (k + 1) _).trans ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin (k + 1)) _ =>
    size_fOneHot (K := K) (fun u : Fin (N + s) => ptVarW N s k m u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hNs : N + s + 1 ≤ M := by omega
  have hsq : (N + s + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNs 2
  have hk1 : k + 1 ≤ M := by omega
  have hmul : (k + 1) * (12 * (N + s + 1) ^ 2) ≤ M * (12 * M ^ 2) :=
    Nat.mul_le_mul hk1 (Nat.mul_le_mul_left 12 hsq)
  have hpow3 : M ^ 3 = M * M ^ 2 := by ring
  nlinarith

private theorem size_ptGuardLeaf (N s k : ℕ) :
    (ptGuardLeaf (K := K) N s k).size ≤ 20 * (N + s + k + 2) ^ 3 := by
  set M := N + s + k + 2
  have hM2 : 2 ≤ M := by omega
  unfold ptGuardLeaf
  refine (size_fProdFin (k + 2) _).trans ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (k + 2)) _ =>
    size_fOneHot (K := K) (fun u : Fin (N + s) => ptVarLeaf N s k i u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hNs : N + s + 1 ≤ M := by omega
  have hsq : (N + s + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNs 2
  have hk2 : k + 2 ≤ M := by omega
  have hmul : (k + 2) * (12 * (N + s + 1) ^ 2) ≤ M * (12 * M ^ 2) :=
    Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 12 hsq)
  have hpow3 : M ^ 3 = M * M ^ 2 := by ring
  nlinarith

private theorem size_ptRootInd (N s k : ℕ) (a b : Fin (k + 2)) (u : Fin (N + s)) :
    (ptRootInd (K := K) N s k a b u).size ≤ 4 * (N + s + k + 2) := by
  unfold ptRootInd
  split_ifs
  · simp [Formula.size]
  · refine (size_fSumFin (k + 1) _).trans ?_
    have hle : ∑ m : Fin (k + 1),
        (if a.1 ≤ m.1 ∧ m.1 < b.1 then
          fMul (.input (ptVarL N s k m a))
            (fMul (.input (ptVarR N s k m b)) (.input (ptVarW N s k m u)))
        else fConst (K := K) 0).size ≤ ∑ _m : Fin (k + 1), 2 :=
      Finset.sum_le_sum fun m _ => by
        split_ifs <;> simp [size_fMul, size_fConst, Formula.size]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega

private theorem size_ptNode {N s : ℕ} (p : Program (arithSignature K) N s) (k : ℕ)
    (m : Fin (k + 1)) :
    (ptNode p k m).size ≤ 50 * (N + s + k + 2) ^ 6 := by
  set M := N + s + k + 2
  have hM2 : 2 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hNs : N + s ≤ M := by omega
  have hk2 : k + 2 ≤ M := by omega
  unfold ptNode
  refine (size_fSumFin (k + 2) _).trans ?_
  have hA (a : Fin (k + 2)) :
      (fSumFin (k + 2) fun b =>
        if a.1 ≤ m.1 ∧ m.1 < b.1 then
          fMul (fMul (.input (ptVarL N s k m a)) (.input (ptVarR N s k m b)))
            (fSumFin (N + s) fun w => fMul (.input (ptVarW N s k m w))
              (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                (fSumFin (N + s) fun v =>
                  fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                    (ptWEq N s u) (ptWEq N s v)))
                    (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v))))
        else fConst 0).size ≤ 40 * M ^ 5 := by
    refine (size_fSumFin (k + 2) _).trans ?_
    have hB (b : Fin (k + 2)) :
        (if a.1 ≤ m.1 ∧ m.1 < b.1 then
          fMul (fMul (.input (ptVarL N s k m a)) (.input (ptVarR N s k m b)))
            (fSumFin (N + s) fun w => fMul (.input (ptVarW N s k m w))
              (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                (fSumFin (N + s) fun v =>
                  fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                    (ptWEq N s u) (ptWEq N s v)))
                    (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v))))
        else fConst 0).size ≤ 30 * M ^ 4 := by
      split_ifs
      · rw [size_fMul, size_fMul]
        simp only [Formula.size]
        have hW :
            (fSumFin (N + s) fun w => fMul (.input (ptVarW N s k m w))
              (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                (fSumFin (N + s) fun v =>
                  fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                    (ptWEq N s u) (ptWEq N s v)))
                    (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v)))).size ≤ 25 * M ^ 4 := by
          refine (size_fSumFin (N + s) _).trans ?_
          have hW1 (w : Fin (N + s)) :
              (fMul (.input (ptVarW N s k m w))
                (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                  (fSumFin (N + s) fun v =>
                    fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                      (ptWEq N s u) (ptWEq N s v)))
                      (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v)))).size ≤ 20 * M ^ 3 := by
            rw [size_fMul]
            simp only [Formula.size]
            have hU :
                (fSumFin (N + s) fun u => fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                  (fSumFin (N + s) fun v =>
                    fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                      (ptWEq N s u) (ptWEq N s v)))
                      (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v))).size ≤ 18 * M ^ 3 := by
              refine (size_fSumFin (N + s) _).trans ?_
              have hU1 (u : Fin (N + s)) :
                  (fMul (ptRootInd N s k a ⟨m.1, by omega⟩ u)
                    (fSumFin (N + s) fun v =>
                      fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                        (ptWEq N s u) (ptWEq N s v)))
                        (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v))).size ≤ 15 * M ^ 2 := by
                rw [size_fMul]
                have hL := size_ptRootInd (K := K) N s k a ⟨m.1, by omega⟩ u
                have hV :
                    (fSumFin (N + s) fun v =>
                      fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                        (ptWEq N s u) (ptWEq N s v)))
                        (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v)).size ≤ 10 * M ^ 2 := by
                  refine (size_fSumFin (N + s) _).trans ?_
                  have hV1 (v : Fin (N + s)) :
                      (fMul (fConst (progBeta p (ptWEq N s w) (b.1 - a.1 + 1) (m.1 - a.1 + 1)
                        (ptWEq N s u) (ptWEq N s v)))
                        (ptRootInd N s k ⟨m.1 + 1, by omega⟩ b v)).size ≤ 6 * M := by
                    rw [size_fMul, size_fConst]
                    have hR := size_ptRootInd (K := K) N s k ⟨m.1 + 1, by omega⟩ b v
                    omega
                  have hsumV := Finset.sum_le_sum (s := Finset.univ) fun (v : Fin (N + s)) _ =>
                    hV1 v
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul] at hsumV
                  nlinarith
                nlinarith
              have hsumU := Finset.sum_le_sum (s := Finset.univ) fun (u : Fin (N + s)) _ => hU1 u
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul] at hsumU
              nlinarith
            nlinarith [pow_pos hMpos 3]
          have hsumW := Finset.sum_le_sum (s := Finset.univ) fun (w : Fin (N + s)) _ => hW1 w
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumW
          have hmulW : (N + s) * (20 * M ^ 3) ≤ M * (20 * M ^ 3) := Nat.mul_le_mul hNs le_rfl
          have hpow4 : M ^ 4 = M * M ^ 3 := by ring
          nlinarith [pow_pos hMpos 3]
        nlinarith [pow_pos hMpos 4]
      · rw [size_fConst]; nlinarith [pow_pos hMpos 4]
    have hsumB := Finset.sum_le_sum (s := Finset.univ) fun (b : Fin (k + 2)) _ => hB b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumB
    have hmulB : (k + 2) * (30 * M ^ 4) ≤ M * (30 * M ^ 4) := Nat.mul_le_mul hk2 le_rfl
    have hpow5 : M ^ 5 = M * M ^ 4 := by ring
    nlinarith [pow_pos hMpos 4]
  have hsumA := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin (k + 2)) _ => hA a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumA
  have hmulA : (k + 2) * (40 * M ^ 5) ≤ M * (40 * M ^ 5) := Nat.mul_le_mul hk2 le_rfl
  have hpow6 : M ^ 6 = M * M ^ 5 := by ring
  nlinarith [pow_pos hMpos 5]

private theorem size_ptLeafVal {N s : ℕ} (p : Program (arithSignature K) N s) (k : ℕ)
    (i : Fin (k + 2)) :
    (ptLeafVal p k i).size ≤ 10 * (N + s + k + 2) ^ 2 := by
  set M := N + s + k + 2
  have hM2 : 2 ≤ M := by omega
  have hNs : N + s ≤ M := by omega
  have hN : N ≤ M := by omega
  unfold ptLeafVal
  refine (size_fSumFin (N + s) _).trans ?_
  have hU (u : Fin (N + s)) :
      (fMul (.input (ptVarLeaf N s k i u))
        (fSumFin N fun j => fMul (fConst (progAlpha p (ptWEq N s u) j))
          (.input (Fin.castAdd (treeVarCount (N + s) k) j)))).size ≤ 6 * M := by
    rw [size_fMul]
    simp only [Formula.size]
    have hJ : (fSumFin N fun j => fMul (fConst (progAlpha p (ptWEq N s u) j))
        (.input (Fin.castAdd (treeVarCount (N + s) k) j))).size ≤ 4 * M := by
      refine (size_fSumFin N _).trans ?_
      have hsumJ : ∑ j : Fin N,
          (fMul (fConst (progAlpha p (ptWEq N s u) j))
            (.input (Fin.castAdd (treeVarCount (N + s) k) j))).size = 2 * N := by
        simp [size_fMul, size_fConst, Formula.size, mul_comm]
      omega
    omega
  have hsumU := Finset.sum_le_sum (s := Finset.univ) fun (u : Fin (N + s)) _ => hU u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumU
  nlinarith

/-- Explicit polynomial size bound on `parseTreeFormula`. -/
private theorem size_parseTreeFormula {N s : ℕ}
    (p : Program (arithSignature K) N s) (wOut : Wire N s) (k : ℕ) :
    (parseTreeFormula p wOut k).size ≤ 1000 * (N + s + k + 2) ^ 7 := by
  set M := N + s + k + 2 with hM_def
  have hM2 : 2 ≤ M := by omega
  have hMpos : 0 < M := by omega
  unfold parseTreeFormula ptGuard
  rw [size_fMul, size_fMul, size_fMul, size_fMul, size_fMul, size_fMul]
  have hgL : (ptGuardL (K := K) N s k).size ≤ 35 * M ^ 3 := size_ptGuardL N s k
  have hgR : (ptGuardR (K := K) N s k).size ≤ 35 * M ^ 3 := size_ptGuardR N s k
  have hgW : (ptGuardW (K := K) N s k).size ≤ 20 * M ^ 3 := size_ptGuardW N s k
  have hgLf : (ptGuardLeaf (K := K) N s k).size ≤ 20 * M ^ 3 := size_ptGuardLeaf N s k
  have hRoot : (ptRootInd (K := K) N s k ⟨0, by omega⟩ ⟨k + 1, by omega⟩
      ((ptWEq N s).symm wOut)).size ≤ 4 * M :=
    size_ptRootInd N s k ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ((ptWEq N s).symm wOut)
  have hNodes : (fProdFin (k + 1) (ptNode p k)).size ≤ 100 * M ^ 7 := by
    refine (size_fProdFin (k + 1) _).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin (k + 1)) _ =>
      (size_ptNode p k m : (ptNode p k m).size ≤ 50 * M ^ 6)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [← hM_def] at hsum
    have hk1 : k + 1 ≤ M := by omega
    have hmul : (k + 1) * (50 * M ^ 6) ≤ M * (50 * M ^ 6) := Nat.mul_le_mul hk1 le_rfl
    have hpow7 : M ^ 7 = M * M ^ 6 := by ring
    nlinarith [pow_pos hMpos 6]
  have hLeaves : (fProdFin (k + 2) (ptLeafVal p k)).size ≤ 20 * M ^ 3 := by
    refine (size_fProdFin (k + 2) _).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (k + 2)) _ =>
      (size_ptLeafVal p k i : (ptLeafVal p k i).size ≤ 10 * M ^ 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [← hM_def] at hsum
    have hk2 : k + 2 ≤ M := by omega
    have hmul : (k + 2) * (10 * M ^ 2) ≤ M * (10 * M ^ 2) := Nat.mul_le_mul hk2 le_rfl
    have hpow3 : M ^ 3 = M * M ^ 2 := by ring
    nlinarith [pow_pos hMpos 2]
  have hpow3 : M ^ 3 ≤ M ^ 7 := Nat.pow_le_pow_right hMpos (by decide)
  have hpow1 : M ≤ M ^ 7 := by
    have h1 : M ^ 1 ≤ M ^ 7 := Nat.pow_le_pow_right hMpos (by decide)
    simpa using h1
  nlinarith [pow_pos hMpos 7]

/-- Canonical Boolean assignment corresponding to a slice configuration `c`. -/
private def cfgToBool {N s k : ℕ} (c : SliceCfg (Wire N s) 0 (k + 1)) :
    TreeVar (N + s) k → Bool
  | Sum.inl (Sum.inl (m, a)) => decide (a = c.lOff ⟨m.1, by omega⟩)
  | Sum.inl (Sum.inr (m, b)) => decide (b = c.rOff ⟨m.1, by omega⟩)
  | Sum.inr (Sum.inl (m, u)) => decide (ptWEq N s u = c.wInt ⟨m.1, by omega⟩)
  | Sum.inr (Sum.inr (i, u)) => decide (ptWEq N s u = c.wLeaf ⟨i.1, by omega⟩)

private theorem cfgToBool_injective {N s k : ℕ} :
    Function.Injective (cfgToBool (N := N) (s := s) (k := k)) := by
  intro c₁ c₂ h
  cases c₁ with | mk l1 r1 wi1 wl1 =>
  cases c₂ with | mk l2 r2 wi2 wl2 =>
  congr 1
  · funext j
    have := congrFun h (Sum.inl (Sum.inl (⟨j.1, by omega⟩, l1 j)))
    simpa [cfgToBool] using this
  · funext j
    have := congrFun h (Sum.inl (Sum.inr (⟨j.1, by omega⟩, r1 j)))
    simpa [cfgToBool] using this
  · funext j
    have := congrFun h (Sum.inr (Sum.inl (⟨j.1, by omega⟩, (ptWEq N s).symm (wi1 j))))
    simpa [cfgToBool] using this
  · funext i
    have := congrFun h (Sum.inr (Sum.inr (⟨i.1, by omega⟩, (ptWEq N s).symm (wl1 i))))
    simpa [cfgToBool] using this

/-- An assignment `e` is valid iff it encodes an in-bounds slice configuration on `[0, k + 1]`. -/
private def IsValidAssign {N s k : ℕ} (e : TreeVar (N + s) k → Bool) : Prop :=
  ∃ c : SliceCfg (Wire N s) 0 (k + 1), c.inBounds ∧ e = cfgToBool c

private theorem eval_ptGuard {N s k : ℕ} (e : TreeVar (N + s) k → Bool)
    [Decidable (IsValidAssign e)] :
    let eB : (TreeVar (N + s) k → Bool) ≃ (Fin (treeVarCount (N + s) k) → Bool) :=
      Equiv.arrowCongr (treeVarEquiv (N + s) k) (Equiv.refl Bool)
    projection (booleanAssignment (n := N) (K := K) (eB e)) (fPoly (ptGuard N s k)) =
      if IsValidAssign e then 1 else 0 := by
  classical
  intro eB
  let ρ := booleanAssignment (n := N) (K := K) (eB e)
  have hρ_var (x : TreeVar (N + s) k) :
      ρ (Fin.natAdd N (treeVarEquiv (N + s) k x)) = Sum.inr (bif e x then (1 : K) else 0) := by
    simp [ρ, booleanAssignment, eB, Equiv.arrowCongr]
  have hρ_X (x : TreeVar (N + s) k) :
      projection ρ (X (Fin.natAdd N (treeVarEquiv (N + s) k x)) :
          MvPolynomial (Fin (N + treeVarCount (N + s) k)) K) =
        if e x then 1 else 0 := by
    rw [projection_X, hρ_var x, Sum.elim_inr]
    cases e x <;> simp
  have hOH_L (m : Fin (k + 1)) :
      projection ρ (fPoly (fOneHot (fun a : Fin (k + 2) => ptVarL N s k m a))) =
        if ∃! a : Fin (k + 2), e (Sum.inl (Sum.inl (m, a))) = true then 1 else 0 := by
    unfold ptVarL
    rw [eval_fOneHot ρ _ (fun a => e (Sum.inl (Sum.inl (m, a)))) (fun a => hρ_var _)]
    simp only [card_filter_true_eq_one_iff]
  have hOH_R (m : Fin (k + 1)) :
      projection ρ (fPoly (fOneHot (fun b : Fin (k + 2) => ptVarR N s k m b))) =
        if ∃! b : Fin (k + 2), e (Sum.inl (Sum.inr (m, b))) = true then 1 else 0 := by
    unfold ptVarR
    rw [eval_fOneHot ρ _ (fun b => e (Sum.inl (Sum.inr (m, b)))) (fun b => hρ_var _)]
    simp only [card_filter_true_eq_one_iff]
  have hOH_W (m : Fin (k + 1)) :
      projection ρ (fPoly (fOneHot (fun u : Fin (N + s) => ptVarW N s k m u))) =
        if ∃! u : Fin (N + s), e (Sum.inr (Sum.inl (m, u))) = true then 1 else 0 := by
    unfold ptVarW
    rw [eval_fOneHot ρ _ (fun u => e (Sum.inr (Sum.inl (m, u)))) (fun u => hρ_var _)]
    simp only [card_filter_true_eq_one_iff]
  have hOH_Leaf (i : Fin (k + 2)) :
      projection ρ (fPoly (fOneHot (fun u : Fin (N + s) => ptVarLeaf N s k i u))) =
        if ∃! u : Fin (N + s), e (Sum.inr (Sum.inr (i, u))) = true then 1 else 0 := by
    unfold ptVarLeaf
    rw [eval_fOneHot ρ _ (fun u => e (Sum.inr (Sum.inr (i, u)))) (fun u => hρ_var _)]
    simp only [card_filter_true_eq_one_iff]
  have hexpand : projection ρ (fPoly (ptGuard (K := K) N s k)) =
      (∏ m : Fin (k + 1),
        (if ∃! a : Fin (k + 2), e (Sum.inl (Sum.inl (m, a))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) *
        ∏ a : Fin (k + 2),
          if m.1 < a.1 then 1 + (-1) * (if e (Sum.inl (Sum.inl (m, a))) then 1 else 0) else 1) *
      (∏ m : Fin (k + 1),
        (if ∃! b : Fin (k + 2), e (Sum.inl (Sum.inr (m, b))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) *
        ∏ b : Fin (k + 2),
          if b.1 ≤ m.1 then 1 + (-1) * (if e (Sum.inl (Sum.inr (m, b))) then 1 else 0) else 1) *
      ((∏ m : Fin (k + 1),
        if ∃! u : Fin (N + s), e (Sum.inr (Sum.inl (m, u))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) *
      (∏ i : Fin (k + 2),
        if ∃! u : Fin (N + s), e (Sum.inr (Sum.inr (i, u))) = true then
          (1 : MvPolynomial (Fin N) K) else 0)) := by
    unfold ptGuard ptGuardL ptGuardR ptGuardW ptGuardLeaf
    simp only [fPoly_mul, fPoly_fProdFin, map_mul, map_prod, hOH_L, hOH_R, hOH_W, hOH_Leaf]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun m _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases hlt : m.1 < a.1
      · simp only [hlt, ↓reduceIte, fPoly_add, fPoly_mul, fPoly_const, fPoly_input, map_add,
          map_mul, map_one, map_neg, ptVarL, hρ_X]
      · simp [hlt, fPoly_const]
    · refine Finset.prod_congr rfl fun m _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases hle : b.1 ≤ m.1
      · simp only [hle, ↓reduceIte, fPoly_add, fPoly_mul, fPoly_const, fPoly_input, map_add,
          map_mul, map_one, map_neg, ptVarR, hρ_X]
      · simp [hle, fPoly_const]
  rw [hexpand]
  by_cases hv : IsValidAssign e
  · rw [ite_eq_left_iff.2 fun h => absurd hv h]
    obtain ⟨c, hB, rfl⟩ := hv
    have h1 (m : Fin (k + 1)) :
        (if ∃! a : Fin (k + 2), cfgToBool c (Sum.inl (Sum.inl (m, a))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) *
        (∏ a : Fin (k + 2),
          if m.1 < a.1 then 1 + (-1) * (if cfgToBool c (Sum.inl (Sum.inl (m, a))) then 1 else 0)
          else 1) = 1 := by
      have hu : ∃! a : Fin (k + 2), cfgToBool c (Sum.inl (Sum.inl (m, a))) = true :=
        ⟨c.lOff ⟨m.1, by omega⟩, by simp [cfgToBool], fun a ha => by simpa [cfgToBool] using ha⟩
      rw [ite_eq_left_iff.2 fun h => absurd hu h, one_mul]
      refine Finset.prod_eq_one fun a _ => ?_
      split_ifs with hlt htrue
      · simp only [cfgToBool, decide_eq_true_eq] at htrue
        have hbm := (hB ⟨m.1, by omega⟩).1
        dsimp only at hbm
        omega
      · ring
      · rfl
    have h2 (m : Fin (k + 1)) :
        (if ∃! b : Fin (k + 2), cfgToBool c (Sum.inl (Sum.inr (m, b))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) *
        (∏ b : Fin (k + 2),
          if b.1 ≤ m.1 then 1 + (-1) * (if cfgToBool c (Sum.inl (Sum.inr (m, b))) then 1 else 0)
          else 1) = 1 := by
      have hu : ∃! b : Fin (k + 2), cfgToBool c (Sum.inl (Sum.inr (m, b))) = true :=
        ⟨c.rOff ⟨m.1, by omega⟩, by simp [cfgToBool], fun b hb => by simpa [cfgToBool] using hb⟩
      rw [ite_eq_left_iff.2 fun h => absurd hu h, one_mul]
      refine Finset.prod_eq_one fun b _ => ?_
      split_ifs with hle htrue
      · simp only [cfgToBool, decide_eq_true_eq] at htrue
        have hbm := (hB ⟨m.1, by omega⟩).2
        dsimp only at hbm
        omega
      · ring
      · rfl
    have h3 (m : Fin (k + 1)) :
        (if ∃! u : Fin (N + s), cfgToBool c (Sum.inr (Sum.inl (m, u))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) = 1 := by
      have hu : ∃! u : Fin (N + s), cfgToBool c (Sum.inr (Sum.inl (m, u))) = true :=
        ⟨(ptWEq N s).symm (c.wInt ⟨m.1, by omega⟩), by simp [cfgToBool],
          fun u hu => by
            simp only [cfgToBool, decide_eq_true_eq] at hu
            exact (ptWEq N s).injective (by simpa using hu)⟩
      rw [ite_eq_left_iff.2 fun h => absurd hu h]
    have h4 (i : Fin (k + 2)) :
        (if ∃! u : Fin (N + s), cfgToBool c (Sum.inr (Sum.inr (i, u))) = true then
          (1 : MvPolynomial (Fin N) K) else 0) = 1 := by
      have hu : ∃! u : Fin (N + s), cfgToBool c (Sum.inr (Sum.inr (i, u))) = true :=
        ⟨(ptWEq N s).symm (c.wLeaf ⟨i.1, by omega⟩), by simp [cfgToBool],
          fun u hu => by
            simp only [cfgToBool, decide_eq_true_eq] at hu
            exact (ptWEq N s).injective (by simpa using hu)⟩
      rw [ite_eq_left_iff.2 fun h => absurd hu h]
    simp only [h1, h2, h3, h4, Finset.prod_const_one, one_mul]
  · rw [ite_eq_right_iff.2 fun h => absurd h hv]
    by_contra hne
    have hne1 (m : Fin (k + 1)) : ∃! a : Fin (k + 2), e (Sum.inl (Sum.inl (m, a))) = true := by
      by_contra hno; apply hne
      have : (∏ m : Fin (k + 1),
          (if ∃! a : Fin (k + 2), e (Sum.inl (Sum.inl (m, a))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) *
          ∏ a : Fin (k + 2),
            if m.1 < a.1 then 1 + (-1) * (if e (Sum.inl (Sum.inl (m, a))) then 1 else 0)
            else 1) = 0 := Finset.prod_eq_zero (mem_univ m) (by simp [hno])
      rw [this, zero_mul, zero_mul]
    have hne2 (m : Fin (k + 1)) : ∃! b : Fin (k + 2), e (Sum.inl (Sum.inr (m, b))) = true := by
      by_contra hno; apply hne
      have : (∏ m : Fin (k + 1),
          (if ∃! b : Fin (k + 2), e (Sum.inl (Sum.inr (m, b))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) *
          ∏ b : Fin (k + 2),
            if b.1 ≤ m.1 then 1 + (-1) * (if e (Sum.inl (Sum.inr (m, b))) then 1 else 0)
            else 1) = 0 := Finset.prod_eq_zero (mem_univ m) (by simp [hno])
      rw [this, mul_zero, zero_mul]
    have hne3 (m : Fin (k + 1)) : ∃! u : Fin (N + s), e (Sum.inr (Sum.inl (m, u))) = true := by
      by_contra hno; apply hne
      have : (∏ m : Fin (k + 1),
          if ∃! u : Fin (N + s), e (Sum.inr (Sum.inl (m, u))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ m) (by simp [hno])
      rw [this, zero_mul, mul_zero]
    have hne4 (i : Fin (k + 2)) : ∃! u : Fin (N + s), e (Sum.inr (Sum.inr (i, u))) = true := by
      by_contra hno; apply hne
      have : (∏ i : Fin (k + 2),
          if ∃! u : Fin (N + s), e (Sum.inr (Sum.inr (i, u))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [hno])
      rw [this, mul_zero, mul_zero]
    choose lFun hlFun hlUniq using hne1
    choose rFun hrFun hrUniq using hne2
    choose wFun hwFun hwUniq using hne3
    choose lfFun hlfFun hlfUniq using hne4
    have hlB (m : Fin (k + 1)) : (lFun m).1 ≤ m.1 := by
      by_contra hgt; apply hne
      have hz : (∏ a : Fin (k + 2),
          if m.1 < a.1 then (1 : MvPolynomial (Fin N) K) +
            (-1) * (if e (Sum.inl (Sum.inl (m, a))) then 1 else 0) else 1) = 0 :=
        Finset.prod_eq_zero (mem_univ (lFun m))
          (by simp [show m.1 < (lFun m).1 by omega, hlFun m])
      have : (∏ m : Fin (k + 1),
          (if ∃! a : Fin (k + 2), e (Sum.inl (Sum.inl (m, a))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) *
          ∏ a : Fin (k + 2),
            if m.1 < a.1 then 1 + (-1) * (if e (Sum.inl (Sum.inl (m, a))) then 1 else 0)
            else 1) = 0 := Finset.prod_eq_zero (mem_univ m) (by rw [hz, mul_zero])
      rw [this, zero_mul, zero_mul]
    have hrB (m : Fin (k + 1)) : m.1 < (rFun m).1 := by
      by_contra hle; apply hne
      have hz : (∏ b : Fin (k + 2),
          if b.1 ≤ m.1 then (1 : MvPolynomial (Fin N) K) +
            (-1) * (if e (Sum.inl (Sum.inr (m, b))) then 1 else 0) else 1) = 0 :=
        Finset.prod_eq_zero (mem_univ (rFun m))
          (by simp [show (rFun m).1 ≤ m.1 by omega, hrFun m])
      have : (∏ m : Fin (k + 1),
          (if ∃! b : Fin (k + 2), e (Sum.inl (Sum.inr (m, b))) = true then
            (1 : MvPolynomial (Fin N) K) else 0) *
          ∏ b : Fin (k + 2),
            if b.1 ≤ m.1 then 1 + (-1) * (if e (Sum.inl (Sum.inr (m, b))) then 1 else 0)
            else 1) = 0 := Finset.prod_eq_zero (mem_univ m) (by rw [hz, mul_zero])
      rw [this, mul_zero, zero_mul]
    let c : SliceCfg (Wire N s) 0 (k + 1) :=
      { lOff := fun j => lFun ⟨j.1, by omega⟩
        rOff := fun j => rFun ⟨j.1, by omega⟩
        wInt := fun j => ptWEq N s (wFun ⟨j.1, by omega⟩)
        wLeaf := fun i => ptWEq N s (lfFun ⟨i.1, by omega⟩) }
    apply hv
    refine ⟨c, fun j => ⟨hlB ⟨j.1, by omega⟩, hrB ⟨j.1, by omega⟩⟩, funext fun x => ?_⟩
    rcases x with (⟨m, a⟩ | ⟨m, b⟩) | (⟨m, u⟩ | ⟨i, u⟩)
    · simp only [cfgToBool, c]
      by_cases ha : a = lFun m
      · subst ha; simp [hlFun m]
      · have hnot : e (Sum.inl (Sum.inl (m, a))) ≠ true := fun h => ha (hlUniq m a h)
        cases hval : e (Sum.inl (Sum.inl (m, a)))
        · simp [ha]
        · exact absurd hval hnot
    · simp only [cfgToBool, c]
      by_cases hb : b = rFun m
      · subst hb; simp [hrFun m]
      · have hnot : e (Sum.inl (Sum.inr (m, b))) ≠ true := fun h => hb (hrUniq m b h)
        cases hval : e (Sum.inl (Sum.inr (m, b)))
        · simp [hb]
        · exact absurd hval hnot
    · simp only [cfgToBool, c]
      by_cases hu : u = wFun m
      · subst hu; simp [hwFun m]
      · have hnot : e (Sum.inr (Sum.inl (m, u))) ≠ true := fun h => hu (hwUniq m u h)
        have hneW : ptWEq N s u ≠ ptWEq N s (wFun m) := fun h => hu ((ptWEq N s).injective h)
        cases hval : e (Sum.inr (Sum.inl (m, u)))
        · simp [hneW]
        · exact absurd hval hnot
    · simp only [cfgToBool, c]
      by_cases hu : u = lfFun i
      · subst hu; simp [hlfFun i]
      · have hnot : e (Sum.inr (Sum.inr (i, u))) ≠ true := fun h => hu (hlfUniq i u h)
        have hneW : ptWEq N s u ≠ ptWEq N s (lfFun i) := fun h => hu ((ptWEq N s).injective h)
        cases hval : e (Sum.inr (Sum.inr (i, u)))
        · simp [hneW]
        · exact absurd hval hnot

private theorem eval_ptRootInd {N s k : ℕ} [Nonempty (Wire N s)]
    (c : SliceCfg (Wire N s) 0 (k + 1)) (a b : Fin (k + 2)) (u : Fin (N + s)) :
    let eB : (TreeVar (N + s) k → Bool) ≃ (Fin (treeVarCount (N + s) k) → Bool) :=
      Equiv.arrowCongr (treeVarEquiv (N + s) k) (Equiv.refl Bool)
    projection (booleanAssignment (n := N) (K := K) (eB (cfgToBool c)))
        (fPoly (ptRootInd N s k a b u)) =
      C (intervalRootInd c.l c.r c.Wint c.Wleaf a.1 b.1 (ptWEq N s u)) := by
  classical
  intro eB
  let ρ := booleanAssignment (n := N) (K := K) (eB (cfgToBool c))
  have hρ_var (x : TreeVar (N + s) k) :
      projection ρ (X (Fin.natAdd N (treeVarEquiv (N + s) k x)) :
          MvPolynomial (Fin (N + treeVarCount (N + s) k)) K) =
        if cfgToBool c x then 1 else 0 := by
    rw [projection_X]
    simp only [ρ, booleanAssignment, Fin.append_right, Sum.elim_inr, eB, Equiv.arrowCongr,
      Equiv.coe_fn_mk]
    cases h : cfgToBool c x <;> simp [h]
  unfold ptRootInd
  by_cases hab : a = b
  · subst hab
    rw [intervalRootInd_self]
    simp only [↓reduceIte, fPoly_input, ptVarLeaf]
    rw [hρ_var, c.Wleaf_apply_of_mem (Nat.zero_le a.1) (by omega)]
    simp only [cfgToBool, Nat.sub_zero, Fin.eta]
    by_cases hu : ptWEq N s u = c.wLeaf a
    · simp [hu]
    · simp [hu, Ne.symm hu]
  · have hab1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    rw [intervalRootInd_of_ne (hab := hab1)]
    simp only [hab, ↓reduceIte, fPoly_fSumFin, map_sum]
    have hbij : (∑ m : Fin (k + 1),
        projection ρ (fPoly (if a.1 ≤ m.1 ∧ m.1 < b.1 then
          fMul (.input (ptVarL N s k m a))
            (fMul (.input (ptVarR N s k m b)) (.input (ptVarW N s k m u)))
        else fConst 0))) =
        ∑ m ∈ Finset.Ico 0 (k + 1),
          if a.1 ≤ m ∧ m < b.1 then
            C (if c.l m = a.1 ∧ c.r m = b.1 ∧ c.Wint m = ptWEq N s u then (1 : K) else 0)
          else 0 := by
      refine Finset.sum_bij (fun (m : Fin (k + 1)) _ => m.1)
        (fun m _ => Finset.mem_Ico.2 ⟨Nat.zero_le _, m.2⟩)
        (fun m₁ _ m₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, (Finset.mem_Ico.1 hm).2⟩, mem_univ _, rfl⟩) ?_
      intro m _
      by_cases hm : a.1 ≤ m.1 ∧ m.1 < b.1
      · simp only [hm, and_self, ↓reduceIte, fPoly_mul, fPoly_input, map_mul, ptVarL, ptVarR,
          ptVarW, hρ_var, cfgToBool, c.l_apply_of_mem (Nat.zero_le m.1) m.2,
          c.r_apply_of_mem (Nat.zero_le m.1) m.2, c.Wint_apply_of_mem (Nat.zero_le m.1) m.2,
          zero_add, Nat.sub_zero, Fin.eta]
        have hcond : (a = c.lOff m ∧ b = c.rOff m ∧ ptWEq N s u = c.wInt m) ↔
            ((c.lOff m).1 = a.1 ∧ (c.rOff m).1 = b.1 ∧ c.wInt m = ptWEq N s u) := by
          constructor
          · rintro ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, h.symm⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨Fin.ext h1.symm, Fin.ext h2.symm, h3.symm⟩
        by_cases hc : a = c.lOff m ∧ b = c.rOff m ∧ ptWEq N s u = c.wInt m
        · have hc' := hcond.1 hc
          rw [ite_eq_left_iff.2 fun h => absurd hc' h]
          simp [hc.1, hc.2.1, hc.2.2]
        · have hc' : ¬((c.lOff m).1 = a.1 ∧ (c.rOff m).1 = b.1 ∧
              c.wInt m = ptWEq N s u) := fun h => hc (hcond.2 h)
          simp only [hc', ↓reduceIte, map_zero]
          by_cases h1 : a = c.lOff m
          · by_cases h2 : b = c.rOff m
            · have h3 : ptWEq N s u ≠ c.wInt m := fun h => hc ⟨h1, h2, h⟩
              simp [h1, h2, h3]
            · simp [h1, h2]
          · simp [h1]
      · simp only [hm, ↓reduceIte, fPoly_const, map_zero]
    rw [hbij, ← Finset.sum_subset (s₁ := Finset.Ico a.1 b.1) (s₂ := Finset.Ico 0 (k + 1))
          (fun m hm => Finset.mem_Ico.2 ⟨Nat.zero_le _, by
            have := (Finset.mem_Ico.1 hm).2; omega⟩)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Ico.1 hm
      simp [hm'.1, hm'.2]
    · intro m _ hnot
      have : ¬(a.1 ≤ m ∧ m < b.1) := fun h => hnot (Finset.mem_Ico.2 h)
      simp [this]

/-- The Boolean sum of `parseTreeFormula p wOut k` equals the degree `k + 2` homogeneous
component `progHomog p wOut (k + 2)`. -/
private theorem booleanSum_parseTreeFormula {N s : ℕ}
    (p : Program (arithSignature K) N s) (wOut : Wire N s) (k : ℕ) :
    booleanSum (treeVarCount (N + s) k) (fPoly (parseTreeFormula p wOut k)) =
      progHomog p wOut (k + 2) := by
  classical
  have : Nonempty (Wire N s) := ⟨wOut⟩
  rw [booleanSum]
  let eB : (TreeVar (N + s) k → Bool) ≃ (Fin (treeVarCount (N + s) k) → Bool) :=
    Equiv.arrowCongr (treeVarEquiv (N + s) k) (Equiv.refl Bool)
  rw [← eB.sum_comp]
  have hbody_cfg (c : SliceCfg (Wire N s) 0 (k + 1)) (hB : c.inBounds) :
      projection (booleanAssignment (n := N) (K := K) (eB (cfgToBool c)))
        (fPoly (parseTreeFormula p wOut k)) =
      C (intervalRootInd c.l c.r c.Wint c.Wleaf 0 (k + 1) wOut *
          ∏ m ∈ Finset.Ico 0 (k + 1),
            intervalNodeWeight (progBeta p) c.l c.r c.Wint c.Wleaf m) *
        ∏ i ∈ Finset.Icc 0 (k + 1), progHomog p (c.Wleaf i) 1 := by
    let ρ := booleanAssignment (n := N) (K := K) (eB (cfgToBool c))
    have hρ_var (x : TreeVar (N + s) k) :
        projection ρ (X (Fin.natAdd N (treeVarEquiv (N + s) k x)) :
            MvPolynomial (Fin (N + treeVarCount (N + s) k)) K) =
          if cfgToBool c x then 1 else 0 := by
      rw [projection_X]
      simp only [ρ, booleanAssignment, Fin.append_right, Sum.elim_inr, eB, Equiv.arrowCongr,
        Equiv.coe_fn_mk]
      cases h : cfgToBool c x <;> simp [h]
    have hρ_in (j : Fin N) :
        projection ρ (X (Fin.castAdd (treeVarCount (N + s) k) j) :
            MvPolynomial (Fin (N + treeVarCount (N + s) k)) K) = X j := by
      simp [ρ, booleanAssignment]
    have hg1 : projection ρ (fPoly (ptGuard (K := K) N s k)) = 1 := by
      have hv := eval_ptGuard (K := K) (N := N) (s := s) (k := k) (cfgToBool c)
      have hisV : IsValidAssign (cfgToBool c) := ⟨c, hB, rfl⟩
      rw [ite_eq_left_iff.2 fun h => absurd hisV h] at hv
      exact hv
    unfold parseTreeFormula
    simp only [fPoly_mul, map_mul]
    rw [hg1, one_mul,
      eval_ptRootInd c ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ((ptWEq N s).symm wOut),
      (ptWEq N s).apply_symm_apply]
    have hnodes_eq :
        projection ρ (fPoly (fProdFin (k + 1) (ptNode p k))) =
        C (∏ m ∈ Finset.Ico 0 (k + 1),
          intervalNodeWeight (progBeta p) c.l c.r c.Wint c.Wleaf m) := by
      simp only [fPoly_fProdFin, map_prod]
      refine Finset.prod_bij (fun (m : Fin (k + 1)) _ => m.1)
        (fun m _ => Finset.mem_Ico.2 ⟨Nat.zero_le _, m.2⟩)
        (fun m₁ _ m₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, (Finset.mem_Ico.1 hm).2⟩, mem_univ _, rfl⟩) ?_
      intro m _
      unfold ptNode
      simp only [fPoly_fSumFin, map_sum]
      let a₀ : Fin (k + 2) := c.lOff m
      let b₀ : Fin (k + 2) := c.rOff m
      let w₀ : Fin (N + s) := (ptWEq N s).symm (c.wInt m)
      have ha₀b₀ : a₀.1 ≤ m.1 ∧ m.1 < b₀.1 := hB m
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp only [ha₀b₀, and_self, ↓reduceIte, fPoly_mul, fPoly_input, fPoly_fSumFin,
            map_mul, map_sum, ptVarL, ptVarR, ptVarW, hρ_var, cfgToBool, Fin.eta, a₀, b₀,
            decide_true, one_mul]
          rw [Finset.sum_eq_single w₀]
          · simp only [w₀, (ptWEq N s).apply_symm_apply, decide_true, ↓reduceIte, one_mul]
            rw [intervalNodeWeight_apply]
            have hl_eq : c.l m.1 = a₀.1 := by
              rw [c.l_apply_of_mem (Nat.zero_le m.1) m.2]; simp [a₀]
            have hr_eq : c.r m.1 = b₀.1 := by
              rw [c.r_apply_of_mem (Nat.zero_le m.1) m.2]; simp [b₀]
            have hw_eq : c.Wint m.1 = c.wInt m := by
              rw [c.Wint_apply_of_mem (Nat.zero_le m.1) m.2]; simp
            rw [hl_eq, hr_eq, hw_eq, map_sum]
            rw [← (ptWEq N s).sum_comp]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [map_sum, ← (ptWEq N s).sum_comp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [eval_ptRootInd c a₀ ⟨m.1, by omega⟩ u,
              eval_ptRootInd c ⟨m.1 + 1, by omega⟩ b₀ v]
            simp only [fPoly_const, projection_C, map_mul]
            ring
          · intro w _ hne
            have hne' : ptWEq N s w ≠ c.wInt m := fun h =>
              hne ((ptWEq N s).injective (by simpa [w₀] using h))
            simp [hne']
          · intro h; exact absurd (mem_univ w₀) h
        · intro b _ hne
          split_ifs
          · simp [fPoly_mul, fPoly_input, ptVarR, hρ_var, cfgToBool, Fin.eta, b₀, hne]
          · simp [fPoly_const]
        · intro h; exact absurd (mem_univ b₀) h
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs
        · simp [fPoly_mul, fPoly_input, ptVarL, hρ_var, cfgToBool, Fin.eta, a₀, hne]
        · simp [fPoly_const]
      · intro h; exact absurd (mem_univ a₀) h
    have hleaves_eq :
        projection ρ (fPoly (fProdFin (k + 2) (ptLeafVal p k))) =
        ∏ i ∈ Finset.Icc 0 (k + 1), progHomog p (c.Wleaf i) 1 := by
      simp only [fPoly_fProdFin, map_prod]
      refine Finset.prod_bij (fun (i : Fin (k + 2)) _ => i.1)
        (fun i _ => Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, by have := (Finset.mem_Icc.1 hi).2; omega⟩, mem_univ _, rfl⟩) ?_
      intro i _
      unfold ptLeafVal
      simp only [fPoly_fSumFin, map_sum]
      let u₀ : Fin (N + s) := (ptWEq N s).symm (c.wLeaf i)
      rw [Finset.sum_eq_single u₀]
      · rw [c.Wleaf_apply_of_mem (Nat.zero_le i.1) (by omega)]
        simp only [fPoly_mul, fPoly_input, fPoly_fSumFin, fPoly_const, map_mul, map_sum,
          projection_C, ptVarLeaf, hρ_var, hρ_in, cfgToBool, Fin.eta, u₀,
          (ptWEq N s).apply_symm_apply, decide_true, ↓reduceIte, one_mul, Nat.sub_zero,
          progHomog_one]
      · intro u _ hne
        have hne' : ptWEq N s u ≠ c.wLeaf i := fun h =>
          hne ((ptWEq N s).injective (by simpa [u₀] using h))
        simp [fPoly_mul, fPoly_input, ptVarLeaf, hρ_var, cfgToBool, Fin.eta, hne']
      · intro h; exact absurd (mem_univ u₀) h
    rw [hnodes_eq, hleaves_eq, ← mul_assoc]
  let Sval : Finset (TreeVar (N + s) k → Bool) := Finset.univ.filter IsValidAssign
  rw [← Finset.sum_subset (Finset.subset_univ Sval)]
  · have hbij :
        (∑ e ∈ Sval, projection (booleanAssignment (eB e)) (fPoly (parseTreeFormula p wOut k))) =
        ∑ c : SliceCfg (Wire N s) 0 (k + 1),
          if c.inBounds then
            C (intervalRootInd c.l c.r c.Wint c.Wleaf 0 (k + 1) wOut *
                ∏ m ∈ Finset.Ico 0 (k + 1),
                  intervalNodeWeight (progBeta p) c.l c.r c.Wint c.Wleaf m) *
              ∏ i ∈ Finset.Icc 0 (k + 1), progHomog p (c.Wleaf i) 1
          else 0 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun c _ => cfgToBool c) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        simp only [Sval, mem_filter, mem_univ, true_and]
        exact ⟨c, hc, rfl⟩
      · intro c₁ _ c₂ _ h; exact cfgToBool_injective h
      · intro e he
        simp only [Sval, mem_filter, mem_univ, true_and] at he
        obtain ⟨c, hB, rfl⟩ := he
        exact ⟨c, by simp [hB], rfl⟩
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        exact (hbody_cfg c hc).symm
    rw [hbij]
    have hmain := sum_sliceCfg_eq_homog (K := K) (W := Wire N s) (P := MvPolynomial (Fin N) K)
      (progHomog p) (progBeta p) (fun w d hd => progHomog_eq_bilinear p w hd)
      (k + 1) 0 (k + 1) (by omega) (Nat.zero_le _) wOut
    simpa only [Nat.sub_zero, algebraMap_eq] using hmain
  · intro e _ hnot
    have hnv : ¬IsValidAssign e := by simpa [Sval] using hnot
    have hv := eval_ptGuard (K := K) (N := N) (s := s) (k := k) e
    rw [ite_eq_right_iff.2 fun h => absurd h hnv] at hv
    unfold parseTreeFormula
    simp only [fPoly_mul, map_mul]
    rw [hv, zero_mul]

/-- **Circuit-to-Boolean-Sum-of-Formula Theorem**: for every arithmetic circuit `c` in `N`
variables of size `s` computing a polynomial of total degree `≤ D` over any commutative ring `K`,
there exists a polynomial-size arithmetic formula `F` in `N + k` variables
 whose Boolean sum equals
`c.polynomial 0`.
-/
theorem exists_formula_booleanSum_of_circuit {N : ℕ}
    (c : Circuit (arithSignature K) N 1) (D : ℕ) (hdeg : (c.polynomial 0).totalDegree ≤ D) :
    ∃ (k : ℕ) (F : Formula (arithSignature K) (N + k)),
      k ≤ 4 * (N + c.size + D + 2) ^ 2 ∧
      F.size ≤ 2000 * (N + c.size + D + 2) ^ 8 ∧
      booleanSum k (F.eval (arithInterpretationWith K C) X) = c.polynomial 0 := by
  let s := c.size
  let wOut := c.outputs 0
  let kMax := treeVarCount (N + s) D
  let degFormula (d : Fin (D + 1)) : Formula (arithSignature K) (N + kMax) :=
    match hd : d.1 with
    | 0 => padFormula (Nat.zero_le kMax) (fConst (progC0 c.program wOut))
    | 1 => padFormula (Nat.zero_le kMax)
        (fSumFin N fun j => fMul (fConst (progAlpha c.program wOut j)) (.input j))
    | k + 2 =>
      padFormula (treeVarCount_mono (show k ≤ D by omega))
        (parseTreeFormula c.program wOut k)
  let F : Formula (arithSignature K) (N + kMax) := fSumFin (D + 1) degFormula
  refine ⟨kMax, F, ?_, ?_, ?_⟩
  · unfold kMax treeVarCount
    nlinarith
  · set M := N + c.size + D + 2
    have hM2 : 2 ≤ M := by omega
    have hMpos : 0 < M := by omega
    have hNsM : N + s ≤ M := by dsimp only [M, s]; omega
    have hD2M : D + 2 ≤ M := by dsimp only [M]; omega
    have hD1M : D + 1 ≤ M := by omega
    have hNM : N ≤ M := by omega
    have hkMax_le : kMax ≤ 4 * M ^ 2 := by
      dsimp only [kMax, treeVarCount]
      nlinarith
    have hpow2 : M ^ 2 ≤ M ^ 7 := Nat.pow_le_pow_right hMpos (by decide)
    have hpow1 : M ≤ M ^ 7 := by
      have h1 : M ^ 1 ≤ M ^ 7 := Nat.pow_le_pow_right hMpos (by decide)
      simpa using h1
    have hdeg_sz (d : Fin (D + 1)) : (degFormula d).size ≤ 1100 * M ^ 7 := by
      dsimp only [degFormula]
      split
      · refine (size_padFormula _ _).trans ?_
        rw [size_fConst, Nat.sub_zero]
        nlinarith [pow_pos hMpos 7]
      · refine (size_padFormula _ _).trans ?_
        have hlin : (fSumFin (K := K) N fun j =>
            fMul (fConst (progAlpha c.program wOut j)) (.input j)).size ≤ 1 + 3 * N := by
          refine (size_fSumFin N _).trans ?_
          have : ∑ j : Fin N,
              (fMul (fConst (progAlpha c.program wOut j)) (.input j)).size = 2 * N := by
            simp [size_fMul, size_fConst, Formula.size, mul_comm]
          omega
        rw [Nat.sub_zero]
        nlinarith [pow_pos hMpos 7]
      · rename_i k hdk
        refine (size_padFormula _ _).trans ?_
        have hpt := size_parseTreeFormula c.program wOut k
        have hMk : N + c.size + k + 2 ≤ M := by omega
        have hpow : (N + c.size + k + 2) ^ 7 ≤ M ^ 7 := Nat.pow_le_pow_left hMk 7
        have hsub : kMax - treeVarCount (N + s) k ≤ kMax := Nat.sub_le _ _
        nlinarith [pow_pos hMpos 7]
    refine (size_fSumFin (D + 1) degFormula).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (d : Fin (D + 1)) _ => hdeg_sz d
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hpow7 : M ^ 7 ≤ M ^ 8 := Nat.pow_le_pow_right hMpos (by decide)
    nlinarith [pow_pos hMpos 7]
  · rw [← fPoly_eq]
    simp only [F, fPoly_fSumFin, booleanSum, map_sum]
    rw [Finset.sum_comm]
    have hterm (d : Fin (D + 1)) :
        (∑ e : Fin kMax → Bool, projection (booleanAssignment e) (fPoly (degFormula d))) =
          progHomog c.program wOut d.1 := by
      change booleanSum kMax (fPoly (degFormula d)) = progHomog c.program wOut d.1
      dsimp only [degFormula]
      split
      · rename_i hd
        rw [hd, booleanSum_padFormula, booleanSum_zero, fPoly_const, progHomog_zero]
      · rename_i hd
        rw [hd, booleanSum_padFormula, booleanSum_zero, fPoly_fSumFin, progHomog_one]
        refine Finset.sum_congr rfl fun j _ => by simp [fPoly_mul, fPoly_const, fPoly_input]
      · rename_i k hd
        conv_rhs => rw [hd]
        rw [booleanSum_padFormula, booleanSum_parseTreeFormula]
    simp_rw [hterm]
    have hsum : (∑ d : Fin (D + 1), progHomog c.program wOut d.1) =
        ∑ d ∈ Finset.range (D + 1), homogeneousComponent d (c.polynomial 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [progHomog_eq]
      rfl
    rw [hsum]
    have hsub : Finset.range ((c.polynomial 0).totalDegree + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (Nat.succ_le_succ hdeg)
    rw [← Finset.sum_subset hsub]
    · exact sum_homogeneousComponent (c.polynomial 0)
    · intro d _ hnot
      have hgt : (c.polynomial 0).totalDegree < d := by
        simp only [Finset.mem_range] at hnot; omega
      exact homogeneousComponent_eq_zero d _ hgt

/-- Formula characterization of `VNP`: over every commutative ring `K`, every polynomial family
`g ∈ VNP K` is the Boolean sum of a polynomial-size family of arithmetic formulas. -/
theorem exists_formula_booleanSum_of_mem_VNP {g : PolynomialFamily K} (hg : g ∈ VNP K) :
    ∃ (mBound sBound : ℕ → ℕ), PolynomiallyBounded mBound ∧ PolynomiallyBounded sBound ∧
      ∀ n : ℕ, ∃ (m : ℕ) (F : Formula (arithSignature K) (g.vars n + m)),
        m ≤ mBound n ∧ F.size ≤ sBound n ∧
        g.poly n = booleanSum m (F.eval (arithInterpretationWith K C) X) := by
  obtain ⟨m₀, h, hVP, hgh⟩ := hg
  obtain ⟨⟨hvars, hdeg⟩, c, hc_size, hc_poly⟩ := hVP
  have hm₀ : PolynomiallyBounded m₀ := hvars.mono_of_le fun n => Nat.le_add_left _ _
  let B : ℕ → ℕ := fun n => g.vars n + m₀ n + (c n).size + (h n).totalDegree + 2
  have hB : PolynomiallyBounded B := by
    have hv : PolynomiallyBounded (fun n => g.vars n + m₀ n) := hvars
    have hs : PolynomiallyBounded (fun n => (c n).size) := hc_size
    have hd : PolynomiallyBounded (fun n => (h n).totalDegree) := hdeg
    fun_prop
  refine ⟨fun n => m₀ n + 4 * B n ^ 2, fun n => 2000 * B n ^ 8, by fun_prop, by fun_prop, ?_⟩
  intro n
  obtain ⟨k, F, hk, hFsz, hFeq⟩ :=
    exists_formula_booleanSum_of_circuit (c n) (h n).totalDegree (by rw [hc_poly n])
  dsimp only at hk hFsz hc_poly
  let F' : Formula (arithSignature K) (g.vars n + (m₀ n + k)) :=
    F.rename (finCongr (Nat.add_assoc (g.vars n) (m₀ n) k))
  refine ⟨m₀ n + k, F', ?_, ?_, ?_⟩
  · dsimp only [B]; omega
  · rw [show F'.size = F.size from size_rename _ F]
    exact hFsz
  · rw [hgh n, ← hc_poly n, ← hFeq, booleanSum_booleanSum, ← fPoly_eq, ← fPoly_eq, fPoly_rename]

end ParseTreeFormula

end Cslib.Circuits.Arithmetic
