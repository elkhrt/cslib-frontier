module

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Complexity of Boolean Solutions to Modular Linear Systems

Deciding whether a system of linear equations `A x ≡ b (mod p)` admits a Boolean solution
`x ∈ {0, 1}^n` is NP-complete for every integer modulus `p ≥ 4`, and its complement (membership in
the complement of the image of `{0, 1}^n` under a linear map over `ZMod p`) is coNP-complete.

## Main definitions

* `ModularLinSysInstance`: a finite linear system over `ZMod p` represented by its number of
  Boolean variables and list of `(coefficients, rhs)` rows.
* `encModularLinSys`: polynomial-size binary-and-unary encoding of `ModularLinSysInstance`.
* `ModularLinSysSat p`: the language of systems `A x = b` over `ZMod p` having a `{0, 1}`-solution.
* `ModularLinSysUnsat p`: the complement language of `{0, 1}`-unsatisfiable modular linear systems.
* `positiveOneInExactThreeSATToModularLinSys`: zero-slack polynomial-time reduction from
  `PositiveOneInExactThreeSAT` to `ModularLinSysSat p`.

## Main results

* `modularLinSysSat_mem_NP`: `ModularLinSysSat p ∈ NP encModularLinSys` for every modulus `p`.
* `modularLinSysSat_npComplete`: `ModularLinSysSat p` is NP-complete for every `p ≥ 4`.
* `modularLinSysUnsat_coNPComplete`: `ModularLinSysUnsat p` is coNP-complete for every `p ≥ 4`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Cslib.Logic.PL Matrix Turing.MultiTapeTM ComputableInPolyTime

/-- Embed a Boolean vector `x : Fin n → Bool` into `Fin n → ZMod p` via `false ↦ 0, true ↦ 1`. -/
def boolVecZMod (p : ℕ) {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i ↦ if x i then 1 else 0

@[simp]
theorem boolVecZMod_apply (p : ℕ) {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolVecZMod p x i = if x i then 1 else 0 := by rfl

/-- A finite modular linear system `(A, b)`: `numVars` Boolean variables and a list of rows
`(coeffs, rhs)`, where each row encodes `∑ j, coeffs[j] * x_j ≡ rhs (mod p)` (missing row entries
default to `0`). -/
@[ext]
structure ModularLinSysInstance where
  /-- Number of Boolean variables `n`. -/
  numVars : ℕ
  /-- Rows `(coeffs, rhs)` of the augmented matrix `[A | b]`. -/
  rows : List (List ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Polynomial-size encoding of a `ModularLinSysInstance`: `numVars` in unary paired with a framed
list of rows with binary natural entries. -/
enc_structure encModularLinSys : ModularLinSysInstance where
  numVars : encUnary, rows : (encList (encPair (encList encNat) encNat))

attribute [local fun_prop] encModularLinSys_numVars_polyTime encModularLinSys_rows_polyTime
  encModularLinSys_mk_polyTime

/-- The `k × n` coefficient matrix over `ZMod p` determined by a `ModularLinSysInstance`. -/
def ModularLinSysInstance.toMatrix (p : ℕ) (inst : ModularLinSysInstance) :
    Matrix (Fin inst.rows.length) (Fin inst.numVars) (ZMod p) :=
  fun i j ↦ (((inst.rows.get i).1.getD j.1 0 : ℕ) : ZMod p)

/-- The right-hand side vector in `(ZMod p)^k` determined by a `ModularLinSysInstance`. -/
def ModularLinSysInstance.toRhs (p : ℕ) (inst : ModularLinSysInstance) :
    Fin inst.rows.length → ZMod p :=
  fun i ↦ (((inst.rows.get i).2 : ℕ) : ZMod p)

@[simp]
theorem ModularLinSysInstance.toMatrix_apply (p : ℕ) (inst : ModularLinSysInstance)
    (i : Fin inst.rows.length) (j : Fin inst.numVars) :
    inst.toMatrix p i j = (((inst.rows.get i).1.getD j.1 0 : ℕ) : ZMod p) := by rfl

@[simp]
theorem ModularLinSysInstance.toRhs_apply (p : ℕ) (inst : ModularLinSysInstance)
    (i : Fin inst.rows.length) :
    inst.toRhs p i = (((inst.rows.get i).2 : ℕ) : ZMod p) := by rfl

/-- The set of `{0, 1}`-satisfiable modular linear systems over `ZMod p`. -/
def ModularLinSysSat (p : ℕ) : Set ModularLinSysInstance :=
  {inst | ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVecZMod p x = inst.toRhs p}

theorem mem_modularLinSysSat_iff (p : ℕ) (inst : ModularLinSysInstance) :
    inst ∈ ModularLinSysSat p ↔
      ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVecZMod p x = inst.toRhs p :=
  Iff.rfl

/-- The complement language of `{0, 1}`-unsatisfiable modular linear systems over `ZMod p`. -/
def ModularLinSysUnsat (p : ℕ) : Set ModularLinSysInstance :=
  (ModularLinSysSat p)ᶜ

theorem mem_modularLinSysUnsat_iff (p : ℕ) (inst : ModularLinSysInstance) :
    inst ∈ ModularLinSysUnsat p ↔
      ¬ ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVecZMod p x = inst.toRhs p :=
  Iff.rfl

private def rowBoolSum (n : ℕ) (w : List Bool) (coeffs : List ℕ) : ℕ :=
  (((coeffs.take n).zip w).map fun pr ↦ if pr.2 then pr.1 else 0).sum

private theorem rowBoolSum_cast_eq (p n : ℕ) (w : List Bool) (coeffs : List ℕ) :
    ((rowBoolSum n w coeffs : ℕ) : ZMod p) =
      ∑ j : Fin n, (((coeffs.getD j.1 0 : ℕ) : ZMod p) *
        boolVecZMod p (fun j ↦ w.getD j.1 false) j) := by
  induction n generalizing w coeffs with
  | zero =>
    simp [rowBoolSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases coeffs with
    | nil =>
      simp [rowBoolSum]
    | cons c cs =>
      cases w with
      | nil =>
        simp [rowBoolSum]
      | cons b bs =>
        have hstep : rowBoolSum (n + 1) (b :: bs) (c :: cs) =
            (if b then c else 0) + rowBoolSum n bs cs := by
          simp [rowBoolSum]
        rw [hstep, Nat.cast_add, ih bs cs]
        congr 1
        · cases b <;> simp

/-- Polynomial-time verifier for `ModularLinSysSat p`. -/
def modularLinSysVerifier (p : ℕ) (x : ModularLinSysInstance × List Bool) : Bool :=
  x.1.rows.all fun row ↦ decide ((rowBoolSum x.1.numVars x.2 row.1) % p = row.2 % p)

private theorem modularLinSysVerifier_eq_true_iff (p : ℕ) (inst : ModularLinSysInstance)
    (w : List Bool) :
    modularLinSysVerifier p (inst, w) = true ↔
      inst.toMatrix p *ᵥ boolVecZMod p (fun j : Fin inst.numVars ↦ w.getD j.1 false) =
        inst.toRhs p := by
  simp only [modularLinSysVerifier, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hrow := h (inst.rows.get i) (List.get_mem _ _)
    have hcast : ((rowBoolSum inst.numVars w (inst.rows.get i).1 : ℕ) : ZMod p) =
        (((inst.rows.get i).2 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hrow
    rw [rowBoolSum_cast_eq] at hcast
    simpa [Matrix.mulVec, dotProduct] using hcast
  · intro h row hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    have hi := congrFun h i
    have hcast : ((rowBoolSum inst.numVars w (inst.rows.get i).1 : ℕ) : ZMod p) =
        (((inst.rows.get i).2 : ℕ) : ZMod p) := by
      rw [rowBoolSum_cast_eq]
      simpa [Matrix.mulVec, dotProduct] using hi
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast

private theorem computableInPolyTime_modularLinSysVerifier (p : ℕ) :
    ComputableInPolyTime (modularLinSysVerifier p) (encPair encModularLinSys encBits) encBool := by
  let encRow : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat
  let encArg : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↪ List Bool :=
    encPair (encPair encModularLinSys encBits) encRow
  have hrows : ComputableInPolyTime (fun x : ModularLinSysInstance × List Bool ↦ x.1.rows)
      (encPair encModularLinSys encBits) (encList encRow) :=
    encModularLinSys_rows_polyTime (fst encModularLinSys encBits)
  have hnumVars : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.1.1.numVars)
      encArg encUnary :=
    encModularLinSys_numVars_polyTime ((fst encModularLinSys encBits).comp (fst _ _))
  have hcoeffs : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.1)
      encArg (encList encNat) :=
    (fst (encList encNat) encNat).comp (snd _ _)
  have hrhs : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.2)
      encArg encNat :=
    (snd (encList encNat) encNat).comp (snd _ _)
  have htake : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.1.take a.1.1.numVars)
      encArg (encList encNat) :=
    listTakeWithInput hcoeffs hnumVars
  have hwList : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.1.2)
      encArg (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp ((snd encModularLinSys encBits).comp (fst _ _))
  have hzip : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        (a.2.1.take a.1.1.numVars).zip a.1.2)
      encArg (encList (encPair encNat encBool)) :=
    (zip encNat encBool).comp (htake.prod hwList)
  have hsel : ComputableInPolyTime (fun pr : ℕ × Bool ↦ if pr.2 then pr.1 else 0)
      (encPair encNat encBool) encNat :=
    (snd encNat encBool).ite (fst encNat encBool) (const 0)
  have hsum : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        rowBoolSum a.1.1.numVars a.1.2 a.2.1)
      encArg encNat := by
    unfold rowBoolSum
    exact binary_sum.comp ((map hsel).comp hzip)
  have hlhsMod : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        rowBoolSum a.1.1.numVars a.1.2 a.2.1 % p)
      encArg encNat :=
    binary_mod.comp (hsum.prod (const p))
  have hrhsMod : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.2 % p)
      encArg encNat :=
    binary_mod.comp (hrhs.prod (const p))
  have hcheck : ComputableInPolyTime
      (fun a : (ModularLinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        decide (rowBoolSum a.1.1.numVars a.1.2 a.2.1 % p = a.2.2 % p))
      encArg encBool :=
    decide_eq' hlhsMod hrhsMod
  unfold modularLinSysVerifier
  exact allWithInput (encA := encRow) hrows hcheck

/-- `ModularLinSysSat p` belongs to `NP` for every modulus `p`. -/
theorem modularLinSysSat_mem_NP (p : ℕ) : ModularLinSysSat p ∈ NP encModularLinSys := by
  refine ⟨Polynomial.X, modularLinSysVerifier p, computableInPolyTime_modularLinSysVerifier p, ?_⟩
  refine IsVerifier.of_padding
    (fun inst w _ h ↦ (mem_modularLinSysSat_iff p inst).mpr
      ⟨fun j ↦ w.getD j.1 false, (modularLinSysVerifier_eq_true_iff p inst w).mp h⟩)
    fun inst hmem ↦ ?_
  obtain ⟨x, hx⟩ := (mem_modularLinSysSat_iff p inst).mp hmem
  refine ⟨List.ofFn x, ?_, fun k ↦ ?_⟩
  · rw [List.length_ofFn, Polynomial.eval_X, encModularLinSys_apply]
    have hle := length_le_encPair_left encUnary
      (encList (encPair (encList encNat) encNat)) (inst.numVars, inst.rows)
    simpa [encUnary_apply] using hle
  · rw [modularLinSysVerifier_eq_true_iff]
    have hx_eq :
        (fun j : Fin inst.numVars ↦
          (List.ofFn x ++ List.replicate k false).getD j.1 false) = x := by
      funext j
      have hj : j.1 < (List.ofFn x).length := by simp
      have hj' : j.1 < (List.ofFn x ++ List.replicate k false).length := by
        simp [List.length_append]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        List.getElem_append_left hj, List.getElem_ofFn]
    rw [hx_eq]
    exact hx

/-- Zero-slack reduction from `PositiveOneInExactThreeSAT` to `ModularLinSysSat p`: each positive
exact-three clause `{v₁, v₂, v₃}` becomes the linear equation `v₁ + v₂ + v₃ = 1`. -/
def positiveOneInExactThreeSATToModularLinSys (φ : CNF ℕ) : ModularLinSysInstance :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    ⟨φ.distinctVars.length,
      φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1)⟩
  else
    ⟨0, [([], 1)]⟩

private theorem computableInPolyTime_positiveOneInExactThreeSATToModularLinSys :
    ComputableInPolyTime positiveOneInExactThreeSATToModularLinSys encCNF encModularLinSys := by
  let encRow : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat
  have hsyn : ComputableInPolyTime PositiveOneInExactThreeSAT.syntaxCheck encCNF encBool :=
    PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck
  have hdvars : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (length_list encNat).comp hdvars
  let encPhiC : CNF ℕ × Clause ℕ ↪ List Bool := encPair encCNF (encClause encNat)
  have hdvars_phiC : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.1.distinctVars)
      encPhiC (encList encNat) :=
    hdvars.comp (fst encCNF (encClause encNat))
  have hcvars : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ p.1.2.map Prod.fst)
      (encPair encPhiC encNat) (encList encNat) :=
    (map (fst encNat encBool)).comp ((snd encCNF (encClause encNat)).comp (fst encPhiC encNat))
  have hmem : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ decide (p.2 ∈ p.1.2.map Prod.fst))
      (encPair encPhiC encNat) encBool :=
    decide_mem hcvars (snd encPhiC encNat)
  have hbit : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ if decide (p.2 ∈ p.1.2.map Prod.fst) then 1 else 0)
      (encPair encPhiC encNat) encNat :=
    hmem.ite (const 1) (const 0)
  have hrowCoeffs : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        p.1.distinctVars.map fun v ↦ if decide (v ∈ p.2.map Prod.fst) then 1 else 0)
      encPhiC (encList encNat) :=
    mapWithInput hdvars_phiC hbit
  have hrow : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        (p.1.distinctVars.map fun v ↦ if decide (v ∈ p.2.map Prod.fst) then 1 else 0, 1))
      encPhiC encRow :=
    hrowCoeffs.prod (const 1)
  have hrows : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1))
      encCNF (encList encRow) :=
    mapWithInput (encA := encClause encNat) (encB := encRow)
      (id' (encIn := encCNF)) hrow
  have hgood : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ModularLinSysInstance.mk φ.distinctVars.length
        (φ.map fun c ↦
          (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1)))
      encCNF encModularLinSys :=
    encModularLinSys_mk_polyTime hlen hrows
  unfold positiveOneInExactThreeSATToModularLinSys
  exact hsyn.ite hgood (const (⟨0, [([], 1)]⟩ : ModularLinSysInstance))

private theorem clause_sum_eq_countP {p : ℕ} {φ : CNF ℕ} {c : Clause ℕ}
    (hc_mem : c ∈ φ) (hc_nodup : (c.map Prod.fst).Nodup)
    (hc_pos : ∀ l ∈ c, l.2 = true) (τ : ℕ → Bool) :
    (∑ j : Fin φ.distinctVars.length,
        (((if decide (φ.distinctVars.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
          boolVecZMod p (fun j ↦ τ (φ.distinctVars.get j)) j)) =
      ((c.countP (Literal.eval τ) : ℕ) : ZMod p) := by
  classical
  let vs := φ.distinctVars
  have hvs_nodup : vs.Nodup := CNF.nodup_distinctVars φ
  have hterm : ∀ j : Fin vs.length,
      (((if decide (vs.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
        boolVecZMod p (fun j ↦ τ (vs.get j)) j) =
      if vs.get j ∈ c.map Prod.fst ∧ τ (vs.get j) = true then (1 : ZMod p) else 0 := by
    intro j
    by_cases h1 : vs.get j ∈ c.map Prod.fst
    · cases h2 : τ (vs.get j) <;>
        simp only [h1, h2, decide_true, ↓reduceIte, Nat.cast_one, boolVecZMod_apply,
          mul_zero, mul_one, and_false, and_self, Bool.false_eq_true]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
        false_and]
  have hsum_eq :
      (∑ j : Fin φ.distinctVars.length,
          (((if decide (φ.distinctVars.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
            boolVecZMod p (fun j ↦ τ (φ.distinctVars.get j)) j)) =
        ∑ j : Fin vs.length,
          if vs.get j ∈ c.map Prod.fst ∧ τ (vs.get j) = true then (1 : ZMod p) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_eq, Finset.sum_boole]
  congr 1
  have hcount_eq : c.countP (Literal.eval τ) = (c.map Prod.fst).countP τ := by
    have haux : ∀ (c' : Clause ℕ), (∀ l ∈ c', l.2 = true) →
        c'.countP (Literal.eval τ) = (c'.map Prod.fst).countP τ := by
      intro c'
      induction c' with
      | nil => intro _; simp
      | cons l ls ih =>
        intro hpos'
        have hl : l.2 = true := hpos' l (by simp)
        have hls : ∀ l' ∈ ls, l'.2 = true := fun l' hl' ↦ hpos' l' (by simp [hl'])
        simp only [List.countP_cons, List.map_cons]
        rw [ih hls]
        have hev : Literal.eval τ l = τ l.1 := by
          cases hτ : τ l.1 <;> simp [Literal.eval, hl, hτ]
        rw [hev]
    exact haux c hc_pos
  rw [hcount_eq]
  have hcard_filter : (c.map Prod.fst).countP τ =
      ((c.map Prod.fst).toFinset.filter fun v ↦ τ v = true).card := by
    have hnd_filt : ((c.map Prod.fst).filter τ).Nodup := hc_nodup.filter τ
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd_filt]
    congr 1
    ext v
    simp
  rw [hcard_filter]
  refine Finset.card_bij (fun (j : Fin vs.length) _ ↦ vs.get j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj.1, hj.2⟩
  · intro j₁ _ j₂ _ heq
    exact (List.nodup_iff_injective_get.mp hvs_nodup) heq
  · intro v hv
    obtain ⟨hv_mem, hv_tau⟩ := Finset.mem_filter.mp hv
    have hv_c : v ∈ c.map Prod.fst := List.mem_toFinset.mp hv_mem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv_c
    have hv_vars : l.1 ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨l, ⟨c, hc_mem, hl⟩, rfl⟩
    have hv_dvars : l.1 ∈ vs := CNF.mem_distinctVars.mpr hv_vars
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv_dvars
    refine ⟨j, ?_, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
    exact ⟨hv_c, hv_tau⟩

/-- Correctness of the reduction `positiveOneInExactThreeSATToModularLinSys` for every `p ≥ 4`. -/
theorem mem_modularLinSysSat_reduction_iff (p : ℕ) (hp : 4 ≤ p) (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSAT ↔
      positiveOneInExactThreeSATToModularLinSys φ ∈ ModularLinSysSat p := by
  classical
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
  by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
    have hpos : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true := (OneSAT.positiveCheck_iff φ).mp hsyn'.2
    simp only [hsyn, true_and, positiveOneInExactThreeSATToModularLinSys, ↓reduceIte, OneSAT,
      Set.mem_ofPred_eq, CNF.OneSatisfiable, CNF.evalOne, List.all_eq_true, Clause.evalOne,
      beq_iff_eq, mem_modularLinSysSat_iff]
    let inst := ModularLinSysInstance.mk φ.distinctVars.length
      (φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1))
    change (∃ τ, ∀ c ∈ φ, c.countP (Literal.eval τ) = 1) ↔
      ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVecZMod p x = inst.toRhs p
    have hrow_eval : ∀ (τ : ℕ → Bool) (i : Fin inst.rows.length),
        (inst.toMatrix p *ᵥ boolVecZMod p (fun j ↦ τ (φ.distinctVars.get j))) i =
          (((φ.get ⟨i.1, by simpa [inst] using i.2⟩).countP (Literal.eval τ) : ℕ) : ZMod p) := by
      intro τ i
      have hi : i.1 < φ.length := by simpa [inst] using i.2
      let c := φ.get ⟨i.1, hi⟩
      have hc_mem : c ∈ φ := List.get_mem _ _
      rw [← clause_sum_eq_countP hc_mem (hsyn'.1 c hc_mem).2 (hpos c hc_mem) τ]
      simp only [Matrix.mulVec, dotProduct, ModularLinSysInstance.toMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget_row : (inst.rows.get i).1 =
          φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0 := by
        simp [inst, c, List.get_eq_getElem]
      rw [hget_row, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [inst]), Option.getD_some, List.getElem_map]
      simp only [List.get_eq_getElem]
      by_cases h : φ.distinctVars[j.1] ∈ c.map Prod.fst <;> simp [h]
    have hmod_one : ∀ (c : Clause ℕ), c.length = 3 → ∀ (τ : ℕ → Bool),
        (((c.countP (Literal.eval τ) : ℕ) : ZMod p) = (1 : ZMod p)) ↔
          c.countP (Literal.eval τ) = 1 := by
      intro c hlen τ
      have hle : c.countP (Literal.eval τ) ≤ 3 := hlen ▸ List.countP_le_length
      have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
      rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨fun j ↦ τ (φ.distinctVars.get j), funext fun i ↦ ?_⟩
      have hi : i.1 < φ.length := by simpa [inst] using i.2
      rw [hrow_eval τ i]
      have hget_rhs : inst.toRhs p i = (1 : ZMod p) := by
        simp [inst, ModularLinSysInstance.toRhs_apply, List.get_eq_getElem]
      rw [hget_rhs, hmod_one _ (hsyn'.1 _ (List.get_mem _ _)).1 τ]
      exact hτ _ (List.get_mem _ _)
    · rintro ⟨x, hx⟩
      let vs := φ.distinctVars
      let τ : ℕ → Bool := fun v ↦ if h : v ∈ vs then x ⟨vs.idxOf v, List.idxOf_lt_length_of_mem h⟩
        else false
      have hτ_eq : (fun j : Fin vs.length ↦ τ (vs.get j)) = x := by
        funext j
        have hmem : vs.get j ∈ vs := List.get_mem _ _
        simp only [τ, hmem, ↓reduceDIte]
        congr 1
        apply Fin.ext
        simpa [List.get_eq_getElem] using
          List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) j.1 j.2
      refine ⟨τ, fun c hc ↦ ?_⟩
      obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hc
      let i : Fin inst.rows.length := ⟨i₀.1, by simp [inst]⟩
      have hi := congrFun hx i
      rw [← hτ_eq, hrow_eval τ i] at hi
      have hget_rhs : inst.toRhs p i = (1 : ZMod p) := by
        simp [inst, ModularLinSysInstance.toRhs_apply, List.get_eq_getElem]
      rw [hget_rhs, hmod_one _ (hsyn'.1 _ (List.get_mem _ _)).1 τ] at hi
      exact hi
  · simp only [hsyn, false_and, positiveOneInExactThreeSATToModularLinSys, Bool.false_eq_true,
      ↓reduceIte, false_iff, mem_modularLinSysSat_iff]
    rintro ⟨x, hx⟩
    have h0 := congrFun hx ⟨0, by decide⟩
    have hzero : (({ numVars := 0, rows := [([], 1)] } : ModularLinSysInstance).toMatrix p *ᵥ
        boolVecZMod p x) ⟨0, by decide⟩ = 0 := by
      simp [Matrix.mulVec, dotProduct]
    have hone : ({ numVars := 0, rows := [([], 1)] } : ModularLinSysInstance).toRhs p
        ⟨0, by decide⟩ = (1 : ZMod p) := by
      simp [ModularLinSysInstance.toRhs_apply]
    rw [hzero, hone] at h0
    have hne : (0 : ZMod p) ≠ (1 : ZMod p) := by
      have : NeZero p := ⟨by omega⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
      exact zero_ne_one
    exact hne h0

/-- `ModularLinSysSat p` is `NP`-complete for every integer modulus `p ≥ 4`. -/
theorem modularLinSysSat_npComplete (p : ℕ) (hp : 4 ≤ p) :
    NPComplete encModularLinSys (ModularLinSysSat p) := by
  refine ⟨modularLinSysSat_mem_NP p, PositiveOneInExactThreeSAT_npComplete.2.trans ?_⟩
  exact ⟨positiveOneInExactThreeSATToModularLinSys,
    computableInPolyTime_positiveOneInExactThreeSATToModularLinSys,
    mem_modularLinSysSat_reduction_iff p hp⟩

/-- `ModularLinSysUnsat p` is `coNP`-complete for every integer modulus `p ≥ 4`. -/
theorem modularLinSysUnsat_coNPComplete (p : ℕ) (hp : 4 ≤ p) :
    coNPComplete encModularLinSys (ModularLinSysUnsat p) :=
  (modularLinSysSat_npComplete p hp).compl

end CslibFrontier.Computability.Complexity
