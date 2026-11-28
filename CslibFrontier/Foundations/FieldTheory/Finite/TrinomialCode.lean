module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.LinearStrongExtractor
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trinomial Binary-Field Arithmetic, Horner Evaluation, and RS–Hadamard Codes

Provides polynomial-time coordinate arithmetic over the explicit binary trinomial fields
`Cslib.TrinomialField a` (of degree `2 * 3 ^ a`), generic Horner polynomial evaluation
`hornerBits`, and an `𝔽₂`-linear Reed–Solomon + Hadamard list-decodable code over
`Cslib.TrinomialField a` together with its polynomial-time bit-list realization.

## Main definitions

* `CslibFrontier.Foundations.FieldTheory.Finite.trinomialTableOfLimb`, `trinomialTable`:
  power-basis multiplication
  tables for `Cslib.TrinomialField a`.
* `CslibFrontier.Foundations.FieldTheory.Finite.hornerBits`: coordinate-level Horner evaluation
  over any binary
  field equipped with a multiplication table.
* `CslibFrontier.Foundations.FieldTheory.Finite.trinomialRSHadamardCode`,
  `trinomialRSHadamardBits`: concatenated
  Reed–Solomon + Hadamard code over `Cslib.TrinomialField a`.

## Main results

* `CslibFrontier.Foundations.FieldTheory.Finite.isMulTable_trinomialTable`: validity of
  `trinomialTable a`.
* `CslibFrontier.Foundations.FieldTheory.Finite.fieldOfBits_trinomialBasis`,
  `equivBits_fieldOfBits_trinomial`,
  `fieldOfBits_trinomial_ofFn`: coordinate conversions between bit lists and `TrinomialField a`.
* `CslibFrontier.Foundations.FieldTheory.Finite.fieldOfBits_hornerBits`: correctness of
  `hornerBits`.
* `card_filter_trinomialRSHadamardCode_agree_mul_lt_one`: binary Johnson
  list-decoding bound for `trinomialRSHadamardCode`.
* `CslibFrontier.Foundations.FieldTheory.Finite.computableInPolyTime_hornerBits`,
  `computableInPolyTime_trinomialRSHadamardBits`: polynomial-time certificates.
-/

public section

namespace CslibFrontier.Foundations.FieldTheory.Finite

open Cslib Cslib.AffineDisperser.Li Cslib.BinaryField Cslib.BitString Cslib.Code
open Finset Polynomial Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Trinomial-field multiplication tables and Horner evaluation -/

/-- The degree-`< 2 * r` coefficient body of `X ^ (2 * r) + X ^ r + 1`. -/
@[expose] def trinomialBodyOfLimb (r : ℕ) : List Bool :=
  (true :: List.replicate (r - 1) false) ++ (true :: List.replicate (r - 1) false)

/-- Coefficient list of `X ^ (2 * r) + X ^ r + 1` (constant term first). -/
@[expose] def trinomialBitsOfLimb (r : ℕ) : List Bool :=
  trinomialBodyOfLimb r ++ [true]

/-- Power-basis multiplication table for the binary trinomial of limb length `r`. -/
@[expose] def trinomialTableOfLimb (r : ℕ) : List (List (List Bool)) :=
  powerMulTable (trinomialBitsOfLimb r)

/-- Power-basis multiplication table for `Cslib.TrinomialField a` (limb `3 ^ a`). -/
@[expose] def trinomialTable (a : ℕ) : List (List (List Bool)) :=
  trinomialTableOfLimb (3 ^ a)

/-- Length of `trinomialBodyOfLimb r` for `1 ≤ r`. -/
theorem length_trinomialBodyOfLimb {r : ℕ} (hr : 1 ≤ r) :
    (trinomialBodyOfLimb r).length = 2 * r := by
  simp only [trinomialBodyOfLimb, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- Length of `trinomialTableOfLimb r` for `1 ≤ r`. -/
theorem length_trinomialTableOfLimb {r : ℕ} (hr : 1 ≤ r) :
    (trinomialTableOfLimb r).length = 2 * r := by
  simp only [trinomialTableOfLimb, powerMulTable, trinomialBitsOfLimb, List.length_map,
    List.length_range, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    length_trinomialBodyOfLimb hr]

/-- Length upper bound `(trinomialTableOfLimb r).length ≤ 2 * r + 2` for all `r : ℕ`. -/
theorem length_trinomialTableOfLimb_le (r : ℕ) :
    (trinomialTableOfLimb r).length ≤ 2 * r + 2 := by
  simp only [trinomialTableOfLimb, powerMulTable, trinomialBitsOfLimb, trinomialBodyOfLimb,
    List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_replicate, List.length_nil]
  omega

/-- Length of `trinomialTable a` equals `2 * 3 ^ a`. -/
theorem length_trinomialTable (a : ℕ) : (trinomialTable a).length = 2 * 3 ^ a :=
  length_trinomialTableOfLimb (Nat.one_le_pow a 3 (by decide))

/-- `polyOfBits` of `trinomialBitsOfLimb (3 ^ a)` is `Cslib.trinomial a`. -/
theorem polyOfBits_trinomialBits (a : ℕ) :
    polyOfBits (trinomialBitsOfLimb (3 ^ a)) = trinomial a := by
  have hr : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
  have hhalf : polyOfBits (true :: List.replicate (3 ^ a - 1) false) = 1 := by
    simp [polyOfBits_cons, polyOfBits_replicate_false, bitEquiv_symm_true]
  have hlen1 : (true :: List.replicate (3 ^ a - 1) false).length = 3 ^ a := by
    simp; omega
  have hbody : polyOfBits (trinomialBodyOfLimb (3 ^ a)) = 1 + X ^ (3 ^ a) := by
    rw [trinomialBodyOfLimb, polyOfBits_append, hhalf, hlen1, mul_one]
  rw [trinomialBitsOfLimb, polyOfBits_append, hbody, length_trinomialBodyOfLimb hr]
  simp only [polyOfBits_cons, polyOfBits_nil, bitEquiv_symm_true, map_one, mul_zero, add_zero,
    mul_one, trinomial]
  ring

/-- `trinomialTable a` is a valid multiplication table for `TrinomialField.basis a`. -/
theorem isMulTable_trinomialTable (a : ℕ) :
    IsMulTable (TrinomialField.basis a) (trinomialTable a) := by
  have hr : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
  have hα : (polyOfBits (trinomialBodyOfLimb (3 ^ a) ++ [true])).aeval
      (AdjoinRoot.root (trinomial a)) = 0 := by
    change (polyOfBits (trinomialBitsOfLimb (3 ^ a))).aeval (AdjoinRoot.root (trinomial a)) = 0
    rw [polyOfBits_trinomialBits, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact isMulTable_powerMulTable (length_trinomialBodyOfLimb hr)
    (AdjoinRoot.root (trinomial a)) hα (TrinomialField.basis a) (TrinomialField.basis_apply a)

/-- Coordinate decoding in `TrinomialField.basis a` matches `TrinomialField.equivBits a`. -/
theorem fieldOfBits_trinomialBasis (a : ℕ) (l : List Bool) :
    fieldOfBits (TrinomialField.basis a) l =
      (TrinomialField.equivBits a).symm (fun j => l.getD j false) := by
  rw [fieldOfBits, BinaryField.ofBits, TrinomialField.equivBits_symm_apply]

/-- Reading coordinates of `fieldOfBits (TrinomialField.basis a) l` recovers `l.getD j false`. -/
theorem equivBits_fieldOfBits_trinomial (a : ℕ) (l : List Bool) (j : Fin (2 * 3 ^ a)) :
    TrinomialField.equivBits a (fieldOfBits (TrinomialField.basis a) l) j = l.getD j false := by
  rw [fieldOfBits_trinomialBasis, AddEquiv.apply_symm_apply]

/-- Coordinate decoding of `List.ofFn v` recovers `(TrinomialField.equivBits a).symm v`. -/
theorem fieldOfBits_trinomial_ofFn (a : ℕ) (v : BitString (2 * 3 ^ a)) :
    fieldOfBits (TrinomialField.basis a) (List.ofFn v) = (TrinomialField.equivBits a).symm v := by
  simp [fieldOfBits_trinomialBasis]

/-- `trinomialBitsOfLimb` is computable in polynomial time in unary limb length `r`. -/
@[fun_prop]
theorem computableInPolyTime_trinomialBitsOfLimb :
    ComputableInPolyTime trinomialBitsOfLimb encUnary encBits := by
  unfold trinomialBitsOfLimb trinomialBodyOfLimb
  have hrep : ComputableInPolyTime (fun r : ℕ => List.replicate (r - 1) false)
      encUnary encBits := by fun_prop
  have hhalf : ComputableInPolyTime (fun r : ℕ => [true] ++ List.replicate (r - 1) false)
      encUnary encBits := bitsAppend (const [true]) hrep
  have hbody : ComputableInPolyTime
      (fun r : ℕ => ([true] ++ List.replicate (r - 1) false) ++
        ([true] ++ List.replicate (r - 1) false)) encUnary encBits :=
    bitsAppend hhalf hhalf
  simpa only [List.singleton_append] using bitsAppend hbody (const [true])

/-- `trinomialTableOfLimb` is computable in polynomial time in unary limb length `r`. -/
@[fun_prop]
theorem computableInPolyTime_trinomialTableOfLimb :
    ComputableInPolyTime trinomialTableOfLimb encUnary encTable := by
  unfold trinomialTableOfLimb
  fun_prop

/-- Coordinate-level Horner evaluation of a polynomial with coefficient list `coeffs` (constant
term first) at point `pt` using multiplication table `tab`. -/
@[expose] def hornerBits (tab : List (List (List Bool))) (coeffs : List (List Bool))
    (pt : List Bool) : List Bool :=
  coeffs.reverse.foldl
    (fun acc c => listXor tab.length [fieldMul tab acc pt, c])
    (List.replicate tab.length false)

/-- Length of `hornerBits tab coeffs pt` equals `tab.length`. -/
theorem length_hornerBits (tab : List (List (List Bool))) (coeffs : List (List Bool))
    (pt : List Bool) : (hornerBits tab coeffs pt).length = tab.length := by
  have hfold : ∀ (l : List (List Bool)) (init : List Bool), init.length = tab.length →
      (l.foldl (fun acc c => listXor tab.length [fieldMul tab acc pt, c]) init).length =
        tab.length := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons _ _ ih => intro _ _; exact ih _ (by simp [listXor])
  exact hfold coeffs.reverse _ (by simp)

/-- Correctness of `hornerBits`: for any valid multiplication table `tab` of basis `B`,
`hornerBits tab coeffs pt` represents `∑ i, c_i * pt ^ i`. -/
theorem fieldOfBits_hornerBits {F : Type*} [Field F] [Algebra (ZMod 2) F] {q : ℕ}
    {B : Module.Basis (Fin q) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (coeffs : List (List Bool)) (pt : List Bool) :
    fieldOfBits B (hornerBits tab coeffs pt) =
      ∑ i : Fin coeffs.length, fieldOfBits B coeffs[i.1] * (fieldOfBits B pt) ^ i.1 := by
  induction coeffs with
  | nil =>
    simp only [hornerBits, List.reverse_nil, List.foldl_nil, List.length_nil,
      Finset.univ_eq_empty, Finset.sum_empty]
    rw [fieldOfBits, BinaryField.ofBits]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [htab.1]),
      List.getElem_replicate, Option.getD_some, bitEquiv_symm_false, zero_smul]
  | cons c cs ih =>
    have hstep : hornerBits tab (c :: cs) pt =
        listXor tab.length [fieldMul tab (hornerBits tab cs pt) pt, c] := by
      simp [hornerBits]
    rw [hstep, htab.1, fieldOfBits_listXor]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      fieldOfBits_fieldMul htab, ih, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      mul_one, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Finset.sum_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring

/-- `hornerBits` is computable in polynomial time uniformly in `(tab, pt, coeffs)`. -/
@[fun_prop]
theorem computableInPolyTime_hornerBits :
    ComputableInPolyTime
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) =>
        hornerBits p.1.1 p.2 p.1.2)
      (encPair (encPair encTable encBits) (encList encBits)) encBits := by
  unfold hornerBits
  have hpar : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) => p.1)
      (encPair (encPair encTable encBits) (encList encBits))
      (encPair encTable encBits) := by fun_prop
  have hlist : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) => p.2.reverse)
      (encPair (encPair encTable encBits) (encList encBits)) (encList encBits) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) =>
        List.replicate p.1.1.length false)
      (encPair (encPair encTable encBits) (encList encBits)) encBits := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((List (List (List Bool)) × List Bool) × List Bool) × List Bool =>
        listXor q.1.1.1.length [fieldMul q.1.1.1 q.1.2 q.1.1.2, q.2])
      (encPair (encPair (encPair encTable encBits) encBits) encBits) encBits := by
    have hpair : ComputableInPolyTime
        (fun q : ((List (List (List Bool)) × List Bool) × List Bool) × List Bool =>
          [fieldMul q.1.1.1 q.1.2 q.1.1.2, q.2])
        (encPair (encPair (encPair encTable encBits) encBits) encBits) (encList encBits) := by
      fun_prop
    exact bitsXorWithInput (by fun_prop) hpair
  have hB : PolyBounded
      (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) =>
        (encPair (encPair encTable encBits) (encList encBits) p).length)
      (fun p => p.1.1.length) := by
    have hlen : ComputableInPolyTime
        (fun p : (List (List (List Bool)) × List Bool) × List (List Bool) => p.1.1.length)
        (encPair (encPair encTable encBits) (encList encBits)) encUnary := by fun_prop
    exact hlen.polyBounded
  exact foldlWith (encA := encBits) (encL := encList encBits)
    (step := fun (par : List (List (List Bool)) × List Bool) (acc c : List Bool) =>
      listXor par.1.length [fieldMul par.1 acc par.2, c])
    hpar hlist hinit hstep hB fun p i _ => by
      have hlen : ∀ (l : List (List Bool)) (init : List Bool), init.length = p.1.1.length →
          (l.foldl (fun acc c => listXor p.1.1.length [fieldMul p.1.1 acc p.1.2, c]) init).length =
            p.1.1.length := by
        intro l
        induction l with
        | nil => intro init hi; exact hi
        | cons _ _ ih => intro _ _; exact ih _ (by simp [listXor])
      exact (hlen _ _ (List.length_replicate)).le

/-- Compositional `fun_prop` rule for `hornerBits`. -/
@[fun_prop]
theorem computableInPolyTime_hornerBits' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {coeffs : α → List (List Bool)} {pt : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encBits))
    (hpt : ComputableInPolyTime pt input encBits) :
    ComputableInPolyTime (fun x => hornerBits (tab x) (coeffs x) (pt x)) input encBits := by
  simpa only [Function.comp_def] using
    computableInPolyTime_hornerBits.comp ((htab.prod hpt).prod hcoeffs)

/-! ### 2. Reed–Solomon + Hadamard code over `TrinomialField a` -/

/-- The `c`-th `(2 * 3 ^ a)`-bit chunk of `x : BitString n` in `TrinomialField a`. -/
private noncomputable def trinomialRSChunk (n a : ℕ) (x : BitString n)
    (c : Fin (rsDeg n (2 * 3 ^ a))) : TrinomialField a :=
  (TrinomialField.equivBits a).symm fun j : Fin (2 * 3 ^ a) =>
    if h : c.1 * (2 * 3 ^ a) + j.1 < n then x ⟨c.1 * (2 * 3 ^ a) + j.1, h⟩ else false

private theorem trinomialRSChunk_add (n a : ℕ) (x y : BitString n)
    (c : Fin (rsDeg n (2 * 3 ^ a))) :
    trinomialRSChunk n a (x + y) c = trinomialRSChunk n a x c + trinomialRSChunk n a y c := by
  unfold trinomialRSChunk
  rw [← map_add]
  congr 1
  funext j
  by_cases h : c.1 * (2 * 3 ^ a) + j.1 < n
  · simp [h]
  · simp [h, ← Bool.zero_eq_false]

private theorem trinomialRSChunk_injective (n a : ℕ) :
    Function.Injective (trinomialRSChunk n a) := by
  intro x y h
  funext i
  have hw0 : 0 < 2 * 3 ^ a := by positivity
  have hlt : i.1 / (2 * 3 ^ a) < rsDeg n (2 * 3 ^ a) := by
    unfold rsDeg
    rw [Nat.div_lt_iff_lt_mul hw0]
    have hrem : i.1 / (2 * 3 ^ a) * (2 * 3 ^ a) ≤ i.1 := by
      rw [mul_comm]; exact Nat.mul_div_le i.1 (2 * 3 ^ a)
    have hdiv : n ≤ (n + 2 * 3 ^ a - 1) / (2 * 3 ^ a) * (2 * 3 ^ a) := by
      have h1 := Nat.div_add_mod (n + 2 * 3 ^ a - 1) (2 * 3 ^ a)
      have h2 := Nat.mod_lt (n + 2 * 3 ^ a - 1) hw0
      have h3 : (2 * 3 ^ a) * ((n + 2 * 3 ^ a - 1) / (2 * 3 ^ a)) =
          (n + 2 * 3 ^ a - 1) / (2 * 3 ^ a) * (2 * 3 ^ a) := mul_comm _ _
      omega
    have hi : i.1 < n := i.2
    have hmul_comm : (2 * 3 ^ a) * ((n + 2 * 3 ^ a - 1) / (2 * 3 ^ a)) =
        (n + 2 * 3 ^ a - 1) / (2 * 3 ^ a) * (2 * 3 ^ a) := mul_comm _ _
    omega
  have hc := congrArg (TrinomialField.equivBits a) (congrFun h ⟨i.1 / (2 * 3 ^ a), hlt⟩)
  simp only [trinomialRSChunk, AddEquiv.apply_symm_apply] at hc
  have hj := congrFun hc ⟨i.1 % (2 * 3 ^ a), Nat.mod_lt i.1 hw0⟩
  have hidx : i.1 / (2 * 3 ^ a) * (2 * 3 ^ a) + i.1 % (2 * 3 ^ a) = i.1 := by
    rw [mul_comm]; exact Nat.div_add_mod i.1 (2 * 3 ^ a)
  have hbound : i.1 / (2 * 3 ^ a) * (2 * 3 ^ a) + i.1 % (2 * 3 ^ a) < n := hidx.symm ▸ i.2
  simp only [hbound, ↓reduceDIte] at hj
  simpa only [Fin.ext_iff, hidx] using hj

/-- Reed–Solomon polynomial evaluation over `TrinomialField a`. -/
private noncomputable def trinomialRSEval (n a : ℕ) (x : BitString n)
    (pt : TrinomialField a) : TrinomialField a :=
  ∑ c : Fin (rsDeg n (2 * 3 ^ a)), trinomialRSChunk n a x c * pt ^ c.1

private theorem trinomialRSEval_add (n a : ℕ) (x y : BitString n) (pt : TrinomialField a) :
    trinomialRSEval n a (x + y) pt = trinomialRSEval n a x pt + trinomialRSEval n a y pt := by
  simp only [trinomialRSEval, trinomialRSChunk_add, add_mul, Finset.sum_add_distrib]

/-- Explicit `𝔽₂`-linear concatenated Reed–Solomon + Hadamard code over `TrinomialField a`. -/
noncomputable def trinomialRSHadamardCode (n a : ℕ) (x : BitString n)
    (idx : BitString (2 * 3 ^ a + 2 * 3 ^ a)) : Bool :=
  let p := (Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx
  TrinomialField.equivBits a
    (trinomialRSEval n a x ((TrinomialField.equivBits a).symm p.1)) ⬝ᵥ p.2

/-- `trinomialRSHadamardCode` is `𝔽₂`-linear in the message `x`. -/
theorem trinomialRSHadamardCode_add (n a : ℕ) (x y : BitString n)
    (idx : BitString (2 * 3 ^ a + 2 * 3 ^ a)) :
    trinomialRSHadamardCode n a (x + y) idx =
      trinomialRSHadamardCode n a x idx + trinomialRSHadamardCode n a y idx := by
  simp only [trinomialRSHadamardCode, trinomialRSEval_add, map_add, add_dotProduct]

/-- Minimum relative distance of `trinomialRSHadamardCode`. -/
theorem hammingDist_trinomialRSHadamardCode_ge (n a : ℕ) {x y : BitString n} (hxy : x ≠ y) :
    ((1 / 2 : ℝ) - (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a))) *
        (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) ≤
      (hammingDist (trinomialRSHadamardCode n a x) (trinomialRSHadamardCode n a y) : ℝ) := by
  have hw : 0 < 2 * 3 ^ a := by positivity
  let e : TrinomialField a × BitString (2 * 3 ^ a) ≃ BitString (2 * 3 ^ a + 2 * 3 ^ a) :=
    (Equiv.prodCongr (TrinomialField.equivBits a).toEquiv (Equiv.refl _)).trans
      (Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a))
  have hcode (m : BitString n) (p : TrinomialField a × BitString (2 * 3 ^ a)) :
      trinomialRSHadamardCode n a m (e p) =
        hadamardCode (TrinomialField.equivBits a (trinomialRSEval n a m p.1)) p.2 := by
    simp only [trinomialRSHadamardCode, e, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongr_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hadamardCode_apply]
    change TrinomialField.equivBits a
      (trinomialRSEval n a m ((TrinomialField.equivBits a).symm
        (TrinomialField.equivBits a p.1))) ⬝ᵥ p.2 = _
    rw [AddEquiv.symm_apply_apply]
  have hdist_eq : hammingDist (trinomialRSHadamardCode n a x) (trinomialRSHadamardCode n a y) =
      hammingDist
        (Code.concat (fun pt : TrinomialField a =>
          hadamardCode (TrinomialField.equivBits a pt)) (trinomialRSEval n a x))
        (Code.concat (fun pt : TrinomialField a =>
          hadamardCode (TrinomialField.equivBits a pt)) (trinomialRSEval n a y)) := by
    unfold hammingDist
    refine Finset.card_equiv e.symm fun idx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change trinomialRSHadamardCode n a x idx ≠ trinomialRSHadamardCode n a y idx ↔
      hadamardCode (TrinomialField.equivBits a (trinomialRSEval n a x (e.symm idx).1))
        (e.symm idx).2 ≠
      hadamardCode (TrinomialField.equivBits a (trinomialRSEval n a y (e.symm idx).1))
        (e.symm idx).2
    rw [← hcode x (e.symm idx), ← hcode y (e.symm idx), e.apply_symm_apply]
  rw [hdist_eq]
  have hinner : ∀ u v : TrinomialField a, u ≠ v →
      2 ^ (2 * 3 ^ a - 1) ≤ hammingDist (hadamardCode (TrinomialField.equivBits a u))
        (hadamardCode (TrinomialField.equivBits a v)) := by
    intro u v huv
    have hne : TrinomialField.equivBits a u ≠ TrinomialField.equivBits a v :=
      fun h => huv ((TrinomialField.equivBits a).injective h)
    have h2 := BitString.two_mul_hammingDist_hadamardCode hne
    rw [Fintype.card_fin] at h2
    have hpow : 2 ^ (2 * 3 ^ a) = 2 * 2 ^ (2 * 3 ^ a - 1) := by
      conv_lhs => rw [show 2 * 3 ^ a = (2 * 3 ^ a - 1) + 1 by omega, pow_succ']
    omega
  have hconcat := Code.mul_hammingDist_le_hammingDist_concat hinner
    (trinomialRSEval n a x) (trinomialRSEval n a y)
  have houter : 2 ^ (2 * 3 ^ a) - rsDeg n (2 * 3 ^ a) ≤
      hammingDist (trinomialRSEval n a x) (trinomialRSEval n a y) := by
    by_cases hdeg : rsDeg n (2 * 3 ^ a) ≤ 2 ^ (2 * 3 ^ a)
    · have heval (m : BitString n) (pt : TrinomialField a) :
          (((Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm
            (trinomialRSChunk n a m) : Polynomial (TrinomialField a))).eval pt =
            trinomialRSEval n a m pt := by
        rw [Polynomial.eval_eq_sum_degreeLTEquiv
          ((Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm
            (trinomialRSChunk n a m)).2, Subtype.coe_eta, LinearEquiv.apply_symm_apply]
        rfl
      have hmem (m : BitString n) :
          trinomialRSEval n a m ∈
            Code.reedSolomon (id : TrinomialField a → TrinomialField a) (rsDeg n (2 * 3 ^ a)) := by
        refine Code.mem_reedSolomon.mpr ?_
        let P := (Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm
          (trinomialRSChunk n a m)
        exact ⟨P.1, Polynomial.mem_degreeLT.mp P.2, funext fun pt => heval m pt⟩
      have hne_eval : trinomialRSEval n a x ≠ trinomialRSEval n a y := by
        intro heq
        let P := (Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm
          (trinomialRSChunk n a x)
        let Q := (Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm
          (trinomialRSChunk n a y)
        have hPQ : P.1 = Q.1 := by
          refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq Finset.univ ?_ fun pt _ => ?_
          · have hsub : (P.1 - Q.1).degree < rsDeg n (2 * 3 ^ a) :=
              Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ P.2 Q.2)
            refine hsub.trans_le ?_
            rw [Finset.card_univ, TrinomialField.card a]
            exact_mod_cast hdeg
          · rw [heval x pt, heval y pt, heq]
        exact hxy (trinomialRSChunk_injective n a
          ((Polynomial.degreeLTEquiv (TrinomialField a) (rsDeg n (2 * 3 ^ a))).symm.injective
            (Subtype.ext hPQ)))
      have hmin := Code.le_minDist_reedSolomon (F := TrinomialField a) Function.injective_id
        (rsDeg n (2 * 3 ^ a))
      have hdist := Nat.cast_le.mp (Code.le_minDist_iff.mp hmin _ (hmem x) _ (hmem y) hne_eval)
      rw [TrinomialField.card a] at hdist
      omega
    · omega
  have h2w : (2 : ℝ) ^ (2 * 3 ^ a - 1) * 2 = (2 : ℝ) ^ (2 * 3 ^ a) := by
    conv_rhs => rw [show 2 * 3 ^ a = (2 * 3 ^ a - 1) + 1 by omega, pow_succ]
  have hsub_le : (2 : ℝ) ^ (2 * 3 ^ a) - (rsDeg n (2 * 3 ^ a) : ℝ) ≤
      ((2 ^ (2 * 3 ^ a) - rsDeg n (2 * 3 ^ a) : ℕ) : ℝ) := by
    rcases le_total (rsDeg n (2 * 3 ^ a)) (2 ^ (2 * 3 ^ a)) with hle | hle
    · rw [Nat.cast_sub hle]; push_cast; rfl
    · rw [Nat.sub_eq_zero_of_le hle]; push_cast
      linarith [show (2 : ℝ) ^ (2 * 3 ^ a) ≤ (rsDeg n (2 * 3 ^ a) : ℝ) by exact_mod_cast hle]
  calc ((1 / 2 : ℝ) - (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a))) *
        (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a)
      = (2 : ℝ) ^ (2 * 3 ^ a - 1) * ((2 : ℝ) ^ (2 * 3 ^ a) - (rsDeg n (2 * 3 ^ a) : ℝ)) := by
        rw [pow_add]
        have hpos : (2 : ℝ) ^ (2 * 3 ^ a) ≠ 0 := by positivity
        field_simp
        nlinarith [h2w]
    _ ≤ (2 : ℝ) ^ (2 * 3 ^ a - 1) * ((2 ^ (2 * 3 ^ a) - rsDeg n (2 * 3 ^ a) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ ≤ _ := by exact_mod_cast (Nat.mul_le_mul_left _ houter).trans hconcat

/-- Binary Johnson list-decoding bound for `trinomialRSHadamardCode`. -/
theorem card_filter_trinomialRSHadamardCode_agree_mul_lt_one (n a : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hparam : (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a)) ≤ δ ^ 2)
    (recv : BitString (2 * 3 ^ a + 2 * 3 ^ a) → Bool) :
    (#({x : BitString n |
        (1 / 2 + δ) * (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) ≤
          #{idx : BitString (2 * 3 ^ a + 2 * 3 ^ a) |
            trinomialRSHadamardCode n a x idx = recv idx}} :
        Finset (BitString n)) : ℝ) * (2 * δ ^ 2) < 1 := by
  have hcard : (Fintype.card (BitString (2 * 3 ^ a + 2 * 3 ^ a)) : ℝ) =
      (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcorr : ∀ x y : BitString n, x ≠ y →
      ∑ idx : BitString (2 * 3 ^ a + 2 * 3 ^ a),
        signVal (trinomialRSHadamardCode n a x idx) *
          signVal (trinomialRSHadamardCode n a y idx) ≤
      2 * δ ^ 2 * Fintype.card (BitString (2 * 3 ^ a + 2 * 3 ^ a)) := by
    intro x y hxy
    rw [BitString.sum_signVal_mul_signVal_eq_card_sub, hcard]
    have hd := hammingDist_trinomialRSHadamardCode_ge n a hxy
    have hmul : ((1 / 2 : ℝ) - δ ^ 2) * (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) ≤
        ((1 / 2 : ℝ) - (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a))) *
          (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact Code.card_mul_two_mul_sq_lt_one (trinomialRSHadamardCode n a) recv hδ
    (fun x _ y _ hxy => hcorr x y hxy)
    (fun x hx => by
      rw [hcard]
      exact (Finset.mem_filter.mp hx).2)

/-- Bit-list dot product modulo `2`. -/
@[expose] def dotBits (u v : List Bool) : Bool :=
  (u.zipWith Bool.and v).foldl Bool.xor false

/-- Executable bit-list version of `trinomialRSHadamardCode`. -/
@[expose] def trinomialRSHadamardBits (tab : List (List (List Bool))) (x idx : List Bool) : Bool :=
  let w := tab.length
  let deg := (x.length + w - 1) / w
  let chunks := Cslib.BitString.listRows deg w x
  let val := hornerBits tab chunks (idx.take w)
  dotBits val (idx.drop w)

/-- `trinomialRSHadamardBits` agrees with `trinomialRSHadamardCode` on `List.ofFn`. -/
theorem trinomialRSHadamardBits_ofFn (n a : ℕ) (x : BitString n)
    (idx : BitString (2 * 3 ^ a + 2 * 3 ^ a)) :
    trinomialRSHadamardBits (trinomialTable a) (List.ofFn x) (List.ofFn idx) =
      trinomialRSHadamardCode n a x idx := by
  let p := (Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx
  have htab_len : (trinomialTable a).length = 2 * 3 ^ a := length_trinomialTable a
  have htake : (List.ofFn idx).take (2 * 3 ^ a) = List.ofFn p.1 := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.length_ofFn] at hi'
    simp only [List.getElem_take, List.getElem_ofFn, p]
    have hidx : idx ⟨i, by omega⟩ =
        (Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a))
          ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx) ⟨i, by omega⟩ := by
      rw [Equiv.apply_symm_apply]
    rw [hidx]
    change Fin.append ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx).1
      ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx).2
      (Fin.castAdd (2 * 3 ^ a) ⟨i, hi'⟩) = _
    exact Fin.append_left _ _ _
  have hdrop : (List.ofFn idx).drop (2 * 3 ^ a) = List.ofFn p.2 := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.length_ofFn] at hi'
    simp only [List.getElem_drop, List.getElem_ofFn, p]
    have hidx : idx ⟨2 * 3 ^ a + i, by omega⟩ =
        (Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a))
          ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx) ⟨2 * 3 ^ a + i, by omega⟩ := by
      rw [Equiv.apply_symm_apply]
    rw [hidx]
    change Fin.append ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx).1
      ((Fin.appendEquiv (2 * 3 ^ a) (2 * 3 ^ a)).symm idx).2
      (Fin.natAdd (2 * 3 ^ a) ⟨i, hi'⟩) = _
    exact Fin.append_right _ _ _
  have hchunks_len :
      (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x)).length =
        rsDeg n (2 * 3 ^ a) := by
    simp [Cslib.BitString.listRows]
  have hval : hornerBits (trinomialTable a)
      (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))
      ((List.ofFn idx).take (2 * 3 ^ a)) =
      List.ofFn (TrinomialField.equivBits a
        (trinomialRSEval n a x ((TrinomialField.equivBits a).symm p.1))) := by
    have hlen_val : (hornerBits (trinomialTable a)
        (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))
        ((List.ofFn idx).take (2 * 3 ^ a))).length = 2 * 3 ^ a :=
      (length_hornerBits _ _ _).trans htab_len
    apply List.ext_getElem (by simp [hlen_val])
    intro j hj hj'
    simp only [List.length_ofFn] at hj'
    have hget : (hornerBits (trinomialTable a)
        (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))
        ((List.ofFn idx).take (2 * 3 ^ a))).getD j false =
        (hornerBits (trinomialTable a)
          (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))
          ((List.ofFn idx).take (2 * 3 ^ a)))[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [← hget, ← equivBits_fieldOfBits_trinomial a _ ⟨j, hj'⟩,
      fieldOfBits_hornerBits (isMulTable_trinomialTable a), htake, fieldOfBits_trinomial_ofFn]
    simp only [List.getElem_ofFn]
    refine congrFun (congrArg (TrinomialField.equivBits a) ?_) ⟨j, hj'⟩
    dsimp only [trinomialRSEval]
    refine Fintype.sum_equiv (finCongr hchunks_len) _
      (fun c : Fin (rsDeg n (2 * 3 ^ a)) =>
        trinomialRSChunk n a x c * ((TrinomialField.equivBits a).symm p.1) ^ c.1) fun c => ?_
    congr 1
    rw [fieldOfBits_trinomialBasis, trinomialRSChunk]
    congr 1
    funext k
    change ((Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))[c.1]).getD
        k.1 false =
      if h : c.1 * (2 * 3 ^ a) + k.1 < n then x ⟨c.1 * (2 * 3 ^ a) + k.1, h⟩ else false
    simp only [Cslib.BitString.listRows, List.getElem_map, List.getElem_range,
      Cslib.BitString.getD_listRow k.2]
    by_cases h : c.1 * (2 * 3 ^ a) + k.1 < n
    · rw [dite_eq_left h, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [h]), Option.getD_some, List.getElem_ofFn]
    · rw [dite_eq_right h, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), Option.getD_none]
  simp only [trinomialRSHadamardBits, htab_len, List.length_ofFn]
  change dotBits (hornerBits (trinomialTable a)
      (Cslib.BitString.listRows (rsDeg n (2 * 3 ^ a)) (2 * 3 ^ a) (List.ofFn x))
      ((List.ofFn idx).take (2 * 3 ^ a)))
      ((List.ofFn idx).drop (2 * 3 ^ a)) = trinomialRSHadamardCode n a x idx
  rw [hval, hdrop, dotBits, ← Cslib.BitString.dotProduct_eq_foldl, trinomialRSHadamardCode]

/-- `trinomialRSHadamardBits` is computable in polynomial time uniformly in `(tab, x, idx)`. -/
@[fun_prop]
theorem computableInPolyTime_trinomialRSHadamardBits :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool =>
        trinomialRSHadamardBits p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encBits encBits)) encBool := by
  unfold trinomialRSHadamardBits dotBits
  set encIn := encPair encTable (encPair encBits encBits)
  have hw : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool => p.1.length) encIn encUnary := by
    fun_prop
  have hdeg : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool =>
        (p.2.1.length + p.1.length - 1) / p.1.length) encIn encUnary := by fun_prop
  have hchunks : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool =>
        Cslib.BitString.listRows ((p.2.1.length + p.1.length - 1) / p.1.length) p.1.length p.2.1)
      encIn (encList encBits) := bitsRowsWithInput hdeg hw (by fun_prop)
  have htake : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool => p.2.2.take p.1.length)
      encIn encBits := bitsTakeWithInput (by fun_prop) hw
  have hdrop : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool => p.2.2.drop p.1.length)
      encIn encBits := bitsDropWithInput (by fun_prop) hw
  have hval : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × List Bool =>
        hornerBits p.1
          (Cslib.BitString.listRows ((p.2.1.length + p.1.length - 1) / p.1.length) p.1.length p.2.1)
          (p.2.2.take p.1.length)) encIn encBits :=
    computableInPolyTime_hornerBits' (by fun_prop) hchunks htake
  exact bitsFoldlWithInput Bool.xor (bitsZipWithInput Bool.and hval hdrop) (const false)

end CslibFrontier.Foundations.FieldTheory.Finite
