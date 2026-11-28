module

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Complexity.Classes.Category.Basic

import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Symmetric Alternation, Single-Valued `FS₂ᴾ`, and Circuit Complexity Category

Symmetric alternating complexity classes `S₂TIME[t(n)]`, `S₂ᴾ`, and `S₂ᴱ`, single-valued `FS₂ᴾ`
function algorithms, the result-class identity `R(FS₂ᴾ) = S₂ᴱ`, Shannon counting bounds for
`2^n / n` De Morgan circuits, and the diagonal constructor reduction turning hard truth-table
generators into Banach–Mazur winning strategies against small circuits. Every proof in this module
uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CslibFrontier.Computability.Complexity.S2TIME`: symmetric alternating time class.
* `CslibFrontier.Computability.Complexity.S2P`, `CslibFrontier.Computability.Complexity.S2E`:
  symmetric polynomial time `S₂ᴾ` and symmetric exponential time `S₂ᴱ`.
* `CslibFrontier.Computability.Complexity.FS2PAlgorithm`,
  `CslibFrontier.Computability.Complexity.FS2PAlgorithm.Outputs`,
  `CslibFrontier.Computability.Complexity.FS2P`: single-valued `FS₂ᴾ` algorithms and function class.
* `CslibFrontier.Computability.Complexity.truthTableFn`: Boolean function on `n` inputs determined
  by a length-`2^n` truth table in standard enumeration order.
* `CslibFrontier.Computability.Complexity.SIZEEventually`: languages whose slices eventually have
  De Morgan circuit complexity at most `s n`.
* `CslibFrontier.Computability.Complexity.diagConstructor`: constructor placing `A(0^{2^n})` at
  length `n` in the standard enumeration.

## Main results

* `CslibFrontier.Computability.Complexity.FS2PAlgorithm.Outputs.unique`: single-valuedness of
  `FS₂ᴾ`.
* `CslibFrontier.Computability.Complexity.resultClass_FS2P`: `R(FS₂ᴾ) = S₂ᴱ`.
* `CslibFrontier.Computability.Complexity.exists_hard_booleanFunction_two_pow_div`: for `n ≥ 128`,
  there exists an `n`-input Boolean function of De Morgan circuit complexity strictly exceeding
  `2^n / n`.
* `CslibFrontier.Computability.Complexity.complexity_le_one_of_one_var`: every 1-variable Boolean
  function has De Morgan circuit complexity at most `1`.
* `CslibFrontier.Computability.Complexity.isMeager_SIZEEventually_of_hard_truth_table`: any
  resource bound containing a truth-table generator exceeding `s n` (and closed under
  `diagConstructor`) makes `SIZEEventually s` and `SIZE s` meager.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.Measure
  Cslib.Complexity.Ladner Turing.MultiTapeTM Filter

/-! ### Symmetric alternation classes `S₂TIME`, `S₂ᴾ`, `S₂ᴱ` -/

/-- Symmetric alternating time `S₂TIME[t(n)]`: languages `L` having a linear-time
verifier `V(a, (π₁, π₂))` on triples with `|π₁| = |π₂| = t |enc a|` such that both players have
winning proofs forcing `V` to output the characteristic bit of `L` on `a`. -/
def S2TIME {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ V : α × (List Bool × List Bool) → Bool,
    ComputableInO V (encPair enc (encPair encBits encBits)) encBool
      (fun p => (encPair enc (encPair encBits encBits) p).length)
      (fun p => (encPair enc (encPair encBits encBits) p).length) ∧
    ∀ a : α,
      (∃ π₁ : List Bool, π₁.length = t (enc a).length ∧
        ∀ π₂ : List Bool, π₂.length = t (enc a).length →
          (V (a, (π₁, π₂)) = true ↔ a ∈ L)) ∧
      (∃ π₂ : List Bool, π₂.length = t (enc a).length ∧
        ∀ π₁ : List Bool, π₁.length = t (enc a).length →
          (V (a, (π₁, π₂)) = true ↔ a ∈ L))}

theorem mem_S2TIME_iff {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {L : Set α} :
    L ∈ S2TIME enc t ↔
      ∃ V : α × (List Bool × List Bool) → Bool,
        ComputableInO V (encPair enc (encPair encBits encBits)) encBool
          (fun p => (encPair enc (encPair encBits encBits) p).length)
          (fun p => (encPair enc (encPair encBits encBits) p).length) ∧
        ∀ a : α,
          (∃ π₁ : List Bool, π₁.length = t (enc a).length ∧
            ∀ π₂ : List Bool, π₂.length = t (enc a).length →
              (V (a, (π₁, π₂)) = true ↔ a ∈ L)) ∧
          (∃ π₂ : List Bool, π₂.length = t (enc a).length ∧
            ∀ π₁ : List Bool, π₁.length = t (enc a).length →
              (V (a, (π₁, π₂)) = true ↔ a ∈ L)) :=
  Iff.rfl

/-- Membership in `S2TIME` from a verifier whose runtime is linear on all valid proof triples. -/
theorem mem_S2TIME_of_time_le {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {L : Set α}
    {V : α × (List Bool × List Bool) → Bool}
    {T S : α × (List Bool × List Bool) → ℕ} {K : ℕ}
    (hV : ComputableInO V (encPair enc (encPair encBits encBits)) encBool T S)
    (hT : ∀ a π₁ π₂, π₁.length = t (enc a).length → π₂.length = t (enc a).length →
      T (a, (π₁, π₂)) ≤ K * (encPair enc (encPair encBits encBits) (a, (π₁, π₂))).length + K)
    (hL : ∀ a : α,
      (∃ π₁ : List Bool, π₁.length = t (enc a).length ∧
        ∀ π₂ : List Bool, π₂.length = t (enc a).length →
          (V (a, (π₁, π₂)) = true ↔ a ∈ L)) ∧
      (∃ π₂ : List Bool, π₂.length = t (enc a).length ∧
        ∀ π₁ : List Bool, π₁.length = t (enc a).length →
          (V (a, (π₁, π₂)) = true ↔ a ∈ L))) :
    L ∈ S2TIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, hg, fun a => ?_⟩
  obtain ⟨⟨π₁, hπ₁, h1⟩, ⟨π₂, hπ₂, h2⟩⟩ := hL a
  refine ⟨⟨π₁, hπ₁, fun π₂' hπ₂' => ?_⟩, ⟨π₂, hπ₂, fun π₁' hπ₁' => ?_⟩⟩
  · rw [hgV _ (hT a π₁ π₂' hπ₁ hπ₂')]; exact h1 π₂' hπ₂'
  · rw [hgV _ (hT a π₁' π₂ hπ₁' hπ₂)]; exact h2 π₁' hπ₁'

/-- Symmetric polynomial time `S₂ᴾ = ⋃_{c ≥ 1} S₂TIME[n^c]`. -/
def S2P {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c ≥ 1, S2TIME enc (fun n => n ^ c)

theorem mem_S2P_iff {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ S2P enc ↔ ∃ c ≥ 1, L ∈ S2TIME enc (fun n => n ^ c) := by
  simp only [S2P, Set.mem_iUnion, exists_prop]

/-- Symmetric exponential time `S₂ᴱ = ⋃_{c ≥ 1} S₂TIME[2^(c * n)]`. -/
def S2E {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c ≥ 1, S2TIME enc (fun n => 2 ^ (c * n))

theorem mem_S2E_iff {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ S2E enc ↔ ∃ c ≥ 1, L ∈ S2TIME enc (fun n => 2 ^ (c * n)) := by
  simp only [S2E, Set.mem_iUnion, exists_prop]

/-! ### Single-valued `FS₂ᴾ` algorithms -/

/-- A single-valued `FS₂ᴾ` algorithm consists of a polynomial proof-length bound `proofLen` and a
polynomial-time verifier `verifier` on triples `(x, (π₁, π₂))`. -/
@[ext]
structure FS2PAlgorithm where
  /-- Polynomial proof-length bound `ℓ(|x|)`. -/
  proofLen : Polynomial ℕ
  /-- Deterministic verifier `V_A(x, π₁, π₂)`. -/
  verifier : List Bool × (List Bool × List Bool) → List Bool
  /-- Polynomial-time computability of the verifier. -/
  computable : ComputableInPolyTime verifier
    (encPair encBits (encPair encBits encBits)) encBits

/-- `A` outputs `y` on input `x` under the symmetric alternation condition. -/
def FS2PAlgorithm.Outputs (A : FS2PAlgorithm) (x y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = A.proofLen.eval x.length ∧
    ∀ π₂ : List Bool, π₂.length = A.proofLen.eval x.length →
      A.verifier (x, (π₁, π₂)) = y) ∧
  (∃ π₂ : List Bool, π₂.length = A.proofLen.eval x.length ∧
    ∀ π₁ : List Bool, π₁.length = A.proofLen.eval x.length →
      A.verifier (x, (π₁, π₂)) = y)

/-- Single-valuedness: an `FS₂ᴾ` algorithm outputs at most one string on each input. -/
theorem FS2PAlgorithm.Outputs.unique {A : FS2PAlgorithm} {x y₁ y₂ : List Bool}
    (h₁ : A.Outputs x y₁) (h₂ : A.Outputs x y₂) : y₁ = y₂ := by
  obtain ⟨π₁, hlen₁, h1⟩ := h₁.1
  obtain ⟨π₂, hlen₂, h2⟩ := h₂.2
  exact (h1 π₂ hlen₂).symm.trans (h2 π₁ hlen₁)

/-- The class `FS₂ᴾ` of total functions `{0,1}* → {0,1}*` computed by a single-valued `FS₂ᴾ`
algorithm. -/
def FS2P : Set (List Bool → List Bool) :=
  {f | ∃ A : FS2PAlgorithm, ∀ x, A.Outputs x (f x)}

theorem mem_FS2P_iff {f : List Bool → List Bool} :
    f ∈ FS2P ↔ ∃ A : FS2PAlgorithm, ∀ x, A.Outputs x (f x) :=
  Iff.rfl

/-- Every polynomial-time function belongs to `FS₂ᴾ` (with empty proofs). -/
theorem FP_subset_FS2P : FP ⊆ FS2P := by
  intro f hf
  have hfP : ComputableInPolyTime f encBits encBits := mem_FP_iff.mp hf
  refine ⟨⟨0, fun p => f p.1, hfP.comp (.fst encBits (encPair encBits encBits))⟩, fun x => ?_⟩
  simp [FS2PAlgorithm.Outputs]

/-- Polynomials over `ℕ` are monotone. -/
private theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

/-- Closure of `FS₂ᴾ` under polynomial-time preprocessing and postprocessing (retaining input). -/
theorem FS2P.comp_polyTime_with {f : List Bool → List Bool} (hf : f ∈ FS2P)
    {g : List Bool → List Bool} (hg : ComputableInPolyTime g encBits encBits)
    {h : List Bool × List Bool → List Bool}
    (hh : ComputableInPolyTime h (encPair encBits encBits) encBits) :
    (fun x => h (x, f (g x))) ∈ FS2P := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨cg, dg, hcg⟩ := hg.polyBounded_length.exists_le
  let q : Polynomial ℕ := A.proofLen.comp (Polynomial.C cg * (Polynomial.X + 1) ^ dg)
  let V' : List Bool × (List Bool × List Bool) → List Bool := fun p =>
    let m := A.proofLen.eval (g p.1).length
    h (p.1, A.verifier (g p.1, (p.2.1.take m, p.2.2.take m)))
  have hV' : ComputableInPolyTime V' (encPair encBits (encPair encBits encBits)) encBits := by
    have hcomp := A.computable
    unfold V'
    fun_prop
  refine ⟨⟨q, V', hV'⟩, fun x => ?_⟩
  have hqx : A.proofLen.eval (g x).length ≤ q.eval x.length := by
    have hgx : (g x).length ≤ cg * (x.length + 1) ^ dg := by
      simpa only [encBits_apply] using hcg x
    have hqeval : q.eval x.length = A.proofLen.eval (cg * (x.length + 1) ^ dg) := by
      simp [q, Polynomial.eval_comp]
    rw [hqeval]
    exact polynomial_eval_mono A.proofLen hgx
  obtain ⟨⟨π₁, hπ₁, h1⟩, ⟨π₂, hπ₂, h2⟩⟩ := hA (g x)
  refine ⟨⟨π₁ ++ List.replicate (q.eval x.length - π₁.length) false, ?_, fun π₂' hπ₂' => ?_⟩,
    ⟨π₂ ++ List.replicate (q.eval x.length - π₂.length) false, ?_, fun π₁' hπ₁' => ?_⟩⟩
  · dsimp only; rw [List.length_append, List.length_replicate]; omega
  · dsimp only [V'] at hπ₂' ⊢
    rw [List.take_left' hπ₁, h1 (π₂'.take _) (by rw [List.length_take]; omega)]
  · dsimp only; rw [List.length_append, List.length_replicate]; omega
  · dsimp only [V'] at hπ₁' ⊢
    rw [List.take_left' hπ₂, h2 (π₁'.take _) (by rw [List.length_take]; omega)]

/-- Every language in `S₂ᴾ` has its one-bit characteristic function in `FS₂ᴾ`. -/
theorem mem_FS2P_charBit_of_mem_S2P {L : Set (List Bool)} (hL : L ∈ S2P encBits) :
    (fun x => [indicator L x]) ∈ FS2P := by
  obtain ⟨c, -, V, hV, hVL⟩ := mem_S2P_iff.mp hL
  have hVpoly : ComputableInPolyTime V (encPair encBits (encPair encBits encBits)) encBool :=
    hV.computableInPolyTime .self .self
  let A : FS2PAlgorithm :=
    { proofLen := Polynomial.X ^ c
      verifier := fun p => [V p]
      computable := by fun_prop }
  refine ⟨A, fun x => ?_⟩
  obtain ⟨⟨π₁, hπ₁, h1⟩, ⟨π₂, hπ₂, h2⟩⟩ := hVL x
  have heval : A.proofLen.eval x.length = x.length ^ c := by simp [A]
  rw [FS2PAlgorithm.Outputs, heval]
  refine ⟨⟨π₁, hπ₁, fun π₂' hπ₂' => ?_⟩, ⟨π₂, hπ₂, fun π₁' hπ₁' => ?_⟩⟩
  · simp only [A, List.cons.injEq, and_true]
    rw [Bool.eq_iff_iff, h1 π₂' hπ₂', indicator_eq_true_iff]
  · simp only [A, List.cons.injEq, and_true]
    rw [Bool.eq_iff_iff, h2 π₁' hπ₁', indicator_eq_true_iff]

/-! ### Result class of `FS₂ᴾ`: `R(FS₂ᴾ) = S₂ᴱ` -/

/-- `stdIndex` in unary is computable in time and space `2 ^ O(|x|)`. -/
theorem exists_computableInO_stdIndex_unary :
    ∃ d : ℕ, ∃ S : List Bool → ℕ,
      ComputableInO stdIndex encBits encUnary (fun x => 2 ^ (d * x.length)) S := by
  let findIdx (p : List Bool × ℕ) : ℕ :=
    ((List.range (2 * p.2)).find? fun j => decide (stdWord j = p.1)).getD 0
  have hfind : ComputableInPolyTime findIdx (encPair encBits encUnary) encUnary := by
    unfold findIdx
    fun_prop
  obtain ⟨C, D, hpad⟩ := hfind.exists_computableInO_pad ComputableInPolyTime.length_bits
  have heq : (fun x : List Bool => findIdx (x, 2 ^ x.length)) = stdIndex := by
    funext x
    have hx : stdIndex x < 2 * 2 ^ x.length := by
      have := stdIndex_add_two_le x
      rw [pow_succ'] at this
      omega
    have hf : (List.range (2 * 2 ^ x.length)).find? (fun j => decide (stdWord j = x)) =
        some (stdIndex x) := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp, List.mem_range.mpr hx, fun j hj => ?_⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl
      rw [stdIndex_stdWord] at hj
      exact lt_irrefl _ hj
    simp [findIdx, hf]
  rw [heq] at hpad
  refine ⟨2 * D, fun a => C * 2 ^ (D * a.length) * ((encBits a).length + 1) ^ D,
    hpad.mono (C + 1) (fun x => ?_) (fun x => ?_)⟩
  · simp only [encBits_apply]
    have h1 : (x.length + 1) ^ D ≤ 2 ^ (D * x.length) := by
      rw [Nat.pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self D
    have h2 : 2 ^ (D * x.length) * (x.length + 1) ^ D ≤ 2 ^ (2 * D * x.length) := by
      calc 2 ^ (D * x.length) * (x.length + 1) ^ D
          ≤ 2 ^ (D * x.length) * 2 ^ (D * x.length) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (2 * D * x.length) := by rw [← pow_add]; congr 1; ring
    have h3 : C * 2 ^ (D * x.length) * (x.length + 1) ^ D ≤ C * 2 ^ (2 * D * x.length) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left C h2
    calc C * 2 ^ (D * x.length) * (x.length + 1) ^ D
        ≤ C * 2 ^ (2 * D * x.length) := h3
      _ ≤ (C + 1) * (2 ^ (2 * D * x.length) + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
  · set m := C * 2 ^ (D * x.length) * ((encBits x).length + 1) ^ D
    calc m ≤ 1 * (m + 1) := by omega
      _ ≤ (C + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)

/-- One bounded step of simulating an `FS₂ᴾ` constructor `A` along proof tuples `(t₁, t₂)`. -/
private def fs2pSimStep (A : FS2PAlgorithm) (par : ℕ × (List Bool × List Bool))
    (z : List Bool) (i : ℕ) : List Bool :=
  if par.1 < z.length then
    z
  else
    let slot := A.proofLen.eval par.1
    let m := A.proofLen.eval z.length
    let π₁ := (par.2.1.drop (i * slot)).take m
    let π₂ := (par.2.2.drop (i * slot)).take m
    (A.verifier (z, (π₁, π₂))).take (par.1 + 1)

/-- Bounded simulation of an `FS₂ᴾ` constructor up to bit `n`. -/
private def fs2pSim (A : FS2PAlgorithm) (par : ℕ × (List Bool × List Bool)) : Bool :=
  ((List.range (par.1 + 1)).foldl (fs2pSimStep A par) []).getD par.1 false

private theorem length_fs2pSimStep_le (A : FS2PAlgorithm) (par : ℕ × (List Bool × List Bool))
    {z : List Bool} (hz : z.length ≤ par.1 + 1) (i : ℕ) :
    (fs2pSimStep A par z i).length ≤ par.1 + 1 := by
  unfold fs2pSimStep
  split_ifs
  · exact hz
  · exact List.length_take_le _ _

private theorem length_foldl_fs2pSimStep_le (A : FS2PAlgorithm)
    (par : ℕ × (List Bool × List Bool)) (k : ℕ) :
    (((List.range (par.1 + 1)).take k).foldl (fs2pSimStep A par) []).length ≤ par.1 + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < (List.range (par.1 + 1)).length
    · rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact length_fs2pSimStep_le A par ih _
    · have h1 : (List.range (par.1 + 1)).take (k + 1) = List.range (par.1 + 1) :=
        List.take_of_length_le (by omega)
      have h2 : (List.range (par.1 + 1)).take k = List.range (par.1 + 1) :=
        List.take_of_length_le (by omega)
      rwa [h1, ← h2]

private theorem computableInPolyTime_fs2pSim (A : FS2PAlgorithm) :
    ComputableInPolyTime (fs2pSim A) (encPair encUnary (encPair encBits encBits)) encBool := by
  have hcomp := A.computable
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        fs2pSimStep A q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encPair encBits encBits)) encBits) encUnary)
      encBits := by
    unfold fs2pSimStep
    fun_prop
  have hfold : ComputableInPolyTime
      (fun par : ℕ × (List Bool × List Bool) =>
        (List.range (par.1 + 1)).foldl (fs2pSimStep A par) [])
      (encPair encUnary (encPair encBits encBits)) encBits :=
    ComputableInPolyTime.foldlWith (encIn := encPair encUnary (encPair encBits encBits))
      (encA := encUnary) (encB := encBits) (encL := encList encUnary)
      (encP := encPair encUnary (encPair encBits encBits))
      (par := id) (list := fun par => List.range (par.1 + 1)) (init := fun _ => [])
      (step := fs2pSimStep A) (by fun_prop) (by fun_prop) (by fun_prop) hstep
      (B := fun par => par.1 + 1)
      (by
        refine PolyBounded.of_forall_le 1 1 fun par => ?_
        simp only [one_mul, pow_one]
        enc_len)
      fun par i _ => by
        simpa only [encBits_apply, id_eq] using length_foldl_fs2pSimStep_le A par i
  unfold fs2pSim
  fun_prop

/-- Build a concatenated proof tuple of length `(n + 1) * slot` from per-round proofs `p i`. -/
private def packProofs (slot : ℕ) (p : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => packProofs slot p k ++ (p k ++ List.replicate (slot - (p k).length) false)

private theorem length_packProofs (slot : ℕ) (p : ℕ → List Bool)
    (hp : ∀ i, (p i).length ≤ slot) (k : ℕ) :
    (packProofs slot p k).length = k * slot := by
  induction k with
  | zero => simp [packProofs]
  | succ k ih =>
    simp only [packProofs, List.length_append, List.length_replicate, ih]
    have := hp k
    rw [Nat.succ_mul]
    omega

private theorem drop_take_packProofs (slot : ℕ) (p : ℕ → List Bool)
    (hp : ∀ i, (p i).length ≤ slot) {k i : ℕ} (hi : i < k) :
    ((packProofs slot p k).drop (i * slot)).take (p i).length = p i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [packProofs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · have hlen := length_packProofs slot p hp k
      rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_right slot hik.le)]
      have hrem : (p i).length ≤ ((packProofs slot p k).drop (i * slot)).length := by
        rw [List.length_drop, hlen]
        have h1 : (i + 1) * slot ≤ k * slot := Nat.mul_le_mul_right slot hik
        have := hp i
        rw [Nat.succ_mul] at h1
        omega
      rw [List.take_append_of_le_length hrem]
      exact ih hik
    · have hlen := length_packProofs slot p hp i
      rw [List.drop_append_of_le_length (le_of_eq hlen.symm), ← hlen, List.drop_length,
        List.nil_append, List.take_left' rfl]

private theorem fs2pSimStep_of_lt (A : FS2PAlgorithm) (par : ℕ × (List Bool × List Bool))
    {z : List Bool} (h : par.1 < z.length) (i : ℕ) :
    fs2pSimStep A par z i = z := by
  unfold fs2pSimStep
  simp only [h, ↓reduceIte]

/-- Invariant for `fs2pSim` when either prover supplies honest round proofs. -/
private theorem fs2pSim_correct_of_step {A : FS2PAlgorithm} {δ : List Bool → List Bool}
    (hδ : IsConstructor δ) {n : ℕ} {t₁ t₂ : List Bool}
    (hstep_ok : ∀ i < n + 1, (δ^[i] []).length ≤ n →
      let slot := A.proofLen.eval n
      let m := A.proofLen.eval (δ^[i] []).length
      A.verifier (δ^[i] [], ((t₁.drop (i * slot)).take m, (t₂.drop (i * slot)).take m)) =
        δ (δ^[i] [])) :
    fs2pSim A (n, (t₁, t₂)) = (δ^[n + 1] []).getD n false := by
  let par := (n, (t₁, t₂))
  have hinv (k : ℕ) (hk : k ≤ n + 1) :
      ((List.range (n + 1)).take k).foldl (fs2pSimStep A par) [] = δ^[k] [] ∨
        ((((List.range (n + 1)).take k).foldl (fs2pSimStep A par) []).length = n + 1 ∧
          ∃ m, ((List.range (n + 1)).take k).foldl (fs2pSimStep A par) [] =
            (δ^[m] []).take (n + 1) ∧ n + 1 ≤ (δ^[m] []).length) := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      have hklt : k < (List.range (n + 1)).length := by rw [List.length_range]; omega
      rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getElem_range]
      rcases ih (by omega) with heq | ⟨hlen, m, htake, hm⟩
      · rw [heq]
        unfold fs2pSimStep
        split_ifs with hgt
        · have hle := length_foldl_fs2pSimStep_le A par k
          rw [heq] at hle
          dsimp only [par] at hle hgt
          have hlen_eq : (δ^[k] []).length = n + 1 := by omega
          refine Or.inr ⟨hlen_eq, k, ?_, by omega⟩
          rw [← hlen_eq, List.take_length]
        · have hlen_le : (δ^[k] []).length ≤ n := Nat.le_of_not_lt hgt
          have hok := hstep_ok k (by omega) hlen_le
          dsimp only [par] at hok ⊢
          rw [hok]
          by_cases hnext : n + 1 ≤ (δ (δ^[k] [])).length
          · refine Or.inr ⟨by rw [List.length_take, min_eq_left hnext], k + 1, ?_, ?_⟩
            · rw [Function.iterate_succ_apply']
            · rw [Function.iterate_succ_apply']; exact hnext
          · refine Or.inl ?_
            rw [Function.iterate_succ_apply', List.take_of_length_le (by omega)]
      · rw [fs2pSimStep_of_lt A par (by change n < _; omega)]
        exact Or.inr ⟨hlen, m, htake, hm⟩
  have hfinal := hinv (n + 1) le_rfl
  rw [show (List.range (n + 1)).take (n + 1) = List.range (n + 1) by
    rw [List.take_of_length_le (by simp)]] at hfinal
  unfold fs2pSim
  rcases hfinal with heq | ⟨_, m, htake, hm⟩
  · rw [heq]
  · rw [htake, List.getD_eq_getElem _ _ (by rw [List.length_take, min_eq_left hm]; omega),
      List.getElem_take, ← List.getD_eq_getElem _ _ (by omega)]
    exact hδ.getD_iterate_eq [] (by omega)
      (lt_of_lt_of_le (Nat.lt_succ_self n) (hδ.le_length_iterate_nil (n + 1)))

private theorem constructorResult_mem_S2E_of_mem_FS2P {δ : List Bool → List Bool}
    (hδF : δ ∈ FS2P) (hδ : IsConstructor δ) :
    constructorResult δ ∈ S2E encBits := by
  classical
  obtain ⟨A, hA⟩ := hδF
  -- Prepare `(stdIndex x, (stdIndex x + 1) * A.proofLen.eval (stdIndex x))` in `2 ^ O(|x|)` time.
  obtain ⟨dIdx, SIdx, hIdx⟩ := exists_computableInO_stdIndex_unary
  have hslotPoly : ComputableInPolyTime (fun n : ℕ => (n + 1) * A.proofLen.eval n)
      encUnary encUnary := by fun_prop
  obtain ⟨Tm, Sm, hTm, _, hmO⟩ := hslotPoly.exists_computableInO
  obtain ⟨cm, dm, hcm⟩ := hTm.exists_le
  have hMcomp := hmO.comp hIdx
  have hsimPoly := computableInPolyTime_fs2pSim A
  obtain ⟨Tsim, Ssim, hTsim, _, hsimO⟩ := hsimPoly.exists_computableInO
  obtain ⟨cs, ds, hcs⟩ := hTsim.exists_le
  -- Polynomial bound on `M(n) = (n + 1) * A.proofLen.eval n`.
  obtain ⟨cM, dM, hcM⟩ := hslotPoly.polyBounded.exists_le
  -- Compute `(n, (t₁.take M, t₂.take M))` and run `fs2pSim A` on it; for `x = []`, return constant.
  let Mfn (x : List Bool) : ℕ := (stdIndex x + 1) * A.proofLen.eval (stdIndex x)
  let b0 : Bool := decide ([] ∈ constructorResult δ)
  let Vraw (p : List Bool × (List Bool × List Bool)) : Bool :=
    if p.1.isEmpty then b0
    else fs2pSim A (stdIndex p.1, (p.2.1.take (Mfn p.1), p.2.2.take (Mfn p.1)))
  -- Show `Vraw` is `ComputableInO` with runtime linear in `|t₁| + |t₂|` plus `2 ^ (D_tot * |x|)`.
  have hproj1 : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.1)
      (encPair encBits (encPair encBits encBits)) encBits
      (fun p => (encPair encBits (encPair encBits encBits) p).length)
      (fun p => (encPair encBits (encPair encBits encBits) p).length) :=
    ComputableInO.fst encBits (encPair encBits encBits)
  have hproj21 : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits
      (fun p => (encPair encBits (encPair encBits encBits) p).length)
      (fun p => (encPair encBits (encPair encBits encBits) p).length) :=
    (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.snd encBits (encPair encBits encBits))
  have hproj22 : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits
      (fun p => (encPair encBits (encPair encBits encBits) p).length)
      (fun p => (encPair encBits (encPair encBits encBits) p).length) :=
    (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.snd encBits (encPair encBits encBits))
  have hnO := hIdx.comp hproj1
  have hMO := hMcomp.comp hproj1
  have ht1O := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp (hproj21.prod hMO)
  have ht2O := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp (hproj22.prod hMO)
  have hsimCallO := hsimO.comp (hnO.prod (ht1O.prod ht2O))
  have hisEmptyO : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.1.isEmpty)
      (encPair encBits (encPair encBits encBits)) encBool
      (fun p => (encPair encBits (encPair encBits encBits) p).length)
      (fun p => (encPair encBits (encPair encBits encBits) p).length) := by
    have hbe : ComputableInO List.isEmpty encBits encBool
        (fun x => x.length) (fun x => x.length) :=
      ComputableInO.of_linear
        ((ComputableInDegree.listIsEmpty encBool).comp ComputableInDegree.bitsToList)
    exact hbe.comp_linear hproj1
  have hconstO : ComputableInO (fun _ : List Bool × (List Bool × List Bool) => b0)
      (encPair encBits (encPair encBits encBits)) encBool
      (fun p => (encPair encBits (encPair encBits encBits) p).length)
      (fun p => (encPair encBits (encPair encBits encBits) p).length) :=
    ComputableInO.const b0
  have hVrawO_raw := ComputableInO.ite hisEmptyO hconstO hsimCallO
  have hVrawO : ComputableInO Vraw (encPair encBits (encPair encBits encBits)) encBool _ _ :=
    hVrawO_raw
  have hstd_le (x : List Bool) (hx : 1 ≤ x.length) : stdIndex x + 1 ≤ 2 ^ (2 * x.length) := by
    have h1 := stdIndex_add_two_le x
    have h2 : 2 ^ (x.length + 1) ≤ 2 ^ (2 * x.length) :=
      Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hM_le (x : List Bool) (hx : 1 ≤ x.length) :
      Mfn x ≤ cM * 2 ^ (dM * (2 * x.length + 1)) := by
    have h1 := hcM (stdIndex x)
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hstd_le x hx
    have h3 : stdIndex x + 1 ≤ 2 ^ (2 * x.length + 1) :=
      h2.trans (Nat.pow_le_pow_right two_pos (by omega))
    calc Mfn x ≤ cM * (stdIndex x + 1) ^ dM := h1
      _ ≤ cM * (2 ^ (2 * x.length + 1)) ^ dM := Nat.mul_le_mul_left cM (Nat.pow_le_pow_left h3 dM)
      _ = cM * 2 ^ (dM * (2 * x.length + 1)) := by rw [← pow_mul, mul_comm (2 * x.length + 1)]
  set cM_exp := cM + 3 * dM + 2
  have hM_le_pow (x : List Bool) (hx : 1 ≤ x.length) : Mfn x ≤ 2 ^ (cM_exp * x.length) := by
    have h1 := hM_le x hx
    have hcM_pow : cM ≤ 2 ^ (cM * x.length) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right cM hx))
    have hexp : dM * (2 * x.length + 1) ≤ 3 * dM * x.length := by nlinarith
    calc Mfn x ≤ cM * 2 ^ (dM * (2 * x.length + 1)) := h1
      _ ≤ 2 ^ (cM * x.length) * 2 ^ (3 * dM * x.length) :=
          Nat.mul_le_mul hcM_pow (Nat.pow_le_pow_right two_pos hexp)
      _ = 2 ^ ((cM + 3 * dM) * x.length) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (cM_exp * x.length) := Nat.pow_le_pow_right two_pos (by dsimp [cM_exp]; nlinarith)
  have hTm_le (x : List Bool) (hx : 1 ≤ x.length) :
      Tm (stdIndex x) ≤ cm * 2 ^ (2 * dm * x.length) := by
    have h1 := hcm (stdIndex x)
    simp only [encUnary_apply, List.length_replicate] at h1
    calc Tm (stdIndex x) ≤ cm * (stdIndex x + 1) ^ dm := h1
      _ ≤ cm * (2 ^ (2 * x.length)) ^ dm :=
          Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (hstd_le x hx) dm)
      _ = cm * 2 ^ (2 * dm * x.length) := by rw [← pow_mul]; congr 1; ring
  have hTsim_le (x t₁ t₂ : List Bool) (hx : 1 ≤ x.length) :
      Tsim (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x))) ≤
        cs * 8 ^ ds * 2 ^ (ds * cM_exp * x.length) := by
    have h1 := hcs (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x)))
    have hlen_in :
        (encPair encUnary (encPair encBits encBits)
          (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x)))).length + 1 ≤
          8 * 2 ^ (cM_exp * x.length) := by
      have hstd := hstd_le x hx
      have hM := hM_le_pow x hx
      have h2x : 2 ^ (2 * x.length) ≤ 2 ^ (cM_exp * x.length) :=
        Nat.pow_le_pow_right two_pos (by dsimp [cM_exp]; nlinarith)
      have hpow1 : 1 ≤ 2 ^ (cM_exp * x.length) := Nat.one_le_two_pow
      have ht1 : (t₁.take (Mfn x)).length ≤ Mfn x := List.length_take_le _ _
      have ht2 : (t₂.take (Mfn x)).length ≤ Mfn x := List.length_take_le _ _
      enc_len
    calc Tsim (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x)))
        ≤ cs * ((encPair encUnary (encPair encBits encBits)
            (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x)))).length + 1) ^ ds := h1
      _ ≤ cs * (8 * 2 ^ (cM_exp * x.length)) ^ ds :=
          Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hlen_in ds)
      _ = cs * 8 ^ ds * 2 ^ (ds * cM_exp * x.length) := by
          rw [mul_pow, ← pow_mul]; ring_nf
  set c := max 1 (max cM_exp (max dIdx (max (2 * dm) (ds * cM_exp))))
  set K := 30 + 6 * cm + cs * 8 ^ ds
  refine mem_S2E_iff.mpr ⟨c, le_max_left _ _, ?_⟩
  refine mem_S2TIME_of_time_le (K := K) hVrawO (fun x t₁ t₂ ht₁ ht₂ => ?_) (fun x => ?_)
  · set p := (x, (t₁, t₂))
    set L := (encPair encBits (encPair encBits encBits) p).length
    rw [encBits_apply] at ht₁ ht₂
    rcases Nat.eq_zero_or_pos x.length with hx0 | hxpos
    · have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx0
      subst hxnil
      simp only [p, List.isEmpty_nil, ↓reduceIte]
      change L + L ≤ K * L + K
      have hK2 : 2 ≤ K := by dsimp only [K]; omega
      calc L + L = 2 * L := by ring
        _ ≤ K * L := Nat.mul_le_mul_right L hK2
        _ ≤ K * L + K := Nat.le_add_right _ _
    · have hne : x.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hxpos)
      have hLge : 2 ^ (c * x.length) ≤ L := by
        have : t₂.length ≤ L := by dsimp only [L, p]; enc_len
        omega
      have hc_idx : 2 ^ (dIdx * x.length) ≤ L :=
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hLge
      have hc_M : Mfn x ≤ L :=
        (hM_le_pow x hxpos).trans ((Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _
          (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hLge)
      have hc_dm : 2 ^ (2 * dm * x.length) ≤ L :=
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hLge
      have hc_ds : 2 ^ (ds * cM_exp * x.length) ≤ L :=
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hLge
      have hTmL : Tm (stdIndex x) ≤ cm * L := (hTm_le x hxpos).trans (Nat.mul_le_mul_left cm hc_dm)
      have hTsimL : Tsim (stdIndex x, (t₁.take (Mfn x), t₂.take (Mfn x))) ≤ cs * 8 ^ ds * L :=
        (hTsim_le x t₁ t₂ hxpos).trans (Nat.mul_le_mul_left _ hc_ds)
      have ht1L : t₁.length ≤ L := by dsimp only [L, p]; enc_len
      have ht2L : t₂.length ≤ L := by dsimp only [L, p]; enc_len
      have hpair1 : (encPair encBits encUnary (t₁, Mfn x)).length ≤ 3 * L + 2 := by
        enc_len
      have hpair2 : (encPair encBits encUnary (t₂, Mfn x)).length ≤ 3 * L + 2 := by
        enc_len
      simp only [Function.comp_apply, p, hne, Bool.false_eq_true, ↓reduceIte]
      have hK_le : (15 + 2 * cm + cs * 8 ^ ds) * L + 4 ≤ K * L + K := by
        have h1 : 15 + 2 * cm + cs * 8 ^ ds ≤ K := by dsimp only [K]; omega
        have h2 : 4 ≤ K := by dsimp only [K]; omega
        exact Nat.add_le_add (Nat.mul_le_mul_right L h1) h2
      refine le_trans ?_ hK_le
      dsimp only [L, Mfn] at hpair1 hpair2 hTmL hTsimL hc_idx hc_M ht1L ht2L ⊢
      linarith
  · -- Symmetric alternation correctness on every `x : List Bool`.
    rcases List.eq_nil_or_concat x with rfl | ⟨x', b, rfl⟩
    · refine ⟨⟨[false], by simp, fun π₂ _ => ?_⟩, ⟨[false], by simp, fun π₁ _ => ?_⟩⟩
      · simp [Vraw, b0]
      · simp [Vraw, b0]
    · set x := x'.concat b
      have hxpos : 1 ≤ x.length := by simp [x]
      have hMx : Mfn x ≤ 2 ^ (c * x.length) :=
        (hM_le_pow x hxpos).trans (Nat.pow_le_pow_right two_pos
          (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right _ _))))
      set n := stdIndex x
      set slot := A.proofLen.eval n
      -- Pick honest prover-1 and prover-2 proofs for each iterate `δ^[i] []`.
      have hex1 (i : ℕ) : ∃ π₁ : List Bool, π₁.length = A.proofLen.eval (δ^[i] []).length ∧
          ∀ π₂ : List Bool, π₂.length = A.proofLen.eval (δ^[i] []).length →
            A.verifier (δ^[i] [], (π₁, π₂)) = δ (δ^[i] []) := (hA (δ^[i] [])).1
      have hex2 (i : ℕ) : ∃ π₂ : List Bool, π₂.length = A.proofLen.eval (δ^[i] []).length ∧
          ∀ π₁ : List Bool, π₁.length = A.proofLen.eval (δ^[i] []).length →
            A.verifier (δ^[i] [], (π₁, π₂)) = δ (δ^[i] []) := (hA (δ^[i] [])).2
      choose p1 hp1_len hp1_ok using hex1
      choose p2 hp2_len hp2_ok using hex2
      -- Clamp `p1 i` / `p2 i` to `[]` when `(δ^[i] []).length > n` so every packed proof has
      -- length `≤ slot`.
      let q1 (i : ℕ) : List Bool := if (δ^[i] []).length ≤ n then p1 i else []
      let q2 (i : ℕ) : List Bool := if (δ^[i] []).length ≤ n then p2 i else []
      have hq1_le (i : ℕ) : (q1 i).length ≤ slot := by
        dsimp only [q1]; split_ifs with h
        · rw [hp1_len i]; exact polynomial_eval_mono A.proofLen h
        · exact Nat.zero_le _
      have hq2_le (i : ℕ) : (q2 i).length ≤ slot := by
        dsimp only [q2]; split_ifs with h
        · rw [hp2_len i]; exact polynomial_eval_mono A.proofLen h
        · exact Nat.zero_le _
      let T1 : List Bool :=
        packProofs slot q1 (n + 1) ++ List.replicate (2 ^ (c * x.length) - Mfn x) false
      let T2 : List Bool :=
        packProofs slot q2 (n + 1) ++ List.replicate (2 ^ (c * x.length) - Mfn x) false
      have hT1_len : T1.length = 2 ^ (c * x.length) := by
        rw [List.length_append, length_packProofs slot q1 hq1_le (n + 1), List.length_replicate]
        change Mfn x + (2 ^ (c * x.length) - Mfn x) = 2 ^ (c * x.length)
        omega
      have hT2_len : T2.length = 2 ^ (c * x.length) := by
        rw [List.length_append, length_packProofs slot q2 hq2_le (n + 1), List.length_replicate]
        change Mfn x + (2 ^ (c * x.length) - Mfn x) = 2 ^ (c * x.length)
        omega
      have hT1_take : T1.take (Mfn x) = packProofs slot q1 (n + 1) := by
        exact List.take_left' (length_packProofs slot q1 hq1_le (n + 1))
      have hT2_take : T2.take (Mfn x) = packProofs slot q2 (n + 1) := by
        exact List.take_left' (length_packProofs slot q2 hq2_le (n + 1))
      have hne_empty : x.isEmpty = false := by simp [x]
      refine ⟨⟨T1, by simpa only [encBits_apply] using hT1_len, fun π₂ hπ₂ => ?_⟩,
        ⟨T2, by simpa only [encBits_apply] using hT2_len, fun π₁ hπ₁ => ?_⟩⟩
      · rw [encBits_apply] at hπ₂
        simp only [Vraw, hne_empty, Bool.false_eq_true, ↓reduceIte, hT1_take]
        rw [fs2pSim_correct_of_step hδ (n := n) fun i hi hlen => ?_]
        · exact (mem_constructorResult_iff_of_lt hδ
            (lt_of_lt_of_le (Nat.lt_succ_self n) (hδ.le_length_iterate_nil (n + 1)))).symm
        · dsimp only
          have hq1_eq : q1 i = p1 i := by simp only [q1, hlen, ↓reduceIte]
          have hslice1 : ((packProofs slot q1 (n + 1)).drop (i * slot)).take
              (A.proofLen.eval (δ^[i] []).length) = p1 i := by
            have h1 := drop_take_packProofs slot q1 hq1_le hi
            rwa [hq1_eq, hp1_len i] at h1
          have hslice2_len :
              (((π₂.take (Mfn x)).drop (i * slot)).take
                (A.proofLen.eval (δ^[i] []).length)).length
                = A.proofLen.eval (δ^[i] []).length := by
            have hm_le : A.proofLen.eval (δ^[i] []).length ≤ slot :=
              polynomial_eval_mono A.proofLen hlen
            have htake_len : (π₂.take (Mfn x)).length = Mfn x := by
              rw [List.length_take, hπ₂, min_eq_left hMx]
            rw [List.length_take, List.length_drop, htake_len, min_eq_left]
            change A.proofLen.eval (δ^[i] []).length ≤ (n + 1) * slot - i * slot
            have hsub : (i + 1) * slot ≤ (n + 1) * slot := Nat.mul_le_mul_right slot hi
            rw [Nat.succ_mul] at hsub
            omega
          rw [hslice1]
          exact hp1_ok i _ hslice2_len
      · rw [encBits_apply] at hπ₁
        simp only [Vraw, hne_empty, Bool.false_eq_true, ↓reduceIte, hT2_take]
        rw [fs2pSim_correct_of_step hδ (n := n) fun i hi hlen => ?_]
        · exact (mem_constructorResult_iff_of_lt hδ
            (lt_of_lt_of_le (Nat.lt_succ_self n) (hδ.le_length_iterate_nil (n + 1)))).symm
        · dsimp only
          have hq2_eq : q2 i = p2 i := by simp only [q2, hlen, ↓reduceIte]
          have hslice2 : ((packProofs slot q2 (n + 1)).drop (i * slot)).take
              (A.proofLen.eval (δ^[i] []).length) = p2 i := by
            have h2 := drop_take_packProofs slot q2 hq2_le hi
            rwa [hq2_eq, hp2_len i] at h2
          have hslice1_len :
              (((π₁.take (Mfn x)).drop (i * slot)).take
                (A.proofLen.eval (δ^[i] []).length)).length
                = A.proofLen.eval (δ^[i] []).length := by
            have hm_le : A.proofLen.eval (δ^[i] []).length ≤ slot :=
              polynomial_eval_mono A.proofLen hlen
            have htake_len : (π₁.take (Mfn x)).length = Mfn x := by
              rw [List.length_take, hπ₁, min_eq_left hMx]
            rw [List.length_take, List.length_drop, htake_len, min_eq_left]
            change A.proofLen.eval (δ^[i] []).length ≤ (n + 1) * slot - i * slot
            have hsub : (i + 1) * slot ≤ (n + 1) * slot := Nat.mul_le_mul_right slot hi
            rw [Nat.succ_mul] at hsub
            omega
          rw [hslice2]
          exact hp2_ok i _ hslice1_len

private theorem constructorResult_oneBit (L : Set (List Bool)) (b : ℕ → Bool)
    (hb : ∀ k, b k = true ↔ stdWord k ∈ L) :
    constructorResult (fun z : List Bool => z ++ [b z.length]) = L := by
  let δ : List Bool → List Bool := fun z => z ++ [b z.length]
  have hδc : IsConstructor δ := isConstructor_iff.mpr fun z => ⟨List.prefix_append _ _, by simp [δ]⟩
  refine (constructorResult_unique hδc fun n => ?_).symm
  have hlen (k : ℕ) : (δ^[k] []).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; simp [δ, ih]
  have hbits (k : ℕ) : ∀ j (hj : j < (δ^[k] []).length), (δ^[k] [])[j] = true ↔ stdWord j ∈ L := by
    induction k with
    | zero => intro j hj; simp at hj
    | succ k ih =>
      intro j hj
      have hlenk := hlen k
      have hstep : δ^[k + 1] [] = δ^[k] [] ++ [b k] := by
        rw [Function.iterate_succ_apply']
        change δ^[k] [] ++ [b (δ^[k] []).length] = _
        rw [hlenk]
      simp only [hstep] at hj ⊢
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by omega)]
        exact ih j (by omega)
      · have hjeq : j = k := by simp [hlenk] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simpa only [hlenk, Nat.sub_self, List.getElem_singleton] using hb j
  rw [mem_cylinder_iff]
  exact charPrefix_eq_iff.mpr (hbits n)

private theorem mem_resultClass_FS2P_of_mem_S2E {L : Set (List Bool)} (hL : L ∈ S2E encBits) :
    L ∈ resultClass FS2P := by
  classical
  obtain ⟨c, -, V, hV, hVL⟩ := mem_S2E_iff.mp hL
  have hVpoly : ComputableInPolyTime V (encPair encBits (encPair encBits encBits)) encBool :=
    hV.computableInPolyTime .self .self
  let ℓ : Polynomial ℕ := (Polynomial.X + 1) ^ c
  let lenBound (z : List Bool) : ℕ :=
    capPow 2 (c * (stdWord z.length).length) ((z.length + 1) ^ c)
  have hlenBound_eq (z : List Bool) : lenBound z = 2 ^ (c * (stdWord z.length).length) := by
    have hpow : 2 ^ (c * (stdWord z.length).length) ≤ (z.length + 1) ^ c := by
      rw [mul_comm c, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_length_stdWord_le z.length) c
    exact min_eq_left hpow
  let V' (p : List Bool × (List Bool × List Bool)) : List Bool :=
    p.1 ++ [V (stdWord p.1.length, (p.2.1.take (lenBound p.1), p.2.2.take (lenBound p.1)))]
  have hlenPoly : ComputableInPolyTime lenBound encBits encUnary := by
    unfold lenBound
    fun_prop
  have hV' : ComputableInPolyTime V' (encPair encBits (encPair encBits encBits)) encBits := by
    let encIn := encPair encBits (encPair encBits encBits)
    have hp1 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.1)
        encIn encBits := ComputableInPolyTime.fst _ _
    have hp21 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.1)
        encIn encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hp22 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.2)
        encIn encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hsw : ComputableInPolyTime
        (fun p : List Bool × (List Bool × List Bool) => stdWord p.1.length) encIn encBits :=
      computableInPolyTime_stdWord.comp (ComputableInPolyTime.length_bits.comp hp1)
    have hlen1 := hlenPoly.comp hp1
    have ht1 := ComputableInPolyTime.bitsTakeWithInput hp21 hlen1
    have ht2 := ComputableInPolyTime.bitsTakeWithInput hp22 hlen1
    have hbit : ComputableInPolyTime
        (fun p : List Bool × (List Bool × List Bool) =>
          [V (stdWord p.1.length, (p.2.1.take (lenBound p.1), p.2.2.take (lenBound p.1)))])
        encIn encBits :=
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp
        (hVpoly.comp (hsw.prod (ht1.prod ht2)))
    exact ComputableInPolyTime.bitsAppend hp1 hbit
  let A : FS2PAlgorithm := ⟨ℓ, V', hV'⟩
  let δ : List Bool → List Bool := fun z => z ++ [decide (stdWord z.length ∈ L)]
  have hδc : IsConstructor δ := isConstructor_iff.mpr fun z => ⟨List.prefix_append _ _, by simp [δ]⟩
  have hδF : δ ∈ FS2P := by
    refine ⟨A, fun z => ?_⟩
    obtain ⟨⟨π₁, hπ₁, h1⟩, ⟨π₂, hπ₂, h2⟩⟩ := hVL (stdWord z.length)
    simp only [encBits_apply] at hπ₁ hπ₂ h1 h2
    have hℓz : A.proofLen.eval z.length = (z.length + 1) ^ c := by simp [A, ℓ]
    have hpow : 2 ^ (c * (stdWord z.length).length) ≤ (z.length + 1) ^ c := by
      rw [mul_comm c, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_length_stdWord_le z.length) c
    rw [FS2PAlgorithm.Outputs, hℓz]
    refine ⟨⟨π₁ ++ List.replicate ((z.length + 1) ^ c - π₁.length) false, ?_, fun π₂' hπ₂' => ?_⟩,
      ⟨π₂ ++ List.replicate ((z.length + 1) ^ c - π₂.length) false, ?_, fun π₁' hπ₁' => ?_⟩⟩
    · rw [List.length_append, List.length_replicate]; omega
    · simp only [A, V', δ, hlenBound_eq, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [List.take_left' hπ₁, Bool.eq_iff_iff,
        h1 (π₂'.take _) (by rw [List.length_take]; omega), decide_eq_true_iff]
    · rw [List.length_append, List.length_replicate]; omega
    · simp only [A, V', δ, hlenBound_eq, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [List.take_left' hπ₂, Bool.eq_iff_iff,
        h2 (π₁'.take _) (by rw [List.length_take]; omega), decide_eq_true_iff]
  have hres : constructorResult δ = L :=
    constructorResult_oneBit L (fun k => decide (stdWord k ∈ L)) (fun _ => decide_eq_true_iff)
  exact mem_resultClass_iff.mpr ⟨δ, hδF, hδc, hres⟩

/-- **`R(FS₂ᴾ) = S₂ᴱ`**: the result class of single-valued `FS₂ᴾ` constructors equals symmetric
exponential time `S₂ᴱ`. -/
theorem resultClass_FS2P : resultClass FS2P = S2E encBits := by
  ext L
  rw [mem_resultClass_iff]
  refine ⟨?_, fun hL => mem_resultClass_iff.mp (mem_resultClass_FS2P_of_mem_S2E hL)⟩
  rintro ⟨δ, hδF, hδ, rfl⟩
  exact constructorResult_mem_S2E_of_mem_FS2P hδF hδ

/-! ### Truth tables, `SIZEEventually`, and Shannon counting bounds -/

/-- The `n`-input Boolean function determined by a truth table `tt : List Bool` indexed in the
standard enumeration order (`stdWord (2^n - 1 + i)`). -/
def truthTableFn (n : ℕ) (tt : List Bool) : BooleanFunction n :=
  fun v => tt.getD (stdIndex (List.ofFn v) - (2 ^ n - 1)) false

/-- Every `n`-bit string has standard index in `[2^n - 1, 2^(n+1) - 1)`. -/
theorem stdIndex_ofFn_bounds {n : ℕ} (v : Fin n → Bool) :
    2 ^ n - 1 ≤ stdIndex (List.ofFn v) ∧ stdIndex (List.ofFn v) < 2 ^ (n + 1) - 1 := by
  have h1 := two_pow_length_stdWord_le (stdIndex (List.ofFn v))
  rw [stdWord_stdIndex, List.length_ofFn] at h1
  have h2 := stdIndex_add_two_le (List.ofFn v)
  rw [List.length_ofFn] at h2
  omega

/-- Encoding an `n`-input Boolean function as its length-`2^n` truth table in standard enumeration
order and decoding via `truthTableFn` recovers the original function. -/
theorem truthTableFn_map_range {n : ℕ} (f : BooleanFunction n) :
    truthTableFn n
      ((List.range (2 ^ n)).map fun i =>
        f (fun j : Fin n => (stdWord (2 ^ n - 1 + i)).getD j.1 false)) = f := by
  funext v
  obtain ⟨hlo, hhi⟩ := stdIndex_ofFn_bounds v
  set off := stdIndex (List.ofFn v) - (2 ^ n - 1)
  have hoff_lt : off < 2 ^ n := by rw [pow_succ'] at hhi; omega
  have hword : stdWord (2 ^ n - 1 + off) = List.ofFn v := by
    rw [show 2 ^ n - 1 + off = stdIndex (List.ofFn v) by omega, stdWord_stdIndex]
  change ((List.range (2 ^ n)).map fun i =>
    f (fun j : Fin n => (stdWord (2 ^ n - 1 + i)).getD j.1 false)).getD off false = f v
  rw [List.getD_eq_getElem _ _ (by simp [hoff_lt]), List.getElem_map, List.getElem_range, hword]
  congr 1
  funext j
  simp

/-- If a language's characteristic prefix up to `2^(n+1) - 1` has `tt` (of length `2^n`) at
offset `2^n - 1`, then its `n`-th slice equals `truthTableFn n tt`. -/
theorem slice_eq_truthTableFn_of_cylinder {L : Language Bool} {n : ℕ} {pre tt : List Bool}
    (hpre : pre.length = 2 ^ n - 1) (htt : tt.length = 2 ^ n)
    (hcyl : (L : Set (List Bool)) ∈ cylinder (pre ++ tt)) :
    L.slice n = truthTableFn n tt := by
  funext v
  obtain ⟨hlo, hhi⟩ := stdIndex_ofFn_bounds v
  set j := stdIndex (List.ofFn v)
  have hlen : (pre ++ tt).length = 2 ^ (n + 1) - 1 := by
    rw [List.length_append, hpre, htt, pow_succ']; omega
  have hj : j < (pre ++ tt).length := by omega
  have hbit := charPrefix_eq_iff.mp (mem_cylinder_iff.mp hcyl) j hj
  rw [stdWord_stdIndex] at hbit
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  refine hbit.symm.trans ?_
  have hget : (pre ++ tt)[j] = tt[j - (2 ^ n - 1)]'(by omega) := by
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  rw [hget, truthTableFn, List.getD_eq_getElem _ _ (by omega)]

/-- The class of binary languages whose slices eventually have De Morgan circuit complexity at
most `s n`. -/
def SIZEEventually (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∀ᶠ n in atTop, complexity interpretation (single (Language.slice L n)) ≤ s n}

theorem mem_SIZEEventually_iff {s : ℕ → ℕ} {L : Set (List Bool)} :
    L ∈ SIZEEventually s ↔
      ∀ᶠ n in atTop, complexity interpretation (single (Language.slice L n)) ≤ s n :=
  Iff.rfl

/-- Strict `Cslib.Circuits.Boolean.SIZE s` is contained in `SIZEEventually s`. -/
theorem SIZE_subset_SIZEEventually (s : ℕ → ℕ) :
    (SIZE s : Set (Set (List Bool))) ⊆ SIZEEventually s := fun _ hL =>
  mem_SIZEEventually_iff.mpr (Eventually.of_forall hL)

/-- `P/poly` is contained in `SIZEEventually (fun n => 2^n / n)`. -/
theorem PPoly_subset_SIZEEventually_two_pow_div :
    (PPoly : Set (Set (List Bool))) ⊆ SIZEEventually (fun n => 2 ^ n / n) := by
  intro L hL
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp (mem_PPoly.mp hL)
  have hev : ∀ᶠ n : ℕ in atTop, n * (c * (n + 1) ^ d) < 2 ^ n :=
    Cslib.PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => n * (c * (n + 1) ^ d)) (by fun_prop)
  refine mem_SIZEEventually_iff.mpr ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  exact (hcd n).trans ((Nat.le_div_iff_mul_le hn1).mpr (by rw [mul_comm]; exact hn.le))

/-- **Shannon counting lower bound at `2^n / n`**: for every `n ≥ 128`, there exists an `n`-input
Boolean function with De Morgan circuit complexity strictly exceeding `2^n / n`. -/
theorem exists_hard_booleanFunction_two_pow_div {n : ℕ} (hn : 128 ≤ n) :
    ∃ f : BooleanFunction n, 2 ^ n / n < complexity interpretation (single f) := by
  classical
  set s := 2 ^ n / n
  set c := (computableFunctions n s).ncard
  have hsn : n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) n
  have h64n : 64 * n ^ 2 ≤ 2 ^ n := by
    have haux : ∀ m, 128 ≤ m → 64 * m ^ 2 ≤ 2 ^ m := by
      intro m hm
      have hbase : 64 * 128 ^ 2 ≤ 2 ^ 128 := by norm_num
      induction m, hm using Nat.le_induction with
      | base => exact hbase
      | succ k hk ih =>
        calc 64 * (k + 1) ^ 2 ≤ 2 * (64 * k ^ 2) := by nlinarith
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
    exact haux n hn
  have hs_ge : n + 1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have h60s : 60 * s ≤ 2 ^ (n - 1) := by
    have h1 : 120 * s ≤ 2 ^ n :=
      (Nat.mul_le_mul_right s (by omega : 120 ≤ n)).trans hsn
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  have hcount : c * s.factorial ≤ 4 * s ^ 2 * (20 * s ^ 2) ^ s := by
    refine (card_computableFunctions_mul_factorial_le n s).trans ?_
    calc (s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s)
        ≤ (2 * s) * (5 * (2 * s) ^ 2) ^ s * (2 * s) := by gcongr <;> omega
      _ = 4 * s ^ 2 * (20 * s ^ 2) ^ s := by ring
  have hc_mul : c * s ^ s ≤ 4 * s ^ 2 * (60 * s) ^ s * s ^ s := by
    calc c * s ^ s ≤ c * (3 ^ s * s.factorial) :=
          Nat.mul_le_mul_left _ (Nat.pow_self_le_three_pow_mul_factorial s)
      _ = 3 ^ s * (c * s.factorial) := by ring
      _ ≤ 3 ^ s * (4 * s ^ 2 * (20 * s ^ 2) ^ s) := Nat.mul_le_mul_left _ hcount
      _ = 4 * s ^ 2 * (60 * s) ^ s * s ^ s := by
          rw [mul_pow, mul_pow, show (60 : ℕ) ^ s = 3 ^ s * 20 ^ s by rw [← mul_pow]; norm_num]
          ring
  have hc_le : c ≤ 4 * s ^ 2 * (60 * s) ^ s :=
    Nat.le_of_mul_le_mul_right hc_mul (pow_pos (by omega) s)
  have h4s2_lt : 4 * s ^ 2 < 2 ^ s := by
    have hs16 : 16 ≤ s := by omega
    have haux : ∀ m, 16 ≤ m → 4 * m ^ 2 < 2 ^ m := by
      intro m hm
      have hbase : 4 * 16 ^ 2 < 2 ^ 16 := by norm_num
      induction m, hm using Nat.le_induction with
      | base => exact hbase
      | succ k hk ih =>
        calc 4 * (k + 1) ^ 2 ≤ 2 * (4 * k ^ 2) := by nlinarith
          _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih two_pos
          _ = 2 ^ (k + 1) := by rw [pow_succ']
    exact haux s hs16
  have hlt : c < 2 ^ (2 ^ n) := by
    calc c ≤ 4 * s ^ 2 * (60 * s) ^ s := hc_le
      _ < 2 ^ s * (2 ^ (n - 1)) ^ s := by
          refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h4s2_lt (pow_pos (by omega) s)) ?_
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h60s s)
      _ = 2 ^ (s + (n - 1) * s) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (n * s) := by
          congr 1; cases n with | zero => omega | succ m => simp [Nat.succ_mul]; omega
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right two_pos hsn
  have hcard_univ : Fintype.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
    simp [BooleanFunction]
  have hne : (computableFunctions n s)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hcard : c = 2 ^ (2 ^ n) := by
      dsimp only [c]
      rw [hemp, Set.ncard_univ, Nat.card_eq_fintype_card, hcard_univ]
    omega
  obtain ⟨f, hf⟩ := hne
  refine ⟨f, ?_⟩
  by_contra hle
  push Not at hle
  exact hf (Boolean.mem_computableFunctions.mpr (by
    obtain ⟨C, hC, hsize⟩ := complexity_le_iff.mp hle
    exact ⟨C, hC, hsize⟩))

/-- Every 1-variable Boolean function has De Morgan circuit complexity at most `1` (strictly below
`2^1 / 1 = 2`), demonstrating that the `2^n / n` circuit-complexity threshold requires `n ≥ 2`. -/
theorem complexity_le_one_of_one_var (f : BooleanFunction 1) :
    complexity interpretation (single f) ≤ 1 := by
  have hcases : (f = fun _ => false) ∨ (f = fun _ => true) ∨ (f = fun x => x 0) ∨
      (f = fun x => !x 0) := by
    cases h0 : f (fun _ => false) <;> cases h1 : f (fun _ => true)
    · left; funext x; have hx : (x = fun _ => false) ∨ (x = fun _ => true) := by
        cases h : x 0
        · left; funext i; fin_cases i; exact h
        · right; funext i; fin_cases i; exact h
      rcases hx with rfl | rfl <;> assumption
    · right; right; left; funext x; cases h : x 0
      · have : x = fun _ => false := by funext i; fin_cases i; exact h
        rw [this, h0]
      · have : x = fun _ => true := by funext i; fin_cases i; exact h
        rw [this, h1]
    · right; right; right; funext x; cases h : x 0
      · have : x = fun _ => false := by funext i; fin_cases i; exact h
        rw [this, h0]; rfl
      · have : x = fun _ => true := by funext i; fin_cases i; exact h
        rw [this, h1]; rfl
    · right; left; funext x; cases h : x 0
      · have : x = fun _ => false := by funext i; fin_cases i; exact h
        rw [this, h0]
      · have : x = fun _ => true := by funext i; fin_cases i; exact h
        rw [this, h1]
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Synthesis.complexity_le
      (Synthesis.of_forall_eq_const (b := false) fun _ => rfl)
  · exact Synthesis.complexity_le
      (Synthesis.of_forall_eq_const (b := true) fun _ => rfl)
  · exact (complexity_le_of_computes
      (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin 1)))
      (Circuit.wiring_computes (σ := signature) (fun _ : Fin 1 => (0 : Fin 1))
        interpretation)).trans (by simp)
  · exact (complexity_not_le (fun x : BitString 1 => x 0)).trans (by
      have h0 : complexity interpretation (single fun x : BitString 1 => x 0) ≤ 0 :=
        (complexity_le_of_computes
          (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin 1)))
          (Circuit.wiring_computes (σ := signature) (fun _ : Fin 1 => (0 : Fin 1))
            interpretation)).trans (by simp)
      omega)

/-! ### Diagonal constructor from hard truth-table generators -/

/-- The length parameter `n = ⌊log₂ |x|⌋ + 1`, satisfying `|x| ≤ 2^n - 1` and
`2^n ≤ 2 * |x| + 2` for every binary string `x`. -/
def padLevel (len : ℕ) : ℕ :=
  Nat.log 2 len + 1

theorem le_two_pow_padLevel_sub_one (len : ℕ) : len ≤ 2 ^ padLevel len - 1 := by
  have h : len < 2 ^ padLevel len := Nat.lt_pow_succ_log_self one_lt_two len
  omega

theorem two_pow_padLevel_le (len : ℕ) : 2 ^ padLevel len ≤ 2 * len + 2 := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · simp [padLevel]
  · rw [padLevel, pow_succ']
    have := Nat.pow_log_le_self 2 hpos.ne'
    omega

/-- Diagonal constructor built from a truth-table generator `A` and threshold `n₀`:
on input `x`, let `n = padLevel |x|`, pad `x` with zeros to length `2^n - 1`, and append a
length-`2^n` block equal to `A(0^{2^n})` (for `n ≥ n₀`) or `0^{2^n}` (for `n < n₀`). -/
def diagConstructor (A : List Bool → List Bool) (n₀ : ℕ) (x : List Bool) : List Bool :=
  let n := padLevel x.length
  let pad := List.replicate (2 ^ n - x.length - 1) false
  let tt :=
    if n < n₀ then List.replicate (2 ^ n) false
    else (A (List.replicate (2 ^ n) false) ++ List.replicate (2 ^ n) false).take (2 ^ n)
  x ++ pad ++ tt

/-- Expansion of `diagConstructor` into its padding and truth-table assembly stages. -/
theorem diagConstructor_eq (A : List Bool → List Bool) (n₀ : ℕ) (x : List Bool) :
    diagConstructor A n₀ x =
      let n := padLevel x.length
      let pad := List.replicate (2 ^ n - x.length - 1) false
      let tt :=
        if n < n₀ then List.replicate (2 ^ n) false
        else (A (List.replicate (2 ^ n) false) ++ List.replicate (2 ^ n) false).take (2 ^ n)
      x ++ pad ++ tt := by
  unfold diagConstructor
  rfl

/-- `diagConstructor A n₀` is unconditionally a constructor for every function `A`. -/
theorem isConstructor_diagConstructor (A : List Bool → List Bool) (n₀ : ℕ) :
    IsConstructor (diagConstructor A n₀) := isConstructor_iff.mpr fun x => by
  have hpos : 0 < 2 ^ padLevel x.length := Nat.two_pow_pos _
  refine ⟨by rw [diagConstructor, List.append_assoc]; exact List.prefix_append _ _, ?_⟩
  simp only [diagConstructor, List.length_append, List.length_replicate]
  split_ifs
  · simp only [List.length_replicate]; omega
  · rw [List.length_take, List.length_append, List.length_replicate,
      min_eq_left (Nat.le_add_left _ _)]
    omega

/-- Query word `0^{2^{padLevel |x|}}` is polynomial-time computable from `x`. -/
theorem computableInPolyTime_diagQuery :
    ComputableInPolyTime (fun x : List Bool => List.replicate (2 ^ padLevel x.length) false)
      encBits encBits := by
  have hlog : ComputableInPolyTime (fun x : List Bool => padLevel x.length) encBits encUnary := by
    unfold padLevel
    have h1 : ComputableInPolyTime (fun x : List Bool => Nat.log 2 x.length) encBits encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits)
    exact ComputableInPolyTime.unary_add.comp (h1.prod (.const 1))
  have hpow : ComputableInPolyTime (fun x : List Bool => 2 ^ padLevel x.length)
      encBits encUnary := by
    have heq : (fun x : List Bool => 2 ^ padLevel x.length) =
        fun x => capPow 2 (padLevel x.length) (2 * x.length + 2) := by
      funext x
      exact (min_eq_left (two_pow_padLevel_le x.length)).symm
    rw [heq]
    fun_prop
  exact (ComputableInPolyTime.bitsReplicate false).comp hpow

/-- Postprocessing map assembling `diagConstructor A n₀ x` from `(x, A (0^{2^n}))` in polynomial
time. -/
theorem computableInPolyTime_diagPost (n₀ : ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let n := padLevel p.1.length
        let pad := List.replicate (2 ^ n - p.1.length - 1) false
        let tt :=
          if n < n₀ then List.replicate (2 ^ n) false
          else (p.2 ++ List.replicate (2 ^ n) false).take (2 ^ n)
        p.1 ++ pad ++ tt)
      (encPair encBits encBits) encBits := by
  have hlog : ComputableInPolyTime (fun p : List Bool × List Bool => padLevel p.1.length)
      (encPair encBits encBits) encUnary := by
    unfold padLevel
    have h1 : ComputableInPolyTime (fun x : List Bool => Nat.log 2 x.length) encBits encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits)
    exact ComputableInPolyTime.unary_add.comp ((h1.comp (.fst _ _)).prod (.const 1))
  have hpow : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ padLevel p.1.length)
      (encPair encBits encBits) encUnary := by
    have heq : (fun p : List Bool × List Bool => 2 ^ padLevel p.1.length) =
        fun p => capPow 2 (padLevel p.1.length) (2 * p.1.length + 2) := by
      funext p
      exact (min_eq_left (two_pow_padLevel_le p.1.length)).symm
    rw [heq]
    fun_prop
  have hrep : ComputableInPolyTime (fun k : ℕ => List.replicate k false) encUnary encBits :=
    ComputableInPolyTime.bitsReplicate false
  have hlen1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (.fst _ _)
  have hpad : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        List.replicate (2 ^ padLevel p.1.length - p.1.length - 1) false)
      (encPair encBits encBits) encBits :=
    hrep.comp (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hpow hlen1) (.const 1))
  have hzeros : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.replicate (2 ^ padLevel p.1.length) false)
      (encPair encBits encBits) encBits :=
    hrep.comp hpow
  have hcond : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (padLevel p.1.length < n₀))
      (encPair encBits encBits) encBool := by fun_prop
  have helse : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.2 ++ List.replicate (2 ^ padLevel p.1.length) false).take (2 ^ padLevel p.1.length))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend (.snd _ _) hzeros) hpow
  have htt : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        if padLevel p.1.length < n₀ then List.replicate (2 ^ padLevel p.1.length) false
        else (p.2 ++ List.replicate (2 ^ padLevel p.1.length) false).take (2 ^ padLevel p.1.length))
      (encPair encBits encBits) encBits := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond hzeros helse
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend (.fst _ _) hpad) htt

/-- If `A ∈ FS₂ᴾ`, then `diagConstructor A n₀ ∈ FS₂ᴾ`. -/
theorem diagConstructor_mem_FS2P {A : List Bool → List Bool} (hA : A ∈ FS2P) (n₀ : ℕ) :
    diagConstructor A n₀ ∈ FS2P :=
  FS2P.comp_polyTime_with hA computableInPolyTime_diagQuery (computableInPolyTime_diagPost n₀)

/-- **Core diagonal strategy theorem**: if `A` outputs truth tables of length `2^n` and circuit
complexity strictly greater than `s n` for all `n ≥ n₀`, then `diagConstructor A n₀` defeats every
Player I constructor against `SIZEEventually s`. -/
theorem diagConstructor_wins_SIZEEventually {A : List Bool → List Bool} {s : ℕ → ℕ} {n₀ : ℕ}
    (hA : ∀ n ≥ n₀,
      (A (List.replicate (2 ^ n) false)).length = 2 ^ n ∧
      s n < complexity interpretation (single (truthTableFn n (A (List.replicate (2 ^ n) false)))))
    {γ : List Bool → List Bool} (hγ : IsConstructor γ) :
    playResult γ (diagConstructor A n₀) ∉ SIZEEventually s := by
  intro hmem
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  set δ := diagConstructor A n₀
  have hδ : IsConstructor δ := isConstructor_diagConstructor A n₀
  set k := 2 ^ max N n₀
  set x := γ ((δ ∘ γ)^[k] [])
  have hxlen : k ≤ x.length := by
    have h1 := (hδ.comp hγ).le_length_iterate_nil k
    have h2 := hγ.length_lt_apply ((δ ∘ γ)^[k] [])
    dsimp only [x]
    omega
  set n := padLevel x.length
  have hn_ge : max N n₀ < n := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two x.length
    change k ≤ x.length at hxlen
    have h2 : 2 ^ max N n₀ < 2 ^ n := lt_of_le_of_lt hxlen hlt
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp h2
  have hnN : N ≤ n := le_trans (le_max_left N n₀) hn_ge.le
  have hnn0 : n₀ ≤ n := le_trans (le_max_right N n₀) hn_ge.le
  obtain ⟨httlen, hhard⟩ := hA n hnn0
  have hnotlt : ¬ (n < n₀) := by omega
  have hδx : δ x = (x ++ List.replicate (2 ^ n - x.length - 1) false) ++
      A (List.replicate (2 ^ n) false) := by
    simp only [δ, diagConstructor, n, hnotlt, ↓reduceIte]
    congr 1
    rw [List.take_left' httlen]
  have hcyl : playResult γ δ ∈ cylinder (δ x) := by
    have : δ x = (δ ∘ γ)^[k + 1] [] := by rw [Function.iterate_succ_apply']; rfl
    rw [this, playResult_eq]
    exact constructorResult_mem_cylinder (hδ.comp hγ) (k + 1)
  rw [hδx] at hcyl
  have hprelen : (x ++ List.replicate (2 ^ n - x.length - 1) false).length = 2 ^ n - 1 := by
    have hle := le_two_pow_padLevel_sub_one x.length
    rw [List.length_append, List.length_replicate]
    dsimp only [n]
    omega
  have hslice := slice_eq_truthTableFn_of_cylinder (L := playResult γ δ) hprelen httlen hcyl
  have hle_s := hN n hnN
  rw [hslice] at hle_s
  omega

/-- **Parametric meagerness from hard truth-table generators**: whenever `Δ` contains
`diagConstructor A n₀` for a truth-table generator `A` beating size `s n` for all `n ≥ n₀`,
`SIZEEventually s` is `Δ`-meager. -/
theorem isMeager_SIZEEventually_of_hard_truth_table {Δ : Set (List Bool → List Bool)}
    {A : List Bool → List Bool} {s : ℕ → ℕ} {n₀ : ℕ}
    (hdiag : diagConstructor A n₀ ∈ Δ)
    (hA : ∀ n ≥ n₀,
      (A (List.replicate (2 ^ n) false)).length = 2 ^ n ∧
      s n < complexity interpretation
        (single (truthTableFn n (A (List.replicate (2 ^ n) false))))) :
    IsMeager Δ (SIZEEventually s) :=
  isMeager_iff.mpr ⟨diagConstructor A n₀, isConstructor_diagConstructor A n₀, hdiag,
    fun _ hγ => diagConstructor_wins_SIZEEventually hA hγ⟩

end CslibFrontier.Computability.Complexity
