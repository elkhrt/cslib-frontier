module

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Quadratic Gauss Sums over Binary Affine Subspaces

This module gives an exact polynomial-time algorithm for evaluating quadratic Gauss sums
`∑_{x ∈ {0,1}^n, A x = b (mod 2)} i^{Q(x)}` where
`Q(x) = c + ∑_j a_j x_j + 2 ∑_{j<k} b_{j,k} x_j x_k` is a mod-4 quadratic form over Boolean
variables. Each elimination step removes the leading variable `x_0` either by substituting an
active parity equation from the linear system (using the exact mod-4 lifting identity for Boolean
affine forms) or by summing directly over `x_0 ∈ {0,1}` (which introduces at most one linear
parity constraint when `a_0` is even and folds an odd linear term into `Q` when `a_0` is odd).

## Main definitions

- `CslibFrontier.Algorithms.LinearAlgebra.ZMod4Bit`: 2-bit encoding of `ZMod 4`.
- `CslibFrontier.Algorithms.LinearAlgebra.QuadForm`: mod-4 quadratic form on `n` Boolean variables.
- `CslibFrontier.Algorithms.LinearAlgebra.qgsEval`: exact `n`-step elimination evaluator returning
  a Gaussian integer in `ℤ × ℤ`.

## Main results

- `CslibFrontier.Algorithms.LinearAlgebra.giToComplex_qgsEval`: exactness of `qgsEval` against the
  complex quadratic Gauss sum over `{x : Fin n → Bool | Holds F (List.ofFn x)}`.
- `CslibFrontier.Algorithms.LinearAlgebra.computableInPolyTime_qgsEval`: plain multi-tape Turing
  machine polynomial-time computability of `qgsEval`.
-/

public section

namespace CslibFrontier.Algorithms.LinearAlgebra

open Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity.XORSAT.Dense

/-! ### Part 1: Two-bit `ZMod 4` arithmetic and Gaussian integers -/

/-- Two-bit representation `(lo, hi)` of an element `(lo ? 1 : 0) + 2 * (hi ? 1 : 0) ∈ ZMod 4`. -/
abbrev ZMod4Bit := Bool × Bool

/-- Gaussian integer `(re, im)` representing `re + im * I ∈ ℤ[i]`. -/
abbrev GaussInt := ℤ × ℤ

/-- Encoding of `ZMod4Bit`. -/
abbrev encZ4 : ZMod4Bit ↪ List Bool := encPair encBool encBool

/-- Encoding of `GaussInt`. -/
abbrev encGaussInt : GaussInt ↪ List Bool := encPair encIntBin encIntBin

/-- Interpret `ZMod4Bit` in `ZMod 4`. -/
@[expose] def z4ToZMod4 (a : ZMod4Bit) : ZMod 4 :=
  (if a.1 then 1 else 0) + (if a.2 then 2 else 0)

/-- Interpret a Boolean bit as `0` or `1` in `ZMod 4`. -/
@[expose] def boolToZMod4 (b : Bool) : ZMod 4 := if b then 1 else 0

@[simp] lemma boolToZMod4_false : boolToZMod4 false = 0 := rfl

@[simp] lemma boolToZMod4_true : boolToZMod4 true = 1 := rfl

/-- Addition in `ZMod4Bit`. -/
@[expose] def z4Add (a b : ZMod4Bit) : ZMod4Bit :=
  (a.1 ^^ b.1, a.2 ^^ b.2 ^^ (a.1 && b.1))

/-- Negation in `ZMod4Bit`. -/
@[expose] def z4Neg (a : ZMod4Bit) : ZMod4Bit := (a.1, a.2 ^^ a.1)

/-- Multiplication in `ZMod4Bit`. -/
@[expose] def z4Mul (a b : ZMod4Bit) : ZMod4Bit :=
  (a.1 && b.1, (a.1 && b.2) ^^ (a.2 && b.1))

/-- Embed a Boolean into `ZMod4Bit` as `0` or `1`. -/
@[expose] def z4OfBool (b : Bool) : ZMod4Bit := (b, false)

/-- Embed a Boolean into `ZMod4Bit` as `0` or `2`. -/
@[expose] def z4TwoOfBool (b : Bool) : ZMod4Bit := (false, b)

/-- Embed `GaussInt` into `ℂ`. -/
@[expose] noncomputable def giToComplex (z : GaussInt) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- Multiplication in `GaussInt`. -/
def giMul (a b : GaussInt) : GaussInt :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Power `i ^ a ∈ ℤ[i]` for `a : ZMod4Bit`. -/
def giPowI (a : ZMod4Bit) : GaussInt :=
  match a with
  | (false, false) => (1, 0)
  | (true, false) => (0, 1)
  | (false, true) => (-1, 0)
  | (true, true) => (0, -1)

/-- The Gaussian integer `1 + i ^ a`. -/
@[expose] def giOnePlusPowI (a : ZMod4Bit) : GaussInt :=
  let w := giPowI a
  (1 + w.1, w.2)

lemma z4Add_spec (a b : ZMod4Bit) : z4ToZMod4 (z4Add a b) = z4ToZMod4 a + z4ToZMod4 b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

lemma z4Neg_spec (a : ZMod4Bit) : z4ToZMod4 (z4Neg a) = -z4ToZMod4 a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> decide

lemma z4Mul_spec (a b : ZMod4Bit) : z4ToZMod4 (z4Mul a b) = z4ToZMod4 a * z4ToZMod4 b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

lemma z4OfBool_spec (b : Bool) : z4ToZMod4 (z4OfBool b) = boolToZMod4 b := by
  cases b <;> decide

lemma z4TwoOfBool_spec (b : Bool) : z4ToZMod4 (z4TwoOfBool b) = 2 * boolToZMod4 b := by
  cases b <;> decide

lemma giToComplex_giMul (a b : GaussInt) :
    giToComplex (giMul a b) = giToComplex a * giToComplex b := by
  simp only [giToComplex, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  have h4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

lemma giToComplex_giPowI (a : ZMod4Bit) :
    giToComplex (giPowI a) = Complex.I ^ (z4ToZMod4 a).val := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> cases a2
  · simp [giPowI, giToComplex, z4ToZMod4]
  · simp only [giPowI, giToComplex, z4ToZMod4, Bool.false_eq_true, ↓reduceIte, zero_add,
      show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
    norm_num
  · simp only [giPowI, giToComplex, z4ToZMod4, Bool.false_eq_true, ↓reduceIte, add_zero,
      show (1 : ZMod 4).val = 1 by decide, pow_one]
    norm_num
  · simp only [giPowI, giToComplex, z4ToZMod4, ↓reduceIte,
      show (1 + 2 : ZMod 4).val = 3 by decide, pow_succ]
    norm_num

lemma giToComplex_giOnePlusPowI (a : ZMod4Bit) :
    giToComplex (giOnePlusPowI a) = 1 + Complex.I ^ (z4ToZMod4 a).val := by
  rw [← giToComplex_giPowI]
  simp [giOnePlusPowI, giToComplex]
  ring

lemma complex_I_pow_zmod4_add (u v : ZMod 4) :
    Complex.I ^ (u + v).val = Complex.I ^ u.val * Complex.I ^ v.val := by
  rw [ZMod.val_add, ← complex_I_pow_mod_four, pow_add]

/-! ### Part 2: Mod-4 quadratic forms and lifting identities -/

/-- A mod-4 quadratic form `(const, (lin, quad))` on `n` Boolean variables:
`const + ∑_j lin_j x_j + 2 ∑_{j < k} quad_{j, k} x_j x_k`. -/
abbrev QuadForm := ZMod4Bit × (List ZMod4Bit × List (List Bool))

/-- Encoding of `QuadForm`. -/
abbrev encQuadForm : QuadForm ↪ List Bool :=
  encPair encZ4 (encPair (encList encZ4) (encList encBits))

/-- A `QuadForm` has width `n` when `lin` has length `n` and `quad` is an `n × n` bit table. -/
def QuadFormWidth (n : ℕ) (q : QuadForm) : Prop :=
  q.2.1.length = n ∧ q.2.2.length = n ∧ ∀ r ∈ q.2.2, r.length = n

/-- Recursive evaluation of the homogeneous linear + upper-triangular quadratic part of a
`QuadForm` on a Boolean vector `x`. -/
@[expose] def evalQuadBody : List ZMod4Bit → List (List Bool) → List Bool → ZMod 4
  | _, _, [] => 0
  | lin, quad, b :: y =>
    let a0 := z4ToZMod4 (lin.headD (false, false))
    let b0 := (quad.headD []).tail
    (if b then a0 + 2 * boolToZMod4 (XORSAT.Dense.dot b0 y) else 0) +
      evalQuadBody lin.tail (quad.tail.map List.tail) y

/-- Full evaluation of a `QuadForm` in `ZMod 4`. -/
@[expose] def evalQuad (q : QuadForm) (x : List Bool) : ZMod 4 :=
  z4ToZMod4 q.1 + evalQuadBody q.2.1 q.2.2 x

/-- The zero `QuadForm` of width `n`. -/
@[expose] def zeroQuadForm (n : ℕ) : QuadForm :=
  ((false, false), (List.replicate n (false, false), List.replicate n (List.replicate n false)))

/-- Pointwise sum of two `QuadForm`s of equal width. -/
@[expose] def quadAdd (q₁ q₂ : QuadForm) : QuadForm :=
  (z4Add q₁.1 q₂.1,
    (q₁.2.1.zipWith z4Add q₂.2.1, q₁.2.2.zipWith (List.zipWith Bool.xor) q₂.2.2))

/-- Exact mod-4 quadratic representation of `k * boolToZMod4 (r ^^ dot v x)`. -/
@[expose] def affineQuadForm (k : ZMod4Bit) (r : Bool) (v : List Bool) : QuadForm :=
  let c := z4Mul k (z4OfBool r)
  let linCoeff := z4Mul k (if r then (true, true) else (true, false))
  let lin := v.map fun u ↦ if u then linCoeff else (false, false)
  let quad := v.map fun u ↦ if k.1 && u then v else List.replicate v.length false
  (c, (lin, quad))

/-- Exact mod-4 quadratic representation of `2 * boolToZMod4 ((r ^^ dot v x) && dot w x)`. -/
@[expose] def crossQuadForm (r : Bool) (v w : List Bool) : QuadForm :=
  let lin := v.zipWith (fun u z ↦ z4TwoOfBool ((r ^^ u) && z)) w
  let zW := List.replicate w.length false
  let zV := List.replicate v.length false
  let quad := (v.zip w).map fun p ↦
    (if p.1 then w else zW).zipWith Bool.xor (if p.2 then v else zV)
  ((false, false), (lin, quad))

private lemma dot_replicate_false (n : ℕ) (x : List Bool) :
    XORSAT.Dense.dot (List.replicate n false) x = false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | nil => rfl
    | cons b xs =>
      simp only [List.replicate_succ, XORSAT.Dense.dot, ih]
      rfl

private lemma dot_xor_eq {v w : List Bool} (h : v.length = w.length) (x : List Bool) :
    XORSAT.Dense.dot (v.zipWith Bool.xor w) x =
      (XORSAT.Dense.dot v x ^^ XORSAT.Dense.dot w x) := by
  induction v generalizing w x with
  | nil => cases w <;> simp_all [XORSAT.Dense.dot]
  | cons a vs ih =>
    cases w with
    | nil => simp at h
    | cons b ws =>
      cases x with
      | nil => simp [XORSAT.Dense.dot]
      | cons c xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zipWith_cons_cons, XORSAT.Dense.dot, ih h]
        cases a <;> cases b <;> cases c <;>
          cases XORSAT.Dense.dot vs xs <;> cases XORSAT.Dense.dot ws xs <;> decide

private lemma two_mul_boolToZMod4_xor (a b : Bool) :
    2 * boolToZMod4 (a ^^ b) = 2 * boolToZMod4 a + 2 * boolToZMod4 b := by
  cases a <;> cases b <;> decide

private lemma zipWith_tail {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β) :
    (l₁.zipWith f l₂).tail = l₁.tail.zipWith f l₂.tail := by
  cases l₁ <;> cases l₂ <;> simp

private lemma map_tail_zipWith_xor (q₁ q₂ : List (List Bool)) :
    (q₁.zipWith (List.zipWith Bool.xor) q₂).tail.map List.tail =
      (q₁.tail.map List.tail).zipWith (List.zipWith Bool.xor) (q₂.tail.map List.tail) := by
  rw [zipWith_tail]
  set t₁ := q₁.tail
  set t₂ := q₂.tail
  clear_value t₁ t₂
  induction t₁ generalizing t₂ with
  | nil => simp
  | cons r₁ rs₁ ih =>
    cases t₂ with
    | nil => simp
    | cons r₂ rs₂ =>
      simp only [List.zipWith_cons_cons, List.map_cons, zipWith_tail]
      congr 1
      exact ih rs₂

lemma zeroQuadForm_width (n : ℕ) : QuadFormWidth n (zeroQuadForm n) := by
  refine ⟨by simp [zeroQuadForm], by simp [zeroQuadForm], fun r hr ↦ ?_⟩
  simp only [zeroQuadForm, List.mem_replicate] at hr
  simp [hr.2]

lemma evalQuad_zeroQuadForm (n : ℕ) (x : List Bool) (hx : x.length = n) :
    evalQuad (zeroQuadForm n) x = 0 := by
  simp only [evalQuad, zeroQuadForm, z4ToZMod4, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  induction x generalizing n with
  | nil => rfl
  | cons b ys ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
      simp only [evalQuadBody, List.replicate_succ, List.headD_cons, List.tail_cons,
        List.map_replicate, dot_replicate_false]
      have h0 : (if b then z4ToZMod4 (false, false) + 2 * boolToZMod4 false else 0) = 0 := by
        cases b <;> decide
      rw [h0, zero_add]
      exact ih n hx

lemma quadAdd_width {n : ℕ} {q₁ q₂ : QuadForm}
    (h₁ : QuadFormWidth n q₁) (h₂ : QuadFormWidth n q₂) :
    QuadFormWidth n (quadAdd q₁ q₂) := by
  refine ⟨by simp [quadAdd, h₁.1, h₂.1], by simp [quadAdd, h₁.2.1, h₂.2.1], fun r hr ↦ ?_⟩
  simp only [quadAdd, List.mem_iff_getElem] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  simp only [List.length_zipWith, h₁.2.1, h₂.2.1, min_self] at hi
  rw [List.getElem_zipWith]
  have hr₁ := h₁.2.2 _ (List.getElem_mem (by rw [h₁.2.1]; exact hi))
  have hr₂ := h₂.2.2 _ (List.getElem_mem (by rw [h₂.2.1]; exact hi))
  simp [hr₁, hr₂]

lemma evalQuad_quadAdd {n : ℕ} {q₁ q₂ : QuadForm} {x : List Bool}
    (h₁ : QuadFormWidth n q₁) (h₂ : QuadFormWidth n q₂) (hx : x.length = n) :
    evalQuad (quadAdd q₁ q₂) x = evalQuad q₁ x + evalQuad q₂ x := by
  simp only [evalQuad, quadAdd, z4Add_spec]
  suffices hbody : ∀ {m : ℕ} (l₁ l₂ : List ZMod4Bit) (m₁ m₂ : List (List Bool)) (y : List Bool),
      l₁.length = m → l₂.length = m → m₁.length = m → m₂.length = m →
      (∀ r ∈ m₁, r.length = m) → (∀ r ∈ m₂, r.length = m) → y.length = m →
      evalQuadBody (l₁.zipWith z4Add l₂) (m₁.zipWith (List.zipWith Bool.xor) m₂) y =
        evalQuadBody l₁ m₁ y + evalQuadBody l₂ m₂ y by
    rw [hbody q₁.2.1 q₂.2.1 q₁.2.2 q₂.2.2 x h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 hx]
    ring
  intro m l₁ l₂ m₁ m₂ y
  induction y generalizing m l₁ l₂ m₁ m₂ with
  | nil => intros; simp [evalQuadBody]
  | cons b ys ih =>
    intro hl₁ hl₂ hm₁ hm₂ hmr₁ hmr₂ hy
    cases m with
    | zero => simp at hy
    | succ m =>
      cases l₁ with
      | nil => simp at hl₁
      | cons a₁ tl₁ =>
        cases l₂ with
        | nil => simp at hl₂
        | cons a₂ tl₂ =>
          cases m₁ with
          | nil => simp at hm₁
          | cons r₁ tm₁ =>
            cases m₂ with
            | nil => simp at hm₂
            | cons r₂ tm₂ =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁ hl₂ hm₁ hm₂ hy
              have hr₁ : r₁.length = m + 1 := hmr₁ r₁ (List.mem_cons_self ..)
              have hr₂ : r₂.length = m + 1 := hmr₂ r₂ (List.mem_cons_self ..)
              have htail₁ : ∀ r ∈ tm₁.map List.tail, r.length = m := by
                intro r hr
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                have := hmr₁ r' (List.mem_cons_of_mem _ hr'); simp [this]
              have htail₂ : ∀ r ∈ tm₂.map List.tail, r.length = m := by
                intro r hr
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                have := hmr₂ r' (List.mem_cons_of_mem _ hr'); simp [this]
              simp only [List.zipWith_cons_cons, evalQuadBody, List.headD_cons, List.tail_cons,
                zipWith_tail]
              have hmap : (tm₁.zipWith (List.zipWith Bool.xor) tm₂).map List.tail =
                  (tm₁.map List.tail).zipWith (List.zipWith Bool.xor) (tm₂.map List.tail) := by
                have := map_tail_zipWith_xor (r₁ :: tm₁) (r₂ :: tm₂)
                simp only [List.zipWith_cons_cons, List.tail_cons] at this
                exact this
              rw [hmap, ih tl₁ tl₂ (tm₁.map List.tail) (tm₂.map List.tail) hl₁ hl₂
                (by simp [hm₁]) (by simp [hm₂]) htail₁ htail₂ hy]
              rw [z4Add_spec, dot_xor_eq (by simp [hr₁, hr₂]), two_mul_boolToZMod4_xor]
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

lemma affineQuadForm_width (k : ZMod4Bit) (r : Bool) (v : List Bool) :
    QuadFormWidth v.length (affineQuadForm k r v) := by
  refine ⟨by simp [affineQuadForm], by simp [affineQuadForm], fun row hrow ↦ ?_⟩
  simp only [affineQuadForm, List.mem_map] at hrow
  obtain ⟨u, -, rfl⟩ := hrow
  split_ifs <;> simp

lemma evalQuad_affineQuadForm (k : ZMod4Bit) (r : Bool) (v x : List Bool)
    (hvx : v.length = x.length) :
    evalQuad (affineQuadForm k r v) x =
      z4ToZMod4 k * boolToZMod4 (r ^^ XORSAT.Dense.dot v x) := by
  simp only [evalQuad, affineQuadForm, z4Mul_spec, z4OfBool_spec]
  induction v generalizing x with
  | nil =>
    cases x with
    | nil => simp [evalQuadBody, XORSAT.Dense.dot]
    | cons _ _ => simp at hvx
  | cons u vs ih =>
    cases x with
    | nil => simp at hvx
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hvx
      simp only [List.map_cons, evalQuadBody, List.headD_cons, List.tail_cons,
        List.map_map, List.length_cons]
      have hquad_tail :
          (List.map (List.tail ∘ fun u' ↦ if k.1 && u' then u :: vs else
            List.replicate (vs.length + 1) false) vs) =
          List.map (fun u' ↦ if k.1 && u' then vs else List.replicate vs.length false) vs := by
        refine List.map_congr_left fun u' _ ↦ ?_
        simp only [Function.comp_apply]
        split_ifs <;> simp
      rw [hquad_tail]
      have hih := ih ys hvx
      have hstep :
          z4ToZMod4 k * boolToZMod4 r +
            ((if b then z4ToZMod4 (if u then z4Mul k (if r then (true, true) else (true, false))
              else (false, false)) +
              2 * boolToZMod4 (XORSAT.Dense.dot
                (if k.1 && u then u :: vs else List.replicate (vs.length + 1) false).tail ys)
              else 0) +
              evalQuadBody (vs.map fun u' ↦ if u' then
                z4Mul k (if r then (true, true) else (true, false)) else (false, false))
                (vs.map fun u' ↦ if k.1 && u' then vs else List.replicate vs.length false) ys) =
          (if b then z4ToZMod4 (if u then z4Mul k (if r then (true, true) else (true, false))
              else (false, false)) +
              2 * boolToZMod4 (XORSAT.Dense.dot
                (if k.1 && u then u :: vs else List.replicate (vs.length + 1) false).tail ys)
              else 0) +
            (z4ToZMod4 k * boolToZMod4 r +
              evalQuadBody (vs.map fun u' ↦ if u' then
                z4Mul k (if r then (true, true) else (true, false)) else (false, false))
                (vs.map fun u' ↦ if k.1 && u' then vs else List.replicate vs.length false) ys) := by
        ring
      rw [hstep, hih]
      have hdot_tail :
          XORSAT.Dense.dot
            (if k.1 && u then u :: vs else List.replicate (vs.length + 1) false).tail ys =
          (k.1 && u && XORSAT.Dense.dot vs ys) := by
        cases hk1 : k.1 <;> cases hu : u <;> simp [dot_replicate_false]
      rw [hdot_tail]
      change (if b then z4ToZMod4 (if u then z4Mul k (if r then (true, true) else (true, false))
          else (false, false)) +
          2 * boolToZMod4 (k.1 && u && XORSAT.Dense.dot vs ys) else 0) +
        z4ToZMod4 k * boolToZMod4 (r ^^ XORSAT.Dense.dot vs ys) =
        z4ToZMod4 k * boolToZMod4 (r ^^ ((u && b) ^^ XORSAT.Dense.dot vs ys))
      rcases k with ⟨k1, k2⟩
      set t := XORSAT.Dense.dot vs ys
      cases k1 <;> cases k2 <;> cases r <;> cases u <;> cases b <;> cases t <;> decide

lemma crossQuadForm_width (r : Bool) {v w : List Bool} (hvw : v.length = w.length) :
    QuadFormWidth v.length (crossQuadForm r v w) := by
  refine ⟨by simp [crossQuadForm, hvw], by simp [crossQuadForm, hvw], fun row hrow ↦ ?_⟩
  simp only [crossQuadForm, List.mem_map] at hrow
  obtain ⟨p, -, rfl⟩ := hrow
  cases p.1 <;> cases p.2 <;> simp [hvw]

lemma evalQuad_crossQuadForm (r : Bool) {v w x : List Bool}
    (hv : v.length = x.length) (hw : w.length = x.length) :
    evalQuad (crossQuadForm r v w) x =
      2 * boolToZMod4 ((r ^^ XORSAT.Dense.dot v x) && XORSAT.Dense.dot w x) := by
  simp only [evalQuad, crossQuadForm, z4ToZMod4, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  induction v generalizing w x with
  | nil =>
    cases x with
    | nil => simp [evalQuadBody, XORSAT.Dense.dot, boolToZMod4]
    | cons _ _ => simp at hv
  | cons u vs ih =>
    cases w with
    | nil => cases x <;> simp at hv hw
    | cons z ws =>
      cases x with
      | nil => simp at hv
      | cons b ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hv hw
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, evalQuadBody,
          List.headD_cons, List.tail_cons, List.map_map, List.length_cons]
        have htail_quad :
            (List.map (List.tail ∘ fun p : Bool × Bool ↦
              (if p.1 then z :: ws else List.replicate (ws.length + 1) false).zipWith Bool.xor
                (if p.2 then u :: vs else List.replicate (vs.length + 1) false)) (vs.zip ws)) =
            List.map (fun p : Bool × Bool ↦
              (if p.1 then ws else List.replicate ws.length false).zipWith Bool.xor
                (if p.2 then vs else List.replicate vs.length false)) (vs.zip ws) := by
          refine List.map_congr_left fun p _ ↦ ?_
          simp only [Function.comp_apply, zipWith_tail]
          cases p.1 <;> cases p.2 <;> simp
        rw [htail_quad, ih hv hw]
        have hdot0 :
            XORSAT.Dense.dot
              ((if u then z :: ws else List.replicate (ws.length + 1) false).zipWith Bool.xor
                (if z then u :: vs else List.replicate (vs.length + 1) false)).tail ys =
            ((u && XORSAT.Dense.dot ws ys) ^^ (z && XORSAT.Dense.dot vs ys)) := by
          rw [zipWith_tail]
          have hlen :
              (if u then z :: ws else List.replicate (ws.length + 1) false).tail.length =
              (if z then u :: vs else List.replicate (vs.length + 1) false).tail.length := by
            cases u <;> cases z <;> simp [hv, hw]
          rw [dot_xor_eq hlen]
          cases u <;> cases z <;> simp [dot_replicate_false]
        rw [hdot0, z4TwoOfBool_spec]
        change (if b then 2 * boolToZMod4 ((r ^^ u) && z) +
            2 * boolToZMod4 ((u && XORSAT.Dense.dot ws ys) ^^ (z && XORSAT.Dense.dot vs ys))
            else 0) +
          2 * boolToZMod4 ((r ^^ XORSAT.Dense.dot vs ys) && XORSAT.Dense.dot ws ys) =
          2 * boolToZMod4
            ((r ^^ ((u && b) ^^ XORSAT.Dense.dot vs ys)) && ((z && b) ^^ XORSAT.Dense.dot ws ys))
        set t := XORSAT.Dense.dot vs ys
        set s := XORSAT.Dense.dot ws ys
        cases r <;> cases u <;> cases z <;> cases b <;> cases t <;> cases s <;> decide

/-! ### Part 3: One-variable-at-a-time Gauss sum elimination -/

/-- State of the quadratic Gauss sum elimination algorithm:
`(acc, (F, q))` representing `acc * ∑_{x : Holds F x} i^{evalQuad q x}`. -/
abbrev QGSState := GaussInt × (XORSAT.Dense.System × QuadForm)

/-- Encoding of `QGSState`. -/
abbrev encQGSState : QGSState ↪ List Bool :=
  encPair encGaussInt (encPair XORSAT.Dense.encSystem encQuadForm)

/-- One elimination step removing the leading variable `x_0`. -/
def qgsStep (st : QGSState) : QGSState :=
  let acc := st.1
  let F := st.2.1
  let q := st.2.2
  let a0 := q.2.1.headD (false, false)
  let b0 := (q.2.2.headD []).tail
  let qTail : QuadForm := (q.1, (q.2.1.tail, q.2.2.tail.map List.tail))
  match F.find? fun e ↦ e.coeffs.headD false with
  | some p =>
    let F' := F.map (XORSAT.Dense.clear p)
    let q' := quadAdd (quadAdd qTail (affineQuadForm a0 p.rhs p.coeffs.tail))
      (crossQuadForm p.rhs p.coeffs.tail b0)
    (acc, (F', q'))
  | none =>
    let F' := F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩
    if !a0.1 then
      (giMul acc (2, 0), (⟨b0, a0.2⟩ :: F', qTail))
    else
      let acc' := giMul acc (giOnePlusPowI a0)
      let q' := quadAdd qTail (affineQuadForm (z4Neg a0) false b0)
      (acc', (F', q'))

/-- Evaluate the quadratic Gauss sum on `n` variables with linear constraints `F` and mod-4
quadratic form `q`. -/
def qgsEval (n : ℕ) (F : XORSAT.Dense.System) (q : QuadForm) : GaussInt :=
  let res := qgsStep^[n] ((1, 0), (F, q))
  if res.2.1.all fun e ↦ !e.rhs then giMul res.1 (giPowI res.2.2.1) else (0, 0)

/-- Decidable Boolean check for `XORSAT.Dense.Holds F x`. -/
@[expose] def holdsBool (F : XORSAT.Dense.System) (x : List Bool) : Bool :=
  F.all fun e ↦ XORSAT.Dense.dot e.coeffs x == e.rhs

lemma holdsBool_eq_true_iff (F : XORSAT.Dense.System) (x : List Bool) :
    holdsBool F x = true ↔ XORSAT.Dense.Holds F x := by
  simp [holdsBool, XORSAT.Dense.Holds]

/-- The complex value represented by a `QGSState` on `n` remaining variables. -/
noncomputable def qgsSum (n : ℕ) (st : QGSState) : ℂ :=
  giToComplex st.1 *
    ∑ x : Fin n → Bool,
      if holdsBool st.2.1 (List.ofFn x) then
        Complex.I ^ (evalQuad st.2.2 (List.ofFn x)).val
      else 0

private lemma qgsStep_width {n : ℕ} {st : QGSState}
    (hF : XORSAT.Dense.Width (n + 1) st.2.1) (hq : QuadFormWidth (n + 1) st.2.2) :
    XORSAT.Dense.Width n (qgsStep st).2.1 ∧ QuadFormWidth n (qgsStep st).2.2 := by
  have hqTail : QuadFormWidth n (st.2.2.1, (st.2.2.2.1.tail, st.2.2.2.2.tail.map List.tail)) := by
    refine ⟨by simp [hq.1], by simp [hq.2.1], fun r hr ↦ ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have := hq.2.2 r' (List.mem_of_mem_tail hr')
    simp [this]
  have hb0_len : (st.2.2.2.2.headD []).tail.length = n := by
    cases h : st.2.2.2.2 with
    | nil => have := hq.2.1; simp [h] at this
    | cons r rs =>
      have hr := hq.2.2 r (by simp [h])
      simp [hr]
  unfold qgsStep
  dsimp only
  cases hfind : st.2.1.find? (fun e ↦ e.coeffs.headD false) with
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hfind
    have hp_len : p.coeffs.tail.length = n := by simp [hF p hpmem]
    have hF' : XORSAT.Dense.Width n (st.2.1.map (XORSAT.Dense.clear p)) := by
      have hs : XORSAT.Dense.step st.2.1 = st.2.1.map (XORSAT.Dense.clear p) := by
        simp only [XORSAT.Dense.step, hfind, Option.getD_some]
      rw [← hs]
      exact XORSAT.Dense.width_step hF
    refine ⟨hF', quadAdd_width (quadAdd_width hqTail ?_) ?_⟩
    · exact hp_len ▸ affineQuadForm_width (st.2.2.2.1.headD (false, false)) p.rhs p.coeffs.tail
    · exact hp_len ▸ crossQuadForm_width p.rhs (hp_len.trans hb0_len.symm)
  | none =>
    have hF' : XORSAT.Dense.Width n (st.2.1.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      simp [hF r hr]
    split_ifs
    · refine ⟨fun e he ↦ ?_, hqTail⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact hb0_len
      · exact hF' e he'
    · refine ⟨hF', quadAdd_width hqTail ?_⟩
      exact hb0_len ▸ affineQuadForm_width (z4Neg (st.2.2.2.1.headD (false, false))) false
        (st.2.2.2.2.headD []).tail

private lemma evalQuad_cons (q : QuadForm) (b : Bool) (y : List Bool) :
    evalQuad q (b :: y) =
      evalQuad (q.1, (q.2.1.tail, q.2.2.tail.map List.tail)) y +
        (if b then z4ToZMod4 (q.2.1.headD (false, false)) +
          2 * boolToZMod4 (XORSAT.Dense.dot (q.2.2.headD []).tail y) else 0) := by
  simp only [evalQuad, evalQuadBody]; ring

private lemma sum_fin_succ_bool {n : ℕ} (f : List Bool → ℂ) :
    ∑ x : Fin (n + 1) → Bool, f (List.ofFn x) =
      ∑ y : Fin n → Bool, (f (false :: List.ofFn y) + f (true :: List.ofFn y)) := by
  have heq := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
    (fun p : Bool × (Fin n → Bool) ↦ f (List.ofFn (Fin.cons p.1 p.2)))
    (fun x : Fin (n + 1) → Bool ↦ f (List.ofFn x)) (fun _ ↦ rfl)
  rw [← heq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Fintype.sum_bool, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma dot_cons_bool (e : XORSAT.Dense.Row) (b : Bool) (y : List Bool) :
    XORSAT.Dense.dot e.coeffs (b :: y) =
      ((e.coeffs.headD false && b) ^^ XORSAT.Dense.dot e.coeffs.tail y) := by
  cases e.coeffs <;> rfl

private lemma qgsSum_step {n : ℕ} {st : QGSState}
    (hF : XORSAT.Dense.Width (n + 1) st.2.1) (hq : QuadFormWidth (n + 1) st.2.2) :
    qgsSum n (qgsStep st) = qgsSum (n + 1) st := by
  set acc := st.1
  set F := st.2.1
  set q := st.2.2
  set a0 := q.2.1.headD (false, false)
  set b0 := (q.2.2.headD []).tail
  set qTail : QuadForm := (q.1, (q.2.1.tail, q.2.2.tail.map List.tail))
  have hqTail : QuadFormWidth n qTail := by
    refine ⟨by simp [qTail, hq.1], by simp [qTail, hq.2.1], fun r hr ↦ ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have := hq.2.2 r' (List.mem_of_mem_tail hr'); simp [this]
  have hb0_len : b0.length = n := by
    cases h : q.2.2 with
    | nil => have := hq.2.1; simp [h] at this
    | cons r rs => have hr := hq.2.2 r (by simp [h]); simp [b0, h, hr]
  unfold qgsStep
  dsimp only
  cases hfind : F.find? (fun e ↦ e.coeffs.headD false) with
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hfind
    have hp_head : p.coeffs.headD false = true :=
      List.find?_some (p := fun r : XORSAT.Dense.Row ↦ r.coeffs.headD false) hfind
    have hp_len : p.coeffs.tail.length = n := by simp [hF p hpmem]
    simp only [qgsSum]
    rw [sum_fin_succ_bool (fun xs ↦ if holdsBool F xs then Complex.I ^ (evalQuad q xs).val else 0)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    set ys := List.ofFn y
    have hys_len : ys.length = n := by simp [ys]
    set bstar : Bool := p.rhs ^^ XORSAT.Dense.dot p.coeffs.tail ys
    have hp_iff : ∀ b : Bool, XORSAT.Dense.dot p.coeffs (b :: ys) = p.rhs ↔ b = bstar := by
      intro b
      rw [dot_cons_bool, hp_head, Bool.true_and]
      dsimp only [bstar]
      cases b <;> cases p.rhs <;> cases XORSAT.Dense.dot p.coeffs.tail ys <;> decide
    have hholds_iff : ∀ b : Bool,
        XORSAT.Dense.Holds F (b :: ys) ↔
          b = bstar ∧ XORSAT.Dense.Holds (F.map (XORSAT.Dense.clear p)) ys := by
      intro b
      constructor
      · intro h
        have hb : b = bstar := (hp_iff b).mp (h p hpmem)
        refine ⟨hb, fun e he ↦ ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact (XORSAT.Dense.clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm) b ys
          hp_head (h p hpmem)).mpr (h r hr)
      · rintro ⟨rfl, h⟩ r hr
        have hpa : XORSAT.Dense.dot p.coeffs (bstar :: ys) = p.rhs := (hp_iff bstar).mpr rfl
        exact (XORSAT.Dense.clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm) bstar ys
          hp_head hpa).mp (h _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have hq'_eq :
        evalQuad (quadAdd (quadAdd qTail (affineQuadForm a0 p.rhs p.coeffs.tail))
          (crossQuadForm p.rhs p.coeffs.tail b0)) ys =
        evalQuad q (bstar :: ys) := by
      have haff_w := affineQuadForm_width a0 p.rhs p.coeffs.tail
      rw [hp_len] at haff_w
      have hcr_w := crossQuadForm_width p.rhs (hp_len.trans hb0_len.symm)
      rw [hp_len] at hcr_w
      rw [evalQuad_quadAdd (quadAdd_width hqTail haff_w) hcr_w hys_len,
        evalQuad_quadAdd hqTail haff_w hys_len,
        evalQuad_affineQuadForm a0 p.rhs p.coeffs.tail ys (hp_len.trans hys_len.symm),
        evalQuad_crossQuadForm p.rhs (hp_len.trans hys_len.symm) (hb0_len.trans hys_len.symm),
        evalQuad_cons]
      change evalQuad qTail ys + z4ToZMod4 a0 * boolToZMod4 bstar +
          2 * boolToZMod4 (bstar && XORSAT.Dense.dot b0 ys) =
        evalQuad qTail ys + (if bstar then z4ToZMod4 a0 +
          2 * boolToZMod4 (XORSAT.Dense.dot b0 ys) else 0)
      cases bstar <;> simp [boolToZMod4]; ring
    have hbool_iff : ∀ b : Bool,
        (holdsBool F (b :: ys) = true) ↔
          (b = bstar ∧ holdsBool (F.map (XORSAT.Dense.clear p)) ys = true) := fun b ↦ by
      rw [holdsBool_eq_true_iff, holdsBool_eq_true_iff]; exact hholds_iff b
    change (if holdsBool (F.map (XORSAT.Dense.clear p)) ys = true then
        Complex.I ^ (evalQuad (quadAdd (quadAdd qTail (affineQuadForm a0 p.rhs p.coeffs.tail))
          (crossQuadForm p.rhs p.coeffs.tail b0)) ys).val else 0) =
      (if holdsBool F (false :: ys) = true then
        Complex.I ^ (evalQuad q (false :: ys)).val else 0) +
      (if holdsBool F (true :: ys) = true then
        Complex.I ^ (evalQuad q (true :: ys)).val else 0)
    rw [hq'_eq]
    by_cases hH : holdsBool (F.map (XORSAT.Dense.clear p)) ys = true
    · rw [ite_eq_left hH]
      cases hb : bstar
      · have hf : holdsBool F (false :: ys) = true := (hbool_iff false).mpr ⟨hb.symm, hH⟩
        have ht : ¬holdsBool F (true :: ys) = true := fun h ↦ by
          have := ((hbool_iff true).mp h).1; simp [hb] at this
        rw [ite_eq_left hf, ite_eq_right ht, add_zero]
      · have hf : ¬holdsBool F (false :: ys) = true := fun h ↦ by
          have := ((hbool_iff false).mp h).1; simp [hb] at this
        have ht : holdsBool F (true :: ys) = true := (hbool_iff true).mpr ⟨hb.symm, hH⟩
        rw [ite_eq_right hf, ite_eq_left ht, zero_add]
    · have hf : ¬holdsBool F (false :: ys) = true := fun h ↦ hH ((hbool_iff false).mp h).2
      have ht : ¬holdsBool F (true :: ys) = true := fun h ↦ hH ((hbool_iff true).mp h).2
      rw [ite_eq_right hH, ite_eq_right hf, ite_eq_right ht, add_zero]
  | none =>
    have hz : ∀ r ∈ F, r.coeffs.headD false = false := fun r hr ↦
      Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)
    have hholds_none : ∀ (b : Bool) (ys : List Bool),
        XORSAT.Dense.Holds F (b :: ys) ↔
          XORSAT.Dense.Holds (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys := by
      intro b ys
      constructor
      · intro h e he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        have hh := h r hr
        rw [dot_cons_bool, hz r hr, Bool.false_and, Bool.false_xor] at hh
        exact hh
      · intro h r hr
        rw [dot_cons_bool, hz r hr, Bool.false_and, Bool.false_xor]
        exact h ⟨r.coeffs.tail, r.rhs⟩ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hbool_none : ∀ (b : Bool) (ys : List Bool),
        holdsBool F (b :: ys) = true ↔
          holdsBool (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true := fun b ys ↦ by
      rw [holdsBool_eq_true_iff, holdsBool_eq_true_iff]; exact hholds_none b ys
    split_ifs with ha0_even
    · simp only [qgsSum, giToComplex_giMul, mul_assoc]
      rw [sum_fin_succ_bool
        (fun xs ↦ if holdsBool F xs then Complex.I ^ (evalQuad q xs).val else 0)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      set ys := List.ofFn y
      have hF_cons :
          holdsBool (⟨b0, a0.2⟩ :: F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true ↔
            XORSAT.Dense.dot b0 ys = a0.2 ∧
              holdsBool (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true := by
        rw [holdsBool_eq_true_iff, holdsBool_eq_true_iff]; simp [XORSAT.Dense.Holds]
      change giToComplex (2, 0) *
          (if holdsBool (⟨b0, a0.2⟩ :: F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true then
            Complex.I ^ (evalQuad qTail ys).val else 0) =
        (if holdsBool F (false :: ys) = true then
          Complex.I ^ (evalQuad q (false :: ys)).val else 0) +
        (if holdsBool F (true :: ys) = true then
          Complex.I ^ (evalQuad q (true :: ys)).val else 0)
      by_cases hH : holdsBool (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true
      · rw [ite_eq_left ((hbool_none false ys).mpr hH), ite_eq_left ((hbool_none true ys).mpr hH),
          evalQuad_cons q false ys, evalQuad_cons q true ys]
        have hcons_eq :
            (if holdsBool (⟨b0, a0.2⟩ :: F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true then
              Complex.I ^ (evalQuad qTail ys).val else 0) =
            (if XORSAT.Dense.dot b0 ys = a0.2 then Complex.I ^ (evalQuad qTail ys).val else 0) := by
          by_cases hd : XORSAT.Dense.dot b0 ys = a0.2
          · rw [ite_eq_left (hF_cons.mpr ⟨hd, hH⟩), ite_eq_left hd]
          · rw [ite_eq_right (fun h ↦ hd (hF_cons.mp h).1), ite_eq_right hd]
        rw [hcons_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, complex_I_pow_zmod4_add, giToComplex,
          Int.cast_ofNat, Int.cast_zero, zero_mul]
        have ha0_1 : a0.1 = false := by
          change (!a0.1) = true at ha0_even
          simpa using ha0_even
        have hsum_even :
            Complex.I ^ (evalQuad qTail ys).val +
              Complex.I ^ (evalQuad qTail ys).val *
                Complex.I ^ (z4ToZMod4 a0 + 2 * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val =
            (2 : ℂ) * (if XORSAT.Dense.dot b0 ys = a0.2 then
              Complex.I ^ (evalQuad qTail ys).val else 0) := by
          rcases a0 with ⟨a1, a2⟩
          simp only at ha0_1 ⊢
          subst ha0_1
          cases a2 <;> cases XORSAT.Dense.dot b0 ys <;>
            simp [z4ToZMod4, boolToZMod4, show (2 : ZMod 4).val = 2 by decide,
              show (2 + 2 : ZMod 4).val = 0 by decide, Complex.I_sq] <;> ring
        rw [← complex_I_pow_zmod4_add]
        simpa only [qTail, a0, b0, q] using hsum_even.symm
      · rw [ite_eq_right (fun h ↦ hH (hF_cons.mp h).2),
          ite_eq_right (fun h ↦ hH ((hbool_none false ys).mp h)),
          ite_eq_right (fun h ↦ hH ((hbool_none true ys).mp h)), mul_zero, add_zero]
    · simp only [qgsSum, giToComplex_giMul, mul_assoc]
      rw [sum_fin_succ_bool
        (fun xs ↦ if holdsBool F xs then Complex.I ^ (evalQuad q xs).val else 0)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      set ys := List.ofFn y
      have hys_len : ys.length = n := by simp [ys]
      change giToComplex (giOnePlusPowI a0) *
          (if holdsBool (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true then
            Complex.I ^ (evalQuad (quadAdd qTail (affineQuadForm (z4Neg a0) false b0)) ys).val
          else 0) =
        (if holdsBool F (false :: ys) = true then
          Complex.I ^ (evalQuad q (false :: ys)).val else 0) +
        (if holdsBool F (true :: ys) = true then
          Complex.I ^ (evalQuad q (true :: ys)).val else 0)
      by_cases hH : holdsBool (F.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩) ys = true
      · rw [ite_eq_left hH, ite_eq_left ((hbool_none false ys).mpr hH),
          ite_eq_left ((hbool_none true ys).mpr hH),
          evalQuad_cons q false ys, evalQuad_cons q true ys]
        have haff_w := affineQuadForm_width (z4Neg a0) false b0
        rw [hb0_len] at haff_w
        rw [evalQuad_quadAdd hqTail haff_w hys_len,
          evalQuad_affineQuadForm (z4Neg a0) false b0 ys (hb0_len.trans hys_len.symm),
          Bool.false_xor, z4Neg_spec, giToComplex_giOnePlusPowI]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [complex_I_pow_zmod4_add (evalQuad qTail ys),
          complex_I_pow_zmod4_add (evalQuad qTail ys)]
        have ha0_1 : a0.1 = true := by
          change ¬(!a0.1) = true at ha0_even
          simpa using ha0_even
        have hodd_id :
            (1 + Complex.I ^ (z4ToZMod4 a0).val) *
              Complex.I ^ (-(z4ToZMod4 a0) * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val =
            1 + Complex.I ^ (z4ToZMod4 a0 + 2 * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val := by
          rcases a0 with ⟨a1, a2⟩
          simp only at ha0_1 ⊢
          subst ha0_1
          have hI3 : Complex.I ^ 3 = -Complex.I := by
            rw [pow_succ, Complex.I_sq]; ring
          cases a2 <;> cases XORSAT.Dense.dot b0 ys <;>
            simp only [z4ToZMod4, boolToZMod4, ↓reduceIte, Bool.false_eq_true, add_zero,
              mul_zero, mul_one, pow_zero, pow_one,
              show (0 : ZMod 4).val = 0 by decide,
              show (1 : ZMod 4).val = 1 by decide,
              show ((1 : ZMod 4) + 2).val = 3 by decide,
              show (-(1 : ZMod 4)).val = 3 by decide,
              show (-((1 : ZMod 4) + 2)).val = 1 by decide,
              show ((1 : ZMod 4) + 2 + 2).val = 1 by decide,
              hI3] <;>
            (ring_nf; simp only [Complex.I_sq]; ring)
        calc (1 + Complex.I ^ (z4ToZMod4 a0).val) *
              (Complex.I ^ (evalQuad qTail ys).val *
                Complex.I ^ (-(z4ToZMod4 a0) * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val)
            = Complex.I ^ (evalQuad qTail ys).val *
                ((1 + Complex.I ^ (z4ToZMod4 a0).val) *
                  Complex.I ^ (-(z4ToZMod4 a0) * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val) := by
              ring
          _ = Complex.I ^ (evalQuad qTail ys).val *
                (1 + Complex.I ^ (z4ToZMod4 a0 +
                  2 * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val) := by rw [hodd_id]
          _ = Complex.I ^ (evalQuad qTail ys).val +
                Complex.I ^ (evalQuad qTail ys).val *
                  Complex.I ^ (z4ToZMod4 a0 +
                    2 * boolToZMod4 (XORSAT.Dense.dot b0 ys)).val := by ring
      · rw [ite_eq_right hH, ite_eq_right (fun h ↦ hH ((hbool_none false ys).mp h)),
          ite_eq_right (fun h ↦ hH ((hbool_none true ys).mp h)), mul_zero, add_zero]

private lemma qgsStep_iterate_inv (n : ℕ) (st : QGSState)
    (hF : XORSAT.Dense.Width n st.2.1) (hq : QuadFormWidth n st.2.2) :
    XORSAT.Dense.Width 0 (qgsStep^[n] st).2.1 ∧ QuadFormWidth 0 (qgsStep^[n] st).2.2 ∧
      qgsSum 0 (qgsStep^[n] st) = qgsSum n st := by
  induction n generalizing st with
  | zero => exact ⟨hF, hq, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hF1, hq1⟩ := qgsStep_width hF hq
    obtain ⟨hF0, hq0, hsum⟩ := ih (qgsStep st) hF1 hq1
    exact ⟨hF0, hq0, hsum.trans (qgsSum_step hF hq)⟩

/-- **Exactness of `qgsEval`**: for any `F` and `q` of width `n`, `qgsEval n F q` equals the
complex quadratic Gauss sum over all binary solutions of `F`. -/
theorem giToComplex_qgsEval {n : ℕ} {F : XORSAT.Dense.System} {q : QuadForm}
    (hF : XORSAT.Dense.Width n F) (hq : QuadFormWidth n q) :
    giToComplex (qgsEval n F q) =
      ∑ x : Fin n → Bool,
        if holdsBool F (List.ofFn x) then
          Complex.I ^ (evalQuad q (List.ofFn x)).val
        else 0 := by
  obtain ⟨hF0, -, hsum⟩ := qgsStep_iterate_inv n ((1, 0), (F, q)) hF hq
  have h1 : qgsSum n ((1, 0), (F, q)) =
      ∑ x : Fin n → Bool,
        if holdsBool F (List.ofFn x) then
          Complex.I ^ (evalQuad q (List.ofFn x)).val
        else 0 := by
    simp [qgsSum, giToComplex]
  rw [← h1, ← hsum]
  set res := qgsStep^[n] ((1, 0), (F, q))
  have hholds0 : holdsBool res.2.1 [] = true ↔ res.2.1.all (fun e ↦ !e.rhs) = true := by
    rw [holdsBool_eq_true_iff]
    simp only [XORSAT.Dense.Holds, List.all_eq_true, Bool.not_eq_true']
    refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
    · have := h e he; rw [List.eq_nil_of_length_eq_zero (hF0 e he)] at this; exact this.symm
    · rw [List.eq_nil_of_length_eq_zero (hF0 e he), h e he]; rfl
  simp only [qgsEval, qgsSum, Fintype.sum_unique, List.ofFn_zero, evalQuad, evalQuadBody,
    add_zero, hholds0]
  split_ifs with hall
  · rw [giToComplex_giMul, giToComplex_giPowI]
  · simp [giToComplex]

/-! ### Part 4: Polynomial-time computability of `qgsEval` -/

section PolyTimeQGS

lemma zeroQuadForm_lengths (m : ℕ) :
    (zeroQuadForm m).2.1.length ≤ m ∧ (zeroQuadForm m).2.2.length ≤ m ∧
      ∀ r ∈ (zeroQuadForm m).2.2, r.length ≤ m := by
  simp [zeroQuadForm]

lemma quadAdd_lengths {m : ℕ} {a b : QuadForm}
    (ha : a.2.1.length ≤ m ∧ a.2.2.length ≤ m ∧ ∀ r ∈ a.2.2, r.length ≤ m) :
    (quadAdd a b).2.1.length ≤ m ∧ (quadAdd a b).2.2.length ≤ m ∧
      ∀ r ∈ (quadAdd a b).2.2, r.length ≤ m := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨by simp [quadAdd]; omega, by simp [quadAdd]; omega, fun r hr ↦ ?_⟩
  simp only [quadAdd, List.mem_iff_getElem] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  rw [List.getElem_zipWith]
  simp only [List.length_zipWith] at hi
  have hacc_i := h3 _ (List.getElem_mem (by omega : i < a.2.2.length))
  simp only [List.length_zipWith]; omega

lemma length_encQuadForm_le {m : ℕ} {q : QuadForm}
    (h1 : q.2.1.length ≤ m) (h2 : q.2.2.length ≤ m) (h3 : ∀ r ∈ q.2.2, r.length ≤ m) :
    (encQuadForm q).length ≤ 10 + 18 * m + m * (2 * m + 1) := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b ↦ by cases b <;> decide
  have hz4 : ∀ a : ZMod4Bit, (encZ4 a).length = 4 :=
    fun ⟨a1, a2⟩ ↦ by cases a1 <;> cases a2 <;> decide
  have hlin : (encList encZ4 q.2.1).length ≤ m * 9 := by
    have h : ∀ l : List ZMod4Bit, (encList encZ4 l).length ≤ l.length * 9 := fun l ↦ by
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [length_encList, List.map_cons, List.sum_cons, List.length_cons, hz4 a]
        rw [length_encList] at ih; omega
    exact (h q.2.1).trans (Nat.mul_le_mul_right 9 h1)
  have hquad : (encList encBits q.2.2).length ≤ m * (2 * m + 1) := by
    have h : ∀ l : List (List Bool), (∀ r ∈ l, r.length ≤ m) →
        (encList encBits l).length ≤ l.length * (2 * m + 1) := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons r rs ih =>
        rw [length_encList, List.map_cons, List.sum_cons, List.length_cons,
          Nat.add_mul, Nat.one_mul]
        have hr := hl r List.mem_cons_self
        have hrs := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        rw [length_encList] at hrs; change 2 * r.length + 1 + _ ≤ _; omega
    exact (h q.2.2 h3).trans (Nat.mul_le_mul_right _ h2)
  have h1' := hb q.1.1; have h2' := hb q.1.2
  simp only [encQuadForm, length_encPair]; omega

theorem computableInPolyTime_z4Add :
    ComputableInPolyTime (fun p : ZMod4Bit × ZMod4Bit ↦ z4Add p.1 p.2)
      (encPair encZ4 encZ4) encZ4 := by unfold z4Add; fun_prop

private lemma computableInPolyTime_z4Neg :
    ComputableInPolyTime z4Neg encZ4 encZ4 := by unfold z4Neg; fun_prop

theorem computableInPolyTime_z4Mul :
    ComputableInPolyTime (fun p : ZMod4Bit × ZMod4Bit ↦ z4Mul p.1 p.2)
      (encPair encZ4 encZ4) encZ4 := by unfold z4Mul; fun_prop

theorem computableInPolyTime_z4OfBool :
    ComputableInPolyTime z4OfBool encBool encZ4 := by unfold z4OfBool; fun_prop

theorem computableInPolyTime_z4TwoOfBool :
    ComputableInPolyTime z4TwoOfBool encBool encZ4 := by unfold z4TwoOfBool; fun_prop

private lemma computableInPolyTime_giMul :
    ComputableInPolyTime (fun p : GaussInt × GaussInt ↦ giMul p.1 p.2)
      (encPair encGaussInt encGaussInt) encGaussInt := by unfold giMul; fun_prop

private lemma computableInPolyTime_giPowI :
    ComputableInPolyTime giPowI encZ4 encGaussInt := by
  have h : ComputableInPolyTime (fun a : ZMod4Bit ↦
      if a.1 then (if a.2 then (0, -1) else (0, 1)) else (if a.2 then (-1, 0) else (1, 0)))
      encZ4 encGaussInt := by
    refine (fst encBool encBool).ite'
      ((snd encBool encBool).ite' (const (0, -1)) (const (0, 1)))
      ((snd encBool encBool).ite' (const (-1, 0)) (const (1, 0)))
  refine h.of_enc_eq fun a ↦ congrArg encGaussInt ?_
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private lemma computableInPolyTime_giOnePlusPowI :
    ComputableInPolyTime giOnePlusPowI encZ4 encGaussInt := by
  unfold giOnePlusPowI
  exact (intBin_add' (const 1) computableInPolyTime_giPowI.fst').prod
    computableInPolyTime_giPowI.snd'

attribute [local fun_prop] computableInPolyTime_z4Add computableInPolyTime_z4Neg
  computableInPolyTime_z4Mul computableInPolyTime_z4OfBool computableInPolyTime_z4TwoOfBool
  computableInPolyTime_giMul computableInPolyTime_giPowI computableInPolyTime_giOnePlusPowI

private lemma list_zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β) :
    l₁.zipWith f l₂ = (l₁.zip l₂).map fun p ↦ f p.1 p.2 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp [ih]

theorem computableInPolyTime_zeroQuadForm :
    ComputableInPolyTime zeroQuadForm encUnary encQuadForm := by
  have hlin : ComputableInPolyTime (fun m : ℕ ↦ List.replicate m ((false, false) : ZMod4Bit))
      encUnary (encList encZ4) :=
    (mapWithInput range (const (encOut := encZ4) (false, false)) : ComputableInPolyTime
      (fun m : ℕ ↦ (List.range m).map fun _ ↦ (false, false)) encUnary (encList encZ4)).of_enc_eq
      fun m ↦ congrArg (encList encZ4) (by simp)
  have hquad : ComputableInPolyTime (fun m : ℕ ↦ List.replicate m (List.replicate m false))
      encUnary (encList encBits) :=
    (mapWithInput range ((bitsReplicate false).comp (fst encUnary encUnary)) :
      ComputableInPolyTime (fun m : ℕ ↦ (List.range m).map fun _ ↦ List.replicate m false)
        encUnary (encList encBits)).of_enc_eq fun m ↦ congrArg (encList encBits) (by simp)
  exact ((const (encOut := encZ4) (false, false)).prod (hlin.prod hquad)).of_enc_eq fun m ↦
    congrArg encQuadForm (by unfold zeroQuadForm; rfl)

theorem computableInPolyTime_quadAdd :
    ComputableInPolyTime (fun p : QuadForm × QuadForm ↦ quadAdd p.1 p.2)
      (encPair encQuadForm encQuadForm) encQuadForm := by
  have hlin : ComputableInPolyTime (fun p : QuadForm × QuadForm ↦
      p.1.2.1.zipWith z4Add p.2.2.1) (encPair encQuadForm encQuadForm) (encList encZ4) := by
    have hzip : ComputableInPolyTime (fun p : QuadForm × QuadForm ↦
        (p.1.2.1.zip p.2.2.1).map fun q ↦ z4Add q.1 q.2)
        (encPair encQuadForm encQuadForm) (encList encZ4) := by
      apply mapWithInput (by fun_prop); fun_prop
    exact hzip.of_enc_eq fun p ↦ congrArg _ (list_zipWith_eq_map_zip _ _ _)
  have hquad : ComputableInPolyTime (fun p : QuadForm × QuadForm ↦
      p.1.2.2.zipWith (List.zipWith Bool.xor) p.2.2.2)
      (encPair encQuadForm encQuadForm) (encList encBits) := by
    have hzip : ComputableInPolyTime (fun p : QuadForm × QuadForm ↦
        (p.1.2.2.zip p.2.2.2).map fun q ↦ q.1.zipWith Bool.xor q.2)
        (encPair encQuadForm encQuadForm) (encList encBits) := by
      apply mapWithInput (by fun_prop); fun_prop
    exact hzip.of_enc_eq fun p ↦ congrArg _ (list_zipWith_eq_map_zip _ _ _)
  unfold quadAdd
  exact (computableInPolyTime_z4Add.comp (((fst _ _).fst').prod ((snd _ _).fst'))).prod
    (hlin.prod hquad)

theorem computableInPolyTime_affineQuadForm :
    ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦
      affineQuadForm p.1.1 p.1.2 p.2)
      (encPair (encPair encZ4 encBool) encBits) encQuadForm := by
  let encIn := encPair (encPair encZ4 encBool) encBits
  have hk : ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦ p.1.1) encIn encZ4 :=
    (fst _ _).fst'
  have hr : ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦ p.1.2) encIn encBool :=
    (fst _ _).snd'
  have hv : ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦ p.2) encIn encBits :=
    snd _ _
  have hc := computableInPolyTime_z4Mul.comp (hk.prod (computableInPolyTime_z4OfBool.comp hr))
  have hlin : ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦
      p.2.map fun u ↦ if u then z4Mul p.1.1 (if p.1.2 then (true, true) else (true, false))
        else (false, false)) encIn (encList encZ4) := by
    apply mapWithInput (bitsToList.comp hv)
    fun_prop
  have hquad : ComputableInPolyTime (fun p : (ZMod4Bit × Bool) × List Bool ↦
      p.2.map fun u ↦ if p.1.1.1 && u then p.2 else List.replicate p.2.length false)
      encIn (encList encBits) := by
    apply mapWithInput (bitsToList.comp hv)
    have hrep : ComputableInPolyTime (fun q : ((ZMod4Bit × Bool) × List Bool) × Bool ↦
        List.replicate q.1.2.length false) (encPair encIn encBool) encBits :=
      (bitsReplicate false).comp ((encoding_length encBits).comp (hv.comp (fst _ _)))
    have hcond : ComputableInPolyTime (fun q : ((ZMod4Bit × Bool) × List Bool) × Bool ↦
        q.1.1.1.1 && q.2) (encPair encIn encBool) encBool := by fun_prop
    exact hcond.ite' (hv.comp (fst _ _)) hrep
  unfold affineQuadForm
  exact hc.prod (hlin.prod hquad)

theorem computableInPolyTime_crossQuadForm :
    ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦
      crossQuadForm p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encBits encBits)) encQuadForm := by
  let encIn := encPair encBool (encPair encBits encBits)
  have hr : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦ p.1) encIn encBool :=
    fst _ _
  have hv : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦ p.2.1) encIn encBits :=
    (snd _ _).fst'
  have hw : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦ p.2.2) encIn encBits :=
    (snd _ _).snd'
  have hzip : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦
      p.2.1.zip p.2.2) encIn (encList (encPair encBool encBool)) :=
    (zip encBool encBool).comp ((bitsToList.comp hv).prod (bitsToList.comp hw))
  have hlin : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦
      p.2.1.zipWith (fun u z ↦ z4TwoOfBool ((p.1 ^^ u) && z)) p.2.2) encIn (encList encZ4) := by
    have h : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦
        (p.2.1.zip p.2.2).map fun q ↦ z4TwoOfBool ((p.1 ^^ q.1) && q.2))
        encIn (encList encZ4) := by
      apply mapWithInput hzip; fun_prop
    exact h.of_enc_eq fun p ↦ congrArg _ (list_zipWith_eq_map_zip _ _ _)
  have hquad : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) ↦
      (p.2.1.zip p.2.2).map fun q ↦
        (if q.1 then p.2.2 else List.replicate p.2.2.length false).zipWith Bool.xor
          (if q.2 then p.2.1 else List.replicate p.2.1.length false)) encIn (encList encBits) := by
    apply mapWithInput hzip
    have hp := fst encIn (encPair encBool encBool)
    have hq := snd encIn (encPair encBool encBool)
    have hzW := (bitsReplicate false).comp ((encoding_length encBits).comp (hw.comp hp))
    have hzV := (bitsReplicate false).comp ((encoding_length encBits).comp (hv.comp hp))
    exact bitsZipWithInput Bool.xor (hq.fst'.ite' (hw.comp hp) hzW) (hq.snd'.ite' (hv.comp hp) hzV)
  unfold crossQuadForm
  exact (const (encOut := encZ4) (false, false)).prod (hlin.prod hquad)

private lemma computableInPolyTime_qgsStep :
    ComputableInPolyTime qgsStep encQGSState encQGSState := by
  have hacc : ComputableInPolyTime (fun st : QGSState ↦ st.1) encQGSState encGaussInt := fst _ _
  have hF : ComputableInPolyTime (fun st : QGSState ↦ st.2.1)
      encQGSState XORSAT.Dense.encSystem := (snd _ _).fst'
  have hq : ComputableInPolyTime (fun st : QGSState ↦ st.2.2) encQGSState encQuadForm :=
    (snd _ _).snd'
  have ha0 : ComputableInPolyTime (fun st : QGSState ↦ st.2.2.2.1.headD (false, false))
      encQGSState encZ4 := (by fun_prop : ComputableInPolyTime
        (fun l : List ZMod4Bit ↦ l.headD (false, false)) (encList encZ4) encZ4).comp hq.snd'.fst'
  have hb0 : ComputableInPolyTime (fun st : QGSState ↦ (st.2.2.2.2.headD []).tail)
      encQGSState encBits := (by fun_prop : ComputableInPolyTime
        (fun l : List (List Bool) ↦ (l.headD []).tail) (encList encBits) encBits).comp hq.snd'.snd'
  have hqTailQuad : ComputableInPolyTime (fun st : QGSState ↦ st.2.2.2.2.tail.map List.tail)
      encQGSState (encList encBits) := by
    apply mapWithInput ((listTail encBits).comp hq.snd'.snd')
    exact bitsTail.comp (snd _ _)
  have hqTail : ComputableInPolyTime (fun st : QGSState ↦
      ((st.2.2.1, (st.2.2.2.1.tail, st.2.2.2.2.tail.map List.tail)) : QuadForm))
      encQGSState encQuadForm :=
    hq.fst'.prod (((listTail encZ4).comp hq.snd'.fst').prod hqTailQuad)
  have hrowHead : ComputableInPolyTime (fun e : XORSAT.Dense.Row ↦ e.coeffs.headD false)
      XORSAT.Dense.encRow encBool := by fun_prop
  have hfind : ComputableInPolyTime (fun st : QGSState ↦
      st.2.1.find? fun e ↦ e.coeffs.headD false)
      encQGSState (encOption XORSAT.Dense.encRow) :=
    findWithInput hF (hrowHead.comp (snd _ _))
  have hsome : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦
      let F' := r.1.2.1.map (XORSAT.Dense.clear r.2)
      let qT : QuadForm := (r.1.2.2.1, (r.1.2.2.2.1.tail, r.1.2.2.2.2.tail.map List.tail))
      let a0 := r.1.2.2.2.1.headD (false, false)
      let b0 := (r.1.2.2.2.2.headD []).tail
      let q' := quadAdd (quadAdd qT (affineQuadForm a0 r.2.rhs r.2.coeffs.tail))
        (crossQuadForm r.2.rhs r.2.coeffs.tail b0)
      ((r.1.1, (F', q')) : QGSState))
      (encPair encQGSState XORSAT.Dense.encRow) encQGSState := by
    have hst : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦ r.1)
        (encPair encQGSState XORSAT.Dense.encRow) encQGSState := fst _ _
    have hp : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦ r.2)
        (encPair encQGSState XORSAT.Dense.encRow) XORSAT.Dense.encRow := snd _ _
    have hclear : ComputableInPolyTime (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row ↦
        XORSAT.Dense.clear q.1 q.2)
        (encPair XORSAT.Dense.encRow XORSAT.Dense.encRow) XORSAT.Dense.encRow := by
      unfold XORSAT.Dense.clear; fun_prop
    have hF' : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦
        r.1.2.1.map (XORSAT.Dense.clear r.2))
        (encPair encQGSState XORSAT.Dense.encRow) XORSAT.Dense.encSystem :=
      mapWithInput (hF.comp hst) (hclear.comp ((hp.comp (fst _ _)).prod (snd _ _)))
    have hrhs : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦ r.2.rhs)
        (encPair encQGSState XORSAT.Dense.encRow) encBool :=
      (by fun_prop : ComputableInPolyTime XORSAT.Dense.Row.rhs XORSAT.Dense.encRow encBool).comp hp
    have hctail : ComputableInPolyTime (fun r : QGSState × XORSAT.Dense.Row ↦ r.2.coeffs.tail)
        (encPair encQGSState XORSAT.Dense.encRow) encBits :=
      (by fun_prop : ComputableInPolyTime (fun e : XORSAT.Dense.Row ↦ e.coeffs.tail)
        XORSAT.Dense.encRow encBits).comp hp
    have haff := computableInPolyTime_affineQuadForm.comp (((ha0.comp hst).prod hrhs).prod hctail)
    have hcr := computableInPolyTime_crossQuadForm.comp (hrhs.prod (hctail.prod (hb0.comp hst)))
    have hq' := computableInPolyTime_quadAdd.comp
      ((computableInPolyTime_quadAdd.comp ((hqTail.comp hst).prod haff)).prod hcr)
    exact (hacc.comp hst).prod (hF'.prod hq')
  have hnone : ComputableInPolyTime (fun st : QGSState ↦
      let a0 := st.2.2.2.1.headD (false, false)
      let b0 := (st.2.2.2.2.headD []).tail
      let qT : QuadForm := (st.2.2.1, (st.2.2.2.1.tail, st.2.2.2.2.tail.map List.tail))
      let F' := st.2.1.map fun e ↦ ⟨e.coeffs.tail, e.rhs⟩
      if !a0.1 then (giMul st.1 (2, 0), (⟨b0, a0.2⟩ :: F', qT))
      else (giMul st.1 (giOnePlusPowI a0),
        (F', quadAdd qT (affineQuadForm (z4Neg a0) false b0))))
      encQGSState encQGSState := by
    have hdropRow : ComputableInPolyTime (fun e : XORSAT.Dense.Row ↦
        (⟨e.coeffs.tail, e.rhs⟩ : XORSAT.Dense.Row))
        XORSAT.Dense.encRow XORSAT.Dense.encRow := by fun_prop
    have hF' : ComputableInPolyTime (fun st : QGSState ↦
        st.2.1.map fun e ↦ (⟨e.coeffs.tail, e.rhs⟩ : XORSAT.Dense.Row))
        encQGSState XORSAT.Dense.encSystem :=
      mapWithInput hF (hdropRow.comp (snd _ _))
    have hmkRow : ComputableInPolyTime (fun p : List Bool × Bool ↦
        (⟨p.1, p.2⟩ : XORSAT.Dense.Row)) (encPair encBits encBool) XORSAT.Dense.encRow := by
      fun_prop
    have hrow0 : ComputableInPolyTime (fun st : QGSState ↦
        (⟨(st.2.2.2.2.headD []).tail, (st.2.2.2.1.headD (false, false)).2⟩ : XORSAT.Dense.Row))
        encQGSState XORSAT.Dense.encRow := hmkRow.comp (hb0.prod ha0.snd')
    have heven := (computableInPolyTime_giMul.comp (hacc.prod (const (2, 0)))).prod
      (((ComputableInPolyTime.cons XORSAT.Dense.encRow).comp (hrow0.prod hF')).prod hqTail)
    have haff := computableInPolyTime_affineQuadForm.comp
      (((computableInPolyTime_z4Neg.comp ha0).prod (const (encOut := encBool) false)).prod hb0)
    have hodd := (computableInPolyTime_giMul.comp
        (hacc.prod (computableInPolyTime_giOnePlusPowI.comp ha0))).prod
      (hF'.prod (computableInPolyTime_quadAdd.comp (hqTail.prod haff)))
    have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
    exact (hnot.comp ha0.fst').ite' heven hodd
  have hfull := optionElimWithInput
    (body := fun (st : QGSState) (p : XORSAT.Dense.Row) ↦
      let F' := st.2.1.map (XORSAT.Dense.clear p)
      let qT : QuadForm := (st.2.2.1, (st.2.2.2.1.tail, st.2.2.2.2.tail.map List.tail))
      let a0 := st.2.2.2.1.headD (false, false)
      let b0 := (st.2.2.2.2.headD []).tail
      let q' := quadAdd (quadAdd qT (affineQuadForm a0 p.rhs p.coeffs.tail))
        (crossQuadForm p.rhs p.coeffs.tail b0)
      ((st.1, (F', q')) : QGSState))
    hfind hnone hsome
  refine hfull.of_enc_eq fun st ↦ congrArg encQGSState ?_
  unfold qgsStep
  dsimp only
  cases st.2.1.find? (fun e ↦ e.coeffs.headD false) <;> rfl

private lemma length_encIntBin_le_of_pow2 {z : ℤ} {k : ℕ} (hz : |z| ≤ ((2 ^ k : ℕ) : ℤ)) :
    (encIntBin z).length ≤ k + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ k := by grind
  have h2 : z.natAbs.size ≤ k + 1 :=
    Nat.size_le.mpr (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private lemma qgsStep_acc_bound {st : QGSState} {B : ℤ} (hB : 0 ≤ B)
    (h1 : |st.1.1| ≤ B) (h2 : |st.1.2| ≤ B) :
    |(qgsStep st).1.1| ≤ 2 * B ∧ |(qgsStep st).1.2| ≤ 2 * B := by
  unfold qgsStep
  dsimp only
  cases st.2.1.find? (fun e ↦ e.coeffs.headD false) with
  | some _ => exact ⟨by linarith, by linarith⟩
  | none =>
    split_ifs
    · simp only [giMul, mul_zero, sub_zero, zero_add]
      constructor
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith
    · set a0 := st.2.2.2.1.headD (false, false)
      rcases a0 with ⟨a1, a2⟩
      cases a1 <;> cases a2 <;> simp only [giOnePlusPowI, giPowI, giMul] <;>
        exact ⟨by grind, by grind⟩

private lemma qgsStep_len_F_le (st : QGSState) :
    (qgsStep st).2.1.length ≤ st.2.1.length + 1 := by
  unfold qgsStep; dsimp only
  cases st.2.1.find? (fun e ↦ e.coeffs.headD false) with
  | some _ => simp
  | none => split_ifs <;> simp

private lemma qgsStep_width_le {m : ℕ} {st : QGSState}
    (hF : ∀ e ∈ st.2.1, e.coeffs.length ≤ m)
    (hlin : st.2.2.2.1.length ≤ m)
    (hquad : st.2.2.2.2.length ≤ m ∧ ∀ r ∈ st.2.2.2.2, r.length ≤ m) :
    (∀ e ∈ (qgsStep st).2.1, e.coeffs.length ≤ m) ∧
      (qgsStep st).2.2.2.1.length ≤ m ∧
      (qgsStep st).2.2.2.2.length ≤ m ∧ ∀ r ∈ (qgsStep st).2.2.2.2, r.length ≤ m := by
  have hb0 : (st.2.2.2.2.headD []).tail.length ≤ m := by
    cases h : st.2.2.2.2 with
    | nil => simp
    | cons r rs =>
      have hr := hquad.2 r (by simp [h]); simp only [List.headD_cons, List.length_tail]; omega
  have hqT_l : st.2.2.2.1.tail.length ≤ m := by simp only [List.length_tail]; omega
  have hqT_q : (st.2.2.2.2.tail.map List.tail).length ≤ m := by
    simp only [List.length_map, List.length_tail]; omega
  have hqT_r : ∀ r ∈ st.2.2.2.2.tail.map List.tail, r.length ≤ m := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have := hquad.2 r' (List.mem_of_mem_tail hr')
    simp only [List.length_tail]; omega
  have hqAdd_le : ∀ {q₁ q₂ : QuadForm},
      q₁.2.1.length ≤ m → q₁.2.2.length ≤ m → (∀ r ∈ q₁.2.2, r.length ≤ m) →
      (quadAdd q₁ q₂).2.1.length ≤ m ∧ (quadAdd q₁ q₂).2.2.length ≤ m ∧
        ∀ r ∈ (quadAdd q₁ q₂).2.2, r.length ≤ m := by
    intro q₁ q₂ hl₁ hq₁ hr₁
    refine ⟨by simp [quadAdd]; omega, by simp [quadAdd]; omega, fun r hr ↦ ?_⟩
    simp only [quadAdd, List.mem_iff_getElem] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    rw [List.getElem_zipWith]
    have hi₁ : i < q₁.2.2.length := by simp at hi; omega
    have hri := hr₁ _ (List.getElem_mem hi₁)
    simp only [List.length_zipWith]; omega
  unfold qgsStep; dsimp only
  cases hfind : st.2.1.find? (fun e ↦ e.coeffs.headD false) with
  | some p =>
    refine ⟨fun e he ↦ ?_, hqAdd_le (hqAdd_le hqT_l hqT_q hqT_r).1
      (hqAdd_le hqT_l hqT_q hqT_r).2.1 (hqAdd_le hqT_l hqT_q hqT_r).2.2⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (XORSAT.Dense.length_clear_le p r).trans (hF r hr)
  | none =>
    have hF' : ∀ e ∈ st.2.1.map (fun e ↦ (⟨e.coeffs.tail, e.rhs⟩ : XORSAT.Dense.Row)),
        e.coeffs.length ≤ m := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      have := hF r hr; simp only [List.length_tail]; omega
    split_ifs
    · refine ⟨fun e he ↦ ?_, hqT_l, hqT_q, hqT_r⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact hb0
      · exact hF' e he'
    · exact ⟨hF', hqAdd_le hqT_l hqT_q hqT_r⟩

private lemma length_encQGSState_le {st : QGSState} {k m Fmax : ℕ}
    (hacc1 : |st.1.1| ≤ ((2 ^ k : ℕ) : ℤ)) (hacc2 : |st.1.2| ≤ ((2 ^ k : ℕ) : ℤ))
    (hFlen : st.2.1.length ≤ Fmax)
    (hF : ∀ e ∈ st.2.1, e.coeffs.length ≤ m)
    (hlin : st.2.2.2.1.length ≤ m)
    (hquad : st.2.2.2.2.length ≤ m ∧ ∀ r ∈ st.2.2.2.2, r.length ≤ m) :
    (encQGSState st).length ≤
      26 + 6 * k + 2 * (Fmax * (4 * m + 5)) + 18 * m + m * (2 * m + 1) := by
  have hgi : (encGaussInt st.1).length ≤ 3 * k + 7 := by
    have h1 := length_encIntBin_le_of_pow2 hacc1
    have h2 := length_encIntBin_le_of_pow2 hacc2
    simp only [encGaussInt, length_encPair]; omega
  have hF_enc : (XORSAT.Dense.encSystem st.2.1).length ≤ Fmax * (4 * m + 5) := by
    have hrow : ∀ e ∈ st.2.1, (XORSAT.Dense.encRow e).length ≤ 2 * m + 2 := fun e he ↦ by
      have hlen := hF e he
      have hb : (encBool e.rhs).length = 1 := by cases e.rhs <;> rfl
      rw [XORSAT.Dense.encRow_apply, length_encPair, hb]
      change 2 * e.coeffs.length + 1 + 1 ≤ 2 * m + 2
      omega
    have h1 := length_encList_le XORSAT.Dense.encRow st.2.1 hrow
    have h2 : st.2.1.length * (2 * (2 * m + 2) + 1) ≤ Fmax * (4 * m + 5) := by
      have : 2 * (2 * m + 2) + 1 = 4 * m + 5 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hFlen
    exact h1.trans h2
  have hz4 : ∀ a : ZMod4Bit, (encZ4 a).length = 4 := fun ⟨a1, a2⟩ ↦ by
    cases a1 <;> cases a2 <;> rfl
  have hlin_enc : (encList encZ4 st.2.2.2.1).length ≤ 9 * m := by
    have h1 := length_encList_le encZ4 st.2.2.2.1 (b := 4) (fun a _ ↦ (hz4 a).le)
    have : st.2.2.2.1.length * (2 * 4 + 1) ≤ 9 * m := by omega
    exact h1.trans this
  have hquad_enc : (encList encBits st.2.2.2.2).length ≤ m * (2 * m + 1) := by
    have h1 := length_encList_le encBits st.2.2.2.2 (b := m) hquad.2
    exact h1.trans (Nat.mul_le_mul_right _ hquad.1)
  have hq_enc : (encQuadForm st.2.2).length ≤ 10 + 18 * m + m * (2 * m + 1) := by
    have hlenQ : (encQuadForm st.2.2).length =
        2 * (encZ4 st.2.2.1).length + 1 +
          (2 * (encList encZ4 st.2.2.2.1).length + 1 + (encList encBits st.2.2.2.2).length) := by
      simp only [encQuadForm, length_encPair]
    rw [hlenQ, hz4]; omega
  have hlenS : (encQGSState st).length =
      2 * (encGaussInt st.1).length + 1 +
        (2 * (XORSAT.Dense.encSystem st.2.1).length + 1 + (encQuadForm st.2.2).length) := by
    simp only [encQGSState, length_encPair]
  rw [hlenS]
  omega

private lemma length_enc_le_encList_of_mem {α : Type*} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  have hmem : 2 * (enc x).length + 1 ∈ l.map fun a ↦ 2 * (enc a).length + 1 :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

private abbrev encQGSIn : ℕ × (XORSAT.Dense.System × QuadForm) ↪ List Bool :=
  encPair encUnary (encPair XORSAT.Dense.encSystem encQuadForm)

private lemma qgs_init_bounds (p : ℕ × (XORSAT.Dense.System × QuadForm)) :
    let L := (encQGSIn p).length
    p.1 ≤ L ∧ p.2.1.length ≤ L ∧ (∀ e ∈ p.2.1, e.coeffs.length ≤ L) ∧
      p.2.2.2.1.length ≤ L ∧ p.2.2.2.2.length ≤ L ∧ ∀ r ∈ p.2.2.2.2, r.length ≤ L := by
  have hL : (encQGSIn p).length =
      2 * p.1 + 1 + (2 * (encList XORSAT.Dense.encRow p.2.1).length + 1 +
        (2 * (encZ4 p.2.2.1).length + 1 +
          (2 * (encList encZ4 p.2.2.2.1).length + 1 + (encList encBits p.2.2.2.2).length))) := by
    simp only [encQGSIn, XORSAT.Dense.encSystem, encQuadForm, length_encPair, encUnary_apply,
      List.length_replicate]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have := length_le_length_encList XORSAT.Dense.encRow p.2.1; omega
  · intro e he
    have h1 := length_enc_le_encList_of_mem XORSAT.Dense.encRow he
    have h2 : e.coeffs.length ≤ (XORSAT.Dense.encRow e).length := by
      rw [XORSAT.Dense.encRow_apply, length_encPair]
      change e.coeffs.length ≤ 2 * e.coeffs.length + 1 + (encBool e.rhs).length
      omega
    omega
  · have := length_le_length_encList encZ4 p.2.2.2.1; omega
  · have := length_le_length_encList encBits p.2.2.2.2; omega
  · intro r hr
    have h1 := length_enc_le_encList_of_mem encBits hr
    change r.length ≤ _ at h1
    omega

private lemma computableInPolyTime_qgsIter :
    ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦
      qgsStep^[p.1] ((1, 0), (p.2.1, p.2.2))) encQGSIn encQGSState := by
  have hn : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦ p.1)
      encQGSIn encUnary := fst _ _
  have hF : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦ p.2.1)
      encQGSIn XORSAT.Dense.encSystem := (snd _ _).fst'
  have hq : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦ p.2.2)
      encQGSIn encQuadForm := (snd _ _).snd'
  have hinit : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦
      (((1, 0), (p.2.1, p.2.2)) : QGSState)) encQGSIn encQGSState :=
    (const (encOut := encGaussInt) (1, 0)).prod (hF.prod hq)
  have hlen : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦
      (encQGSIn p).length) encQGSIn encUnary := encoding_length encQGSIn
  have hsize : ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦
      let L := (encQGSIn p).length
      26 + 6 * L + 2 * ((L + L) * (4 * L + 5)) + 18 * L + L * (2 * L + 1)) encQGSIn encUnary := by
    have h2L := unary_add' hlen hlen
    have h4L5 := unary_add' (unary_mul' (const 4) hlen) (const 5)
    have h2L1 := unary_add' (unary_mul' (const 2) hlen) (const 1)
    exact unary_add' (unary_add' (unary_add' (unary_add' (const 26) (unary_mul' (const 6) hlen))
      (unary_mul' (const 2) (unary_mul' h2L h4L5))) (unary_mul' (const 18) hlen))
      (unary_mul' hlen h2L1)
  have hstep' : ComputableInPolyTime (fun p : Bool × QGSState ↦ qgsStep p.2)
      (encPair encBool encQGSState) encQGSState :=
    computableInPolyTime_qgsStep.comp (snd encBool encQGSState)
  exact (iterateWith_spec (par := fun _ : ℕ × (XORSAT.Dense.System × QuadForm) ↦ false)
    (step := fun (_ : Bool) (st : QGSState) ↦ qgsStep st)
    (const (encOut := encBool) false) hn hinit hstep'
    (fun p k st ↦
      let L := (encQGSIn p).length
      |st.1.1| ≤ ((2 ^ k : ℕ) : ℤ) ∧ |st.1.2| ≤ ((2 ^ k : ℕ) : ℤ) ∧
      st.2.1.length ≤ L + k ∧
      (∀ e ∈ st.2.1, e.coeffs.length ≤ L) ∧
      st.2.2.2.1.length ≤ L ∧
      st.2.2.2.2.length ≤ L ∧ ∀ r ∈ st.2.2.2.2, r.length ≤ L)
    (fun p ↦ by
      obtain ⟨-, hF_le, hFe_le, hlin_le, hq_le, hqr_le⟩ := qgs_init_bounds p
      exact ⟨by norm_num, by norm_num, by omega, hFe_le, hlin_le, hq_le, hqr_le⟩)
    (fun p k st _ hinv ↦ by
      obtain ⟨ha1, ha2, hFl, hFe, hlin, hql, hqr⟩ := hinv
      obtain ⟨hb1, hb2⟩ := qgsStep_acc_bound (by positivity) ha1 ha2
      have h2k : (2 : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      obtain ⟨hFe', hlin', hql', hqr'⟩ := qgsStep_width_le hFe hlin ⟨hql, hqr⟩
      exact ⟨by linarith, by linarith, (qgsStep_len_F_le st).trans (by omega),
        hFe', hlin', hql', hqr'⟩)
    (size := fun p ↦
      let L := (encQGSIn p).length
      26 + 6 * L + 2 * ((L + L) * (4 * L + 5)) + 18 * L + L * (2 * L + 1))
    hsize.polyBounded
    (fun p k st hk hinv ↦ by
      obtain ⟨ha1, ha2, hFl, hFe, hlin, hql, hqr⟩ := hinv
      have hn_le := (qgs_init_bounds p).1
      have hkL : k ≤ (encQGSIn p).length := hk.trans hn_le
      have h1 := length_encQGSState_le (k := k) (m := (encQGSIn p).length)
        (Fmax := (encQGSIn p).length + (encQGSIn p).length) ha1 ha2 (hFl.trans (by omega))
        hFe hlin ⟨hql, hqr⟩
      have h2 : 6 * k ≤ 6 * (encQGSIn p).length := Nat.mul_le_mul_left 6 hkL
      linarith only [h1, h2])).1

private lemma computableInPolyTime_allNotRhs :
    ComputableInPolyTime (fun F : XORSAT.Dense.System ↦ F.all fun e ↦ !e.rhs)
      XORSAT.Dense.encSystem encBool := by
  have hnotRhs : ComputableInPolyTime (fun e : XORSAT.Dense.Row ↦ !e.rhs)
      XORSAT.Dense.encRow encBool := by fun_prop
  exact allWith (hnotRhs.comp (snd encBool XORSAT.Dense.encRow))
    (const (encOut := encBool) false) id'

private lemma computableInPolyTime_qgsPost_aux :
    ComputableInPolyTime (fun p : Bool × GaussInt ↦ if p.1 then p.2 else (0, 0))
      (encPair encBool encGaussInt) encGaussInt :=
  (fst encBool encGaussInt).ite' (snd encBool encGaussInt) (const (encOut := encGaussInt) (0, 0))

private lemma computableInPolyTime_qgsPost_cond :
    ComputableInPolyTime (fun st : QGSState ↦ st.2.1.all fun e ↦ !e.rhs)
      encQGSState encBool :=
  computableInPolyTime_allNotRhs.comp
    ((fst XORSAT.Dense.encSystem encQuadForm).comp
      (snd encGaussInt (encPair XORSAT.Dense.encSystem encQuadForm)))

private lemma computableInPolyTime_qgsPost_mul :
    ComputableInPolyTime (fun st : QGSState ↦ giMul st.1 (giPowI st.2.2.1))
      encQGSState encGaussInt := by
  have hacc : ComputableInPolyTime (fun st : QGSState ↦ st.1) encQGSState encGaussInt :=
    fst encGaussInt (encPair XORSAT.Dense.encSystem encQuadForm)
  have hc : ComputableInPolyTime (fun st : QGSState ↦ st.2.2.1) encQGSState encZ4 :=
    (fst encZ4 (encPair (encList encZ4) (encList encBits))).comp
      ((snd XORSAT.Dense.encSystem encQuadForm).comp
        (snd encGaussInt (encPair XORSAT.Dense.encSystem encQuadForm)))
  have h := computableInPolyTime_giMul.comp (hacc.prod (computableInPolyTime_giPowI.comp hc))
  exact h.of_enc_eq fun st ↦ congrArg encGaussInt rfl

private def qgsPost (st : QGSState) : GaussInt :=
  if st.2.1.all fun e ↦ !e.rhs then giMul st.1 (giPowI st.2.2.1) else (0, 0)

private lemma computableInPolyTime_qgsPost :
    ComputableInPolyTime qgsPost encQGSState encGaussInt :=
  (computableInPolyTime_qgsPost_aux.comp
    (computableInPolyTime_qgsPost_cond.prod computableInPolyTime_qgsPost_mul)).of_enc_eq fun st ↦
    congrArg encGaussInt (by unfold qgsPost; rfl)

/-- **Polynomial-time computability of `qgsEval`**: evaluating a quadratic Gauss sum over an
`F_2` affine system runs in polynomial time on plain multi-tape Turing machines. -/
theorem computableInPolyTime_qgsEval :
    ComputableInPolyTime (fun p : ℕ × (XORSAT.Dense.System × QuadForm) ↦
      qgsEval p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair XORSAT.Dense.encSystem encQuadForm)) encGaussInt := by
  refine (computableInPolyTime_qgsPost.comp computableInPolyTime_qgsIter).of_enc_eq fun p ↦ ?_
  exact congrArg encGaussInt (by unfold qgsEval qgsPost; rfl)

end PolyTimeQGS

end CslibFrontier.Algorithms.LinearAlgebra
