/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PPADS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RSAAttacks
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Involution completeness for `PPA` and modular square-root reductions to `PPA` and `PPP`

This module builds on the syntactic total NP search hierarchy (`TFNP`, `PLS`, `PPP`, `PPAD`,
`PPADS`, `PPA`), polynomial-time search reductions (`SearchReducible`), and circuit completeness
theorems (`LocalOpt`, `Pigeon`, `EndOfLine`, `Leaf`) of `Cslib.Complexity` to establish:

1. **The involution (`Lonely`) principle and `PPA`-completeness.** On a hypercube `{0, 1} ^ n`
   of positive dimension (`1 ≤ n`), an involution with `0 ^ n` as a fixed point must have a
   second fixed point (or a witness violating involution). Doubling the hypercube with a
   fixed-point-free bit-flip matching reduces `lonelyRel` to `leafRel`; conversely, pairing
   incident darts of degree-`2` vertices and conjugating by a transposition reduces `leafRel` to
   `lonelyRel`. Hence `PPA` is characterized by uniform polynomial-time involution families
   (`mem_PPA_iff_lonely`), and the canonical circuit involution problem `Lonely` is `PPA`-complete
   (`Lonely_searchComplete`).
2. **Modular square congruences and integer factoring.** Any nontrivial square congruence
   `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]` yields a proper factor `Nat.gcd (x + y) N` of
   `N` in polynomial time (`factorFromSqCongruence_proper`, `factorFromSqCongruence_zmod`,
   `factorFromSqrtOne_zmod`). Conversely, every odd composite integer has a nontrivial square
   congruence (`exists_nontrivial_sqCongruence_of_odd_composite`), giving an unconditional
   polynomial-time search reduction from nontrivial integer factoring to nontrivial square
   congruences (`NontrivialFactorRel_searchReducible_SqCongruenceRel`).
3. **Modular square roots of `-1` and factoring in `PPA`.** For any modulus `N ≡ 1 [MOD 4]`
   (`1 < N`), the half-space `{1, …, (N - 1) / 2}` has even cardinality and carries the
   polynomial-time involution `x ↦ halfRep N (modInv x N)` fixing `1` (and fixing non-units).
   Every other fixed point yields either a proper factor of `N` (directly via `gcd` or via a
   nontrivial square root of `1`) or a square root of `-1` modulo `N`. Thus `SqrtNegOneOrFactor`
   belongs to `PPA` (`SqrtNegOneOrFactor_mem_PPA`), proves the existence of a square root of `-1`
   modulo every prime `p ≡ 1 [MOD 4]` (`SqrtNegOneOrFactor_sqrtNegOne_of_prime`), and guarantees
   a proper factor for every modulus `N ≡ 1 [MOD 4]` divisible by a prime `q ≡ 3 [MOD 4]`, in
   particular every Blum modulus `N = p * q` (`SqrtNegOneOrFactor_factor_of_blum`).
4. **Modular exponentiation collisions, dyadic order halving, and factoring in `PPP`.** Mapping
   `u ∈ {0, 1} ^ N.bits.length` to `g ^ (binaryValue u) % N` places the total problem of finding
   either a proper factor of `N` or a positive multiple `e < 2 ^ N.bits.length` of the
   multiplicative order of `g` modulo `N` in `PPP` (`OrderMultipleOrFactor_mem_PPP`). Stripping
   factors of `2` from `e` and repeatedly squaring in polynomial time (`orderHalving`) reduces
   `FactorOrOrderWitness` to `OrderMultipleOrFactor`, placing it in `PPP`
   (`FactorOrOrderWitness_mem_PPP`). Whenever `N = p * q` is a Blum modulus (`p ≡ q ≡ 3 [MOD 4]`)
   and `jacobiSym g N = -1`, neither odd-order nor `-1`-power witnesses can exist, so every
   solution of `FactorOrOrderWitness (N, g)` is a prime factor `p` or `q`
   (`FactorOrOrderWitness_factor_of_blum_jacobi`).

## Main definitions

* `Cslib.Complexity.flipHead`, `Cslib.Complexity.isLonelyPartner`, `Cslib.Complexity.lonelyRel`,
  `Cslib.Complexity.encLonely`, `Cslib.Complexity.Lonely`: the involution (`Lonely`) principle
  and its canonical circuit-presented total search problem.
* `Cslib.Complexity.factorFromSqCongruence`, `Cslib.Complexity.NontrivialFactorRel`,
  `Cslib.Complexity.SqCongruenceRel`: factoring from nontrivial modular square congruences.
* `Cslib.Complexity.halfRep`, `Cslib.Complexity.sqrtNegOneInvVal`,
  `Cslib.Complexity.SqrtNegOneOrFactor`: the half-space modular-inverse involution and its total
  `PPA` search relation.
* `Cslib.Complexity.encNatPair`, `Cslib.Complexity.encOrderWitness`,
  `Cslib.Complexity.OrderMultipleOrFactor`, `Cslib.Complexity.oddPart`,
  `Cslib.Complexity.orderHalving`, `Cslib.Complexity.FactorOrOrderWitness`: modular
  exponentiation collisions, dyadic order halving, and their total `PPP` search relations.

## Main results

* `Cslib.Complexity.lonelyRel_mem_PPA`, `Cslib.Complexity.mem_PPA_iff_lonely`,
  `Cslib.Complexity.Lonely_searchComplete`: equivalence of `Leaf` and `Lonely` and `PPA`
  completeness of `Lonely`.
* `Cslib.Complexity.factorFromSqCongruence_proper`, `Cslib.Complexity.factorFromSqCongruence_zmod`,
  `Cslib.Complexity.factorFromSqrtOne_zmod`, `Cslib.Complexity.factorFromSqCongruence_semiprime`,
  `Cslib.Complexity.exists_nontrivial_sqCongruence_of_odd_composite`,
  `Cslib.Complexity.NontrivialFactorRel_searchReducible_SqCongruenceRel`.
* `Cslib.Complexity.SqrtNegOneOrFactor_mem_PPA`,
  `Cslib.Complexity.SqrtNegOneOrFactor_sqrtNegOne_of_prime`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_blum`.
* `Cslib.Complexity.OrderMultipleOrFactor_mem_PPP`,
  `Cslib.Complexity.FactorOrOrderWitness_mem_PPP`,
  `Cslib.Complexity.FactorOrOrderWitness_factor_of_blum_jacobi`.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### Shared polynomial-time helpers -/

private theorem cond_pt {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {c : α → Bool} {yes no : α → β}
    (hc : ComputableInPolyTime c encA encBool)
    (hyes : ComputableInPolyTime yes encA encB)
    (hno : ComputableInPolyTime no encA encB) :
    ComputableInPolyTime (fun a => if c a then yes a else no a) encA encB :=
  hc.ite hyes hno

private theorem computableInPolyTime_enc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => enc a) enc encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_binaryWord {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {val : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun a => binaryWord (w a) (val a)) encIn encBits := by
  have hbits : ComputableInPolyTime (fun a => (val a).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hval
  have hpad : ComputableInPolyTime (fun a => w a - (val a).bits.length) encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hw.prod (ComputableInPolyTime.length_bits.comp hbits))
  simpa only [binaryWord, Function.comp_def] using
    ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hpad)
      (ComputableInPolyTime.bitsReverse.comp hbits)

private theorem computableInPolyTime_bitsLen {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => (f a).bits.length) encIn encUnary := by
  have hbits : ComputableInPolyTime (fun a => (f a).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hf
  exact ComputableInPolyTime.length_bits.comp hbits

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  simpa [zeroVertex, binaryValue] using binaryValue_replicate_false_append k []

/-! ### : The Involution (`Lonely`) principle and `PPA`-completeness -/

section Lonely

variable {α : Type}

/-- Flip the leading bit of a nonempty bit string, fixing `[]`. -/
def flipHead : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: t

@[simp]
theorem length_flipHead (u : List Bool) : (flipHead u).length = u.length := by
  cases u <;> rfl

@[simp]
theorem flipHead_flipHead (u : List Bool) : flipHead (flipHead u) = u := by
  cases u with
  | nil => rfl
  | cons b t => simp [flipHead]

theorem flipHead_ne_self {u : List Bool} (hu : u ≠ []) : flipHead u ≠ u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons b t =>
    intro h
    have hb : (!b) = b := (List.cons.inj h).1
    cases b <;> cases hb

theorem flipHead_eq_ite (u : List Bool) :
    flipHead u = if u.isEmpty then [] else (!u.headD false) :: u.tail := by
  cases u <;> rfl

@[fun_prop]
theorem computableInPolyTime_flipHead {encIn : α ↪ List Bool} {u : α → List Bool}
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun a => flipHead (u a)) encIn encBits := by
  simp_rw [flipHead_eq_ite]
  exact cond_pt (by fun_prop) (.const []) (by fun_prop)

/-- Whether `u` is paired by `I (a, ·)` with a distinct involutive partner `I (a, u)`. -/
def isLonelyPartner (I : α × List Bool → List Bool) (a : α) (u : List Bool) : Bool :=
  decide (I (a, u) ≠ u ∧ I (a, I (a, u)) = u)

@[fun_prop]
theorem computableInPolyTime_isLonelyPartner {enc : α ↪ List Bool}
    {I : α × List Bool → List Bool}
    (hI : ComputableInPolyTime I (encPair enc encBits) encBits) :
    ComputableInPolyTime (fun x : α × List Bool => isLonelyPartner I x.1 x.2)
      (encPair enc encBits) encBool := by
  unfold isLonelyPartner
  have hfst := fst enc encBits
  have hsnd := snd enc encBits
  have hII : ComputableInPolyTime (fun x : α × List Bool => I (x.1, I x))
      (encPair enc encBits) encBits := hI.comp (hfst.prod hI)
  have hne : ComputableInPolyTime (fun x : α × List Bool => decide (I x ≠ x.2))
      (encPair enc encBits) encBool :=
    (ComputableInPolyTime.bool_not.comp (decide_eq' hI hsnd)).of_enc_eq fun x => by
      by_cases h : I x = x.2 <;> simp [h]
  have heq : ComputableInPolyTime (fun x : α × List Bool => decide (I (x.1, I x) = x.2))
      (encPair enc encBits) encBool := decide_eq' hII hsnd
  exact (bool_and' hne heq).of_enc_eq fun x => by
    by_cases h1 : I x = x.2 <;> by_cases h2 : I (x.1, I x) = x.2 <;> simp [h1, h2]

/-- The involution (`Lonely`) search relation on `{0, 1} ^ (n a)`: a vertex `u` of length `n a`
is a solution if either `u = 0 ^ (n a)` has a distinct involutive partner or `u ≠ 0 ^ (n a)` is a
fixed point (or fails involution). -/
def lonelyRel (n : α → ℕ) (I : α × List Bool → List Bool) (a : α) (u : List Bool) : Prop :=
  u.length = n a ∧ (isLonelyPartner I a u == decide (u = zeroVertex (n a))) = true

/-- First neighbor map on `{0, 1} ^ (n a + 1)` reducing `lonelyRel` to `leafRel`:
the `false`-layer runs `I`, and the `true`-layer runs the fixed-point-free matching `flipHead`. -/
def lonelyToLeafN₁ (I : α × List Bool → List Bool) (p : α × List Bool) : List Bool :=
  if !p.2.headD false then
    false :: I (p.1, p.2.tail)
  else
    true :: flipHead p.2.tail

/-- Second neighbor map on `{0, 1} ^ (n a + 1)` reducing `lonelyRel` to `leafRel`:
pairs `false :: u` with `true :: u` for every `u`. -/
def lonelyToLeafN₂ (p : α × List Bool) : List Bool :=
  (!p.2.headD false) :: p.2.tail

theorem length_lonelyToLeafN₁ {n : α → ℕ} {I : α × List Bool → List Bool} {a : α} {w : List Bool}
    (hI : ∀ u, u.length = n a → (I (a, u)).length = n a) (hw : w.length = n a + 1) :
    (lonelyToLeafN₁ I (a, w)).length = n a + 1 := by
  have htail : w.tail.length = n a := by simp [hw]
  unfold lonelyToLeafN₁
  split_ifs <;> simp [htail, hI _ htail]

theorem length_lonelyToLeafN₂ {n : α → ℕ} {a : α} {w : List Bool} (hw : w.length = n a + 1) :
    (lonelyToLeafN₂ (a, w)).length = n a + 1 := by
  have htail : w.tail.length = n a := by simp [hw]
  simp [lonelyToLeafN₂, htail]

/-- Any `leafRel` solution of the doubled involution graph `(lonelyToLeafN₁ I, lonelyToLeafN₂)`
has its tail solving `lonelyRel n I`. -/
theorem lonelyRel_tail_of_leafRel {n : α → ℕ} {I : α × List Bool → List Bool} {a : α}
    {w : List Bool} (hn : 1 ≤ n a)
    (h : leafRel (fun a => n a + 1) (lonelyToLeafN₁ I) lonelyToLeafN₂ a w) :
    lonelyRel n I a w.tail := by
  obtain ⟨hwlen, hleaf⟩ := h
  rcases w with _ | ⟨b, u⟩
  · simp at hwlen
  have hulen : u.length = n a := by simpa using hwlen
  have hN₂_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
      (lonelyToLeafN₂ (a, b :: u)) = true := by
    simp only [lonelyToLeafN₂, List.headD_cons, List.tail_cons, undirectedEdge, decide_eq_true_eq]
    refine ⟨?_, Or.inr trivial, Or.inr (by simp)⟩
    intro heq
    have hb := (List.cons.inj heq).1
    cases b <;> cases hb
  have hN₂_ne_N₁ : lonelyToLeafN₂ (a, b :: u) ≠ lonelyToLeafN₁ I (a, b :: u) := by
    cases b <;> simp [lonelyToLeafN₁, lonelyToLeafN₂]
  have hodd : hasOddDegree (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u) =
      !undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
        (lonelyToLeafN₁ I (a, b :: u)) := by
    unfold hasOddDegree
    rw [hN₂_edge, decide_eq_true hN₂_ne_N₁]
    cases undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
        (lonelyToLeafN₁ I (a, b :: u)) <;> rfl
  rw [hodd, show zeroVertex (n a + 1) = false :: zeroVertex (n a) from rfl] at hleaf
  cases b with
  | true =>
    have hu_ne : u ≠ [] := by
      intro hnil
      rw [hnil] at hulen
      simp at hulen
      omega
    have hN₁_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (true :: u)
        (lonelyToLeafN₁ I (a, true :: u)) = true := by
      simp only [lonelyToLeafN₁, lonelyToLeafN₂, List.headD_cons, List.tail_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, undirectedEdge, decide_eq_true_eq]
      exact ⟨fun heq => flipHead_ne_self hu_ne (List.cons.inj heq).2.symm,
        Or.inl trivial, Or.inl (by simp [flipHead_flipHead])⟩
    simp [hN₁_edge] at hleaf
  | false =>
    have hN₁_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (false :: u)
        (lonelyToLeafN₁ I (a, false :: u)) = isLonelyPartner I a u := by
      simp only [lonelyToLeafN₁, lonelyToLeafN₂, List.headD_cons, List.tail_cons, Bool.not_false,
        ↓reduceIte, undirectedEdge, isLonelyPartner, decide_eq_decide]
      constructor
      · rintro ⟨hne, -, hback⟩
        refine ⟨fun h => hne (congrArg (List.cons false) h.symm), ?_⟩
        rcases hback with h1 | h2
        · exact (List.cons.inj h1).2
        · exact absurd (List.cons.inj h2).1 (by decide)
      · rintro ⟨hne, hinv⟩
        exact ⟨fun h => hne (List.cons.inj h).2.symm, Or.inl trivial,
          Or.inl (congrArg (List.cons false) hinv)⟩
    rw [hN₁_edge] at hleaf
    refine ⟨hulen, ?_⟩
    by_cases huz : u = zeroVertex (n a)
    · subst huz
      simpa using hleaf
    · have hne : (false :: u) ≠ (false :: zeroVertex (n a)) := fun h => huz (List.cons.inj h).2
      simpa [huz, hne] using hleaf

/-- **Finite involution principle**: on `{0, 1} ^ (n a)` with `1 ≤ n a`, every length-preserving
map `I (a, ·)` has a `lonelyRel` witness. -/
theorem exists_lonely {n : α → ℕ} {I : α × List Bool → List Bool} {a : α}
    (hn : 1 ≤ n a) (hI : ∀ u, u.length = n a → (I (a, u)).length = n a) :
    ∃ u, lonelyRel n I a u := by
  obtain ⟨w, hw⟩ := exists_leaf (n := fun a => n a + 1) (N₁ := lonelyToLeafN₁ I)
    (N₂ := lonelyToLeafN₂) (a := a)
    (fun _ hu => length_lonelyToLeafN₁ hI hu)
    (fun _ hu => length_lonelyToLeafN₂ hu)
  exact ⟨w.tail, lonelyRel_tail_of_leafRel hn hw⟩

/-- `lonelyRel` is total whenever the dimension is positive and `I` preserves bit-width. -/
theorem isTotalSearch_lonelyRel {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ∀ a, 1 ≤ n a) (hI : PreservesWidth n I) : IsTotalSearch (lonelyRel n I) :=
  fun a => exists_lonely (hn a) (hI a)

/-- A uniform polynomial-time involution family defines an `FNP` relation. -/
theorem lonelyRel_mem_FNP {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encPair enc encBits) encBits) :
    lonelyRel n I ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hn).exists_polynomial
  refine ⟨⟨p, fun a u h => h.1 ▸ hp a⟩,
    fun x => decide (x.2.length = n x.1) &&
      (isLonelyPartner I x.1 x.2 == decide (x.2 = zeroVertex (n x.1))),
    ?_, fun a u => ?_⟩
  · have hlen : ComputableInPolyTime (fun x : α × List Bool => decide (x.2.length = n x.1))
        (encPair enc encBits) encBool :=
      decide_eq' (length_bits.comp (snd enc encBits)) (hn.comp (fst enc encBits))
    have hlp := computableInPolyTime_isLonelyPartner hI
    have hz : ComputableInPolyTime (fun x : α × List Bool => decide (x.2 = zeroVertex (n x.1)))
        (encPair enc encBits) encBool :=
      decide_eq' (snd enc encBits)
        (computableInPolyTime_zeroVertex_comp (hn.comp (fst enc encBits)))
    exact bool_and' hlen ((decide_eq' hlp hz).of_enc_eq fun x => by
      cases isLonelyPartner I x.1 x.2 <;> cases decide (x.2 = zeroVertex (n x.1)) <;> rfl)
  · simp [lonelyRel]

/-- A uniform polynomial-time involution family on positive-dimensional cubes is in `TFNP`. -/
theorem lonelyRel_mem_TFNP {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encPair enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) : lonelyRel n I ∈ TFNP enc :=
  ⟨lonelyRel_mem_FNP hn hI, isTotalSearch_lonelyRel hpos hI_len⟩

/-- Every positive-dimensional length-preserving involution family search-reduces to its doubled
`leafRel` family. -/
theorem lonelyRel_searchReducible_leafRel {enc : α ↪ List Bool} {n : α → ℕ}
    {I : α × List Bool → List Bool} (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) :
    SearchReducible enc enc (lonelyRel n I)
      (leafRel (fun a => n a + 1) (lonelyToLeafN₁ I) lonelyToLeafN₂) :=
  .of_isTotalSearch
    (isTotalSearch_leafRel
      (fun a _ hw => length_lonelyToLeafN₁ (hI_len a) hw)
      (fun _ _ hw => length_lonelyToLeafN₂ hw))
    ComputableInPolyTime.id' (g := fun p => p.2.tail)
    (ComputableInPolyTime.bitsTail.comp (.snd enc encBits))
    fun a _ hw => lonelyRel_tail_of_leafRel (hpos a) hw

/-- Every uniform polynomial-time positive-dimensional involution family is in `PPA`. -/
theorem lonelyRel_mem_PPA {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encPair enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) : lonelyRel n I ∈ PPA enc := by
  have hn' : ComputableInPolyTime (fun a => n a + 1) enc encUnary := by fun_prop
  have hN₁ : ComputableInPolyTime (lonelyToLeafN₁ I) (encPair enc encBits) encBits := by
    unfold lonelyToLeafN₁
    have hc : ComputableInPolyTime (fun p : α × List Bool => !p.2.headD false)
        (encPair enc encBits) encBool := by fun_prop
    have hyes : ComputableInPolyTime (fun p : α × List Bool => false :: I (p.1, p.2.tail))
        (encPair enc encBits) encBits := by fun_prop
    have hno : ComputableInPolyTime (fun p : α × List Bool => true :: flipHead p.2.tail)
        (encPair enc encBits) encBits := by fun_prop
    exact cond_pt hc hyes hno
  have hN₂ : ComputableInPolyTime (lonelyToLeafN₂ (α := α)) (encPair enc encBits) encBits := by
    unfold lonelyToLeafN₂
    fun_prop
  exact mem_PPA.mpr ⟨lonelyRel_mem_FNP hn hI, fun a => n a + 1, lonelyToLeafN₁ I, lonelyToLeafN₂,
    hn', hN₁, hN₂, fun a _ hw => length_lonelyToLeafN₁ (hI_len a) hw,
    fun _ _ hw => length_lonelyToLeafN₂ hw, lonelyRel_searchReducible_leafRel hpos hI_len⟩

/-! #### Converse reduction: `Leaf` to `Lonely` via dart pairing -/

/-- Dart involution on pairs `(u, v)` of `n`-bit vertices of an undirected degree-`≤ 2` graph:
diagonal pairs `(u, u)` flip their leading bit, non-edge pairs `(u, v)` swap to `(v, u)`, and
each directed edge `(u, v)` pairs with the other incident edge `(u, w)` at `u` when `deg(u) = 2`
or fixes `(u, v)` when `deg(u) = 1`. -/
def leafDartInv (N₁ N₂ : α × List Bool → List Bool) (a : α) (u v : List Bool) :
    List Bool × List Bool :=
  if u = v then
    (flipHead u, flipHead u)
  else if !undirectedEdge N₁ N₂ a u v then
    (v, u)
  else
    let w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u)
    if undirectedEdge N₁ N₂ a u w && decide (w ≠ v) then (u, w) else (u, v)

/-- The unique incident neighbor of an odd-degree vertex `u` in `(N₁, N₂)`. -/
def uniqueNeighbor (N₁ N₂ : α × List Bool → List Bool) (a : α) (u : List Bool) : List Bool :=
  if undirectedEdge N₁ N₂ a u (N₁ (a, u)) then N₁ (a, u) else N₂ (a, u)

/-- Transposition swapping two fixed bit strings `x` and `y`. -/
def swapBits (x y z : List Bool) : List Bool :=
  if z = x then y else if z = y then x else z

private theorem swapBits_invol (x y z : List Bool) : swapBits x y (swapBits x y z) = z := by
  unfold swapBits
  by_cases hzx : z = x
  · subst hzx
    by_cases hxy : y = z
    · simp [hxy]
    · simp [hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [hzx]
    · simp [hzx, hzy]

private theorem swapBits_left (x y : List Bool) : swapBits x y x = y := by
  simp [swapBits]

private theorem swapBits_right (x y : List Bool) : swapBits x y y = x := by
  unfold swapBits
  by_cases h : y = x <;> simp [h]

private theorem length_swapBits {k : ℕ} {x y z : List Bool}
    (hx : x.length = k) (hy : y.length = k) (hz : z.length = k) :
    (swapBits x y z).length = k := by
  unfold swapBits
  split_ifs <;> assumption

private theorem uniqueNeighbor_spec {N₁ N₂ : α × List Bool → List Bool} {a : α} {u : List Bool}
    (hodd : hasOddDegree N₁ N₂ a u = true) :
    undirectedEdge N₁ N₂ a u (uniqueNeighbor N₁ N₂ a u) = true ∧
      ∀ v, undirectedEdge N₁ N₂ a u v = true → v = uniqueNeighbor N₁ N₂ a u := by
  unfold hasOddDegree at hodd
  unfold uniqueNeighbor
  cases h1 : undirectedEdge N₁ N₂ a u (N₁ (a, u))
  · simp only [h1, Bool.false_bne, Bool.and_eq_true, decide_eq_true_eq] at hodd
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hodd.1, fun v hv => ?_⟩
    rcases eq_or_eq_of_undirectedEdge hv with rfl | rfl
    · simp [h1] at hv
    · rfl
  · simp only [h1, Bool.true_bne, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_not] at hodd
    simp only [↓reduceIte]
    refine ⟨h1, fun v hv => ?_⟩
    rcases eq_or_eq_of_undirectedEdge hv with rfl | rfl
    · rfl
    · rcases hodd with h2 | heq
      · simp [h2] at hv
      · exact heq

private theorem leafDartInv_invol {N₁ N₂ : α × List Bool → List Bool} {a : α}
    {u v : List Bool} :
    let r := leafDartInv N₁ N₂ a u v
    leafDartInv N₁ N₂ a r.1 r.2 = (u, v) := by
  dsimp only
  unfold leafDartInv
  by_cases huv : u = v
  · subst huv
    simp [flipHead_flipHead]
  · simp only [huv, ↓reduceIte]
    cases he : undirectedEdge N₁ N₂ a u v
    · simp only [Bool.not_false, ↓reduceIte]
      have hne : v ≠ u := Ne.symm huv
      have he' : undirectedEdge N₁ N₂ a v u = false := by
        rw [undirectedEdge_comm, he]
      simp [hne, he']
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u) with hw_def
      by_cases hcond : (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
      · simp only [hcond, ↓reduceIte]
        have hcond' := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
        obtain ⟨huw, hwv⟩ := hcond'
        have hunew : u ≠ w := fun h => by
          rw [← h] at huw
          simp at huw
        have hw' : (if N₁ (a, u) = w then N₂ (a, u) else N₁ (a, u)) = v := by
          rcases eq_or_eq_of_undirectedEdge he with hv1 | hv2
          · have hne1 : N₁ (a, u) ≠ w := fun h => hwv (hv1 ▸ h.symm)
            simp [hne1, hv1]
          · by_cases h12 : N₁ (a, u) = N₂ (a, u)
            · have : w = v := by simp [hw_def, hv2, h12]
              exact (hwv this).elim
            · have hw_eq : w = N₁ (a, u) := by simp [hw_def, hv2, h12]
              simp [hw_eq, hv2]
        simp only [hunew, ↓reduceIte, huw, Bool.not_true, Bool.false_eq_true]
        rw [hw']
        simp [he, hwv.symm]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, huv, he, Bool.not_true]
        simp only [← hw_def, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem leafDartInv_fixed_iff {N₁ N₂ : α × List Bool → List Bool} {a : α}
    {u v : List Bool} (hu : u ≠ []) :
    leafDartInv N₁ N₂ a u v = (u, v) ↔
      undirectedEdge N₁ N₂ a u v = true ∧ hasOddDegree N₁ N₂ a u = true := by
  unfold leafDartInv
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Prod.mk.injEq, and_self, undirectedEdge_self, Bool.false_eq_true,
      false_and, iff_false]
    exact flipHead_ne_self hu
  · simp only [huv, ↓reduceIte]
    cases he : undirectedEdge N₁ N₂ a u v
    · simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and,
        iff_false]
      exact fun h => huv h.2
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u) with hw_def
      have hlhs : (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true then (u, w)
            else (u, v)) = (u, v) ↔
          (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = false := by
        cases hc : undirectedEdge N₁ N₂ a u w && decide (w ≠ v)
        · simp
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp [hc.2]
      rw [hlhs]
      unfold hasOddDegree
      rcases eq_or_eq_of_undirectedEdge he with rfl | rfl
      · have hw_eq : w = N₂ (a, u) := by simp [hw_def]
        rw [hw_eq, he]
        cases undirectedEdge N₁ N₂ a u (N₂ (a, u)) && decide (N₂ (a, u) ≠ N₁ (a, u)) <;> simp
      · by_cases h12 : N₁ (a, u) = N₂ (a, u)
        · rw [h12] at hw_def ⊢
          have hw_eq : w = N₂ (a, u) := by simp [hw_def]
          rw [hw_eq, he]
          simp
        · have hw_eq : w = N₁ (a, u) := by simp [hw_def, h12]
          have h21 : N₂ (a, u) ≠ N₁ (a, u) := Ne.symm h12
          rw [hw_eq, he]
          simp [h12, h21]

private theorem length_leafDartInv {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a)
    {u v : List Bool} (hu : u.length = n a) (hv : v.length = n a) :
    (leafDartInv N₁ N₂ a u v).1.length = n a ∧ (leafDartInv N₁ N₂ a u v).2.length = n a := by
  unfold leafDartInv
  by_cases h1 : u = v
  · rw [ite_eq_left h1]
    exact ⟨by simp [hu], by simp [hu]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (!undirectedEdge N₁ N₂ a u v) = true
    · rw [ite_eq_left h2]
      exact ⟨hv, hu⟩
    · rw [ite_eq_right h2]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u)
      have hw_len : w.length = n a := by
        unfold w
        split_ifs
        · exact hN₂ u hu
        · exact hN₁ u hu
      change (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
          then (u, w) else (u, v)).1.length = n a ∧
        (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
          then (u, w) else (u, v)).2.length = n a
      split_ifs
      · exact ⟨hu, hw_len⟩
      · exact ⟨hu, hv⟩

/-- Bit-width of the involution instance reducing `leafRel n N₁ N₂` to `lonelyRel`. -/
def leafToLonelyWidth (n : α → ℕ) (a : α) : ℕ :=
  if n a = 0 then 1 else 2 * n a

/-- Involution map on `{0, 1} ^ (leafToLonelyWidth n a)` reducing `leafRel n N₁ N₂` to
`lonelyRel`. When `n a ≥ 1` and `0 ^ (n a)` has odd degree with unique neighbor `v₀`, this is the
dart involution conjugated by the transposition swapping `0 ^ (2 * n a)` with `0 ^ (n a) ++ v₀`. -/
def leafToLonelyMap (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool) (p : α × List Bool) :
    List Bool :=
  let a := p.1
  let w := p.2
  let k := n a
  let z := zeroVertex k
  if decide (k = 0) || !hasOddDegree N₁ N₂ a z then
    w
  else
    let p₀ := z ++ z
    let p₁ := z ++ uniqueNeighbor N₁ N₂ a z
    let s := swapBits p₀ p₁ w
    let r := leafDartInv N₁ N₂ a (s.take k) (s.drop k)
    swapBits p₀ p₁ (r.1 ++ r.2)

/-- Solution recovery map for reducing `leafRel n N₁ N₂` to `lonelyRel`. -/
def leafFromLonelyWitness (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool) (p : α × List Bool) :
    List Bool :=
  let a := p.1
  let w := p.2
  let k := n a
  let z := zeroVertex k
  if decide (k = 0) || !hasOddDegree N₁ N₂ a z then
    z
  else
    let p₀ := z ++ z
    let p₁ := z ++ uniqueNeighbor N₁ N₂ a z
    (swapBits p₀ p₁ w).take k

theorem length_leafToLonelyMap {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a)
    {w : List Bool} (hw : w.length = leafToLonelyWidth n a) :
    (leafToLonelyMap n N₁ N₂ (a, w)).length = leafToLonelyWidth n a := by
  unfold leafToLonelyMap
  dsimp only
  split_ifs with htriv
  · exact hw
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
      Bool.not_eq_false] at htriv
    obtain ⟨hk0, hodd⟩ := htriv
    have hwidth : leafToLonelyWidth n a = 2 * n a := by simp [leafToLonelyWidth, hk0]
    rw [hwidth] at hw ⊢
    have hv₀_len : (uniqueNeighbor N₁ N₂ a (zeroVertex (n a))).length = n a := by
      unfold uniqueNeighbor
      split_ifs
      · exact hN₁ _ (length_zeroVertex _)
      · exact hN₂ _ (length_zeroVertex _)
    have hp₀_len : (zeroVertex (n a) ++ zeroVertex (n a)).length = 2 * n a := by
      simp [Nat.two_mul]
    have hp₁_len : (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))).length =
        2 * n a := by
      simp [hv₀_len, Nat.two_mul]
    have hs_len : (swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).length = 2 * n a :=
      length_swapBits hp₀_len hp₁_len hw
    have ht_len : ((swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).take (n a)).length =
        n a := by
      simp only [List.length_take, hs_len]; omega
    have hd_len : ((swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).drop (n a)).length =
        n a := by
      simp only [List.length_drop, hs_len]; omega
    have hr := length_leafDartInv hN₁ hN₂ ht_len hd_len
    exact length_swapBits hp₀_len hp₁_len (by simp [hr.1, hr.2, Nat.two_mul])

/-- Soundness of the dart-involution reduction from `leafRel` to `lonelyRel`. -/
theorem leafRel_of_lonelyRel {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a)
    {w : List Bool}
    (hw : lonelyRel (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂) a w) :
    leafRel n N₁ N₂ a (leafFromLonelyWitness n N₁ N₂ (a, w)) := by
  unfold leafFromLonelyWitness
  dsimp only
  set z := zeroVertex (n a)
  by_cases htriv : (decide (n a = 0) || !hasOddDegree N₁ N₂ a z) = true
  · simp only [htriv, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htriv
    rcases htriv with hk0 | heven
    · have hz_nil : z = [] := by simp [z, zeroVertex, hk0]
      have h1 : N₁ (a, z) = z :=
        List.eq_nil_of_length_eq_zero (by rw [hN₁ z (length_zeroVertex _), hk0]) ▸ hz_nil.symm
      have h2 : N₂ (a, z) = z :=
        List.eq_nil_of_length_eq_zero (by rw [hN₂ z (length_zeroVertex _), hk0]) ▸ hz_nil.symm
      have hodd0 : hasOddDegree N₁ N₂ a z = false := by
        simp [hasOddDegree, h1, h2]
      exact ⟨length_zeroVertex _, by simp [z, hodd0]⟩
    · exact ⟨length_zeroVertex _, by simp [z, heven]⟩
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
      Bool.not_eq_false] at htriv
    obtain ⟨hk0, hodd_z⟩ := htriv
    have hwidth : leafToLonelyWidth n a = 2 * n a := by simp [leafToLonelyWidth, hk0]
    set v₀ := uniqueNeighbor N₁ N₂ a z
    set p₀ := z ++ z
    set p₁ := z ++ v₀
    have hv₀_spec := uniqueNeighbor_spec hodd_z
    have hv₀_len : v₀.length = n a := by
      unfold v₀ uniqueNeighbor
      split_ifs
      · exact hN₁ _ (length_zeroVertex _)
      · exact hN₂ _ (length_zeroVertex _)
    have hp₀_eq : p₀ = zeroVertex (2 * n a) := by
      simp only [p₀, z, zeroVertex, Nat.two_mul, List.replicate_append_replicate]
    have hp₀_len : p₀.length = 2 * n a := by simp [hp₀_eq]
    have hp₁_len : p₁.length = 2 * n a := by simp [p₁, z, hv₀_len, Nat.two_mul]
    have htriv_false : (decide (n a = 0) || !hasOddDegree N₁ N₂ a z) = false := by
      simp [hk0, hodd_z]
    have hmap (x : List Bool) :
        leafToLonelyMap n N₁ N₂ (a, x) =
          let s := swapBits p₀ p₁ x
          let r := leafDartInv N₁ N₂ a (s.take (n a)) (s.drop (n a))
          swapBits p₀ p₁ (r.1 ++ r.2) := by
      unfold leafToLonelyMap
      simp only [htriv_false, Bool.false_eq_true, ↓reduceIte, z, v₀, p₀, p₁]
    have hmap_invol (x : List Bool) (hx : x.length = 2 * n a) :
        leafToLonelyMap n N₁ N₂ (a, leafToLonelyMap n N₁ N₂ (a, x)) = x := by
      rw [hmap, hmap]
      dsimp only
      rw [swapBits_invol]
      set s := swapBits p₀ p₁ x
      have hs_len : s.length = 2 * n a := length_swapBits hp₀_len hp₁_len hx
      have ht_len : (s.take (n a)).length = n a := by simp only [List.length_take, hs_len]; omega
      have hd_len : (s.drop (n a)).length = n a := by simp only [List.length_drop, hs_len]; omega
      have hr := length_leafDartInv hN₁ hN₂ ht_len hd_len
      rw [List.take_left' hr.1, List.drop_left' hr.1]
      have hinv := leafDartInv_invol (N₁ := N₁) (N₂ := N₂) (a := a)
        (u := s.take (n a)) (v := s.drop (n a))
      dsimp only at hinv
      rw [hinv, List.take_append_drop, swapBits_invol]
    have hz_ne_nil : z ≠ [] := by
      intro hnil
      have := length_zeroVertex (n a)
      rw [show zeroVertex (n a) = z from rfl, hnil] at this
      simp only [List.length_nil] at this
      exact hk0 this.symm
    have hmap_p₀ : leafToLonelyMap n N₁ N₂ (a, p₀) = p₀ := by
      rw [hmap]
      dsimp only
      rw [swapBits_left, List.take_left' (length_zeroVertex (n a)),
        List.drop_left' (length_zeroVertex (n a))]
      have hfix : leafDartInv N₁ N₂ a z v₀ = (z, v₀) :=
        (leafDartInv_fixed_iff hz_ne_nil).2 ⟨hv₀_spec.1, hodd_z⟩
      rw [hfix]
      exact swapBits_right p₀ p₁
    obtain ⟨hwlen, hlon⟩ := hw
    rw [hwidth] at hwlen hlon
    rw [← hp₀_eq] at hlon
    have hw_ne_p₀ : w ≠ p₀ := by
      rintro rfl
      simp [isLonelyPartner, hmap_p₀] at hlon
    have hnot_partner : isLonelyPartner (leafToLonelyMap n N₁ N₂) a w = false := by
      simpa [hw_ne_p₀] using hlon
    have hw_fix : leafToLonelyMap n N₁ N₂ (a, w) = w := by
      unfold isLonelyPartner at hnot_partner
      simp only [decide_eq_false_iff_not, not_and_or, not_not] at hnot_partner
      exact hnot_partner.resolve_right (not_not.mpr (hmap_invol w hwlen))
    set s := swapBits p₀ p₁ w
    have hs_len : s.length = 2 * n a := length_swapBits hp₀_len hp₁_len hwlen
    set u := s.take (n a)
    set v := s.drop (n a)
    have hu_len : u.length = n a := by simp only [u, List.length_take, hs_len]; omega
    have hv_len : v.length = n a := by simp only [v, List.length_drop, hs_len]; omega
    have hu_ne_nil : u ≠ [] := by
      intro hnil; rw [hnil] at hu_len; simp at hu_len; exact hk0 hu_len.symm
    have hr_eq : (leafDartInv N₁ N₂ a u v).1 ++ (leafDartInv N₁ N₂ a u v).2 = s := by
      have h1 := congrArg (swapBits p₀ p₁) (by simpa only [hmap, s, u, v] using hw_fix)
      simpa only [swapBits_invol] using h1
    have hr_len := length_leafDartInv hN₁ hN₂ hu_len hv_len
    have hr_pair : leafDartInv N₁ N₂ a u v = (u, v) := by
      apply Prod.ext
      · have := congrArg (List.take (n a)) hr_eq
        simpa only [List.take_left' hr_len.1] using this
      · have := congrArg (List.drop (n a)) hr_eq
        simpa only [List.drop_left' hr_len.1] using this
    obtain ⟨huv_edge, hu_odd⟩ := (leafDartInv_fixed_iff hu_ne_nil).1 hr_pair
    have hu_ne_z : u ≠ z := by
      intro huz
      have hv_eq : v = v₀ := hv₀_spec.2 v (huz ▸ huv_edge)
      have hs_eq : s = p₁ := by
        rw [← List.take_append_drop (n a) s, show s.take (n a) = u from rfl,
          show s.drop (n a) = v from rfl, huz, hv_eq]
      have hw_eq : w = p₀ := by
        have := congrArg (swapBits p₀ p₁) hs_eq
        simpa only [s, swapBits_invol, swapBits_right] using this
      exact hw_ne_p₀ hw_eq
    exact ⟨hu_len, by simp [z, hu_odd, hu_ne_z]⟩

private theorem computableInPolyTime_swapBits {enc : α ↪ List Bool}
    {x y z : α → List Bool}
    (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits)
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun a => swapBits (x a) (y a) (z a)) enc encBits := by
  unfold swapBits
  exact (decide_eq' hz hx).ite_decide hy ((decide_eq' hz hy).ite_decide hx hz)

private theorem computableInPolyTime_uniqueNeighbor {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encPair enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encPair enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => uniqueNeighbor N₁ N₂ a (u a)) enc encBits := by
  unfold uniqueNeighbor
  have h1 : ComputableInPolyTime (fun a => N₁ (a, u a)) enc encBits := hN₁.comp (id'.prod hu)
  have h2 : ComputableInPolyTime (fun a => N₂ (a, u a)) enc encBits := hN₂.comp (id'.prod hu)
  have hc : ComputableInPolyTime
      (fun a => undirectedEdge N₁ N₂ a (u a) (N₁ (a, u a))) enc encBool :=
    (computableInPolyTime_undirectedEdge hN₁ hN₂ (snd enc encBits) hN₁).comp (id'.prod hu)
  exact cond_pt hc h1 h2

private theorem computableInPolyTime_undirectedEdge_comp {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u v : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encPair enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encPair enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => undirectedEdge N₁ N₂ a (u a) (v a)) enc encBool := by
  unfold undirectedEdge
  have h1u : ComputableInPolyTime (fun a => N₁ (a, u a)) enc encBits := hN₁.comp (id'.prod hu)
  have h2u : ComputableInPolyTime (fun a => N₂ (a, u a)) enc encBits := hN₂.comp (id'.prod hu)
  have h1v : ComputableInPolyTime (fun a => N₁ (a, v a)) enc encBits := hN₁.comp (id'.prod hv)
  have h2v : ComputableInPolyTime (fun a => N₂ (a, v a)) enc encBits := hN₂.comp (id'.prod hv)
  have hne : ComputableInPolyTime (fun a => decide (u a ≠ v a)) enc encBool :=
    (bool_not.comp (decide_eq' hu hv)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      generalize u a = ua; generalize v a = va
      by_cases h : ua = va <;> simp [h]
  have hor1 : ComputableInPolyTime (fun a => decide (N₁ (a, u a) = v a ∨ N₂ (a, u a) = v a))
      enc encBool :=
    (bool_or' (decide_eq' h1u hv) (decide_eq' h2u hv)).of_enc_eq fun a => by
      generalize N₁ (a, u a) = x1; generalize N₂ (a, u a) = x2; generalize v a = va
      by_cases h1 : x1 = va <;> by_cases h2 : x2 = va <;> simp [h1, h2]
  have hor2 : ComputableInPolyTime (fun a => decide (N₁ (a, v a) = u a ∨ N₂ (a, v a) = u a))
      enc encBool :=
    (bool_or' (decide_eq' h1v hu) (decide_eq' h2v hu)).of_enc_eq fun a => by
      generalize N₁ (a, v a) = y1; generalize N₂ (a, v a) = y2; generalize u a = ua
      by_cases h1 : y1 = ua <;> by_cases h2 : y2 = ua <;> simp [h1, h2]
  exact (bool_and' hne (bool_and' hor1 hor2)).of_enc_eq fun a => by
    by_cases h1 : u a ≠ v a <;>
      by_cases h2 : N₁ (a, u a) = v a ∨ N₂ (a, u a) = v a <;>
      by_cases h3 : N₁ (a, v a) = u a ∨ N₂ (a, v a) = u a <;>
      simp [h1, h2, h3]

private theorem computableInPolyTime_leafDartInv {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u v : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encPair enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encPair enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => leafDartInv N₁ N₂ a (u a) (v a)) enc
      (encPair encBits encBits) := by
  unfold leafDartInv
  have hflip : ComputableInPolyTime (fun a => flipHead (u a)) enc encBits :=
    computableInPolyTime_flipHead hu
  have hedge_uv := computableInPolyTime_undirectedEdge_comp hN₁ hN₂ hu hv
  have h1u : ComputableInPolyTime (fun a => N₁ (a, u a)) enc encBits := hN₁.comp (id'.prod hu)
  have h2u : ComputableInPolyTime (fun a => N₂ (a, u a)) enc encBits := hN₂.comp (id'.prod hu)
  have hw : ComputableInPolyTime
      (fun a => if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) enc encBits :=
    (decide_eq' h1u hv).ite_decide h2u h1u
  have hedge_uw := computableInPolyTime_undirectedEdge_comp hN₁ hN₂ hu hw
  have hwv_ne : ComputableInPolyTime
      (fun a => decide ((if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) ≠ v a))
      enc encBool :=
    (bool_not.comp (decide_eq' hw hv)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      generalize (if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) = wa
      generalize v a = va
      by_cases h : wa = va <;> simp [h]
  exact (decide_eq' hu hv).ite_decide (hflip.prod hflip)
    (cond_pt (bool_not.comp hedge_uv) (hv.prod hu)
      (cond_pt (bool_and' hedge_uw hwv_ne) (hu.prod hw) (hu.prod hv)))

/-- Every uniform polynomial-time `leafRel` family search-reduces to a uniform polynomial-time
positive-dimensional `lonelyRel` family. -/
theorem leafRel_searchReducible_lonelyRel {enc : α ↪ List Bool} {n : α → ℕ}
    {N₁ N₂ : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hN₁ : ComputableInPolyTime N₁ (encPair enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encPair enc encBits) encBits)
    (hN₁_len : PreservesWidth n N₁) (hN₂_len : PreservesWidth n N₂) :
    ComputableInPolyTime (leafToLonelyWidth n) enc encUnary ∧
    ComputableInPolyTime (leafToLonelyMap n N₁ N₂) (encPair enc encBits) encBits ∧
    (∀ a, 1 ≤ leafToLonelyWidth n a) ∧
    PreservesWidth (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂) ∧
    SearchReducible enc enc (leafRel n N₁ N₂)
      (lonelyRel (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂)) := by
  have hwidth_pt : ComputableInPolyTime (leafToLonelyWidth n) enc encUnary := by
    unfold leafToLonelyWidth
    exact (decide_eq' hn (const 0)).ite_decide (const 1) (unary_mul' (const 2) hn)
  have hpos : ∀ a, 1 ≤ leafToLonelyWidth n a := fun a => by
    unfold leafToLonelyWidth; split_ifs <;> omega
  have hlen : PreservesWidth (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂) :=
    fun a _ hw => length_leafToLonelyMap (hN₁_len a) (hN₂_len a) hw
  have hfst := fst enc encBits
  have hsnd := snd enc encBits
  have hk : ComputableInPolyTime (fun p : α × List Bool => n p.1) (encPair enc encBits) encUnary :=
    hn.comp hfst
  have hz : ComputableInPolyTime (fun p : α × List Bool => zeroVertex (n p.1))
      (encPair enc encBits) encBits := computableInPolyTime_zeroVertex_comp hk
  have hodd_z : ComputableInPolyTime
      (fun p : α × List Bool => hasOddDegree N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encPair enc encBits) encBool :=
    (computableInPolyTime_hasOddDegree hN₁ hN₂).comp (hfst.prod hz)
  have hcond : ComputableInPolyTime
      (fun p : α × List Bool => decide (n p.1 = 0) || !hasOddDegree N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encPair enc encBits) encBool :=
    bool_or' (decide_eq' hk (const 0)) (bool_not.comp hodd_z)
  have hp₀ : ComputableInPolyTime
      (fun p : α × List Bool => zeroVertex (n p.1) ++ zeroVertex (n p.1))
      (encPair enc encBits) encBits := bitsAppend hz hz
  have hv₀ : ComputableInPolyTime
      (fun p : α × List Bool => uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encPair enc encBits) encBits :=
    (computableInPolyTime_uniqueNeighbor hN₁ hN₂
      (computableInPolyTime_zeroVertex_comp hn)).comp hfst
  have hp₁ : ComputableInPolyTime
      (fun p : α × List Bool =>
        zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encPair enc encBits) encBits := bitsAppend hz hv₀
  have hswap : ComputableInPolyTime
      (fun p : α × List Bool =>
        swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
          (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2)
      (encPair enc encBits) encBits :=
    computableInPolyTime_swapBits hp₀ hp₁ hsnd
  have htake : ComputableInPolyTime
      (fun p : α × List Bool =>
        (swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
          (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).take (n p.1))
      (encPair enc encBits) encBits := by fun_prop
  have hdrop : ComputableInPolyTime
      (fun p : α × List Bool =>
        (swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
          (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).drop (n p.1))
      (encPair enc encBits) encBits := by fun_prop
  have hN₁' : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => N₁ (q.1.1, q.2))
      (encPair (encPair enc encBits) encBits) encBits :=
    hN₁.comp ((hfst.comp (fst _ _)).prod (snd _ _))
  have hN₂' : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => N₂ (q.1.1, q.2))
      (encPair (encPair enc encBits) encBits) encBits :=
    hN₂.comp ((hfst.comp (fst _ _)).prod (snd _ _))
  have hdart : ComputableInPolyTime
      (fun p : α × List Bool =>
        leafDartInv N₁ N₂ p.1
          ((swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
            (zeroVertex (n p.1) ++
              uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).take (n p.1))
          ((swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
            (zeroVertex (n p.1) ++
              uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).drop (n p.1)))
      (encPair enc encBits) (encPair encBits encBits) := by
    have h := computableInPolyTime_leafDartInv (enc := encPair enc encBits)
      (N₁ := fun q => N₁ (q.1.1, q.2)) (N₂ := fun q => N₂ (q.1.1, q.2)) hN₁' hN₂' htake hdrop
    exact h.of_enc_eq fun p => rfl
  have hmap_pt : ComputableInPolyTime (leafToLonelyMap n N₁ N₂) (encPair enc encBits) encBits := by
    unfold leafToLonelyMap
    exact cond_pt hcond hsnd
      (computableInPolyTime_swapBits hp₀ hp₁ (bitsAppend hdart.fst' hdart.snd'))
  have hrec_pt : ComputableInPolyTime (leafFromLonelyWitness n N₁ N₂)
      (encPair enc encBits) encBits := by
    unfold leafFromLonelyWitness
    exact cond_pt hcond hz htake
  refine ⟨hwidth_pt, hmap_pt, hpos, hlen,
    .of_isTotalSearch (isTotalSearch_lonelyRel hpos hlen) id' hrec_pt
      fun a _ hw => leafRel_of_lonelyRel (hN₁_len a) (hN₂_len a) hw⟩

/-- **`PPA` characterization by involutions**: an `FNP` relation belongs to `PPA` if and only if
it search-reduces to a uniform polynomial-time positive-dimensional involution family. -/
theorem mem_PPA_iff_lonely {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ PPA enc ↔ R ∈ FNP enc ∧
      ∃ (n : α → ℕ) (I : α × List Bool → List Bool),
        ComputableInPolyTime n enc encUnary ∧
        ComputableInPolyTime I (encPair enc encBits) encBits ∧
        (∀ a, 1 ≤ n a) ∧ PreservesWidth n I ∧
        SearchReducible enc enc R (lonelyRel n I) := by
  constructor
  · rintro ⟨hR, n, N₁, N₂, hn, hN₁, hN₂, hN₁_len, hN₂_len, hred⟩
    obtain ⟨hm, hI, hpos, hI_len, hleaf⟩ :=
      leafRel_searchReducible_lonelyRel hn hN₁ hN₂ hN₁_len hN₂_len
    exact ⟨hR, leafToLonelyWidth n, leafToLonelyMap n N₁ N₂, hm, hI, hpos, hI_len, hred.trans hleaf⟩
  · rintro ⟨hR, n, I, hn, hI, hpos, hI_len, hred⟩
    exact hred.mem_PPA hR (lonelyRel_mem_PPA hn hI hpos hI_len)

/-! #### Canonical circuit-presented `Lonely` problem and `PPA`-completeness -/

/-- Encoding of `Lonely` instances `(k, cI)`: dimension offset `k` in unary (representing bit-width
`k + 1 ≥ 1`) and involution circuit code `cI`. -/
abbrev encLonely : (ℕ × CircuitCode) ↪ List Bool := encPair encUnary encCode

/-- **Circuit `Lonely` (`PPA`)**: given `(k, cI)`, find a `(k + 1)`-bit witness for the involution
circuit `evalCircuitCode (k + 1) cI`. -/
def Lonely : (ℕ × CircuitCode) → List Bool → Prop :=
  lonelyRel (fun a => a.1 + 1) fun
    | ((k, cI), u) => evalCircuitCode (k + 1) cI u

theorem isTotalSearch_Lonely : IsTotalSearch Lonely :=
  isTotalSearch_lonelyRel (fun _ => Nat.succ_pos _) fun _ _ _ => length_evalCircuitCode _ _ _

/-- Circuit `Lonely` is in `PPA`. -/
theorem Lonely_mem_PPA : Lonely ∈ PPA encLonely := by
  have heval : ComputableInPolyTime
      (fun p : (ℕ × CircuitCode) × List Bool =>
        match p with | ((k, cI), u) => evalCircuitCode (k + 1) cI u)
      (encPair encLonely encBits) encBits := by
    have hfst := fst encLonely encBits
    refine (computableInPolyTime_evalCircuitCode (unary_add' hfst.fst' (const 1)) hfst.snd'
      (snd encLonely encBits)).of_enc_eq ?_
    rintro ⟨⟨k, cI⟩, u⟩
    rfl
  exact lonelyRel_mem_PPA (by fun_prop) heval (fun _ => Nat.succ_pos _)
    fun _ _ _ => length_evalCircuitCode _ _ _

/-- Every uniform polynomial-time positive-dimensional involution family compiles to circuit
`Lonely`. -/
theorem lonelyRel_searchReducible_Lonely {enc : α ↪ List Bool} {n : α → ℕ}
    {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encPair enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) :
    SearchReducible enc encLonely (lonelyRel n I) Lonely := by
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hn hn hI hI_len
  have hk : ComputableInPolyTime (fun a => n a - 1) enc encUnary :=
    unary_sub.comp (hn.prod (const 1))
  refine .of_isTotalSearch isTotalSearch_Lonely (hk.prod hcode) (snd enc encBits) fun a u hw => ?_
  have hna : n a - 1 + 1 = n a := Nat.sub_add_cancel (hpos a)
  change u.length = n a - 1 + 1 ∧
    (isLonelyPartner (fun | ((k, cI), v) => evalCircuitCode (k + 1) cI v)
      (n a - 1, code a) u == decide (u = zeroVertex (n a - 1 + 1))) = true at hw
  obtain ⟨hulen, hpar⟩ := hw
  rw [hna] at hulen hpar
  have heval (v : List Bool) (hv : v.length = n a) :
      evalCircuitCode (n a - 1 + 1) (code a) v = I (a, v) := by
    rw [hna, evalCircuitCode, hsem a v hv, padBits_of_length_eq (hI_len a v hv)]
  have hpartner :
      isLonelyPartner (fun | ((k, cI), v) => evalCircuitCode (k + 1) cI v) (n a - 1, code a) u =
        isLonelyPartner I a u := by
    unfold isLonelyPartner
    simp only [heval u hulen, heval (I (a, u)) (hI_len a u hulen)]
  exact ⟨hulen, by rwa [hpartner] at hpar⟩

/-- **Circuit `Lonely` is `PPA`-complete** under polynomial-time search reductions. -/
theorem Lonely_searchComplete : SearchComplete @PPA encLonely Lonely := by
  refine ⟨Lonely_mem_PPA, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, I, hn, hI, hpos, hI_len, hred⟩ := mem_PPA_iff_lonely.mp hR
  exact hred.trans (lonelyRel_searchReducible_Lonely hn hI hpos hI_len)

end Lonely

/-! ### : Modular square congruences and integer factoring -/

section SquareCongruence

/-- Extract a candidate divisor `gcd(x + y, N)` from a modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]`. -/
def factorFromSqCongruence (N x y : ℕ) : ℕ :=
  Nat.gcd (x + y) N

/-- Any nontrivial modular square congruence `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]` yields
a proper factor `1 < d < N`, `d ∣ N`. -/
theorem factorFromSqCongruence_proper {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < factorFromSqCongruence N x y ∧ factorFromSqCongruence N x y < N ∧
      factorFromSqCongruence N x y ∣ N :=
  let ⟨h1, h2⟩ := Cslib.Crypto.gcd_add_proper_of_sq_modEq hsq hsub hadd
  ⟨h1, h2, Nat.gcd_dvd_right (x + y) N⟩

/-- `ZMod N` formulation of square-congruence factoring: if `x ^ 2 = y ^ 2` with `x ≠ y` and
`x ≠ -y` in `ZMod N`, then `gcd(x.val + y.val, N)` is a proper factor of `N`. -/
theorem factorFromSqCongruence_zmod {N : ℕ} {x y : ZMod N}
    (hsq : x ^ 2 = y ^ 2) (hsub : x ≠ y) (hadd : x ≠ -y) :
    1 < factorFromSqCongruence N x.val y.val ∧ factorFromSqCongruence N x.val y.val < N ∧
      factorFromSqCongruence N x.val y.val ∣ N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    have hmul : (x - y) * (x + y) = 0 := by
      calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hsub (sub_eq_zero.mp h1)
    · exact hadd (eq_neg_of_add_eq_zero_left h2)
  have : NeZero N := ⟨hN0⟩
  have hsq' : x.val ^ 2 ≡ y.val ^ 2 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hsq
  have hsub' : ¬ x.val ≡ y.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [ZMod.natCast_zmod_val] using hsub
  have hadd' : ¬ x.val + y.val ≡ 0 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    intro h
    exact hadd (eq_neg_of_add_eq_zero_left h)
  exact factorFromSqCongruence_proper hsq' hsub' hadd'

/-- `ZMod N` formulation for a nontrivial square root of unity: if `x ^ 2 = 1`, `x ≠ 1`, and
`x ≠ -1` in `ZMod N`, then `gcd(x.val + 1, N)` is a proper factor of `N`. -/
theorem factorFromSqrtOne_zmod {N : ℕ} {x : ZMod N}
    (hsq : x ^ 2 = 1) (hone : x ≠ 1) (hneg : x ≠ -1) :
    1 < Nat.gcd (x.val + 1) N ∧ Nat.gcd (x.val + 1) N < N ∧ Nat.gcd (x.val + 1) N ∣ N := by
  have hN1 : 1 < N := by
    by_cases hN0 : N = 0
    · subst hN0
      have : (x - 1) * (x + 1) = 0 := by
        calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hsq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact (hone (sub_eq_zero.mp h1)).elim
      · exact (hneg (eq_neg_of_add_eq_zero_left h2)).elim
    · by_cases hN1' : N = 1
      · subst hN1'
        exact (hone (Subsingleton.elim x 1)).elim
      · omega
  have : NeZero N := ⟨by omega⟩
  have h1val : (1 : ZMod N).val = 1 := ZMod.val_one_eq_one_mod N ▸ Nat.mod_eq_of_lt hN1
  simpa only [factorFromSqCongruence, h1val] using
    factorFromSqCongruence_zmod (y := (1 : ZMod N)) (by simpa using hsq) hone hneg

/-- For a semiprime `N = p * q`, a nontrivial square congruence recovers one of the prime factors
`p` or `q`. -/
theorem factorFromSqCongruence_semiprime {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD p * q]) (hsub : ¬ x ≡ y [MOD p * q])
    (hadd : ¬ x + y ≡ 0 [MOD p * q]) :
    factorFromSqCongruence (p * q) x y = p ∨ factorFromSqCongruence (p * q) x y = q := by
  obtain ⟨h1, hlt, hdvd⟩ := factorFromSqCongruence_proper hsq hsub hadd
  set d := factorFromSqCongruence (p * q) x y
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by
    by_contra hk_le
    have hk_eq : k = 0 ∨ k = 1 := by omega
    rcases hk_eq with rfl | rfl
    · have : 0 < p * q := Nat.mul_pos hp.pos hq.pos
      omega
    · rw [mul_one] at hk
      omega
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq h1 hk1 hk.symm with ⟨hdp, _⟩ | ⟨hdq, _⟩
  · exact Or.inl hdp
  · exact Or.inr hdq

/-- Extracting `factorFromSqCongruence` is polynomial-time on binary naturals. -/
theorem computableInPolyTime_factorFromSqCongruence {α : Type} {encIn : α ↪ List Bool}
    {N x y : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun a => factorFromSqCongruence (N a) (x a) (y a)) encIn encNat := by
  unfold factorFromSqCongruence
  exact binary_gcd' (binary_add' hx hy) hN

/-- Every odd composite integer `N` has a nontrivial modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]` with `x < N`, `y < N`, `x ≠ y`, and `(x + y) % N ≠ 0`. -/
theorem exists_nontrivial_sqCongruence_of_odd_composite {N : ℕ}
    (hN1 : 1 < N) (hodd : N % 2 = 1) (hcomp : ¬ N.Prime) :
    ∃ x y, x < N ∧ y < N ∧ x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0 := by
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_lt : p < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) fun h =>
    hcomp (h ▸ hp)
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2N : 2 ∣ N := dvd_trans h2p hp_dvd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set k := N.factorization p
  have hk_pos : 1 ≤ k := by
    have hmem : p ∈ N.factorization.support := by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hp, hp_dvd, by omega⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  set m := N / p ^ k
  have hmul : p ^ k * m = N := Nat.mul_div_cancel' hpk_dvd
  have hcop : Nat.Coprime (p ^ k) m := by
    have hndvd : ¬ p ∣ m := by
      intro hpm
      have hsucc : p ^ (k + 1) ∣ N := by
        rw [pow_succ, ← hmul]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hsucc
      omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  by_cases hm1 : m = 1
  · have hN_eq : N = p ^ k := by rw [← hmul, hm1, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hN_eq
      exact hcomp (hN_eq ▸ hp)
    refine ⟨0, p ^ (k - 1), by omega, ?_, ?_, ?_, ?_⟩
    · rw [hN_eq]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    · have hdvd_sq : N ∣ (p ^ (k - 1)) ^ 2 := by
        rw [hN_eq, ← pow_mul]
        exact Nat.pow_dvd_pow p (by omega)
      simp [Nat.dvd_iff_mod_eq_zero.mp hdvd_sq]
    · exact (pow_pos hp.pos (k - 1)).ne
    · have hlt : p ^ (k - 1) < N := hN_eq ▸ Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [zero_add, Nat.mod_eq_of_lt hlt]
      exact (pow_pos hp.pos (k - 1)).ne'
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hm1_lt : 1 < m := by omega
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2N : 2 ∣ N := hmul ▸ dvd_mul_of_dvd_right h2m (p ^ k)
      omega
    have hm3 : 3 ≤ m := by omega
    have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
    obtain ⟨x₀, hx_pk, hx_m⟩ := Nat.chineseRemainder hcop 1 (m - 1)
    set x := x₀ % N
    have hx_lt : x < N := Nat.mod_lt x₀ (by omega)
    have hx_pk' : x ≡ 1 [MOD p ^ k] :=
      ((Nat.mod_modEq x₀ N).of_dvd hpk_dvd).trans hx_pk
    have hx_m' : x ≡ m - 1 [MOD m] :=
      ((Nat.mod_modEq x₀ N).of_dvd ⟨p ^ k, by rw [mul_comm, hmul]⟩).trans hx_m
    have hsq_pk : x ^ 2 ≡ 1 ^ 2 [MOD p ^ k] := hx_pk'.pow 2
    have hsq_m : x ^ 2 ≡ 1 ^ 2 [MOD m] := by
      have h1 : x ^ 2 ≡ (m - 1) ^ 2 [MOD m] := hx_m'.pow 2
      have h2 : (m - 1) ^ 2 ≡ 1 [MOD m] := by
        have hid : (m - 1) ^ 2 = m * (m - 2) + 1 := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
          ring
        rw [hid, Nat.ModEq, Nat.mul_add_mod]
      exact h1.trans (by simpa using h2)
    have hsq_N : x ^ 2 ≡ 1 ^ 2 [MOD N] := by
      rw [← hmul]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hsq_pk, hsq_m⟩
    have hx_ne_1 : x ≠ 1 := by
      intro hx1
      rw [hx1] at hx_m'
      have h1m : 1 % m = 1 := Nat.mod_eq_of_lt hm1_lt
      have hm1' : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.ModEq, h1m, hm1'] at hx_m'
      omega
    have hadd_ne : (x + 1) % N ≠ 0 := by
      intro h0
      have hdvdN : N ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0
      have hdvdpk : p ^ k ∣ x + 1 := dvd_trans hpk_dvd hdvdN
      have h2 : x + 1 ≡ 2 [MOD p ^ k] := hx_pk'.add_right 1
      have h0' : x + 1 ≡ 0 [MOD p ^ k] := Nat.modEq_zero_iff_dvd.2 hdvdpk
      have h20 : 2 ≡ 0 [MOD p ^ k] := h2.symm.trans h0'
      have : p ^ k ∣ 2 := Nat.modEq_zero_iff_dvd.1 h20
      have : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) this
      omega
    exact ⟨x, 1, hx_lt, hN1, hsq_N, hx_ne_1, hadd_ne⟩

/-- Pair encoding for two binary natural numbers. -/
abbrev encNatPair : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat

/-- **Nontrivial integer factoring** (`FNP` search relation on binary `N`): a bit string `w` is a
solution if `w = encNat d` for a proper factor `1 < d < N`, `d ∣ N`. -/
def NontrivialFactorRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ d : ℕ, w = encNat d ∧ 1 < d ∧ d < N ∧ d ∣ N

/-- **Nontrivial modular square congruence** (`FNP` search relation on binary `N`): a bit string
`w` is a solution if `w = encNatPair (x, y)` with `x < N`, `y < N`, `x ^ 2 % N = y ^ 2 % N`,
`x ≠ y`, and `(x + y) % N ≠ 0`. -/
def SqCongruenceRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ x y : ℕ, w = encNatPair (x, y) ∧ x < N ∧ y < N ∧
    x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0

private theorem length_encNat_le_of_lt {a b : ℕ} (h : a < b) :
    (encNat a).length ≤ (encNat b).length := by
  exact length_encNat_mono h.le

/-- `NontrivialFactorRel` belongs to `FNP encNat`. -/
theorem NontrivialFactorRel_mem_FNP : NontrivialFactorRel ∈ FNP encNat := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w h => ?_⟩,
    fun p =>
      let d := Decoder.nat.decode p.2
      decide (encNat d = p.2) && decide (1 < d) && decide (d < p.1) && decide (p.1 % d = 0),
    ?_, fun N w => ?_⟩
  · rcases h with ⟨d, rfl, -, hlt, -⟩
    simpa only [Polynomial.eval_X] using length_encNat_le_of_lt hlt
  · have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hd : ComputableInPolyTime (fun p : ℕ × List Bool => Decoder.nat.decode p.2)
        (encPair encNat encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
    have henc : ComputableInPolyTime (fun p : ℕ × List Bool => encNat (Decoder.nat.decode p.2))
        (encPair encNat encBits) encBits := (computableInPolyTime_enc encNat).comp hd
    have h1 := decide_eq' henc hw
    have h2 := binary_lt' (const 1) hd
    have h3 := binary_lt' hd hN
    have h4 := decide_eq' (binary_mod' hN hd) (const 0)
    exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4
  · constructor
    · rintro ⟨d, rfl, h1, hlt, hdvd⟩
      dsimp only
      rw [Decoder.nat.decode_enc]
      simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨heq, h1⟩, hlt⟩, hmod⟩ := h
      exact ⟨Decoder.nat.decode w, heq.symm, h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩

/-- `SqCongruenceRel` belongs to `FNP encNat`. -/
theorem SqCongruenceRel_mem_FNP : SqCongruenceRel ∈ FNP encNat := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  refine mem_FNP.mpr ⟨⟨Polynomial.C 3 * Polynomial.X + Polynomial.C 1, fun N w h => ?_⟩,
    fun p =>
      let xy := D.decode p.2
      decide (encNatPair xy = p.2) && decide (xy.1 < p.1) && decide (xy.2 < p.1) &&
        decide (xy.1 * xy.1 % p.1 = xy.2 * xy.2 % p.1) && decide (xy.1 ≠ xy.2) &&
        decide ((xy.1 + xy.2) % p.1 ≠ 0),
    ?_, fun N w => ?_⟩
  · rcases h with ⟨x, y, rfl, hx, hy, -, -, -⟩
    have hx' := length_encNat_le_of_lt hx
    have hy' := length_encNat_le_of_lt hy
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      encNatPair, length_encPair]
    omega
  · have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hD : ComputableInPolyTime (fun p : ℕ × List Bool => D.decode p.2)
        (encPair encNat encBits) encNatPair := D.computableInPolyTime.comp hw
    have hx := hD.fst'
    have hy := hD.snd'
    have henc : ComputableInPolyTime (fun p : ℕ × List Bool => encNatPair (D.decode p.2))
        (encPair encNat encBits) encBits := (computableInPolyTime_enc encNatPair).comp hD
    have hc1 := decide_eq' henc hw
    have hc2 := binary_lt' hx hN
    have hc3 := binary_lt' hy hN
    have hc4 := decide_eq' (binary_mod' (binary_mul' hx hx) hN) (binary_mod' (binary_mul' hy hy) hN)
    have hc5 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide ((D.decode p.2).1 ≠ (D.decode p.2).2))
        (encPair encNat encBits) encBool :=
      (bool_not.comp (decide_eq' hx hy)).of_enc_eq fun p => by
        by_cases h : (D.decode p.2).1 = (D.decode p.2).2 <;> simp [h]
    have hc6 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (((D.decode p.2).1 + (D.decode p.2).2) % p.1 ≠ 0))
        (encPair encNat encBits) encBool :=
      (bool_not.comp (decide_eq' (binary_mod' (binary_add' hx hy) hN) (const 0))).of_enc_eq
        fun p => by
          by_cases h : ((D.decode p.2).1 + (D.decode p.2).2) % p.1 = 0 <;> simp [h]
    exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hc6
  · constructor
    · rintro ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩
      dsimp only
      rw [show encNatPair (x, y) = encPair encNat encNat (x, y) from rfl, D.decode_enc]
      simp [← sq, hx, hy, hsq, hne, hadd]
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨heq, hx⟩, hy⟩, hsq⟩, hne⟩, hadd⟩ := h
      exact ⟨(D.decode w).1, (D.decode w).2, heq.symm, hx, hy,
        by simpa only [sq] using hsq, hne, hadd⟩

/-- **Integer factoring reduces to nontrivial modular square congruences** in polynomial time
under `SearchReducible` on all natural numbers `N : ℕ`. -/
theorem NontrivialFactorRel_searchReducible_SqCongruenceRel :
    SearchReducible encNat encNat NontrivialFactorRel SqCongruenceRel := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  let f : ℕ → ℕ := fun N => if N % 2 = 0 ∧ 2 < N then 9 else N
  let g : ℕ × List Bool → List Bool := fun p =>
    if p.1 % 2 = 0 ∧ 2 < p.1 then encNat 2
    else
      let xy := D.decode p.2
      encNat (factorFromSqCongruence p.1 xy.1 xy.2)
  have hf : ComputableInPolyTime f encNat encNat := by
    unfold f
    have hcond : ComputableInPolyTime (fun N : ℕ => decide (N % 2 = 0 ∧ 2 < N)) encNat encBool :=
      (bool_and' (decide_eq' (binary_mod' id' (const 2)) (const 0))
        (binary_lt' (const 2) id')).of_enc_eq fun N => by
          by_cases h1 : N % 2 = 0 <;> by_cases h2 : 2 < N <;> simp [h1, h2]
    exact hcond.ite_decide (const 9) id'
  have hg : ComputableInPolyTime g (encPair encNat encBits) encBits := by
    unfold g
    have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (p.1 % 2 = 0 ∧ 2 < p.1))
        (encPair encNat encBits) encBool :=
      (bool_and' (decide_eq' (binary_mod' hN (const 2)) (const 0))
        (binary_lt' (const 2) hN)).of_enc_eq fun p => by
          by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : 2 < p.1 <;> simp [h1, h2]
    have hD : ComputableInPolyTime (fun p : ℕ × List Bool => D.decode p.2)
        (encPair encNat encBits) encNatPair := D.computableInPolyTime.comp hw
    have hfac : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          encNat (factorFromSqCongruence p.1 (D.decode p.2).1 (D.decode p.2).2))
        (encPair encNat encBits) encBits :=
      (computableInPolyTime_enc encNat).comp
        (computableInPolyTime_factorFromSqCongruence hN hD.fst' hD.snd')
    exact hcond.ite_decide (const (encNat 2)) hfac
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · rintro N ⟨w, d, rfl, hd1, hdN, hdvd⟩
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · refine ⟨encNatPair (0, 3), 0, 3, rfl, ?_⟩
      simp [f, heven]
    · have hN1 : 1 < N := lt_trans hd1 hdN
      have hodd : N % 2 = 1 := by
        by_contra ho
        have h2 : N % 2 = 0 := by omega
        have : N = 2 := by omega
        subst this
        omega
      have hcomp : ¬ N.Prime := fun hp => by
        rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
      obtain ⟨x, y, hx, hy, hsq, hne, hadd⟩ :=
        exists_nontrivial_sqCongruence_of_odd_composite hN1 hodd hcomp
      exact ⟨encNatPair (x, y), x, y, rfl, by simpa [f, heven] using ⟨hx, hy, hsq, hne, hadd⟩⟩
  · intro N w hw
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · refine ⟨2, by simp [g, heven], by decide, heven.2, Nat.dvd_of_mod_eq_zero heven.1⟩
    · simp only [f, heven, ↓reduceIte] at hw
      obtain ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩ := hw
      have hsub : ¬ x ≡ y [MOD N] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        exact hne
      have hadd' : ¬ x + y ≡ 0 [MOD N] := by
        rw [Nat.ModEq, Nat.zero_mod]
        exact hadd
      obtain ⟨h1, hlt, hdvd⟩ := factorFromSqCongruence_proper hsq hsub hadd'
      refine ⟨factorFromSqCongruence N x y, ?_, h1, hlt, hdvd⟩
      simp only [g, heven, ↓reduceIte]
      rw [show encNatPair (x, y) = encPair encNat encNat (x, y) from rfl, D.decode_enc]

end SquareCongruence

/-! ### : Modular square roots of `-1` and Blum factoring in `PPA` -/

section SqrtNegOnePPA

/-- Canonical half-space representative in `{0, …, (N - 1) / 2}` modulo `N`:
maps `x` to `min x (N - x)` when `x ≤ N`. -/
def halfRep (N x : ℕ) : ℕ :=
  if x ≤ (N - 1) / 2 then x else N - x

/-- Underlying involution on `ℕ` for `N ≡ 1 [MOD 4]`, `1 < N`:
on `v < (N - 1) / 2`, identifies `v` with `x = v + 1 ∈ {1, …, (N - 1) / 2}`, mapping units `x` to
`halfRep N (modInv x N) - 1` and fixing non-units; above `(N - 1) / 2` (which is even), pairs
adjacent even/odd integers `(2k) ↔ (2k + 1)`. -/
def sqrtNegOneInvVal (N v : ℕ) : ℕ :=
  if v < (N - 1) / 2 then
    if Nat.gcd (v + 1) N = 1 then
      halfRep N (BinaryGcd.modInv (v + 1) N) - 1
    else
      v
  else
    if v % 2 = 0 then v + 1 else v - 1

/-- Bit-width `N.bits.length + 1` for the `PPA` involution associated with `N`. -/
def sqrtNegOneWidth (N : ℕ) : ℕ :=
  N.bits.length + 1

/-- Width-preserving involution map on `{0, 1} ^ (sqrtNegOneWidth N)` encoding
`sqrtNegOneInvVal`. -/
def sqrtNegOneInvMap (p : ℕ × List Bool) : List Bool :=
  if p.1 % 4 = 1 ∧ 1 < p.1 then
    binaryWord (sqrtNegOneWidth p.1) (sqrtNegOneInvVal p.1 (binaryValue p.2))
  else
    p.2

/-- Total search problem `SqrtNegOneOrFactor`: for `N ≡ 1 [MOD 4]` with `1 < N`, find a binary
natural `x` that is either a proper factor of `N` (`1 < x < N ∧ x ∣ N`) or a square root of `-1`
modulo `N` (`x < N ∧ (x ^ 2 + 1) % N = 0`); for all other `N`, accept `[]`. -/
def SqrtNegOneOrFactor (N : ℕ) (w : List Bool) : Prop :=
  if N % 4 = 1 ∧ 1 < N then
    ∃ x : ℕ, w = encNat x ∧ ((1 < x ∧ x < N ∧ x ∣ N) ∨ (x < N ∧ (x ^ 2 + 1) % N = 0))
  else
    w = []

private theorem modInv_pos_of_coprime {N x : ℕ} (hN : 1 < N) (hcop : Nat.Coprime x N) :
    0 < BinaryGcd.modInv x N := by
  by_contra h0
  have heq : BinaryGcd.modInv x N = 0 := by omega
  have h1 := BinaryGcd.mul_modInv_modEq_one (by omega : 0 < N) hcop
  rw [heq, mul_zero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hN] at h1
  exact zero_ne_one h1

private theorem halfRep_range {N y : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N)
    (hy0 : 0 < y) (hyN : y < N) :
    1 ≤ halfRep N y ∧ halfRep N y ≤ (N - 1) / 2 := by
  unfold halfRep
  split_ifs with h <;> omega

private theorem sqrtNegOneInvVal_lt {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N)
    (hv : v < 2 ^ sqrtNegOneWidth N) :
    sqrtNegOneInvVal N v < 2 ^ sqrtNegOneWidth N := by
  have hN_lt : N < 2 ^ sqrtNegOneWidth N := by
    have h1 : N < 2 ^ N.bits.length := by
      rw [Nat.size_eq_bits_len]
      exact Nat.lt_size_self N
    calc N < 2 ^ N.bits.length := h1
      _ < 2 ^ (N.bits.length + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hpow_even : 2 ∣ 2 ^ sqrtNegOneWidth N := by
    unfold sqrtNegOneWidth
    rw [pow_succ]
    exact dvd_mul_left 2 _
  unfold sqrtNegOneInvVal
  split_ifs with h1 h2 h3
  · have hcop : Nat.Coprime (v + 1) N := h2
    have hy0 := modInv_pos_of_coprime hN1 hcop
    have hyN := BinaryGcd.modInv_lt (a := v + 1) (by omega : 0 < N)
    have hr := halfRep_range hN4 hN1 hy0 hyN
    omega
  · exact hv
  · rcases hpow_even with ⟨L, hL⟩
    omega
  · omega

private theorem sqrtNegOneInvVal_zero {N : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N 0 = 0 := by
  have hH : 0 < (N - 1) / 2 := by omega
  have h1 : BinaryGcd.modInv 1 N = 1 := by
    have hmod := BinaryGcd.mul_modInv_modEq_one (by omega : 0 < N) (Nat.coprime_one_left N)
    have hlt := BinaryGcd.modInv_lt (a := 1) (by omega : 0 < N)
    rw [one_mul, Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN1] at hmod
    exact hmod
  simp [sqrtNegOneInvVal, hH, h1, halfRep, show 1 ≤ (N - 1) / 2 by omega]

private theorem sqrtNegOneInvVal_invol {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N (sqrtNegOneInvVal N v) = v := by
  have hH_even : (N - 1) / 2 % 2 = 0 := by omega
  unfold sqrtNegOneInvVal
  by_cases hvH : v < (N - 1) / 2
  · simp only [hvH, ↓reduceIte]
    by_cases hgcd : Nat.gcd (v + 1) N = 1
    · simp only [hgcd, ↓reduceIte]
      have hcop : Nat.Coprime (v + 1) N := hgcd
      set x := v + 1
      set y := BinaryGcd.modInv x N
      have hy0 : 0 < y := modInv_pos_of_coprime hN1 hcop
      have hyN : y < N := BinaryGcd.modInv_lt (a := x) (by omega)
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      set z := halfRep N y
      have hz_rng := halfRep_range hN4 hN1 hy0 hyN
      have hz_lt : z - 1 < (N - 1) / 2 := by omega
      have hz_add : z - 1 + 1 = z := Nat.sub_add_cancel hz_rng.1
      have : NeZero N := ⟨by omega⟩
      have hxyZ : (x : ZMod N) * (y : ZMod N) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
        simpa using this
      have hy_cop : Nat.Coprime y N := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdvd1 : Nat.gcd y N ∣ 1 := by
          have h1 : Nat.gcd y N ∣ x * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_left y N) x
          have h2 : Nat.gcd y N ∣ N := Nat.gcd_dvd_right y N
          have hmod : x * y ≡ 1 [MOD Nat.gcd y N] := hxy.of_dvd h2
          rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.1 h1] at hmod
          exact Nat.dvd_of_mod_eq_zero hmod.symm
        exact Nat.eq_one_of_dvd_one hdvd1
      have hz_cop : Nat.Coprime z N := by
        unfold z halfRep
        split_ifs
        · exact hy_cop
        · rw [Nat.coprime_iff_gcd_eq_one]
          apply Nat.eq_one_of_dvd_one
          have h1 := Nat.gcd_dvd_left (N - y) N
          have h2 := Nat.gcd_dvd_right (N - y) N
          have hsub : Nat.gcd (N - y) N ∣ y := by
            have := Nat.dvd_sub h2 h1
            rwa [Nat.sub_sub_self hyN.le] at this
          rw [← hy_cop.gcd_eq_one]
          exact Nat.dvd_gcd hsub h2
      simp only [hz_lt, ↓reduceIte, hz_add, hz_cop.gcd_eq_one]
      set w := BinaryGcd.modInv z N
      have hw0 : 0 < w := modInv_pos_of_coprime hN1 hz_cop
      have hwN : w < N := BinaryGcd.modInv_lt (a := z) (by omega)
      have hzwZ : (z : ZMod N) * (w : ZMod N) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff (z * w) 1 N).2
          (BinaryGcd.mul_modInv_modEq_one (by omega) hz_cop)
        simpa using this
      have hxN : x < N := by omega
      have hw_eq : halfRep N w = x := by
        by_cases hyH : y ≤ (N - 1) / 2
        · have hz_eq : z = y := by simp [z, halfRep, hyH]
          rw [hz_eq] at hzwZ
          have hwxZ : (w : ZMod N) = (x : ZMod N) := by
            calc (w : ZMod N) = 1 * (w : ZMod N) := (one_mul _).symm
              _ = ((x : ZMod N) * (y : ZMod N)) * (w : ZMod N) := by rw [hxyZ]
              _ = (x : ZMod N) * ((y : ZMod N) * (w : ZMod N)) := by ring
              _ = (x : ZMod N) * 1 := by rw [hzwZ]
              _ = (x : ZMod N) := mul_one _
          have hwx : w = x := by
            have := (ZMod.natCast_eq_natCast_iff w x N).1 hwxZ
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hwN, Nat.mod_eq_of_lt hxN] at this
          simp [hwx, halfRep, show x ≤ (N - 1) / 2 by omega]
        · have hz_eq : z = N - y := by simp [z, halfRep, hyH]
          have hzZ : (z : ZMod N) = -(y : ZMod N) := by
            rw [hz_eq, Nat.cast_sub hyN.le, ZMod.natCast_self, zero_sub]
          rw [hzZ] at hzwZ
          have hwxZ : (w : ZMod N) = ((N - x : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hxN.le, ZMod.natCast_self, zero_sub]
            calc (w : ZMod N) = 1 * (w : ZMod N) := (one_mul _).symm
              _ = ((x : ZMod N) * (y : ZMod N)) * (w : ZMod N) := by rw [hxyZ]
              _ = -(x : ZMod N) * (-(y : ZMod N) * (w : ZMod N)) := by ring
              _ = -(x : ZMod N) * 1 := by rw [hzwZ]
              _ = -(x : ZMod N) := mul_one _
          have hwx : w = N - x := by
            have := (ZMod.natCast_eq_natCast_iff w (N - x) N).1 hwxZ
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hwN, Nat.mod_eq_of_lt (by omega : N - x < N)] at this
          have hgt : ¬ N - x ≤ (N - 1) / 2 := by omega
          simp [hwx, halfRep, hgt, Nat.sub_sub_self hxN.le]
      rw [hw_eq]
      omega
    · simp [hvH, hgcd]
  · simp only [hvH, ↓reduceIte]
    by_cases hv2 : v % 2 = 0
    · have h1 : ¬ v + 1 < (N - 1) / 2 := by omega
      have h2 : (v + 1) % 2 ≠ 0 := by omega
      simp [hv2, h1, h2]
    · have h1 : ¬ v - 1 < (N - 1) / 2 := by omega
      have h2 : (v - 1) % 2 = 0 := by omega
      simp [hv2, h1, h2]
      omega

/-- Recovery map extracting a proper factor or a square root of `-1` from a `lonelyRel` witness of
`sqrtNegOneInvMap`. -/
def sqrtNegOneRecover (p : ℕ × List Bool) : List Bool :=
  let N := p.1
  if N % 4 = 1 ∧ 1 < N then
    let x := binaryValue p.2 + 1
    let g := Nat.gcd x N
    if g ≠ 1 then
      encNat g
    else if BinaryGcd.modInv x N = x then
      encNat (Nat.gcd (x + 1) N)
    else
      encNat x
  else
    []

theorem length_sqrtNegOneInvMap {N : ℕ} {u : List Bool} (hu : u.length = sqrtNegOneWidth N) :
    (sqrtNegOneInvMap (N, u)).length = sqrtNegOneWidth N := by
  unfold sqrtNegOneInvMap
  split_ifs with h
  · exact length_binaryWord (sqrtNegOneInvVal_lt h.1 h.2 (hu ▸ binaryValue_lt_two_pow u))
  · exact hu

/-- Soundness of the `PPA` involution reduction for `SqrtNegOneOrFactor`. -/
theorem sqrtNegOneOrFactor_of_lonelyRel {N : ℕ} {u : List Bool}
    (hu : lonelyRel sqrtNegOneWidth sqrtNegOneInvMap N u) :
    SqrtNegOneOrFactor N (sqrtNegOneRecover (N, u)) := by
  unfold SqrtNegOneOrFactor sqrtNegOneRecover
  by_cases hN : N % 4 = 1 ∧ 1 < N
  · simp only [hN]
    obtain ⟨hulen, hlon⟩ := hu
    set v := binaryValue u
    have hv_lt : v < 2 ^ sqrtNegOneWidth N := hulen ▸ binaryValue_lt_two_pow u
    have hmap_eq (w : List Bool) (hw : w.length = sqrtNegOneWidth N) :
        sqrtNegOneInvMap (N, w) =
          binaryWord (sqrtNegOneWidth N) (sqrtNegOneInvVal N (binaryValue w)) := by
      simp [sqrtNegOneInvMap, hN]
    have hmap_zero : sqrtNegOneInvMap (N, zeroVertex (sqrtNegOneWidth N)) =
        zeroVertex (sqrtNegOneWidth N) := by
      rw [hmap_eq _ (length_zeroVertex _)]
      have hzv := binaryValue_zeroVertex (sqrtNegOneWidth N)
      rw [hzv, sqrtNegOneInvVal_zero hN.1 hN.2]
      exact binaryValue_injective_of_length_eq
        ((length_binaryWord (Nat.two_pow_pos _)).trans (length_zeroVertex _).symm)
        (by rw [binaryValue_binaryWord, hzv])
    have hu_ne_zero : u ≠ zeroVertex (sqrtNegOneWidth N) := by
      rintro rfl
      simp [isLonelyPartner, hmap_zero] at hlon
    have hv_ne_zero : v ≠ 0 := by
      intro hv0
      apply hu_ne_zero
      apply binaryValue_injective_of_length_eq (hulen.trans (length_zeroVertex _).symm)
      rw [binaryValue_zeroVertex]
      exact hv0
    have hmap_invol : sqrtNegOneInvMap (N, sqrtNegOneInvMap (N, u)) = u := by
      have hl1 := length_sqrtNegOneInvMap hulen
      rw [hmap_eq _ hl1, hmap_eq _ hulen, binaryValue_binaryWord,
        sqrtNegOneInvVal_invol hN.1 hN.2]
      exact binaryValue_injective_of_length_eq
        ((length_binaryWord hv_lt).trans hulen.symm)
        (by rw [binaryValue_binaryWord])
    have hnot_partner : isLonelyPartner sqrtNegOneInvMap N u = false := by
      simpa [hu_ne_zero] using hlon
    have hu_fix : sqrtNegOneInvMap (N, u) = u := by
      unfold isLonelyPartner at hnot_partner
      simp only [decide_eq_false_iff_not, not_and_or, not_not] at hnot_partner
      exact hnot_partner.resolve_right (not_not.mpr hmap_invol)
    have hv_fix : sqrtNegOneInvVal N v = v := by
      have := congrArg binaryValue (hmap_eq u hulen ▸ hu_fix)
      simpa only [binaryValue_binaryWord] using this
    have hv_lt_H : v < (N - 1) / 2 := by
      by_contra hge
      unfold sqrtNegOneInvVal at hv_fix
      simp only [hge, ↓reduceIte] at hv_fix
      split_ifs at hv_fix <;> omega
    set x := v + 1
    have hx2 : 2 ≤ x := by omega
    have hxH : x ≤ (N - 1) / 2 := by omega
    have hxN : x < N := by omega
    by_cases hgcd : Nat.gcd x N ≠ 1
    · rw [ite_eq_left hgcd]
      have hpos : 0 < Nat.gcd x N := Nat.gcd_pos_of_pos_left N (by omega)
      have hle : Nat.gcd x N ≤ x := Nat.gcd_le_left N (by omega)
      exact ⟨Nat.gcd x N, rfl, Or.inl ⟨by omega, lt_of_le_of_lt hle hxN, Nat.gcd_dvd_right x N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime x N := not_not.mp hgcd
      set y := BinaryGcd.modInv x N
      have hy0 : 0 < y := modInv_pos_of_coprime hN.2 hcop
      have hyN : y < N := BinaryGcd.modInv_lt (a := x) (by omega)
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      have hhalf_eq : halfRep N y = x := by
        unfold sqrtNegOneInvVal at hv_fix
        rw [ite_eq_left hv_lt_H, ite_eq_left (show Nat.gcd (v + 1) N = 1 from hcop.gcd_eq_one)]
          at hv_fix
        change halfRep N y - 1 = v at hv_fix
        have hr := halfRep_range hN.1 hN.2 hy0 hyN
        omega
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]
        rw [hyx, ← sq] at hxy
        have hone : ¬ x ≡ 1 [MOD N] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hN.2]; omega
        have hneg : ¬ x + 1 ≡ 0 [MOD N] := by
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : x + 1 < N)]; omega
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one hxy hone hneg
        exact ⟨Nat.gcd (x + 1) N, rfl, Or.inl ⟨h1, hlt, Nat.gcd_dvd_right (x + 1) N⟩⟩
      · rw [ite_eq_right hyx]
        have hy_gt : ¬ y ≤ (N - 1) / 2 := by
          intro hle
          simp only [halfRep, hle, ↓reduceIte] at hhalf_eq
          exact hyx hhalf_eq
        have hy_val : y = N - x := by
          simp only [halfRep, hy_gt, ↓reduceIte] at hhalf_eq
          omega
        have hsq_neg : (x ^ 2 + 1) % N = 0 := by
          have : NeZero N := ⟨by omega⟩
          have hxyZ : (x : ZMod N) * (y : ZMod N) = 1 := by
            have := (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
            simpa using this
          rw [hy_val, Nat.cast_sub hxN.le, ZMod.natCast_self, zero_sub] at hxyZ
          have hzero : ((x ^ 2 + 1 : ℕ) : ZMod N) = 0 := by
            push_cast
            calc (x : ZMod N) ^ 2 + 1 = -((x : ZMod N) * -(x : ZMod N)) + 1 := by ring
              _ = -1 + 1 := by rw [hxyZ]
              _ = 0 := by ring
          exact Nat.dvd_iff_mod_eq_zero.1 ((ZMod.natCast_eq_zero_iff (x ^ 2 + 1) N).1 hzero)
        exact ⟨x, rfl, Or.inr ⟨hxN, hsq_neg⟩⟩
  · simp [hN]

/-- `SqrtNegOneOrFactor` belongs to `FNP encNat`. -/
theorem SqrtNegOneOrFactor_mem_FNP : SqrtNegOneOrFactor ∈ FNP encNat := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w h => ?_⟩,
    fun p =>
      if p.1 % 4 = 1 ∧ 1 < p.1 then
        let x := Decoder.nat.decode p.2
        decide (encNat x = p.2) &&
          ((decide (1 < x) && decide (x < p.1) && decide (p.1 % x = 0)) ||
            (decide (x < p.1) && decide ((x * x + 1) % p.1 = 0)))
      else
        decide (p.2 = []),
    ?_, fun N w => ?_⟩
  · unfold SqrtNegOneOrFactor at h
    split_ifs at h with hN
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨hlt, -⟩⟩ <;>
        simpa only [Polynomial.eval_X] using length_encNat_le_of_lt hlt
    · simp [h]
  · have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (p.1 % 4 = 1 ∧ 1 < p.1))
        (encPair encNat encBits) encBool :=
      (bool_and' (decide_eq' (binary_mod' hN (const 4)) (const 1))
        (binary_lt' (const 1) hN)).of_enc_eq fun p => by
          by_cases h1 : p.1 % 4 = 1 <;> by_cases h2 : 1 < p.1 <;> simp [h1, h2]
    have hx : ComputableInPolyTime (fun p : ℕ × List Bool => Decoder.nat.decode p.2)
        (encPair encNat encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
    have henc : ComputableInPolyTime (fun p : ℕ × List Bool => encNat (Decoder.nat.decode p.2))
        (encPair encNat encBits) encBits := (computableInPolyTime_enc encNat).comp hx
    have hbranch1 : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          decide (encNat (Decoder.nat.decode p.2) = p.2) &&
            ((decide (1 < Decoder.nat.decode p.2) && decide (Decoder.nat.decode p.2 < p.1) &&
                decide (p.1 % Decoder.nat.decode p.2 = 0)) ||
              (decide (Decoder.nat.decode p.2 < p.1) &&
                decide ((Decoder.nat.decode p.2 * Decoder.nat.decode p.2 + 1) % p.1 = 0))))
        (encPair encNat encBits) encBool :=
      bool_and' (decide_eq' henc hw)
        (bool_or'
          (bool_and' (bool_and' (binary_lt' (const 1) hx) (binary_lt' hx hN))
            (decide_eq' (binary_mod' hN hx) (const 0)))
          (bool_and' (binary_lt' hx hN)
            (decide_eq' (binary_mod' (binary_add' (binary_mul' hx hx) (const 1)) hN) (const 0))))
    exact hcond.ite_decide hbranch1 (decide_eq' hw (const []))
  · dsimp only
    by_cases hN : N % 4 = 1 ∧ 1 < N
    · rw [SqrtNegOneOrFactor, ite_eq_left hN, ite_eq_left hN]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨hlt, hsq⟩⟩
        · rw [Decoder.nat.decode_enc]
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · rw [Decoder.nat.decode_enc]
          simp [← sq, hlt, hsq]
      · intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, ⟨⟨h1, hlt⟩, hmod⟩ | ⟨hlt, hsq⟩⟩ := h
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inr ⟨hlt, by simpa only [sq] using hsq⟩⟩
    · rw [SqrtNegOneOrFactor, ite_eq_right hN, ite_eq_right hN]
      simp

/-- **`SqrtNegOneOrFactor ∈ PPA`**: finding either a proper factor of `N` or a square root of `-1`
modulo `N` (for `N ≡ 1 [MOD 4]`) belongs to `PPA` via the half-space modular-inverse involution. -/
theorem SqrtNegOneOrFactor_mem_PPA : SqrtNegOneOrFactor ∈ PPA encNat := by
  have hw_pt : ComputableInPolyTime sqrtNegOneWidth encNat encUnary := by
    unfold sqrtNegOneWidth
    exact unary_add' (computableInPolyTime_bitsLen id') (const 1)
  have hfst := fst encNat encBits
  have hsnd := snd encNat encBits
  have hv : ComputableInPolyTime (fun p : ℕ × List Bool => binaryValue p.2)
      (encPair encNat encBits) encNat := bitsBinaryValue.comp hsnd
  have hH : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1 - 1) / 2)
      (encPair encNat encBits) encNat := binary_div' (binary_sub' hfst (const 1)) (const 2)
  have hval_pt :
      ComputableInPolyTime (fun p : ℕ × List Bool => sqrtNegOneInvVal p.1 (binaryValue p.2))
        (encPair encNat encBits) encNat := by
    unfold sqrtNegOneInvVal halfRep
    have hv1 := binary_add' hv (const 1)
    have hinv := binary_modInv' hv1 hfst
    have hhalf := (binary_le' hinv hH).ite_decide hinv (binary_sub' hfst hinv)
    have hbranch1 := (decide_eq' (binary_gcd' hv1 hfst) (const 1)).ite_decide
      (binary_sub' hhalf (const 1)) hv
    have hbranch2 := (decide_eq' (binary_mod' hv (const 2)) (const 0)).ite_decide
      hv1 (binary_sub' hv (const 1))
    exact (binary_lt' hv hH).ite_decide hbranch1 hbranch2
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (p.1 % 4 = 1 ∧ 1 < p.1))
      (encPair encNat encBits) encBool :=
    (bool_and' (decide_eq' (binary_mod' hfst (const 4)) (const 1))
      (binary_lt' (const 1) hfst)).of_enc_eq fun p => by
        by_cases h1 : p.1 % 4 = 1 <;> by_cases h2 : 1 < p.1 <;> simp [h1, h2]
  have hmap_pt : ComputableInPolyTime sqrtNegOneInvMap (encPair encNat encBits) encBits := by
    unfold sqrtNegOneInvMap
    exact hcond.ite_decide
      (computableInPolyTime_binaryWord (hw_pt.comp hfst) hval_pt) hsnd
  have hrec_pt : ComputableInPolyTime sqrtNegOneRecover (encPair encNat encBits) encBits := by
    unfold sqrtNegOneRecover
    have hx := binary_add' hv (const 1)
    have hg := binary_gcd' hx hfst
    have hne1 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (Nat.gcd (binaryValue p.2 + 1) p.1 ≠ 1))
        (encPair encNat encBits) encBool :=
      (bool_not.comp (decide_eq' hg (const 1))).of_enc_eq fun p => by
        by_cases h : Nat.gcd (binaryValue p.2 + 1) p.1 = 1 <;> simp [h]
    have hinv_eq := decide_eq' (binary_modInv' hx hfst) hx
    have henc_g := (computableInPolyTime_enc encNat).comp hg
    have henc_x1 :=
      (computableInPolyTime_enc encNat).comp (binary_gcd' (binary_add' hx (const 1)) hfst)
    have henc_x := (computableInPolyTime_enc encNat).comp hx
    exact hcond.ite_decide (hne1.ite_decide henc_g (hinv_eq.ite_decide henc_x1 henc_x)) (const [])
  have hpos : ∀ N, 1 ≤ sqrtNegOneWidth N := fun _ => Nat.succ_pos _
  have hlen : PreservesWidth sqrtNegOneWidth sqrtNegOneInvMap :=
    fun _ _ hu => length_sqrtNegOneInvMap hu
  have hred : SearchReducible encNat encNat SqrtNegOneOrFactor
      (lonelyRel sqrtNegOneWidth sqrtNegOneInvMap) :=
    .of_isTotalSearch (isTotalSearch_lonelyRel hpos hlen) id' hrec_pt
      fun _ _ hu => sqrtNegOneOrFactor_of_lonelyRel hu
  exact mem_PPA_iff_lonely.mpr
    ⟨SqrtNegOneOrFactor_mem_FNP, sqrtNegOneWidth, sqrtNegOneInvMap,
      hw_pt, hmap_pt, hpos, hlen, hred⟩

/-- For any prime `p ≡ 1 [MOD 4]`, every solution of `SqrtNegOneOrFactor p` is a square root of
`-1` modulo `p`. -/
theorem SqrtNegOneOrFactor_sqrtNegOne_of_prime {p : ℕ} {w : List Bool}
    (hp : p.Prime) (hp1 : p % 4 = 1) (hw : SqrtNegOneOrFactor p w) :
    ∃ x : ℕ, w = encNat x ∧ x < p ∧ (x ^ 2 + 1) % p = 0 := by
  have hcond : p % 4 = 1 ∧ 1 < p := ⟨hp1, hp.one_lt⟩
  simp only [SqrtNegOneOrFactor, hcond] at hw
  obtain ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | hsq⟩ := hw
  · rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
  · exact ⟨x, rfl, hsq⟩

/-- Every prime `p ≡ 1 [MOD 4]` has a square root of `-1` modulo `p`, witnessed directly by the
totality of `SqrtNegOneOrFactor ∈ PPA`. -/
theorem exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ x : ℕ, x < p ∧ (x ^ 2 + 1) % p = 0 := by
  obtain ⟨w, hw⟩ := (PPA_subset_TFNP SqrtNegOneOrFactor_mem_PPA).2 p
  obtain ⟨x, -, hx⟩ := SqrtNegOneOrFactor_sqrtNegOne_of_prime hp hp1 hw
  exact ⟨x, hx⟩

/-- If `N ≡ 1 [MOD 4]` is divisible by a prime `q ≡ 3 [MOD 4]`, then `-1` has no square root modulo
`N`, so every solution of the `PPA` problem `SqrtNegOneOrFactor N` is a proper factor of `N`. -/
theorem SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three {N q : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hq : q.Prime) (hq3 : q % 4 = 3) (hqN : q ∣ N)
    (hw : SqrtNegOneOrFactor N w) : NontrivialFactorRel N w := by
  simp only [SqrtNegOneOrFactor, hN4, hN1, and_self, ↓reduceIte] at hw
  obtain ⟨x, rfl, hfac | ⟨-, hsq⟩⟩ := hw
  · exact ⟨x, rfl, hfac⟩
  · exfalso
    have : Fact q.Prime := ⟨hq⟩
    have hq_dvd : q ∣ x ^ 2 + 1 := dvd_trans hqN (Nat.dvd_of_mod_eq_zero hsq)
    have hxZ : (x : ZMod q) ^ 2 = -1 := by
      have h0 : ((x ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) q).2 hq_dvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hex : IsSquare (-1 : ZMod q) := ⟨(x : ZMod q), by rw [← sq, hxZ]⟩
    have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 hex
    exact hne3 hq3

/-- **Deterministic `PPA` witness for Blum integer factoring**: for any Blum modulus `N = p * q`
(`p, q` primes with `p ≡ q ≡ 3 [MOD 4]`), every solution of `SqrtNegOneOrFactor (p * q)` encodes
either `p` or `q`. -/
theorem SqrtNegOneOrFactor_factor_of_blum {p q : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hw : SqrtNegOneOrFactor (p * q) w) : w = encNat p ∨ w = encNat q := by
  have hN4 : p * q % 4 = 1 := by
    rw [Nat.mul_mod, hp3, hq3]
  have hN1 : 1 < p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  obtain ⟨d, rfl, hd1, hdN, hdvd⟩ :=
    SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three hN4 hN1 hp hp3 (dvd_mul_right p q) hw
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by
    by_contra hk_le
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · rw [mul_one] at hk; omega
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end SqrtNegOnePPA

/-! ### : Modular exponentiation collisions, order halving, and factoring in `PPP` -/

section OrderFactorPPP

/-- Encoding of a tagged witness `(isFactor, value)` for `FactorOrOrderWitness`. -/
abbrev encOrderWitness : (Bool × ℕ) ↪ List Bool := encPair encBool encNat

/-- Bit-width `N.bits.length` of the pigeonhole map for modular exponentiation modulo `N`. -/
def powModPigeonWidth (p : ℕ × ℕ) : ℕ := p.1.bits.length

/-- Pigeonhole map on `{0, 1} ^ (N.bits.length)` mapping `u` to `g ^ (binaryValue u) % N`. -/
def powModPigeonMap : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), u) =>
    if 1 < N then binaryWord N.bits.length (powMod N g (binaryValue u)) else u

/-- Total search problem `OrderMultipleOrFactor`: given `(N, g)` with `1 < N` and `0 < g < N`,
find a binary natural `x` that is either a proper factor of `N` or a positive exponent
`0 < x < 2 ^ N.bits.length` with `g ^ x % N = 1`; for other pairs, accept `[]`. -/
def OrderMultipleOrFactor (p : ℕ × ℕ) (w : List Bool) : Prop :=
  if 1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 then
    ∃ x : ℕ, w = encNat x ∧
      ((1 < x ∧ x < p.1 ∧ x ∣ p.1) ∨
        (0 < x ∧ x < 2 ^ p.1.bits.length ∧ powMod p.1 p.2 x = 1))
  else
    w = []

private theorem length_powModPigeonMap {p : ℕ × ℕ} {u : List Bool}
    (hu : u.length = powModPigeonWidth p) :
    (powModPigeonMap (p, u)).length = powModPigeonWidth p := by
  unfold powModPigeonWidth at hu ⊢
  unfold powModPigeonMap
  dsimp only
  split_ifs with hN
  · have hlt : powMod p.1 p.2 (binaryValue u) < 2 ^ p.1.bits.length := by
      rw [powMod_of_ne_zero (by omega)]
      exact lt_trans (Nat.mod_lt _ (by omega))
        (by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self p.1)
    exact length_binaryWord hlt
  · exact hu

/-- Recovery map extracting a proper factor or a positive order multiple from a `pigeonRel`
collision of `powModPigeonMap`. -/
def orderMultipleRecover : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), w) =>
    if 1 < N ∧ 0 < g ∧ g < N then
      if Nat.gcd g N ≠ 1 then
        encNat (Nat.gcd g N)
      else
        let k := N.bits.length
        let x := binaryValue (w.take k)
        let y := binaryValue (w.drop k)
        encNat (if x < y then y - x else x - y)
    else
      []

/-- Soundness of the pigeonhole collision reduction for `OrderMultipleOrFactor`. -/
theorem orderMultipleOrFactor_of_pigeonRel {p : ℕ × ℕ} {w : List Bool}
    (hw : pigeonRel powModPigeonWidth powModPigeonMap p w) :
    OrderMultipleOrFactor p (orderMultipleRecover (p, w)) := by
  obtain ⟨N, g⟩ := p
  unfold OrderMultipleOrFactor orderMultipleRecover
  dsimp only
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte]
    by_cases hgcd : Nat.gcd g N ≠ 1
    · rw [ite_eq_left hgcd]
      have hpos : 0 < Nat.gcd g N := Nat.gcd_pos_of_pos_left N hg0
      have hle : Nat.gcd g N ≤ g := Nat.gcd_le_left N hg0
      exact ⟨Nat.gcd g N, rfl, Or.inl ⟨by omega, lt_of_le_of_lt hle hgN, Nat.gcd_dvd_right g N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime g N := not_not.mp hgcd
      obtain ⟨hwlen, hsol⟩ := hw
      set k := N.bits.length
      change w.length = 2 * k at hwlen
      set u := w.take k
      set v := w.drop k
      have hu_len : u.length = k := by simp only [u, List.length_take, hwlen]; omega
      have hv_len : v.length = k := by simp only [v, List.length_drop, hwlen]; omega
      set x := binaryValue u
      set y := binaryValue v
      have hx_lt : x < 2 ^ k := hu_len ▸ binaryValue_lt_two_pow u
      have hy_lt : y < 2 ^ k := hv_len ▸ binaryValue_lt_two_pow v
      rcases hsol with hzero | ⟨huv_ne, hcoll⟩
      · exfalso
        have hval := congrArg binaryValue hzero
        simp only [powModPigeonMap, powModPigeonWidth, hN1, ↓reduceIte, binaryValue_binaryWord,
          binaryValue_zeroVertex, powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        have hdvd : N ∣ g ^ x := Nat.dvd_of_mod_eq_zero hval
        have hcop_pow : Nat.Coprime (g ^ x) N := hcop.pow_left x
        have hdvd1 : N ∣ 1 := by
          have := Nat.dvd_gcd hdvd (dvd_refl N)
          rwa [hcop_pow.gcd_eq_one] at this
        have := Nat.le_of_dvd (by decide) hdvd1
        omega
      · have hxy_ne : x ≠ y := fun heq =>
          huv_ne (binaryValue_injective_of_length_eq (hu_len.trans hv_len.symm) heq)
        have hval := congrArg binaryValue hcoll
        simp only [powModPigeonMap, hN1, ↓reduceIte, binaryValue_binaryWord,
          powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        set e := if x < y then y - x else x - y
        have he_pos : 0 < e := by unfold e; split_ifs <;> omega
        have he_lt : e < 2 ^ k := by unfold e; split_ifs <;> omega
        have hmod : g ^ e ≡ 1 [MOD N] := by
          unfold e
          split_ifs with hlt
          · have hmul : g ^ x * g ^ (y - x) ≡ g ^ x * 1 [MOD N] := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
              exact hval.symm
            exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left x).symm.gcd_eq_one hmul
          · have hgt : y < x := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hxy_ne.symm
            have hmul : g ^ y * g ^ (x - y) ≡ g ^ y * 1 [MOD N] := by
              rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]
              exact hval
            exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left y).symm.gcd_eq_one hmul
        have hpow_one : powMod N g e = 1 := by
          rw [powMod_of_ne_zero (by omega)]
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hN1] using hmod
        exact ⟨e, rfl, Or.inr ⟨he_pos, he_lt, hpow_one⟩⟩
  · simp [hvalid]

/-- `OrderMultipleOrFactor` belongs to `FNP encNatPair`. -/
theorem OrderMultipleOrFactor_mem_FNP : OrderMultipleOrFactor ∈ FNP encNatPair := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun p w h => ?_⟩,
    fun q =>
      let N := q.1.1
      let g := q.1.2
      if 1 < N ∧ 0 < g ∧ g < N then
        let x := Decoder.nat.decode q.2
        decide (encNat x = q.2) &&
          ((decide (1 < x) && decide (x < N) && decide (N % x = 0)) ||
            (decide (0 < x) && decide (x.bits.length ≤ N.bits.length) &&
              decide (powMod N g x = 1)))
      else
        decide (q.2 = []),
    ?_, fun p w => ?_⟩
  · unfold OrderMultipleOrFactor at h
    split_ifs at h with hv
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨-, hlt, -⟩⟩
      · have h1 := length_encNat_le_of_lt hlt
        simp only [Polynomial.eval_X, encNatPair, length_encPair]
        omega
      · have h1 : (encNat x).length ≤ p.1.bits.length := by
          simp only [encNat_apply]
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le.2 hlt
        simp only [Polynomial.eval_X, encNatPair, length_encPair, encNat_apply] at h1 ⊢
        omega
    · simp [h]
  · have hP := fst encNatPair encBits
    have hN := hP.fst'
    have hg := hP.snd'
    have hw := snd encNatPair encBits
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide (1 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1))
        (encPair encNatPair encBits) encBool :=
      (bool_and' (binary_lt' (const 1) hN)
        (bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hN))).of_enc_eq fun q => by
          by_cases h1 : 1 < q.1.1 <;> by_cases h2 : 0 < q.1.2 <;> by_cases h3 : q.1.2 < q.1.1 <;>
            simp [h1, h2, h3]
    have hx : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => Decoder.nat.decode q.2)
        (encPair encNatPair encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
    have henc : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => encNat (Decoder.nat.decode q.2))
        (encPair encNatPair encBits) encBits := (computableInPolyTime_enc encNat).comp hx
    have hpow := computableInPolyTime_powMod hN hg hx
    have hbl_le : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool =>
          decide ((Decoder.nat.decode q.2).bits.length ≤ q.1.1.bits.length))
        (encPair encNatPair encBits) encBool :=
      unary_le.comp ((computableInPolyTime_bitsLen hx).prod (computableInPolyTime_bitsLen hN))
    have hbranch : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool =>
          decide (encNat (Decoder.nat.decode q.2) = q.2) &&
            ((decide (1 < Decoder.nat.decode q.2) && decide (Decoder.nat.decode q.2 < q.1.1) &&
                decide (q.1.1 % Decoder.nat.decode q.2 = 0)) ||
              (decide (0 < Decoder.nat.decode q.2) &&
                decide ((Decoder.nat.decode q.2).bits.length ≤ q.1.1.bits.length) &&
                decide (powMod q.1.1 q.1.2 (Decoder.nat.decode q.2) = 1))))
        (encPair encNatPair encBits) encBool :=
      bool_and' (decide_eq' henc hw)
        (bool_or'
          (bool_and' (bool_and' (binary_lt' (const 1) hx) (binary_lt' hx hN))
            (decide_eq' (binary_mod' hN hx) (const 0)))
          (bool_and' (bool_and' (binary_lt' (const 0) hx) hbl_le)
            (decide_eq' hpow (const 1))))
    exact hcond.ite_decide hbranch (decide_eq' hw (const []))
  · obtain ⟨N, g⟩ := p
    dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [OrderMultipleOrFactor, ite_eq_left hv, ite_eq_left hv]
      have hbits_iff (x : ℕ) : x.bits.length ≤ N.bits.length ↔ x < 2 ^ N.bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_le]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨h0, hlt, hpow⟩⟩
        · rw [Decoder.nat.decode_enc]
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · rw [Decoder.nat.decode_enc]
          simp [h0, (hbits_iff x).2 hlt, hpow]
      · intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, ⟨⟨h1, hlt⟩, hmod⟩ | ⟨⟨h0, hlen⟩, hpow⟩⟩ := h
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inr ⟨h0, (hbits_iff _).1 hlen, hpow⟩⟩
    · rw [OrderMultipleOrFactor, ite_eq_right hv, ite_eq_right hv]
      simp

/-- **`OrderMultipleOrFactor ∈ PPP`**: finding either a proper factor of `N` or a positive
multiple of the multiplicative order of `g` modulo `N` is in `PPP`. -/
theorem OrderMultipleOrFactor_mem_PPP : OrderMultipleOrFactor ∈ PPP encNatPair := by
  have hw_pt : ComputableInPolyTime powModPigeonWidth encNatPair encUnary :=
    computableInPolyTime_bitsLen (fst encNat encNat)
  have hP := fst encNatPair encBits
  have hN := hP.fst'
  have hg := hP.snd'
  have hu := snd encNatPair encBits
  have hmap_pt : ComputableInPolyTime powModPigeonMap (encPair encNatPair encBits) encBits := by
    refine ((binary_lt' (const 1) hN).ite_decide
      (computableInPolyTime_binaryWord (computableInPolyTime_bitsLen hN)
        (computableInPolyTime_powMod hN hg (bitsBinaryValue.comp hu))) hu).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, u⟩
    rfl
  have hrec_pt :
      ComputableInPolyTime orderMultipleRecover (encPair encNatPair encBits) encBits := by
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide (1 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1))
        (encPair encNatPair encBits) encBool :=
      (bool_and' (binary_lt' (const 1) hN)
        (bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hN))).of_enc_eq fun q => by
          by_cases h1 : 1 < q.1.1 <;> by_cases h2 : 0 < q.1.2 <;> by_cases h3 : q.1.2 < q.1.1 <;>
            simp [h1, h2, h3]
    have hgcd := binary_gcd' hg hN
    have hne1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide (Nat.gcd q.1.2 q.1.1 ≠ 1))
        (encPair encNatPair encBits) encBool :=
      (bool_not.comp (decide_eq' hgcd (const 1))).of_enc_eq fun q => by
        by_cases h : Nat.gcd q.1.2 q.1.1 = 1 <;> simp [h]
    have hk := computableInPolyTime_bitsLen hN
    have htake : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.2.take q.1.1.bits.length)
        (encPair encNatPair encBits) encBits := by fun_prop
    have hdrop : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.2.drop q.1.1.bits.length)
        (encPair encNatPair encBits) encBits := by fun_prop
    have hx := bitsBinaryValue.comp htake
    have hy := bitsBinaryValue.comp hdrop
    have hdiff := (binary_lt' hx hy).ite_decide (binary_sub' hy hx) (binary_sub' hx hy)
    refine (hcond.ite_decide
      (hne1.ite_decide ((computableInPolyTime_enc encNat).comp hgcd)
        ((computableInPolyTime_enc encNat).comp hdiff))
      (const [])).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, w⟩
    rfl
  have hlen : PreservesWidth powModPigeonWidth powModPigeonMap :=
    fun _ _ hu => length_powModPigeonMap hu
  exact mem_PPP.mpr ⟨OrderMultipleOrFactor_mem_FNP, powModPigeonWidth, powModPigeonMap, hw_pt,
    hmap_pt, hlen, .of_isTotalSearch (isTotalSearch_pigeonRel hlen) id' hrec_pt
      fun _ _ hw => orderMultipleOrFactor_of_pigeonRel hw⟩

/-! #### Dyadic order halving and `FactorOrOrderWitness ∈ PPP` -/

/-- One halving step stripping a factor of `2` when even. -/
def stripTwoStep (e : ℕ) : ℕ :=
  if e % 2 = 0 then e / 2 else e

/-- The odd part of `e`, computed by `e.size` iterations of `stripTwoStep`. -/
def oddPart (e : ℕ) : ℕ :=
  stripTwoStep^[e.size] e

private theorem stripTwoStep_le (e : ℕ) : stripTwoStep e ≤ e := by
  unfold stripTwoStep; split_ifs <;> omega

private theorem iterate_stripTwoStep_inv (e i : ℕ) :
    (stripTwoStep^[i] e) ∣ e ∧
      ((stripTwoStep^[i] e) % 2 = 1 ∨ 2 ^ i * (stripTwoStep^[i] e) = e) := by
  induction i with
  | zero => exact ⟨dvd_refl e, Or.inr (by simp)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hdvd, hpart⟩ := ih
    set x := stripTwoStep^[i] e
    unfold stripTwoStep
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte]
      have h2x : 2 * (x / 2) = x := by omega
      refine ⟨dvd_trans ⟨2, by omega⟩ hdvd, Or.inr ?_⟩
      rcases hpart with hodd | heq
      · omega
      · rw [pow_succ, mul_assoc, h2x, heq]
    · simp only [hx, ↓reduceIte]
      exact ⟨hdvd, Or.inl (by omega)⟩

theorem oddPart_dvd (e : ℕ) : oddPart e ∣ e :=
  (iterate_stripTwoStep_inv e e.size).1

theorem oddPart_le (e : ℕ) : oddPart e ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [oddPart]
  · exact Nat.le_of_dvd he (oddPart_dvd e)

theorem oddPart_pos {e : ℕ} (he : 0 < e) : 0 < oddPart e := by
  by_contra h0
  have : oddPart e = 0 := by omega
  have hdvd := oddPart_dvd e
  rw [this, zero_dvd_iff] at hdvd
  omega

theorem oddPart_odd {e : ℕ} (he : 0 < e) : oddPart e % 2 = 1 := by
  obtain ⟨-, hpart⟩ := iterate_stripTwoStep_inv e e.size
  refine hpart.resolve_right fun heq => ?_
  change 2 ^ e.size * oddPart e = e at heq
  have hpos := oddPart_pos he
  have hlt : e < 2 ^ e.size := Nat.lt_size_self e
  have : 2 ^ e.size ≤ 2 ^ e.size * oddPart e := Nat.le_mul_of_pos_right _ hpos
  omega

theorem exists_two_pow_mul_oddPart (e : ℕ) : ∃ s : ℕ, 2 ^ s * oddPart e = e := by
  suffices ∀ i, ∃ s, 2 ^ s * (stripTwoStep^[i] e) = e from this e.size
  intro i
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨s, hs⟩ := ih
    set x := stripTwoStep^[i] e
    unfold stripTwoStep
    split_ifs with hx
    · refine ⟨s + 1, ?_⟩
      rw [pow_succ, mul_assoc, show 2 * (x / 2) = x by omega, hs]
    · exact ⟨s, hs⟩

private theorem computableInPolyTime_oddPart {α : Type} {encIn : α ↪ List Bool} {e : α → ℕ}
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => oddPart (e a)) encIn encNat := by
  have hstep : ComputableInPolyTime stripTwoStep encNat encNat := by
    unfold stripTwoStep
    exact (decide_eq' (binary_mod' id' (const 2)) (const 0)).ite_decide
      (binary_div' id' (const 2)) id'
  have hbase : ComputableInPolyTime oddPart encNat encNat := by
    unfold oddPart
    refine iterate binary_size id' hstep .self fun n i _ => ?_
    have hle : ∀ j, stripTwoStep^[j] n ≤ n := fun j => by
      induction j with
      | zero => exact le_refl n
      | succ j ih => rw [Function.iterate_succ_apply']; exact le_trans (stripTwoStep_le _) ih
    exact length_encNat_mono (hle i)
  exact hbase.comp he

/-- One bounded squaring step on `(y, d)` tracking `y = g ^ d % N`, freezing as soon as
`y ^ 2 % N = 1` or `2 * d > e`. -/
def orderHalvingStep (N e : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let y2 := st.1 * st.1 % N
  if y2 = 1 ∨ e < 2 * st.2 then st else (y2, 2 * st.2)

/-- Dyadic order halving: starting at `(powMod N g (oddPart e), oddPart e)`, square repeatedly for
`e.size` rounds, stopping right before hitting `1` modulo `N`. -/
def orderHalving (N g e : ℕ) : ℕ × ℕ :=
  (orderHalvingStep N e)^[e.size] (powMod N g (oddPart e), oddPart e)

private theorem orderHalvingStep_bounds {N e : ℕ} {st : ℕ × ℕ}
    (h : st.1 ≤ max N 1 ∧ st.2 ≤ e) :
    (orderHalvingStep N e st).1 ≤ max N 1 ∧ (orderHalvingStep N e st).2 ≤ e := by
  unfold orderHalvingStep
  dsimp only
  split_ifs with hc
  · exact h
  · push Not at hc
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.mod_zero] at hc ⊢
      have : st.1 ≤ 1 := by simpa using h.1
      have hsq : st.1 * st.1 ≤ 1 := by nlinarith
      exact ⟨le_trans hsq (by omega), hc.2⟩
    · exact ⟨le_trans (Nat.mod_lt _ hN).le (le_max_left N 1), hc.2⟩

private theorem orderHalving_spec {N g e : ℕ} (hN : 1 < N) (he : 0 < e) (hpow : powMod N g e = 1) :
    let res := orderHalving N g e
    res.1 = powMod N g res.2 ∧ 0 < res.2 ∧ res.2 ≤ e ∧
      res.1 * res.1 % N = 1 ∧ (res.1 = 1 → res.2 % 2 = 1) := by
  obtain ⟨s, hs⟩ := exists_two_pow_mul_oddPart e
  have hge1 : g ^ e % N = 1 := by rwa [powMod_of_ne_zero (by omega)] at hpow
  have hinv : ∀ i,
      let st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      st.1 = powMod N g st.2 ∧ 0 < st.2 ∧ st.2 ≤ e ∧
        (st.1 = 1 → st.2 = oddPart e) ∧
        (st.1 * st.1 % N = 1 ∨ (st.2 = 2 ^ i * oddPart e ∧ st.1 ≠ 1)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨rfl, oddPart_pos he, oddPart_le e, fun _ => rfl, ?_⟩
      by_cases h1 : powMod N g (oddPart e) * powMod N g (oddPart e) % N = 1
      · exact Or.inl h1
      · refine Or.inr ⟨by simp, fun h => h1 ?_⟩
        dsimp only [Function.iterate_zero_apply] at h
        rw [h, one_mul, Nat.mod_eq_of_lt hN]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      obtain ⟨hval, hpos, hle, hone, hdisj⟩ := ih
      unfold orderHalvingStep
      dsimp only
      by_cases hsq1 : st.1 * st.1 % N = 1
      · rw [ite_eq_left (Or.inl hsq1)]
        exact ⟨hval, hpos, hle, hone, Or.inl hsq1⟩
      · obtain ⟨hd_eq, hne1⟩ := hdisj.resolve_left hsq1
        have hi_lt_s : i < s := by
          by_contra hge
          have hsi : s ≤ i := Nat.le_of_not_lt hge
          have hdvd_e : e ∣ st.2 :=
            calc e = 2 ^ s * oddPart e := hs.symm
              _ ∣ 2 ^ i * oddPart e := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hsi) (oddPart e)
              _ = st.2 := hd_eq.symm
          obtain ⟨q, hq⟩ := hdvd_e
          have hst1 : st.1 = 1 := by
            rw [hval, powMod_of_ne_zero (by omega), hq, pow_mul, Nat.pow_mod, hge1, one_pow,
              Nat.mod_eq_of_lt hN]
          exact hne1 hst1
        have h2le : 2 * st.2 ≤ e := by
          calc 2 * st.2 = 2 * (2 ^ i * oddPart e) := by rw [hd_eq]
            _ = 2 ^ (i + 1) * oddPart e := by rw [← mul_assoc, pow_succ']
            _ ≤ 2 ^ s * oddPart e :=
              Nat.mul_le_mul_right (oddPart e)
                (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hi_lt_s))
            _ = e := hs
        have hnot_cond : ¬ (st.1 * st.1 % N = 1 ∨ e < 2 * st.2) := by omega
        rw [ite_eq_right hnot_cond]
        have hnew_val : st.1 * st.1 % N = powMod N g (2 * st.2) := by
          rw [hval, powMod_of_ne_zero (by omega), powMod_of_ne_zero (by omega),
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← Nat.two_mul]
        refine ⟨hnew_val, by omega, h2le, fun h => (hsq1 h).elim, Or.inr ⟨?_, hsq1⟩⟩
        rw [hd_eq, ← mul_assoc, pow_succ']
  obtain ⟨hval, hpos, hle, hone, hdisj⟩ := hinv e.size
  have hsq1 : (orderHalving N g e).1 * (orderHalving N g e).1 % N = 1 := by
    refine hdisj.resolve_right fun ⟨heq, _⟩ => ?_
    have hlt : e < 2 ^ e.size := Nat.lt_size_self e
    have h1 : 2 ^ e.size ≤ 2 ^ e.size * oddPart e := Nat.le_mul_of_pos_right _ (oddPart_pos he)
    change (orderHalving N g e).2 ≤ e at hle
    change (orderHalving N g e).2 = 2 ^ e.size * oddPart e at heq
    omega
  exact ⟨hval, hpos, hle, hsq1, fun h1 => hone h1 ▸ oddPart_odd he⟩

private theorem computableInPolyTime_orderHalvingStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => orderHalvingStep q.1.1.1 q.1.2 q.2)
      (encPair (encPair encNatPair encNat) encNatPair) encNatPair := by
  unfold orderHalvingStep
  have hpar := fst (encPair encNatPair encNat) encNatPair
  have hst := snd (encPair encNatPair encNat) encNatPair
  have hN' := hpar.fst'.fst'
  have he' := hpar.snd'
  have hy' := hst.fst'
  have hd' := hst.snd'
  have hy2 := binary_mod' (binary_mul' hy' hy') hN'
  have h2d := binary_mul' (const 2) hd'
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (q.2.1 * q.2.1 % q.1.1.1 = 1 ∨ q.1.2 < 2 * q.2.2))
      (encPair (encPair encNatPair encNat) encNatPair) encBool :=
    (bool_or' (decide_eq' hy2 (const 1)) (binary_lt' he' h2d)).of_enc_eq fun q => by
      by_cases h1 : q.2.1 * q.2.1 % q.1.1.1 = 1 <;> by_cases h2 : q.1.2 < 2 * q.2.2 <;>
        simp [h1, h2]
  exact hcond.ite_decide hst (hy2.prod h2d)

private theorem iterate_orderHalvingStep_bounds (N g e i : ℕ) :
    let st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
    st.1 ≤ max N 1 ∧ st.2 ≤ e := by
  induction i with
  | zero =>
    refine ⟨?_, oddPart_le e⟩
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp [powMod]
    · rw [powMod_of_ne_zero hpos.ne']
      exact le_trans (Nat.mod_lt _ hpos).le (le_max_left _ _)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact orderHalvingStep_bounds ih

private theorem computableInPolyTime_orderHalving {α : Type} {encIn : α ↪ List Bool}
    {N g e : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => orderHalving (N a) (g a) (e a)) encIn encNatPair := by
  have htriple : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => orderHalving x.1.1 x.1.2 x.2)
      (encPair encNatPair encNat) encNatPair := by
    have hcount : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2.size)
        (encPair encNatPair encNat) encUnary :=
      binary_size.comp (snd encNatPair encNat)
    have hodd : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => oddPart x.2)
        (encPair encNatPair encNat) encNat :=
      computableInPolyTime_oddPart (snd encNatPair encNat)
    have hinit : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ => (powMod x.1.1 x.1.2 (oddPart x.2), oddPart x.2))
        (encPair encNatPair encNat) encNatPair :=
      (computableInPolyTime_powMod (fst encNatPair encNat).fst'
        (fst encNatPair encNat).snd' hodd).prod hodd
    unfold orderHalving
    refine iterateWith (par := fun x : (ℕ × ℕ) × ℕ => x)
      (count := fun x => x.2.size)
      (init := fun x => (powMod x.1.1 x.1.2 (oddPart x.2), oddPart x.2))
      (step := fun x => orderHalvingStep x.1.1 x.2)
      id' hcount hinit computableInPolyTime_orderHalvingStep
      (bound := fun x => 4 * (encPair encNatPair encNat x).length + 4)
      (PolyBounded.of_forall_le 4 1 fun x => by simp only [pow_one]; omega) ?_
    rintro ⟨⟨N, g⟩, e⟩ i _
    obtain ⟨hy, hd⟩ := iterate_orderHalvingStep_bounds N g e i
    have h1 : (encNat ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1).length ≤
        (encNat N).length + 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · have hy1 : ((orderHalvingStep 0 e)^[i] (powMod 0 g (oddPart e), oddPart e)).1 ≤ 1 := by
          simpa using hy
        have h10 : (encNat 1).length = 1 := rfl
        exact (length_encNat_mono hy1).trans (by omega)
      · have hyN : ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1 ≤ N := by
          have : max N 1 = N := max_eq_left hpos
          rwa [this] at hy
        exact (length_encNat_mono hyN).trans (Nat.le_succ _)
    have h2 := length_encNat_mono hd
    simp only [encNatPair, length_encPair] at h1 h2 ⊢
    omega
  exact htriple.comp ((hN.prod hg).prod he)

/-- Total search problem `FactorOrOrderWitness`: given `(N, g)` with `1 < N` and `0 < g < N`,
find a tagged binary natural `(tag, val)` (encoded by `encOrderWitness`) such that:
* if `tag = true`, then `val` is a proper factor of `N` (`1 < val < N ∧ val ∣ N`);
* if `tag = false`, then `0 < val < 2 ^ N.bits.length` and either `val` is odd with
  `g ^ val % N = 1` or `g ^ val + 1 ≡ 0 [MOD N]`.
For all other pairs, accept `[]`. -/
def FactorOrOrderWitness (p : ℕ × ℕ) (w : List Bool) : Prop :=
  if 1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 then
    ∃ (tag : Bool) (val : ℕ), w = encOrderWitness (tag, val) ∧
      if tag then
        1 < val ∧ val < p.1 ∧ val ∣ p.1
      else
        0 < val ∧ val < 2 ^ p.1.bits.length ∧
          ((val % 2 = 1 ∧ powMod p.1 p.2 val = 1) ∨ (powMod p.1 p.2 val + 1) % p.1 = 0)
  else
    w = []

/-- `FactorOrOrderWitness` belongs to `FNP encNatPair`. -/
theorem FactorOrOrderWitness_mem_FNP : FactorOrOrderWitness ∈ FNP encNatPair := by
  let D := Decoder.pair Decoder.bool Decoder.nat
  refine mem_FNP.mpr ⟨⟨Polynomial.X + Polynomial.C 4, fun p w h => ?_⟩,
    fun q =>
      let N := q.1.1
      let g := q.1.2
      if 1 < N ∧ 0 < g ∧ g < N then
        let tv := D.decode q.2
        decide (encOrderWitness tv = q.2) &&
          if tv.1 then
            decide (1 < tv.2) && decide (tv.2 < N) && decide (N % tv.2 = 0)
          else
            decide (0 < tv.2) && decide (tv.2.bits.length ≤ N.bits.length) &&
              ((decide (tv.2 % 2 = 1) && decide (powMod N g tv.2 = 1)) ||
                decide ((powMod N g tv.2 + 1) % N = 0))
      else
        decide (q.2 = []),
    ?_, fun p w => ?_⟩
  · unfold FactorOrOrderWitness at h
    split_ifs at h with hv
    · rcases h with ⟨tag, val, rfl, hval⟩
      have hbt : (encBool tag).length = 1 := by cases tag <;> rfl
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, encOrderWitness,
        encNatPair, length_encPair, hbt]
      cases tag
      · simp only [Bool.false_eq_true, ↓reduceIte] at hval
        have hlen : (encNat val).length ≤ p.1.bits.length := by
          simp only [encNat_apply]
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le.2 hval.2.1
        simp only [encNat_apply] at hlen ⊢
        omega
      · simp only [↓reduceIte] at hval
        have hlen := length_encNat_le_of_lt hval.2.1
        omega
    · simp [h]
  · have hP := fst encNatPair encBits
    have hN := hP.fst'
    have hg := hP.snd'
    have hw := snd encNatPair encBits
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide (1 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1))
        (encPair encNatPair encBits) encBool :=
      (bool_and' (binary_lt' (const 1) hN)
        (bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hN))).of_enc_eq fun q => by
          by_cases h1 : 1 < q.1.1 <;> by_cases h2 : 0 < q.1.2 <;> by_cases h3 : q.1.2 < q.1.1 <;>
            simp [h1, h2, h3]
    have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => D.decode q.2)
        (encPair encNatPair encBits) encOrderWitness := D.computableInPolyTime.comp hw
    have htag := hD.fst'
    have hval := hD.snd'
    have henc := (computableInPolyTime_enc encOrderWitness).comp hD
    have hpow := computableInPolyTime_powMod hN hg hval
    have hbl_le : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide ((D.decode q.2).2.bits.length ≤ q.1.1.bits.length))
        (encPair encNatPair encBits) encBool :=
      unary_le.comp ((computableInPolyTime_bitsLen hval).prod (computableInPolyTime_bitsLen hN))
    have htrue_br := bool_and' (bool_and' (binary_lt' (const 1) hval) (binary_lt' hval hN))
      (decide_eq' (binary_mod' hN hval) (const 0))
    have hfalse_br := bool_and' (bool_and' (binary_lt' (const 0) hval) hbl_le)
      (bool_or'
        (bool_and' (decide_eq' (binary_mod' hval (const 2)) (const 1)) (decide_eq' hpow (const 1)))
        (decide_eq' (binary_mod' (binary_add' hpow (const 1)) hN) (const 0)))
    exact hcond.ite_decide (bool_and' (decide_eq' henc hw) (cond_pt htag htrue_br hfalse_br))
      (decide_eq' hw (const []))
  · obtain ⟨N, g⟩ := p
    dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [FactorOrOrderWitness, ite_eq_left hv, ite_eq_left hv]
      have hbits_iff (x : ℕ) : x.bits.length ≤ N.bits.length ↔ x < 2 ^ N.bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_le]
      constructor
      · rintro ⟨tag, val, rfl, hval⟩
        rw [show encOrderWitness (tag, val) = encPair encBool encNat (tag, val) from rfl,
          D.decode_enc]
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
          obtain ⟨h0, hlt, hor⟩ := hval
          simp [h0, (hbits_iff val).2 hlt, hor]
        · simp only [↓reduceIte] at hval ⊢
          obtain ⟨h1, hlt, hdvd⟩ := hval
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, hbr⟩ := h
        refine ⟨(D.decode w).1, (D.decode w).2, heq.symm, ?_⟩
        cases htag : (D.decode w).1
        · simp only [htag, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hbr ⊢
          exact ⟨hbr.1.1, (hbits_iff _).1 hbr.1.2, hbr.2⟩
        · simp only [htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr ⊢
          exact ⟨hbr.1.1, hbr.1.2, Nat.dvd_of_mod_eq_zero hbr.2⟩
    · rw [FactorOrOrderWitness, ite_eq_right hv, ite_eq_right hv]
      simp

/-- Recovery map translating an `OrderMultipleOrFactor` solution into a `FactorOrOrderWitness`
solution via dyadic order halving and `gcd`. -/
def factorOrOrderRecover : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), w) =>
    if 1 < N ∧ 0 < g ∧ g < N then
      let x := Decoder.nat.decode w
      if 1 < x ∧ x < N ∧ N % x = 0 then
        encOrderWitness (true, x)
      else
        let res := orderHalving N g x
        if res.1 = 1 ∨ (res.1 + 1) % N = 0 then
          encOrderWitness (false, res.2)
        else
          encOrderWitness (true, Nat.gcd (res.1 + 1) N)
    else
      []

/-- `FactorOrOrderWitness` search-reduces to `OrderMultipleOrFactor` via dyadic order halving. -/
theorem FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor :
    SearchReducible encNatPair encNatPair FactorOrOrderWitness OrderMultipleOrFactor := by
  have hP := fst encNatPair encBits
  have hN := hP.fst'
  have hg := hP.snd'
  have hw := snd encNatPair encBits
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => decide (1 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1))
      (encPair encNatPair encBits) encBool :=
    (bool_and' (binary_lt' (const 1) hN)
      (bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hN))).of_enc_eq fun q => by
        by_cases h1 : 1 < q.1.1 <;> by_cases h2 : 0 < q.1.2 <;> by_cases h3 : q.1.2 < q.1.1 <;>
          simp [h1, h2, h3]
  have hx : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => Decoder.nat.decode q.2)
      (encPair encNatPair encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
  have hfac_cond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decide (1 < Decoder.nat.decode q.2 ∧ Decoder.nat.decode q.2 < q.1.1 ∧
          q.1.1 % Decoder.nat.decode q.2 = 0))
      (encPair encNatPair encBits) encBool :=
    (bool_and' (binary_lt' (const 1) hx)
      (bool_and' (binary_lt' hx hN)
        (decide_eq' (binary_mod' hN hx) (const 0)))).of_enc_eq fun q => by
        by_cases h1 : 1 < Decoder.nat.decode q.2 <;>
          by_cases h2 : Decoder.nat.decode q.2 < q.1.1 <;>
          by_cases h3 : q.1.1 % Decoder.nat.decode q.2 = 0 <;>
          simp [h1, h2, h3]
  have hhalv := computableInPolyTime_orderHalving hN hg hx
  have hy := hhalv.fst'
  have hd := hhalv.snd'
  have htriv_root : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decide ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 = 1 ∨
          ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 + 1) % q.1.1 = 0))
      (encPair encNatPair encBits) encBool :=
    (bool_or' (decide_eq' hy (const 1))
      (decide_eq' (binary_mod' (binary_add' hy (const 1)) hN) (const 0))).of_enc_eq fun q => by
        by_cases h1 : (orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 = 1 <;>
          by_cases h2 : ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 + 1) % q.1.1 = 0 <;>
          simp [h1, h2]
  have henc_w := computableInPolyTime_enc encOrderWitness
  have hrec_pt :
      ComputableInPolyTime factorOrOrderRecover (encPair encNatPair encBits) encBits := by
    refine (hcond.ite_decide
      (hfac_cond.ite_decide
        (henc_w.comp ((const true).prod hx))
        (htriv_root.ite_decide
          (henc_w.comp ((const false).prod hd))
          (henc_w.comp ((const true).prod (binary_gcd' (binary_add' hy (const 1)) hN)))))
      (const [])).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, w⟩
    rfl
  refine .of_isTotalSearch (PPP_subset_TFNP OrderMultipleOrFactor_mem_PPP).2 id' hrec_pt ?_
  rintro ⟨N, g⟩ w hw
  unfold OrderMultipleOrFactor at hw
  unfold FactorOrOrderWitness factorOrOrderRecover
  dsimp only at hw ⊢
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte] at hw ⊢
    obtain ⟨x, rfl, hsol⟩ := hw
    rw [Decoder.nat.decode_enc]
    by_cases hfac : 1 < x ∧ x < N ∧ N % x = 0
    · simp only [hfac]
      exact ⟨true, x, rfl, hfac.1, hfac.2.1, Nat.dvd_of_mod_eq_zero hfac.2.2⟩
    · simp only [hfac, ↓reduceIte]
      have hord : 0 < x ∧ x < 2 ^ N.bits.length ∧ powMod N g x = 1 :=
        hsol.resolve_left fun ⟨h1, hlt, hdvd⟩ => hfac ⟨h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd⟩
      obtain ⟨hx0, hx_lt, hpow⟩ := hord
      have hsp := orderHalving_spec hN1 hx0 hpow
      dsimp only at hsp
      obtain ⟨hy_val, hd0, hd_le, hysq, hy1_odd⟩ := hsp
      set res := orderHalving N g x
      by_cases htriv : res.1 = 1 ∨ (res.1 + 1) % N = 0
      · simp only [htriv, ↓reduceIte]
        refine ⟨false, res.2, rfl, hd0, lt_of_le_of_lt hd_le hx_lt, ?_⟩
        rcases htriv with hy1 | hyneg
        · exact Or.inl ⟨hy1_odd hy1, hy_val.symm.trans hy1⟩
        · exact Or.inr (hy_val ▸ hyneg)
      · simp only [htriv, ↓reduceIte]
        push Not at htriv
        have hy_lt : res.1 < N := by
          rw [hy_val, powMod_of_ne_zero (by omega)]
          exact Nat.mod_lt _ (by omega)
        have hsq_mod : res.1 ^ 2 ≡ 1 [MOD N] := by
          rw [sq, Nat.ModEq, hysq, Nat.mod_eq_of_lt hN1]
        have hone : ¬ res.1 ≡ 1 [MOD N] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hN1]
          exact htriv.1
        have hneg : ¬ res.1 + 1 ≡ 0 [MOD N] := by
          rw [Nat.ModEq, Nat.zero_mod]
          exact htriv.2
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one hsq_mod hone hneg
        exact ⟨true, Nat.gcd (res.1 + 1) N, rfl, h1, hlt, Nat.gcd_dvd_right (res.1 + 1) N⟩
  · simp [hvalid]

/-- **`FactorOrOrderWitness ∈ PPP`**: finding either a proper factor of `N`, an odd positive
exponent `t` with `g ^ t ≡ 1 [MOD N]`, or a positive exponent `e` with `g ^ e ≡ -1 [MOD N]`
belongs to `PPP`. -/
theorem FactorOrOrderWitness_mem_PPP : FactorOrOrderWitness ∈ PPP encNatPair :=
  FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor.mem_PPP
    FactorOrOrderWitness_mem_FNP OrderMultipleOrFactor_mem_PPP

/-- **Deterministic `PPP` witness for Blum integer factoring with a Jacobi-`-1` base**: for any
Blum modulus `N = p * q` (`p, q` primes with `p ≡ q ≡ 3 [MOD 4]`) and any base `0 < g < N` with
`jacobiSym (g : ℤ) N = -1`, every solution of `FactorOrOrderWitness (N, g)` encodes either `p` or
`q` with tag `true`. -/
theorem FactorOrOrderWitness_factor_of_blum_jacobi {p q g : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hg0 : 0 < g) (hgN : g < p * q) (hJ : jacobiSym (g : ℤ) (p * q) = -1)
    (hw : FactorOrOrderWitness (p * q, g) w) :
    w = encOrderWitness (true, p) ∨ w = encOrderWitness (true, q) := by
  have hN1 : 1 < p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hvalid : 1 < p * q ∧ 0 < g ∧ g < p * q := ⟨hN1, hg0, hgN⟩
  simp only [FactorOrOrderWitness, hvalid] at hw
  obtain ⟨tag, val, rfl, hval⟩ := hw
  cases tag with
  | true =>
    obtain ⟨hd1, hdN, hdvd⟩ := hval
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 < k := by
      by_contra hk_le
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · rw [mul_one] at hk; omega
    rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | false =>
    exfalso
    obtain ⟨-, -, ⟨hodd, hpow1⟩ | hneg1⟩ := hval
    · have hmod : ((g ^ val : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have h1 : g ^ val % (p * q) = 1 := by rwa [powMod_of_ne_zero (by omega)] at hpow1
        have h1le : 1 ≤ g ^ val := Nat.one_le_pow val g hg0
        have h2 : p * q ∣ g ^ val - 1 :=
          (Nat.modEq_iff_dvd' h1le).1 (by rw [Nat.ModEq, Nat.mod_eq_of_lt hN1]; exact h1.symm)
        obtain ⟨k, hk⟩ := h2
        refine ⟨-↑k, ?_⟩
        have hkz : (g ^ val : ℤ) - 1 = (p * q : ℤ) * (k : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hk
          rw [Nat.cast_sub h1le] at this
          simpa using this
        push_cast
        linarith
      have hJ1 : jacobiSym ((g : ℤ) ^ val) (p * q) = 1 := by
        have hmod' : jacobiSym ((g ^ val : ℕ) : ℤ) (p * q) = jacobiSym (1 : ℤ) (p * q) :=
          jacobiSym.mod_left' hmod
        rw [Nat.cast_pow, jacobiSym.one_left] at hmod'
        exact hmod'
      have hJ_pow : jacobiSym ((g : ℤ) ^ val) (p * q) = -1 := by
        rw [jacobiSym.pow_left, hJ]
        obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hodd
        simp [pow_add, pow_mul]
      omega
    · have hp_odd : p % 2 = 1 := by omega
      have hq_odd : q % 2 = 1 := by omega
      have hdiv_neg : p * q ∣ g ^ val + 1 := by
        rw [powMod_of_ne_zero (by omega)] at hneg1
        have hmod_eq : (g ^ val + 1) % (p * q) = 0 := by
          rw [← hneg1, Nat.add_mod (g ^ val % (p * q)), Nat.mod_mod, ← Nat.add_mod]
        exact Nat.dvd_of_mod_eq_zero hmod_eq
      have hJp : jacobiSym (g : ℤ) p = -1 := by
        have hmodp : ((g ^ val : ℕ) : ℤ) ≡ (-1 : ℤ) [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_right p q) hdiv_neg
          refine ⟨-↑k, ?_⟩
          have hkz : (g ^ val : ℤ) + 1 = (p : ℤ) * (k : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hk
            simpa using this
          push_cast
          linarith
        have h1 : jacobiSym ((g : ℤ) ^ val) p = jacobiSym (-1 : ℤ) p := by
          simpa only [Nat.cast_pow] using jacobiSym.mod_left' hmodp
        have hneg_p : jacobiSym (-1 : ℤ) p = -1 := by
          rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hp_odd)]
          have hp4 : (p : ZMod 4) = 3 := by
            rw [← ZMod.natCast_mod, hp3]
            rfl
          rw [hp4]
          rfl
        rw [jacobiSym.pow_left, hneg_p] at h1
        rcases jacobiSym.trichotomy (g : ℤ) p with h0 | hpos | hneg
        · rw [h0] at h1
          cases val
          · simp at h1
          · simp at h1
        · rw [hpos, one_pow] at h1; omega
        · exact hneg
      have hJq : jacobiSym (g : ℤ) q = -1 := by
        have hmodq : ((g ^ val : ℕ) : ℤ) ≡ (-1 : ℤ) [ZMOD (q : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_left q p) hdiv_neg
          refine ⟨-↑k, ?_⟩
          have hkz : (g ^ val : ℤ) + 1 = (q : ℤ) * (k : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hk
            simpa using this
          push_cast
          linarith
        have h1 : jacobiSym ((g : ℤ) ^ val) q = jacobiSym (-1 : ℤ) q := by
          simpa only [Nat.cast_pow] using jacobiSym.mod_left' hmodq
        have hneg_q : jacobiSym (-1 : ℤ) q = -1 := by
          rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hq_odd)]
          have hq4 : (q : ZMod 4) = 3 := by
            rw [← ZMod.natCast_mod, hq3]
            rfl
          rw [hq4]
          rfl
        rw [jacobiSym.pow_left, hneg_q] at h1
        rcases jacobiSym.trichotomy (g : ℤ) q with h0 | hpos | hneg
        · rw [h0] at h1
          cases val
          · simp at h1
          · simp at h1
        · rw [hpos, one_pow] at h1; omega
        · exact hneg
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q := ⟨hq.ne_zero⟩
      have hmul : jacobiSym (g : ℤ) (p * q) = 1 := by
        rw [jacobiSym.mul_right, hJp, hJq]
        norm_num
      omega

end OrderFactorPPP

/-! ### : Concrete non-vacuity witnesses -/

section Examples

/-- Concrete `Lonely` witness on `2` bits: the involution fixing `[false, false]` and `[true, true]`
and swapping `[false, true]` with `[true, false]` has `[true, true]` as its unique `lonelyRel`
solution. -/
theorem lonelyRel_example_twoBits :
    let I : Unit × List Bool → List Bool := fun p =>
      match p.2 with
      | [false, true] => [true, false]
      | [true, false] => [false, true]
      | u => u
    lonelyRel (fun _ => 2) I () [true, true] ∧
      ¬ lonelyRel (fun _ => 2) I () [false, false] ∧
      ¬ lonelyRel (fun _ => 2) I () [false, true] := by
  dsimp only [lonelyRel, isLonelyPartner, zeroVertex]
  decide

/-- Concrete nontrivial square congruence for `N = 15`: `4 ^ 2 ≡ 1 ^ 2 [MOD 15]` yields the proper
factor `factorFromSqCongruence 15 4 1 = 5`. -/
theorem sqCongruence_example_fifteen :
    SqCongruenceRel 15 (encNatPair (4, 1)) ∧ factorFromSqCongruence 15 4 1 = 5 := by
  refine ⟨⟨4, 1, rfl, by decide⟩, by decide⟩

/-- Concrete `PPA` witness for prime `p = 5 ≡ 1 [MOD 4]`: `x = 2` solves `SqrtNegOneOrFactor 5`
with `2 ^ 2 + 1 ≡ 0 [MOD 5]`. -/
theorem sqrtNegOneOrFactor_example_five : SqrtNegOneOrFactor 5 (encNat 2) := by
  simp only [SqrtNegOneOrFactor, show 5 % 4 = 1 ∧ 1 < 5 by decide]
  exact ⟨2, rfl, Or.inr ⟨by decide, by decide⟩⟩

/-- Concrete `PPA` Blum-factoring witness for `N = 21 = 3 * 7`: `x = 3` solves
`SqrtNegOneOrFactor 21`, and every solution of `SqrtNegOneOrFactor 21` encodes `3` or `7`. -/
theorem sqrtNegOneOrFactor_example_twentyOne :
    SqrtNegOneOrFactor 21 (encNat 3) ∧
      ∀ w, SqrtNegOneOrFactor 21 w → w = encNat 3 ∨ w = encNat 7 := by
  refine ⟨?_, fun w hw => SqrtNegOneOrFactor_factor_of_blum (by decide) (by decide) rfl rfl hw⟩
  simp only [SqrtNegOneOrFactor, show 21 % 4 = 1 ∧ 1 < 21 by decide]
  exact ⟨3, rfl, Or.inl ⟨by decide, by decide, by decide⟩⟩

/-- Concrete `PPP` Blum-factoring witness for `N = 21 = 3 * 7` with base `g = 2`
(`jacobiSym 2 21 = -1`): `2 ^ 6 % 21 = 1`, dyadic halving yields `(8, 3)` with
`gcd(8 + 1, 21) = 3`, and every solution of `FactorOrOrderWitness (21, 2)` encodes `3` or `7`. -/
theorem factorOrOrderWitness_example_twentyOne :
    OrderMultipleOrFactor (21, 2) (encNat 6) ∧
      orderHalving 21 2 6 = (8, 3) ∧
      FactorOrOrderWitness (21, 2) (encOrderWitness (true, 3)) ∧
      ∀ w, FactorOrOrderWitness (21, 2) w →
        w = encOrderWitness (true, 3) ∨ w = encOrderWitness (true, 7) := by
  have hJ : jacobiSym (2 : ℤ) (3 * 7) = -1 := by
    rw [jacobiSym.mul_right, jacobiSym.at_two (by decide), jacobiSym.at_two (by decide)]
    rfl
  refine ⟨?_, by decide, ?_, fun w hw =>
    FactorOrOrderWitness_factor_of_blum_jacobi (by decide) (by decide) rfl rfl
      (by decide) (by decide) hJ hw⟩
  · simp only [OrderMultipleOrFactor, show 1 < 21 ∧ 0 < 2 ∧ 2 < 21 by decide]
    exact ⟨6, rfl, Or.inr ⟨by decide, by decide, by decide⟩⟩
  · simp only [FactorOrOrderWitness, show 1 < 21 ∧ 0 < 2 ∧ 2 < 21 by decide]
    exact ⟨true, 3, rfl, by decide, by decide, by decide⟩

end Examples

end Cslib.Complexity
