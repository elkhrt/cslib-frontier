/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Mathlib.Data.Nat.Fib.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Search Trees in Parameterized Complexity

General multi-tape Turing-machine running-time and `FPT` transfer theorems for bounded-branching
search trees:

1. **Bounded-index search (`DecidableInTimeO.of_boundedIndexSearch`)**: if membership in `A` is
   characterized by a polynomial-time Boolean verifier over `i < count a` where `count : α → ℕ` is
   computable in polynomial time in binary (`encNat`), then `A` is decidable on a multi-tape Turing
   machine in time `O((count a + 1) * (|enc a| + 1) ^ c)`.
2. **Uniform `B ^ k` bounded-branching search (`DecidableInTimeO.of_boundedBranchingSearch`,
   `mem_FPT_of_boundedBranchingSearch`)**: when a depth-capped search tree of branching factor
   `B ≥ 1` and polynomial seed count `seeds a ≤ C₀ * (|enc a| + 1) ^ e₀` decides `A` along
   root-to-leaf choice sequences of length `min (depthCap a) (κ a)`, `A` is decidable in time
   `O(B ^ (κ a) * (|enc a| + 1) ^ (e₀ + c))` and hence belongs to `FPT enc κ`.
3. **`(1, 2)`-Fibonacci branching search (`DecidableInTimeO.of_fibonacciBranchingSearch`,
   `mem_FPT_of_fibonacciBranchingSearch`)**: when each binary branching step reduces the budget by
   `(1, 2)` (`Nat.fib (k + 2)` leaves), `A` is decidable in time
   `O(1.6181 ^ (κ a) * (|enc a| + 1) ^ (e₀ + c))` via Zeckendorf/Fibonacci path decoding and
   `Nat.fib (k + 2) ≤ 2 * 1.6181 ^ k`.

## Main definitions

* `Cslib.Complexity.encWithIndex`: paired binary encoding `(α × ℕ) ↪ List Bool`.
* `Cslib.Complexity.encSeededPath`: paired encoding `((α × ℕ) × List ℕ) ↪ List Bool` for seeded
  bounded-branching root-to-leaf paths.
* `Cslib.Complexity.encSeededFibPath`: paired encoding `((α × ℕ) × List Bool) ↪ List Bool` for
  seeded `(1, 2)`-branching root-to-leaf paths.
* `Cslib.Complexity.decodeBaseDigits`: base-`B` root-to-leaf choice decoder.
* `Cslib.Complexity.IsValidFibPath`, `Cslib.Complexity.fibDecode`: `(1, 2)`-branching path predicate
  and polynomial-time Fibonacci tree decoder.

## Main results

* `Cslib.Complexity.DecidableInTimeO.of_boundedIndexSearch`: `O((count a + 1) * (|enc a| + 1) ^ c)`
  decider from a binary count and polynomial-time leaf verifier.
* `Cslib.Complexity.DecidableInTimeO.of_boundedBranchingSearch`,
  `Cslib.Complexity.mem_FPT_of_boundedBranchingSearch`: `O(B ^ (κ a) * (|enc a| + 1) ^ (e₀ + c))`
  decider and `FPT` membership for `B`-way bounded search trees.
* `Cslib.Complexity.fib_add_two_le_golden`,
  `Cslib.Complexity.DecidableInTimeO.of_fibonacciBranchingSearch`,
  `Cslib.Complexity.mem_FPT_of_fibonacciBranchingSearch`:
  `O(1.6181 ^ (κ a) * (|enc a| + 1) ^ (e₀ + c))` decider and `FPT` membership for
  `(1, 2)`-branching search trees.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Framed pair encoding of an instance `a : α` together with a binary index `i : ℕ`. -/
abbrev encWithIndex {α : Type*} (enc : α ↪ List Bool) : (α × ℕ) ↪ List Bool :=
  encPair enc encNat

/-- Framed encoding of `((a, seedIdx), choices)` where `seedIdx : ℕ` and `choices : List ℕ` are
encoded in binary. -/
abbrev encSeededPath {α : Type*} (enc : α ↪ List Bool) : ((α × ℕ) × List ℕ) ↪ List Bool :=
  encPair (encPair enc encNat) (encList encNat)

/-- Framed encoding of `((a, seedIdx), choices)` where `seedIdx : ℕ` is encoded in binary and
`choices : List Bool` is a raw bit string (`encBits`). -/
abbrev encSeededFibPath {α : Type*} (enc : α ↪ List Bool) : ((α × ℕ) × List Bool) ↪ List Bool :=
  encPair (encPair enc encNat) encBits

/-! ### Bounded-index search on multi-tape Turing machines -/

section BoundedIndexSearch

private abbrev IndexLoopState (α : Type) : Type := (α × ℕ) × Bool

private abbrev encIndexLoopState {α : Type} (enc : α ↪ List Bool) :
    IndexLoopState α ↪ List Bool :=
  encPair (encPair enc encNat) encBool

private def indexLoopInit {α : Type} (a : α) : IndexLoopState α :=
  ((a, 0), false)

private def indexLoopStep {α : Type} (verify : α × ℕ → Bool) (s : IndexLoopState α) :
    IndexLoopState α :=
  ((s.1.1, s.1.2 + 1), s.2 || verify s.1)

private lemma iterate_indexLoopStep {α : Type} (verify : α × ℕ → Bool) (a : α) :
    ∀ k : ℕ, (indexLoopStep verify)^[k] (indexLoopInit a) =
      ((a, k), (List.range k).any fun i => verify (a, i))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_indexLoopStep verify a k, indexLoopStep,
      List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

/-- **Bounded-index search.** If `count : α → ℕ` is polynomial-time in binary (`encNat`) and
`verify : α × ℕ → Bool` checks candidate index `i < count a` in polynomial time, then `A` is
decidable in time `O((count a + 1) * (|enc a| + 1) ^ c)`. -/
theorem DecidableInTimeO.of_boundedIndexSearch {α : Type} [Inhabited α] {A : Set α}
    {enc : α ↪ List Bool} {count : α → ℕ} {verify : α × ℕ → Bool}
    (hcount : ComputableInPolyTime count enc encNat)
    (hverify : ComputableInPolyTime verify (encWithIndex enc) encBool)
    (hspec : ∀ a, a ∈ A ↔ ∃ i < count a, verify (a, i) = true) :
    ∃ c : ℕ, DecidableInTimeO A enc fun a =>
      ((count a + 1 : ℕ) : ℝ) * ((enc a).length + 1) ^ c := by
  have hinit : ComputableInPolyTime indexLoopInit enc (encIndexLoopState enc) := by
    unfold indexLoopInit encIndexLoopState
    fun_prop
  have hp1 : ComputableInPolyTime (fun s : IndexLoopState α => s.1)
      (encIndexLoopState enc) (encPair enc encNat) :=
    ComputableInPolyTime.fst _ _
  have hor : ComputableInPolyTime (fun q : Bool × Bool => q.1 || q.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hstep : ComputableInPolyTime (indexLoopStep verify)
      (encIndexLoopState enc) (encIndexLoopState enc) := by
    unfold indexLoopStep encIndexLoopState
    have hidx : ComputableInPolyTime (fun s : IndexLoopState α => s.1.2 + 1)
        (encPair (encPair enc encNat) encBool) encNat :=
      ComputableInPolyTime.binary_add' hp1.snd' (ComputableInPolyTime.const 1)
    have hflag : ComputableInPolyTime (fun s : IndexLoopState α => s.2 || verify s.1)
        (encPair (encPair enc encNat) encBool) encBool :=
      hor.comp ((ComputableInPolyTime.snd _ _).prod (hverify.comp hp1))
    exact (hp1.fst'.prod hidx).prod hflag
  obtain ⟨dc, _, hc_deg⟩ := hcount.exists_degree
  obtain ⟨cL, dL, hc_len⟩ := hcount.polyBounded_length.exists_le
  obtain ⟨di, _, hi_deg⟩ := hinit.exists_degree
  obtain ⟨ds, _, hs_deg⟩ := hstep.exists_degree
  let Bstate (a : α) : ℕ :=
    2 * (2 * (enc a).length + (encNat (count a)).length + 1) + 4
  have hstate : ∀ a, ∀ k ≤ count a,
      (encIndexLoopState enc ((indexLoopStep verify)^[k] (indexLoopInit a))).length ≤ Bstate a := by
    intro a k hk
    rw [iterate_indexLoopStep]
    have hk_len : (encNat k).length ≤ (encNat (count a)).length := length_encNat_mono hk
    have hbool_len : ∀ b : Bool, (encBool b).length ≤ 3 := by decide
    have hb := hbool_len ((List.range k).any fun i => verify (a, i))
    rw [encIndexLoopState, length_encPair, length_encPair]
    change _ ≤ 2 * (2 * (enc a).length + (encNat (count a)).length + 1) + 4
    linarith
  let Rstep (a : α) : ℕ := (Bstate a + 1) ^ ds
  have hround : ∀ a, ∀ k ≤ count a,
      ((encIndexLoopState enc ((indexLoopStep verify)^[k] (indexLoopInit a))).length + 1) ^ ds ≤
        Rstep a :=
    fun a k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate a k hk) 1) ds
  have hloop := ComputableInO.iterate hc_deg.inO hi_deg.inO hs_deg.inO hround hround hstate
  have hdec : ComputableInO
      (fun a => ((indexLoopStep verify)^[count a] (indexLoopInit a)).2) enc encBool _ _ :=
    ((ComputableInDegree.snd (encPair enc encNat) encBool).inO_one).comp_linear hloop
  have hpoly_part : PolyBounded (fun a => (enc a).length)
      (fun a => ((enc a).length + 1) ^ dc + ((enc a).length + 1) ^ di +
        (Rstep a + Bstate a + ((encNat (count a)).length + 1) ^ 2)) := by
    have hcl : PolyBounded (fun a => (enc a).length) (fun a => (encNat (count a)).length) :=
      PolyBounded.of_forall_le cL dL hc_len
    have hB : PolyBounded (fun a => (enc a).length) Bstate := by
      dsimp [Bstate]
      exact .add (.mul (.const 2) (.add (.add (.mul (.const 2) .self) hcl) (.const 1))) (.const 4)
    have hR : PolyBounded (fun a => (enc a).length) Rstep := by
      dsimp [Rstep]
      exact .pow (.add hB (.const 1)) ds
    exact .add (.add (.pow (.add .self (.const 1)) dc) (.pow (.add .self (.const 1)) di))
      (.add (.add hR hB) (.pow (.add hcl (.const 1)) 2))
  obtain ⟨Cp, dp, hCp⟩ := hpoly_part.exists_le
  refine ⟨dp, (DecidableInTimeO.of_computableInO hdec (fun a => ?_) (fun _ => le_rfl)).mono
    (Cp + 1) (fun a => ?_) (fun _ => by positivity)⟩
  · rw [iterate_indexLoopStep, List.any_eq_true]
    simp only [List.mem_range]
    exact hspec a
  · set L := (enc a).length
    have hp := hCp a
    set T1 := (L + 1) ^ dc + (L + 1) ^ di
    set T2 := Rstep a + Bstate a + ((encNat (count a)).length + 1) ^ 2
    have hle_nat : T1 + ((count a + 1) * T2) ≤ (Cp + 1) * ((count a + 1) * (L + 1) ^ dp) := by
      have h1 : T1 + (count a + 1) * T2 ≤ (count a + 1) * (T1 + T2) := by
        nlinarith [Nat.zero_le (count a * T1)]
      have h2 : (count a + 1) * (T1 + T2) ≤ (count a + 1) * (Cp * (L + 1) ^ dp) :=
        Nat.mul_le_mul_left _ hp
      calc T1 + (count a + 1) * T2
          ≤ (count a + 1) * (Cp * (L + 1) ^ dp) := h1.trans h2
        _ = Cp * ((count a + 1) * (L + 1) ^ dp) := by ring
        _ ≤ (Cp + 1) * ((count a + 1) * (L + 1) ^ dp) :=
            Nat.mul_le_mul_right _ (Nat.le_succ Cp)
    have hcast : ((T1 + (count a + 1) * T2 : ℕ) : ℝ) ≤
        ((Cp + 1 : ℕ) : ℝ) * (((count a + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ dp) := by
      exact_mod_cast hle_nat
    have hCp0 : (0 : ℝ) ≤ (Cp : ℝ) + 1 := by positivity
    push_cast at hcast ⊢
    linarith

end BoundedIndexSearch

/-! ### Base-`B` bounded-branching search (`B ^ k * poly(L)`) -/

section BoundedBranchingSearch

/-- Decode `len` base-`B` digits (`0 ≤ d < B`, least significant digit first) from `code : ℕ`. -/
@[expose] def decodeBaseDigits (B len code : ℕ) : List ℕ :=
  ((List.range len).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B]))
    (code, [])).2

private lemma foldl_const_len {α β : Type*} (f : β → β) :
    ∀ (m : ℕ) (u v : List α), u.length = m → v.length = m → ∀ s : β,
      u.foldl (fun acc _ => f acc) s = v.foldl (fun acc _ => f acc) s
  | 0, u, v, hu, hv, _ => by
    cases List.eq_nil_of_length_eq_zero hu
    cases List.eq_nil_of_length_eq_zero hv
    rfl
  | m + 1, u, v, hu, hv, s => by
    rcases u with _ | ⟨_, u'⟩; · cases hu
    rcases v with _ | ⟨_, v'⟩; · cases hv
    exact foldl_const_len f m u' v' (Nat.succ.inj hu) (Nat.succ.inj hv) (f s)

private lemma foldl_step_out (B : ℕ) :
    ∀ (l : List ℕ) (c : ℕ) (out : List ℕ),
      l.foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B])) (c, out) =
        ((l.foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B])) (c, [])).1,
         out ++ (l.foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B])) (c, [])).2)
  | [], _, _ => by simp
  | _ :: xs, c, out => by
    simp only [List.foldl_cons, List.nil_append]
    rw [foldl_step_out B xs (c / B) (out ++ [c % B]),
      foldl_step_out B xs (c / B) [c % B], List.append_assoc, List.singleton_append]

private lemma foldl_step_fst (B : ℕ) :
    ∀ (l : List ℕ) (c : ℕ),
      (l.foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B])) (c, [])).1 =
        c / B ^ l.length
  | [], _ => by simp
  | _ :: xs, c => by
    simp only [List.foldl_cons, List.nil_append]
    rw [(foldl_step_out B xs (c / B) [c % B]), foldl_step_fst B xs (c / B),
      List.length_cons, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm B]

private lemma foldl_decodeBaseDigits (B : ℕ) (l : List ℕ) (c : ℕ) (out : List ℕ) :
    l.foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / B, acc.2 ++ [acc.1 % B])) (c, out) =
      (c / B ^ l.length, out ++ decodeBaseDigits B l.length c) := by
  rw [foldl_step_out B l c out, foldl_step_fst B l c]
  congr 2
  unfold decodeBaseDigits
  rw [foldl_const_len (fun acc : ℕ × List ℕ => (acc.1 / B, acc.2 ++ [acc.1 % B]))
    l.length l (List.range l.length) rfl List.length_range (c, [])]

/-- Unfolding `decodeBaseDigits` at `len + 1`. -/
theorem decodeBaseDigits_succ (B len code : ℕ) :
    decodeBaseDigits B (len + 1) code = (code % B) :: decodeBaseDigits B len (code / B) := by
  unfold decodeBaseDigits
  rw [foldl_const_len (fun acc : ℕ × List ℕ => (acc.1 / B, acc.2 ++ [acc.1 % B]))
    (len + 1) (List.range (len + 1)) (0 :: List.range len)
    List.length_range (by simp) (code, [])]
  simp only [List.foldl_cons, List.nil_append, foldl_decodeBaseDigits, List.length_range,
    List.singleton_append]

/-- Length of `decodeBaseDigits B len code` is always `len`. -/
theorem length_decodeBaseDigits (B len code : ℕ) :
    (decodeBaseDigits B len code).length = len := by
  induction len generalizing code with
  | zero => simp [decodeBaseDigits]
  | succ n ih => rw [decodeBaseDigits_succ, List.length_cons, ih]

/-- Every choice list `choices` of length `len` over `Fin B` (`r < B`) is decoded from some
`code < B ^ len`. -/
theorem exists_code_decodeBaseDigits {B : ℕ} (hB : 1 ≤ B) :
    ∀ (choices : List ℕ), (∀ r ∈ choices, r < B) →
      ∃ code < B ^ choices.length, decodeBaseDigits B choices.length code = choices
  | [], _ => ⟨0, by simp, rfl⟩
  | r :: rest, hall => by
    have hr : r < B := hall r List.mem_cons_self
    obtain ⟨c', hc', hrest⟩ :=
      exists_code_decodeBaseDigits hB rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨r + B * c', ?_, ?_⟩
    · rw [List.length_cons, pow_succ]
      nlinarith
    · rw [List.length_cons, decodeBaseDigits_succ,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
        Nat.add_mul_div_left r c' (by omega), Nat.div_eq_of_lt hr, zero_add, hrest]

/-- Every digit of `decodeBaseDigits B len code` is `< B` when `1 ≤ B`. -/
theorem mem_decodeBaseDigits_lt {B : ℕ} (hB : 1 ≤ B) (len code : ℕ) :
    ∀ d ∈ decodeBaseDigits B len code, d < B := by
  induction len generalizing code with
  | zero => intro d hd; simp [decodeBaseDigits] at hd
  | succ n ih =>
    rw [decodeBaseDigits_succ]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact Nat.mod_lt code hB
    · exact ih (code / B) d hd'

/-- Every digit produced by `decodeBaseDigits B len code` is `≤ code`. -/
theorem mem_decodeBaseDigits_le (B len code : ℕ) :
    ∀ d ∈ decodeBaseDigits B len code, d ≤ code := by
  induction len generalizing code with
  | zero => intro d hd; simp [decodeBaseDigits] at hd
  | succ n ih =>
    rw [decodeBaseDigits_succ]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact Nat.mod_le code B
    · exact (ih (code / B) d hd').trans (Nat.div_le_self code B)

/-- Polynomial-time computability of `decodeBaseDigits` when `len` is unary and `B, code` are
binary. -/
theorem computableInPolyTime_decodeBaseDigits {γ : Type} {encIn : γ ↪ List Bool}
    {base len code : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encNat)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encNat) :
    ComputableInPolyTime (fun x => decodeBaseDigits (base x) (len x) (code x))
      encIn (encList encNat) := by
  let stepFn (b : ℕ) (acc : ℕ × List ℕ) (_ : ℕ) : ℕ × List ℕ :=
    (acc.1 / b, acc.2 ++ [acc.1 % b])
  have hlist : ComputableInPolyTime (fun x => List.range (len x)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hinit : ComputableInPolyTime (fun x => (code x, ([] : List ℕ)))
      encIn (encPair encNat (encList encNat)) :=
    hcode.prod (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encPair encNat (encList encNat))) encUnary)
      (encPair encNat (encList encNat)) := by
    let p1 := ComputableInPolyTime.fst (encPair encNat (encPair encNat (encList encNat))) encUnary
    have hb : ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => p.1.1) _ encNat := p1.fst'
    have hacc1 : ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => p.1.2.1) _ encNat :=
      p1.snd'.fst'
    have hacc2 : ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => p.1.2.2) _
        (encList encNat) := p1.snd'.snd'
    have hdiv := ComputableInPolyTime.binary_div' hacc1 hb
    have hmod := ComputableInPolyTime.binary_mod' hacc1 hb
    have hsing := (ComputableInPolyTime.cons encNat).comp
      (hmod.prod (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encNat).comp (hacc2.prod hsing)
    exact hdiv.prod happ
  obtain ⟨cL, dL, hlen_bd⟩ := hlen.polyBounded.exists_le
  obtain ⟨cC, dC, hcode_bd⟩ := hcode.polyBounded_length.exists_le
  let bound (x : γ) : ℕ :=
    2 * (encNat (code x)).length + 1 + (len x) * (2 * (encNat (code x)).length + 4) + 4
  have hbound_poly : PolyBounded (fun x => (encIn x).length) bound := by
    have h1 := PolyBounded.of_forall_le cL dL hlen_bd
    have h2 := PolyBounded.of_forall_le cC dC hcode_bd
    dsimp [bound]
    exact .add (.add (.add (.mul (.const 2) h2) (.const 1))
      (.mul h1 (.add (.mul (.const 2) h2) (.const 4)))) (.const 4)
  have hlist_enc_le : ∀ (l : List ℕ) (M : ℕ), (∀ d ∈ l, (encNat d).length ≤ M) →
      (encList encNat l).length ≤ l.length * (2 * M + 2) := by
    intro l M hall
    rw [length_encList]
    induction l with
    | nil => simp
    | cons d ds ih =>
      have hd := hall d List.mem_cons_self
      have hds := ih fun y hy => hall y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hfold := ComputableInPolyTime.foldlWith hbase hlist hinit hstep hbound_poly
    (fun x i hi => by
      rw [List.length_range] at hi
      have htake_len : ((List.range (len x)).take i).length = i := by
        rw [List.length_take, List.length_range, Nat.min_eq_left hi]
      have hf := foldl_decodeBaseDigits (base x) ((List.range (len x)).take i) (code x) []
      rw [htake_len, List.nil_append] at hf
      change (encPair encNat (encList encNat) _).length ≤ bound x
      rw [hf, length_encPair]
      have hdiv_len : (encNat (code x / base x ^ i)).length ≤ (encNat (code x)).length :=
        length_encNat_mono (Nat.div_le_self _ _)
      have hdec_len : (encList encNat (decodeBaseDigits (base x) i (code x))).length ≤
          i * (2 * (encNat (code x)).length + 2) := by
        have hl := hlist_enc_le (decodeBaseDigits (base x) i (code x)) (encNat (code x)).length
          fun d hd => length_encNat_mono (mem_decodeBaseDigits_le (base x) i (code x) d hd)
        rwa [length_decodeBaseDigits] at hl
      have hi_mul : i * (2 * (encNat (code x)).length + 2) ≤
          len x * (2 * (encNat (code x)).length + 4) :=
        Nat.mul_le_mul hi (by omega)
      change _ ≤ 2 * (encNat (code x)).length + 1 + len x * (2 * (encNat (code x)).length + 4) + 4
      linarith)
  exact hfold.snd'

/-- **Bounded-branching search tree (`B ^ k * (L + 1) ^ (e₀ + c)`).** -/
theorem DecidableInTimeO.of_boundedBranchingSearch {α : Type} [Inhabited α] {A : Set α}
    {enc : α ↪ List Bool} {κ : α → ℕ} {B e₀ C₀ : ℕ} (hB : 1 ≤ B)
    {seeds depthCap : α → ℕ} {verifyPath : (α × ℕ) × List ℕ → Bool}
    (hseeds : ComputableInPolyTime seeds enc encNat)
    (hseeds_le : ∀ a, seeds a ≤ C₀ * ((enc a).length + 1) ^ e₀)
    (hdepth : ComputableInPolyTime depthCap enc encUnary)
    (hparam : ComputableInPolyTime κ enc encNat)
    (hverify : ComputableInPolyTime verifyPath (encSeededPath enc) encBool)
    (hspec : ∀ a, a ∈ A ↔ ∃ seedIdx < seeds a, ∃ choices : List ℕ,
      choices.length = min (depthCap a) (κ a) ∧ (∀ r ∈ choices, r < B) ∧
        verifyPath ((a, seedIdx), choices) = true) :
    ∃ c : ℕ, DecidableInTimeO A enc fun a =>
      (B : ℝ) ^ (κ a) * ((enc a).length + 1) ^ (e₀ + c) := by
  let keff (a : α) : ℕ := min (depthCap a) (κ a)
  have hkeff : ComputableInPolyTime keff enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hdepth hparam
  let bpow (a : α) : ℕ := B ^ keff a
  have hbpow : ComputableInPolyTime bpow enc encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const B) hkeff
  let totalCount (a : α) : ℕ := seeds a * bpow a
  have htot : ComputableInPolyTime totalCount enc encNat :=
    ComputableInPolyTime.binary_mul' hseeds hbpow
  let checkIdx (p : α × ℕ) : Bool :=
    let bp := bpow p.1
    let sIdx := p.2 / bp
    let cIdx := p.2 % bp
    verifyPath ((p.1, sIdx), decodeBaseDigits B (keff p.1) cIdx)
  have hcheck : ComputableInPolyTime checkIdx (encWithIndex enc) encBool := by
    have hp1 := ComputableInPolyTime.fst enc encNat
    have hp2 := ComputableInPolyTime.snd enc encNat
    have hbp := hbpow.comp hp1
    have hsIdx := ComputableInPolyTime.binary_div' hp2 hbp
    have hcIdx := ComputableInPolyTime.binary_mod' hp2 hbp
    have hdec := computableInPolyTime_decodeBaseDigits
      (ComputableInPolyTime.const B) (hkeff.comp hp1) hcIdx
    exact hverify.comp ((hp1.prod hsIdx).prod hdec)
  have hidx_iff : ∀ a, a ∈ A ↔ ∃ i < totalCount a, checkIdx (a, i) = true := by
    intro a
    rw [hspec a]
    have hbp_pos : 0 < bpow a := pow_pos (by omega) _
    constructor
    · rintro ⟨sIdx, hsIdx, choices, hlen, hall, hv⟩
      obtain ⟨cIdx, hcIdx, hdec⟩ := exists_code_decodeBaseDigits hB choices hall
      rw [hlen] at hcIdx hdec
      have hcIdx' : cIdx < bpow a := hcIdx
      refine ⟨cIdx + bpow a * sIdx, ?_, ?_⟩
      · dsimp [totalCount]
        nlinarith
      · dsimp [checkIdx]
        rw [Nat.add_mul_div_left cIdx sIdx hbp_pos, Nat.div_eq_of_lt hcIdx', zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcIdx', hdec]
        exact hv
    · rintro ⟨i, hi, hv⟩
      dsimp [totalCount] at hi
      have hs_lt : i / bpow a < seeds a :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      exact ⟨i / bpow a, hs_lt, decodeBaseDigits B (keff a) (i % bpow a),
        length_decodeBaseDigits B (keff a) _,
        mem_decodeBaseDigits_lt hB (keff a) (i % bpow a), hv⟩
  obtain ⟨c₁, hdecO⟩ := DecidableInTimeO.of_boundedIndexSearch htot hcheck hidx_iff
  refine ⟨c₁, hdecO.mono (C₀ + 1) (fun a => ?_) (fun _ => by positivity)⟩
  dsimp only [totalCount, bpow, keff]
  set L := (enc a).length
  have hbpow_le : B ^ min (depthCap a) (κ a) ≤ B ^ κ a :=
    Nat.pow_le_pow_right hB (Nat.min_le_right _ _)
  have h1 : seeds a * B ^ min (depthCap a) (κ a) + 1 ≤
      (C₀ + 1) * (B ^ κ a * (L + 1) ^ e₀) := by
    have hs := hseeds_le a
    have hB_pos : 1 ≤ B ^ κ a := Nat.one_le_pow _ _ hB
    have hL_pos : 1 ≤ (L + 1) ^ e₀ := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have hmul : seeds a * B ^ min (depthCap a) (κ a) ≤ C₀ * (L + 1) ^ e₀ * B ^ κ a :=
      Nat.mul_le_mul hs hbpow_le
    nlinarith [Nat.mul_le_mul hB_pos hL_pos]
  have h2 : (seeds a * B ^ min (depthCap a) (κ a) + 1) * (L + 1) ^ c₁ ≤
      (C₀ + 1) * (B ^ κ a * (L + 1) ^ (e₀ + c₁)) := by
    calc (seeds a * B ^ min (depthCap a) (κ a) + 1) * (L + 1) ^ c₁
        ≤ (C₀ + 1) * (B ^ κ a * (L + 1) ^ e₀) * (L + 1) ^ c₁ :=
          Nat.mul_le_mul_right _ h1
      _ = (C₀ + 1) * (B ^ κ a * (L + 1) ^ (e₀ + c₁)) := by rw [pow_add]; ring
  have hcast : (((seeds a * B ^ min (depthCap a) (κ a) + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ c₁) ≤
      ((C₀ + 1 : ℕ) : ℝ) * ((B : ℝ) ^ κ a * ((L : ℝ) + 1) ^ (e₀ + c₁)) := by
    exact_mod_cast h2
  have hC0 : (0 : ℝ) ≤ (C₀ : ℝ) + 1 := by positivity
  push_cast at hcast ⊢
  linarith

/-- **`FPT` transfer for bounded-branching search trees.** -/
theorem mem_FPT_of_boundedBranchingSearch {α : Type} [Inhabited α] {A : Set α}
    {enc : α ↪ List Bool} {κ : α → ℕ} {B e₀ C₀ : ℕ} (hB : 1 ≤ B)
    {seeds depthCap : α → ℕ} {verifyPath : (α × ℕ) × List ℕ → Bool}
    (hseeds : ComputableInPolyTime seeds enc encNat)
    (hseeds_le : ∀ a, seeds a ≤ C₀ * ((enc a).length + 1) ^ e₀)
    (hdepth : ComputableInPolyTime depthCap enc encUnary)
    (hparam : ComputableInPolyTime κ enc encNat)
    (hverify : ComputableInPolyTime verifyPath (encSeededPath enc) encBool)
    (hspec : ∀ a, a ∈ A ↔ ∃ seedIdx < seeds a, ∃ choices : List ℕ,
      choices.length = min (depthCap a) (κ a) ∧ (∀ r ∈ choices, r < B) ∧
        verifyPath ((a, seedIdx), choices) = true) :
    A ∈ FPT enc κ := by
  obtain ⟨c, h⟩ := DecidableInTimeO.of_boundedBranchingSearch hB hseeds hseeds_le hdepth hparam
    hverify hspec
  refine ⟨fun k => B ^ k, e₀ + c, h.mono 1 (fun a => ?_) (fun _ => by positivity)⟩
  push_cast
  linarith

end BoundedBranchingSearch

/-! ### `(1, 2)`-Fibonacci branching search (`1.6181 ^ k * poly(L)`) -/

section FibonacciBranchingSearch

/-- Valid root-to-leaf decision paths in a `(1, 2)`-branching tree of budget `k`: `false` takes the
`-1` branch and `true` takes the `-2` branch. -/
inductive IsValidFibPath : ℕ → List Bool → Prop where
  /-- Budget `0` terminates immediately. -/
  | zero : IsValidFibPath 0 []
  /-- Budget `1` takes a single `-1` step. -/
  | one : IsValidFibPath 1 [false]
  /-- Budget `k + 2` taking the `-1` branch (`false`). -/
  | stepOne {k : ℕ} {p : List Bool} : IsValidFibPath (k + 1) p → IsValidFibPath (k + 2) (false :: p)
  /-- Budget `k + 2` taking the `-2` branch (`true`). -/
  | stepTwo {k : ℕ} {p : List Bool} : IsValidFibPath k p → IsValidFibPath (k + 2) (true :: p)

/-- Iterative Fibonacci pair `(Nat.fib m, Nat.fib (m + 1))`. -/
def fibPair (m : ℕ) : ℕ × ℕ :=
  (fun p : ℕ × ℕ => (p.2, p.1 + p.2))^[m] (0, 1)

theorem fibPair_eq (m : ℕ) : fibPair m = (Nat.fib m, Nat.fib (m + 1)) := by
  induction m with
  | zero => simp [fibPair]
  | succ m ih =>
    rw [fibPair, Function.iterate_succ_apply', ← fibPair, ih, Nat.fib_add_two, add_comm]

private lemma fib_le_two_pow : ∀ m : ℕ, Nat.fib m ≤ 2 ^ m
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Nat.fib_add_two]
    have h1 := fib_le_two_pow m
    have h2 := fib_le_two_pow (m + 1)
    calc Nat.fib m + Nat.fib (m + 1)
        ≤ 2 ^ m + 2 ^ (m + 1) := Nat.add_le_add h1 h2
      _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)) _
      _ = 2 ^ (m + 2) := by rw [pow_succ]; ring

/-- Computing `Nat.fib (m a)` in binary from unary `m a` runs in polynomial time. -/
theorem computableInPolyTime_fib {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => Nat.fib (m x)) encIn encNat := by
  let stepP (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1 + p.2)
  have hstepP : ComputableInPolyTime stepP (encPair encNat encNat) (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encNat encNat).prod
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.snd encNat encNat))
  have hinitP : ComputableInPolyTime (fun _ : γ => ((0 : ℕ), (1 : ℕ)))
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1)
  obtain ⟨cm, dm, hm_bd⟩ := hm.polyBounded.exists_le
  let bound (x : γ) : ℕ := 4 * (m x + 2) + 8
  have hbound : PolyBounded (fun x => (encIn x).length) bound :=
    .add (.mul (.const 4) (.add (PolyBounded.of_forall_le cm dm hm_bd) (.const 2))) (.const 8)
  have hiter := ComputableInPolyTime.iterate hm hinitP hstepP hbound (fun x i hi => by
    change (encPair encNat encNat (fibPair i)).length ≤ bound x
    rw [fibPair_eq, length_encPair]
    have hlen_le : ∀ r : ℕ, (encNat (Nat.fib r)).length ≤ r + 1 := fun r => by
      have hf := fib_le_two_pow r
      have hp2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hlt : Nat.fib r < 2 ^ (r + 1) := by rw [pow_succ]; omega
      simpa only [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le.mpr hlt)
    have h1 := hlen_le i
    have h2 := hlen_le (i + 1)
    change _ ≤ 4 * (m x + 2) + 8
    linarith)
  exact hiter.fst'.of_enc_eq fun x => by
    change encNat (fibPair (m x)).1 = encNat (Nat.fib (m x))
    rw [fibPair_eq]

/-- Golden-ratio bound `Nat.fib (k + 2) ≤ 2 * 1.6181 ^ k` (`1 + 1.6181 ≤ 1.6181 ^ 2`). -/
theorem fib_add_two_le_golden : ∀ k : ℕ, (Nat.fib (k + 2) : ℝ) ≤ 2 * (1.6181 : ℝ) ^ k
  | 0 => by have : Nat.fib 2 = 1 := rfl; rw [this]; norm_num
  | 1 => by have : Nat.fib 3 = 2 := rfl; rw [this]; norm_num
  | k + 2 => by
    have h1 := fib_add_two_le_golden k
    have h2 := fib_add_two_le_golden (k + 1)
    have hrec : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hphi : (1 : ℝ) + 1.6181 ≤ (1.6181 : ℝ) ^ 2 := by norm_num
    calc (Nat.fib (k + 4) : ℝ)
        = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by exact_mod_cast hrec
      _ ≤ 2 * (1.6181 : ℝ) ^ k + 2 * (1.6181 : ℝ) ^ (k + 1) := add_le_add h1 h2
      _ = 2 * (1.6181 : ℝ) ^ k * (1 + 1.6181) := by rw [pow_succ]; ring
      _ ≤ 2 * (1.6181 : ℝ) ^ k * (1.6181 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 2 * (1.6181 : ℝ) ^ (k + 2) := by rw [pow_add]; ring

/-- One step of the iterative `(1, 2)`-Fibonacci path decoder on `((rem, code), path)`. -/
def fibDecodeStep (s : (ℕ × ℕ) × List Bool) : (ℕ × ℕ) × List Bool :=
  if s.1.1 = 0 then s
  else if s.1.1 = 1 then ((0, 0), s.2 ++ [false])
  else
    let f := Nat.fib (s.1.1 + 1)
    if s.1.2 < f then ((s.1.1 - 1, s.1.2), s.2 ++ [false])
    else ((s.1.1 - 2, s.1.2 - f), s.2 ++ [true])

/-- Iterative `(1, 2)`-Fibonacci tree decoder producing a root-to-leaf `List Bool` path from
`code < Nat.fib (k + 2)`. -/
def fibDecode (k code : ℕ) : List Bool :=
  (fibDecodeStep^[k] ((k, code), [])).2

private lemma fibDecodeStep_iterate_zero (code : ℕ) (path : List Bool) :
    ∀ t : ℕ, fibDecodeStep^[t] ((0, code), path) = ((0, code), path)
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply]
    exact fibDecodeStep_iterate_zero code path t

private lemma fibDecodeStep_iterate_exact :
    ∀ (k t : ℕ), k ≤ t → ∀ (code : ℕ) (path : List Bool),
      (fibDecodeStep^[t] ((k, code), path)).2 = path ++ fibDecode k code := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t hkt code path
    rcases k with _ | _ | k'
    · rw [fibDecodeStep_iterate_zero]
      have h0 : fibDecode 0 code = [] := rfl
      rw [h0, List.append_nil]
    · rcases t with _ | t'
      · omega
      · have hs1 : fibDecodeStep ((1, code), path) = ((0, 0), path ++ [false]) := rfl
        have hd1 : fibDecode 1 code = [false] := rfl
        rw [Function.iterate_succ_apply, hs1, fibDecodeStep_iterate_zero, hd1]
    · rcases t with _ | t'
      · omega
      · have hs2 : fibDecodeStep ((k' + 2, code), path) =
            if code < Nat.fib (k' + 3) then ((k' + 1, code), path ++ [false])
            else ((k', code - Nat.fib (k' + 3)), path ++ [true]) := rfl
        have hd2 : fibDecode (k' + 2) code =
            (fibDecodeStep^[k' + 1] (if code < Nat.fib (k' + 3) then ((k' + 1, code), [false])
              else ((k', code - Nat.fib (k' + 3)), [true]))).2 := rfl
        rw [Function.iterate_succ_apply, hs2, hd2]
        split_ifs with _hlt
        · have h1 := ih (k' + 1) (by omega) t' (by omega) code (path ++ [false])
          have h2 := ih (k' + 1) (by omega) (k' + 1) le_rfl code [false]
          rw [h1, h2, List.append_assoc]
        · have h1 := ih k' (by omega) t' (by omega) (code - Nat.fib (k' + 3)) (path ++ [true])
          have h2 := ih k' (by omega) (k' + 1) (by omega) (code - Nat.fib (k' + 3)) [true]
          rw [h1, h2, List.append_assoc]

private lemma fibDecode_add_two (k' code : ℕ) :
    fibDecode (k' + 2) code =
      if code < Nat.fib (k' + 3) then false :: fibDecode (k' + 1) code
      else true :: fibDecode k' (code - Nat.fib (k' + 3)) := by
  have hd2 : fibDecode (k' + 2) code =
      (fibDecodeStep^[k' + 1] (if code < Nat.fib (k' + 3) then ((k' + 1, code), [false])
        else ((k', code - Nat.fib (k' + 3)), [true]))).2 := rfl
  rw [hd2]
  split_ifs with _hlt
  · rw [fibDecodeStep_iterate_exact (k' + 1) (k' + 1) le_rfl code [false], List.singleton_append]
  · rw [fibDecodeStep_iterate_exact k' (k' + 1) (by omega) (code - Nat.fib (k' + 3)) [true],
      List.singleton_append]

/-- Every `fibDecode k code` produces a valid `(1, 2)`-branching path `IsValidFibPath k`. -/
theorem isValidFibPath_fibDecode : ∀ k code : ℕ, IsValidFibPath k (fibDecode k code) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro code
    rcases k with _ | _ | k'
    · exact IsValidFibPath.zero
    · exact IsValidFibPath.one
    · rw [fibDecode_add_two]
      split_ifs with _hlt
      · exact IsValidFibPath.stepOne (ih (k' + 1) (by omega) code)
      · exact IsValidFibPath.stepTwo (ih k' (by omega) _)

/-- Surjectivity of `fibDecode k` over `code < Nat.fib (k + 2)`: every valid `(1, 2)`-branching
path is hit. -/
theorem exists_code_fibDecode :
    ∀ {k : ℕ} {p : List Bool}, IsValidFibPath k p →
      ∃ code < Nat.fib (k + 2), fibDecode k code = p
  | _, _, .zero => ⟨0, by decide, rfl⟩
  | _, _, .one => ⟨0, by decide, rfl⟩
  | k' + 2, _, .stepOne hp => by
    obtain ⟨c₁, hc₁, hdec₁⟩ := exists_code_fibDecode hp
    have hc₁' : c₁ < Nat.fib (k' + 3) := hc₁
    have hlt_tot : c₁ < Nat.fib (k' + 2 + 2) := by
      change c₁ < Nat.fib (k' + 4)
      have : Nat.fib (k' + 4) = Nat.fib (k' + 2) + Nat.fib (k' + 3) := Nat.fib_add_two
      omega
    refine ⟨c₁, hlt_tot, ?_⟩
    rw [fibDecode_add_two, ite_eq_left hc₁', hdec₁]
  | k' + 2, _, .stepTwo hp => by
    obtain ⟨c₂, hc₂, hdec₂⟩ := exists_code_fibDecode hp
    refine ⟨Nat.fib (k' + 3) + c₂, ?_, ?_⟩
    · change Nat.fib (k' + 3) + c₂ < Nat.fib (k' + 4)
      have : Nat.fib (k' + 4) = Nat.fib (k' + 2) + Nat.fib (k' + 3) := Nat.fib_add_two
      omega
    · have hnot_lt : ¬(Nat.fib (k' + 3) + c₂ < Nat.fib (k' + 3)) := by omega
      have hsub_c : Nat.fib (k' + 3) + c₂ - Nat.fib (k' + 3) = c₂ := by omega
      rw [fibDecode_add_two, ite_eq_right hnot_lt, hsub_c, hdec₂]

/-- Polynomial-time computability of `fibDecode (len x) (code x)` when `len` is unary and `code` is
binary. -/
theorem computableInPolyTime_fibDecode {γ : Type} {encIn : γ ↪ List Bool} {len code : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encNat) :
    ComputableInPolyTime (fun x => fibDecode (len x) (code x)) encIn encBits := by
  let encSt : ((ℕ × ℕ) × List Bool) ↪ List Bool := encPair (encPair encUnary encNat) encBits
  have hinit : ComputableInPolyTime (fun x => (((len x, code x), ([] : List Bool)))) encIn encSt :=
    (hlen.prod hcode).prod (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime fibDecodeStep encSt encSt := by
    let p1 := ComputableInPolyTime.fst (encPair encUnary encNat) encBits
    let p2 := ComputableInPolyTime.snd (encPair encUnary encNat) encBits
    have hrem : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.1.1) encSt encUnary :=
      p1.fst'
    have hcd : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.1.2) encSt encNat :=
      p1.snd'
    have hfib : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => Nat.fib (s.1.1 + 1))
        encSt encNat := by
      have hrem1 : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.1.1 + 1)
          encSt encUnary := by fun_prop
      exact computableInPolyTime_fib hrem1
    have hc0 : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => decide (s.1.1 = 0))
        encSt encBool := by fun_prop
    have hc1 : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => decide (s.1.1 = 1))
        encSt encBool := by fun_prop
    have hlt : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × List Bool => decide (s.1.2 < Nat.fib (s.1.1 + 1))) encSt encBool :=
      ComputableInPolyTime.binary_lt' hcd hfib
    have hfalseApp : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.2 ++ [false])
        encSt encBits :=
      ComputableInPolyTime.bitsAppend p2 (ComputableInPolyTime.const [false])
    have htrueApp : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.2 ++ [true])
        encSt encBits :=
      ComputableInPolyTime.bitsAppend p2 (ComputableInPolyTime.const [true])
    have hb1 : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × List Bool => (((0 : ℕ), (0 : ℕ)), s.2 ++ [false])) encSt encSt :=
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 0)).prod hfalseApp
    have hrem_sub1 : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.1.1 - 1)
        encSt encUnary := by fun_prop
    have hrem_sub2 : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool => s.1.1 - 2)
        encSt encUnary := by fun_prop
    have hbL : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × List Bool => ((s.1.1 - 1, s.1.2), s.2 ++ [false])) encSt encSt :=
      (hrem_sub1.prod hcd).prod hfalseApp
    have hbR : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × List Bool =>
          ((s.1.1 - 2, s.1.2 - Nat.fib (s.1.1 + 1)), s.2 ++ [true])) encSt encSt :=
      (hrem_sub2.prod (ComputableInPolyTime.binary_sub' hcd hfib)).prod htrueApp
    have hinner := ComputableInPolyTime.ite hlt hbL hbR
    have hmid := ComputableInPolyTime.ite hc1 hb1 hinner
    exact (ComputableInPolyTime.ite hc0 ComputableInPolyTime.id' hmid).of_enc_eq fun s => by
      simp only [fibDecodeStep, decide_eq_true_iff]
  obtain ⟨cL, dL, hlen_bd⟩ := hlen.polyBounded.exists_le
  obtain ⟨cC, dC, hcode_bd⟩ := hcode.polyBounded_length.exists_le
  let bound (x : γ) : ℕ := 5 * len x + 2 * (encNat (code x)).length + 8
  have hbound : PolyBounded (fun x => (encIn x).length) bound :=
    .add (.add (.mul (.const 5) (PolyBounded.of_forall_le cL dL hlen_bd))
      (.mul (.const 2) (PolyBounded.of_forall_le cC dC hcode_bd))) (.const 8)
  have hinv : ∀ x i,
      let s := fibDecodeStep^[i] ((len x, code x), [])
      s.1.1 ≤ len x ∧ s.1.2 ≤ code x ∧ s.2.length ≤ i := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      dsimp only [fibDecodeStep]
      split_ifs
      · omega
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
  have hiter := ComputableInPolyTime.iterate hlen hinit hstep hbound (fun x i hi => by
    let s := fibDecodeStep^[i] ((len x, code x), [])
    obtain ⟨h1, h2, h3⟩ := hinv x i
    have h1' : s.1.1 ≤ len x := h1
    have h3' : s.2.length ≤ i := h3
    have hc_le : (encNat s.1.2).length ≤ (encNat (code x)).length := length_encNat_mono h2
    have hlen_s : (encSt s).length =
        2 * (2 * s.1.1 + 1 + (encNat s.1.2).length) + 1 + s.2.length := by
      rcases s with ⟨⟨r, c⟩, p⟩
      simp [encSt]
    change (encSt s).length ≤ bound x
    rw [hlen_s]
    change _ ≤ 5 * len x + 2 * (encNat (code x)).length + 8
    linarith)
  exact hiter.snd'

/-- **`(1, 2)`-Fibonacci branching search (`1.6181 ^ k * (L + 1) ^ (e₀ + c)`).** -/
theorem DecidableInTimeO.of_fibonacciBranchingSearch {α : Type} [Inhabited α] {A : Set α}
    {enc : α ↪ List Bool} {κ : α → ℕ} {e₀ C₀ : ℕ}
    {seeds depthCap : α → ℕ} {verifyPath : (α × ℕ) × List Bool → Bool}
    (hseeds : ComputableInPolyTime seeds enc encNat)
    (hseeds_le : ∀ a, seeds a ≤ C₀ * ((enc a).length + 1) ^ e₀)
    (hdepth : ComputableInPolyTime depthCap enc encUnary)
    (hparam : ComputableInPolyTime κ enc encNat)
    (hverify : ComputableInPolyTime verifyPath (encSeededFibPath enc) encBool)
    (hspec : ∀ a, a ∈ A ↔ ∃ seedIdx < seeds a, ∃ choices : List Bool,
      IsValidFibPath (min (depthCap a) (κ a)) choices ∧
        verifyPath ((a, seedIdx), choices) = true) :
    ∃ c : ℕ, DecidableInTimeO A enc fun a =>
      (1.6181 : ℝ) ^ (κ a) * ((enc a).length + 1) ^ (e₀ + c) := by
  let keff (a : α) : ℕ := min (depthCap a) (κ a)
  have hkeff : ComputableInPolyTime keff enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hdepth hparam
  have hkeff2 : ComputableInPolyTime (fun a => keff a + 2) enc encUnary := by fun_prop
  let fcount (a : α) : ℕ := Nat.fib (keff a + 2)
  have hfcount : ComputableInPolyTime fcount enc encNat := computableInPolyTime_fib hkeff2
  let totalCount (a : α) : ℕ := seeds a * fcount a
  have htot : ComputableInPolyTime totalCount enc encNat :=
    ComputableInPolyTime.binary_mul' hseeds hfcount
  let checkIdx (p : α × ℕ) : Bool :=
    let fc := fcount p.1
    let sIdx := p.2 / fc
    let cIdx := p.2 % fc
    verifyPath ((p.1, sIdx), fibDecode (keff p.1) cIdx)
  have hcheck : ComputableInPolyTime checkIdx (encWithIndex enc) encBool := by
    have hp1 := ComputableInPolyTime.fst enc encNat
    have hp2 := ComputableInPolyTime.snd enc encNat
    have hfc := hfcount.comp hp1
    have hsIdx := ComputableInPolyTime.binary_div' hp2 hfc
    have hcIdx := ComputableInPolyTime.binary_mod' hp2 hfc
    have hdec := computableInPolyTime_fibDecode (hkeff.comp hp1) hcIdx
    exact hverify.comp ((hp1.prod hsIdx).prod hdec)
  have hidx_iff : ∀ a, a ∈ A ↔ ∃ i < totalCount a, checkIdx (a, i) = true := by
    intro a
    rw [hspec a]
    have hfc_pos : 0 < fcount a := Nat.fib_pos.mpr (by omega)
    constructor
    · rintro ⟨sIdx, hsIdx, choices, hvalid, hv⟩
      obtain ⟨cIdx, hcIdx, hdec⟩ := exists_code_fibDecode hvalid
      have hcIdx' : cIdx < fcount a := hcIdx
      refine ⟨cIdx + fcount a * sIdx, ?_, ?_⟩
      · dsimp [totalCount]
        nlinarith
      · dsimp [checkIdx]
        rw [Nat.add_mul_div_left cIdx sIdx hfc_pos, Nat.div_eq_of_lt hcIdx', zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcIdx', hdec]
        exact hv
    · rintro ⟨i, hi, hv⟩
      dsimp [totalCount] at hi
      have hs_lt : i / fcount a < seeds a :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      exact ⟨i / fcount a, hs_lt, fibDecode (keff a) (i % fcount a),
        isValidFibPath_fibDecode _ _, hv⟩
  obtain ⟨c₁, hdecO⟩ := DecidableInTimeO.of_boundedIndexSearch htot hcheck hidx_iff
  refine ⟨c₁, hdecO.mono (2 * C₀ + 2) (fun a => ?_) (fun _ => by positivity)⟩
  dsimp only [totalCount, fcount, keff]
  set L := (enc a).length
  have hfib_le : (Nat.fib (min (depthCap a) (κ a) + 2) : ℝ) ≤ 2 * (1.6181 : ℝ) ^ (κ a) := by
    calc (Nat.fib (min (depthCap a) (κ a) + 2) : ℝ)
        ≤ 2 * (1.6181 : ℝ) ^ min (depthCap a) (κ a) := fib_add_two_le_golden _
      _ ≤ 2 * (1.6181 : ℝ) ^ (κ a) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Nat.min_le_right _ _)
  have hs_real : (seeds a : ℝ) ≤ (C₀ : ℝ) * ((L : ℝ) + 1) ^ e₀ := by
    exact_mod_cast hseeds_le a
  have hphi_ge1 : (1 : ℝ) ≤ (1.6181 : ℝ) ^ (κ a) :=
    one_le_pow₀ (by norm_num)
  have hL_ge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ e₀ :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hprod : ((seeds a * Nat.fib (min (depthCap a) (κ a) + 2) + 1 : ℕ) : ℝ) ≤
      (2 * (C₀ : ℝ) + 2) * ((1.6181 : ℝ) ^ (κ a) * ((L : ℝ) + 1) ^ e₀) := by
    push_cast
    have hmul : (seeds a : ℝ) * (Nat.fib (min (depthCap a) (κ a) + 2) : ℝ) ≤
        ((C₀ : ℝ) * ((L : ℝ) + 1) ^ e₀) * (2 * (1.6181 : ℝ) ^ (κ a)) :=
      mul_le_mul hs_real hfib_le (by positivity) (by positivity)
    have hone : (1 : ℝ) ≤ (1.6181 : ℝ) ^ (κ a) * ((L : ℝ) + 1) ^ e₀ :=
      one_le_mul_of_one_le_of_one_le hphi_ge1 hL_ge1
    nlinarith
  have hmain : ((seeds a * Nat.fib (min (depthCap a) (κ a) + 2) + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ c₁ ≤
      (2 * (C₀ : ℝ) + 2) * ((1.6181 : ℝ) ^ (κ a) * ((L : ℝ) + 1) ^ (e₀ + c₁)) := by
    calc ((seeds a * Nat.fib (min (depthCap a) (κ a) + 2) + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ c₁
        ≤ (2 * (C₀ : ℝ) + 2) * ((1.6181 : ℝ) ^ (κ a) * ((L : ℝ) + 1) ^ e₀) *
            ((L : ℝ) + 1) ^ c₁ :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2 * (C₀ : ℝ) + 2) * ((1.6181 : ℝ) ^ (κ a) * ((L : ℝ) + 1) ^ (e₀ + c₁)) := by
          rw [pow_add]; ring
  have hC0 : (0 : ℝ) ≤ 2 * (C₀ : ℝ) + 2 := by positivity
  push_cast at hmain ⊢
  linarith

/-- **`FPT` transfer for `(1, 2)`-Fibonacci branching search trees.** -/
theorem mem_FPT_of_fibonacciBranchingSearch {α : Type} [Inhabited α] {A : Set α}
    {enc : α ↪ List Bool} {κ : α → ℕ} {e₀ C₀ : ℕ}
    {seeds depthCap : α → ℕ} {verifyPath : (α × ℕ) × List Bool → Bool}
    (hseeds : ComputableInPolyTime seeds enc encNat)
    (hseeds_le : ∀ a, seeds a ≤ C₀ * ((enc a).length + 1) ^ e₀)
    (hdepth : ComputableInPolyTime depthCap enc encUnary)
    (hparam : ComputableInPolyTime κ enc encNat)
    (hverify : ComputableInPolyTime verifyPath (encSeededFibPath enc) encBool)
    (hspec : ∀ a, a ∈ A ↔ ∃ seedIdx < seeds a, ∃ choices : List Bool,
      IsValidFibPath (min (depthCap a) (κ a)) choices ∧
        verifyPath ((a, seedIdx), choices) = true) :
    A ∈ FPT enc κ := by
  obtain ⟨c, h⟩ := DecidableInTimeO.of_fibonacciBranchingSearch hseeds hseeds_le hdepth hparam
    hverify hspec
  refine ⟨fun k => 2 ^ k, e₀ + c, h.mono 1 (fun a => ?_) (fun _ => by positivity)⟩
  have hpow : (1.6181 : ℝ) ^ (κ a) ≤ (2 : ℝ) ^ (κ a) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (κ a)
  have hmul := mul_le_mul_of_nonneg_right hpow
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1) ^ (e₀ + c))
  push_cast
  linarith

end FibonacciBranchingSearch

end Cslib.Complexity
