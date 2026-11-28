module
public import CslibFrontier.Computability.Complexity.Parameterized.ParamReductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Witness Enumeration for `FPT` and `XP` Algorithms

This module provides unary integer division and modulo (`unary_div'`, `unary_mod'`), big-endian
base-`B` digit decoding (`decodeDigits`), and uniform unary-padded bounded-witness enumeration
theorems (`mem_FPT_of_boundedWitness` and `mem_XP_of_boundedWitness`) on multi-tape Turing
machines, establishing `FPT` or `XP` membership from polynomial-time witness checkers on
bounded-length digit tuples.
-/

public section

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM ComputableInPolyTime

namespace CslibFrontier.Complexity

/-! ### Unary Division, Modulo, and Base-`B` Digit Decoding -/

/-- Exact integer division `a / b` computed directly on unary natural numbers. -/
@[expose]
def unaryDivAux (a b : ℕ) : ℕ :=
  ((List.range a).filter fun q => decide (0 < b) && decide (b * (q + 1) ≤ a)).length

private theorem unaryDivAux_eq (a b : ℕ) : unaryDivAux a b = a / b := by
  unfold unaryDivAux
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hdiv_le : a / b ≤ a := Nat.div_le_self a b
    have hlt_iff : ∀ q, q < a ∧ b * (q + 1) ≤ a ↔ q < a / b := by
      intro q; constructor
      · rintro ⟨_, hle⟩
        have := Nat.div_le_div_right (c := b) hle
        rw [Nat.mul_div_cancel_left _ hb_pos] at this; omega
      · intro hlt
        refine ⟨hlt.trans_le hdiv_le, ?_⟩
        calc b * (q + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hlt
          _ ≤ a := Nat.mul_div_le a b
    have hgen : ∀ n k, k ≤ n → (∀ q < n, (decide (b * (q + 1) ≤ a) = true ↔ q < k)) →
        (List.range n).filter (fun q => decide (b * (q + 1) ≤ a)) = List.range k := by
      intro n; induction n with
      | zero => intro k hk _; rw [show k = 0 by omega]; rfl
      | succ n ih =>
        intro k hk hiff
        rw [List.range_succ, List.filter_append, List.filter_singleton]
        by_cases hkn : k ≤ n
        · have hf : decide (b * (n + 1) ≤ a) = false :=
            Bool.eq_false_iff.mpr fun h => by
              have := (hiff n (Nat.lt_succ_self n)).mp h; omega
          rw [hf]
          simp only [Bool.cond_false, List.append_nil]
          exact ih k hkn fun q hq => hiff q (Nat.lt_succ_of_lt hq)
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          have ht : decide (b * (n + 1) ≤ a) = true :=
            (hiff n (Nat.lt_succ_self n)).mpr (Nat.lt_succ_self n)
          rw [ht]
          simp only [Bool.cond_true]
          rw [ih n le_rfl (fun q hq =>
            ⟨fun _ => hq, fun _ => (hiff q (Nat.lt_succ_of_lt hq)).mpr (Nat.lt_succ_of_lt hq)⟩),
            List.range_succ]
    have hfilt : (List.range a).filter (fun q => decide (0 < b) && decide (b * (q + 1) ≤ a)) =
        List.range (a / b) := by
      simp only [hb_pos, decide_true, Bool.true_and]
      exact hgen a (a / b) hdiv_le fun q hq => by
        rw [decide_eq_true_eq, ← hlt_iff q]; exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
    rw [hfilt, List.length_range]

theorem computableInPolyTime_unary_div_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) (encPair encUnary encUnary) encUnary := by
  have haux : ComputableInPolyTime (fun p : ℕ × ℕ => unaryDivAux p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    unfold unaryDivAux
    polytime
  exact haux.of_enc_eq fun p => congrArg encUnary (unaryDivAux_eq p.1 p.2).symm

@[fun_prop]
theorem unary_div' {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x / b x) encIn encUnary :=
  (computableInPolyTime_unary_div_pair.comp (ha.prod hb)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem unary_mod' {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x % b x) encIn encUnary :=
  (unary_sub' ha (unary_mul' hb (unary_div' ha hb))).of_enc_eq fun x =>
    congrArg encUnary (by have := Nat.div_add_mod (a x) (b x); omega)

/-- Single step of big-endian base-`base` digit extraction. -/
@[expose]
def decodeDigitsStep (base : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 / base, (st.1 % base) :: st.2)

/-- Extract `len` base-`base` digits from `g` in big-endian order. -/
@[expose]
def decodeDigits (base len g : ℕ) : List ℕ :=
  ((decodeDigitsStep base)^[len] (g, [])).2

private theorem decodeDigitsStep_iter_len (base : ℕ) :
    ∀ (len g : ℕ) (acc : List ℕ),
      ((decodeDigitsStep base)^[len] (g, acc)).2.length = len + acc.length
  | 0, _, _ => by simp
  | len + 1, g, acc => by
    rw [Function.iterate_succ_apply, decodeDigitsStep, decodeDigitsStep_iter_len]
    simp only [List.length_cons]; omega

theorem decodeDigits_length (base len g : ℕ) : (decodeDigits base len g).length = len := by
  simpa [decodeDigits] using decodeDigitsStep_iter_len base len g []

private theorem decodeDigitsStep_iter_lt (base : ℕ) (hb : 1 ≤ base) :
    ∀ (len g : ℕ) (acc : List ℕ), (∀ d ∈ acc, d < base) →
      ∀ d ∈ ((decodeDigitsStep base)^[len] (g, acc)).2, d < base
  | 0, _, _, hacc => hacc
  | len + 1, g, acc, hacc => by
    rw [Function.iterate_succ_apply, decodeDigitsStep]
    refine decodeDigitsStep_iter_lt base hb len (g / base) ((g % base) :: acc) fun d hd => ?_
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact Nat.mod_lt g (by omega)
    · exact hacc d hd'

theorem decodeDigits_lt (base len g : ℕ) (hb : 1 ≤ base) :
    ∀ d ∈ decodeDigits base len g, d < base :=
  decodeDigitsStep_iter_lt base hb len g [] fun _ h => False.elim (List.not_mem_nil h)

private def encodeDigits (base : ℕ) : List ℕ → ℕ :=
  List.foldl (fun acc d => acc * base + d) 0

private theorem encodeDigits_append_singleton (base : ℕ) (ds : List ℕ) (d : ℕ) :
    encodeDigits base (ds ++ [d]) = encodeDigits base ds * base + d := by
  simp [encodeDigits]

private theorem encodeDigits_lt (base : ℕ) (_hb : 1 ≤ base) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < base) : encodeDigits base ds < base ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [encodeDigits]
  | append_singleton ds d ih =>
    rw [encodeDigits_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have h1 := ih fun x hx => hds x (List.mem_append_left _ hx)
    have h2 := hds d (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hmul : (encodeDigits base ds + 1) * base ≤ base ^ ds.length * base :=
      Nat.mul_le_mul_right base h1
    nlinarith

private theorem decodeDigitsStep_encode (base : ℕ) (hb : 1 ≤ base) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < base) :
    ∀ acc : List ℕ,
      ((decodeDigitsStep base)^[ds.length] (encodeDigits base ds, acc)).2 = ds ++ acc := by
  induction ds using List.reverseRecOn with
  | nil => intro acc; simp [encodeDigits]
  | append_singleton ds d ih =>
    intro acc
    have hd : d < base := hds d (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hds' : ∀ x ∈ ds, x < base := fun x hx => hds x (List.mem_append_left _ hx)
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply, decodeDigitsStep,
      encodeDigits_append_singleton]
    have hdiv : (encodeDigits base ds * base + d) / base = encodeDigits base ds := by
      rw [mul_comm _ base, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.add_zero]
    have hmod : (encodeDigits base ds * base + d) % base = d := by
      rw [mul_comm _ base, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    rw [hdiv, hmod, ih hds' (d :: acc)]
    simp [List.append_assoc]

theorem exists_decodeDigits_eq (base : ℕ) (hb : 1 ≤ base) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < base) :
    ∃ g < base ^ ds.length, decodeDigits base ds.length g = ds :=
  ⟨encodeDigits base ds, encodeDigits_lt base hb ds hds, by
    simpa [decodeDigits] using decodeDigitsStep_encode base hb ds hds []⟩

theorem computableInPolyTime_decodeDigits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeDigits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encState := encPair encUnary (encList encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List ℕ) => decodeDigitsStep q.1 q.2)
      (encPair encUnary encState) encState := by
    unfold decodeDigitsStep
    polytime
  have hspec :=
    ComputableInPolyTime.iterateWith_spec
      (encIn := encIn) (encPar := encUnary) (encState := encState)
      (par := fun p => p.1.1)
      (count := fun p => p.1.2)
      (init := fun p => (p.2, ([] : List ℕ)))
      (step := decodeDigitsStep)
      ((fst _ _).comp (fst _ _))
      ((snd _ _).comp (fst _ _))
      ((snd _ _).prod (const ([] : List ℕ)))
      hstep
      (invariant := fun p i st => st.1 ≤ p.2 ∧ st.2.length = i ∧ ∀ x ∈ st.2, x ≤ p.2)
      (fun _ => ⟨le_rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩)
      (fun p i st _ ⟨h1, h2, h3⟩ => by
        refine ⟨(Nat.div_le_self _ _).trans h1, by simp [decodeDigitsStep, h2], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (Nat.mod_le _ _).trans h1
        · exact h3 x hx')
      (size := fun p => 3 * ((encIn p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 3 2 fun _ => le_rfl)
      (fun p i st hi ⟨h1, h2, h3⟩ => by
        let L := (encIn p).length
        have hlenL : p.1.2 ≤ L := by
          have ha : (encUnary p.1.2).length ≤ (encPair encUnary encUnary p.1).length :=
            length_le_encPair_right _ _ _
          have hb : (encPair encUnary encUnary p.1).length ≤ L :=
            length_le_encPair_left _ _ _
          have hc : (encUnary p.1.2).length = p.1.2 := by simp [encUnary_apply]
          omega
        have hgL : p.2 ≤ L := by
          have ha : (encUnary p.2).length ≤ L := length_le_encPair_right _ _ p
          have hc : (encUnary p.2).length = p.2 := by simp [encUnary_apply]
          omega
        have hlist : (encList encUnary st.2).length ≤ st.2.length * (2 * L + 1) :=
          length_encList_le encUnary st.2 fun x hx => by
            have hc : (encUnary x).length = x := by simp [encUnary_apply]
            have hxL := (h3 x hx).trans hgL
            omega
        have hst1 : (encUnary st.1).length ≤ L := by
          have hc : (encUnary st.1).length = st.1 := by simp [encUnary_apply]
          omega
        have hst2 : st.2.length ≤ L := by omega
        change (encPair encUnary (encList encUnary) st).length ≤ 3 * (L + 1) ^ 2
        rw [length_encPair]
        have hmul : st.2.length * (2 * L + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul_right _ hst2
        nlinarith)
  exact ((snd encUnary (encList encUnary)).comp hspec.1).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_decodeDigits_comp {α : Type} {encIn : α ↪ List Bool}
    {base len g : α → ℕ}
    (hb : ComputableInPolyTime base encIn encUnary)
    (hl : ComputableInPolyTime len encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decodeDigits (base x) (len x) (g x))
      encIn (encList encUnary) :=
  (computableInPolyTime_decodeDigits.comp ((hb.prod hl).prod hg)).of_enc_eq fun _ => rfl

/-! ### Uniform Bounded-Witness `FPT` and `XP` Membership Theorems -/

/-- Uniform bounded-witness `FPT` theorem: if membership in `L` is characterized by the existence
of a digit list `ws : List ℕ` of length `len x` with entries `< base x` verified in polynomial
time, and both `base x` and `len x` are bounded by functions of `κ x`, then `L ∈ FPT enc κ`. -/
theorem mem_FPT_of_boundedWitness {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {L : Set α}
    (base len : α → ℕ) (check : α × List ℕ → Bool)
    (hbase : ComputableInPolyTime base enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hcheck : ComputableInPolyTime check (encPair enc (encList encUnary)) encBool)
    (hbase_pos : ∀ x, 1 ≤ base x)
    (Bbase Blen : ℕ → ℕ)
    (hbase_le : ∀ x, base x ≤ Bbase (κ x))
    (hlen_le : ∀ x, len x ≤ Blen (κ x))
    (hiff : ∀ x, x ∈ L ↔
      ∃ ws : List ℕ, ws.length = len x ∧ (∀ w ∈ ws, w < base x) ∧ check (x, ws) = true) :
    L ∈ FPT enc κ := by
  let padExp (x : α) : ℕ := base x * len x
  have hpadExp : ComputableInPolyTime padExp enc encUnary := unary_mul' hbase hlen
  let searchPadded (p : α × ℕ) : Bool :=
    (List.range p.2).any fun g => check (p.1, decodeDigits (base p.1) (len p.1) g)
  have hpad : ComputableInPolyTime searchPadded (encPair enc encUnary) encBool := by
    dsimp only [searchPadded]
    polytime
  obtain ⟨C, D, hO⟩ := hpad.exists_computableInO_pad hpadExp
  have hbound (x : α) :
      C * 2 ^ (D * padExp x) * ((enc x).length + 1) ^ D ≤
        (C * 2 ^ (D * (Bbase (κ x) * Blen (κ x)))) * ((enc x).length + 1) ^ D := by
    have hpe : padExp x ≤ Bbase (κ x) * Blen (κ x) :=
      Nat.mul_le_mul (hbase_le x) (hlen_le x)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D hpe)))
  refine mem_FPT_iff_computableInFPTTime.mpr ⟨fun x => searchPadded (x, 2 ^ padExp x),
    ComputableInO.computableInFPTTime
      (F := fun k => C * 2 ^ (D * (Bbase k * Blen k))) (c := D)
      (hO.mono_le hbound hbound), fun x => ?_⟩
  rw [hiff x]
  simp only [searchPadded, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨ws, hws_len, hws_lt, hchk⟩
    obtain ⟨g, hg_lt, hg_eq⟩ := exists_decodeDigits_eq (base x) (hbase_pos x) ws hws_lt
    have hpow_le : base x ^ len x ≤ 2 ^ padExp x := by
      dsimp only [padExp]
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [hws_len] at hg_lt hg_eq
    exact ⟨g, lt_of_lt_of_le hg_lt hpow_le, by rwa [hg_eq]⟩
  · rintro ⟨g, _, hchk⟩
    exact ⟨decodeDigits (base x) (len x) g, decodeDigits_length _ _ _,
      decodeDigits_lt _ _ _ (hbase_pos x), hchk⟩

private theorem two_pow_size_le_aux (n : ℕ) : 2 ^ n.size ≤ 2 * (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnot : ¬(n < 2 ^ (n.size - 1)) := fun h => by
      have := Nat.size_le.mpr h; omega
    have hge : 2 ^ (n.size - 1) ≤ n := Nat.le_of_not_lt hnot
    have hpow : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      conv_lhs => rw [show n.size = (n.size - 1) + 1 by omega, pow_succ, mul_comm]
    omega

/-- Uniform bounded-witness `XP` theorem: if membership in `L` is characterized by the existence
of a digit list `ws : List ℕ` of length `len x ≤ Blen (κ x)` with entries `< base x` (where
`base x` is polynomially bounded in `|enc x|`) verified in polynomial time, then
`L ∈ XP enc κ`. -/
theorem mem_XP_of_boundedWitness {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {L : Set α}
    (base len : α → ℕ) (check : α × List ℕ → Bool)
    (hbase : ComputableInPolyTime base enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hcheck : ComputableInPolyTime check (encPair enc (encList encUnary)) encBool)
    (hbase_pos : ∀ x, 1 ≤ base x)
    (cb db : ℕ) (hbase_poly : ∀ x, base x ≤ cb * ((enc x).length + 1) ^ db)
    (Blen : ℕ → ℕ) (hlen_le : ∀ x, len x ≤ Blen (κ x))
    (hiff : ∀ x, x ∈ L ↔
      ∃ ws : List ℕ, ws.length = len x ∧ (∀ w ∈ ws, w < base x) ∧ check (x, ws) = true) :
    L ∈ XP enc κ := by
  let padExp (x : α) : ℕ := (base x).size * len x
  have hpadExp : ComputableInPolyTime padExp enc encUnary :=
    unary_mul' (binary_size.comp (unary_to_binary.comp hbase)) hlen
  let searchPadded (p : α × ℕ) : Bool :=
    (List.range p.2).any fun g => check (p.1, decodeDigits (base p.1) (len p.1) g)
  have hpad : ComputableInPolyTime searchPadded (encPair enc encUnary) encBool := by
    dsimp only [searchPadded]
    polytime
  obtain ⟨C, D, hO⟩ := hpad.exists_computableInO_pad hpadExp
  have hbound (x : α) :
      C * 2 ^ (D * padExp x) * ((enc x).length + 1) ^ D ≤
        (C * (2 * cb + 2) ^ (D * Blen (κ x))) *
          ((enc x).length + 1) ^ (db * (D * Blen (κ x)) + D) := by
    set S := (enc x).length + 1
    have hS1 : 1 ≤ S ^ db := Nat.one_le_pow db S (by omega)
    have h2s : 2 ^ (base x).size ≤ (2 * cb + 2) * S ^ db := by
      have h1 : 2 ^ (base x).size ≤ 2 * (base x + 1) := two_pow_size_le_aux (base x)
      have h2 : base x ≤ cb * S ^ db := hbase_poly x
      nlinarith
    have hexp : 2 ^ (D * padExp x) ≤ ((2 * cb + 2) * S ^ db) ^ (D * Blen (κ x)) := by
      calc 2 ^ (D * ((base x).size * len x))
          = (2 ^ (base x).size) ^ (D * len x) := by rw [← pow_mul]; congr 1; ring
        _ ≤ ((2 * cb + 2) * S ^ db) ^ (D * len x) := Nat.pow_le_pow_left h2s _
        _ ≤ ((2 * cb + 2) * S ^ db) ^ (D * Blen (κ x)) :=
            Nat.pow_le_pow_right (by nlinarith) (Nat.mul_le_mul_left D (hlen_le x))
    calc C * 2 ^ (D * padExp x) * S ^ D
        ≤ C * ((2 * cb + 2) * S ^ db) ^ (D * Blen (κ x)) * S ^ D := by gcongr
      _ = (C * (2 * cb + 2) ^ (D * Blen (κ x))) * S ^ (db * (D * Blen (κ x)) + D) := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
  refine mem_XP_iff_exists_computableInO.mpr
    ⟨fun x => searchPadded (x, 2 ^ padExp x),
      fun k => C * (2 * cb + 2) ^ (D * Blen k),
      fun k => db * (D * Blen k) + D,
      hO.mono_le hbound hbound, fun x => ?_⟩
  rw [hiff x]
  simp only [searchPadded, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨ws, hws_len, hws_lt, hchk⟩
    obtain ⟨g, hg_lt, hg_eq⟩ := exists_decodeDigits_eq (base x) (hbase_pos x) ws hws_lt
    have hlt_pow : base x < 2 ^ (base x).size := Nat.size_le.mp le_rfl
    have hpow_le : base x ^ len x ≤ 2 ^ padExp x := by
      dsimp only [padExp]
      rw [pow_mul]
      exact Nat.pow_le_pow_left hlt_pow.le _
    rw [hws_len] at hg_lt hg_eq
    exact ⟨g, lt_of_lt_of_le hg_lt hpow_le, by rwa [hg_eq]⟩
  · rintro ⟨g, _, hchk⟩
    exact ⟨decodeDigits (base x) (len x) g, decodeDigits_length _ _ _,
      decodeDigits_lt _ _ _ (hbase_pos x), hchk⟩

end CslibFrontier.Complexity
