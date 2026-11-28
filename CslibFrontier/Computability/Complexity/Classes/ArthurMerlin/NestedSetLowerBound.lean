/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.SetLowerBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PerfectCompleteness
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.RoundCollapse
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Foundations.Data.BitString.BlockPower
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.BitString.AffineHash.Word

/-!
# General-Ratio and Nested Goldwasser–Sipser Set Lower Bound Protocols

Generalizes the Goldwasser–Sipser set lower bound protocol (`Cslib.Complexity.SetLowerBound`) in
two directions:

1. **Arbitrary constant multiplicative gap `q / p > 1`**: via `p`-fold Cartesian power
   amplification (`2 * p ^ p ≤ q ^ p` for `0 < p < q`), any fixed ratio strictly larger than `1`
   reduces to the standard factor-`2` set lower bound protocol.
2. **AM-verified and nested set membership**: when membership in the target set `S a` is itself
   verified by an `AM` protocol (or by an inner general-ratio set lower bound protocol), composing
   an outer pairwise-independent hash challenge with a four-fold parallel repetition of a perfectly
   complete inner `AM` verifier yields an `AM[4]` protocol, which collapses to `AM` via the
   Babai–Moran round-collapse theorem (`Cslib.Complexity.AMk_eq_AM`).

## Main results

- `CslibFrontier.Complexity.exists_verifier_of_card_certifiedSet_ratio`: per-input set lower bound
  verifier for any fixed gap ratio `q / p > 1`.
- `CslibFrontier.Complexity.mem_AM_of_card_certifiedSet_ratio`: language membership in `AM` from a
  fixed gap ratio `q / p > 1`.
- `CslibFrontier.Complexity.mem_AM_of_card_amSet`: set lower bound protocol in `AM` when set
  membership is itself decided by an `AM` verifier.
- `CslibFrontier.Complexity.mem_AM_of_card_nestedCertifiedSet`: nested two-level set lower bound
  protocol in `AM` with arbitrary fixed inner and outer gap ratios.
-/

public section

namespace CslibFrontier.Complexity

open Finset Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### 1. General Ratio Amplification -/

private theorem ofFn_equiv_cast {m n : ℕ} (h : m = n) (y : Cslib.BitString m) :
    List.ofFn (Equiv.cast (congrArg Cslib.BitString h) y) = List.ofFn y := by
  subst h
  rfl

private theorem two_mul_pow_le_pow_of_lt {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    2 * p ^ p ≤ q ^ p := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h1 : (2 : ℚ) ≤ ((p + 1 : ℚ) / p) ^ p := by
    have hdiv : (p + 1 : ℚ) / p = 1 + (1 : ℚ) / p := by field_simp
    rw [hdiv]
    have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / p := by positivity
    have hbern := one_add_mul_le_pow (a := (1 : ℚ) / p) (by linarith) p
    have hmul : (p : ℚ) * ((1 : ℚ) / p) = 1 := by field_simp
    linarith
  have h2 : ((p + 1 : ℚ) / p) ^ p ≤ ((q : ℚ) / p) ^ p := by
    gcongr
    exact_mod_cast hpq
  have h3 : (2 : ℚ) * (p : ℚ) ^ p ≤ (q : ℚ) ^ p := by
    have hpow := h1.trans h2
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ p)] at hpow
    exact hpow
  exact_mod_cast h3

/-- `t`-fold Cartesian power membership test for `certifiedSet`. -/
private def blockPowerTest (enc : α ↪ List Bool) (t : ℕ) (N c : Polynomial ℕ)
    (R : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  (List.range t).all fun i ↦
    R (x.1, Cslib.BitString.listRow (N.eval n) i (x.2.take (t * N.eval n)) ++
      Cslib.BitString.listRow (c.eval n) i (x.2.drop (t * N.eval n)))

private theorem computableInPolyTime_blockPowerTest {t : ℕ} {N c : Polynomial ℕ}
    {R : α × List Bool → Bool} (hR : ComputableInPolyTime R (encPair enc encBits) encBool) :
    ComputableInPolyTime (blockPowerTest enc t N c R) (encPair enc encBits) encBool := by
  have ha := ComputableInPolyTime.fst enc encBits
  have hword := ComputableInPolyTime.snd enc encBits
  have hn := (ComputableInPolyTime.encoding_length enc).comp ha
  have hN := (ComputableInPolyTime.unary_eval N).comp hn
  have hc := (ComputableInPolyTime.unary_eval c).comp hn
  have htN := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const t) hN
  have hxs := ComputableInPolyTime.bitsTakeWithInput hword htN
  have hzs := ComputableInPolyTime.bitsDropWithInput hword htN
  exact ComputableInPolyTime.allConst (List.range t) fun i _ ↦
    hR.comp (ha.prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsRowWithInput hN (ComputableInPolyTime.const i) hxs)
      (ComputableInPolyTime.bitsRowWithInput hc (ComputableInPolyTime.const i) hzs)))

private theorem card_certifiedSet_blockPowerTest (t : ℕ) (N c : Polynomial ℕ)
    (R : α × List Bool → Bool) (a : α) :
    #(certifiedSet enc (Polynomial.C t * N) (Polynomial.C t * c)
        (blockPowerTest enc t N c R) a) =
      #(certifiedSet enc N c R a) ^ t := by
  let n := (enc a).length
  have hN : (Polynomial.C t * N).eval n = t * N.eval n := by simp
  have hc : (Polynomial.C t * c).eval n = t * c.eval n := by simp
  have hcard : #(certifiedSet enc (Polynomial.C t * N) (Polynomial.C t * c)
        (blockPowerTest enc t N c R) a) =
      #(univ.filter fun x : Cslib.BitString (t * N.eval n) ↦
        ∀ i : Fin t, Cslib.BitString.block x i ∈ certifiedSet enc N c R a) := by
    refine Finset.card_equiv (Equiv.cast (congrArg Cslib.BitString hN)) fun x ↦ ?_
    simp only [certifiedSet, mem_filter, mem_univ, true_and, blockPowerTest, List.all_eq_true,
      List.mem_range]
    have hlen_x : (List.ofFn x).length = t * N.eval n := by rw [List.length_ofFn, hN]
    constructor
    · rintro ⟨z, hz⟩ i
      have hzi := hz i.1 i.2
      rw [List.take_left' hlen_x, List.drop_left' hlen_x,
        ← ofFn_equiv_cast hN x, ← ofFn_equiv_cast hc z,
        Cslib.BitString.listRow_eq_ofFn (count := t) _ i _,
        Cslib.BitString.listRow_eq_ofFn (count := t) _ i _,
        Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn] at hzi
      exact ⟨Cslib.BitString.block (Equiv.cast (congrArg Cslib.BitString hc) z) i, hzi⟩
    · intro hx
      choose z hz using hx
      let z' : Cslib.BitString ((Polynomial.C t * c).eval n) :=
        Equiv.cast (congrArg Cslib.BitString hc.symm) (Cslib.BitString.blocksEquiv.symm z)
      refine ⟨z', fun i hi ↦ ?_⟩
      rw [List.take_left' hlen_x, List.drop_left' hlen_x, ← ofFn_equiv_cast hN x,
        show List.ofFn z' = List.ofFn (Cslib.BitString.blocksEquiv.symm z) from
          ofFn_equiv_cast hc.symm _,
        Cslib.BitString.listRow_eq_ofFn (count := t) _ ⟨i, hi⟩ _,
        Cslib.BitString.listRow_eq_ofFn (count := t) _ ⟨i, hi⟩ _,
        Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn,
        Cslib.BitString.block_blocksEquiv_symm]
      exact hz ⟨i, hi⟩
  rw [hcard, ← Cslib.BitString.card_blockPower]
  exact congrArg card (ext fun _ ↦ by simp)

/-- **General-ratio Goldwasser–Sipser set lower bound protocol**, per input: for any fixed
positive integers `0 < p < q`, Cartesian-power amplification yields a polynomial-time
Arthur–Merlin verifier separating `K a ≤ #(S a)` from `q * #(S a) ≤ p * K a`. -/
theorem exists_verifier_of_card_certifiedSet_ratio {N c : Polynomial ℕ}
    {R : α × List Bool → Bool} {K : α → ℕ} {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hR : ComputableInPolyTime R (encPair enc encBits) encBool)
    (hK : ComputableInPolyTime K enc encNat) (hKpos : ∀ a, 0 < K a) :
    ∃ (pV qV : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ∀ a, (K a ≤ #(certifiedSet enc N c R a) → 2 * 2 ^ pV.eval (enc a).length ≤
          3 * #{r : Fin (pV.eval (enc a).length) → Bool |
            ∃ y : Fin (qV.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true}) ∧
        (q * #(certifiedSet enc N c R a) ≤ p * K a → 2 * 2 ^ pV.eval (enc a).length ≤
          3 * #{r : Fin (pV.eval (enc a).length) → Bool |
            ∀ y : Fin (qV.eval (enc a).length) → Bool,
              V (a, List.ofFn r ++ List.ofFn y) = false}) := by
  have hRt := computableInPolyTime_blockPowerTest (enc := enc) (t := p) (N := N) (c := c) hR
  have hKt : ComputableInPolyTime (fun a ↦ K a ^ p) enc encNat := hK.binary_pow' (.const p)
  obtain ⟨pV, qV, V, hV, h⟩ := exists_verifier_of_card_certifiedSet
    (N := Polynomial.C p * N) (c := Polynomial.C p * c) hRt hKt (fun a ↦ pow_pos (hKpos a) p)
  refine ⟨pV, qV, V, hV, fun a ↦ ?_⟩
  have hcard := card_certifiedSet_blockPowerTest (enc := enc) p N c R a
  refine ⟨fun hge ↦ (h a).1 (hcard ▸ Nat.pow_le_pow_left hge p), fun hle ↦ (h a).2 ?_⟩
  rw [hcard]
  have hgap : 2 * p ^ p ≤ q ^ p := two_mul_pow_le_pow_of_lt hp hpq
  have hpow : q ^ p * #(certifiedSet enc N c R a) ^ p ≤ p ^ p * K a ^ p := by
    simpa [mul_pow] using Nat.pow_le_pow_left hle p
  have hqpos : 0 < q ^ p := pow_pos (lt_trans hp hpq) p
  refine Nat.le_of_mul_le_mul_left ?_ hqpos
  calc q ^ p * (2 * #(certifiedSet enc N c R a) ^ p)
      = 2 * (q ^ p * #(certifiedSet enc N c R a) ^ p) := by ring
    _ ≤ 2 * (p ^ p * K a ^ p) := Nat.mul_le_mul_left 2 hpow
    _ = (2 * p ^ p) * K a ^ p := by ring
    _ ≤ q ^ p * K a ^ p := Nat.mul_le_mul_right _ hgap

/-- **General-ratio Goldwasser–Sipser language membership in `AM`**: any fixed multiplicative
gap `q / p > 1` on a polynomial-time certified set suffices for membership in `AM`. -/
theorem mem_AM_of_card_certifiedSet_ratio {N c : Polynomial ℕ}
    {R : α × List Bool → Bool} {K : α → ℕ} {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hR : ComputableInPolyTime R (encPair enc encBits) encBool)
    (hK : ComputableInPolyTime K enc encNat) (hKpos : ∀ a, 0 < K a)
    (hmem : ∀ a ∈ A, K a ≤ #(certifiedSet enc N c R a))
    (hnot : ∀ a ∉ A, q * #(certifiedSet enc N c R a) ≤ p * K a) : A ∈ AM enc :=
  let ⟨pV, qV, V, hV, h⟩ :=
    exists_verifier_of_card_certifiedSet_ratio (N := N) (c := c) hp hpq hR hK hKpos
  ⟨pV, qV, V, hV, fun a ↦ ⟨fun ha ↦ (h a).1 (hmem a ha), fun ha ↦ (h a).2 (hnot a ha)⟩⟩

/-! ### 2. Set Lower Bound Protocol with AM-Verified Membership -/

/-- Four-fold parallel AND-repetition of an Arthur–Merlin verifier: keeps perfect completeness
while lowering soundness error from `1 / 2` to `1 / 16`. -/
private def andRepeat4 {γ : Type} (encγ : γ ↪ List Bool) (p q : Polynomial ℕ)
    (V : γ × List Bool → Bool) (x : γ × List Bool) : Bool :=
  let n := (encγ x.1).length
  let P := p.eval n
  let Q := q.eval n
  (List.range 4).all fun i ↦
    V (x.1, Cslib.BitString.listRow P i (x.2.take (4 * P)) ++
      Cslib.BitString.listRow Q i (x.2.drop (4 * P)))

private theorem computableInPolyTime_andRepeat4 {γ : Type} {encγ : γ ↪ List Bool}
    {p q : Polynomial ℕ} {V : γ × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encγ encBits) encBool) :
    ComputableInPolyTime (andRepeat4 encγ p q V) (encPair encγ encBits) encBool := by
  have ha := ComputableInPolyTime.fst encγ encBits
  have hword := ComputableInPolyTime.snd encγ encBits
  have hn := (ComputableInPolyTime.encoding_length encγ).comp ha
  have hP := (ComputableInPolyTime.unary_eval p).comp hn
  have hQ := (ComputableInPolyTime.unary_eval q).comp hn
  have h4P := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hP
  have hrs := ComputableInPolyTime.bitsTakeWithInput hword h4P
  have hys := ComputableInPolyTime.bitsDropWithInput hword h4P
  exact ComputableInPolyTime.allConst (List.range 4) fun i _ ↦
    hV.comp (ha.prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsRowWithInput hP (ComputableInPolyTime.const i) hrs)
      (ComputableInPolyTime.bitsRowWithInput hQ (ComputableInPolyTime.const i) hys)))

private theorem exists_andRepeat4_iff {γ : Type} (encγ : γ ↪ List Bool) (p q : Polynomial ℕ)
    (V : γ × List Bool → Bool) (a : γ)
    (r : Cslib.BitString (4 * p.eval (encγ a).length)) :
    (∃ y : Cslib.BitString (4 * q.eval (encγ a).length),
        andRepeat4 encγ p q V (a, List.ofFn r ++ List.ofFn y) = true) ↔
      ∀ i : Fin 4, ∃ y : Cslib.BitString (q.eval (encγ a).length),
        V (a, List.ofFn (Cslib.BitString.block r i) ++ List.ofFn y) = true := by
  simp only [andRepeat4, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨y, hy⟩ i
    have hi := hy i.1 i.2
    rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      Cslib.BitString.listRow_eq_ofFn (count := 4) _ i _,
      Cslib.BitString.listRow_eq_ofFn (count := 4) _ i _,
      Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn] at hi
    exact ⟨Cslib.BitString.block y i, hi⟩
  · intro h
    choose y hy using h
    refine ⟨Cslib.BitString.blocksEquiv.symm y, fun i hi ↦ ?_⟩
    rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      Cslib.BitString.listRow_eq_ofFn (count := 4) _ ⟨i, hi⟩ _,
      Cslib.BitString.listRow_eq_ofFn (count := 4) _ ⟨i, hi⟩ _,
      Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn,
      Cslib.BitString.block_blocksEquiv_symm]
    exact hy ⟨i, hi⟩

/-- Four-round Arthur–Merlin verifier for the set lower bound protocol when membership in `S a`
is verified by an inner AM verifier `V_in` (perfectly complete with soundness error `≤ 1 / 16`). -/
private def nestedSetLowerBoundVerifier (enc : α ↪ List Bool) (N m T P_in Q_in : Polynomial ℕ)
    (ℓ : α → ℕ) (V_in : (α × List Bool) × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let M := 5 * N.eval n + T.eval n
  let P₁ := m.eval n * M + m.eval n
  let P₂ := P_in.eval n
  let Q₂ := Q_in.eval n
  let r₁ := x.2.take P₁
  let e := (x.2.drop P₁).take M
  let r₂ := (x.2.drop (P₁ + M)).take P₂
  let y₂ := x.2.drop (P₁ + M + P₂)
  (!((e.drop (5 * N.eval n)).take (ℓ x.1)).any fun b ↦ b) &&
    Cslib.BitString.LinearHash.hashZero (m.eval n) M r₁ e &&
    (List.range 5).all fun i ↦
      V_in ((x.1, Cslib.BitString.listRow (N.eval n) i (e.take (5 * N.eval n))),
        r₂ ++ Cslib.BitString.listRow Q₂ i y₂)

private theorem computableInPolyTime_nestedSetLowerBoundVerifier
    {N m T P_in Q_in : Polynomial ℕ} {ℓ : α → ℕ}
    {V_in : (α × List Bool) × List Bool → Bool}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hV_in : ComputableInPolyTime V_in (encPair (encPair enc encBits) encBits) encBool) :
    ComputableInPolyTime (nestedSetLowerBoundVerifier enc N m T P_in Q_in ℓ V_in)
      (encPair enc encBits) encBool := by
  have ha := ComputableInPolyTime.fst enc encBits
  have hword := ComputableInPolyTime.snd enc encBits
  have hn := (ComputableInPolyTime.encoding_length enc).comp ha
  have hN := (ComputableInPolyTime.unary_eval N).comp hn
  have hm := (ComputableInPolyTime.unary_eval m).comp hn
  have hT := (ComputableInPolyTime.unary_eval T).comp hn
  have hPin := (ComputableInPolyTime.unary_eval P_in).comp hn
  have hQin := (ComputableInPolyTime.unary_eval Q_in).comp hn
  have hfiveN := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hN
  have hM := ComputableInPolyTime.unary_add' hfiveN hT
  have hP₁ := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hM) hm
  have hP₁M := ComputableInPolyTime.unary_add' hP₁ hM
  have hP₁MP₂ := ComputableInPolyTime.unary_add' hP₁M hPin
  have hr₁ := ComputableInPolyTime.bitsTakeWithInput hword hP₁
  have he := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hword hP₁) hM
  have hr₂ := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hword hP₁M) hPin
  have hy₂ := ComputableInPolyTime.bitsDropWithInput hword hP₁MP₂
  have hblocks := ComputableInPolyTime.bitsTakeWithInput he hfiveN
  have hpadding := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput he hfiveN) (hℓ.comp ha)
  have hzero := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b ↦ b) hpadding
      (ComputableInPolyTime.snd _ encBool))
  have hhash := Cslib.BitString.LinearHash.computableInPolyTime_hashZero hm hM hr₁ he
  have hrows := ComputableInPolyTime.allConst (List.range 5) fun i _ ↦
    hV_in.comp ((ha.prod
        (ComputableInPolyTime.bitsRowWithInput hN (ComputableInPolyTime.const i) hblocks)).prod
      (ComputableInPolyTime.bitsAppend hr₂
        (ComputableInPolyTime.bitsRowWithInput hQin (ComputableInPolyTime.const i) hy₂)))
  change ComputableInPolyTime (fun x ↦ nestedSetLowerBoundVerifier enc N m T P_in Q_in ℓ V_in x) _ _
  simpa only [nestedSetLowerBoundVerifier, Function.comp_def] using
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hzero hhash) hrows

/-- **Set lower bound protocol for AM-certified sets**: let `S a ⊆ {0, 1}^{N(|a|)}` be a family
of sets whose membership test `(a, x) ↦ x ∈ S a` is decided by a polynomial-time Arthur–Merlin
verifier `V_in`, and let `K a > 0` be a polynomial-time threshold in binary. If `K a ≤ #(S a)` on
members of `A` and `2 * #(S a) ≤ K a` on non-members, then `A ∈ AM`.

Proved by upgrading `V_in` to perfect completeness with soundness error `1 / 16`, running the
four-round public-coin protocol (`AM[4]`), and collapsing `AM[4] = AM` via
`Cslib.Complexity.AMk_eq_AM`. -/
theorem mem_AM_of_card_amSet {N p_in q_in : Polynomial ℕ}
    {S : (a : α) → Finset (Cslib.BitString (N.eval (enc a).length))}
    {V_in : (α × List Bool) × List Bool → Bool} {K : α → ℕ}
    (hV_in : ComputableInPolyTime V_in (encPair (encPair enc encBits) encBits) encBool)
    (hS : ∀ (a : α) (x : Cslib.BitString (N.eval (enc a).length)),
      (x ∈ S a → 2 * 2 ^ p_in.eval (encPair enc encBits (a, List.ofFn x)).length ≤
        3 * #{r : Fin (p_in.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool |
          ∃ y : Fin (q_in.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool,
            V_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true}) ∧
      (x ∉ S a → 2 * 2 ^ p_in.eval (encPair enc encBits (a, List.ofFn x)).length ≤
        3 * #{r : Fin (p_in.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool |
          ∀ y : Fin (q_in.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool,
            V_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = false}))
    (hK : ComputableInPolyTime K enc encNat) (hKpos : ∀ a, 0 < K a)
    (hmem : ∀ a ∈ A, K a ≤ #(S a))
    (hnot : ∀ a ∉ A, 2 * #(S a) ≤ K a) : A ∈ AM enc := by
  -- Step 1: upgrade `V_in` to perfect completeness with soundness error `≤ 1 / 2` on valid pairs,
  -- then amplify by 4-fold AND-repetition to soundness error `≤ 1 / 16`.
  let β := {z : α × List Bool // z.2.length = N.eval (enc z.1).length}
  let encβ : β ↪ List Bool := (Function.Embedding.subtype _).trans (encPair enc encBits)
  let B : Set β := {z | Cslib.BitString.ofList (N.eval (enc z.1.1).length) z.1.2 ∈ S z.1.1}
  have hβ : IsArthurMerlinVerifier encβ p_in q_in (fun x ↦ V_in (x.1.1, x.2)) B := by
    rintro ⟨⟨a, s⟩, hs⟩
    have hof : List.ofFn (Cslib.BitString.ofList (N.eval (enc a).length) s) = s :=
      Cslib.BitString.ofFn_ofList hs
    have hz := hS a (Cslib.BitString.ofList (N.eval (enc a).length) s)
    rw [hof] at hz
    exact hz
  let P₁_in : Polynomial ℕ := (12 * p_in + 1) * (12 * (12 * p_in + 1) * p_in)
  let Q₁_in : Polynomial ℕ := 12 * (12 * p_in + 1) * p_in +
    (12 * p_in + 1) * (12 * (12 * p_in + 1) * q_in)
  let V₁_in : (α × List Bool) × List Bool → Bool :=
    ArthurMerlin.piTwoVerifier (encPair enc encBits) (12 * p_in + 1)
      (12 * (12 * p_in + 1) * p_in) (12 * (12 * p_in + 1) * q_in)
      (arthurMerlinRepeat (encPair enc encBits) (6 * (12 * p_in + 1)) p_in q_in V_in)
  have hV₁_in_poly : ComputableInPolyTime V₁_in (encPair (encPair enc encBits) encBits) encBool :=
    ArthurMerlin.computableInPolyTime_piTwoVerifier
      (computableInPolyTime_arthurMerlinRepeat hV_in _ _ _) _ _ _
  have hOne : IsArthurMerlinOneVerifier encβ P₁_in Q₁_in (fun x ↦ V₁_in (x.1.1, x.2)) B :=
    ArthurMerlin.isArthurMerlinOneVerifier_piTwoVerifier (hβ.repeatMajority _)
      (ArthurMerlin.eval_lt_mul p_in) fun _ ↦ Nat.lt_two_pow_self
  let V₄_in : (α × List Bool) × List Bool → Bool :=
    andRepeat4 (encPair enc encBits) P₁_in Q₁_in V₁_in
  have hV₄_in_poly : ComputableInPolyTime V₄_in (encPair (encPair enc encBits) encBits) encBool :=
    computableInPolyTime_andRepeat4 hV₁_in_poly
  let L : Polynomial ℕ := 2 * Polynomial.X + 1 + N
  let P_in : Polynomial ℕ := 4 * P₁_in.comp L
  let Q_in : Polynomial ℕ := 4 * Q₁_in.comp L
  have hL (a : α) (x : Cslib.BitString (N.eval (enc a).length)) :
      (encPair enc encBits (a, List.ofFn x)).length = L.eval (enc a).length := by
    simp [L]
  have hV₄_yes (a : α) (x : Cslib.BitString (N.eval (enc a).length)) (hx : x ∈ S a)
      (r : Cslib.BitString (P_in.eval (enc a).length)) :
      ∃ y : Cslib.BitString (Q_in.eval (enc a).length),
        V₄_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true := by
    let z : β := ⟨(a, List.ofFn x), List.length_ofFn⟩
    have hzB : z ∈ B := by simpa [B, z] using hx
    have hlenP : P_in.eval (enc a).length =
        4 * P₁_in.eval (encPair enc encBits (a, List.ofFn x)).length := by
      simp only [P_in, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp, hL a x]
    have hlenQ : Q_in.eval (enc a).length =
        4 * Q₁_in.eval (encPair enc encBits (a, List.ofFn x)).length := by
      simp only [Q_in, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp, hL a x]
    let r' : Cslib.BitString (4 * P₁_in.eval (encPair enc encBits (a, List.ofFn x)).length) :=
      Equiv.cast (congrArg Cslib.BitString hlenP) r
    have hof_r : List.ofFn r' = List.ofFn r := ofFn_equiv_cast hlenP r
    obtain ⟨y', hy'⟩ := (exists_andRepeat4_iff (encPair enc encBits) P₁_in Q₁_in V₁_in
      (a, List.ofFn x) r').mpr (fun i ↦ (hOne z).1 hzB (Cslib.BitString.block r' i))
    let y : Cslib.BitString (Q_in.eval (enc a).length) :=
      Equiv.cast (congrArg Cslib.BitString hlenQ.symm) y'
    have hof_y : List.ofFn y = List.ofFn y' := ofFn_equiv_cast hlenQ.symm y'
    exact ⟨y, by rwa [hof_y, ← hof_r]⟩
  have hV₄_no (a : α) (x : Cslib.BitString (N.eval (enc a).length)) (hx : x ∉ S a) :
      16 * #{r : Cslib.BitString (P_in.eval (enc a).length) |
        ∃ y : Cslib.BitString (Q_in.eval (enc a).length),
          V₄_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true} ≤
        2 ^ P_in.eval (enc a).length := by
    let z : β := ⟨(a, List.ofFn x), List.length_ofFn⟩
    have hzB : z ∉ B := by simpa [B, z] using hx
    have hlenP : P_in.eval (enc a).length =
        4 * P₁_in.eval (encPair enc encBits (a, List.ofFn x)).length := by
      simp only [P_in, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp, hL a x]
    have hlenQ : Q_in.eval (enc a).length =
        4 * Q₁_in.eval (encPair enc encBits (a, List.ofFn x)).length := by
      simp only [Q_in, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp, hL a x]
    have h16 := Cslib.BitString.two_pow_mul_card_filter_forall_block_le (k := 4)
      (fun r : Cslib.BitString (P₁_in.eval (encPair enc encBits (a, List.ofFn x)).length) ↦
        ∃ y : Cslib.BitString (Q₁_in.eval (encPair enc encBits (a, List.ofFn x)).length),
          V₁_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true) ((hOne z).2 hzB)
    have hcard_eq :
        #{r : Cslib.BitString (P_in.eval (enc a).length) |
          ∃ y : Cslib.BitString (Q_in.eval (enc a).length),
            V₄_in ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true} =
        #{r : Cslib.BitString (4 * P₁_in.eval (encPair enc encBits (a, List.ofFn x)).length) |
          ∀ i : Fin 4, ∃ y : Cslib.BitString (Q₁_in.eval (encPair enc encBits (a,
            List.ofFn x)).length),
            V₁_in ((a, List.ofFn x), List.ofFn (Cslib.BitString.block r i) ++ List.ofFn y) =
              true} := by
      refine Finset.card_equiv (Equiv.cast (congrArg Cslib.BitString hlenP)) fun r ↦ ?_
      simp only [mem_filter, mem_univ, true_and]
      rw [← exists_andRepeat4_iff (encPair enc encBits) P₁_in Q₁_in V₁_in (a, List.ofFn x),
        ofFn_equiv_cast hlenP r]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨Equiv.cast (congrArg Cslib.BitString hlenQ) y,
          by rwa [ofFn_equiv_cast hlenQ y]⟩
      · rintro ⟨y, hy⟩
        exact ⟨Equiv.cast (congrArg Cslib.BitString hlenQ.symm) y,
          by rwa [ofFn_equiv_cast hlenQ.symm y]⟩
    rw [hcard_eq, hlenP]
    simpa using h16
  -- Step 2: assemble the 4-round Arthur–Merlin game (`AM[4]`) and collapse via `AMk_eq_AM`.
  set ℓ : α → ℕ := fun a ↦ Nat.log 2 (K a ^ 5)
  have hℓ : ComputableInPolyTime ℓ enc encUnary :=
    ComputableInPolyTime.binary_log_two.comp (hK.binary_pow' (.const 5))
  obtain ⟨Bℓ, hBℓ⟩ := hℓ.polyBounded.exists_polynomial
  let m : Polynomial ℕ := Bℓ + 2
  let T : Polynomial ℕ := Bℓ + 4
  let G : List (AMMove × Polynomial ℕ) :=
    [(.arthur, m * (5 * N + T) + m), (.merlin, 5 * N + T), (.arthur, P_in), (.merlin, 5 * Q_in)]
  let V := nestedSetLowerBoundVerifier enc N m T P_in Q_in ℓ V₄_in
  have hAM4 : A ∈ AMk enc 4 := by
    refine ⟨G, V, rfl, computableInPolyTime_nestedSetLowerBoundVerifier hℓ hV₄_in_poly, ?_⟩
    rw [isAMGameVerifier_iff_value]
    intro a
    let n := (enc a).length
    let M := 5 * N.eval n + T.eval n
    let P₁ := m.eval n * M + m.eval n
    have hP₁_eq : (m * (5 * N + T) + m).eval n = P₁ := by simp [P₁, M]
    have hM_eq : (5 * N + T).eval n = M := by simp [M]
    have hQ₂_eq : (5 * Q_in).eval n = 5 * Q_in.eval n := by simp
    have hV_split : ∀ (r₁ : Cslib.BitString P₁) (e : Cslib.BitString M)
        (r₂ : Cslib.BitString (P_in.eval n)) (y₂ : Cslib.BitString (5 * Q_in.eval n)),
        V (a, List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) = true ↔
          (!((List.ofFn e).drop (5 * N.eval n) |>.take (ℓ a)).any fun b ↦ b) = true ∧
          Cslib.BitString.LinearHash.affineHash
            (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁) e = 0 ∧
          ∀ i : Fin 5, V₄_in
            ((a, List.ofFn (Cslib.BitString.block
                (Cslib.BitString.ofList (5 * N.eval n) ((List.ofFn e).take (5 * N.eval n))) i)),
              List.ofFn r₂ ++ List.ofFn (Cslib.BitString.block y₂ i)) = true := by
      intro r₁ e r₂ y₂
      simp only [V, nestedSetLowerBoundVerifier, Bool.and_eq_true,
        List.all_eq_true, List.mem_range]
      have hdrop1 : (List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))).drop P₁ =
          List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂) := List.drop_left' List.length_ofFn
      have hdrop2 : (List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))).drop
          (P₁ + M) = List.ofFn r₂ ++ List.ofFn y₂ := by
        rw [← List.append_assoc]
        exact List.drop_left' (by simp)
      have hdrop3 : (List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))).drop
          (P₁ + M + P_in.eval n) = List.ofFn y₂ := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.drop_left' (by simp [add_assoc])
      rw [hdrop1, hdrop2, hdrop3, List.take_left' List.length_ofFn,
        List.take_left' List.length_ofFn, List.take_left' List.length_ofFn,
        Cslib.BitString.LinearHash.hashZero_ofFn, and_assoc]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩)
      · have hi' := h i.1 i.2
        rw [Cslib.BitString.listRow_eq_ofFn (count := 5) (N.eval n) i _,
          Cslib.BitString.listRow_eq_ofFn (count := 5) (Q_in.eval n) i _,
          Cslib.BitString.ofList_ofFn] at hi'
        exact hi'
      · rw [Cslib.BitString.listRow_eq_ofFn (count := 5) (N.eval n) ⟨i, hi⟩ _,
          Cslib.BitString.listRow_eq_ofFn (count := 5) (Q_in.eval n) ⟨i, hi⟩ _,
          Cslib.BitString.ofList_ofFn]
        exact h ⟨i, hi⟩
    have hh := (Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash (m.eval n) M)
      |>.comp_seedEquiv (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M)
    have hℓT : ℓ a ≤ T.eval n := by
      simp only [T, Polynomial.eval_add, Polynomial.eval_ofNat]
      linarith [hBℓ a]
    have hcard_amp := SetLowerBound.card_amplifiedSet (S a) hℓT
    have hKℓ : 2 ^ ℓ a ≤ K a ^ 5 := Nat.pow_log_le_self 2 (pow_ne_zero 5 (hKpos a).ne')
    have hKℓ' : K a ^ 5 < 2 ^ (ℓ a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hsplit : 2 ^ T.eval n = 2 ^ ℓ a * 2 ^ (T.eval n - ℓ a) := by
      rw [← pow_add, Nat.add_sub_cancel' hℓT]
    have h4T : 2 ^ T.eval n = 4 * 2 ^ m.eval n := by
      have : T.eval n = m.eval n + 2 := by simp [T, m]
      rw [this, pow_add]; ring
    set amp := SetLowerBound.amplifiedSet (S a) (T.eval n) (ℓ a)
    set hit : Finset (Cslib.BitString P₁) :=
      univ.filter fun r₁ ↦ 0 ∈ amp.image
        (Cslib.BitString.LinearHash.affineHash
          (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁))
    -- Express the 4-round game value explicitly.
    have hval_eq : AMGame.value true (AMGame.evalShape G n) (fun t ↦ ((V (a, t)).toNat : ℚ)) =
        (∑ r₁ : Cslib.BitString P₁,
          univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n) / 2 ^ P₁ := by
      simp only [G, AMGame.evalShape, List.map_cons, List.map_nil, hP₁_eq, hM_eq, hQ₂_eq,
        AMGame.value_arthur, AMGame.value_merlin_true, AMGame.value_nil, List.append_nil]
    rw [hval_eq]
    constructor
    · -- Completeness: `K a ≤ #(S a)` gives value `≥ 3 / 4 ≥ 2 / 3`.
      intro ha
      have hamp_ge : 4 * Fintype.card (Cslib.BitString (m.eval n)) ≤ #amp := by
        rw [Cslib.BitString.card, hcard_amp, ← h4T, hsplit]
        exact Nat.mul_le_mul_right _ (hKℓ.trans (Nat.pow_le_pow_left (hmem a ha) 5))
      have hmiss := hh.four_mul_card_filter_notMem_image_le hamp_ge 0
      have hhit_ge : 3 * 2 ^ P₁ ≤ 4 * #hit := by
        have hsum : #hit + #{r₁ : Cslib.BitString P₁ | 0 ∉ amp.image
            (Cslib.BitString.LinearHash.affineHash
              (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁))} = 2 ^ P₁ := by
          simpa only [hit, card_univ, Cslib.BitString.card] using
            card_filter_add_card_filter_not (s := (univ : Finset (Cslib.BitString P₁)))
              (fun r₁ ↦ 0 ∈ amp.image (Cslib.BitString.LinearHash.affineHash
                (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁)))
        have hmiss' : 4 * #{r₁ : Cslib.BitString P₁ | 0 ∉ amp.image
            (Cslib.BitString.LinearHash.affineHash
              (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁))} ≤ 2 ^ P₁ := by
          rw [Cslib.BitString.card] at hmiss
          exact hmiss
        omega
      have hterm_nonneg : ∀ r₁ : Cslib.BitString P₁,
          0 ≤ univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n := fun r₁ ↦ by
        refine le_trans ?_ (le_sup' _ (mem_univ (fun _ ↦ false)))
        exact div_nonneg (sum_nonneg fun r₂ _ ↦ le_trans (by positivity)
          (le_sup' _ (mem_univ (fun _ ↦ false)))) (by positivity)
      have hterm_hit : ∀ r₁ ∈ hit,
          (1 : ℚ) ≤ univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n := by
        intro r₁ hr₁
        obtain ⟨e, he_amp, he_zero⟩ := mem_image.mp (mem_filter.mp hr₁).2
        obtain ⟨-, he_blocks, he_pad⟩ := mem_filter.mp he_amp
        refine le_trans ?_ (le_sup' _ (mem_univ e))
        rw [one_le_div (by positivity : (0 : ℚ) < 2 ^ P_in.eval n)]
        calc (2 : ℚ) ^ P_in.eval n
            = ∑ _r₂ : Cslib.BitString (P_in.eval n), (1 : ℚ) := by simp
          _ ≤ _ := sum_le_sum fun r₂ _ ↦ ?_
        choose yᵢ hyᵢ using fun i : Fin 5 ↦ hV₄_yes a _ (he_blocks i) r₂
        let y₂ : Cslib.BitString (5 * Q_in.eval n) := Cslib.BitString.blocksEquiv.symm yᵢ
        have hacc : V (a, List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) =
            true := (hV_split r₁ e r₂ y₂).mpr ⟨he_pad, he_zero, fun i ↦ by
          simpa [y₂, Cslib.BitString.block_blocksEquiv_symm] using hyᵢ i⟩
        refine le_trans ?_ (le_sup' _ (mem_univ y₂))
        simp [hacc]
      have hsum_ge : (#hit : ℚ) ≤ ∑ r₁ : Cslib.BitString P₁,
          univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n := by
        calc (#hit : ℚ) = ∑ _r₁ ∈ hit, (1 : ℚ) := by simp
          _ ≤ ∑ r₁ ∈ hit, _ := sum_le_sum fun r₁ hr₁ ↦ hterm_hit r₁ hr₁
          _ ≤ ∑ r₁ ∈ univ, _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun r₁ _ _ ↦ hterm_nonneg r₁
      have hhit_q : (3 : ℚ) * 2 ^ P₁ ≤ 4 * (#hit : ℚ) := by exact_mod_cast hhit_ge
      have hpos : (0 : ℚ) < 2 ^ P₁ := by positivity
      rw [← mul_div_assoc, le_div_iff₀ hpos]
      nlinarith
    · -- Soundness: `2 * #(S a) ≤ K a` gives value `≤ 1 / 4 + 1 / 16 = 5 / 16 ≤ 1 / 3`.
      intro ha
      have hamp_le : 4 * #amp ≤ Fintype.card (Cslib.BitString (m.eval n)) := by
        rw [Cslib.BitString.card, hcard_amp]
        have h32 : 32 * #(S a) ^ 5 ≤ K a ^ 5 := by
          simpa [mul_pow] using Nat.pow_le_pow_left (hnot a ha) 5
        have h16 : 16 * #(S a) ^ 5 < 2 ^ ℓ a := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ (T.eval n - ℓ a)) h16.le
        rw [← hsplit, h4T] at hmul
        nlinarith
      have hhit_le : 4 * #hit ≤ 2 ^ P₁ := by
        simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
          hh.four_mul_card_filter_mem_image_le hamp_le 0
      have hterm_le_one : ∀ r₁ : Cslib.BitString P₁,
          (univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n) ≤ 1 := fun r₁ ↦ by
        refine sup'_le _ _ fun e _ ↦ ?_
        rw [div_le_one (by positivity : (0 : ℚ) < 2 ^ P_in.eval n)]
        calc _ ≤ ∑ _r₂ : Cslib.BitString (P_in.eval n), (1 : ℚ) :=
              sum_le_sum fun r₂ _ ↦ sup'_le _ _ fun y₂ _ ↦ by
                cases V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) <;>
                  norm_num
          _ = _ := by simp
      have hterm_miss : ∀ r₁ ∉ hit,
          (univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n) ≤ 1 / 16 := by
        intro r₁ hr₁
        have hnot_img : 0 ∉ amp.image (Cslib.BitString.LinearHash.affineHash
            (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁)) := by
          simpa [hit] using hr₁
        refine sup'_le _ _ fun e _ ↦ ?_
        by_cases hgood :
            (!((List.ofFn e).drop (5 * N.eval n) |>.take (ℓ a)).any fun b ↦ b) = true ∧
            Cslib.BitString.LinearHash.affineHash
              (Cslib.BitString.LinearHash.affineSeedEquiv (m.eval n) M r₁) e = 0
        · have he_not_amp : e ∉ amp := fun he ↦ hnot_img (mem_image.mpr ⟨e, he, hgood.2⟩)
          have hbad_block : ∃ i₀ : Fin 5,
              Cslib.BitString.block
                (Cslib.BitString.ofList (5 * N.eval n) ((List.ofFn e).take (5 * N.eval n))) i₀ ∉
                S a := by
            by_contra hall
            push Not at hall
            exact he_not_amp (mem_filter.mpr ⟨mem_univ _, hall, hgood.1⟩)
          obtain ⟨i₀, hi₀⟩ := hbad_block
          set x₀ := Cslib.BitString.block
            (Cslib.BitString.ofList (5 * N.eval n) ((List.ofFn e).take (5 * N.eval n))) i₀
          have h16 := hV₄_no a x₀ hi₀
          set badR₂ : Finset (Cslib.BitString (P_in.eval n)) :=
            univ.filter fun r₂ ↦ ∃ y : Cslib.BitString (Q_in.eval n),
              V₄_in ((a, List.ofFn x₀), List.ofFn r₂ ++ List.ofFn y) = true
          have hsum_le :
              (∑ r₂ : Cslib.BitString (P_in.eval n),
                univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                  ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                    ℚ)) ≤ (#badR₂ : ℚ) := by
            calc _ ≤ ∑ r₂ : Cslib.BitString (P_in.eval n),
                    if r₂ ∈ badR₂ then (1 : ℚ) else 0 := by
                  refine sum_le_sum fun r₂ _ ↦ ?_
                  by_cases hr₂ : r₂ ∈ badR₂
                  · rw [ite_eq_left hr₂]
                    exact sup'_le _ _ fun y₂ _ ↦ by
                      cases V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) <;>
                        norm_num
                  · rw [ite_eq_right hr₂]
                    refine sup'_le _ _ fun y₂ _ ↦ ?_
                    have hfalse : V (a, List.ofFn r₁ ++
                        (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) = false := by
                      rw [Bool.eq_false_iff]
                      intro htrue
                      have hinner := ((hV_split r₁ e r₂ y₂).mp htrue).2.2 i₀
                      exact hr₂ (mem_filter.mpr ⟨mem_univ _, Cslib.BitString.block y₂ i₀, hinner⟩)
                    simp [hfalse]
              _ = (#badR₂ : ℚ) := by simp
          have h16q : (16 : ℚ) * (#badR₂ : ℚ) ≤ 2 ^ P_in.eval n := by exact_mod_cast h16
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ P_in.eval n)]
          linarith
        · have hzero_sum : ∀ r₂ y₂,
              V (a, List.ofFn r₁ ++ (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂))) =
                false := fun r₂ y₂ ↦ by
            rw [Bool.eq_false_iff]
            intro htrue
            have h := (hV_split r₁ e r₂ y₂).mp htrue
            exact hgood ⟨h.1, h.2.1⟩
          have h0 : (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) = 0 := by
            refine sum_eq_zero fun r₂ _ ↦ ?_
            simp [hzero_sum r₂]
          rw [h0, zero_div]
          norm_num
      have hsum_le : (∑ r₁ : Cslib.BitString P₁,
          univ.sup' univ_nonempty fun e : Cslib.BitString M ↦
            (∑ r₂ : Cslib.BitString (P_in.eval n),
              univ.sup' univ_nonempty fun y₂ : Cslib.BitString (5 * Q_in.eval n) ↦
                ((V (a, List.ofFn r₁ ++
                  (List.ofFn e ++ (List.ofFn r₂ ++ List.ofFn y₂)))).toNat :
                  ℚ)) / 2 ^ P_in.eval n) ≤ (#hit : ℚ) + (1 / 16) * (2 : ℚ) ^ P₁ := by
        calc _ ≤ ∑ r₁ : Cslib.BitString P₁,
                ((if r₁ ∈ hit then (1 : ℚ) else 0) + (1 / 16 : ℚ)) := by
              refine sum_le_sum fun r₁ _ ↦ ?_
              by_cases hr₁ : r₁ ∈ hit
              · rw [ite_eq_left hr₁]; linarith [hterm_le_one r₁]
              · rw [ite_eq_right hr₁, zero_add]; exact hterm_miss r₁ hr₁
          _ = (#hit : ℚ) + (1 / 16) * (2 : ℚ) ^ P₁ := by
              rw [sum_add_distrib]
              simp [mul_comm]
      have hhit_q : (4 : ℚ) * (#hit : ℚ) ≤ 2 ^ P₁ := by exact_mod_cast hhit_le
      have hpos : (0 : ℚ) < 2 ^ P₁ := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith
  exact (AMk_eq_AM (enc := enc) (by norm_num : 2 ≤ 4)) ▸ hAM4

/-- **Extended Goldwasser–Sipser protocol for nested certified sets**:
if `S a` is the set of `N(|a|)`-bit strings `x` whose inner certified set `S_x` has size
`≥ K_in (a, x)`, every `x ∉ S a` satisfies the inner gap `q_in * #(S_x) ≤ p_in * K_in (a, x)`
(`0 < p_in < q_in`), and the outer set `S a` satisfies `K a ≤ #(S a)` on members of `A` and
`q_out * #(S a) ≤ p_out * K a` (`0 < p_out < q_out`) on non-members, then `A ∈ AM`. -/
theorem mem_AM_of_card_nestedCertifiedSet {N M c : Polynomial ℕ}
    {R : (α × List Bool) × List Bool → Bool} {K_in : α × List Bool → ℕ} {K : α → ℕ}
    {p_in q_in p_out q_out : ℕ}
    (hp_in : 0 < p_in) (hpq_in : p_in < q_in)
    (hp_out : 0 < p_out) (hpq_out : p_out < q_out)
    (hR : ComputableInPolyTime R (encPair (encPair enc encBits) encBits) encBool)
    (hK_in : ComputableInPolyTime K_in (encPair enc encBits) encNat)
    (hK_in_pos : ∀ z, 0 < K_in z)
    (hK : ComputableInPolyTime K enc encNat) (hKpos : ∀ a, 0 < K a)
    (hinner_gap : ∀ (a : α) (x : Cslib.BitString (N.eval (enc a).length)),
      K_in (a, List.ofFn x) ≤ #(certifiedSet (encPair enc encBits) M c R (a, List.ofFn x)) ∨
        q_in * #(certifiedSet (encPair enc encBits) M c R (a, List.ofFn x)) ≤
          p_in * K_in (a, List.ofFn x))
    (hmem : ∀ a ∈ A, K a ≤
      #(univ.filter fun x : Cslib.BitString (N.eval (enc a).length) ↦
        K_in (a, List.ofFn x) ≤ #(certifiedSet (encPair enc encBits) M c R (a, List.ofFn x))))
    (hnot : ∀ a ∉ A, q_out *
      #(univ.filter fun x : Cslib.BitString (N.eval (enc a).length) ↦
        K_in (a, List.ofFn x) ≤ #(certifiedSet (encPair enc encBits) M c R (a, List.ofFn x))) ≤
      p_out * K a) : A ∈ AM enc := by
  -- Inner general-ratio Goldwasser–Sipser verifier for `S a`.
  obtain ⟨pV, qV, V_in, hV_in, hinner⟩ := exists_verifier_of_card_certifiedSet_ratio
    (enc := encPair enc encBits) (N := M) (c := c) hp_in hpq_in hR hK_in hK_in_pos
  -- Amplify the outer set `S a` by `p_out`-fold Cartesian power to get gap ratio `≥ 2`.
  let S : (a : α) → Finset (Cslib.BitString (N.eval (enc a).length)) := fun a ↦
    univ.filter fun x ↦
      K_in (a, List.ofFn x) ≤ #(certifiedSet (encPair enc encBits) M c R (a, List.ofFn x))
  let S_pow : (a : α) → Finset (Cslib.BitString ((Polynomial.C p_out * N).eval (enc a).length)) :=
    fun a ↦ (Cslib.BitString.blockPower (S a) p_out).map
      (Equiv.cast (congrArg Cslib.BitString (by simp : p_out * N.eval (enc a).length =
        (Polynomial.C p_out * N).eval (enc a).length))).toEmbedding
  -- Build a `p_out`-tuple AM verifier for `S_pow a`: upgrade `V_in` to perfect completeness and
  -- small error, then verify all `p_out` coordinates in parallel.
  let β := {z : α × List Bool // z.2.length = N.eval (enc z.1).length}
  let encβ : β ↪ List Bool := (Function.Embedding.subtype _).trans (encPair enc encBits)
  let B : Set β := {z | Cslib.BitString.ofList (N.eval (enc z.1.1).length) z.1.2 ∈ S z.1.1}
  have hβ : IsArthurMerlinVerifier encβ pV qV (fun x ↦ V_in (x.1.1, x.2)) B := by
    rintro ⟨⟨a, s⟩, hs⟩
    have hof : List.ofFn (Cslib.BitString.ofList (N.eval (enc a).length) s) = s :=
      Cslib.BitString.ofFn_ofList hs
    have hspec := hinner (a, s)
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' : Cslib.BitString.ofList (N.eval (enc a).length) s ∈ S a := hz
      simp only [S, mem_filter, mem_univ, true_and] at hz'
      rw [hof] at hz'
      exact hspec.1 hz'
    · have hnotS : Cslib.BitString.ofList (N.eval (enc a).length) s ∉ S a := hz
      have hlt : #(certifiedSet (encPair enc encBits) M c R (a, s)) < K_in (a, s) := by
        have hnotge : ¬ K_in (a, s) ≤ #(certifiedSet (encPair enc encBits) M c R (a, s)) := by
          intro hge
          apply hnotS
          simp only [S, mem_filter, mem_univ, true_and]
          rw [hof]
          exact hge
        omega
      have hle : q_in * #(certifiedSet (encPair enc encBits) M c R (a, s)) ≤
          p_in * K_in (a, s) := by
        have hg := hinner_gap a (Cslib.BitString.ofList (N.eval (enc a).length) s)
        rw [hof] at hg
        exact hg.resolve_left (not_le.mpr hlt)
      exact hspec.2 hle
  -- Use perfect-completeness + 2-trial amplification on `V_in` to get soundness `≤ 1 / 4` (≤ 1/3).
  let P₁ : Polynomial ℕ := (12 * pV + 1) * (12 * (12 * pV + 1) * pV)
  let Q₁ : Polynomial ℕ := 12 * (12 * pV + 1) * pV +
    (12 * pV + 1) * (12 * (12 * pV + 1) * qV)
  let V₁ : (α × List Bool) × List Bool → Bool :=
    ArthurMerlin.piTwoVerifier (encPair enc encBits) (12 * pV + 1)
      (12 * (12 * pV + 1) * pV) (12 * (12 * pV + 1) * qV)
      (arthurMerlinRepeat (encPair enc encBits) (6 * (12 * pV + 1)) pV qV V_in)
  have hV₁_poly : ComputableInPolyTime V₁ (encPair (encPair enc encBits) encBits) encBool :=
    ArthurMerlin.computableInPolyTime_piTwoVerifier
      (computableInPolyTime_arthurMerlinRepeat hV_in _ _ _) _ _ _
  have hOne : IsArthurMerlinOneVerifier encβ P₁ Q₁ (fun x ↦ V₁ (x.1.1, x.2)) B :=
    ArthurMerlin.isArthurMerlinOneVerifier_piTwoVerifier (hβ.repeatMajority _)
      (ArthurMerlin.eval_lt_mul pV) fun _ ↦ Nat.lt_two_pow_self
  let V₂ : (α × List Bool) × List Bool → Bool :=
    arthurMerlinRepeat (encPair enc encBits) 1 P₁ Q₁ V₁
  have hV₂_poly : ComputableInPolyTime V₂ (encPair (encPair enc encBits) encBits) encBool :=
    computableInPolyTime_arthurMerlinRepeat hV₁_poly 1 P₁ Q₁
  -- Shared-randomness verifier for `S_pow a` (uses `V₂` on each of the `p_out` blocks with a
  -- single shared random string of length `(2 * 1 * P₁).eval (encPair enc encBits (a, block_0))`).
  -- Since `(encPair enc encBits (a, x)).length = 2 * |a| + 1 + N(|a|) ≤ 2 * |a| + 1 + p_out *
  -- N(|a|)`
  -- (as `p_out ≥ 1`), we index by `L_in := 2 * X + 1 + N` and read `P_pow := (2 * 1 * P₁).comp X`?
  -- Even simpler: let `V_pow` read `P_pow := 2 * 1 * P₁` (evaluated at `encPair (a, tuple)` length)
  -- and slice the first `(2 * 1 * P₁).eval (2 * |a| + 1 + N(|a|))` bits as the shared random
  -- string!
  let L_in : Polynomial ℕ := 2 * Polynomial.X + 1 + N
  let P_blk : Polynomial ℕ := 2 * 1 * P₁
  let Q_blk : Polynomial ℕ := 2 * 1 * Q₁
  let V_pow : (α × List Bool) × List Bool → Bool := fun z ↦
    let n := (enc z.1.1).length
    let l_in := L_in.eval n
    let P_s := P_blk.eval l_in
    let Q_s := Q_blk.eval l_in
    let r_full := z.2.take (P_blk.eval (encPair enc encBits z.1).length)
    let r_s := r_full.take P_s
    let y_full := z.2.drop (P_blk.eval (encPair enc encBits z.1).length)
    (List.range p_out).all fun i ↦
      V₂ ((z.1.1, Cslib.BitString.listRow (N.eval n) i z.1.2),
        r_s ++ Cslib.BitString.listRow Q_s i y_full)
  have hV_pow_poly :
      ComputableInPolyTime V_pow (encPair (encPair enc encBits) encBits) encBool := by
    have hz1 := ComputableInPolyTime.fst (encPair enc encBits) encBits
    have hz2 := ComputableInPolyTime.snd (encPair enc encBits) encBits
    have ha := (ComputableInPolyTime.fst enc encBits).comp hz1
    have hx := (ComputableInPolyTime.snd enc encBits).comp hz1
    have hn := (ComputableInPolyTime.encoding_length enc).comp ha
    have hN := (ComputableInPolyTime.unary_eval N).comp hn
    have hLin := (ComputableInPolyTime.unary_eval L_in).comp hn
    have hPs := (ComputableInPolyTime.unary_eval P_blk).comp hLin
    have hQs := (ComputableInPolyTime.unary_eval Q_blk).comp hLin
    have hPfull := (ComputableInPolyTime.unary_eval P_blk).comp
      ((ComputableInPolyTime.encoding_length (encPair enc encBits)).comp hz1)
    have hrs := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsTakeWithInput hz2 hPfull) hPs
    have hyfull := ComputableInPolyTime.bitsDropWithInput hz2 hPfull
    exact ComputableInPolyTime.allConst (List.range p_out) fun i _ ↦
      hV₂_poly.comp ((ha.prod
          (ComputableInPolyTime.bitsRowWithInput hN (ComputableInPolyTime.const i) hx)).prod
        (ComputableInPolyTime.bitsAppend hrs
          (ComputableInPolyTime.bitsRowWithInput hQs (ComputableInPolyTime.const i) hyfull)))
  have hS_pow_ver : ∀ (a : α)
      (x : Cslib.BitString ((Polynomial.C p_out * N).eval (enc a).length)),
      (x ∈ S_pow a → 2 * 2 ^ P_blk.eval (encPair enc encBits (a, List.ofFn x)).length ≤
        3 * #{r : Fin (P_blk.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool |
          ∃ y : Fin ((Polynomial.C p_out * Q_blk).eval
              (encPair enc encBits (a, List.ofFn x)).length) → Bool,
            V_pow ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true}) ∧
      (x ∉ S_pow a → 2 * 2 ^ P_blk.eval (encPair enc encBits (a, List.ofFn x)).length ≤
        3 * #{r : Fin (P_blk.eval (encPair enc encBits (a, List.ofFn x)).length) → Bool |
          ∀ y : Fin ((Polynomial.C p_out * Q_blk).eval
              (encPair enc encBits (a, List.ofFn x)).length) → Bool,
            V_pow ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = false}) := by
    intro a x
    let l_in := L_in.eval (enc a).length
    let l_full := (encPair enc encBits (a, List.ofFn x)).length
    have hle_l : l_in ≤ l_full := by
      simp only [l_in, l_full, L_in, length_encPair, encBits_apply, List.length_ofFn,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat, Polynomial.eval_C]
      have : N.eval (enc a).length ≤ p_out * N.eval (enc a).length :=
        Nat.le_mul_of_pos_left _ hp_out
      omega
    have hle_P : P_blk.eval l_in ≤ P_blk.eval l_full := Polynomial.eval_mono P_blk hle_l
    have hle_Q : Q_blk.eval l_in ≤ Q_blk.eval l_full := Polynomial.eval_mono Q_blk hle_l
    have hN_eq : (Polynomial.C p_out * N).eval (enc a).length =
        p_out * N.eval (enc a).length := by simp
    let x' : Cslib.BitString (p_out * N.eval (enc a).length) :=
      Equiv.cast (congrArg Cslib.BitString hN_eq) x
    have hof_x : List.ofFn x' = List.ofFn x := ofFn_equiv_cast hN_eq x
    have hx_mem_iff : x ∈ S_pow a ↔ ∀ i : Fin p_out, Cslib.BitString.block x' i ∈ S a := by
      simp only [S_pow, mem_map_equiv, Cslib.BitString.mem_blockPower]
      rfl
    have hblk_len (i : Fin p_out) :
        (encPair enc encBits (a, List.ofFn (Cslib.BitString.block x' i))).length = l_in := by
      simp [l_in, L_in]
    constructor
    · intro hx
      have hblocks := hx_mem_iff.mp hx
      have hall : ∀ r : Cslib.BitString (P_blk.eval l_full),
          ∃ y : Cslib.BitString ((Polynomial.C p_out * Q_blk).eval l_full),
            V_pow ((a, List.ofFn x), List.ofFn r ++ List.ofFn y) = true := by
        intro r
        let r_s : Cslib.BitString (P_blk.eval l_in) :=
          Cslib.BitString.ofList _ ((List.ofFn r).take (P_blk.eval l_in))
        have hr_s : List.ofFn r_s = (List.ofFn r).take (P_blk.eval l_in) :=
          Cslib.BitString.ofFn_ofList (by simp [hle_P])
        have hreply (i : Fin p_out) : ∃ yᵢ : Cslib.BitString (Q_blk.eval l_in),
            V₂ ((a, List.ofFn (Cslib.BitString.block x' i)), List.ofFn r_s ++ List.ofFn yᵢ) =
              true := by
          let z : β := ⟨(a, List.ofFn (Cslib.BitString.block x' i)), List.length_ofFn⟩
          have hzB : z ∈ B := by simpa [B, z] using hblocks i
          have hzlen : (encβ z).length = l_in := hblk_len i
          have h1 := (hOne.arthurMerlinRepeat_one_perfect z).1 hzB
          rw [hzlen] at h1
          exact h1 r_s
        choose yᵢ hyᵢ using hreply
        let y_small : List Bool := List.ofFn (Cslib.BitString.blocksEquiv.symm yᵢ)
        have hy_le : y_small.length ≤ (Polynomial.C p_out * Q_blk).eval l_full := by
          simp only [y_small, List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_C]
          exact Nat.mul_le_mul_left p_out hle_Q
        let y : Cslib.BitString ((Polynomial.C p_out * Q_blk).eval l_full) :=
          Cslib.BitString.ofList _ y_small
        refine ⟨y, ?_⟩
        simp only [V_pow, List.all_eq_true, List.mem_range]
        intro i hi
        rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, ← hr_s, ← hof_x,
          Cslib.BitString.listRow_eq_ofFn (count := p_out) (N.eval (enc a).length) ⟨i, hi⟩ _,
          Cslib.BitString.ofList_ofFn]
        have hrow_y : Cslib.BitString.listRow (Q_blk.eval l_in) i (List.ofFn y) =
            List.ofFn (yᵢ ⟨i, hi⟩) := by
          have hpre : (List.ofFn y).take (p_out * Q_blk.eval l_in) = y_small := by
            have := Cslib.BitString.take_ofFn_ofList (k := p_out * Q_blk.eval l_in)
              (K := (Polynomial.C p_out * Q_blk).eval l_full) (by
                simpa [y_small] using hy_le) (Cslib.BitString.blocksEquiv.symm yᵢ)
            simpa [y, y_small] using this
          have hof_y : Cslib.BitString.ofList (p_out * Q_blk.eval l_in) (List.ofFn y) =
              Cslib.BitString.blocksEquiv.symm yᵢ := by
            have h1 : List.ofFn (Cslib.BitString.ofList (p_out * Q_blk.eval l_in) (List.ofFn y)) =
                (List.ofFn y).take (p_out * Q_blk.eval l_in) := by
              have hlen : p_out * Q_blk.eval l_in ≤ (List.ofFn y).length := by
                simpa [y_small] using hy_le
              refine List.ext_getElem
                (by rw [List.length_ofFn, List.length_take, Nat.min_eq_left hlen])
                fun j hj₁ hj₂ ↦ ?_
              have hj_lt : j < (List.ofFn y).length :=
                lt_of_lt_of_le (by simpa using hj₁) hlen
              rw [List.getElem_ofFn, Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj_lt, Option.getD_some, List.getElem_take]
            rw [hpre] at h1
            have h2 := congrArg (Cslib.BitString.ofList (p_out * Q_blk.eval l_in)) h1
            simpa [y_small, Cslib.BitString.ofList_ofFn] using h2
          rw [Cslib.BitString.listRow_eq_ofFn (count := p_out) (Q_blk.eval l_in) ⟨i, hi⟩ _,
            hof_y, Cslib.BitString.block_blocksEquiv_symm]
        rw [hrow_y]
        exact hyᵢ ⟨i, hi⟩
      rw [filter_true_of_mem fun r _ ↦ hall r, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      omega
    · intro hx
      have hbad : ∃ i₀ : Fin p_out, Cslib.BitString.block x' i₀ ∉ S a := by
        by_contra hall
        push Not at hall
        exact hx (hx_mem_iff.mpr hall)
      obtain ⟨i₀, hi₀⟩ := hbad
      let z : β := ⟨(a, List.ofFn (Cslib.BitString.block x' i₀)), List.length_ofFn⟩
      have hzB : z ∉ B := by simpa [B, z] using hi₀
      have hzlen : (encβ z).length = l_in := hblk_len i₀
      have hsnd := (hOne.arthurMerlinRepeat_one_perfect z).2 hzB
      rw [hzlen] at hsnd
      have htake_bnd := Cslib.BitString.mul_two_pow_le_mul_card_filter_take hle_P
        (fun w ↦ ∀ y : Cslib.BitString (Q_blk.eval l_in),
          V₂ ((a, List.ofFn (Cslib.BitString.block x' i₀)), w ++ List.ofFn y) = false) hsnd
      refine htake_bnd.trans (Nat.mul_le_mul_left 3 (card_le_card fun r hr ↦ ?_))
      have hr' := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_univ _, fun y ↦ ?_⟩
      rw [Bool.eq_false_iff]
      intro htrue
      simp only [V_pow, List.all_eq_true, List.mem_range] at htrue
      have hi₀_acc := htrue i₀.1 i₀.2
      have hrow_x : Cslib.BitString.listRow (N.eval (enc a).length) i₀.1 (List.ofFn x) =
          List.ofFn (Cslib.BitString.block x' i₀) := by
        rw [← hof_x, Cslib.BitString.listRow_eq_ofFn (count := p_out) (N.eval (enc a).length) i₀ _,
          Cslib.BitString.ofList_ofFn]
      rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hrow_x] at hi₀_acc
      have hrow_len : (Cslib.BitString.listRow (Q_blk.eval l_in) i₀.1 (List.ofFn y)).length =
          Q_blk.eval l_in := by simp [Cslib.BitString.listRow]
      let yᵢ : Cslib.BitString (Q_blk.eval l_in) :=
        Cslib.BitString.ofList _ (Cslib.BitString.listRow (Q_blk.eval l_in) i₀.1 (List.ofFn y))
      have hyᵢ : List.ofFn yᵢ = Cslib.BitString.listRow (Q_blk.eval l_in) i₀.1 (List.ofFn y) :=
        Cslib.BitString.ofFn_ofList hrow_len
      rw [← hyᵢ] at hi₀_acc
      exact Bool.false_ne_true ((hr' yᵢ).symm.trans hi₀_acc)
  -- Apply `mem_AM_of_card_amSet` to `S_pow` with threshold `K a ^ p_out`.
  have hcard_pow (a : α) : #(S_pow a) = #(S a) ^ p_out := by
    simp [S_pow]
  have hgap : 2 * p_out ^ p_out ≤ q_out ^ p_out := two_mul_pow_le_pow_of_lt hp_out hpq_out
  exact mem_AM_of_card_amSet (N := Polynomial.C p_out * N) (p_in := P_blk)
    (q_in := Polynomial.C p_out * Q_blk) (S := S_pow) (V_in := V_pow)
    (K := fun a ↦ K a ^ p_out) hV_pow_poly hS_pow_ver
    (hK.binary_pow' (.const p_out)) (fun a ↦ pow_pos (hKpos a) p_out)
    (fun a ha ↦ hcard_pow a ▸ Nat.pow_le_pow_left (hmem a ha) p_out)
    (fun a ha ↦ by
      rw [hcard_pow a]
      have hnot' : q_out * #(S a) ≤ p_out * K a := hnot a ha
      have hpow : q_out ^ p_out * #(S a) ^ p_out ≤ p_out ^ p_out * K a ^ p_out := by
        simpa [mul_pow] using Nat.pow_le_pow_left hnot' p_out
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (lt_trans hp_out hpq_out) p_out)
      calc q_out ^ p_out * (2 * #(S a) ^ p_out)
          = 2 * (q_out ^ p_out * #(S a) ^ p_out) := by ring
        _ ≤ 2 * (p_out ^ p_out * K a ^ p_out) := Nat.mul_le_mul_left 2 hpow
        _ = (2 * p_out ^ p_out) * K a ^ p_out := by ring
        _ ≤ q_out ^ p_out * K a ^ p_out := Nat.mul_le_mul_right _ hgap)


end CslibFrontier.Complexity
