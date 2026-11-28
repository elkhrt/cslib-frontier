/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Hierarchy Lifting for Parameterized Languages

Given a polynomially bounded natural-number invariant `r : α → ℕ` whose threshold relation
`{(a, k) | k ≤ r a}` lies in `Π₂ᵖ` (in particular, in `AM` via `AM ⊆ Π₂ᵖ`) and a parameterized
language `L ∈ Σ₂ᵖ` (in particular, in `coAM`) deciding a target language `A` when specialized to
the exact invariant value `k = r a`, the unparameterized language `A` lies in `Σ₃ᵖ ∩ Π₃ᵖ ⊆ PH`.

## Main results

- `CslibFrontier.Complexity.mem_SigmaP_three_of_bounded_invariant`: lifting to `Σ₃ᵖ`.
- `CslibFrontier.Complexity.mem_PiP_three_of_bounded_invariant`: lifting to `Π₃ᵖ`.
- `CslibFrontier.Complexity.mem_SigmaP_three_inter_PiP_three_of_AM_coAM`: specialization when the
  invariant threshold is in `AM` and the parameterized language is in `coAM`.
- `CslibFrontier.Complexity.mem_PH_of_AM_coAM_invariant`: corollary placing `A` in `PH`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

private theorem computableInPolyTime_countTrue :
    ComputableInPolyTime (fun w : List Bool ↦ w.count true) encBits encUnary := by
  have h := ComputableInPolyTime.countPWith (encA := encBool) (encL := encBits) (encP := encBool)
    (test := fun p : Bool × Bool ↦ p.2) (par := fun _ : List Bool ↦ true) (list := id)
    (ComputableInPolyTime.snd encBool encBool) (ComputableInPolyTime.const true)
    ComputableInPolyTime.id'
  simpa [List.count_eq_countP, beq_true] using h

/-- **Parameterized `Σ₃ᵖ` lifting**: if `r : α → ℕ` is polynomially bounded by `B`, its threshold
relation `{(a, k) | k ≤ r a}` lies in `Π₂ᵖ`, and `L ∈ Σ₂ᵖ` decides `A` at `k = r a`, then
`A ∈ Σ₃ᵖ`. -/
theorem mem_SigmaP_three_of_bounded_invariant {r : α → ℕ} {B : Polynomial ℕ}
    (hr : ∀ a, r a ≤ B.eval (enc a).length)
    (hThresh : {p : α × ℕ | p.2 ≤ r p.1} ∈ PiP 2 (encPair enc encUnary))
    {L : Set (α × ℕ)} (hL : L ∈ SigmaP 2 (encPair enc encUnary))
    (hA : ∀ a, a ∈ A ↔ (a, r a) ∈ L) : A ∈ SigmaP 3 enc := by
  obtain ⟨psT, VT, hpsT, hVT, hT⟩ := hThresh
  obtain ⟨pT₁, pT₂, rfl⟩ : ∃ p₁ p₂, psT = [p₁, p₂] := by
    match psT, hpsT with
    | [p₁, p₂], _ => exact ⟨p₁, p₂, rfl⟩
  obtain ⟨psL, VL, hpsL, hVL, hVL_ver⟩ := hL
  obtain ⟨pL₁, pL₂, rfl⟩ : ∃ p₁ p₂, psL = [p₁, p₂] := by
    match psL, hpsL with
    | [p₁, p₂], _ => exact ⟨p₁, p₂, rfl⟩
  let Len : Polynomial ℕ := 2 * Polynomial.X + 1 + (B + 1)
  let M_T1 := pT₁.comp Len
  let M_T2 := pT₂.comp Len
  let M_L1 := pL₁.comp Len
  let M_L2 := pL₂.comp Len
  let q1 : Polynomial ℕ := B + M_T1 + M_L1
  let q2 : Polynomial ℕ := M_T1 + M_T2 + M_L2
  let q3 : Polynomial ℕ := M_T2
  let V : α × List Bool → Bool := fun x ↦
    let n := (enc x.1).length
    let b := B.eval n
    let mT1 := M_T1.eval n
    let mT2 := M_T2.eval n
    let mL1 := M_L1.eval n
    let mL2 := M_L2.eval n
    let w1 := x.2.take (b + mT1 + mL1)
    let w2 := (x.2.drop (b + mT1 + mL1)).take (mT1 + mT2 + mL2)
    let w3 := x.2.drop (b + mT1 + mL1 + (mT1 + mT2 + mL2))
    let k := (w1.take b).count true
    let u_lt := (w1.drop b).take mT1
    let w_L := w1.drop (b + mT1)
    let u_le := w2.take mT1
    let v_lt := (w2.drop mT1).take mT2
    let u_L := w2.drop (mT1 + mT2)
    let lk := (encPair enc encUnary (x.1, k)).length
    let lk1 := (encPair enc encUnary (x.1, k + 1)).length
    VT ((x.1, k), u_le.take (pT₁.eval lk) ++ w3.take (pT₂.eval lk)) &&
      !VT ((x.1, k + 1), u_lt.take (pT₁.eval lk1) ++ v_lt.take (pT₂.eval lk1)) &&
      VL ((x.1, k), w_L.take (pL₁.eval lk) ++ u_L.take (pL₂.eval lk))
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool := by
    have ha := ComputableInPolyTime.fst enc encBits
    have hword := ComputableInPolyTime.snd enc encBits
    have hn := (ComputableInPolyTime.encoding_length enc).comp ha
    have hb := (ComputableInPolyTime.unary_eval B).comp hn
    have hmT1 := (ComputableInPolyTime.unary_eval M_T1).comp hn
    have hmT2 := (ComputableInPolyTime.unary_eval M_T2).comp hn
    have hmL1 := (ComputableInPolyTime.unary_eval M_L1).comp hn
    have hmL2 := (ComputableInPolyTime.unary_eval M_L2).comp hn
    have hq1 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hb hmT1) hmL1
    have hq2 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hmT1 hmT2) hmL2
    have hq12 := ComputableInPolyTime.unary_add' hq1 hq2
    have hw1 := ComputableInPolyTime.bitsTakeWithInput hword hq1
    have hw2 := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hword hq1) hq2
    have hw3 := ComputableInPolyTime.bitsDropWithInput hword hq12
    have hk := computableInPolyTime_countTrue.comp
      (ComputableInPolyTime.bitsTakeWithInput hw1 hb)
    have hk1 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
    have hu_lt := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw1 hb) hmT1
    have hw_L := ComputableInPolyTime.bitsDropWithInput hw1
      (ComputableInPolyTime.unary_add' hb hmT1)
    have hu_le := ComputableInPolyTime.bitsTakeWithInput hw2 hmT1
    have hv_lt := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw2 hmT1) hmT2
    have hu_L := ComputableInPolyTime.bitsDropWithInput hw2
      (ComputableInPolyTime.unary_add' hmT1 hmT2)
    have hlk := (ComputableInPolyTime.encoding_length (encPair enc encUnary)).comp (ha.prod hk)
    have hlk1 := (ComputableInPolyTime.encoding_length (encPair enc encUnary)).comp (ha.prod hk1)
    have hc1 := hVT.comp ((ha.prod hk).prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hu_le
        ((ComputableInPolyTime.unary_eval pT₁).comp hlk))
      (ComputableInPolyTime.bitsTakeWithInput hw3
        ((ComputableInPolyTime.unary_eval pT₂).comp hlk))))
    have hc2 := ComputableInPolyTime.bool_not.comp (hVT.comp ((ha.prod hk1).prod
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsTakeWithInput hu_lt
          ((ComputableInPolyTime.unary_eval pT₁).comp hlk1))
        (ComputableInPolyTime.bitsTakeWithInput hv_lt
          ((ComputableInPolyTime.unary_eval pT₂).comp hlk1)))))
    have hc3 := hVL.comp ((ha.prod hk).prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hw_L ((ComputableInPolyTime.unary_eval pL₁).comp hlk))
      (ComputableInPolyTime.bitsTakeWithInput hu_L
        ((ComputableInPolyTime.unary_eval pL₂).comp hlk))))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
  refine ⟨[q1, q2, q3], V, rfl, hV, fun a ↦ ?_⟩
  have hsplit_list : ∀ {u v w : List Bool} {l₁ l₂ : ℕ},
      u.length = l₁ → v.length = l₂ →
      (u ++ (v ++ w)).take l₁ = u ∧
      ((u ++ (v ++ w)).drop l₁).take l₂ = v ∧
      (u ++ (v ++ w)).drop (l₁ + l₂) = w := fun hu hv ↦
    ⟨List.take_left' hu, by rw [List.drop_left' hu, List.take_left' hv],
      by rw [← List.append_assoc, List.drop_left' (by simp [hu, hv])]⟩
  have hlen_le (k : ℕ) (hk : k ≤ B.eval (enc a).length) :
      (encPair enc encUnary (a, k)).length ≤ Len.eval (enc a).length ∧
      (encPair enc encUnary (a, k + 1)).length ≤ Len.eval (enc a).length := by
    simp only [Len, length_encPair, encUnary_apply, List.length_replicate, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
    alternation_nil, List.append_nil]
  have hq1_ev : q1.eval (enc a).length =
      B.eval (enc a).length + M_T1.eval (enc a).length + M_L1.eval (enc a).length := by simp [q1]
  have hq2_ev : q2.eval (enc a).length =
      M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L2.eval (enc a).length := by simp [q2]
  have hq3_ev : q3.eval (enc a).length = M_T2.eval (enc a).length := by simp [q3]
  constructor
  · intro ha
    have hle_ra : r a ≤ r a := le_rfl
    have hnot_ra1 : ¬(r a + 1 ≤ r a) := by omega
    have h1 := (hT (a, r a)).mp hle_ra
    have h2 : ¬ Alternation false ([pT₁, pT₂].map fun p ↦ p.eval (encPair enc encUnary (a, r a +
      1)).length)
        (fun w ↦ VT ((a, r a + 1), w) = true) := fun h ↦ hnot_ra1 ((hT (a, r a + 1)).mpr h)
    rw [not_alternation] at h2
    have h3 := (hVL_ver (a, r a)).mp ((hA a).mp ha)
    simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
      alternation_nil, List.append_nil, Bool.not_false, Bool.not_eq_true] at h1 h2 h3
    obtain ⟨u_lt, hu_lt_len, hu_lt_all⟩ := h2
    obtain ⟨w_L, hw_L_len, hw_L_all⟩ := h3
    have hra : r a ≤ B.eval (enc a).length := hr a
    have ⟨hlk, hlk1⟩ := hlen_le (r a) hra
    have hm1 : pT₁.eval (encPair enc encUnary (a, r a + 1)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk1
    have hmL1 : pL₁.eval (encPair enc encUnary (a, r a)).length ≤ M_L1.eval (enc a).length := by
      simpa [M_L1, Polynomial.eval_comp] using Polynomial.eval_mono pL₁ hlk
    let wk := List.replicate (r a) true ++ List.replicate (B.eval (enc a).length - r a) false
    have hwk_len : wk.length = B.eval (enc a).length := by simp [wk]; omega
    have hwk_cnt : wk.count true = r a := by simp [wk, List.count_replicate]
    let u_lt' := u_lt ++ List.replicate (M_T1.eval (enc a).length - u_lt.length) false
    let w_L' := w_L ++ List.replicate (M_L1.eval (enc a).length - w_L.length) false
    have hu_lt'_len : u_lt'.length = M_T1.eval (enc a).length := by simp [u_lt']; omega
    have hw_L'_len : w_L'.length = M_L1.eval (enc a).length := by simp [w_L']; omega
    have hlen_w1 : (wk ++ u_lt' ++ w_L').length =
        B.eval (enc a).length + M_T1.eval (enc a).length + M_L1.eval (enc a).length := by
      simp [hwk_len, hu_lt'_len, hw_L'_len, add_assoc]
    refine ⟨wk ++ u_lt' ++ w_L', by rw [hq1_ev]; exact hlen_w1, fun w2 hw2 ↦ ?_⟩
    rw [hq2_ev] at hw2
    have hm1_le : pT₁.eval (encPair enc encUnary (a, r a)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk
    have hm2_le : pT₂.eval (encPair enc encUnary (a, r a)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk
    have hm2_lt : pT₂.eval (encPair enc encUnary (a, r a + 1)).length ≤
        M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk1
    have hmL2_le : pL₂.eval (encPair enc encUnary (a, r a)).length ≤ M_L2.eval (enc a).length := by
      simpa [M_L2, Polynomial.eval_comp] using Polynomial.eval_mono pL₂ hlk
    let u_le_sub := (w2.take (M_T1.eval (enc a).length)).take
      (pT₁.eval (encPair enc encUnary (a, r a)).length)
    have hu_le_len : u_le_sub.length = pT₁.eval (encPair enc encUnary (a, r a)).length := by
      simp only [u_le_sub, List.length_take, hw2]; omega
    obtain ⟨v_le, hv_le_len, hv_le_ok⟩ := h1 u_le_sub hu_le_len
    let w3 := v_le ++ List.replicate (M_T2.eval (enc a).length - v_le.length) false
    refine ⟨w3, by
      rw [hq3_ev]; simp only [w3, List.length_append, List.length_replicate]; omega, ?_⟩
    obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hlen_w1 hw2 (w := w3)
    simp only [V, Bool.and_eq_true, Bool.not_eq_true']
    rw [hs1, hs2, hs3]
    have htake_b : (wk ++ u_lt' ++ w_L').take (B.eval (enc a).length) = wk := by
      rw [List.append_assoc]; exact List.take_left' hwk_len
    have hdrop_b : (wk ++ u_lt' ++ w_L').drop (B.eval (enc a).length) = u_lt' ++ w_L' := by
      rw [List.append_assoc]; exact List.drop_left' hwk_len
    have htake_u : (u_lt' ++ w_L').take (M_T1.eval (enc a).length) = u_lt' :=
      List.take_left' hu_lt'_len
    have hdrop_bu :
        (wk ++ u_lt' ++ w_L').drop (B.eval (enc a).length + M_T1.eval (enc a).length) = w_L' :=
      List.drop_left' (by simp [hwk_len, hu_lt'_len])
    rw [htake_b, hwk_cnt, hdrop_b, htake_u, hdrop_bu]
    have h1' : w3.take (pT₂.eval (encPair enc encUnary (a, r a)).length) = v_le := by
      simp only [w3]; exact List.take_left' hv_le_len
    have h2' : u_lt'.take (pT₁.eval (encPair enc encUnary (a, r a + 1)).length) = u_lt := by
      simp only [u_lt']; exact List.take_left' hu_lt_len
    have h3' : w_L'.take (pL₁.eval (encPair enc encUnary (a, r a)).length) = w_L := by
      simp only [w_L']; exact List.take_left' hw_L_len
    rw [h1', h2', h3']
    refine ⟨⟨hv_le_ok, ?_⟩, ?_⟩
    · exact hu_lt_all _ (by simp only [List.length_take, List.length_drop, hw2]; omega)
    · exact hw_L_all _ (by simp only [List.length_take, List.length_drop, hw2]; omega)
  · rintro ⟨w1, hw1, hall⟩
    rw [hq1_ev] at hw1
    set k := (w1.take (B.eval (enc a).length)).count true
    have hk_le : k ≤ B.eval (enc a).length := (List.count_le_length).trans (by simp [hw1])
    have ⟨hlk, hlk1⟩ := hlen_le k hk_le
    have hm1_le : pT₁.eval (encPair enc encUnary (a, k)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk
    have hm2_le : pT₂.eval (encPair enc encUnary (a, k)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk
    have hm1_lt : pT₁.eval (encPair enc encUnary (a, k + 1)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk1
    have hm2_lt : pT₂.eval (encPair enc encUnary (a, k + 1)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk1
    have hmL1_le : pL₁.eval (encPair enc encUnary (a, k)).length ≤ M_L1.eval (enc a).length := by
      simpa [M_L1, Polynomial.eval_comp] using Polynomial.eval_mono pL₁ hlk
    have hmL2_le : pL₂.eval (encPair enc encUnary (a, k)).length ≤ M_L2.eval (enc a).length := by
      simpa [M_L2, Polynomial.eval_comp] using Polynomial.eval_mono pL₂ hlk
    have hk_le_r : k ≤ r a := by
      rw [show k ≤ r a ↔ (a, k) ∈ {p : α × ℕ | p.2 ≤ r p.1} from Iff.rfl, hT]
      simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
        alternation_nil, List.append_nil]
      intro u hu
      let w2 := (u ++ List.replicate (M_T1.eval (enc a).length - u.length) false) ++
        List.replicate (M_T2.eval (enc a).length + M_L2.eval (enc a).length) false
      have hw2_len' : w2.length =
          M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L2.eval (enc a).length := by
        simp only [w2, List.length_append, List.length_replicate]; omega
      obtain ⟨w3, hw3, hVok⟩ := hall w2 (by rw [hq2_ev]; exact hw2_len')
      obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
      simp only [V, Bool.and_eq_true] at hVok
      rw [hs1, hs2, hs3] at hVok
      have hu_eq : (w2.take (M_T1.eval (enc a).length)).take
          (pT₁.eval (encPair enc encUnary (a, k)).length) = u := by
        dsimp only [w2]
        rw [List.take_left' (by simp only [List.length_append, List.length_replicate]; omega),
          List.take_left' hu]
      refine ⟨w3.take (pT₂.eval (encPair enc encUnary (a, k)).length),
        by rw [hq3_ev] at hw3; simp only [List.length_take, hw3]; omega, ?_⟩
      simpa only [k, hu_eq] using hVok.1.1
    have hnot_k1 : ¬(k + 1 ≤ r a) := by
      intro hmem
      have h1 := (hT (a, k + 1)).mp hmem
      simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
        alternation_nil, List.append_nil] at h1
      let u_lt := ((w1.drop (B.eval (enc a).length)).take (M_T1.eval (enc a).length)).take
        (pT₁.eval (encPair enc encUnary (a, k + 1)).length)
      obtain ⟨v_lt, hv_lt_len, hv_lt_ok⟩ := h1 u_lt
        (by simp only [u_lt, List.length_take, List.length_drop, hw1]; omega)
      let w2 := List.replicate (M_T1.eval (enc a).length) false ++
        ((v_lt ++ List.replicate (M_T2.eval (enc a).length - v_lt.length) false) ++
        List.replicate (M_L2.eval (enc a).length) false)
      have hw2_len' : w2.length =
          M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L2.eval (enc a).length := by
        simp only [w2, List.length_append, List.length_replicate]; omega
      obtain ⟨w3, _, hVok⟩ := hall w2 (by rw [hq2_ev]; exact hw2_len')
      obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
      simp only [V, Bool.and_eq_true, Bool.not_eq_true'] at hVok
      rw [hs1, hs2, hs3] at hVok
      have hv_eq : ((w2.drop (M_T1.eval (enc a).length)).take (M_T2.eval (enc a).length)).take
          (pT₂.eval (encPair enc encUnary (a, k + 1)).length) = v_lt := by
        dsimp only [w2]
        rw [List.drop_left' (by simp),
          List.take_left' (by simp only [List.length_append, List.length_replicate]; omega),
          List.take_left' hv_lt_len]
      have hbad : VT ((a, k + 1), u_lt ++ v_lt) = false := by
        simpa only [k, u_lt, hv_eq] using hVok.1.2
      exact Bool.false_ne_true (hbad.symm.trans hv_lt_ok)
    have hk_eq : k = r a := by omega
    rw [hA a, ← hk_eq, hVL_ver]
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil]
    refine ⟨(w1.drop (B.eval (enc a).length + M_T1.eval (enc a).length)).take
        (pL₁.eval (encPair enc encUnary (a, k)).length),
      by simp only [List.length_take, List.length_drop, hw1]; omega, fun u_L hu_L ↦ ?_⟩
    let w2 := List.replicate (M_T1.eval (enc a).length + M_T2.eval (enc a).length) false ++
      (u_L ++ List.replicate (M_L2.eval (enc a).length - u_L.length) false)
    have hw2_len' : w2.length =
        M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L2.eval (enc a).length := by
      simp only [w2, List.length_append, List.length_replicate]; omega
    obtain ⟨w3, _, hVok⟩ := hall w2 (by rw [hq2_ev]; exact hw2_len')
    obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
    simp only [V, Bool.and_eq_true] at hVok
    rw [hs1, hs2, hs3] at hVok
    have huL_eq : (w2.drop (M_T1.eval (enc a).length + M_T2.eval (enc a).length)).take
        (pL₂.eval (encPair enc encUnary (a, k)).length) = u_L := by
      dsimp only [w2]
      rw [List.drop_left' (by simp), List.take_left' hu_L]
    simpa only [k, huL_eq] using hVok.2

/-- **Parameterized `Π₃ᵖ` lifting**: under the same hypotheses (`r` bounded by `B`, threshold in
`Π₂ᵖ`, fixed-parameter language `L ∈ Σ₂ᵖ`), `A ∈ Π₃ᵖ`. -/
theorem mem_PiP_three_of_bounded_invariant {r : α → ℕ} {B : Polynomial ℕ}
    (hr : ∀ a, r a ≤ B.eval (enc a).length)
    (hThresh : {p : α × ℕ | p.2 ≤ r p.1} ∈ PiP 2 (encPair enc encUnary))
    {L : Set (α × ℕ)} (hL : L ∈ SigmaP 2 (encPair enc encUnary))
    (hA : ∀ a, a ∈ A ↔ (a, r a) ∈ L) : A ∈ PiP 3 enc := by
  obtain ⟨psT, VT, hpsT, hVT, hT⟩ := hThresh
  obtain ⟨pT₁, pT₂, rfl⟩ : ∃ p₁ p₂, psT = [p₁, p₂] := by
    match psT, hpsT with
    | [p₁, p₂], _ => exact ⟨p₁, p₂, rfl⟩
  obtain ⟨psL, VL, hpsL, hVL, hVL_ver⟩ := hL
  obtain ⟨pL₁, pL₂, rfl⟩ : ∃ p₁ p₂, psL = [p₁, p₂] := by
    match psL, hpsL with
    | [p₁, p₂], _ => exact ⟨p₁, p₂, rfl⟩
  let Len : Polynomial ℕ := 2 * Polynomial.X + 1 + (B + 1)
  let M_T1 := pT₁.comp Len
  let M_T2 := pT₂.comp Len
  let M_L1 := pL₁.comp Len
  let M_L2 := pL₂.comp Len
  let q1 : Polynomial ℕ := B + M_T1
  let q2 : Polynomial ℕ := M_T1 + M_T2 + M_L1
  let q3 : Polynomial ℕ := M_T2 + M_L2
  let V : α × List Bool → Bool := fun x ↦
    let n := (enc x.1).length
    let b := B.eval n
    let mT1 := M_T1.eval n
    let mT2 := M_T2.eval n
    let mL1 := M_L1.eval n
    let mL2 := M_L2.eval n
    let w1 := x.2.take (b + mT1)
    let w2 := (x.2.drop (b + mT1)).take (mT1 + mT2 + mL1)
    let w3 := x.2.drop (b + mT1 + (mT1 + mT2 + mL1))
    let k := (w1.take b).count true
    let u_succ := w1.drop b
    let u_le := w2.take mT1
    let v_succ := (w2.drop mT1).take mT2
    let w_L := w2.drop (mT1 + mT2)
    let v_le := w3.take mT2
    let u_L := w3.drop mT2
    let lk := (encPair enc encUnary (x.1, k)).length
    let lk1 := (encPair enc encUnary (x.1, k + 1)).length
    !VT ((x.1, k), u_le.take (pT₁.eval lk) ++ v_le.take (pT₂.eval lk)) ||
      VT ((x.1, k + 1), u_succ.take (pT₁.eval lk1) ++ v_succ.take (pT₂.eval lk1)) ||
      VL ((x.1, k), w_L.take (pL₁.eval lk) ++ u_L.take (pL₂.eval lk))
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool := by
    have ha := ComputableInPolyTime.fst enc encBits
    have hword := ComputableInPolyTime.snd enc encBits
    have hn := (ComputableInPolyTime.encoding_length enc).comp ha
    have hb := (ComputableInPolyTime.unary_eval B).comp hn
    have hmT1 := (ComputableInPolyTime.unary_eval M_T1).comp hn
    have hmT2 := (ComputableInPolyTime.unary_eval M_T2).comp hn
    have hmL1 := (ComputableInPolyTime.unary_eval M_L1).comp hn
    have hq1 := ComputableInPolyTime.unary_add' hb hmT1
    have hq2 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hmT1 hmT2) hmL1
    have hq12 := ComputableInPolyTime.unary_add' hq1 hq2
    have hw1 := ComputableInPolyTime.bitsTakeWithInput hword hq1
    have hw2 := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hword hq1) hq2
    have hw3 := ComputableInPolyTime.bitsDropWithInput hword hq12
    have hk := computableInPolyTime_countTrue.comp
      (ComputableInPolyTime.bitsTakeWithInput hw1 hb)
    have hk1 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
    have hu_succ := ComputableInPolyTime.bitsDropWithInput hw1 hb
    have hu_le := ComputableInPolyTime.bitsTakeWithInput hw2 hmT1
    have hv_succ := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw2 hmT1) hmT2
    have hw_L := ComputableInPolyTime.bitsDropWithInput hw2
      (ComputableInPolyTime.unary_add' hmT1 hmT2)
    have hv_le := ComputableInPolyTime.bitsTakeWithInput hw3 hmT2
    have hu_L := ComputableInPolyTime.bitsDropWithInput hw3 hmT2
    have hlk := (ComputableInPolyTime.encoding_length (encPair enc encUnary)).comp (ha.prod hk)
    have hlk1 := (ComputableInPolyTime.encoding_length (encPair enc encUnary)).comp (ha.prod hk1)
    have hc1 := ComputableInPolyTime.bool_not.comp (hVT.comp ((ha.prod hk).prod
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsTakeWithInput hu_le
          ((ComputableInPolyTime.unary_eval pT₁).comp hlk))
        (ComputableInPolyTime.bitsTakeWithInput hv_le
          ((ComputableInPolyTime.unary_eval pT₂).comp hlk)))))
    have hc2 := hVT.comp ((ha.prod hk1).prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hu_succ
        ((ComputableInPolyTime.unary_eval pT₁).comp hlk1))
      (ComputableInPolyTime.bitsTakeWithInput hv_succ
        ((ComputableInPolyTime.unary_eval pT₂).comp hlk1))))
    have hc3 := hVL.comp ((ha.prod hk).prod (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hw_L ((ComputableInPolyTime.unary_eval pL₁).comp hlk))
      (ComputableInPolyTime.bitsTakeWithInput hu_L
        ((ComputableInPolyTime.unary_eval pL₂).comp hlk))))
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hc1 hc2) hc3
  refine ⟨[q1, q2, q3], V, rfl, hV, fun a ↦ ?_⟩
  have hsplit_list : ∀ {u v w : List Bool} {l₁ l₂ : ℕ},
      u.length = l₁ → v.length = l₂ →
      (u ++ (v ++ w)).take l₁ = u ∧
      ((u ++ (v ++ w)).drop l₁).take l₂ = v ∧
      (u ++ (v ++ w)).drop (l₁ + l₂) = w := fun hu hv ↦
    ⟨List.take_left' hu, by rw [List.drop_left' hu, List.take_left' hv],
      by rw [← List.append_assoc, List.drop_left' (by simp [hu, hv])]⟩
  have hlen_le (k : ℕ) (hk : k ≤ B.eval (enc a).length) :
      (encPair enc encUnary (a, k)).length ≤ Len.eval (enc a).length ∧
      (encPair enc encUnary (a, k + 1)).length ≤ Len.eval (enc a).length := by
    simp only [Len, length_encPair, encUnary_apply, List.length_replicate, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
    alternation_nil, List.append_nil]
  have hq1_ev : q1.eval (enc a).length =
      B.eval (enc a).length + M_T1.eval (enc a).length := by simp [q1]
  have hq2_ev : q2.eval (enc a).length =
      M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L1.eval (enc a).length := by simp [q2]
  have hq3_ev : q3.eval (enc a).length =
      M_T2.eval (enc a).length + M_L2.eval (enc a).length := by simp [q3]
  constructor
  · intro ha w1 hw1
    rw [hq1_ev] at hw1
    set k := (w1.take (B.eval (enc a).length)).count true
    have hk_le : k ≤ B.eval (enc a).length := (List.count_le_length).trans (by simp [hw1])
    have ⟨hlk, hlk1⟩ := hlen_le k hk_le
    have hm1_le : pT₁.eval (encPair enc encUnary (a, k)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk
    have hm2_le : pT₂.eval (encPair enc encUnary (a, k)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk
    have hm1_lt : pT₁.eval (encPair enc encUnary (a, k + 1)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk1
    have hm2_lt : pT₂.eval (encPair enc encUnary (a, k + 1)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk1
    have hmL1_le : pL₁.eval (encPair enc encUnary (a, k)).length ≤ M_L1.eval (enc a).length := by
      simpa [M_L1, Polynomial.eval_comp] using Polynomial.eval_mono pL₁ hlk
    have hmL2_le : pL₂.eval (encPair enc encUnary (a, k)).length ≤ M_L2.eval (enc a).length := by
      simpa [M_L2, Polynomial.eval_comp] using Polynomial.eval_mono pL₂ hlk
    by_cases hkr : k < r a
    · -- `k + 1 ≤ r a`: satisfy disjunct 2 (`VT ((a, k + 1), ...)`).
      have hsucc := (hT (a, k + 1)).mp (show k + 1 ≤ r a by omega)
      simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
        alternation_nil, List.append_nil] at hsucc
      obtain ⟨v_s, hv_s_len, hv_s_ok⟩ := hsucc
        ((w1.drop (B.eval (enc a).length)).take (pT₁.eval (encPair enc encUnary (a, k + 1)).length))
        (by simp only [List.length_take, List.length_drop, hw1]; omega)
      let w2 := List.replicate (M_T1.eval (enc a).length) false ++
        ((v_s ++ List.replicate (M_T2.eval (enc a).length - v_s.length) false) ++
        List.replicate (M_L1.eval (enc a).length) false)
      have hw2_len' : w2.length =
          M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L1.eval (enc a).length := by
        simp only [w2, List.length_append, List.length_replicate]; omega
      refine ⟨w2, by rw [hq2_ev]; exact hw2_len', fun w3 hw3 ↦ ?_⟩
      obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
      simp only [V, Bool.or_eq_true]
      rw [hs1, hs2, hs3]
      have hvs_eq : ((w2.drop (M_T1.eval (enc a).length)).take (M_T2.eval (enc a).length)).take
          (pT₂.eval (encPair enc encUnary (a, k + 1)).length) = v_s := by
        dsimp only [w2]
        rw [List.drop_left' (by simp),
          List.take_left' (by simp only [List.length_append, List.length_replicate]; omega),
          List.take_left' hv_s_len]
      left; right
      simpa only [k, hvs_eq] using hv_s_ok
    · by_cases hkeq : k = r a
      · -- `k = r a`: satisfy disjunct 3 (`VL ((a, k), ...)`).
        have h3 := (hVL_ver (a, k)).mp (hkeq ▸ (hA a).mp ha)
        simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
          alternation_nil, List.append_nil] at h3
        obtain ⟨w_L, hw_L_len, hw_L_all⟩ := h3
        let w2 := List.replicate (M_T1.eval (enc a).length + M_T2.eval (enc a).length) false ++
          (w_L ++ List.replicate (M_L1.eval (enc a).length - w_L.length) false)
        have hw2_len' : w2.length =
            M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L1.eval (enc a).length := by
          simp only [w2, List.length_append, List.length_replicate]; omega
        refine ⟨w2, by rw [hq2_ev]; exact hw2_len', fun w3 hw3 ↦ ?_⟩
        rw [hq3_ev] at hw3
        obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
        simp only [V, Bool.or_eq_true]
        rw [hs1, hs2, hs3]
        have hwL_eq : (w2.drop (M_T1.eval (enc a).length + M_T2.eval (enc a).length)).take
            (pL₁.eval (encPair enc encUnary (a, k)).length) = w_L := by
          dsimp only [w2]
          rw [List.drop_left' (by simp), List.take_left' hw_L_len]
        right
        rw [hwL_eq]
        exact hw_L_all _ (by
          change ((w3.drop _).take (pL₂.eval (encPair enc encUnary (a, k)).length)).length = _
          simp only [List.length_take, List.length_drop, hw3]; omega)
      · -- `k > r a`: satisfy disjunct 1 (`!VT ((a, k), ...)`).
        have hnot : ¬(k ≤ r a) := by omega
        have h1 : ¬ Alternation false ([pT₁, pT₂].map fun p ↦ p.eval (encPair enc encUnary (a,
          k)).length)
            (fun w ↦ VT ((a, k), w) = true) := fun h ↦ hnot ((hT (a, k)).mpr h)
        rw [not_alternation] at h1
        simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
          alternation_nil, List.append_nil, Bool.not_false, Bool.not_eq_true] at h1
        obtain ⟨u_le, hu_le_len, hu_le_all⟩ := h1
        let w2 := (u_le ++ List.replicate (M_T1.eval (enc a).length - u_le.length) false) ++
          List.replicate (M_T2.eval (enc a).length + M_L1.eval (enc a).length) false
        have hw2_len' : w2.length =
            M_T1.eval (enc a).length + M_T2.eval (enc a).length + M_L1.eval (enc a).length := by
          simp only [w2, List.length_append, List.length_replicate]; omega
        refine ⟨w2, by rw [hq2_ev]; exact hw2_len', fun w3 hw3 ↦ ?_⟩
        rw [hq3_ev] at hw3
        obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1 hw2_len' (w := w3)
        simp only [V, Bool.or_eq_true, Bool.not_eq_true']
        rw [hs1, hs2, hs3]
        have hu_eq : (w2.take (M_T1.eval (enc a).length)).take
            (pT₁.eval (encPair enc encUnary (a, k)).length) = u_le := by
          dsimp only [w2]
          rw [List.take_left' (by simp only [List.length_append, List.length_replicate]; omega),
            List.take_left' hu_le_len]
        left; left
        rw [hu_eq]
        exact hu_le_all _ (by
          change ((w3.take _).take (pT₂.eval (encPair enc encUnary (a, k)).length)).length = _
          simp only [List.length_take, hw3]; omega)
  · intro hall
    have hra : r a ≤ B.eval (enc a).length := hr a
    have ⟨hlk, hlk1⟩ := hlen_le (r a) hra
    have hm1_le : pT₁.eval (encPair enc encUnary (a, r a)).length ≤ M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk
    have hm2_le : pT₂.eval (encPair enc encUnary (a, r a)).length ≤ M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk
    have hm1_lt : pT₁.eval (encPair enc encUnary (a, r a + 1)).length ≤
        M_T1.eval (enc a).length := by
      simpa [M_T1, Polynomial.eval_comp] using Polynomial.eval_mono pT₁ hlk1
    have hm2_lt : pT₂.eval (encPair enc encUnary (a, r a + 1)).length ≤
        M_T2.eval (enc a).length := by
      simpa [M_T2, Polynomial.eval_comp] using Polynomial.eval_mono pT₂ hlk1
    have hmL1_le : pL₁.eval (encPair enc encUnary (a, r a)).length ≤ M_L1.eval (enc a).length := by
      simpa [M_L1, Polynomial.eval_comp] using Polynomial.eval_mono pL₁ hlk
    have hmL2_le : pL₂.eval (encPair enc encUnary (a, r a)).length ≤ M_L2.eval (enc a).length := by
      simpa [M_L2, Polynomial.eval_comp] using Polynomial.eval_mono pL₂ hlk
    have hnot_succ : ¬(r a + 1 ≤ r a) := by omega
    have h2 : ¬ Alternation false ([pT₁, pT₂].map fun p ↦ p.eval (encPair enc encUnary (a, r a +
      1)).length)
        (fun w ↦ VT ((a, r a + 1), w) = true) := fun h ↦ hnot_succ ((hT (a, r a + 1)).mpr h)
    rw [not_alternation] at h2
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil, Bool.not_false, Bool.not_eq_true] at h2
    obtain ⟨u_succ, hu_succ_len, hu_succ_all⟩ := h2
    let wk := List.replicate (r a) true ++ List.replicate (B.eval (enc a).length - r a) false
    have hwk_len : wk.length = B.eval (enc a).length := by simp [wk]; omega
    have hwk_cnt : wk.count true = r a := by simp [wk, List.count_replicate]
    let w1 := wk ++ (u_succ ++ List.replicate (M_T1.eval (enc a).length - u_succ.length) false)
    have hw1_len' : w1.length = B.eval (enc a).length + M_T1.eval (enc a).length := by
      simp only [w1, List.length_append, List.length_replicate, hwk_len]; omega
    obtain ⟨w2, hw2, hw2_all⟩ := hall w1 (by rw [hq1_ev]; exact hw1_len')
    rw [hq2_ev] at hw2
    have hle_ra := (hT (a, r a)).mp (show r a ≤ r a from le_rfl)
    simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
      alternation_nil, List.append_nil] at hle_ra
    obtain ⟨v_le, hv_le_len, hv_le_ok⟩ := hle_ra
      ((w2.take (M_T1.eval (enc a).length)).take (pT₁.eval (encPair enc encUnary (a, r a)).length))
      (by simp only [List.length_take, hw2]; omega)
    rw [hA a, hVL_ver]
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil]
    refine ⟨(w2.drop (M_T1.eval (enc a).length + M_T2.eval (enc a).length)).take
        (pL₁.eval (encPair enc encUnary (a, r a)).length),
      by simp only [List.length_take, List.length_drop, hw2]; omega, fun u_L hu_L ↦ ?_⟩
    let w3 := (v_le ++ List.replicate (M_T2.eval (enc a).length - v_le.length) false) ++
      (u_L ++ List.replicate (M_L2.eval (enc a).length - u_L.length) false)
    have hw3_len : w3.length = q3.eval (enc a).length := by
      rw [hq3_ev]; simp only [w3, List.length_append, List.length_replicate]; omega
    have hVok := hw2_all w3 hw3_len
    obtain ⟨hs1, hs2, hs3⟩ := hsplit_list hw1_len' hw2 (w := w3)
    simp only [V, Bool.or_eq_true, Bool.not_eq_true'] at hVok
    rw [hs1, hs2, hs3] at hVok
    have hw1_k : (w1.take (B.eval (enc a).length)).count true = r a := by
      dsimp only [w1]; rw [List.take_left' hwk_len, hwk_cnt]
    have hw1_u : (w1.drop (B.eval (enc a).length)).take
        (pT₁.eval (encPair enc encUnary (a, r a + 1)).length) = u_succ := by
      dsimp only [w1]; rw [List.drop_left' hwk_len, List.take_left' hu_succ_len]
    have hw3_v : (w3.take (M_T2.eval (enc a).length)).take
        (pT₂.eval (encPair enc encUnary (a, r a)).length) = v_le := by
      dsimp only [w3]
      rw [List.take_left' (by simp only [List.length_append, List.length_replicate]; omega),
        List.take_left' hv_le_len]
    have hw3_u : (w3.drop (M_T2.eval (enc a).length)).take
        (pL₂.eval (encPair enc encUnary (a, r a)).length) = u_L := by
      dsimp only [w3]
      rw [List.drop_left' (by simp only [List.length_append, List.length_replicate]; omega),
        List.take_left' hu_L]
    simp only [hw1_k, hw1_u, hw3_v, hw3_u] at hVok
    rcases hVok with (hbad1 | hbad2) | hok3
    · exact absurd (hbad1.symm.trans hv_le_ok) Bool.false_ne_true
    · exact absurd ((hu_succ_all _ (by
        simp only [List.length_take, List.length_drop, hw2]; omega)).symm.trans hbad2)
        Bool.false_ne_true
    · exact hok3

/-- **Polynomial-hierarchy lifting from `AM` invariant threshold and `coAM` fixed-parameter
protocol**:
if `r : α → ℕ` is polynomially bounded by `B`, deciding `k ≤ r a` is in `AM`, and deciding
`(a, k) ∈ L` is in `coAM` (i.e., `Lᶜ ∈ AM`) with `a ∈ A ↔ (a, r a) ∈ L`, then
`A ∈ Σ₃ᵖ ∩ Π₃ᵖ` (and therefore `A ∈ PH`). -/
theorem mem_SigmaP_three_inter_PiP_three_of_AM_coAM {r : α → ℕ} {B : Polynomial ℕ}
    (hr : ∀ a, r a ≤ B.eval (enc a).length)
    (hThresh : {p : α × ℕ | p.2 ≤ r p.1} ∈ AM (encPair enc encUnary))
    {L : Set (α × ℕ)} (hL : Lᶜ ∈ AM (encPair enc encUnary))
    (hA : ∀ a, a ∈ A ↔ (a, r a) ∈ L) :
    A ∈ SigmaP 3 enc ∩ PiP 3 enc := by
  have hThresh_Pi2 : {p : α × ℕ | p.2 ≤ r p.1} ∈ PiP 2 (encPair enc encUnary) :=
    AM_subset_PiP_two hThresh
  have hL_Sigma2 : L ∈ SigmaP 2 (encPair enc encUnary) :=
    compl_mem_PiP_iff.mp (AM_subset_PiP_two hL)
  exact ⟨mem_SigmaP_three_of_bounded_invariant hr hThresh_Pi2 hL_Sigma2 hA,
    mem_PiP_three_of_bounded_invariant hr hThresh_Pi2 hL_Sigma2 hA⟩

/-- Corollary: under the hypotheses of `mem_SigmaP_three_inter_PiP_three_of_AM_coAM`, `A ∈ PH`. -/
theorem mem_PH_of_AM_coAM_invariant {r : α → ℕ} {B : Polynomial ℕ}
    (hr : ∀ a, r a ≤ B.eval (enc a).length)
    (hThresh : {p : α × ℕ | p.2 ≤ r p.1} ∈ AM (encPair enc encUnary))
    {L : Set (α × ℕ)} (hL : Lᶜ ∈ AM (encPair enc encUnary))
    (hA : ∀ a, a ∈ A ↔ (a, r a) ∈ L) :
    A ∈ PH enc :=
  SigmaP_subset_PH 3 (mem_SigmaP_three_inter_PiP_three_of_AM_coAM hr hThresh hL hA).1

end CslibFrontier.Complexity
