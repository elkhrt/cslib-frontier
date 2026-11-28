module

public import CslibFrontier.Computability.Circuit.Boolean.Normalized
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.DecisionTree.Parity
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sharp Håstad Lower Bound for Constant-Depth Parity Circuits

This module proves the sharp Håstad lower bound `exp(Ω_d(n ^ (1 / (d - 1))))` on the non-input
gate count of constant-depth unbounded-fan-in AND/OR circuits computing `n`-bit parity,
improving the generic `1 / (2 d)` exponent to the optimal `1 / (d - 1)` exponent by handling
depth-1 literal gates in Stage 1 with constant survival fraction `1 / 17` and applying the
narrow-DNF/CNF parity contradiction directly at the output gate after `d - 2` additional stages.

## Main results

* `CslibFrontier.Circuits.Boolean.Normalized.two_pow_sub_one_le_size_of_depth_two_parity`:
  exact depth-2 parity lower bound `2 ^ (n - 1) ≤ C.size` for `n ≥ 2`.
* `CslibFrontier.Circuits.Boolean.Normalized.hastad_parity_sharp`: finite sharp lower bound
  `2 ^ s ≤ C.size` whenever `17 * s * (16 * s + 1) ^ (d - 2) ≤ n` (`d ≥ 2`, `s ≥ 2`).
* `CslibFrontier.Circuits.Boolean.Normalized.hastad_parity_exp_lower`: exponential form
  `size_d(PARITY_ℓ) ≥ exp(c_d * ℓ ^ (1 / (d - 1)))` for every fixed depth `d ≥ 2`.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Normalized

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Finset
open scoped ENNReal

private theorem shallow_leaf {n s : ℕ} (hs : 2 ≤ s) (ρ : PartialAssignment (Fin n))
    (j : Fin (2 * n + 2)) :
    Shallow s ρ fun x => leafBasis x j := by
  simp_rw [leafBasis_apply]
  cases hl : Leaf.ofFin j with
  | const b =>
    have h0 : DecisionTree.complexity (fun _ : BitString n => b) ≤ 0 :=
      DecisionTree.complexity_le_iff.2 ⟨.leaf b, fun _ => rfl, by simp⟩
    exact lt_of_le_of_lt h0 (by omega)
  | pos i => exact shallow_proj hs ρ i
  | neg i => exact (shallow_proj hs ρ i).not

private theorem not_exists_narrow_dnf_parity_fill {n s : ℕ} {ρ : PartialAssignment (Fin n)}
    (hs : 1 ≤ s) (hfree : s ≤ #ρ.free) (b : Bool) (D : Logic.PL.DNF (Fin n))
    (hD : ∀ t ∈ D, t.length < s) :
    ¬ (∀ y, Logic.PL.DNF.eval y D = (parity n (ρ.fill y) != b)) := by
  intro heval
  have hfree_pos : 0 < #ρ.free := lt_of_lt_of_le hs hfree
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hfree_pos
  have hex : ∃ y₀ : BitString n, (parity n (ρ.fill y₀) != b) = true := by
    let z : BitString n := fun _ => false
    by_cases hz : (parity n (ρ.fill z) != b) = true
    · exact ⟨z, hz⟩
    · refine ⟨Function.update z i₀ (!z i₀), ?_⟩
      have hρi := PartialAssignment.mem_free.1 hi₀
      have hfill : ρ.fill (Function.update z i₀ (!z i₀)) =
          Function.update (ρ.fill z) i₀ (!(ρ.fill z i₀)) := by
        funext j
        rcases eq_or_ne j i₀ with rfl | hj
        · simp [PartialAssignment.fill, hρi]
        · simp [PartialAssignment.fill, hj]
      rw [hfill, parity, parityOn_update_not (mem_univ i₀)]
      cases h : parityOn univ (ρ.fill z) <;> cases b <;> simp_all [parity]
  obtain ⟨y₀, hy₀⟩ := hex
  have hDy₀ : Logic.PL.DNF.eval y₀ D = true := by rw [heval y₀, hy₀]
  obtain ⟨t, htD, hty₀⟩ := (Logic.PL.DNF.eval_eq_true_iff y₀ D).1 hDy₀
  let vars : Finset (Fin n) := (t.map Prod.fst).toFinset
  have hcard : #vars < #ρ.free :=
    (List.toFinset_card_le _).trans_lt (by simpa using (hD t htD).trans_le hfree)
  obtain ⟨i, hi_free, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hi_not_list : ∀ l ∈ t, l.1 ≠ i := by
    intro l hl heq
    exact hi_not (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, heq⟩))
  let y₁ : BitString n := Function.update y₀ i (!y₀ i)
  have hty₁ : Logic.PL.Term.eval y₁ t = true := by
    rw [Logic.PL.Term.eval_eq_true_iff] at hty₀ ⊢
    intro l hl
    have hne : l.1 ≠ i := hi_not_list l hl
    simpa [y₁, Function.update_of_ne hne] using hty₀ l hl
  have hDy₁ : Logic.PL.DNF.eval y₁ D = true :=
    (Logic.PL.DNF.eval_eq_true_iff y₁ D).2 ⟨t, htD, hty₁⟩
  have hρi := PartialAssignment.mem_free.1 hi_free
  have hfill1 : ρ.fill y₁ = Function.update (ρ.fill y₀) i (!(ρ.fill y₀ i)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [y₁, PartialAssignment.fill, hρi]
    · simp [y₁, PartialAssignment.fill, hj]
  have hpar1 : (parity n (ρ.fill y₁) != b) = false := by
    rw [hfill1, parity, parityOn_update_not (mem_univ i)]
    cases h : parityOn univ (ρ.fill y₀) <;> cases b <;> simp_all [parity]
  rw [heval y₁, hpar1] at hDy₁
  exact Bool.false_ne_true hDy₁

/-- Depth-2 parity lower bound: every depth-`≤ 2` normalized AND/OR circuit computing `parity n`
for `n ≥ 2` has at least `2 ^ (n - 1)` non-input gates. -/
public theorem two_pow_sub_one_le_size_of_depth_two_parity {n : ℕ} (hn : 2 ≤ n)
    {C : NormCircuit n} (hAO : IsAndOrCircuit C) (hd : C.depth ≤ 2)
    (hC : ComputesOn (fun _ => True) (parity n) C) :
    2 ^ (n - 1) ≤ C.size := by
  classical
  obtain ⟨C₁, hAO₁, hdep₁, hsz₁, hev₁⟩ := exists_pruned_depth_le C hAO hd
  have hcomp₁ : ∀ x, C₁.evalOn x = parity n x := fun x => (hev₁ x).trans (hC x trivial)
  cases hout : C₁.outputs 0 with
  | input j =>
    exfalso
    have hleaf : ∀ x, leafBasis x j = parity n x := fun x => by
      have := hcomp₁ x
      simpa [NormCircuit.evalOn_eq_trace, hout, Program.trace] using this
    have hex : ∃ i : Fin n, ∀ x, leafBasis (Function.update x i (!x i)) j = leafBasis x j := by
      simp_rw [leafBasis_apply]
      cases hl : Leaf.ofFin j with
      | const b => exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      | pos i₀ =>
        let i₁ : Fin n := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hne : i₀ ≠ i₁ := by
          intro h; have hv := congrArg Fin.val h; dsimp [i₁] at hv; split_ifs at hv <;> omega
        exact ⟨i₁, fun x => by simp [Function.update_of_ne hne]⟩
      | neg i₀ =>
        let i₁ : Fin n := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hne : i₀ ≠ i₁ := by
          intro h; have hv := congrArg Fin.val h; dsimp [i₁] at hv; split_ifs at hv <;> omega
        exact ⟨i₁, fun x => by simp [Function.update_of_ne hne]⟩
    obtain ⟨i, hi⟩ := hex
    let x₀ : BitString n := fun _ => false
    have h1 := hi x₀
    rw [hleaf, hleaf, parity, parityOn_update_not (mem_univ i)] at h1
    cases parityOn univ x₀ <;> simp at h1
  | gate k_out =>
    suffices hmain : ∀ (b : Bool) (C₂ : NormCircuit n) (k₀ : Fin C₂.size),
        IsAndOrCircuit C₂ → (∀ k, C₂.program.depths k ≤ 2) → C₂.outputs 0 = .gate k₀ →
        opIsOr (C₂.program.lines k₀).op = true →
        (∀ x, C₂.evalOn x = (parity n x != b)) →
        2 ^ (n - 1) ≤ C₂.size by
      have htop_ne := hAO₁ k_out
      cases hop : (C₁.program.lines k_out).op with
      | not => exact absurd hop htop_ne
      | or m =>
        exact (hmain false C₁ k_out hAO₁ hdep₁ hout (by simp [hop])
          (fun x => by simpa using hcomp₁ x)).trans hsz₁
      | and m =>
        have hdual_dep : ∀ k, C₁.dual.program.depths k ≤ 2 := by
          intro k
          have h1 : C₁.dual.program.depths k = C₁.program.depths k := by
            change ((C₁.program.mapOp dualHom).mapInputs (negLeafWire n)).depths k = _
            rw [program_depths_mapInputs, Program.depths_mapOp]
          rw [h1]; exact hdep₁ k
        have hdual_or : opIsOr (C₁.dual.program.lines k_out).op = true := by
          change opIsOr (((C₁.program.mapOp dualHom).mapInputs (negLeafWire n)).lines k_out).op =
            true
          rw [program_lines_mapInputs, Line.mapInputs_op, program_lines_mapOp, Line.mapOp_op, hop]
          rfl
        have hdual_out : C₁.dual.outputs 0 = .gate k_out := by
          change Wire.mapInputs (negLeafWire n) (C₁.outputs 0) = .gate k_out
          rw [hout]; rfl
        have hdual_ev : ∀ x, C₁.dual.evalOn x = (parity n x != true) := fun x => by
          rw [eval_dual C₁ hAO₁ x, hcomp₁ x]; cases parity n x <;> rfl
        have hres := hmain true C₁.dual k_out (C₁.dual_isAndOr hAO₁) hdual_dep
          hdual_out hdual_or hdual_ev
        exact hres.trans (by simpa [NormCircuit.dual_size] using hsz₁)
    intro b C₂ k₀ hAO₂ hdep₂ hout₂ hor₂ hev₂
    obtain ⟨m₀, hop₀⟩ := exists_eq_or_of_opIsOr hor₂
    have hflip : ∀ x i, (parity n (Function.update x i (!x i)) != b) = !(parity n x != b) := by
      intro x i
      rw [parity, parityOn_update_not (mem_univ i)]
      cases parityOn univ x <;> cases b <;> rfl
    have hwire_implies : ∀ a (x : BitString n),
        C₂.program.trace Unbounded.interpretation (leafBasis x) ((C₂.program.lines k₀).wires a) =
          true →
        (parity n x != b) = true := by
      intro a x ha
      rw [← hev₂ x, NormCircuit.evalOn_eq_trace, hout₂]
      rw [C₂.program.trace_gate, Unbounded.interpretation_of_op_eq_or hop₀]
      exact ⟨a, ha⟩
    have hleaf_false : ∀ (j : Fin (2 * n + 2)) (x : BitString n),
        (∀ y, leafBasis y j = true → (parity n y != b) = true) →
        leafBasis x j = false := by
      intro j x himp
      by_contra htrue
      have hx : leafBasis x j = true := Bool.eq_true_of_not_eq_false htrue
      have hpx : (parity n x != b) = true := himp x hx
      have hex : ∃ i : Fin n, leafBasis (Function.update x i (!x i)) j = true := by
        simp_rw [leafBasis_apply] at hx ⊢
        cases hl : Leaf.ofFin j with
        | const c =>
          refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [hl, Leaf.eval_const] at hx ⊢
          exact hx
        | pos i₀ =>
          let i₁ : Fin n := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hne : i₀ ≠ i₁ := by
            intro h; have hv := congrArg Fin.val h; dsimp [i₁] at hv; split_ifs at hv <;> omega
          exact ⟨i₁, by simpa [hl, Function.update_of_ne hne] using hx⟩
        | neg i₀ =>
          let i₁ : Fin n := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hne : i₀ ≠ i₁ := by
            intro h; have hv := congrArg Fin.val h; dsimp [i₁] at hv; split_ifs at hv <;> omega
          exact ⟨i₁, by simpa [hl, Function.update_of_ne hne] using hx⟩
      obtain ⟨i, hi⟩ := hex
      have hpx' := himp _ hi
      rw [hflip x i, hpx] at hpx'
      exact Bool.false_ne_true hpx'
    have hex_gate : ∀ x : BitString n, (parity n x != b) = true →
        ∃ k : Fin C₂.size,
          C₂.program.trace Unbounded.interpretation (leafBasis x) (.gate k) = true ∧
          ∀ y, C₂.program.trace Unbounded.interpretation (leafBasis y) (.gate k) = true →
            y = x := by
      intro x hx
      have htop : C₂.program.trace Unbounded.interpretation (leafBasis x) (.gate k₀) = true := by
        have := hev₂ x
        rw [hx] at this
        simpa [NormCircuit.evalOn_eq_trace, hout₂] using this
      rw [C₂.program.trace_gate, Unbounded.interpretation_of_op_eq_or hop₀] at htop
      obtain ⟨a, ha'⟩ := htop
      cases hwa : (C₂.program.lines k₀).wires a with
      | input j =>
        rw [hwa] at ha'
        have hf := hleaf_false j x fun y hy => hwire_implies a y (by simpa [hwa] using hy)
        simp only [Program.trace] at ha'
        exact absurd ha' (by simp [hf])
      | gate k =>
        rw [hwa] at ha'
        have hk_dep1 : C₂.program.depths k = 1 := by
          have h1 := C₂.program.wireDepths_lines_lt k₀ a
          rw [hwa, Program.wireDepths_gateWire] at h1
          have h2 := hdep₂ k₀
          have h3 := C₂.program.depths_pos k
          omega
        have hk_wires_input : ∀ c, ∃ j, (C₂.program.lines k).wires c = .input j := by
          intro c
          cases hwc : (C₂.program.lines k).wires c with
          | input j => exact ⟨j, rfl⟩
          | gate k' =>
            have h1 := C₂.program.wireDepths_lines_lt k c
            rw [hwc, Program.wireDepths_gateWire, hk_dep1] at h1
            have h2 := C₂.program.depths_pos k'
            omega
        by_cases hOrk : opIsOr (C₂.program.lines k).op = true
        · exfalso
          obtain ⟨r, hopk⟩ := exists_eq_or_of_opIsOr hOrk
          rw [C₂.program.trace_gate, Unbounded.interpretation_of_op_eq_or hopk] at ha'
          obtain ⟨c, hc⟩ := ha'
          obtain ⟨j, hj⟩ := hk_wires_input c
          have hj_true : leafBasis x j = true := by simpa [hj, Program.trace] using hc
          have hf := hleaf_false j x fun y hy => by
            refine hwire_implies a y ?_
            rw [hwa, C₂.program.trace_gate, Unbounded.interpretation_of_op_eq_or hopk]
            exact ⟨c, by simpa [hj, Program.trace] using hy⟩
          exact absurd hj_true (by simp [hf])
        · obtain ⟨r, hopk⟩ := exists_eq_and_of_opIsOr_eq_false (hAO₂ k) (Bool.eq_false_iff.2 hOrk)
          refine ⟨k, ha', fun y hy => ?_⟩
          funext i
          by_contra hne
          have hflip_sat : C₂.program.trace Unbounded.interpretation
              (leafBasis (Function.update x i (!x i))) (.gate k) = true := by
            rw [C₂.program.trace_gate, Unbounded.interpretation_of_op_eq_and hopk] at ha' hy ⊢
            intro c
            obtain ⟨j, hj⟩ := hk_wires_input c
            have hxj : leafBasis x j = true := by simpa [hj, Program.trace] using ha' c
            have hyj : leafBasis y j = true := by simpa [hj, Program.trace] using hy c
            have hfxj : leafBasis (Function.update x i (!x i)) j = true := by
              rw [leafBasis_apply] at hxj hyj ⊢
              cases hl : Leaf.ofFin j with
              | const d =>
                simp only [hl, Leaf.eval_const] at hxj ⊢
                exact hxj
              | pos i₀ =>
                simp only [hl, Leaf.eval_pos] at hxj hyj ⊢
                have hi0 : i₀ ≠ i := by
                  intro h; subst h; exact hne (hyj.trans hxj.symm)
                rwa [Function.update_of_ne hi0]
              | neg i₀ =>
                simp only [hl, Leaf.eval_neg] at hxj hyj ⊢
                have hi0 : i₀ ≠ i := by
                  intro h; subst h
                  have : y i₀ = x i₀ := by cases hy' : y i₀ <;> cases hx' : x i₀ <;> simp_all
                  exact hne this
                rwa [Function.update_of_ne hi0]
            simpa [hj, Program.trace] using hfxj
          have hbad := hwire_implies a (Function.update x i (!x i))
            (by simpa [hwa] using hflip_sat)
          rw [hflip x i, hx] at hbad
          exact Bool.false_ne_true hbad
    let S : Finset (BitString n) := Finset.univ.filter fun x => (parity n x != b) = true
    choose g hg_sat hg_uniq using fun x (hx : x ∈ S) => hex_gate x (Finset.mem_filter.1 hx).2
    have hcard_S : #S = 2 ^ (n - 1) := by
      cases b
      · have hS : S = Finset.univ.filter fun x => parity n x = true := by
          ext x; simp [S]
        rw [hS, card_filter_parity_eq_true (by omega)]
      · have hS : S = Finset.univ.filter fun x => parity n x = false := by
          ext x; simp [S]
        rw [hS]
        have hEq := card_filter_parityOn_eq (s := (Finset.univ : Finset (Fin n)))
          (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) false
        have hfilt : (Finset.univ.filter fun x : BitString n => parity n x = false) =
            (Finset.univ.filter fun x : BitString n => parityOn Finset.univ x = false) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hfilt, hEq, Fintype.card_fin]
    have hinj : ∀ x₁ (h₁ : x₁ ∈ S) x₂ (h₂ : x₂ ∈ S), g x₁ h₁ = g x₂ h₂ → x₁ = x₂ := by
      intro x₁ h₁ x₂ h₂ heq
      exact hg_uniq x₂ h₂ x₁ (heq ▸ hg_sat x₁ h₁)
    have hle := Finset.card_le_card_of_injOn (fun x => if h : x ∈ S then g x h else k₀)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ h₁ x₂ h₂ heq => by
        simp only [Finset.mem_coe] at h₁ h₂
        dsimp only at heq
        split_ifs at heq <;> first | exact hinj x₁ h₁ x₂ h₂ heq | contradiction)
    simpa [hcard_S] using hle

/-- One stage of random restrictions on a normalized AND/OR program: depth-1 gates use the
constant `1 / 17` fraction (`k = 1`). -/
private theorem stage1_normalized_switching {n g s ℓ₁ : ℕ}
    {p : Program Unbounded.signature (2 * n + 2) g}
    (hAO : ∀ k, (p.lines k).op ≠ .not) (_hs : 2 ≤ s)
    (hsℓ₁ : s ≤ ℓ₁) (hℓ₁ : 17 * ℓ₁ ≤ n) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ₁ |
        ∃ k, p.depths k ≤ 1 ∧
          ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} ≤
      #{k | p.depths k ≤ 1} * #(PartialAssignment.withFree (Fin n) ℓ₁) := by
  classical
  have hfree_emp : #(PartialAssignment.empty : PartialAssignment (Fin n)).free = n := by simp
  have hext_emp : (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ =
      PartialAssignment.withFree (Fin n) ℓ₁ := by
    ext ρ
    simp [PartialAssignment.mem_extensions]
  rw [← hext_emp]
  set T : Finset (Fin g) := {k | p.depths k ≤ 1}
  have hsub : {ρ ∈ (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ |
      ∃ k, p.depths k ≤ 1 ∧
        ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} ⊆
      T.biUnion fun k => {ρ ∈ (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ |
        ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} := by
    intro ρ hρ
    obtain ⟨hext, k, hk, hdeep⟩ := mem_filter.1 hρ
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩, mem_filter.2 ⟨hext, hdeep⟩⟩
  calc 2 ^ s * #{ρ ∈ (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ |
        ∃ k, p.depths k ≤ 1 ∧
          ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k}
      ≤ 2 ^ s * ∑ k ∈ T,
          #{ρ ∈ (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ |
            ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ k ∈ T, 2 ^ s *
          #{ρ ∈ (PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁ |
            ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} :=
        mul_sum _ _ _
    _ ≤ ∑ _k ∈ T, #((PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁) := by
        refine sum_le_sum fun k hk => ?_
        have hk1 : p.depths k ≤ 1 := (mem_filter.1 hk).2
        have hgate : (fun x => p.eval Unbounded.interpretation (leafBasis x) k) =
            fun x => Unbounded.interpretation (p.lines k).op fun a =>
              p.trace Unbounded.interpretation (leafBasis x) ((p.lines k).wires a) :=
          funext fun x => (p.lines_eval Unbounded.interpretation (leafBasis x) k).symm
        rw [hgate]
        refine Unbounded.two_pow_mul_card_filter_not_shallow_le_of_ne_not (k := 1) (hAO k)
          (fun a => ?_) hsℓ₁ (by simpa [hfree_emp] using hℓ₁)
        cases hw : (p.lines k).wires a with
        | input j => exact shallow_leaf (by omega) PartialAssignment.empty j
        | gate k' =>
          have h1 := p.wireDepths_lines_lt k a
          rw [hw, Program.wireDepths_gateWire] at h1
          have h2 := p.depths_pos k'
          omega
    _ = #T * #((PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ₁) := by
        rw [sum_const, smul_eq_mul]

/-- Multi-stage switching on a normalized AND/OR program for `j + 1` stages:
stage 1 uses fraction `1 / 17`, stages `2 .. j + 1` use fraction `1 / (16 * s + 1)`. -/
private theorem multistage_normalized_switching {n g s : ℕ}
    {p : Program Unbounded.signature (2 * n + 2) g}
    (hAO : ∀ k, (p.lines k).op ≠ .not) (hs : 2 ≤ s) {r : ℕ}
    (hn : 17 * s * (16 * s + 1) ^ r ≤ n) (j : ℕ) (hj : j ≤ r) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ((n / 17) / (16 * s + 1) ^ j) |
        ∃ k, p.depths k ≤ j + 1 ∧
          ¬ Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k} ≤
      #{k | p.depths k ≤ j + 1} *
        #(PartialAssignment.withFree (Fin n) ((n / 17) / (16 * s + 1) ^ j)) := by
  classical
  induction j with
  | zero =>
    have hsℓ₁ : s ≤ n / 17 := by
      have h1 : 17 * s ≤ n := by
        have hpow : 1 ≤ (16 * s + 1) ^ r := Nat.one_le_pow _ _ (by omega)
        calc 17 * s = 17 * s * 1 := (mul_one _).symm
          _ ≤ 17 * s * (16 * s + 1) ^ r := Nat.mul_le_mul_left _ hpow
          _ ≤ n := hn
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    simpa using stage1_normalized_switching hAO hs hsℓ₁ (Nat.mul_div_le n 17)
  | succ j ih =>
    set n₁ := n / 17
    have hn₁ : s * (16 * s + 1) ^ r ≤ n₁ :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    set ℓ := n₁ / (16 * s + 1) ^ j
    set ℓ' := n₁ / (16 * s + 1) ^ (j + 1)
    have hsℓ' : s ≤ ℓ' := Nat.le_div_pow_of_mul_pow_le (by omega) hj hn₁
    have hℓ : (16 * s + 1) * ℓ' ≤ ℓ := Nat.mul_div_pow_succ_le n₁ _ j
    have hℓ_le : ℓ ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hG : #{k | p.depths k ≤ j + 1} + #{k | p.depths k = j + 2} ≤
        #{k | p.depths k ≤ j + 2} := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h₁ h₂ => by omega)]
      exact card_le_card fun k hk => by
        simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢; omega
    refine PartialAssignment.mul_card_filter_withFree_le
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hℓ) hℓ_le (ih (by omega))
      (fun ρ hρ hb => ?_) hG
    have hgood : ∀ k, p.depths k ≤ j + 1 →
        Shallow s ρ fun x => p.eval Unbounded.interpretation (leafBasis x) k :=
      fun k hk => by_contra fun h => hb ⟨k, hk, h⟩
    set T : Finset (Fin g) := {k | p.depths k = j + 2}
    have hsub : {ρ' ∈ ρ.extensions ℓ' |
        ∃ k, p.depths k ≤ j + 2 ∧
          ¬ Shallow s ρ' fun x => p.eval Unbounded.interpretation (leafBasis x) k} ⊆
        T.biUnion fun k => {ρ' ∈ ρ.extensions ℓ' |
          ¬ Shallow s ρ' fun x => p.eval Unbounded.interpretation (leafBasis x) k} := by
      intro ρ' hρ'
      obtain ⟨hext, k, hk, hdeep⟩ := mem_filter.1 hρ'
      refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ k, ?_⟩, mem_filter.2 ⟨hext, hdeep⟩⟩
      by_contra hk'
      exact hdeep ((hgood k (by omega)).mono (PartialAssignment.mem_extensions.1 hext).1)
    calc 2 ^ s * #{ρ' ∈ ρ.extensions ℓ' |
          ∃ k, p.depths k ≤ j + 2 ∧
            ¬ Shallow s ρ' fun x => p.eval Unbounded.interpretation (leafBasis x) k}
        ≤ 2 ^ s * ∑ k ∈ T, #{ρ' ∈ ρ.extensions ℓ' |
            ¬ Shallow s ρ' fun x => p.eval Unbounded.interpretation (leafBasis x) k} :=
          Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ k ∈ T, 2 ^ s * #{ρ' ∈ ρ.extensions ℓ' |
            ¬ Shallow s ρ' fun x => p.eval Unbounded.interpretation (leafBasis x) k} :=
          mul_sum _ _ _
      _ ≤ ∑ _k ∈ T, #(ρ.extensions ℓ') := sum_le_sum fun k hk => by
          have hgate : (fun x => p.eval Unbounded.interpretation (leafBasis x) k) = fun x =>
              Unbounded.interpretation (p.lines k).op fun a =>
                p.trace Unbounded.interpretation (leafBasis x) ((p.lines k).wires a) :=
            funext fun x => (p.lines_eval Unbounded.interpretation (leafBasis x) k).symm
          rw [hgate]
          refine Unbounded.two_pow_mul_card_filter_not_shallow_le (fun a => ?_) hsℓ'
            ((PartialAssignment.mem_withFree.1 hρ).symm ▸ hℓ)
          cases hw : (p.lines k).wires a with
          | input u => exact shallow_leaf hs ρ u
          | gate k' =>
            have h1 := p.wireDepths_lines_lt k a
            rw [hw, Program.wireDepths_gateWire] at h1
            have hk_eq := (mem_filter.1 hk).2
            exact hgood k' (by omega)
      _ = #T * #(ρ.extensions ℓ') := by rw [sum_const, smul_eq_mul]

/-- **Sharp Håstad Parity Lower Bound**: for every depth `d ≥ 2` and every `s ≥ 2` with
`17 * s * (16 * s + 1) ^ (d - 2) ≤ n` (in particular whenever `(17 * s) ^ (d - 1) ≤ n`),
every normalized AND/OR circuit of depth at most `d` computing `parity n` has at least `2 ^ s`
non-input gates. -/
public theorem hastad_parity_sharp {n d s : ℕ} (hd2 : 2 ≤ d) (hs : 2 ≤ s)
    (hn : 17 * s * (16 * s + 1) ^ (d - 2) ≤ n)
    {C : NormCircuit n} (hAO : IsAndOrCircuit C) (hd : C.depth ≤ d)
    (hC : ComputesOn (fun _ => True) (parity n) C) :
    2 ^ s ≤ C.size := by
  classical
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · have hn2 : 2 ≤ n := by
      have : 17 * 2 ≤ 17 * s * (16 * s + 1) ^ (2 - 2) := by simp; omega
      omega
    have h2 := two_pow_sub_one_le_size_of_depth_two_parity hn2 hAO hd hC
    have hs_le : s ≤ n - 1 := by simp at hn; omega
    exact (Nat.pow_le_pow_right (by omega) hs_le).trans h2
  · obtain ⟨C₁, hAO₁, hdep₁, hsz₁, hev₁⟩ := exists_pruned_depth_le C hAO hd
    have hcomp₁ : ∀ x, C₁.evalOn x = parity n x := fun x => (hev₁ x).trans (hC x trivial)
    suffices 2 ^ s ≤ C₁.size from this.trans hsz₁
    by_contra! hS
    set r := d - 2
    have hr1 : 1 ≤ r := by omega
    set ℓ := (n / 17) / (16 * s + 1) ^ r
    have hn₁ : s * (16 * s + 1) ^ r ≤ n / 17 :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have hsℓ : s ≤ ℓ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn₁
    have hsw := multistage_normalized_switching hAO₁ hs hn r le_rfl
    have hW : 0 < #(PartialAssignment.withFree (Fin n) ℓ) := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      have hℓn : ℓ ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      exact Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
    have hlt : #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
        ∃ k, C₁.program.depths k ≤ r + 1 ∧
          ¬ Shallow s ρ fun x => C₁.program.eval Unbounded.interpretation (leafBasis x) k} <
        #(PartialAssignment.withFree (Fin n) ℓ) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) (hsw.trans_lt
        (Nat.mul_lt_mul_of_pos_right ((card_filter_le _ _).trans_lt (by simpa using hS)) hW))
    obtain ⟨ρ, hρ, hgood_raw⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hr_eq : d - 1 = r + 1 := by dsimp [r]; omega
    have hgood : ∀ k, C₁.program.depths k ≤ d - 1 →
        Shallow s ρ fun x => C₁.program.eval Unbounded.interpretation (leafBasis x) k := by
      intro k hk
      by_contra hdeep
      exact hgood_raw (mem_filter.2 ⟨hρ, k, hr_eq ▸ hk, hdeep⟩)
    have hfree_eq : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
    cases hout : C₁.outputs 0 with
    | input j =>
      have hout_sh : Shallow s ρ (parity n) := by
        have hfun : (fun x => leafBasis x j) = parity n := funext fun x => by
          have := hcomp₁ x
          simpa [NormCircuit.evalOn_eq_trace, hout, Program.trace] using this
        rw [← hfun]
        exact shallow_leaf hs ρ j
      exact not_shallow_parity (hfree_eq.symm ▸ hsℓ) hout_sh
    | gate k_out =>
      have hargs : ∀ a, Shallow s ρ fun x =>
          C₁.program.trace Unbounded.interpretation (leafBasis x)
            ((C₁.program.lines k_out).wires a) := by
        intro a
        cases hw : (C₁.program.lines k_out).wires a with
        | input j => exact shallow_leaf hs ρ j
        | gate k' =>
          have h1 := C₁.program.wireDepths_lines_lt k_out a
          rw [hw, Program.wireDepths_gateWire] at h1
          have h2 := hdep₁ k_out
          exact hgood k' (by omega)
      obtain ⟨D, b, hD, hevalD⟩ := Unbounded.exists_dnf_of_shallow (hAO₁ k_out) hargs
      refine not_exists_narrow_dnf_parity_fill (by omega) (hfree_eq.symm ▸ hsℓ) b D
        (fun t ht => (hD t ht).1) fun y => ?_
      rw [hevalD y]
      congr 1
      have h1 := hcomp₁ (ρ.fill y)
      rw [NormCircuit.evalOn_eq_trace, hout, C₁.program.trace_gate] at h1
      exact h1

/-- Real-valued asymptotic form of Håstad's sharp parity lower bound:
for every fixed depth `d ≥ 2`, there exist `c_d > 0` and `ℓ₀(d)` such that for every `ℓ ≥ ℓ₀(d)`,
`size_d(PARITY_ℓ) ≥ exp(c_d * ℓ ^ (1 / (d - 1)))`. -/
public theorem hastad_parity_exp_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      ENNReal.ofReal (Real.exp (c * (ℓ : ℝ) ^ (1 / ((d : ℝ) - 1)))) ≤
        (totalCircuitSize d (parity ℓ)).toENNReal := by
  refine ⟨Real.log 2 / 34, by positivity, (34 : ℕ) ^ (d - 1), fun ℓ hℓ => ?_⟩
  rw [ofReal_le_circuitSize_iff]
  intro C hAO hCd hcomp
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.2 hd
    linarith
  have hℓ_pos : (0 : ℝ) < ℓ := by
    have : (1 : ℕ) ≤ 34 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) (this.trans hℓ))
  set x : ℝ := (ℓ : ℝ) ^ (1 / ((d : ℝ) - 1))
  have hx_ge : 34 ≤ x := by
    have hpow : (34 : ℝ) ^ (d - 1) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h1 : (34 : ℝ) = ((34 : ℝ) ^ ((d : ℝ) - 1)) ^ (1 / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
    rw [h1]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp]
    rwa [Real.rpow_natCast]
  let s : ℕ := Nat.floor (x / 17)
  have hs_ge2 : 2 ≤ s := Nat.le_floor (by linarith)
  have hs_real_le : (s : ℝ) ≤ x / 17 := Nat.floor_le (by linarith)
  have hs_real_ge : x / 34 ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x / 17)
    have hs_ge2r : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
    linarith
  have hbound : 17 * s * (16 * s + 1) ^ (d - 2) ≤ ℓ := by
    have hstep1 : 17 * s * (16 * s + 1) ^ (d - 2) ≤ (17 * s) ^ (d - 1) := by
      have h16 : 16 * s + 1 ≤ 17 * s := by omega
      calc 17 * s * (16 * s + 1) ^ (d - 2)
          ≤ 17 * s * (17 * s) ^ (d - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16 _)
        _ = (17 * s) ^ (d - 2 + 1) := by rw [pow_succ']
        _ = (17 * s) ^ (d - 1) := by congr 1; omega
    have hstep2 : ((17 * s : ℕ) : ℝ) ^ (d - 1) ≤ (ℓ : ℝ) := by
      have h17s : ((17 * s : ℕ) : ℝ) ≤ x := by push_cast; linarith
      calc ((17 * s : ℕ) : ℝ) ^ (d - 1)
          ≤ x ^ (d - 1) := pow_le_pow_left₀ (by positivity) h17s _
        _ = x ^ ((d : ℝ) - 1) := by
            rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]; simp
        _ = (ℓ : ℝ) := by
            dsimp only [x]
            rw [← Real.rpow_mul hℓ_pos.le, one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
    have hstep2' : (17 * s) ^ (d - 1) ≤ ℓ := by exact_mod_cast hstep2
    exact hstep1.trans hstep2'
  have h2s : 2 ^ s ≤ C.size := hastad_parity_sharp hd hs_ge2 hbound hAO hCd hcomp
  have hexp : Real.exp (Real.log 2 / 34 * x) ≤ (2 ^ s : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.2 ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  exact hexp.trans (by exact_mod_cast h2s)

end CslibFrontier.Circuits.Boolean.Normalized
