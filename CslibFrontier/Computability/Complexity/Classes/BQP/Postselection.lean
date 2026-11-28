module

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.OfFnGetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and Postselected Quantum Complexity Classes

This module defines the polynomial-time uniform quantum circuit complexity classes `EQP`,
`PostBQP`, and `PostEQP` on `Cslib.Quantum.UniformCircuitFamily`, establishes the standard
inclusion lattice (`P ⊆ EQP ⊆ PostEQP ⊆ PostBQP`, `EQP ⊆ BQP ⊆ PostBQP`, `P ⊆ RP`), and proves
the containment `NP ∩ coNP ⊆ PostEQP` via reversible circuit simulation over a uniform witness
superposition.

## Main definitions

* `CslibFrontier.Computability.Complexity.EQP`: exact quantum polynomial time.
* `CslibFrontier.Computability.Complexity.PostBQP`: postselected bounded-error quantum polynomial
  time.
* `CslibFrontier.Computability.Complexity.PostEQP`: postselected exact quantum polynomial time.

## Main results

* `CslibFrontier.Computability.Complexity.P_subset_EQP`
* `CslibFrontier.Computability.Complexity.EQP_subset_BQP`
* `CslibFrontier.Computability.Complexity.EQP_subset_PostEQP`
* `CslibFrontier.Computability.Complexity.BQP_subset_PostBQP`
* `CslibFrontier.Computability.Complexity.PostEQP_subset_PostBQP`
* `CslibFrontier.Computability.Complexity.P_subset_RP`
* `CslibFrontier.Computability.Complexity.NP_inter_coNP_subset_PostEQP`
-/

public section

namespace CslibFrontier.Computability.Complexity

open Finset Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity
open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

variable {α : Type}

/-! ### Exact and postselected quantum complexity classes -/

/-- Exact quantum polynomial time (`EQP`) with respect to encoding `enc`: problems decided with
probability `1` on members and `0` on non-members by a polynomial-time uniform family of quantum
circuits over Hadamard, NOT, CNOT, and Toffoli gates (`Cslib.Quantum.UniformCircuitFamily`). -/
@[expose] def EQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ A → F.acceptProb (enc a) = 1) ∧ (a ∉ A → F.acceptProb (enc a) = 0)}

/-- Postselected bounded-error quantum polynomial time (`PostBQP`) with respect to encoding `enc`:
qubit `1` reads `1` with positive probability on every instance, and conditioned on that, qubit `0`
reads `1` with probability at least `2 / 3` on members and at most `1 / 3` on non-members. -/
@[expose] def PostBQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, ∀ a,
    0 < F.onesProb [1] (enc a) ∧
    (a ∈ A → 2 / 3 ≤ F.postselectedAcceptProb (enc a)) ∧
    (a ∉ A → F.postselectedAcceptProb (enc a) ≤ 1 / 3)}

/-- Postselected exact quantum polynomial time (`PostEQP`) with respect to encoding `enc`: qubit `1`
reads `1` with positive probability on every instance, and conditioned on that, qubit `0` reads `1`
with probability `1` on members and `0` on non-members. -/
@[expose] def PostEQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, ∀ a,
    0 < F.onesProb [1] (enc a) ∧
    (a ∈ A → F.postselectedAcceptProb (enc a) = 1) ∧
    (a ∉ A → F.postselectedAcceptProb (enc a) = 0)}

/-! ### Trivial postselection gadget and inclusions -/

/-- Lift a uniform quantum circuit family `F` to one that sets qubit `1` to `1` with probability
`1` while preserving the acceptance probability on qubit `0`. -/
private def withAlwaysPostselect (F : UniformCircuitFamily) : UniformCircuitFamily where
  width n := F.width n + 2
  gates n := F.gates n ++ [(false, F.width n + 1, [])] ++ swapWireCodes 1 (F.width n + 1)
  computableInPolyTime_width := by
    have := F.computableInPolyTime_width
    fun_prop
  computableInPolyTime_gates := by
    have hw := F.computableInPolyTime_width
    have hg := F.computableInPolyTime_gates
    simp only [swapWireCodes]
    fun_prop
  le_width n := by have := F.le_width n; omega
  width_pos n := by omega
  wellFormed n g hg := by
    have hw0 := F.width_pos n
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · simpa using (F.wellFormed n g hg).shift (o := 0) (N := F.width n + 2) (by omega)
      · rw [List.mem_singleton.mp hg]
        simp [WellFormed]
    · exact (isClassical_swapWireCodes (left := 1) (right := F.width n + 1)
        (width := F.width n + 2) (by omega) (by omega) (by omega) g hg).2

/-- The classical postselection tail `NOT (w + 1); swap 1 (w + 1)` is classical on `w + 2`
qubits. -/
private theorem isClassical_postTail {w : ℕ} (hw : 0 < w) :
    IsClassical (w + 2) ([(false, w + 1, [])] ++ swapWireCodes 1 (w + 1)) := by
  refine IsClassical.append.mpr ⟨?_, isClassical_swapWireCodes (by omega) (by omega) (by omega)⟩
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact ⟨rfl, by simp [WellFormed]⟩

/-- Every basis string `y` with bit `w + 1` equal to `false` has bit `1` set to `true` and bit `0`
unchanged after the postselection tail. -/
private theorem readBit_postTail {w : ℕ} (hw : 0 < w) (y : Fin (w + 2) → Bool)
    (hy : y ⟨w + 1, by omega⟩ = false) :
    readBit (classicalRun ([(false, w + 1, [])] ++ swapWireCodes 1 (w + 1)) y) 1 = true ∧
    readBit (classicalRun ([(false, w + 1, [])] ++ swapWireCodes 1 (w + 1)) y) 0 =
      y ⟨0, by omega⟩ := by
  rw [classicalRun_append, classicalRun_cons, classicalRun_nil]
  constructor
  · rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),
      readBit_classicalStep]
    simp [readBit_of_lt, hy]
  · rw [readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega),
      readBit_classicalStep, readBit_of_lt _ (by omega)]
    simp

/-- `withAlwaysPostselect F` has `onesProb [1] = 1` and `onesProb [0, 1] = F.acceptProb`. -/
private theorem onesProb_withAlwaysPostselect (F : UniformCircuitFamily) (x : List Bool) :
    (withAlwaysPostselect F).onesProb [1] x = 1 ∧
    (withAlwaysPostselect F).onesProb [0, 1] x = F.acceptProb x := by
  set n := x.length
  set w := F.width n
  have hw0 : 0 < w := F.width_pos n
  have hnw : n ≤ w := F.le_width n
  set N := w + 2
  set tail := [(false, w + 1, [])] ++ swapWireCodes 1 (w + 1)
  have htail : IsClassical N tail := isClassical_postTail hw0
  have hblock : 0 + w ≤ N := by omega
  have hshift : Circuit.ofCodes N (F.gates n) =
      (Circuit.ofCodes w (F.gates n)).mapWires (blockEmb 0 hblock) := by
    have h := Circuit.ofCodes_map_shift (o := 0) hblock (F.wellFormed n)
    have hmap : (F.gates n).map (shift 0) = F.gates n := by
      rw [show shift 0 = id from funext GateCode.shift_zero, List.map_id]
    rwa [hmap] at h
  set X : Fin N → Bool := inputState N x
  have hX_comp : X ∘ blockEmb 0 hblock = inputState w x := by
    funext i
    simp [X, inputState, blockEmb]
  have hX_last : X ⟨w + 1, by omega⟩ = false := by
    simp only [X, inputState]
    exact List.getD_eq_default x false (by omega)
  set ψ : Qubits N := Circuit.eval (Circuit.ofCodes N (F.gates n)) (ket X)
  have hamp (y : Fin N → Bool) :
      ψ.ofLp y = if AgreeOff (blockEmb 0 hblock) y X then
        (Circuit.run (Circuit.ofCodes w (F.gates n)) (inputState w x)).ofLp
          (y ∘ blockEmb 0 hblock) else 0 := by
    simp only [ψ, hshift, Circuit.eval_ket_apply, Circuit.matrix_mapWires, hX_comp, Circuit.run]
  have hrun (S : List ℕ) : (withAlwaysPostselect F).onesProb S x =
      ∑ y : Fin N → Bool, if classicalRun tail y ∈ onesAt N S then ‖ψ.ofLp y‖ ^ 2 else 0 := by
    rw [UniformCircuitFamily.onesProb, Quantum.onesProb, Circuit.run]
    change measureProb (Circuit.eval (Circuit.ofCodes N
      ((F.gates n ++ [(false, w + 1, [])]) ++ swapWireCodes 1 (w + 1))) (ket X)) (onesAt N S) = _
    rw [List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.measureProb_eval_ofCodes htail]
  have hnorm_ψ : ‖ψ‖ = 1 := by rw [Circuit.norm_eval, norm_ket]
  constructor
  · rw [hrun [1]]
    have hsum_eq : (∑ y : Fin N → Bool,
        if classicalRun tail y ∈ onesAt N [1] then ‖ψ.ofLp y‖ ^ 2 else 0) =
        ∑ y : Fin N → Bool, ‖ψ.ofLp y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hA : AgreeOff (blockEmb 0 hblock) y X
      · have hy_last : y ⟨w + 1, by omega⟩ = false := by
          have := hA ⟨w + 1, by omega⟩ (fun i hi => by
            have hv := congrArg Fin.val hi
            have hiw := i.2
            rw [blockEmb_apply_val] at hv
            dsimp only at hv
            omega)
          rwa [hX_last] at this
        have h1 := (readBit_postTail hw0 y hy_last).1
        have hmem : classicalRun tail y ∈ onesAt N [1] := by
          simp only [onesAt, mem_filter, mem_univ, true_and, List.mem_singleton, forall_eq]
          refine ⟨by omega, ?_⟩
          rwa [← readBit_of_lt (classicalRun tail y) (by omega : 1 < N)]
        simp [hmem]
      · simp [hamp y, hA]
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, hnorm_ψ, one_pow]
  · rw [hrun [0, 1]]
    have hterm (y : Fin N → Bool) :
        (if classicalRun tail y ∈ onesAt N [0, 1] then ‖ψ.ofLp y‖ ^ 2 else 0) =
        if AgreeOff (blockEmb 0 hblock) y X then
          (if y ∘ blockEmb 0 hblock ∈ accepting w then
            ‖(Circuit.run (Circuit.ofCodes w (F.gates n)) (inputState w x)).ofLp
              (y ∘ blockEmb 0 hblock)‖ ^ 2 else 0)
        else 0 := by
      by_cases hA : AgreeOff (blockEmb 0 hblock) y X
      · have hy_last : y ⟨w + 1, by omega⟩ = false := by
          have := hA ⟨w + 1, by omega⟩ (fun i hi => by
            have hv := congrArg Fin.val hi
            have hiw := i.2
            rw [blockEmb_apply_val] at hv
            dsimp only at hv
            omega)
          rwa [hX_last] at this
        obtain ⟨h1, h0⟩ := readBit_postTail hw0 y hy_last
        have hiff : classicalRun tail y ∈ onesAt N [0, 1] ↔
            y ∘ blockEmb 0 hblock ∈ accepting w := by
          simp only [onesAt, accepting, mem_filter, mem_univ, true_and, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          constructor
          · rintro ⟨⟨_, hy0⟩, _⟩
            refine ⟨hw0, ?_⟩
            rw [Function.comp_apply]
            have h0' : y ⟨0, by omega⟩ = true := by
              rw [← h0, readBit_of_lt (classicalRun tail y) (by omega)]; exact hy0
            simpa [blockEmb] using h0'
          · rintro ⟨_, hy0⟩
            refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
            · rw [← readBit_of_lt (classicalRun tail y) (by omega : 0 < N), h0]
              simpa [blockEmb] using hy0
            · rwa [← readBit_of_lt (classicalRun tail y) (by omega : 1 < N)]
        rw [hamp y, ite_eq_left_of_eq_true _ _ (eq_true hA),
          ite_eq_left_of_eq_true _ _ (eq_true hA), if_congr hiff rfl rfl]
      · simp [hamp y, hA]
    simp only [hterm]
    rw [sum_agreeOff_comp (blockEmb 0 hblock) X fun z => if z ∈ accepting w then
      ‖(Circuit.run (Circuit.ofCodes w (F.gates n)) (inputState w x)).ofLp z‖ ^ 2 else 0]
    rw [UniformCircuitFamily.acceptProb, Quantum.acceptProb, measureProb, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `PostEQP ⊆ PostBQP` . -/
theorem PostEQP_subset_PostBQP (enc : α ↪ List Bool) : PostEQP enc ⊆ PostBQP enc := by
  rintro A ⟨F, hF⟩
  refine ⟨F, fun a => ⟨(hF a).1, fun ha => ?_, fun ha => ?_⟩⟩
  · rw [(hF a).2.1 ha]; norm_num
  · rw [(hF a).2.2 ha]; norm_num

/-- `EQP ⊆ BQP` . -/
theorem EQP_subset_BQP (enc : α ↪ List Bool) : EQP enc ⊆ BQP enc := by
  rintro A ⟨F, hF⟩
  refine ⟨F, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · rw [(hF a).1 ha]; norm_num
  · rw [(hF a).2 ha]; norm_num

/-- `EQP ⊆ PostEQP` . -/
theorem EQP_subset_PostEQP (enc : α ↪ List Bool) : EQP enc ⊆ PostEQP enc := by
  rintro A ⟨F, hF⟩
  refine ⟨withAlwaysPostselect F, fun a => ?_⟩
  obtain ⟨h1, h01⟩ := onesProb_withAlwaysPostselect F (enc a)
  refine ⟨by linarith, fun ha => ?_, fun ha => ?_⟩
  · rw [UniformCircuitFamily.postselectedAcceptProb, h1, h01, div_one, (hF a).1 ha]
  · rw [UniformCircuitFamily.postselectedAcceptProb, h1, h01, div_one, (hF a).2 ha]

/-- `BQP ⊆ PostBQP` . -/
theorem BQP_subset_PostBQP (enc : α ↪ List Bool) : BQP enc ⊆ PostBQP enc := by
  rintro A ⟨F, hF⟩
  refine ⟨withAlwaysPostselect F, fun a => ?_⟩
  obtain ⟨h1, h01⟩ := onesProb_withAlwaysPostselect F (enc a)
  refine ⟨by linarith, fun ha => ?_, fun ha => ?_⟩
  · rw [UniformCircuitFamily.postselectedAcceptProb, h1, h01, div_one]
    exact (hF a).1 ha
  · rw [UniformCircuitFamily.postselectedAcceptProb, h1, h01, div_one]
    exact (hF a).2 ha

/-- `P ⊆ EQP` . -/
theorem P_subset_EQP (enc : α ↪ List Bool) : P enc ⊆ EQP enc := by
  rintro A ⟨f, hf, hA⟩
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily hf
  refine ⟨F, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · rw [hF, (hA a).mp ha]; simp
  · rw [hF, show f a = false by simpa [hA a] using ha]; simp

/-- `P ⊆ PostEQP` . -/
theorem P_subset_PostEQP (enc : α ↪ List Bool) : P enc ⊆ PostEQP enc :=
  (P_subset_EQP enc).trans (EQP_subset_PostEQP enc)

/-- `P ⊆ RP` : a deterministic polynomial-time decider ignores zero random coins. -/
theorem P_subset_RP (enc : α ↪ List Bool) : P enc ⊆ RP enc := by
  rintro A ⟨f, hf, hA⟩
  refine ⟨0, fun aw => f aw.1, hf.comp (ComputableInPolyTime.fst enc encBits), fun a => ?_⟩
  simp only [PromiseProblem.ofSet, Polynomial.eval_zero, pow_zero]
  constructor
  · intro ha
    have hcount : acceptCount (fun aw : α × List Bool => f aw.1) a 0 = 1 := by
      simp [acceptCount, (hA a).mp ha]
    omega
  · intro ha r
    simpa [hA a] using ha

/-! ### Classical circuit building blocks for `NP ∩ coNP ⊆ PostEQP` -/

/-- Classical gate codes writing `frame x ++ u` on qubits `o .. o + 2n + p`, reading `x` from
qubits `0 .. n - 1` and `u` from qubits `wOff .. wOff + p - 1`. -/
private def frameCodesAt (n p wOff o : ℕ) : List GateCode :=
  (List.range n).flatMap (fun i => [(false, o + 2 * i, []), (false, o + 2 * i + 1, [i])]) ++
    (List.range p).map fun j => (false, o + 2 * n + 1 + j, [wOff + j])

private theorem mem_frameCodesAt {n p wOff o : ℕ} {g : GateCode} :
    g ∈ frameCodesAt n p wOff o ↔
      (∃ i < n, g = (false, o + 2 * i, []) ∨ g = (false, o + 2 * i + 1, [i])) ∨
      ∃ j < p, g = (false, o + 2 * n + 1 + j, [wOff + j]) := by
  simp only [frameCodesAt, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, @eq_comm GateCode _ g]

private theorem nodup_frameCodesAt (n p wOff o : ℕ) :
    ((frameCodesAt n p wOff o).map fun g => g.2.1).Nodup := by
  rw [frameCodesAt, List.map_append, List.map_flatMap, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_def]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
    simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact List.nodup_range.map fun i j h => by simpa using h
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map]
    rintro _ ⟨i, hi, rfl | rfl⟩ _ ⟨j, hj, h⟩ <;> omega

private theorem isClassical_frameCodesAt {n p wOff o M : ℕ}
    (h : o + 2 * n + 1 + p ≤ M) (_hn : n ≤ o) (hw : wOff + p ≤ o) :
    IsClassical M (frameCodesAt n p wOff o) := by
  intro g hg
  rcases mem_frameCodesAt.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

private theorem computableInPolyTime_frameCodesAt {γ : Type} {enc : γ ↪ List Bool}
    {n p wOff o : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hwOff : ComputableInPolyTime wOff enc encUnary)
    (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun c => frameCodesAt (n c) (p c) (wOff c) (o c))
      enc (encList encGateCode) := by
  unfold frameCodesAt
  fun_prop

private theorem getD_frame_aux (x : List Bool) (k : ℕ) :
    (frame x).getD k false =
      if k < 2 * x.length then (if k % 2 = 0 then true else x.getD (k / 2) false) else false := by
  induction x generalizing k with
  | nil => cases k <;> simp [frame_nil]
  | cons b x ih =>
    rw [frame_cons]
    match k with
    | 0 => simp
    | 1 => simp; omega
    | k + 2 =>
      rw [List.getD_cons_succ, List.getD_cons_succ, ih, show (k + 2) / 2 = k / 2 + 1 by omega,
        List.getD_cons_succ, Nat.add_mod_right, List.length_cons]
      exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

/-- `frameCodesAt n p wOff o` leaves every wire outside `[o, o + 2n + 1 + p)` unchanged and writes
`frame x ++ u` on `[o, o + 2n + 1 + p)` when qubits `0..n-1` hold `x`, `wOff..wOff+p-1` hold `u`,
and `[o, o + 2n + 1 + p)` starts at `false`. -/
private theorem readBit_classicalRun_frameCodesAt {n p wOff o M : ℕ}
    (h : o + 2 * n + 1 + p ≤ M) (hn : n ≤ o) (hw : wOff + p ≤ o)
    {X : Fin M → Bool} {x u : List Bool} (hx : x.length = n) (hu : u.length = p)
    (hXx : ∀ i < n, readBit X i = x.getD i false)
    (hXu : ∀ j < p, readBit X (wOff + j) = u.getD j false)
    (hXz : ∀ k < 2 * n + 1 + p, readBit X (o + k) = false) :
    (∀ q, (q < o ∨ o + 2 * n + 1 + p ≤ q) →
      readBit (classicalRun (frameCodesAt n p wOff o) X) q = readBit X q) ∧
    (∀ k < 2 * n + 1 + p,
      readBit (classicalRun (frameCodesAt n p wOff o) X) (o + k) =
        (frame x ++ u).getD k false) := by
  have hmem {g : GateCode} (hg : g ∈ frameCodesAt n p wOff o) :
      readBit (classicalRun (frameCodesAt n p wOff o) X) g.2.1 =
        (readBit X g.2.1 ^^ g.2.2.all (readBit X)) :=
    readBit_classicalRun_of_mem
      (fun g hg => by
        rcases mem_frameCodesAt.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega)
      (nodup_frameCodesAt n p wOff o)
      (fun g hg g' hg' => by
        rcases mem_frameCodesAt.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;>
        rcases mem_frameCodesAt.mp hg' with ⟨i', hi', rfl | rfl⟩ | ⟨j', hj', rfl⟩ <;>
          simp <;> omega)
      X hg
  constructor
  · intro q hq
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    rcases mem_frameCodesAt.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega
  · intro k hk
    have hfr : (frame x ++ u).getD k false =
        if k < 2 * n then (if k % 2 = 0 then true else x.getD (k / 2) false)
        else if k = 2 * n then false
        else u.getD (k - (2 * n + 1)) false := by
      by_cases hk1 : k < 2 * n + 1
      · rw [List.getD_append _ _ _ _ (by simp [length_frame]; omega), getD_frame_aux, hx]
        by_cases hk' : k < 2 * n
        · simp [hk']
        · simp [show k = 2 * n by omega]
      · rw [List.getD_append_right _ _ _ _ (by simp [length_frame]; omega), length_frame, hx,
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [hfr]
    by_cases hk1 : k < 2 * n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk1)]
      by_cases hpar : k % 2 = 0
      · have hm := hmem (mem_frameCodesAt.mpr (Or.inl ⟨k / 2, by omega, Or.inl rfl⟩))
        simp only [List.all_nil, Bool.xor_true] at hm
        rw [show o + 2 * (k / 2) = o + k by omega, hXz k hk] at hm
        rw [hm, ite_eq_left_of_eq_true _ _ (eq_true hpar)]
        rfl
      · have hm := hmem (mem_frameCodesAt.mpr (Or.inl ⟨k / 2, by omega, Or.inr rfl⟩))
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hm
        rw [show o + 2 * (k / 2) + 1 = o + k by omega, hXz k hk, hXx (k / 2) (by omega)] at hm
        simp [hm, hpar]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk1)]
      by_cases hk2 : k = 2 * n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk2)]
        rw [readBit_classicalRun_of_forall_ne (fun g hg => ?_) X, hXz k hk]
        rcases mem_frameCodesAt.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk2)]
        have hm := hmem (mem_frameCodesAt.mpr (Or.inr ⟨k - (2 * n + 1), by omega, rfl⟩))
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hm
        rw [show o + 2 * n + 1 + (k - (2 * n + 1)) = o + k by omega, hXz k hk,
          hXu (k - (2 * n + 1)) (by omega)] at hm
        simpa using hm

/-- Action of a shifted classical gate list `gs.map (shift o)` on `readBit`: wires outside
`[o, o + w)` are untouched, and wires inside `[o, o + w)` evolve according to `gs` on the block
`X ∘ blockEmb o h`. -/
private theorem isClassical_map_shift {w o M : ℕ} (h : o + w ≤ M) {gs : List GateCode}
    (hgs : IsClassical w gs) : IsClassical M (gs.map (shift o)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hf, hwf⟩ := hgs g₀ hg₀
  exact ⟨hf, hwf.shift h⟩

private theorem readBit_classicalRun_map_shift {w o M : ℕ} (h : o + w ≤ M) {gs : List GateCode}
    (hgs : IsClassical w gs) (X : Fin M → Bool) (q : ℕ) :
    readBit (classicalRun (gs.map (shift o)) X) q =
      if o ≤ q ∧ q < o + w then
        readBit (classicalRun gs (X ∘ blockEmb o h)) (q - o)
      else readBit X q := by
  induction gs generalizing X with
  | nil =>
    simp only [List.map_nil, classicalRun_nil]
    split_ifs with hq
    · rw [readBit_of_lt _ (by omega : q - o < w), Function.comp_apply,
        readBit_of_lt _ (by omega : q < M)]
      congr 1; exact Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
    · rfl
  | cons g gs ih =>
    obtain ⟨⟨h1, hwf⟩, hgs'⟩ := IsClassical.cons.mp hgs
    have hwf_s : WellFormed M (g.shift o) := hwf.shift h
    have hlt_t : g.2.1 < w := by
      rcases g with ⟨b, t, cs⟩; subst h1; exact hwf.2.2 t (List.mem_cons_self ..)
    have hlt_cs : ∀ c ∈ g.2.2, c < w := by
      rcases g with ⟨b, t, cs⟩; subst h1
      intro c hc; exact hwf.2.2 c (List.mem_cons_of_mem _ hc)
    have hstep_block :
        classicalStep (g.shift o) X ∘ blockEmb o h = classicalStep g (X ∘ blockEmb o h) := by
      refine funext_readBit fun c => ?_
      by_cases hc : c < w
      · rw [readBit_of_lt _ hc, Function.comp_apply,
          show blockEmb o h ⟨c, hc⟩ = ⟨c + o, by omega⟩ from
            Fin.ext (by rw [blockEmb_apply_val]),
          ← readBit_of_lt (classicalStep (g.shift o) X) (by omega : c + o < M),
          readBit_classicalStep, readBit_classicalStep]
        have hall : (g.shift o).2.2.all (readBit X) = g.2.2.all (readBit (X ∘ blockEmb o h)) := by
          rw [Bool.eq_iff_iff]
          simp only [GateCode.shift, List.all_map, List.all_eq_true, Function.comp_apply]
          constructor <;> intro h_all idx hidx
          · have hidx_w := hlt_cs idx hidx
            have h1 := h_all idx hidx
            rwa [readBit_of_lt _ (by omega : idx + o < M),
              show (⟨idx + o, by omega⟩ : Fin M) = blockEmb o h ⟨idx, hidx_w⟩ from
                Fin.ext (by rw [blockEmb_apply_val]),
              ← Function.comp_apply (f := X), ← readBit_of_lt (X ∘ blockEmb o h) hidx_w] at h1
          · have hidx_w := hlt_cs idx hidx
            have h1 := h_all idx hidx
            rwa [readBit_of_lt _ hidx_w, Function.comp_apply,
              show blockEmb o h ⟨idx, hidx_w⟩ = ⟨idx + o, by omega⟩ from
                Fin.ext (by rw [blockEmb_apply_val]),
              ← readBit_of_lt X (by omega : idx + o < M)] at h1
        rw [hall, readBit_of_lt _ (by omega : c + o < M), readBit_of_lt _ hc,
          Function.comp_apply]
        have hdec : decide (c + o = (g.shift o).2.1 ∧ (g.shift o).2.1 < M) =
            decide (c = g.2.1 ∧ g.2.1 < w) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          simp only [GateCode.shift]
          omega
        rw [hdec]
        rfl
      · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]
    rw [List.map_cons, classicalRun_cons, classicalRun_cons, ih hgs' (classicalStep (g.shift o) X),
      hstep_block]
    split_ifs with hq
    · rfl
    · rw [readBit_classicalStep]
      have hne : q ≠ (g.shift o).2.1 := by simp only [GateCode.shift]; omega
      simp [hne]

/-- Three classical gates XORing `a || b` into a fresh zero wire `c` (when `a, b, c` are
distinct). -/
private def orIntoCodes (a b c : ℕ) : List GateCode :=
  [(false, c, [a]), (false, c, [b]), (false, c, [a, b])]

private theorem isClassical_orIntoCodes {a b c M : ℕ}
    (ha : a < M) (hb : b < M) (hc : c < M) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsClassical M (orIntoCodes a b c) := by
  intro g hg
  simp only [orIntoCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [WellFormed, hac.symm, ha, hc]⟩
  · exact ⟨rfl, by simp [WellFormed, hbc.symm, hb, hc]⟩
  · exact ⟨rfl, by simp [WellFormed, hab, hac.symm, hbc.symm, ha, hb, hc]⟩

private theorem readBit_classicalRun_orIntoCodes {a b c M : ℕ}
    (hc : c < M) (hac : a ≠ c) (hbc : b ≠ c) (X : Fin M → Bool) :
    readBit (classicalRun (orIntoCodes a b c) X) c =
      (readBit X c ^^ (readBit X a || readBit X b)) ∧
    ∀ q, q ≠ c → readBit (classicalRun (orIntoCodes a b c) X) q = readBit X q := by
  constructor
  · simp only [orIntoCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      hc, and_true, decide_true, Bool.true_and, hac, hbc, decide_false, Bool.false_and,
      Bool.xor_false]
    cases readBit X c <;> cases readBit X a <;> cases readBit X b <;> rfl
  · intro q hq
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    simp only [orIntoCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hq.symm

/-- `NP ∩ coNP ⊆ PostEQP`.
Given polynomial-time verifiers `(p₁, V₁)` for `A ∈ NP enc` and `(p₂, V₂)` for `Aᶜ ∈ NP enc`,
prepare a uniform superposition over `(u₁, u₂) ∈ {0,1}^{p₁(n)} × {0,1}^{p₂(n)}`, reversibly compute
`b₁ = V₁(x, u₁)` and `b₂ = V₂(x, u₂)`, output `b₁` on qubit `0`, and postselect on `b₁ ∨ b₂ = 1`
on qubit `1`. -/
theorem NP_inter_coNP_subset_PostEQP (enc : α ↪ List Bool) :
    NP enc ∩ coNP enc ⊆ PostEQP enc := by
  rintro A ⟨⟨p₁, V₁, hV₁, hA₁⟩, ⟨p₂, V₂, hV₂, hA₂⟩⟩
  obtain ⟨C₁, hC₁_poly, hC₁_eval⟩ := CircuitValue.exists_uniformCircuits hV₁
  obtain ⟨C₂, hC₂_poly, hC₂_eval⟩ := CircuitValue.exists_uniformCircuits hV₂
  let k₁ : ℕ → ℕ := fun n => p₁.eval n
  let k₂ : ℕ → ℕ := fun n => p₂.eval n
  let m₁ : ℕ → ℕ := fun n => 2 * n + 1 + k₁ n
  let m₂ : ℕ → ℕ := fun n => 2 * n + 1 + k₂ n
  let w₁ : ℕ → ℕ := fun n => m₁ n + (C₁ (m₁ n)).code.1.length + 1
  let w₂ : ℕ → ℕ := fun n => m₂ n + (C₂ (m₂ n)).code.1.length + 1
  let o₁ : ℕ → ℕ := fun n => n + k₁ n + k₂ n + 2
  let o₂ : ℕ → ℕ := fun n => o₁ n + w₁ n
  let aWire : ℕ → ℕ := fun n => o₂ n + w₂ n
  let pWire : ℕ → ℕ := fun n => o₂ n + w₂ n + 1
  let W : ℕ → ℕ := fun n => o₂ n + w₂ n + 2
  let tail : ℕ → List GateCode := fun n =>
    frameCodesAt n (k₁ n) n (o₁ n) ++
    (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n)) ++
    frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n) ++
    (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n)) ++
    [(false, aWire n, [o₁ n])] ++
    orIntoCodes (o₁ n) (o₂ n) (pWire n) ++
    swapWireCodes 0 (aWire n) ++
    swapWireCodes 1 (pWire n)
  have htail_class (n : ℕ) : IsClassical (W n) (tail n) := by
    have hfc1 : IsClassical (W n) (frameCodesAt n (k₁ n) n (o₁ n)) :=
      isClassical_frameCodesAt (by dsimp [W, o₂, w₁, m₁, o₁]; omega)
        (by dsimp [o₁]; omega) (by dsimp [o₁]; omega)
    have hrc1 : IsClassical (W n)
        ((Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n))) :=
      isClassical_map_shift (w := w₁ n) (by dsimp [W, o₂]; omega)
        (Reversible.isClassical_circuitCodes (m₁ n) (C₁ (m₁ n)).code)
    have hfc2 : IsClassical (W n) (frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n)) :=
      isClassical_frameCodesAt (by dsimp [W, o₂, w₂, m₂]; omega)
        (by dsimp [o₂, o₁]; omega) (by dsimp [o₂, o₁]; omega)
    have hrc2 : IsClassical (W n)
        ((Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n))) :=
      isClassical_map_shift (w := w₂ n) (by dsimp [W]; omega)
        (Reversible.isClassical_circuitCodes (m₂ n) (C₂ (m₂ n)).code)
    have hcopy : IsClassical (W n) [(false, aWire n, [o₁ n])] := by
      intro g hg
      rw [List.mem_singleton.mp hg]
      refine ⟨rfl, by simp [WellFormed]; dsimp [W, aWire, o₂, w₁, w₂, o₁]; omega⟩
    have hor : IsClassical (W n) (orIntoCodes (o₁ n) (o₂ n) (pWire n)) :=
      isClassical_orIntoCodes (by dsimp [W, o₂, o₁]; omega) (by dsimp [W, o₂]; omega)
        (by dsimp [W, pWire]; omega) (by dsimp [o₂, w₁]; omega)
        (by dsimp [pWire, o₂, w₁, w₂]; omega) (by dsimp [pWire, o₂, w₂]; omega)
    have hsw0 : IsClassical (W n) (swapWireCodes 0 (aWire n)) :=
      isClassical_swapWireCodes (by dsimp [aWire, o₂, o₁]; omega)
        (by dsimp [W, o₂, o₁]; omega) (by dsimp [W, aWire]; omega)
    have hsw1 : IsClassical (W n) (swapWireCodes 1 (pWire n)) :=
      isClassical_swapWireCodes (by dsimp [pWire, o₂, o₁]; omega)
        (by dsimp [W, o₂, o₁]; omega) (by dsimp [W, pWire]; omega)
    simp only [tail, IsClassical.append]
    exact ⟨⟨⟨⟨⟨⟨⟨hfc1, hrc1⟩, hfc2⟩, hrc2⟩, hcopy⟩, hor⟩, hsw0⟩, hsw1⟩
  have hpoly_k₁ : ComputableInPolyTime k₁ encUnary encUnary := by dsimp [k₁]; fun_prop
  have hpoly_k₂ : ComputableInPolyTime k₂ encUnary encUnary := by dsimp [k₂]; fun_prop
  have hpoly_m₁ : ComputableInPolyTime m₁ encUnary encUnary := by dsimp [m₁]; fun_prop
  have hpoly_m₂ : ComputableInPolyTime m₂ encUnary encUnary := by dsimp [m₂]; fun_prop
  have hpoly_c₁ : ComputableInPolyTime (fun n => (C₁ (m₁ n)).code) encUnary encCode :=
    hC₁_poly.comp hpoly_m₁
  have hpoly_c₂ : ComputableInPolyTime (fun n => (C₂ (m₂ n)).code) encUnary encCode :=
    hC₂_poly.comp hpoly_m₂
  have hpoly_w₁ : ComputableInPolyTime w₁ encUnary encUnary := by dsimp [w₁]; fun_prop
  have hpoly_w₂ : ComputableInPolyTime w₂ encUnary encUnary := by dsimp [w₂]; fun_prop
  have hpoly_o₁ : ComputableInPolyTime o₁ encUnary encUnary := by dsimp [o₁]; fun_prop
  have hpoly_o₂ : ComputableInPolyTime o₂ encUnary encUnary := by dsimp [o₂]; fun_prop
  have hpoly_aWire : ComputableInPolyTime aWire encUnary encUnary := by dsimp [aWire]; fun_prop
  have hpoly_pWire : ComputableInPolyTime pWire encUnary encUnary := by dsimp [pWire]; fun_prop
  have hpoly_W : ComputableInPolyTime W encUnary encUnary := by dsimp [W]; fun_prop
  let F : UniformCircuitFamily :=
    { width := W
      gates := fun n => hadamardCodes n (k₁ n + k₂ n) ++ tail n
      computableInPolyTime_width := hpoly_W
      computableInPolyTime_gates := by
        have hH := computableInPolyTime_hadamardCodes (enc := encUnary)
          (o := fun n => n) (p := fun n => k₁ n + k₂ n) (by fun_prop) (by fun_prop)
        have hfc1 := computableInPolyTime_frameCodesAt (enc := encUnary)
          (n := fun n => n) (p := k₁) (wOff := fun n => n) (o := o₁)
          (by fun_prop) hpoly_k₁ (by fun_prop) hpoly_o₁
        have hrc1_base := Reversible.computableInPolyTime_circuitCodes hpoly_m₁ hpoly_c₁
        have hshift (o : ℕ) : shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) := rfl
        have hrc1 : ComputableInPolyTime
            (fun n => (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n)))
            encUnary (encList encGateCode) := by
          simp only [hshift]; fun_prop
        have hfc2 := computableInPolyTime_frameCodesAt (enc := encUnary)
          (n := fun n => n) (p := k₂) (wOff := fun n => n + k₁ n) (o := o₂)
          (by fun_prop) hpoly_k₂ (by fun_prop) hpoly_o₂
        have hrc2_base := Reversible.computableInPolyTime_circuitCodes hpoly_m₂ hpoly_c₂
        have hrc2 : ComputableInPolyTime
            (fun n => (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n)))
            encUnary (encList encGateCode) := by
          simp only [hshift]; fun_prop
        have htail1 : ComputableInPolyTime
            (fun n => frameCodesAt n (k₁ n) n (o₁ n) ++
              (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n)))
            encUnary (encList encGateCode) := by fun_prop
        have htail2 : ComputableInPolyTime
            (fun n => frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n) ++
              (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n)))
            encUnary (encList encGateCode) := by fun_prop
        have hcopy_poly : ComputableInPolyTime
            (fun n => ([(false, aWire n, [o₁ n])] : List GateCode))
            encUnary (encList encGateCode) := by fun_prop
        have hor_poly : ComputableInPolyTime
            (fun n => orIntoCodes (o₁ n) (o₂ n) (pWire n))
            encUnary (encList encGateCode) := by dsimp only [orIntoCodes]; fun_prop
        have hsw0_poly : ComputableInPolyTime
            (fun n => swapWireCodes 0 (aWire n))
            encUnary (encList encGateCode) := by dsimp only [swapWireCodes]; fun_prop
        have hsw1_poly : ComputableInPolyTime
            (fun n => swapWireCodes 1 (pWire n))
            encUnary (encList encGateCode) := by dsimp only [swapWireCodes]; fun_prop
        have htail3 : ComputableInPolyTime
            (fun n => [(false, aWire n, [o₁ n])] ++ orIntoCodes (o₁ n) (o₂ n) (pWire n))
            encUnary (encList encGateCode) := by fun_prop
        have htail4 : ComputableInPolyTime
            (fun n => swapWireCodes 0 (aWire n) ++ swapWireCodes 1 (pWire n))
            encUnary (encList encGateCode) := by fun_prop
        have htail12 : ComputableInPolyTime
            (fun n => (frameCodesAt n (k₁ n) n (o₁ n) ++
              (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n))) ++
              (frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n) ++
              (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n))))
            encUnary (encList encGateCode) := by fun_prop
        have htail_eq : tail = fun n =>
            (((frameCodesAt n (k₁ n) n (o₁ n) ++
              (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n))) ++
              (frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n) ++
              (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n)))) ++
              ([(false, aWire n, [o₁ n])] ++ orIntoCodes (o₁ n) (o₂ n) (pWire n))) ++
              (swapWireCodes 0 (aWire n) ++ swapWireCodes 1 (pWire n)) := by
          funext n; simp only [tail, List.append_assoc]
        have htail_poly : ComputableInPolyTime tail encUnary (encList encGateCode) := by
          rw [htail_eq]; fun_prop
        fun_prop
      le_width := fun n => by dsimp [W, o₂, o₁]; omega
      width_pos := fun n => by dsimp [W, o₂, o₁]; omega
      wellFormed := fun n g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · exact wellFormed_hadamardCodes (by dsimp [W, o₂, o₁]; omega) g hg
        · exact (htail_class n g hg).2 }
  refine ⟨F, fun a => ?_⟩
  set x := enc a
  set n := x.length
  have hH_le : n + (k₁ n + k₂ n) ≤ W n := by dsimp [W, o₂, o₁]; omega
  -- Evaluate `tail n` on `glue (blockEmb n hH_le) r (inputState (W n) x)`
  let u₁Of (r : Fin (k₁ n + k₂ n) → Bool) : List Bool :=
    List.ofFn fun j : Fin (k₁ n) => r (Fin.castAdd (k₂ n) j)
  let u₂Of (r : Fin (k₁ n + k₂ n) → Bool) : List Bool :=
    List.ofFn fun j : Fin (k₂ n) => r (Fin.natAdd (k₁ n) j)
  have hu₁_len (r) : (u₁Of r).length = k₁ n := List.length_ofFn
  have hu₂_len (r) : (u₂Of r).length = k₂ n := List.length_ofFn
  have htail_bits (r : Fin (k₁ n + k₂ n) → Bool) :
      readBit (classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x))) 0 =
        V₁ (a, u₁Of r) ∧
      readBit (classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x))) 1 =
        (V₁ (a, u₁Of r) || V₂ (a, u₂Of r)) := by
    set X₀ : Fin (W n) → Bool := glue (blockEmb n hH_le) r (inputState (W n) x)
    have hX₀_x (i : ℕ) (hi : i < n) : readBit X₀ i = x.getD i false := by
      rw [readBit_of_lt _ (by dsimp [W, o₂, o₁]; omega : i < W n)]
      simp only [X₀, glue_blockEmb_apply, show ¬ (n ≤ i ∧ i < n + (k₁ n + k₂ n)) by omega,
        ↓reduceDIte, inputState]
    have hX₀_u₁ (j : ℕ) (hj : j < k₁ n) : readBit X₀ (n + j) = (u₁Of r).getD j false := by
      rw [readBit_of_lt _ (by dsimp [W, o₂, o₁]; omega : n + j < W n)]
      simp only [X₀, glue_blockEmb_apply, show n ≤ n + j ∧ n + j < n + (k₁ n + k₂ n) by omega,
        and_self, ↓reduceDIte, u₁Of, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
        Option.getD_some]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hX₀_u₂ (j : ℕ) (hj : j < k₂ n) :
        readBit X₀ (n + k₁ n + j) = (u₂Of r).getD j false := by
      rw [readBit_of_lt _ (by dsimp [W, o₂, o₁]; omega : n + k₁ n + j < W n)]
      simp only [X₀, glue_blockEmb_apply,
        show n ≤ n + k₁ n + j ∧ n + k₁ n + j < n + (k₁ n + k₂ n) by omega,
        and_self, ↓reduceDIte, u₂Of, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
        Option.getD_some]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hX₀_zero (q : ℕ) (hq : n + k₁ n + k₂ n ≤ q) : readBit X₀ q = false := by
      by_cases hqW : q < W n
      · rw [readBit_of_lt _ hqW]
        simp only [X₀, glue_blockEmb_apply,
          show ¬ (n ≤ q ∧ q < n + (k₁ n + k₂ n)) by omega, ↓reduceDIte, inputState]
        exact List.getD_eq_default x false (by omega)
      · exact readBit_of_le _ (not_lt.mp hqW)
    -- Step 1: `frameCodesAt` for `C₁`
    set X₁ := classicalRun (frameCodesAt n (k₁ n) n (o₁ n)) X₀
    have h1 := readBit_classicalRun_frameCodesAt (M := W n)
      (by dsimp [W, o₂, w₁, m₁, o₁]; omega) (by dsimp [o₁]; omega) (by dsimp [o₁]; omega)
      (x := x) (u := u₁Of r) rfl (hu₁_len r) hX₀_x hX₀_u₁
      (fun k _ => hX₀_zero (o₁ n + k) (by dsimp [o₁]; omega))
    -- Step 2: shifted `circuitCodes` for `C₁`
    set X₂ := classicalRun
      ((Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code).map (shift (o₁ n))) X₁
    have hblock1 : o₁ n + w₁ n ≤ W n := by dsimp [W, o₂]; omega
    have hX₂_read (q : ℕ) := readBit_classicalRun_map_shift hblock1
      (Reversible.isClassical_circuitCodes (m₁ n) (C₁ (m₁ n)).code) X₁ q
    have hX₂_o₁ : readBit X₂ (o₁ n) = V₁ (a, u₁Of r) := by
      rw [hX₂_read (o₁ n),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, by dsimp [w₁]; omega⟩), Nat.sub_self]
      have hlen1 : (frame x ++ u₁Of r).length = m₁ n := by
        simp [m₁, length_frame, hu₁_len, n]
      have hblock_in : X₁ ∘ blockEmb (o₁ n) hblock1 = inputState (w₁ n) (frame x ++ u₁Of r) := by
        refine funext_readBit fun p => ?_
        by_cases hp : p < w₁ n
        · rw [readBit_of_lt _ hp, Function.comp_apply,
            show blockEmb (o₁ n) hblock1 ⟨p, hp⟩ = ⟨p + o₁ n, by omega⟩ from
              Fin.ext (by rw [blockEmb_apply_val]),
            ← readBit_of_lt X₁ (by omega : p + o₁ n < W n),
            Nat.add_comm p (o₁ n), readBit_inputState (by dsimp [w₁]; omega)]
          by_cases hpm : p < m₁ n
          · exact h1.2 p hpm
          · rw [h1.1 (o₁ n + p) (Or.inr (by dsimp [m₁] at hpm; omega)),
              hX₀_zero (o₁ n + p) (by dsimp [o₁]; omega),
              List.getD_eq_default _ false (by omega)]
        · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
      rw [hblock_in]
      have hacc1 := Reversible.acceptProb_circuitCodes (C₁ (m₁ n)).code hlen1
      rw [acceptProb, Circuit.run_ofCodes (Reversible.isClassical_circuitCodes _ _),
        measureProb_ket] at hacc1
      have hmem_acc : classicalRun (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code)
          (inputState (w₁ n) (frame x ++ u₁Of r)) ∈ accepting (w₁ n) ↔
          readBit (classicalRun (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code)
            (inputState (w₁ n) (frame x ++ u₁Of r))) 0 = true := by
        rw [mem_accepting (by dsimp [w₁]; omega),
          ← readBit_of_lt (classicalRun (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code)
            (inputState (w₁ n) (frame x ++ u₁Of r))) (by dsimp [w₁]; omega)]
      have heval1 : evalOutput (frame x ++ u₁Of r) (C₁ (m₁ n)).code.1
          ((C₁ (m₁ n)).code.2.getD 0 0) = V₁ (a, u₁Of r) := by
        have h1 := Circuits.Circuit.eval_ofList_eq_evalOutput (C₁ (m₁ n)) (frame x ++ u₁Of r) 0
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h1
        simp only [Fin.val_zero] at h1
        rw [← h1]
        have hc := hC₁_eval (a, u₁Of r)
        have henc : encPair enc encBits (a, u₁Of r) = frame x ++ u₁Of r := rfl
        have hlen_enc : (encPair enc encBits (a, u₁Of r)).length = m₁ n := by
          rw [henc]; exact hlen1
        have hcongr : ∀ {L : ℕ} (_ : L = (encPair enc encBits (a, u₁Of r)).length),
            (C₁ L).eval interpretation (BitString.ofList L (frame x ++ u₁Of r)) 0 =
            (C₁ (encPair enc encBits (a, u₁Of r)).length).eval interpretation
              (fun i => (encPair enc encBits (a, u₁Of r))[i]) 0 := by
          rintro _ rfl
          congr 1
          funext i
          simp only [BitString.ofList, henc, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i.1 < (frame x ++ u₁Of r).length from i.2),
            Option.getD_some]
          rfl
        exact (hcongr hlen_enc.symm).trans hc
      rw [heval1] at hacc1
      dsimp only [w₁] at hmem_acc ⊢
      simp only [hmem_acc] at hacc1
      cases hb1 : readBit (classicalRun (Reversible.circuitCodes (m₁ n) (C₁ (m₁ n)).code)
          (inputState (m₁ n + (C₁ (m₁ n)).code.1.length + 1) (frame x ++ u₁Of r))) 0 <;>
        cases hb2 : V₁ (a, u₁Of r)
      · rfl
      · simp [hb1, hb2] at hacc1
      · simp [hb1, hb2] at hacc1
      · rfl
    -- Step 3: `frameCodesAt` for `C₂`
    set X₃ := classicalRun (frameCodesAt n (k₂ n) (n + k₁ n) (o₂ n)) X₂
    have hX₂_out (q : ℕ) (hq : q < o₁ n ∨ o₂ n ≤ q) : readBit X₂ q = readBit X₀ q := by
      rw [hX₂_read q, ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [o₂] at hq; omega)),
        h1.1 q (by dsimp [o₂, w₁, m₁] at hq ⊢; omega)]
    have h3 := readBit_classicalRun_frameCodesAt (M := W n) (p := k₂ n) (wOff := n + k₁ n)
      (o := o₂ n) (by dsimp [W, o₂, w₂, m₂]; omega) (by dsimp [o₂, o₁]; omega)
      (by dsimp [o₂, o₁]; omega) (x := x) (u := u₂Of r) rfl (hu₂_len r)
      (fun i hi => by rw [hX₂_out i (Or.inl (by dsimp [o₁]; omega))]; exact hX₀_x i hi)
      (fun j hj => by rw [hX₂_out (n + k₁ n +
        j) (Or.inl (by dsimp [o₁]; omega))]; exact hX₀_u₂ j hj)
      (fun k _ => by rw [hX₂_out (o₂ n +
        k) (Or.inr (by omega))]; exact hX₀_zero _ (by dsimp [o₂, o₁]; omega))
    -- Step 4: shifted `circuitCodes` for `C₂`
    set X₄ := classicalRun
      ((Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code).map (shift (o₂ n))) X₃
    have hblock2 : o₂ n + w₂ n ≤ W n := by dsimp [W]; omega
    have hX₄_read (q : ℕ) := readBit_classicalRun_map_shift hblock2
      (Reversible.isClassical_circuitCodes (m₂ n) (C₂ (m₂ n)).code) X₃ q
    have hX₄_o₁ : readBit X₄ (o₁ n) = V₁ (a, u₁Of r) := by
      rw [hX₄_read (o₁ n), ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [o₂, w₁]; omega)),
        h3.1 (o₁ n) (Or.inl (by dsimp [o₂, w₁]; omega)), hX₂_o₁]
    have hX₄_o₂ : readBit X₄ (o₂ n) = V₂ (a, u₂Of r) := by
      rw [hX₄_read (o₂ n),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, by dsimp [w₂]; omega⟩), Nat.sub_self]
      have hlen2 : (frame x ++ u₂Of r).length = m₂ n := by
        simp [m₂, length_frame, hu₂_len, n]
      have hblock_in : X₃ ∘ blockEmb (o₂ n) hblock2 = inputState (w₂ n) (frame x ++ u₂Of r) := by
        refine funext_readBit fun p => ?_
        by_cases hp : p < w₂ n
        · rw [readBit_of_lt _ hp, Function.comp_apply,
            show blockEmb (o₂ n) hblock2 ⟨p, hp⟩ = ⟨p + o₂ n, by omega⟩ from
              Fin.ext (by rw [blockEmb_apply_val]),
            ← readBit_of_lt X₃ (by omega : p + o₂ n < W n),
            Nat.add_comm p (o₂ n), readBit_inputState (by dsimp [w₂]; omega)]
          by_cases hpm : p < m₂ n
          · exact h3.2 p hpm
          · rw [h3.1 (o₂ n + p) (Or.inr (by dsimp [m₂] at hpm; omega)),
              hX₂_out (o₂ n + p) (Or.inr (by omega)),
              hX₀_zero (o₂ n + p) (by dsimp [o₂, o₁]; omega),
              List.getD_eq_default _ false (by omega)]
        · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
      rw [hblock_in]
      have hacc2 := Reversible.acceptProb_circuitCodes (C₂ (m₂ n)).code hlen2
      rw [acceptProb, Circuit.run_ofCodes (Reversible.isClassical_circuitCodes _ _),
        measureProb_ket] at hacc2
      have hmem_acc : classicalRun (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code)
          (inputState (w₂ n) (frame x ++ u₂Of r)) ∈ accepting (w₂ n) ↔
          readBit (classicalRun (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code)
            (inputState (w₂ n) (frame x ++ u₂Of r))) 0 = true := by
        rw [mem_accepting (by dsimp [w₂]; omega),
          ← readBit_of_lt (classicalRun (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code)
            (inputState (w₂ n) (frame x ++ u₂Of r))) (by dsimp [w₂]; omega)]
      have heval2 : evalOutput (frame x ++ u₂Of r) (C₂ (m₂ n)).code.1
          ((C₂ (m₂ n)).code.2.getD 0 0) = V₂ (a, u₂Of r) := by
        have h1 := Circuits.Circuit.eval_ofList_eq_evalOutput (C₂ (m₂ n)) (frame x ++ u₂Of r) 0
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h1
        simp only [Fin.val_zero] at h1
        rw [← h1]
        have hc := hC₂_eval (a, u₂Of r)
        have henc : encPair enc encBits (a, u₂Of r) = frame x ++ u₂Of r := rfl
        have hlen_enc : (encPair enc encBits (a, u₂Of r)).length = m₂ n := by
          rw [henc]; exact hlen2
        have hcongr : ∀ {L : ℕ} (_ : L = (encPair enc encBits (a, u₂Of r)).length),
            (C₂ L).eval interpretation (BitString.ofList L (frame x ++ u₂Of r)) 0 =
            (C₂ (encPair enc encBits (a, u₂Of r)).length).eval interpretation
              (fun i => (encPair enc encBits (a, u₂Of r))[i]) 0 := by
          rintro _ rfl
          congr 1
          funext i
          simp only [BitString.ofList, henc, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i.1 < (frame x ++ u₂Of r).length from i.2),
            Option.getD_some]
          rfl
        exact (hcongr hlen_enc.symm).trans hc
      rw [heval2] at hacc2
      dsimp only [w₂] at hmem_acc ⊢
      simp only [hmem_acc] at hacc2
      cases hb1 : readBit (classicalRun (Reversible.circuitCodes (m₂ n) (C₂ (m₂ n)).code)
          (inputState (m₂ n + (C₂ (m₂ n)).code.1.length + 1) (frame x ++ u₂Of r))) 0 <;>
        cases hb2 : V₂ (a, u₂Of r)
      · rfl
      · simp [hb1, hb2] at hacc2
      · simp [hb1, hb2] at hacc2
      · rfl
    have hX₄_a : readBit X₄ (aWire n) = false := by
      rw [hX₄_read (aWire n), ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [aWire]; omega)),
        h3.1 (aWire n) (Or.inr (by dsimp [aWire, w₂, m₂]; omega)),
        hX₂_out (aWire n) (Or.inr (by dsimp [aWire]; omega)),
        hX₀_zero (aWire n) (by dsimp [aWire, o₂, o₁]; omega)]
    have hX₄_p : readBit X₄ (pWire n) = false := by
      rw [hX₄_read (pWire n), ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [pWire]; omega)),
        h3.1 (pWire n) (Or.inr (by dsimp [pWire, w₂, m₂]; omega)),
        hX₂_out (pWire n) (Or.inr (by dsimp [pWire]; omega)),
        hX₀_zero (pWire n) (by dsimp [pWire, o₂, o₁]; omega)]
    -- Step 5-8: copy `o₁ → aWire`, compute `o₁ || o₂ → pWire`, swap `0 ↔ aWire`, `1 ↔ pWire`
    set X₅ := classicalRun [(false, aWire n, [o₁ n])] X₄
    have hX₅_a : readBit X₅ (aWire n) = V₁ (a, u₁Of r) := by
      simp [X₅, readBit_classicalStep, show aWire n < W n by dsimp [W, aWire]; omega,
        hX₄_a, hX₄_o₁]
    have hX₅_o₁ : readBit X₅ (o₁ n) = V₁ (a, u₁Of r) := by
      simp [X₅, readBit_classicalStep, show o₁ n ≠ aWire n by dsimp [aWire, o₂, w₁, w₂]; omega,
        hX₄_o₁]
    have hX₅_o₂ : readBit X₅ (o₂ n) = V₂ (a, u₂Of r) := by
      simp [X₅, readBit_classicalStep, show o₂ n ≠ aWire n by dsimp [aWire, w₂]; omega, hX₄_o₂]
    have hX₅_p : readBit X₅ (pWire n) = false := by
      simp [X₅, readBit_classicalStep, show pWire n ≠ aWire n by dsimp [pWire, aWire]; omega,
        hX₄_p]
    set X₆ := classicalRun (orIntoCodes (o₁ n) (o₂ n) (pWire n)) X₅
    have h6 := readBit_classicalRun_orIntoCodes (M := W n) (a := o₁ n) (b := o₂ n) (c := pWire n)
      (by dsimp [W, pWire]; omega) (by dsimp [pWire, o₂, w₁, w₂]; omega)
      (by dsimp [pWire, o₂, w₂]; omega) X₅
    have hX₆_p : readBit X₆ (pWire n) = (V₁ (a, u₁Of r) || V₂ (a, u₂Of r)) := by
      rw [h6.1, hX₅_p, hX₅_o₁, hX₅_o₂, Bool.false_xor]
    have hX₆_a : readBit X₆ (aWire n) = V₁ (a, u₁Of r) := by
      rw [h6.2 (aWire n) (by dsimp [aWire, pWire]; omega), hX₅_a]
    set X₇ := classicalRun (swapWireCodes 0 (aWire n)) X₆
    have hX₇_0 : readBit X₇ 0 = V₁ (a, u₁Of r) := by
      rw [readBit_classicalRun_swapWireCodes (by dsimp [aWire, o₂, o₁]; omega)
        (by dsimp [W, o₂, o₁]; omega) (by dsimp [W, aWire]; omega), hX₆_a]
    have hX₇_p : readBit X₇ (pWire n) = (V₁ (a, u₁Of r) || V₂ (a, u₂Of r)) := by
      rw [readBit_classicalRun_swapWireCodes_of_ne (by dsimp [pWire, o₂, o₁]; omega)
        (by dsimp [pWire, aWire]; omega), hX₆_p]
    have htail_eq : classicalRun (tail n) X₀ = classicalRun (swapWireCodes 1 (pWire n)) X₇ := by
      simp only [tail, classicalRun_append, X₁, X₂, X₃, X₄, X₅, X₆, X₇]
    rw [htail_eq]
    constructor
    · rw [readBit_classicalRun_swapWireCodes_of_ne (by omega)
        (by dsimp [pWire, o₂, o₁]; omega), hX₇_0]
    · rw [readBit_classicalRun_swapWireCodes (by dsimp [pWire, o₂, o₁]; omega)
        (by dsimp [W, o₂, o₁]; omega) (by dsimp [W, pWire]; omega), hX₇_p]
  -- Compute exact measurement probabilities via `eval_hadamardCodes_ket` +
  -- `measureProb_eval_ofCodes`
  have hH_state : Circuit.eval (Circuit.ofCodes (W n) (hadamardCodes n (k₁ n + k₂ n)))
      (ket (inputState (W n) x)) =
      ∑ r : Fin (k₁ n + k₂ n) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k₁ n + k₂ n) •
          ket (glue (blockEmb n hH_le) r (inputState (W n) x)) := by
    refine eval_hadamardCodes_ket hH_le (inputState (W n) x) fun i => ?_
    simp only [inputState, blockEmb_apply_val]
    exact List.getD_eq_default x false (by omega)
  have hglue_inj : Function.Injective
      (fun r : Fin (k₁ n + k₂ n) → Bool => glue (blockEmb n hH_le) r (inputState (W n) x)) := by
    intro r₁ r₂ hr
    simpa using congrArg (· ∘ blockEmb n hH_le) hr
  have hones (S : List ℕ) : F.onesProb S x =
      (#(univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
        classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
          onesAt (W n) S) : ℝ) / (2 : ℝ) ^ (k₁ n + k₂ n) := by
    change measureProb (Circuit.eval (Circuit.ofCodes (W n)
      (hadamardCodes n (k₁ n + k₂ n) ++ tail n)) (ket (inputState (W n) x))) (onesAt (W n) S) = _
    rw [Circuit.ofCodes_append, Circuit.eval_append, hH_state,
      Circuit.measureProb_eval_ofCodes (htail_class n)]
    set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k₁ n + k₂ n)
    have hs : ‖s‖ ^ 2 = 1 / (2 : ℝ) ^ (k₁ n + k₂ n) := by
      simp only [s, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
    have hcoeff (y : Fin (W n) → Bool) :
        (∑ r : Fin (k₁ n + k₂ n) → Bool,
          s • ket (glue (blockEmb n hH_le) r (inputState (W n) x))).ofLp y =
        if ∃ r, glue (blockEmb n hH_le) r (inputState (W n) x) = y then s else 0 := by
      classical
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply, mul_ite, mul_one, mul_zero]
      by_cases hy : ∃ r, glue (blockEmb n hH_le) r (inputState (W n) x) = y
      · obtain ⟨r₀, hr₀⟩ := hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨r₀, hr₀⟩)]
        rw [Finset.sum_eq_single r₀]
        · simp [hr₀]
        · intro r _ hne
          have : y ≠ glue (blockEmb n hH_le) r (inputState (W n) x) :=
            fun h => hne (hglue_inj (h.symm.trans hr₀.symm))
          simp [this]
        · intro h; exact absurd (mem_univ r₀) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
        refine Finset.sum_eq_zero fun r _ => ?_
        have : y ≠ glue (blockEmb n hH_le) r (inputState (W n) x) :=
          fun h => hy ⟨r, h.symm⟩
        simp [this]
    have hsum_img : (∑ y : Fin (W n) → Bool,
        if classicalRun (tail n) y ∈ onesAt (W n) S then
          ‖(∑ r : Fin (k₁ n + k₂ n) → Bool,
            s • ket (glue (blockEmb n hH_le) r (inputState (W n) x))).ofLp y‖ ^ 2
        else 0) =
        ∑ r : Fin (k₁ n + k₂ n) → Bool,
          if classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
              onesAt (W n) S then ‖s‖ ^ 2 else 0 := by
      let img := univ.image (fun r : Fin (k₁ n + k₂ n) → Bool =>
        glue (blockEmb n hH_le) r (inputState (W n) x))
      rw [← Finset.sum_subset (subset_univ img)]
      · rw [Finset.sum_image (fun _ _ _ _ h => hglue_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hexr : ∃ r', glue (blockEmb n hH_le) r' (inputState (W n) x) =
            glue (blockEmb n hH_le) r (inputState (W n) x) := ⟨r, rfl⟩
        simp only [hcoeff, hexr, ↓reduceIte]
      · intro y _ hy
        have hnot : ¬ ∃ r, glue (blockEmb n hH_le) r (inputState (W n) x) = y := by
          rintro ⟨r, rfl⟩; exact hy (Finset.mem_image.mpr ⟨r, mem_univ r, rfl⟩)
        rw [hcoeff, ite_eq_right_of_eq_false _ _ (eq_false hnot), norm_zero, zero_pow (by norm_num)]
        simp
    rw [hsum_img, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hs, mul_one_div]
  have hW2 : 1 < W n := by dsimp [W, o₂, o₁]; omega
  have hmem1 (r : Fin (k₁ n + k₂ n) → Bool) :
      classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈ onesAt (W n) [1] ↔
        (V₁ (a, u₁Of r) || V₂ (a, u₂Of r)) = true := by
    simp only [onesAt, mem_filter, mem_univ, true_and, List.mem_singleton, forall_eq, hW2,
      exists_true_left, ← readBit_of_lt _ hW2, (htail_bits r).2]
  have hmem01 (r : Fin (k₁ n + k₂ n) → Bool) :
      classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
          onesAt (W n) [0, 1] ↔
        V₁ (a, u₁Of r) = true := by
    simp only [onesAt, mem_filter, mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, show 0 < W n by omega, hW2, exists_true_left,
      ← readBit_of_lt _ (show 0 < W n by omega), ← readBit_of_lt _ hW2,
      (htail_bits r).1, (htail_bits r).2]
    cases V₁ (a, u₁Of r) <;> simp
  have hpos_div {S : Finset (Fin (k₁ n + k₂ n) → Bool)} (hS : S.Nonempty) :
      0 < (#S : ℝ) / (2 : ℝ) ^ (k₁ n + k₂ n) :=
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)) (by positivity)
  by_cases ha : a ∈ A
  · obtain ⟨w₁_wit, hw₁_len, hV₁_wit⟩ := (hA₁ a).mp ha
    have hV₂_false : ∀ u₂ : List Bool, u₂.length = k₂ n → V₂ (a, u₂) = false := fun u₂ hu₂ => by
      by_contra hne
      have htrue : V₂ (a, u₂) = true := by cases h : V₂ (a, u₂) <;> simp_all
      have : a ∈ Aᶜ := (hA₂ a).mpr ⟨u₂, hu₂, htrue⟩
      exact this ha
    let r₀ : Fin (k₁ n + k₂ n) → Bool := fun i =>
      if h : i.1 < k₁ n then w₁_wit.getD i.1 false else false
    have hr₀_u₁ : u₁Of r₀ = w₁_wit := by
      refine List.ext_getElem (by rw [hu₁_len, hw₁_len]) fun i hi hwi => ?_
      have hi' : i < k₁ n := by rw [hu₁_len] at hi; exact hi
      simp only [u₁Of, List.getElem_ofFn, r₀, Fin.val_castAdd, hi', ↓reduceDIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwi, Option.getD_some]
    have hfilt_eq :
        (univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
          classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
            onesAt (W n) [0, 1]) =
        (univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
          classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
            onesAt (W n) [1]) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, hmem01, hmem1, hV₂_false (u₂Of r) (hu₂_len r),
        Bool.or_false]
    have hne : (univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
        classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
          onesAt (W n) [1]).Nonempty :=
      ⟨r₀, mem_filter.mpr ⟨mem_univ _, (hmem1 r₀).mpr (by rw [hr₀_u₁, hV₁_wit]; rfl)⟩⟩
    have h1_pos : 0 < F.onesProb [1] x := by rw [hones [1]]; exact hpos_div hne
    refine ⟨h1_pos, fun _ => ?_, fun hna => absurd ha hna⟩
    rw [UniformCircuitFamily.postselectedAcceptProb, hones [0, 1], hones [1], hfilt_eq]
    exact div_self (ne_of_gt (by rw [← hones [1]]; exact h1_pos))
  · obtain ⟨w₂_wit, hw₂_len, hV₂_wit⟩ := (hA₂ a).mp ha
    have hV₁_false : ∀ u₁ : List Bool, u₁.length = k₁ n → V₁ (a, u₁) = false := fun u₁ hu₁ => by
      by_contra hne
      have htrue : V₁ (a, u₁) = true := by cases h : V₁ (a, u₁) <;> simp_all
      exact ha ((hA₁ a).mpr ⟨u₁, hu₁, htrue⟩)
    let r₀ : Fin (k₁ n + k₂ n) → Bool := fun i =>
      if h : i.1 < k₁ n then false else w₂_wit.getD (i.1 - k₁ n) false
    have hr₀_u₂ : u₂Of r₀ = w₂_wit := by
      refine List.ext_getElem (by rw [hu₂_len, hw₂_len]) fun i hi hwi => ?_
      have hi' : i < k₂ n := by rw [hu₂_len] at hi; exact hi
      simp only [u₂Of, List.getElem_ofFn, r₀, Fin.val_natAdd,
        show ¬ (k₁ n + i < k₁ n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwi, Option.getD_some]
    have hfilt0 :
        (univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
          classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
            onesAt (W n) [0, 1]) = ∅ := by
      ext r
      simp [hmem01, hV₁_false (u₁Of r) (hu₁_len r)]
    have hne : (univ.filter fun r : Fin (k₁ n + k₂ n) → Bool =>
        classicalRun (tail n) (glue (blockEmb n hH_le) r (inputState (W n) x)) ∈
          onesAt (W n) [1]).Nonempty :=
      ⟨r₀, mem_filter.mpr ⟨mem_univ _, (hmem1 r₀).mpr (by rw [hr₀_u₂, hV₂_wit]; simp)⟩⟩
    have h1_pos : 0 < F.onesProb [1] x := by rw [hones [1]]; exact hpos_div hne
    refine ⟨h1_pos, fun ha' => absurd ha' ha, fun _ => ?_⟩
    rw [UniformCircuitFamily.postselectedAcceptProb, hones [0, 1], hfilt0]
    simp


end CslibFrontier.Computability.Complexity
