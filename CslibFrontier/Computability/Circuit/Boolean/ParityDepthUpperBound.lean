module

public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Parity
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-`d` and Logarithmic-Depth Upper Bounds for Parity Circuits

This module constructs explicit Boolean circuits computing `PARITY` on `n` bits with optimal
depth-size tradeoffs across unbounded fan-in `{AND, OR, NOT}`, fan-in-2 De Morgan, and binary
`{XOR}` bases.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.xorSignature`, `xorInterpretation`: binary XOR
  circuit signature and its Boolean interpretation.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.parity_depth_d_upper_bound`: for every `d ≥ 2` and
  `2 ^ (d - 1) ≤ n`, `PARITY` on `n` bits is computed by an unbounded fan-in `{AND, OR, NOT}`
  circuit of AND/OR depth at most `d` with at most `n * 2 ^ (n ^ (1 / (d - 1)))` AND/OR gates.
* `CslibFrontier.Computability.Circuit.Boolean.parity_depth_d_upper_bound_all`: uniform bound
  `2 * n * 2 ^ (n ^ (1 / (d - 1)))` holding for all `d ≥ 2` and `n ≥ 1`.
* `CslibFrontier.Computability.Circuit.Boolean.parity_log_depth_add_one_linear_size`: unbounded
  `{AND, OR, NOT}` circuit of AND/OR depth `≤ ⌈log₂ n⌉ + 1` and `≤ 4 n - 5` AND/OR gates.
* `CslibFrontier.Computability.Circuit.Boolean.parity_deMorgan_log_depth_linear_size`: fan-in-2
  De Morgan circuit of binary depth `≤ 2 ⌈log₂ n⌉`, `3 (n - 1)` binary gates, and `4 (n - 1)`
  total gates.
* `CslibFrontier.Computability.Circuit.Boolean.parity_xor_basis_log_depth_linear_size`: binary
  XOR circuit of depth `≤ ⌈log₂ n⌉` and `n - 1` gates.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Amortized depth-`d` alternating parity circuits -/

private def evalWireList (op : AltOp) {n g : ℕ} (p : Program Unbounded.signature n g)
    (ws : List (Wire n g)) (x : BitString n) : Bool :=
  match op with
  | .and => ws.all fun w => p.trace Unbounded.interpretation x w
  | .or => ws.any fun w => p.trace Unbounded.interpretation x w

private theorem wireDepthsWith_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (cost : σ.Op → ℕ) (p : Program σ n g₁) (feed : Fin k → Wire n g₁)
    (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireDepthsWith cost (w.castAdd g₂) = p.wireDepthsWith cost w :=
  Program.trace_append_castAdd p feed (depthInterpretation cost) (fun _ => 0) q w

private theorem wireDepthsWith_append_appendedWire_input {σ : Signature} {n g₁ g₂ : ℕ}
    (cost : σ.Op → ℕ) (p : Program σ n g₁) (q : Program σ n g₂) (w : Wire n g₂) :
    (p.append Wire.input q).wireDepthsWith cost (Program.appendedWire Wire.input w) =
      q.wireDepthsWith cost w :=
  Program.trace_append_appendedWire p Wire.input (depthInterpretation cost) (fun _ => 0) q w

private theorem evalWireList_append_castAdd {n g₁ g₂ : ℕ} (op : AltOp)
    (p : Program Unbounded.signature n g₁) (q : Program Unbounded.signature n g₂)
    (ws : List (Wire n g₁)) (x : BitString n) :
    evalWireList op (p.append Wire.input q) (ws.map (Wire.castAdd g₂)) x =
      evalWireList op p ws x := by
  cases op <;>
    simp [evalWireList, List.all_map, List.any_map, Function.comp_def, Program.trace_append_castAdd]

private theorem evalWireList_append_appendedWire {n g₁ g₂ : ℕ} (op : AltOp)
    (p : Program Unbounded.signature n g₁) (q : Program Unbounded.signature n g₂)
    (ws : List (Wire n g₂)) (x : BitString n) :
    evalWireList op (p.append Wire.input q) (ws.map (Program.appendedWire Wire.input)) x =
      evalWireList op q ws x := by
  cases op <;>
    simp [evalWireList, List.all_map, List.any_map, Function.comp_def,
      Program.trace_append_appendedWire]

/-- Appending one unbounded AND or OR gate over `ws : List (Wire n g)`. -/
private def gateOfWireList {n g : ℕ} (op : AltOp) (ws : List (Wire n g)) :
    Line Unbounded.signature n g :=
  match op with
  | .and => ⟨.and ws.length, fun j => ws.get j⟩
  | .or => ⟨.or ws.length, fun j => ws.get j⟩

private theorem trace_gateOfWireList {n g : ℕ} (p : Program Unbounded.signature n g)
    (op : AltOp) (ws : List (Wire n g)) (x : BitString n) :
    (p.gate (gateOfWireList op ws)).trace Unbounded.interpretation x (.gate (Fin.last g)) =
      evalWireList op p ws x := by
  rw [Program.trace_gate_last, Bool.eq_iff_iff]
  cases op
  · simp only [gateOfWireList, Unbounded.interpretation_and, evalWireList,
      decide_eq_true_iff, List.all_eq_true]
    exact ⟨fun h w hw => by obtain ⟨j, rfl⟩ := List.get_of_mem hw; exact h j,
      fun h j => h _ (List.get_mem ws j)⟩
  · simp only [gateOfWireList, Unbounded.interpretation_or, evalWireList,
      decide_eq_true_iff, List.any_eq_true]
    exact ⟨fun ⟨j, hj⟩ => ⟨_, List.get_mem ws j, hj⟩,
      fun ⟨w, hw, hwx⟩ => by obtain ⟨j, rfl⟩ := List.get_of_mem hw; exact ⟨j, hwx⟩⟩

private theorem wireDepthsWith_gateOfWireList {n g h : ℕ} (p : Program Unbounded.signature n g)
    (op : AltOp) (ws : List (Wire n g))
    (hws : ∀ w ∈ ws, p.wireDepthsWith Unbounded.andOrCost w ≤ h) :
    (p.gate (gateOfWireList op ws)).wireDepthsWith Unbounded.andOrCost (.gate (Fin.last g)) ≤
      h + 1 := by
  rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
  have hcost : Unbounded.andOrCost (gateOfWireList op ws).op = 1 := by cases op <;> rfl
  rw [hcost]
  refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
  cases op <;> exact hws _ (List.get_mem ws j)

/-- Append a list of AND/OR gates, each reading only wires from the base program `p`, threading
the base wire cast `Wire.castAdd`. -/
private theorem exists_append_gateList_cast {n g h : ℕ} (p : Program Unbounded.signature n g)
    (op : AltOp) (ls : List (List (Wire n g)))
    (hls : ∀ ws ∈ ls, ∀ w ∈ ws, p.wireDepthsWith Unbounded.andOrCost w ≤ h) :
    ∃ (p' : Program Unbounded.signature n (g + ls.length))
      (out : List (Wire n (g + ls.length))),
      p'.cost Unbounded.andOrCost = p.cost Unbounded.andOrCost + ls.length ∧
      (∀ w : Wire n g, p'.wireDepthsWith Unbounded.andOrCost (w.castAdd ls.length) =
        p.wireDepthsWith Unbounded.andOrCost w) ∧
      (∀ x (w : Wire n g), p'.trace Unbounded.interpretation x (w.castAdd ls.length) =
        p.trace Unbounded.interpretation x w) ∧
      (∀ w ∈ out, p'.wireDepthsWith Unbounded.andOrCost w ≤ h + 1) ∧
      (∀ x, out.map (p'.trace Unbounded.interpretation x) = ls.map (evalWireList op p · x)) := by
  induction ls with
  | nil =>
    refine ⟨p, [], by simp, fun w => by cases w <;> rfl, fun x w => by cases w <;> rfl,
      fun _ h => by simp at h, fun _ => rfl⟩
  | cons ws rest ih =>
    obtain ⟨p', out, hcost, hdep_cast, htr_cast, hdep_out, hmap⟩ :=
      ih fun u hu => hls u (List.mem_cons_of_mem _ hu)
    let ws' : List (Wire n (g + rest.length)) := ws.map (Wire.castAdd rest.length)
    let line : Line Unbounded.signature n (g + rest.length) := gateOfWireList op ws'
    let p'' : Program Unbounded.signature n (g + (rest.length + 1)) := p'.gate line
    let out'' : List (Wire n (g + (rest.length + 1))) :=
      (.gate (Fin.last (g + rest.length))) :: out.map Wire.castSucc
    refine ⟨p'', out'', ?_, ?_, ?_, ?_, ?_⟩
    · have hc : Unbounded.andOrCost line.op = 1 := by cases op <;> rfl
      simp only [p'', Program.cost_gate, hc, hcost, List.length_cons]
      omega
    · intro w
      have h1 := Program.wireDepthsWith_gate_castSucc Unbounded.andOrCost p' line
        (w.castAdd rest.length)
      have hwcast : (w.castAdd rest.length).castSucc = w.castAdd (rest.length + 1) := by
        cases w <;> rfl
      rw [hwcast] at h1
      exact h1.trans (hdep_cast w)
    · intro x w
      have h1 := Program.trace_gate_castSucc p' line Unbounded.interpretation x
        (w.castAdd rest.length)
      have hwcast : (w.castAdd rest.length).castSucc = w.castAdd (rest.length + 1) := by
        cases w <;> rfl
      rw [hwcast] at h1
      exact h1.trans (htr_cast x w)
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw'
      · refine wireDepthsWith_gateOfWireList p' op ws' fun u hu => ?_
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hu
        rw [hdep_cast w₀]
        exact hls ws List.mem_cons_self w₀ hw₀
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw'
        rw [Program.wireDepthsWith_gate_castSucc]
        exact (hdep_out u hu)
    · intro x
      simp only [out'', List.map_cons, List.map_map, Function.comp_def]
      congr 1
      · rw [trace_gateOfWireList]
        cases op <;>
          simp [ws', evalWireList, List.all_map, List.any_map, Function.comp_def, htr_cast]
      · have hrest : out.map (fun w => p''.trace Unbounded.interpretation x w.castSucc) =
            out.map (p'.trace Unbounded.interpretation x) :=
          List.map_congr_left fun w _ =>
            Program.trace_gate_castSucc p' line Unbounded.interpretation x w
        exact hrest.trans (hmap x)

/-- Amortized tree inequality: `(k - 1) * 2 ^ r ≤ (r - 1) * 2 ^ k` for `2 ≤ r ≤ k`. -/
private theorem mul_two_pow_le_of_le {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    (k - 1) * 2 ^ r ≤ (r - 1) * 2 ^ k := by
  induction hrk with
  | refl => exact le_rfl
  | @step m hrm ih =>
    have hm : 2 ≤ m := hr.trans hrm
    calc ((m + 1) - 1) * 2 ^ r = m * 2 ^ r := by simp
      _ ≤ 2 * (m - 1) * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((m - 1) * 2 ^ r) := by ring
      _ ≤ 2 * ((r - 1) * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = (r - 1) * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Partition any `Finset (Fin n)` of size `2 ≤ #S ≤ k * q` (`k ≥ 2, q ≥ 1`) into `2 ≤ r ≤ k`
disjoint nonempty subsets of size at most `q`. -/
private theorem exists_balanced_partition {n : ℕ} :
    ∀ (k : ℕ), 2 ≤ k → ∀ (q : ℕ), 1 ≤ q → ∀ (S : Finset (Fin n)), 2 ≤ #S → #S ≤ k * q →
      ∃ Bs : List (Finset (Fin n)),
        2 ≤ Bs.length ∧ Bs.length ≤ k ∧
        (∀ B ∈ Bs, 1 ≤ #B ∧ #B ≤ q) ∧
        (Bs.map Finset.card).sum = #S ∧
        ∀ x, (Bs.map (fun B => parityOn B x)).foldr xor false = parityOn S x := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with hk2 | hk3
    · have hk1 : k = 1 := by omega
      subst hk1
      intro q hq S hS2 hS2q
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := #S / 2) (by omega)
      have hsdiff : #(S \ A) = #S - #A := Finset.card_sdiff_of_subset hAS
      refine ⟨[A, S \ A], by simp, by simp, fun B hB => ?_, ?_, fun x => ?_⟩
      · rcases List.mem_cons.1 hB with rfl | hB'
        · omega
        · rw [List.mem_singleton.1 hB', hsdiff]; omega
      · simp [hsdiff]; omega
      · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        have hdisj : Disjoint A (S \ A) := Finset.disjoint_sdiff
        have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hAS
        rw [← parityOn_union hdisj, hunion]
    · have hk2 : 2 ≤ k := by omega
      intro q hq S hS2 hSkq
      by_cases hle : #S ≤ k * q
      · obtain ⟨Bs, h2, hlen, hB, hsum, hpar⟩ := ih hk2 q hq S hS2 hle
        exact ⟨Bs, h2, by omega, hB, hsum, hpar⟩
      · have hqlt : q < #S := by nlinarith
        obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := q) hqlt.le
        have hsdiff_card : #(S \ A) = #S - q := by
          rw [Finset.card_sdiff_of_subset hAS, hAcard]
        have h2q_le : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk2
        have hkq_add : (k + 1) * q = k * q + q := by ring
        have hsdiff2 : 2 ≤ #(S \ A) := by omega
        have hsdiff_le : #(S \ A) ≤ k * q := by omega
        obtain ⟨Bs', h2, hlen, hB, hsum, hpar⟩ := ih hk2 q hq (S \ A) hsdiff2 hsdiff_le
        refine ⟨A :: Bs', by simp; omega, by simp; omega, fun B hB' => ?_, ?_, fun x => ?_⟩
        · rcases List.mem_cons.1 hB' with rfl | hmem
          · omega
          · exact hB B hmem
        · simp only [List.map_cons, List.sum_cons, hsum, hsdiff_card, hAcard]; omega
        · simp only [List.map_cons, List.foldr_cons, hpar x]
          have hdisj : Disjoint A (S \ A) := Finset.disjoint_sdiff
          have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hAS
          rw [← parityOn_union hdisj, hunion]

/-- Combine a list of programs with `(pos, neg)` wire lists into a single shared program. -/
private theorem exists_combine_parity_blocks {n h : ℕ} (op : AltOp) (Bs : List (Finset (Fin n)))
    (hBs : ∀ B ∈ Bs, ∃ (g : ℕ) (p : Program Unbounded.signature n g) (pos neg : List (Wire n g)),
      (∀ w ∈ pos, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
      (∀ w ∈ neg, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
      (∀ x, evalWireList op p pos x = parityOn B x) ∧
      (∀ x, evalWireList op p neg x = !parityOn B x))
    (costBound : Finset (Fin n) → ℕ)
    (hBsCost : ∀ B ∈ Bs, ∃ (g : ℕ) (p : Program Unbounded.signature n g)
      (pos neg : List (Wire n g)),
      p.cost Unbounded.andOrCost ≤ costBound B ∧
      (∀ w ∈ pos, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
      (∀ w ∈ neg, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
      (∀ x, evalWireList op p pos x = parityOn B x) ∧
      (∀ x, evalWireList op p neg x = !parityOn B x)) :
    ∃ (g : ℕ) (p : Program Unbounded.signature n g)
      (blocks : List (List (Wire n g) × List (Wire n g))),
      blocks.length = Bs.length ∧
      p.cost Unbounded.andOrCost ≤ (Bs.map costBound).sum ∧
      (∀ blk ∈ blocks,
        (∀ w ∈ blk.1, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
        (∀ w ∈ blk.2, p.wireDepthsWith Unbounded.andOrCost w ≤ h)) ∧
      (∀ x, blocks.map (fun blk => evalWireList op p blk.1 x) = Bs.map (parityOn · x)) ∧
      (∀ x, blocks.map (fun blk => evalWireList op p blk.2 x) =
        Bs.map (fun B => !parityOn B x)) := by
  induction Bs with
  | nil =>
    exact ⟨0, Program.empty, [], rfl, by simp, fun _ h => by simp at h, fun _ => rfl, fun _ => rfl⟩
  | cons B rest ih =>
    obtain ⟨g₁, p₁, pos₁, neg₁, hc₁, hd₁p, hd₁n, he₁p, he₁n⟩ := hBsCost B List.mem_cons_self
    obtain ⟨g₂, p₂, blks₂, hlen₂, hc₂, hd₂, he₂p, he₂n⟩ := ih
      (fun B' hB' => hBs B' (List.mem_cons_of_mem _ hB'))
      (fun B' hB' => hBsCost B' (List.mem_cons_of_mem _ hB'))
    let P : Program Unbounded.signature n (g₁ + g₂) := p₁.append Wire.input p₂
    let blk₁ : List (Wire n (g₁ + g₂)) × List (Wire n (g₁ + g₂)) :=
      (pos₁.map (Wire.castAdd g₂), neg₁.map (Wire.castAdd g₂))
    let blks₂' : List (List (Wire n (g₁ + g₂)) × List (Wire n (g₁ + g₂))) := blks₂.map fun blk =>
      (blk.1.map (Program.appendedWire (g₁ := g₁) (g₂ := g₂) Wire.input),
        blk.2.map (Program.appendedWire (g₁ := g₁) (g₂ := g₂) Wire.input))
    refine ⟨g₁ + g₂, P, blk₁ :: blks₂', by simp [blks₂', hlen₂], ?_, ?_, ?_, ?_⟩
    · simp only [P, Program.cost_append, List.map_cons, List.sum_cons]
      omega
    · intro blk hblk
      rcases List.mem_cons.1 hblk with rfl | hmem
      · constructor <;> intro w hw
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
          rw [wireDepthsWith_append_castAdd]; exact hd₁p u hu
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
          rw [wireDepthsWith_append_castAdd]; exact hd₁n u hu
      · obtain ⟨blk₀, hblk₀, rfl⟩ := List.mem_map.1 hmem
        constructor <;> intro w hw
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
          rw [wireDepthsWith_append_appendedWire_input]; exact (hd₂ blk₀ hblk₀).1 u hu
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
          rw [wireDepthsWith_append_appendedWire_input]; exact (hd₂ blk₀ hblk₀).2 u hu
    · intro x
      simp only [P, List.map_cons, blk₁, blks₂', List.map_map, Function.comp_def,
        evalWireList_append_castAdd, evalWireList_append_appendedWire, he₁p x]
      exact congrArg (parityOn B x :: ·) (he₂p x)
    · intro x
      simp only [P, List.map_cons, blk₁, blks₂', List.map_map, Function.comp_def,
        evalWireList_append_castAdd, evalWireList_append_appendedWire, he₁n x]
      exact congrArg (fun l => (!parityOn B x) :: l) (he₂n x)

/-- All Boolean assignments to `r` coordinates with a target parity (`2^(r-1)` for `r ≥ 1`). -/
private def parityAssignments (r : ℕ) (target : Bool) : List (List Bool) :=
  match r with
  | 0 => if target = false then [[]] else []
  | r + 1 =>
    (parityAssignments r target).map (false :: ·) ++
      (parityAssignments r (!target)).map (true :: ·)

private theorem length_parityAssignments {r : ℕ} (hr : 1 ≤ r) (target : Bool) :
    (parityAssignments r target).length = 2 ^ (r - 1) := by
  induction r generalizing target with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => cases target <;> rfl
    | succ r =>
      rw [parityAssignments, List.length_append, List.length_map, List.length_map,
        ih (by omega) target, ih (by omega) (!target)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      omega

private theorem mem_parityAssignments {r : ℕ} {target : Bool} {a : List Bool} :
    a ∈ parityAssignments r target ↔ a.length = r ∧ a.foldr xor false = target := by
  induction r generalizing target a with
  | zero =>
    cases target <;> cases a <;> simp [parityAssignments]
  | succ r ih =>
    simp only [parityAssignments, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨rest, hrest, rfl⟩ | ⟨rest, hrest, rfl⟩)
      · obtain ⟨hlen, hfold⟩ := ih.1 hrest
        exact ⟨by simp [hlen], by simp [hfold]⟩
      · obtain ⟨hlen, hfold⟩ := ih.1 hrest
        exact ⟨by simp [hlen], by simp [hfold]⟩
    · rintro ⟨hlen, hfold⟩
      cases a with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.foldr_cons] at hfold
        cases b
        · exact Or.inl ⟨rest, ih.2 ⟨hlen, by simpa using hfold⟩, rfl⟩
        · refine Or.inr ⟨rest, ih.2 ⟨hlen, ?_⟩, rfl⟩
          cases hrf : rest.foldr xor false <;> cases target <;> simp_all

/-- Select wires for one minterm/maxterm of `blocks` according to assignment `a : List Bool`. -/
private def selectBlockWires {n g : ℕ} (pol : Bool)
    (blocks : List (List (Wire n g) × List (Wire n g))) (a : List Bool) : List (Wire n g) :=
  (blocks.zip a).flatMap fun p => if p.2 == pol then p.1.1 else p.1.2

private theorem selectBlockWires_mem {n g : ℕ} (pol : Bool)
    (blocks : List (List (Wire n g) × List (Wire n g))) (a : List Bool) {w : Wire n g}
    (hw : w ∈ selectBlockWires pol blocks a) :
    ∃ blk ∈ blocks, w ∈ blk.1 ∨ w ∈ blk.2 := by
  obtain ⟨⟨blk, b⟩, hmem, hwb⟩ := List.mem_flatMap.1 hw
  refine ⟨blk, (List.of_mem_zip hmem).1, ?_⟩
  by_cases h : (b == pol) = true
  · simp only [h, ↓reduceIte] at hwb; exact Or.inl hwb
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hwb; exact Or.inr hwb

private theorem evalWireList_selectBlockWires_and {n g : ℕ} (p : Program Unbounded.signature n g)
    (blocks : List (List (Wire n g) × List (Wire n g))) (a : List Bool) (x : BitString n)
    (hlen : a.length = blocks.length)
    (hneg : ∀ blk ∈ blocks, evalWireList .and p blk.2 x = !evalWireList .and p blk.1 x) :
    evalWireList .and p (selectBlockWires true blocks a) x =
      decide (blocks.map (fun blk => evalWireList .and p blk.1 x) = a) := by
  induction blocks generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons blk rest ih =>
    cases a with
    | nil => simp at hlen
    | cons b arest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hsel : selectBlockWires true (blk :: rest) (b :: arest) =
          (if b == true then blk.1 else blk.2) ++ selectBlockWires true rest arest := rfl
      rw [hsel]
      simp only [evalWireList, List.all_append, List.map_cons]
      have hrest := ih arest hlen fun u hu => hneg u (List.mem_cons_of_mem _ hu)
      simp only [evalWireList] at hrest
      rw [hrest]
      have hblk_neg := hneg blk List.mem_cons_self
      simp only [evalWireList] at hblk_neg
      rw [Bool.eq_iff_iff]
      by_cases heq :
          rest.map (fun blk => blk.1.all fun w => p.trace Unbounded.interpretation x w) = arest <;>
        cases b <;> cases h1 : blk.1.all (fun w => p.trace Unbounded.interpretation x w) <;>
        simp [hblk_neg, h1, heq]

private theorem evalWireList_selectBlockWires_or {n g : ℕ} (p : Program Unbounded.signature n g)
    (blocks : List (List (Wire n g) × List (Wire n g))) (a : List Bool) (x : BitString n)
    (hlen : a.length = blocks.length)
    (hneg : ∀ blk ∈ blocks, evalWireList .or p blk.2 x = !evalWireList .or p blk.1 x) :
    evalWireList .or p (selectBlockWires false blocks a) x =
      decide (blocks.map (fun blk => evalWireList .or p blk.1 x) ≠ a) := by
  induction blocks generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons blk rest ih =>
    cases a with
    | nil => simp at hlen
    | cons b arest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hsel : selectBlockWires false (blk :: rest) (b :: arest) =
          (if b == false then blk.1 else blk.2) ++ selectBlockWires false rest arest := rfl
      rw [hsel]
      simp only [evalWireList, List.any_append, List.map_cons]
      have hrest := ih arest hlen fun u hu => hneg u (List.mem_cons_of_mem _ hu)
      simp only [evalWireList] at hrest
      rw [hrest]
      have hblk_neg := hneg blk List.mem_cons_self
      simp only [evalWireList] at hblk_neg
      rw [Bool.eq_iff_iff]
      by_cases heq :
          rest.map (fun blk => blk.1.any fun w => p.trace Unbounded.interpretation x w) = arest <;>
        cases b <;> cases h1 : blk.1.any (fun w => p.trace Unbounded.interpretation x w) <;>
        simp [hblk_neg, h1, heq]

/-- Inductive parity wire-list construction: for `k ≥ 2`, height `h`, polarity `op`, and nonempty
`S : Finset (Fin n)` with `#S ≤ k ^ h`, there is a program computing `(parityOn S, !parityOn S)`
as `op`-wire-lists of AND/OR depth `≤ h` with `(k - 1) * andOrCost ≤ (#S - 1) * 2 ^ k`. -/
private theorem exists_parity_wireLists {n k : ℕ} (hk : 2 ≤ k) :
    ∀ (h : ℕ) (op : AltOp) (S : Finset (Fin n)), 1 ≤ #S → #S ≤ k ^ h →
      ∃ (g : ℕ) (p : Program Unbounded.signature n g) (pos neg : List (Wire n g)),
        (k - 1) * p.cost Unbounded.andOrCost ≤ (#S - 1) * 2 ^ k ∧
        (∀ w ∈ pos, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
        (∀ w ∈ neg, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
        (∀ x, evalWireList op p pos x = parityOn S x) ∧
        (∀ x, evalWireList op p neg x = !parityOn S x) := by
  intro h
  induction h with
  | zero =>
    intro op S hS1 hS1'
    have hcard : #S = 1 := by simp at hS1'; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
    let p : Program Unbounded.signature n 1 :=
      Program.empty.gate ⟨.not, fun _ => .input i⟩
    refine ⟨1, p, [.input i], [.gate (Fin.last 0)], by simp [p, Unbounded.andOrCost],
      fun w hw => ?_, fun w hw => ?_, fun x => ?_, fun x => ?_⟩
    · rw [List.mem_singleton.1 hw]; simp
    · rw [List.mem_singleton.1 hw, Program.wireDepthsWith_gateWire,
        Program.depthsWith_gate_last, Line.depthWith_eq_sup]
      simp [Unbounded.andOrCost]
    · cases op <;> simp [evalWireList, parityOn_singleton, p]
    · have htr : p.trace Unbounded.interpretation x (.gate (Fin.last 0)) = !x i := by
        rw [Program.trace_gate_last]; rfl
      cases op <;> simp only [evalWireList, parityOn_singleton, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, Bool.and_true, Bool.or_false, htr]
  | succ h ih =>
    intro op S hS1 hSkh
    by_cases hcard1 : #S = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1
      let p : Program Unbounded.signature n 1 :=
        Program.empty.gate ⟨.not, fun _ => .input i⟩
      refine ⟨1, p, [.input i], [.gate (Fin.last 0)], by simp [p, Unbounded.andOrCost],
        fun w hw => ?_, fun w hw => ?_, fun x => ?_, fun x => ?_⟩
      · rw [List.mem_singleton.1 hw]; simp
      · rw [List.mem_singleton.1 hw, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        simp [Unbounded.andOrCost]
      · cases op <;> simp [evalWireList, parityOn_singleton, p]
      · have htr : p.trace Unbounded.interpretation x (.gate (Fin.last 0)) = !x i := by
          rw [Program.trace_gate_last]; rfl
        cases op <;> simp only [evalWireList, parityOn_singleton, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.and_true, Bool.or_false, htr]
    · have hS2 : 2 ≤ #S := by omega
      have hq1 : 1 ≤ k ^ h := Nat.one_le_pow h k (by omega)
      have hSkq : #S ≤ k * k ^ h := by rwa [← pow_succ']
      obtain ⟨Bs, hBs2, hBsk, hBcard, hBsum, hBpar⟩ :=
        exists_balanced_partition k hk (k ^ h) hq1 S hS2 hSkq
      -- Combine child programs for `op.dual`
      have hchild : ∀ B ∈ Bs, ∃ (g : ℕ) (p : Program Unbounded.signature n g)
          (pos neg : List (Wire n g)),
          p.cost Unbounded.andOrCost ≤ (#B - 1) * 2 ^ k / (k - 1) ∧
          (∀ w ∈ pos, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
          (∀ w ∈ neg, p.wireDepthsWith Unbounded.andOrCost w ≤ h) ∧
          (∀ x, evalWireList op.dual p pos x = parityOn B x) ∧
          (∀ x, evalWireList op.dual p neg x = !parityOn B x) := by
        intro B hB
        obtain ⟨g, p, pos, neg, hcost, hdp, hdn, hep, hen⟩ :=
          ih op.dual B (hBcard B hB).1 (hBcard B hB).2
        refine ⟨g, p, pos, neg, ?_, hdp, hdn, hep, hen⟩
        exact (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [Nat.mul_comm])
      obtain ⟨g, p, blks, hblks_len, hcost_p, hdep_blks, heval_p, heval_n⟩ :=
        exists_combine_parity_blocks op.dual Bs
          (fun B hB =>
            let ⟨g, p, pos, neg, _, a, b, c, d⟩ := hchild B hB
            ⟨g, p, pos, neg, a, b, c, d⟩)
          (fun B => (#B - 1) * 2 ^ k / (k - 1)) hchild
      set r : ℕ := Bs.length
      -- Append the `2^(r-1)` positive gates and `2^(r-1)` negative gates of type `op.dual`
      let pol : Bool := match op with | .or => true | .and => false
      let posAs : List (List Bool) :=
        parityAssignments r (match op with | .or => true | .and => false)
      let negAs : List (List Bool) :=
        parityAssignments r (match op with | .or => false | .and => true)
      let lsPos : List (List (Wire n g)) := posAs.map (selectBlockWires pol blks)
      let lsNeg : List (List (Wire n g)) := negAs.map (selectBlockWires pol blks)
      have hls_dep : ∀ ws ∈ lsPos ++ lsNeg, ∀ w ∈ ws,
          p.wireDepthsWith Unbounded.andOrCost w ≤ h := by
        intro ws hws w hw
        have hws' : ∃ a, ws = selectBlockWires pol blks a := by
          rcases List.mem_append.1 hws with h1 | h2
          · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1; exact ⟨a, rfl⟩
          · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h2; exact ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := hws'
        obtain ⟨blk, hblk, hmem⟩ := selectBlockWires_mem pol blks a hw
        rcases hmem with h1 | h2
        · exact (hdep_blks blk hblk).1 w h1
        · exact (hdep_blks blk hblk).2 w h2
      obtain ⟨p', outAll, hcost_p', -, -, hdep_out, hmap_out⟩ :=
        exists_append_gateList_cast p op.dual (lsPos ++ lsNeg) hls_dep
      let posOut : List (Wire n (g + (lsPos ++ lsNeg).length)) := outAll.take lsPos.length
      let negOut : List (Wire n (g + (lsPos ++ lsNeg).length)) := outAll.drop lsPos.length
      have hlen_pos : lsPos.length = 2 ^ (r - 1) := by
        simp only [lsPos, List.length_map, posAs]
        exact length_parityAssignments (by omega) _
      have hlen_neg : lsNeg.length = 2 ^ (r - 1) := by
        simp only [lsNeg, List.length_map, negAs]
        exact length_parityAssignments (by omega) _
      have hlen_tot : (lsPos ++ lsNeg).length = 2 ^ r := by
        rw [List.length_append, hlen_pos, hlen_neg]
        have : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1, pow_succ']
          omega
        omega
      -- Amortized cost bound
      have hcost_bound : (k - 1) * p'.cost Unbounded.andOrCost ≤ (#S - 1) * 2 ^ k := by
        have hsum_child : (k - 1) * p.cost Unbounded.andOrCost ≤ (#S - r) * 2 ^ k := by
          have hstep : (k - 1) * (Bs.map fun B => (#B - 1) * 2 ^ k / (k - 1)).sum ≤
              (Bs.map fun B => (#B - 1) * 2 ^ k).sum := by
            clear * - hk
            induction Bs with
            | nil => simp
            | cons B rest ihB =>
              simp only [List.map_cons, List.sum_cons, Nat.mul_add]
              exact Nat.add_le_add (Nat.mul_div_le _ _) ihB
          have hcard_sum : (Bs.map fun B => (#B - 1) * 2 ^ k).sum = (#S - r) * 2 ^ k := by
            have h1 : (Bs.map fun B => #B - 1).sum = #S - r := by
              have : (Bs.map fun B => #B - 1).sum + Bs.length = (Bs.map Finset.card).sum := by
                clear * - hBcard
                induction Bs with
                | nil => simp
                | cons B rest ihB =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have h1 := (hBcard B List.mem_cons_self).1
                  have h2 := ihB fun B' hB' => hBcard B' (List.mem_cons_of_mem _ hB')
                  omega
              omega
            have h2 : (Bs.map fun B => (#B - 1) * 2 ^ k).sum =
                (Bs.map fun B => #B - 1).sum * 2 ^ k := by
              clear * -
              induction Bs with
              | nil => simp
              | cons B rest ihB => simp [Nat.add_mul, ihB]
            rw [h2, h1]
          exact (Nat.mul_le_mul_left (k - 1) hcost_p).trans (hstep.trans hcard_sum.le)
        have hnode : (k - 1) * 2 ^ r ≤ (r - 1) * 2 ^ k := mul_two_pow_le_of_le hBs2 hBsk
        rw [hcost_p', hlen_tot, Nat.mul_add]
        have hrS : r ≤ #S := by
          have : Bs.length ≤ (Bs.map Finset.card).sum := by
            clear * - hBcard
            induction Bs with
            | nil => simp
            | cons B rest ihB =>
              have h1 := (hBcard B List.mem_cons_self).1
              have h2 := ihB fun B' hB' => hBcard B' (List.mem_cons_of_mem _ hB')
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              omega
          omega
        calc (k - 1) * p.cost Unbounded.andOrCost + (k - 1) * 2 ^ r
            ≤ (#S - r) * 2 ^ k + (r - 1) * 2 ^ k := Nat.add_le_add hsum_child hnode
          _ = (#S - 1) * 2 ^ k := by
              rw [← Nat.add_mul]
              congr 1
              omega
      -- Correctness of `posOut` and `negOut`
      have hmap_pos (x : BitString n) :
          posOut.map (p'.trace Unbounded.interpretation x) =
            lsPos.map (evalWireList op.dual p · x) := by
        have h := congrArg (List.take lsPos.length) (hmap_out x)
        simpa [posOut, List.map_take, List.map_append] using h
      have hmap_neg (x : BitString n) :
          negOut.map (p'.trace Unbounded.interpretation x) =
            lsNeg.map (evalWireList op.dual p · x) := by
        have h := congrArg (List.drop lsPos.length) (hmap_out x)
        simpa [negOut, List.map_drop, List.map_append] using h
      have hneg_blks (x : BitString n) :
          ∀ blk ∈ blks, evalWireList op.dual p blk.2 x = !evalWireList op.dual p blk.1 x := by
        intro blk hblk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
        have hp_j := congrArg (fun l => l[j]?) (heval_p x)
        have hn_j := congrArg (fun l => l[j]?) (heval_n x)
        have hjB : j < Bs.length := by omega
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjB,
          Option.map_some, Option.some.injEq] at hp_j hn_j
        rw [hp_j, hn_j]
      refine ⟨g + (lsPos ++ lsNeg).length, p', posOut, negOut, hcost_bound,
        fun w hw => hdep_out w (List.mem_of_mem_take hw),
        fun w hw => hdep_out w (List.mem_of_mem_drop hw), fun x => ?_, fun x => ?_⟩
      · cases op
        · -- `op = .and`, `op.dual = .or`
          dsimp only [AltOp.dual] at heval_p hneg_blks hmap_pos
          have hall_eq : evalWireList .and p' posOut x =
              (posOut.map (p'.trace Unbounded.interpretation x)).all id := by
            simp [evalWireList, List.all_map]
          rw [hall_eq, hmap_pos x, Bool.eq_iff_iff, List.all_eq_true]
          simp only [lsPos, posAs, pol, List.mem_map, id_eq, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          constructor
          · intro hall
            by_contra hpar
            have hpf : parityOn S x = false := Bool.eq_false_iff.2 hpar
            set vec := blks.map fun blk => evalWireList .or p blk.1 x
            have hvec_mem : vec ∈ parityAssignments r false := mem_parityAssignments.2
              ⟨by simp [vec, hblks_len, r],
                by rw [show vec = Bs.map (parityOn · x) from heval_p x, hBpar x, hpf]⟩
            have htrue := hall vec hvec_mem
            rw [evalWireList_selectBlockWires_or p blks vec x (by simp [vec])
              (hneg_blks x)] at htrue
            simp [vec] at htrue
          · intro hpt a ha
            obtain ⟨halen, hafold⟩ := mem_parityAssignments.1 ha
            rw [evalWireList_selectBlockWires_or p blks a x (by omega) (hneg_blks x),
              decide_eq_true_iff]
            intro heq
            have hvec : Bs.map (parityOn · x) = a := (heval_p x).symm.trans heq
            have h1 := hBpar x
            rw [hvec, hafold, hpt] at h1
            exact Bool.noConfusion h1
        · -- `op = .or`, `op.dual = .and`
          dsimp only [AltOp.dual] at heval_p hneg_blks hmap_pos
          have hany_eq : evalWireList .or p' posOut x =
              (posOut.map (p'.trace Unbounded.interpretation x)).any id := by
            simp [evalWireList, List.any_map]
          rw [hany_eq, hmap_pos x, Bool.eq_iff_iff, List.any_eq_true]
          simp only [lsPos, posAs, pol, List.mem_map, id_eq]
          constructor
          · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, htrue⟩
            obtain ⟨halen, hafold⟩ := mem_parityAssignments.1 ha
            rw [evalWireList_selectBlockWires_and p blks a x (by omega) (hneg_blks x),
              decide_eq_true_iff] at htrue
            have hvec : Bs.map (parityOn · x) = a := (heval_p x).symm.trans htrue
            rw [← hBpar x, hvec, hafold]
          · intro hpt
            set vec := blks.map fun blk => evalWireList .and p blk.1 x
            have hvec_mem : vec ∈ parityAssignments r true := mem_parityAssignments.2
              ⟨by simp [vec, hblks_len, r],
                by rw [show vec = Bs.map (parityOn · x) from heval_p x, hBpar x, hpt]⟩
            refine ⟨true, ⟨selectBlockWires true blks vec, ⟨vec, hvec_mem, rfl⟩, ?_⟩, rfl⟩
            rw [evalWireList_selectBlockWires_and p blks vec x (by simp [vec]) (hneg_blks x)]
            simp [vec]
      · cases op
        · -- `op = .and`, `negOut`
          dsimp only [AltOp.dual] at heval_p hneg_blks hmap_neg
          have hall_eq : evalWireList .and p' negOut x =
              (negOut.map (p'.trace Unbounded.interpretation x)).all id := by
            simp [evalWireList, List.all_map]
          rw [hall_eq, hmap_neg x, Bool.eq_iff_iff, List.all_eq_true]
          simp only [lsNeg, negAs, pol, List.mem_map, id_eq, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          constructor
          · intro hall
            by_contra hpar
            have hpt : parityOn S x = true := by cases h : parityOn S x <;> simp_all
            set vec := blks.map fun blk => evalWireList .or p blk.1 x
            have hvec_mem : vec ∈ parityAssignments r true := mem_parityAssignments.2
              ⟨by simp [vec, hblks_len, r],
                by rw [show vec = Bs.map (parityOn · x) from heval_p x, hBpar x, hpt]⟩
            have htrue := hall vec hvec_mem
            rw [evalWireList_selectBlockWires_or p blks vec x (by simp [vec])
              (hneg_blks x)] at htrue
            simp [vec] at htrue
          · intro hpf a ha
            obtain ⟨halen, hafold⟩ := mem_parityAssignments.1 ha
            rw [evalWireList_selectBlockWires_or p blks a x (by omega) (hneg_blks x),
              decide_eq_true_iff]
            intro heq
            have hvec : Bs.map (parityOn · x) = a := (heval_p x).symm.trans heq
            have h1 := hBpar x
            rw [hvec, hafold] at h1
            rw [← h1] at hpf
            exact Bool.noConfusion hpf
        · -- `op = .or`, `negOut`
          dsimp only [AltOp.dual] at heval_p hneg_blks hmap_neg
          have hany_eq : evalWireList .or p' negOut x =
              (negOut.map (p'.trace Unbounded.interpretation x)).any id := by
            simp [evalWireList, List.any_map]
          rw [hany_eq, hmap_neg x, Bool.eq_iff_iff, List.any_eq_true]
          simp only [lsNeg, negAs, pol, List.mem_map, id_eq]
          constructor
          · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, htrue⟩
            obtain ⟨halen, hafold⟩ := mem_parityAssignments.1 ha
            rw [evalWireList_selectBlockWires_and p blks a x (by omega) (hneg_blks x),
              decide_eq_true_iff] at htrue
            have hvec : Bs.map (parityOn · x) = a := (heval_p x).symm.trans htrue
            rw [← hBpar x, hvec, hafold]
            rfl
          · intro hpf
            have hfalse : parityOn S x = false := by cases h : parityOn S x <;> simp_all
            set vec := blks.map fun blk => evalWireList .and p blk.1 x
            have hvec_mem : vec ∈ parityAssignments r false := mem_parityAssignments.2
              ⟨by simp [vec, hblks_len, r],
                by rw [show vec = Bs.map (parityOn · x) from heval_p x, hBpar x, hfalse]⟩
            refine ⟨true, ⟨selectBlockWires true blks vec, ⟨vec, hvec_mem, rfl⟩, ?_⟩, rfl⟩
            rw [evalWireList_selectBlockWires_and p blks vec x (by simp [vec]) (hneg_blks x)]
            simp [vec]

/-- Root-level depth-`d` parity circuit builder: for `d ≥ 2`, `k ≥ 2`, and `2 ≤ n ≤ k ^ (d - 1)`,
builds a circuit of AND/OR depth `≤ d` with `(k - 1) * andOrCost ≤ (n - 1) * 2 ^ k - (k - 1)`. -/
private theorem exists_parity_circuit_of_pow_ge {n d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hn2 : 2 ≤ n) (hnk : n ≤ k ^ (d - 1)) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (parity n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      (k - 1) * C.program.cost Unbounded.andOrCost + (k - 1) ≤ (n - 1) * 2 ^ k := by
  have hq1 : 1 ≤ k ^ (d - 2) := Nat.one_le_pow (d - 2) k (by omega)
  have hSkq : #(Finset.univ : Finset (Fin n)) ≤ k * k ^ (d - 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    rwa [hd1, pow_succ'] at hnk
  have hS2 : 2 ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hn2
  obtain ⟨Bs, hBs2, hBsk, hBcard, hBsum, hBpar⟩ :=
    exists_balanced_partition k hk (k ^ (d - 2)) hq1 Finset.univ hS2 hSkq
  have hchild : ∀ B ∈ Bs, ∃ (g : ℕ) (p : Program Unbounded.signature n g)
      (pos neg : List (Wire n g)),
      p.cost Unbounded.andOrCost ≤ (#B - 1) * 2 ^ k / (k - 1) ∧
      (∀ w ∈ pos, p.wireDepthsWith Unbounded.andOrCost w ≤ d - 2) ∧
      (∀ w ∈ neg, p.wireDepthsWith Unbounded.andOrCost w ≤ d - 2) ∧
      (∀ x, evalWireList .and p pos x = parityOn B x) ∧
      (∀ x, evalWireList .and p neg x = !parityOn B x) := by
    intro B hB
    obtain ⟨g, p, pos, neg, hcost, hdp, hdn, hep, hen⟩ :=
      exists_parity_wireLists hk (d - 2) .and B (hBcard B hB).1 (hBcard B hB).2
    refine ⟨g, p, pos, neg, (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [Nat.mul_comm]),
      hdp, hdn, hep, hen⟩
  obtain ⟨g, p, blks, hblks_len, hcost_p, hdep_blks, heval_p, heval_n⟩ :=
    exists_combine_parity_blocks .and Bs
      (fun B hB => let ⟨g, p, pos, neg, _, a, b, c, d⟩ := hchild B hB; ⟨g, p, pos, neg, a, b, c, d⟩)
      (fun B => (#B - 1) * 2 ^ k / (k - 1)) hchild
  set r : ℕ := Bs.length
  let posAs : List (List Bool) := parityAssignments r true
  let lsPos : List (List (Wire n g)) := posAs.map (selectBlockWires true blks)
  have hls_dep : ∀ ws ∈ lsPos, ∀ w ∈ ws, p.wireDepthsWith Unbounded.andOrCost w ≤ d - 2 := by
    intro ws hws w hw
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hws
    obtain ⟨blk, hblk, hmem⟩ := selectBlockWires_mem true blks a hw
    rcases hmem with h1 | h2
    · exact (hdep_blks blk hblk).1 w h1
    · exact (hdep_blks blk hblk).2 w h2
  obtain ⟨p', posOut, hcost_p', -, -, hdep_out, hmap_out⟩ :=
    exists_append_gateList_cast p .and lsPos hls_dep
  -- Append one final `.or` gate over `posOut`
  let rootLine := gateOfWireList .or posOut
  let P : Program Unbounded.signature n (g + lsPos.length + 1) := p'.gate rootLine
  let C : Circuit Unbounded.signature n 1 := ⟨P, fun _ => .gate (Fin.last (g + lsPos.length))⟩
  have hneg_blks (x : BitString n) :
      ∀ blk ∈ blks, evalWireList .and p blk.2 x = !evalWireList .and p blk.1 x := by
    intro blk hblk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
    have hp_j := congrArg (fun l => l[j]?) (heval_p x)
    have hn_j := congrArg (fun l => l[j]?) (heval_n x)
    have hjB : j < Bs.length := by omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjB,
      Option.map_some, Option.some.injEq] at hp_j hn_j
    rw [hp_j, hn_j]
  refine ⟨C, fun x => funext fun _ => ?_, ?_, ?_⟩
  · change P.trace Unbounded.interpretation x (.gate (Fin.last _)) = parity n x
    rw [trace_gateOfWireList]
    have hany_eq : evalWireList .or p' posOut x =
        (posOut.map (p'.trace Unbounded.interpretation x)).any id := by
      simp [evalWireList, List.any_map]
    rw [hany_eq, hmap_out x, parity, Bool.eq_iff_iff, List.any_eq_true]
    simp only [lsPos, posAs, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, htrue⟩
      obtain ⟨halen, hafold⟩ := mem_parityAssignments.1 ha
      rw [evalWireList_selectBlockWires_and p blks a x (by omega) (hneg_blks x),
        decide_eq_true_iff] at htrue
      have hvec : Bs.map (parityOn · x) = a := (heval_p x).symm.trans htrue
      rw [← hBpar x, hvec, hafold]
    · intro hpt
      set vec := blks.map fun blk => evalWireList .and p blk.1 x
      have hvec_mem : vec ∈ parityAssignments r true := mem_parityAssignments.2
        ⟨by simp [vec, hblks_len, r],
          by rw [show vec = Bs.map (parityOn · x) from heval_p x, hBpar x, hpt]⟩
      refine ⟨true, ⟨selectBlockWires true blks vec, ⟨vec, hvec_mem, rfl⟩, ?_⟩, rfl⟩
      rw [evalWireList_selectBlockWires_and p blks vec x (by simp [vec]) (hneg_blks x)]
      simp [vec]
  · rw [Circuit.depthWith_le_iff]
    intro _
    exact (wireDepthsWith_gateOfWireList p' .or posOut hdep_out).trans (by omega)
  · have hlen_pos : lsPos.length = 2 ^ (r - 1) := by
      simp only [lsPos, List.length_map, posAs]
      exact length_parityAssignments (by omega) true
    have hroot_cost :
        P.cost Unbounded.andOrCost = p.cost Unbounded.andOrCost + 2 ^ (r - 1) + 1 := by
      simp only [P, Program.cost_gate, rootLine, gateOfWireList, Unbounded.andOrCost_or, hcost_p',
        hlen_pos]
    have h2r_save : 2 ^ (r - 1) + 1 + 1 ≤ 2 ^ r := by
      have hpow : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, pow_succ']
        omega
      have h2ge : 2 ≤ 2 ^ (r - 1) := by
        have : 1 ≤ r - 1 := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) this
      omega
    have hsum_child : (k - 1) * p.cost Unbounded.andOrCost ≤ (n - r) * 2 ^ k := by
      have hstep : (k - 1) * (Bs.map fun B => (#B - 1) * 2 ^ k / (k - 1)).sum ≤
          (Bs.map fun B => (#B - 1) * 2 ^ k).sum := by
        clear * - hk
        induction Bs with
        | nil => simp
        | cons B rest ihB =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_div_le _ _) ihB
      have hcard_sum : (Bs.map fun B => (#B - 1) * 2 ^ k).sum = (n - r) * 2 ^ k := by
        have h1 : (Bs.map fun B => #B - 1).sum = n - r := by
          have : (Bs.map fun B => #B - 1).sum + Bs.length = (Bs.map Finset.card).sum := by
            clear * - hBcard
            induction Bs with
            | nil => simp
            | cons B rest ihB =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have h1 := (hBcard B List.mem_cons_self).1
              have h2 := ihB fun B' hB' => hBcard B' (List.mem_cons_of_mem _ hB')
              omega
          have hcard_univ : #(Finset.univ : Finset (Fin n)) = n := by simp
          omega
        have h2 : (Bs.map fun B => (#B - 1) * 2 ^ k).sum =
            (Bs.map fun B => #B - 1).sum * 2 ^ k := by
          clear * -
          induction Bs with
          | nil => simp
          | cons B rest ihB => simp [Nat.add_mul, ihB]
        rw [h2, h1]
      exact (Nat.mul_le_mul_left (k - 1) hcost_p).trans (hstep.trans hcard_sum.le)
    have hnode : (k - 1) * (2 ^ (r - 1) + 1 + 1) ≤ (r - 1) * 2 ^ k :=
      (Nat.mul_le_mul_left (k - 1) h2r_save).trans (mul_two_pow_le_of_le hBs2 hBsk)
    have hrn : r ≤ n := by
      have : Bs.length ≤ (Bs.map Finset.card).sum := by
        clear * - hBcard
        induction Bs with
        | nil => simp
        | cons B rest ihB =>
          have h1 := (hBcard B List.mem_cons_self).1
          have h2 := ihB fun B' hB' => hBcard B' (List.mem_cons_of_mem _ hB')
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      have hcard_univ : #(Finset.univ : Finset (Fin n)) = n := by simp
      omega
    change (k - 1) * P.cost Unbounded.andOrCost + (k - 1) ≤ (n - 1) * 2 ^ k
    rw [hroot_cost]
    calc (k - 1) * (p.cost Unbounded.andOrCost + 2 ^ (r - 1) + 1) + (k - 1)
        = (k - 1) * p.cost Unbounded.andOrCost + (k - 1) * (2 ^ (r - 1) + 1 + 1) := by ring
      _ ≤ (n - r) * 2 ^ k + (r - 1) * 2 ^ k := Nat.add_le_add hsum_child hnode
      _ = (n - 1) * 2 ^ k := by
          rw [← Nat.add_mul]; congr 1; omega

/-- **Depth-`d` upper bound on `PARITY`**: for every `d ≥ 2` and
every `n ≥ 2 ^ (d - 1)`, `PARITY` on `n` bits is computed by an unbounded fan-in circuit of
AND/OR depth at most `d` with at most `n * 2 ^ (n ^ (1 / (d - 1)))` AND/OR gates. -/
theorem parity_depth_d_upper_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ^ (d - 1) ≤ n) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (parity n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      (C.program.cost Unbounded.andOrCost : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by
  have hd1_ne : d - 1 ≠ 0 := by omega
  set r : ℝ := (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  have hr2 : 2 ≤ r := by
    have h2 : (2 : ℝ) ^ (d - 1) ≤ (n : ℝ) := by exact_mod_cast hn
    have h := Real.rpow_le_rpow (by positivity) h2
      (by positivity : (0 : ℝ) ≤ (((d - 1 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) hd1_ne] at h
  set k : ℕ := Nat.ceil r
  have hk2 : 2 ≤ k := by exact_mod_cast hr2.trans (Nat.le_ceil r)
  have hnk : n ≤ k ^ (d - 1) := by
    have hr_pow : r ^ (d - 1) = (n : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd1_ne
    have hle : (n : ℝ) ≤ (k : ℝ) ^ (d - 1) := by
      rw [← hr_pow]
      exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil r) _
    exact_mod_cast hle
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ (d - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨C, hC, hCd, hcost⟩ := exists_parity_circuit_of_pow_ge hd hk2 hn2 hnk
  refine ⟨C, hC, hCd, ?_⟩
  rcases eq_or_lt_of_le hk2 with hk_eq2 | hk3
  · rw [← hk_eq2] at hcost
    have hcostR : (C.program.cost Unbounded.andOrCost : ℝ) ≤ 4 * (n : ℝ) := by
      have : C.program.cost Unbounded.andOrCost ≤ 4 * n := by omega
      exact_mod_cast this
    have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr2
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    calc (C.program.cost Unbounded.andOrCost : ℝ) ≤ 4 * (n : ℝ) := hcostR
      _ ≤ (2 : ℝ) ^ r * (n : ℝ) := mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg n)
      _ = (n : ℝ) * (2 : ℝ) ^ r := mul_comm _ _
  · have hk3' : 3 ≤ k := by omega
    have hk_sub_lt : ((k - 1 : ℕ) : ℝ) < r := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ r)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hcostR : ((k - 1 : ℕ) : ℝ) * (C.program.cost Unbounded.andOrCost : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have : (k - 1) * C.program.cost Unbounded.andOrCost ≤ (n - 1) * 2 ^ k := by omega
      exact_mod_cast this
    have hk1_ge2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
    have h2pow : (2 : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      have h1 : (2 : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hk1_ge2
      have h2 : (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ]
        ring
      have h3 : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_sub_lt.le
      linarith
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hdiv : (C.program.cost Unbounded.andOrCost : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k / ((k - 1 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    calc (C.program.cost Unbounded.andOrCost : ℝ)
        ≤ ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k / ((k - 1 : ℕ) : ℝ)) := hdiv
      _ ≤ (n : ℝ) * (2 : ℝ) ^ r :=
          mul_le_mul hn1_le h2pow (by positivity) (Nat.cast_nonneg n)

/-- Uniform depth-`d` upper bound on `PARITY` for all `d ≥ 2` and all `n ≥ 1`,
with AND/OR cost at most `2 * n * 2 ^ (n ^ (1 / (d - 1)))`. -/
theorem parity_depth_d_upper_bound_all {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (parity n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      (C.program.cost Unbounded.andOrCost : ℝ) ≤
        2 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by
  by_cases hbig : 2 ^ (d - 1) ≤ n
  · obtain ⟨C, hC, hCd, hcost⟩ := parity_depth_d_upper_bound hd hbig
    refine ⟨C, hC, hCd, hcost.trans ?_⟩
    have hnn : 0 ≤ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by positivity
    linarith
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨Circuit.wiring _ (fun _ => 0), fun x => funext fun _ => ?_, by simp, ?_⟩
      · simp only [Circuit.eval_wiring, Function.comp_apply, single_apply, parity]
        have : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
        rw [this, parityOn_singleton]
      · have h0 : (Circuit.wiring Unbounded.signature (fun _ : Fin 1 => (0 : Fin 1))).program.cost
            Unbounded.andOrCost = 0 := Program.cost_empty _
        rw [h0, Nat.cast_zero]
        positivity
    · have hnk : n ≤ 2 ^ (d - 1) := by omega
      obtain ⟨C, hC, hCd, hcost⟩ := exists_parity_circuit_of_pow_ge hd (k := 2) le_rfl hn2 hnk
      refine ⟨C, hC, hCd, ?_⟩
      have hcostR : (C.program.cost Unbounded.andOrCost : ℝ) ≤ 4 * (n : ℝ) := by
        have : C.program.cost Unbounded.andOrCost ≤ 4 * n := by omega
        exact_mod_cast this
      have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
      have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr1
        simpa using this
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Log-depth linear-size parity circuits across standard bases -/

/-- Over the unbounded `{AND, OR, NOT}` basis, for every `n ≥ 2`, `PAR_n` has an
unbounded `{AND, OR, NOT}` circuit of AND/OR depth at most `⌈log₂ n⌉ + 1` and at most `4 n - 5`
AND/OR gates. -/
theorem parity_log_depth_add_one_linear_size {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (parity n)) ∧
      C.depthWith Unbounded.andOrCost ≤ Nat.clog 2 n + 1 ∧
      C.program.cost Unbounded.andOrCost ≤ 4 * n - 5 := by
  have hd : 2 ≤ Nat.clog 2 n + 1 := by
    have : 1 ≤ Nat.clog 2 n := by
      have h := Nat.le_pow_clog one_lt_two n
      by_contra h0
      have hc0 : Nat.clog 2 n = 0 := by omega
      rw [hc0, pow_zero] at h
      omega
    omega
  have hnk : n ≤ 2 ^ (Nat.clog 2 n + 1 - 1) := by
    simpa using Nat.le_pow_clog one_lt_two n
  obtain ⟨C, hC, hCd, hcost⟩ := exists_parity_circuit_of_pow_ge hd (k := 2) le_rfl hn hnk
  exact ⟨C, hC, hCd, by omega⟩

/-- Depth increase of `Program.appendXor` in De Morgan `binaryCost` (`+ 2`). -/
private theorem wireDepthsWith_appendXor_le {n g h : ℕ}
    (p : Program Boolean.signature n g) (u v : Wire n g)
    (hu : p.wireDepthsWith Boolean.binaryCost u ≤ h)
    (hv : p.wireDepthsWith Boolean.binaryCost v ≤ h) :
    (p.appendXor u v).wireDepthsWith Boolean.binaryCost (.gate (Fin.last (g + 3))) ≤ h + 2 := by
  simp only [Program.appendXor, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
    Line.depthWith_eq_sup, Boolean.binaryCost]
  have h0 : (p.gate ⟨.or, ![u, v]⟩).depthsWith Boolean.binaryCost (Fin.last g) ≤ h + 1 := by
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
    fin_cases j <;> simpa using ‹_›
  have h1 : ((p.gate ⟨.or, ![u, v]⟩).gate ⟨.and, ![u.castSucc, v.castSucc]⟩).depthsWith
      Boolean.binaryCost (Fin.last (g + 1)) ≤ h + 1 := by
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
    fin_cases j
    · simpa [Program.wireDepthsWith_gate_castSucc] using hu
    · simpa [Program.wireDepthsWith_gate_castSucc] using hv
  have h2 : (((p.gate ⟨.or, ![u, v]⟩).gate ⟨.and, ![u.castSucc, v.castSucc]⟩).gate
      ⟨.not, ![Wire.gate (Fin.last (g + 1))]⟩).depthsWith
      Boolean.binaryCost (Fin.last (g + 2)) ≤ h + 1 := by
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    simp only [Boolean.binaryCost, add_zero]
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    simpa [Program.wireDepthsWith_gateWire] using h1
  refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
  fin_cases j
  · change (((p.gate ⟨.or, ![u, v]⟩).gate ⟨.and, ![u.castSucc, v.castSucc]⟩).gate
        ⟨.not, ![Wire.gate (Fin.last (g + 1))]⟩).wireDepthsWith Boolean.binaryCost
        (.gate (Fin.last g).castSucc.castSucc) ≤ h + 1
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_castSucc,
      Program.depthsWith_gate_castSucc]
    exact h0
  · change (((p.gate ⟨.or, ![u, v]⟩).gate ⟨.and, ![u.castSucc, v.castSucc]⟩).gate
        ⟨.not, ![Wire.gate (Fin.last (g + 1))]⟩).wireDepthsWith Boolean.binaryCost
        (.gate (Fin.last (g + 2))) ≤ h + 1
    rw [Program.wireDepthsWith_gateWire]
    exact h2

/-- Balanced De Morgan parity tree: for any nonempty `S` with `#S ≤ 2 ^ h`, computes `parityOn S`
with `4 * (#S - 1)` gates, `3 * (#S - 1)` binary gates, and binary depth `≤ 2 * h`. -/
private theorem exists_deMorgan_balanced_parity {n : ℕ} :
    ∀ (h : ℕ) (S : Finset (Fin n)), 1 ≤ #S → #S ≤ 2 ^ h →
      ∃ (g : ℕ) (p : Program Boolean.signature n g) (w : Wire n g),
        g = 4 * (#S - 1) ∧
        p.cost Boolean.binaryCost = 3 * (#S - 1) ∧
        p.wireDepthsWith Boolean.binaryCost w ≤ 2 * h ∧
        ∀ x, p.trace Boolean.interpretation x w = parityOn S x := by
  intro h
  induction h with
  | zero =>
    intro S hS1 hS1'
    have hcard : #S = 1 := by simp at hS1'; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
    exact ⟨0, Program.empty, .input i, by simp, rfl, by simp,
      fun x => by simp [Program.trace, parityOn_singleton]⟩
  | succ h ih =>
    intro S hS1 hS2h
    by_cases hcard1 : #S = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1
      exact ⟨0, Program.empty, .input i, by simp, rfl, by simp,
        fun x => by simp [Program.trace, parityOn_singleton]⟩
    · obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := #S / 2) (by omega)
      have hBcard : #(S \ A) = #S - #S / 2 := by
        rw [Finset.card_sdiff_of_subset hAS, hAcard]
      have hA1 : 1 ≤ #A := by omega
      have hAh : #A ≤ 2 ^ h := by rw [pow_succ'] at hS2h; omega
      have hB1 : 1 ≤ #(S \ A) := by omega
      have hBh : #(S \ A) ≤ 2 ^ h := by rw [pow_succ'] at hS2h; omega
      obtain ⟨g₁, p₁, w₁, hg₁, hc₁, hd₁, he₁⟩ := ih A hA1 hAh
      obtain ⟨g₂, p₂, w₂, hg₂, hc₂, hd₂, he₂⟩ := ih (S \ A) hB1 hBh
      let P₀ := p₁.append Wire.input p₂
      let u := w₁.castAdd g₂
      let v : Wire n (g₁ + g₂) := Program.appendedWire (g₁ := g₁) Wire.input w₂
      let P₁ := P₀.appendXor u v
      refine ⟨g₁ + g₂ + 4, P₁, .gate (Fin.last (g₁ + g₂ + 3)), by omega, ?_, ?_, fun x => ?_⟩
      · simp only [P₁, P₀, Program.cost_appendXor, Program.cost_append, hc₁, hc₂]; omega
      · have hdu : P₀.wireDepthsWith Boolean.binaryCost u ≤ 2 * h := by
          simpa [P₀, u, wireDepthsWith_append_castAdd] using hd₁
        have hdv : P₀.wireDepthsWith Boolean.binaryCost v ≤ 2 * h := by
          simpa [P₀, v, wireDepthsWith_append_appendedWire_input] using hd₂
        exact (wireDepthsWith_appendXor_le P₀ u v hdu hdv).trans (by omega)
      · rw [Program.trace_appendXor]
        have h1 : P₀.trace Boolean.interpretation x u = parityOn A x :=
          (Program.trace_append_castAdd p₁ Wire.input _ x p₂ w₁).trans (he₁ x)
        have h2 : P₀.trace Boolean.interpretation x v = parityOn (S \ A) x :=
          (Program.trace_append_appendedWire p₁ Wire.input _ x p₂ w₂).trans (he₂ x)
        rw [h1, h2, ← parityOn_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS]

/-- Over the fan-in-2 De Morgan basis, for every `n ≥ 1`, `PAR_n`
is computed by a fan-in-2 De Morgan circuit of binary depth at most `2 * ⌈log₂ n⌉`, `3 * (n - 1)`
AND/OR gates, and `4 * (n - 1)` gates in total. -/
theorem parity_deMorgan_log_depth_linear_size {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Circuit Boolean.signature n 1,
      C.Computes Boolean.interpretation (single (parity n)) ∧
      C.depthWith Boolean.binaryCost ≤ 2 * Nat.clog 2 n ∧
      C.program.cost Boolean.binaryCost = 3 * (n - 1) ∧
      C.size = 4 * (n - 1) := by
  have hle : #(Finset.univ : Finset (Fin n)) ≤ 2 ^ Nat.clog 2 n := by
    simpa using Nat.le_pow_clog one_lt_two n
  obtain ⟨g, p, w, hg, hcost, hdep, heval⟩ :=
    exists_deMorgan_balanced_parity (Nat.clog 2 n) Finset.univ (by simpa using hn) hle
  have hcard : #(Finset.univ : Finset (Fin n)) = n := by simp
  refine ⟨⟨p, fun _ => w⟩, fun x => funext fun _ => heval x,
    (Circuit.depthWith_le_iff _ _).2 fun _ => hdep, by simpa [hcard] using hcost,
    by simpa [hcard] using hg⟩

/-- Signature consisting of a single binary XOR gate. -/
abbrev xorSignature : Signature :=
  ⟨Unit, fun _ => 2⟩

/-- Boolean interpretation of the binary XOR signature. -/
@[expose] def xorInterpretation : Interpretation xorSignature Bool :=
  fun _ x => x 0 ^^ x 1

private theorem exists_xor_balanced_parity {n : ℕ} :
    ∀ (h : ℕ) (S : Finset (Fin n)), 1 ≤ #S → #S ≤ 2 ^ h →
      ∃ (g : ℕ) (p : Program xorSignature n g) (w : Wire n g),
        g = #S - 1 ∧
        p.wireDepths w ≤ h ∧
        ∀ x, p.trace xorInterpretation x w = parityOn S x := by
  intro h
  induction h with
  | zero =>
    intro S hS1 hS1'
    have hcard : #S = 1 := by simp at hS1'; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
    exact ⟨0, Program.empty, .input i, by simp, by simp,
      fun x => by simp [Program.trace, parityOn_singleton]⟩
  | succ h ih =>
    intro S hS1 hS2h
    by_cases hcard1 : #S = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1
      exact ⟨0, Program.empty, .input i, by simp, by simp,
        fun x => by simp [Program.trace, parityOn_singleton]⟩
    · obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := #S / 2) (by omega)
      have hBcard : #(S \ A) = #S - #S / 2 := by
        rw [Finset.card_sdiff_of_subset hAS, hAcard]
      have hA1 : 1 ≤ #A := by omega
      have hAh : #A ≤ 2 ^ h := by rw [pow_succ'] at hS2h; omega
      have hB1 : 1 ≤ #(S \ A) := by omega
      have hBh : #(S \ A) ≤ 2 ^ h := by rw [pow_succ'] at hS2h; omega
      obtain ⟨g₁, p₁, w₁, hg₁, hd₁, he₁⟩ := ih A hA1 hAh
      obtain ⟨g₂, p₂, w₂, hg₂, hd₂, he₂⟩ := ih (S \ A) hB1 hBh
      let P₀ := p₁.append Wire.input p₂
      let u := w₁.castAdd g₂
      let v : Wire n (g₁ + g₂) := Program.appendedWire (g₁ := g₁) Wire.input w₂
      let P₁ := P₀.gate ⟨(), ![u, v]⟩
      refine ⟨g₁ + g₂ + 1, P₁, .gate (Fin.last (g₁ + g₂)), by omega, ?_, fun x => ?_⟩
      · have hdu : P₀.wireDepths u ≤ h := by
          rw [← Program.wireDepthsWith_one] at hd₁ ⊢
          simpa [P₀, u, wireDepthsWith_append_castAdd] using hd₁
        have hdv : P₀.wireDepths v ≤ h := by
          rw [← Program.wireDepthsWith_one] at hd₂ ⊢
          simpa [P₀, v, wireDepthsWith_append_appendedWire_input] using hd₂
        rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
        fin_cases j
        · simpa [Program.wireDepthsWith_one] using hdu
        · simpa [Program.wireDepthsWith_one] using hdv
      · rw [Program.trace_gate_last]
        have h1 : P₀.trace xorInterpretation x u = parityOn A x :=
          (Program.trace_append_castAdd p₁ Wire.input _ x p₂ w₁).trans (he₁ x)
        have h2 : P₀.trace xorInterpretation x v = parityOn (S \ A) x :=
          (Program.trace_append_appendedWire p₁ Wire.input _ x p₂ w₂).trans (he₂ x)
        simp only [xorInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
        rw [← parityOn_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS]

/-- Over the binary `{XOR}` basis, for every `n ≥ 1`, `PAR_n` is
computed by a binary XOR circuit of depth at most `⌈log₂ n⌉` and `n - 1` gates (hence `2 n - 1`
total nodes including the `n` inputs). -/
theorem parity_xor_basis_log_depth_linear_size {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Circuit xorSignature n 1,
      C.Computes xorInterpretation (single (parity n)) ∧
      C.depth ≤ Nat.clog 2 n ∧
      C.size = n - 1 := by
  have hle : #(Finset.univ : Finset (Fin n)) ≤ 2 ^ Nat.clog 2 n := by
    simpa using Nat.le_pow_clog one_lt_two n
  obtain ⟨g, p, w, hg, hdep, heval⟩ :=
    exists_xor_balanced_parity (Nat.clog 2 n) Finset.univ (by simpa using hn) hle
  have hcard : #(Finset.univ : Finset (Fin n)) = n := by simp
  refine ⟨⟨p, fun _ => w⟩, fun x => funext fun _ => heval x, ?_, by simpa [hcard] using hg⟩
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro _
  simpa [Program.wireDepthsWith_one] using hdep


end CslibFrontier.Computability.Circuit.Boolean
