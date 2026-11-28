module

public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Depth Arbitrary-Modulus Barrett Reduction and Modular Addition Circuits

This module constructs explicit bounded-fan-in De Morgan Boolean circuits (on
`Cslib.Circuits.Circuit Boolean.signature`) of logarithmic depth and quadratic size for arithmetic
modulo an arbitrary positive integer `q`:

* `CslibFrontier.Circuits.Boolean.Modular.barrettMod`: Barrett reduction `N ↦ N % q` on `W`-bit
  unsigned integers (`1 ≤ q < 2 ^ W`) in depth `O(log W)` and size `O(W ^ 2)`.
* `CslibFrontier.Circuits.Boolean.Modular.addMod`: modular addition `(a + b) % q` on `w`-bit
  residues (`a, b < q ≤ 2 ^ w`) in depth `O(log w)` and size `O(w ^ 2)`.

## Main definitions

* `CslibFrontier.Circuits.Boolean.Modular.natToBitString`: `w`-bit unsigned binary encoding.
* `CslibFrontier.Circuits.Boolean.Modular.barrettMod`: logarithmic-depth Barrett reduction circuit.
* `CslibFrontier.Circuits.Boolean.Modular.addMod`: logarithmic-depth modular addition circuit.

## Main results

* `CslibFrontier.Circuits.Boolean.Modular.val_eval_barrettMod`,
  `CslibFrontier.Circuits.Boolean.Modular.depth_barrettMod_le`,
  `CslibFrontier.Circuits.Boolean.Modular.size_barrettMod_le`: exact correctness, `O(log W)` depth,
  and `O(W ^ 2)` size of Barrett reduction.
* `CslibFrontier.Circuits.Boolean.Modular.val_eval_addMod`,
  `CslibFrontier.Circuits.Boolean.Modular.depth_addMod_le`,
  `CslibFrontier.Circuits.Boolean.Modular.size_addMod_le`: exact correctness, `O(log w)` depth,
  and `O(w ^ 2)` size of arbitrary-modulus addition.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Modular

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open scoped BigOperators

/-! ### Auxiliary depth, word-manipulation, and comparator circuits -/

private theorem program_wireDepths_mapInputs {σ : Signature} {n n' g : ℕ}
    (f : Fin n → Fin n') (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one]
      simp [Program.wireDepthsWith_input]
    | gate j => exact j.elim0
  | @gate g' prev line ih =>
    cases w with
    | input i =>
      rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one]
      simp [Program.wireDepthsWith_input]
    | gate j =>
      cases j using Fin.lastCases with
      | last =>
        rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one]
        change ((prev.mapInputs f).gate (line.mapInputs f)).wireDepthsWith 1
            (.gate (Fin.last g')) = (prev.gate line).wireDepthsWith 1 (.gate (Fin.last g'))
        rw [Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_last, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        congr 1
        refine Finset.sup_congr rfl fun a _ => ?_
        rw [Program.wireDepthsWith_one, Program.wireDepthsWith_one]
        exact ih (line.wires a)
      | cast j' =>
        rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one]
        change ((prev.mapInputs f).gate (line.mapInputs f)).wireDepthsWith 1
            (.gate j'.castSucc) = (prev.gate line).wireDepthsWith 1 (.gate j'.castSucc)
        rw [Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_castSucc, Program.depthsWith_gate_castSucc,
          ← Program.wireDepthsWith_gateWire, ← Program.wireDepthsWith_gateWire,
          Program.wireDepthsWith_one, Program.wireDepthsWith_one]
        exact ih (.gate j')

private theorem depth_mapInputs_le {σ : Signature} {n n' m : ℕ}
    (f : Fin n → Fin n') (c : Circuit σ n m) : (c.mapInputs f).depth ≤ c.depth := by
  rw [← Circuit.depthWith_one, ← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  rw [Circuit.mapInputs_program, Circuit.mapInputs_outputs, Function.comp_apply,
    Program.wireDepthsWith_one, program_wireDepths_mapInputs, ← Program.wireDepthsWith_one]
  exact c.wireDepthsWith_outputs_le_depthWith 1 j

private theorem depth_comapOutputs_le {σ : Signature} {n m m' : ℕ}
    (f : Fin m' → Fin m) (c : Circuit σ n m) : (c.comapOutputs f).depth ≤ c.depth := by
  rw [← Circuit.depthWith_one, ← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  exact c.wireDepthsWith_outputs_le_depthWith 1 (f j)

/-- Natural-number encoding into `BitString w` (modulo `2 ^ w`). -/
@[expose] def natToBitString (w n : ℕ) : BitString w :=
  (BitString.equivFin w).symm ⟨n % 2 ^ w, Nat.mod_lt n (by positivity)⟩

theorem val_equivFin_natToBitString (w n : ℕ) :
    (BitString.equivFin w (natToBitString w n) : ℕ) = n % 2 ^ w := by
  simp [natToBitString]

/-- Constant `w`-bit unsigned word circuit encoding `c % 2 ^ w`. -/
def constNat (n w c : ℕ) : Circuit Boolean.signature n w :=
  wordConstCircuit n (natToBitString w c)

theorem val_eval_constNat {n w c : ℕ} (x : BitString n) :
    (BitString.equivFin w ((constNat n w c).eval Boolean.interpretation x) : ℕ) = c % 2 ^ w := by
  rw [constNat, eval_wordConstCircuit, val_equivFin_natToBitString]

theorem size_constNat (n w c : ℕ) : (constNat n w c).size = 2 :=
  size_wordConstCircuit n _

theorem depth_constNat_le (n w c : ℕ) : (constNat n w c).depth ≤ 1 :=
  depth_wordConstCircuit_le n _

private def ltCircuit (w : ℕ) : Circuit Boolean.signature (w + w) 1 :=
  let invB : Circuit Boolean.signature (w + w) (w + w + 1) :=
    ((Circuit.wiring Boolean.signature (fun i : Fin w => Fin.castAdd w i)).append
      (Circuit.pi fun i : Fin w => Circuit.oneGate Op.not (fun _ => Fin.natAdd w i))).append
      (wordConstCircuit (w + w) (fun _ : Fin 1 => true))
  let carryBit : Circuit Boolean.signature (w + 1) 1 :=
    Circuit.oneGate Op.not (fun _ => Fin.last w)
  carryBit.comp ((carryLookahead w).comp invB)

private theorem sum_two_pow_fin (w : ℕ) : (∑ i : Fin w, 2 ^ (i : ℕ)) + 1 = 2 ^ w := by
  induction w with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private theorem equivFin_not_add {w : ℕ} (b : BitString w) :
    (BitString.equivFin w (fun i => !b i) : ℕ) + (BitString.equivFin w b : ℕ) + 1 = 2 ^ w := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin w, ((!b i).toNat * 2 ^ (i : ℕ) + (b i).toNat * 2 ^ (i : ℕ)) =
      ∑ i : Fin w, 2 ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ => by cases b i <;> simp
  rw [hsum]
  exact sum_two_pow_fin w

private theorem eval_ltCircuit {w : ℕ} (a b : BitString w) :
    (ltCircuit w).eval Boolean.interpretation (Fin.append a b) 0 =
      decide ((BitString.equivFin w a : ℕ) < (BitString.equivFin w b : ℕ)) := by
  have hinv :
      (((Circuit.wiring Boolean.signature (fun i : Fin w => Fin.castAdd w i)).append
          (Circuit.pi fun i : Fin w => Circuit.oneGate Op.not (fun _ => Fin.natAdd w i))).append
        (wordConstCircuit (w + w) (fun _ : Fin 1 => true))).eval Boolean.interpretation
          (Fin.append a b) =
        Fin.append (Fin.append a (fun i => !b i)) (fun _ : Fin 1 => true) := by
    rw [Circuit.eval_append, Circuit.eval_append, eval_wordConstCircuit]
    congr 1; congr 1
    · funext i; simp [Circuit.eval_wiring]
    · funext i
      simp only [Circuit.eval_pi, Circuit.eval_oneGate, Boolean.interpretation]
      exact congrArg (!·) (Fin.append_right a b i)
  simp only [ltCircuit, Circuit.eval_comp, hinv, Circuit.eval_oneGate, Boolean.interpretation]
  have hval := val_eval_carryLookahead a (fun i => !b i) true
  simp only [Bool.toNat_true] at hval
  have hsplit := BitString.val_equivFin_succ
    ((carryLookahead w).eval Boolean.interpretation
      (Fin.append (Fin.append a (fun i => !b i)) (fun _ : Fin 1 => true)))
  have hlt_init :
      (BitString.equivFin w
        (Fin.init ((carryLookahead w).eval Boolean.interpretation
          (Fin.append (Fin.append a (fun i => !b i)) (fun _ : Fin 1 => true)))) : ℕ) < 2 ^ w :=
    (BitString.equivFin w _).isLt
  have hnot := equivFin_not_add b
  set c := (carryLookahead w).eval Boolean.interpretation
    (Fin.append (Fin.append a (fun i => !b i)) (fun _ : Fin 1 => true)) (Fin.last w)
  cases hc : c with
  | false =>
    rw [hc] at hsplit
    simp only [Bool.toNat_false, zero_mul, add_zero] at hsplit
    have hlt : (BitString.equivFin w a : ℕ) < (BitString.equivFin w b : ℕ) := by omega
    simp [hlt]
  | true =>
    rw [hc] at hsplit
    simp only [Bool.toNat_true, one_mul] at hsplit
    have hge : (BitString.equivFin w b : ℕ) ≤ (BitString.equivFin w a : ℕ) := by omega
    have hnotlt : ¬ ((BitString.equivFin w a : ℕ) < (BitString.equivFin w b : ℕ)) := by omega
    simp [hnotlt]

private theorem size_ltCircuit_le (w : ℕ) :
    (ltCircuit w).size ≤ 20 * (w + 1) ^ 2 + w + 3 := by
  simp only [ltCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_pi, Circuit.size_oneGate, size_wordConstCircuit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcl := size_carryLookahead_le w
  omega

private theorem depth_ltCircuit_le (w : ℕ) :
    (ltCircuit w).depth ≤ 9 + 2 * Nat.clog 2 (w + 1) := by
  have hcl := depth_carryLookahead_le w
  have hinv_depth :
      (((Circuit.wiring Boolean.signature (fun i : Fin w => Fin.castAdd w i)).append
          (Circuit.pi fun i : Fin w => Circuit.oneGate Op.not (fun _ => Fin.natAdd w i))).append
        (wordConstCircuit (w + w) (fun _ : Fin 1 => true))).depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ (depth_wordConstCircuit_le _ _))
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · simp [Circuit.depth_wiring]
    · exact Circuit.depth_pi_le _ fun _ => by simp [Circuit.depth_oneGate]
  have hc1 : (Circuit.oneGate (σ := Boolean.signature) Op.not
      (fun _ => Fin.last w)).depth = 1 :=
    Circuit.depth_oneGate _ _
  calc
    (ltCircuit w).depth
        ≤ (Circuit.oneGate (σ := Boolean.signature) Op.not
            (fun _ => Fin.last w)).depth +
            ((carryLookahead w).comp _).depth := Circuit.depth_comp_le _ _
    _ ≤ 1 + ((carryLookahead w).depth + _) := by
          rw [hc1]; gcongr; exact Circuit.depth_comp_le _ _
    _ ≤ 1 + ((7 + 2 * Nat.clog 2 (w + 1)) + 1) := by gcongr
    _ = 9 + 2 * Nat.clog 2 (w + 1) := by omega

/-- Zero-extension of a `w`-bit unsigned word to `W` bits (`w ≤ W`, size `≤ 2`, depth `≤ 1`). -/
def zeroPad (w W : ℕ) (_h : w ≤ W) : Circuit Boolean.signature w W :=
  ((Circuit.id Boolean.signature w).append
    (wordConstCircuit w (fun _ : Fin 1 => false))).comapOutputs fun i : Fin W =>
      if hi : i.val < w then Fin.castAdd 1 ⟨i.val, hi⟩ else Fin.natAdd w ⟨0, by omega⟩

theorem val_eval_zeroPad {w W : ℕ} (h : w ≤ W) (x : BitString w) :
    (BitString.equivFin W ((zeroPad w W h).eval Boolean.interpretation x) : ℕ) =
      (BitString.equivFin w x : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  have hbit : ∀ i : Fin W, ((zeroPad w W h).eval Boolean.interpretation x) i =
      if hi : i.val < w then x ⟨i.val, hi⟩ else false := fun i => by
    unfold zeroPad
    rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append]
    split_ifs with hi
    · rw [Fin.append_left]; simp [Circuit.id, Circuit.eval_wiring]
    · rw [Fin.append_right, eval_wordConstCircuit]
  simp_rw [hbit]
  have hsplit : ∑ i : Fin W, (if hi : i.val < w then x ⟨i.val, hi⟩ else false).toNat * 2 ^ i.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin W => i.val < w),
        (if hi : i.val < w then x ⟨i.val, hi⟩ else false).toNat * 2 ^ i.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hsplit]
  refine Finset.sum_bij (fun (i : Fin W) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    simp [hlt]

theorem size_zeroPad (w W : ℕ) (h : w ≤ W) : (zeroPad w W h).size = 2 := by
  simp [zeroPad, Circuit.size_append, Circuit.id, Circuit.size_wiring, size_wordConstCircuit]

theorem depth_zeroPad_le (w W : ℕ) (h : w ≤ W) : (zeroPad w W h).depth ≤ 1 := by
  unfold zeroPad
  refine (depth_comapOutputs_le _ _).trans ?_
  refine (Circuit.depth_append_le _ _).trans ?_
  exact max_le (by simp [Circuit.id, Circuit.depth_wiring]) (depth_wordConstCircuit_le _ _)

/-- Bit-range slicing `x ↦ (x / 2 ^ start) % 2 ^ len` (`start + len ≤ W`, size `0`, depth `0`). -/
def slice (W start len : ℕ) (h : start + len ≤ W) : Circuit Boolean.signature W len :=
  Circuit.wiring Boolean.signature fun i : Fin len => ⟨start + i.val, by omega⟩

theorem val_eval_slice {W start len : ℕ} (h : start + len ≤ W) (x : BitString W) :
    (BitString.equivFin len ((slice W start len h).eval Boolean.interpretation x) : ℕ) =
      ((BitString.equivFin W x : ℕ) / 2 ^ start) % 2 ^ len := by
  rw [BitString.val_equivFin_eq_sum]
  have hbit : ∀ i : Fin len,
      ((slice W start len h).eval Boolean.interpretation x i).toNat =
        ((BitString.equivFin W x : ℕ) / 2 ^ (start + i.val)) % 2 := fun i => by
    rw [slice, Circuit.eval_wiring, Function.comp_apply]
    have hval := BitString.val_equivFin_eq_sum x
    rw [hval]
    set k : Fin W := ⟨start + i.val, by omega⟩
    have hdiv : (∑ j : Fin W, (x j).toNat * 2 ^ j.val) / 2 ^ k.val =
        (x k).toNat + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin W => k.val < j.val),
          (x j).toNat * 2 ^ (j.val - k.val - 1) := by
      have hlow : (∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k.val),
          (x j).toNat * 2 ^ j.val) < 2 ^ k.val := by
        calc
          ∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k.val), (x j).toNat * 2 ^ j.val
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k.val), 2 ^ j.val :=
                Finset.sum_le_sum fun j _ => by cases x j <;> simp
          _ = ∑ j ∈ Finset.range k.val, 2 ^ j := by
                refine Finset.sum_bij (fun (j : Fin W) _ => j.val) ?_ ?_ ?_ ?_
                · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                · intro a _ b _ hab; exact Fin.ext hab
                · intro r hr
                  exact ⟨⟨r, lt_trans (Finset.mem_range.mp hr) k.isLt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
                · intro _ _; rfl
          _ < 2 ^ k.val := by
                have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := fun m => by
                  induction m with
                  | zero => simp
                  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
                have := hgeom k.val; omega
      have hsplit : ∑ j : Fin W, (x j).toNat * 2 ^ j.val =
          (∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k.val), (x j).toNat * 2 ^ j.val) +
          2 ^ k.val * ((x k).toNat + 2 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin W => k.val < j.val),
              (x j).toNat * 2 ^ (j.val - k.val - 1)) := by
        have hpart : ∑ j : Fin W, (x j).toNat * 2 ^ j.val =
            (∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k.val),
              (x j).toNat * 2 ^ j.val) +
            (x k).toNat * 2 ^ k.val +
            ∑ j ∈ Finset.univ.filter (fun j : Fin W => k.val < j.val),
              (x j).toNat * 2 ^ j.val := by
          have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin W => j.val < k.val) (fun j : Fin W => (x j).toNat * 2 ^ j.val)
          have h2 : Finset.univ.filter (fun j : Fin W => ¬ j.val < k.val) =
              insert k (Finset.univ.filter (fun j : Fin W => k.val < j.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [← h1, h2, Finset.sum_insert (by simp)]
          ring
        rw [hpart, mul_add, mul_comm (2 ^ k.val) (x k).toNat, add_assoc]
        congr 1; congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hgt := (Finset.mem_filter.mp hj).2
        have hpow : 2 ^ j.val = 2 ^ k.val * (2 * 2 ^ (j.val - k.val - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hpow]; ring
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.val), Nat.div_eq_of_lt hlow,
        zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left]
    cases x k <;> rfl
  have hsum : ∀ (m : ℕ) (v : ℕ),
      ∑ i : Fin m, ((v / 2 ^ i.val) % 2) * 2 ^ i.val = v % 2 ^ m := by
    intro m
    induction m with
    | zero => intro v; simp [Nat.mod_one]
    | succ m ih =>
      intro v
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      have htail : ∑ i : Fin m, (v / 2 ^ (i.val + 1) % 2) * 2 ^ (i.val + 1) =
          2 * ∑ i : Fin m, ((v / 2) / 2 ^ i.val % 2) * 2 ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', Nat.div_div_eq_div_mul]; ring
      rw [htail, ih (v / 2), pow_succ']
      have hd1 := Nat.div_add_mod v 2
      have hd2 := Nat.div_add_mod (v / 2) (2 ^ m)
      have hlt1 : v % 2 < 2 := Nat.mod_lt v (by omega)
      have hlt2 : (v / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      have hrem : v = (2 * 2 ^ m) * ((v / 2) / 2 ^ m) + (v % 2 + 2 * ((v / 2) % 2 ^ m)) := by
        linarith
      have hlt3 : v % 2 + 2 * ((v / 2) % 2 ^ m) < 2 * 2 ^ m := by omega
      conv_rhs => rw [hrem]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
  have hrew : ∑ i : Fin len,
      ((slice W start len h).eval Boolean.interpretation x i).toNat * 2 ^ i.val =
      ∑ i : Fin len, (((BitString.equivFin W x : ℕ) / 2 ^ start) / 2 ^ i.val % 2) * 2 ^ i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbit i, Nat.div_div_eq_div_mul, ← pow_add]
  rw [hrew, hsum]

theorem size_slice (W start len : ℕ) (h : start + len ≤ W) :
    (slice W start len h).size = 0 :=
  Circuit.size_wiring _

theorem depth_slice (W start len : ℕ) (h : start + len ≤ W) :
    (slice W start len h).depth = 0 :=
  Circuit.depth_wiring _

/-! ### Barrett reduction modulo arbitrary `q` (`O(log W)` depth, `O(W ^ 2)` size) -/

private def barrettQuot (q W : ℕ) : Circuit Boolean.signature W W :=
  let L := W + 2
  let W₂ := 2 * W + 3
  let M := 2 ^ L / q
  (slice W₂ L W (by omega)).comp
    ((Cslib.Circuits.Boolean.Modular.multiply W₂).comp
      ((zeroPad W W₂ (by omega)).append (constNat W W₂ M)))

private def barrettRem1 (q W : ℕ) : Circuit Boolean.signature W W :=
  let kqC := (Cslib.Circuits.Boolean.Modular.multiply W).comp
    ((barrettQuot q W).append (constNat W W q))
  (Cslib.Circuits.Boolean.Modular.subtract W).comp ((Circuit.id Boolean.signature W).append kqC)

/-- Barrett reduction circuit `N ↦ N % q` on `W`-bit unsigned integers (`1 ≤ q < 2 ^ W`) with
depth `O(log W)` and size `O(W ^ 2)`. -/
def barrettMod (q W : ℕ) : Circuit Boolean.signature W W :=
  let r1 := barrettRem1 q W
  let cmp := (ltCircuit W).comp (r1.append (constNat W W q))
  let r2 := (Cslib.Circuits.Boolean.Modular.subtract W).comp (r1.append (constNat W W q))
  (muxCircuit W).comp (cmp.append (r1.append r2))

theorem val_eval_barrettMod {q W : ℕ} (hq : 1 ≤ q) (hqW : q < 2 ^ W) (x : BitString W) :
    (BitString.equivFin W ((barrettMod q W).eval Boolean.interpretation x) : ℕ) =
      (BitString.equivFin W x : ℕ) % q := by
  set N := (BitString.equivFin W x : ℕ)
  have hNW : N < 2 ^ W := (BitString.equivFin W x).isLt
  set L := W + 2
  set W₂ := 2 * W + 3
  set M := 2 ^ L / q
  have hM_le : M ≤ 2 ^ L := Nat.div_le_self _ _
  have hM_lt : M < 2 ^ W₂ := lt_of_le_of_lt hM_le (Nat.pow_lt_pow_right (by omega) (by omega))
  have hNM_lt : N * M < 2 ^ W₂ := by
    have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    calc
      N * M < 2 ^ W * (2 ^ L + 1) := Nat.mul_lt_mul'' hNW (by omega)
      _ ≤ 2 ^ W * (2 ^ L + 2 ^ L) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ W₂ := by rw [← two_mul, ← pow_succ', ← pow_add]; congr 1; omega
  set k := (N * M) / 2 ^ L
  have hMq_le : M * q ≤ 2 ^ L := Nat.div_mul_le_self (2 ^ L) q
  have hkq_le : k * q ≤ N := by
    have h1 : k * 2 ^ L ≤ N * M := Nat.div_mul_le_self (N * M) (2 ^ L)
    have h2 : k * q * 2 ^ L ≤ N * 2 ^ L := by
      calc
        k * q * 2 ^ L = (k * 2 ^ L) * q := by ring
        _ ≤ (N * M) * q := Nat.mul_le_mul_right q h1
        _ = N * (M * q) := by ring
        _ ≤ N * 2 ^ L := Nat.mul_le_mul_left N hMq_le
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hk_lt : k < 2 ^ W := by
    have : k ≤ k * q := Nat.le_mul_of_pos_right k hq
    omega
  have hN_lt_k2q : N < (k + 2) * q := by
    have h1 : 2 ^ L < (M + 1) * q := by simpa [mul_comm] using Nat.lt_mul_div_succ (2 ^ L) hq
    have h2 : N * M < (k + 1) * 2 ^ L := by
      have h' := Nat.lt_mul_div_succ (N * M) (by positivity : 0 < 2 ^ L)
      rw [mul_comm (2 ^ L)] at h'
      exact h'
    have h3 : N * 2 ^ L < (k + 2) * q * 2 ^ L := by
      have hNq : N * q < 2 ^ L * q := by
        have hNL : N < 2 ^ L := lt_of_lt_of_le hNW (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.mul_lt_mul_of_pos_right hNL hq
      have hNMq : N * M * q < (k + 1) * 2 ^ L * q := Nat.mul_lt_mul_of_pos_right h2 hq
      calc
        N * 2 ^ L ≤ N * ((M + 1) * q) := Nat.mul_le_mul_left N h1.le
        _ = N * M * q + N * q := by ring
        _ < (k + 1) * 2 ^ L * q + 2 ^ L * q := by omega
        _ = (k + 2) * q * 2 ^ L := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  have hk_eval : (BitString.equivFin W
      ((barrettQuot q W).eval Boolean.interpretation x) : ℕ) = k := by
    unfold barrettQuot; dsimp only
    rw [Circuit.eval_comp, val_eval_slice, Circuit.eval_comp, Circuit.eval_append,
      Cslib.Circuits.Boolean.Modular.val_eval_multiply, val_eval_zeroPad, val_eval_constNat,
      Nat.mod_eq_of_lt hM_lt, Nat.mod_eq_of_lt hNM_lt, Nat.mod_eq_of_lt hk_lt]
  have hr1_eval : (BitString.equivFin W
      ((barrettRem1 q W).eval Boolean.interpretation x) : ℕ) = N - k * q := by
    unfold barrettRem1; dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.id, Circuit.eval_wiring,
      Cslib.Circuits.Boolean.Modular.val_eval_subtract, Circuit.eval_comp, Circuit.eval_append,
      Cslib.Circuits.Boolean.Modular.val_eval_multiply, hk_eval, val_eval_constNat,
      Nat.mod_eq_of_lt hqW, Nat.mod_eq_of_lt (lt_of_le_of_lt hkq_le hNW)]
    have hsub : 2 ^ W - k * q + N = (N - k * q) + 2 ^ W := by omega
    change (2 ^ W - k * q + N) % 2 ^ W = _
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold barrettMod; dsimp only
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append]
  have hcmp : (((ltCircuit W).comp ((barrettRem1 q W).append (constNat W W q))).eval
      Boolean.interpretation x) = fun _ : Fin 1 => decide (N - k * q < q) := by
    funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Circuit.eval_comp, Circuit.eval_append, eval_ltCircuit, hr1_eval,
      val_eval_constNat, Nat.mod_eq_of_lt hqW]
  rw [hcmp, eval_muxCircuit]
  by_cases hlt : N - k * q < q
  · simp only [decide_eq_true hlt, ↓reduceIte]
    rw [hr1_eval]
    have hN_eq : N = (N - k * q) + k * q := by omega
    conv_rhs => rw [hN_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    rw [Circuit.eval_comp, Circuit.eval_append, Cslib.Circuits.Boolean.Modular.val_eval_subtract,
      hr1_eval, val_eval_constNat, Nat.mod_eq_of_lt hqW]
    have hsub : 2 ^ W - q + (N - k * q) = (N - (k + 1) * q) + 2 ^ W := by
      have : (k + 1) * q = k * q + q := by ring
      omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hN_eq : N = (N - (k + 1) * q) + (k + 1) * q := by
      have : (k + 1) * q = k * q + q := by ring
      omega
    have hlt2 : N - (k + 1) * q < q := by
      have : (k + 2) * q = (k + 1) * q + q := by ring
      omega
    conv_rhs => rw [hN_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]

theorem depth_barrettMod_le (q W : ℕ) :
    (barrettMod q W).depth ≤ 44 + 34 * Nat.clog 2 (2 * W + 4) := by
  have hclogW : Nat.clog 2 (W + 1) ≤ Nat.clog 2 (2 * W + 4) := Nat.clog_mono_right 2 (by omega)
  have hk_d : (barrettQuot q W).depth ≤ 10 + 14 * Nat.clog 2 (2 * W + 4) := by
    unfold barrettQuot; dsimp only
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [depth_slice, zero_add]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hm : (Cslib.Circuits.Boolean.Modular.multiply (2 * W + 3)).depth ≤
        9 + 14 * Nat.clog 2 (2 * W + 4) := by
      simpa only [Nat.add_assoc] using Cslib.Circuits.Boolean.Modular.depth_multiply_le (2 * W + 3)
    have hp := (Circuit.depth_append_le (zeroPad W (2 * W + 3) (by omega))
      (constNat W (2 * W + 3) (2 ^ (W + 2) / q))).trans
      (max_le (depth_zeroPad_le W (2 * W + 3) (by omega))
        (depth_constNat_le W (2 * W + 3) (2 ^ (W + 2) / q)))
    omega
  have hr1_d : (barrettRem1 q W).depth ≤ 27 + 30 * Nat.clog 2 (2 * W + 4) := by
    unfold barrettRem1; dsimp only
    have hkq : ((Cslib.Circuits.Boolean.Modular.multiply W).comp
        ((barrettQuot q W).append (constNat W W q))).depth ≤ 19 + 28 * Nat.clog 2 (2 * W + 4) := by
      refine (Circuit.depth_comp_le _ _).trans ?_
      have hm := Cslib.Circuits.Boolean.Modular.depth_multiply_le W
      have ha := (Circuit.depth_append_le (barrettQuot q W) (constNat W W q)).trans
        (max_le hk_d ((depth_constNat_le W W q).trans (by omega)))
      omega
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hs := Cslib.Circuits.Boolean.Modular.depth_subtract_le W
    have ha := (Circuit.depth_append_le (Circuit.id Boolean.signature W) _).trans
      (max_le (by simp [Circuit.id, Circuit.depth_wiring]) hkq)
    omega
  unfold barrettMod; dsimp only
  have hcmp_d : ((ltCircuit W).comp ((barrettRem1 q W).append (constNat W W q))).depth ≤
      36 + 32 * Nat.clog 2 (2 * W + 4) := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hl := depth_ltCircuit_le W
    have ha := (Circuit.depth_append_le (barrettRem1 q W) (constNat W W q)).trans
      (max_le hr1_d ((depth_constNat_le W W q).trans (by omega)))
    omega
  have hr2_d : ((Cslib.Circuits.Boolean.Modular.subtract W).comp
      ((barrettRem1 q W).append (constNat W W q))).depth ≤ 35 + 32 * Nat.clog 2 (2 * W + 4) := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hs := Cslib.Circuits.Boolean.Modular.depth_subtract_le W
    have ha := (Circuit.depth_append_le (barrettRem1 q W) (constNat W W q)).trans
      (max_le hr1_d ((depth_constNat_le W W q).trans (by omega)))
    omega
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hmux := depth_muxCircuit_le W
  have ha1 := (Circuit.depth_append_le (barrettRem1 q W) _).trans
    (max_le (hr1_d.trans (by omega)) hr2_d)
  have ha2 := (Circuit.depth_append_le _ _).trans (max_le hcmp_d (ha1.trans (by omega)))
  omega

theorem size_barrettMod_le (q W : ℕ) :
    (barrettMod q W).size ≤ 3500 * (W + 2) ^ 2 := by
  have hk_s : (barrettQuot q W).size ≤ 63 * (2 * W + 4) ^ 2 + 4 := by
    unfold barrettQuot; dsimp only
    simp only [Circuit.size_comp, Circuit.size_append, size_slice, size_zeroPad, size_constNat]
    have hm1 : (Cslib.Circuits.Boolean.Modular.multiply (2 * W + 3)).size ≤
        63 * (2 * W + 4) ^ 2 := by
      simpa only [Nat.add_assoc] using Cslib.Circuits.Boolean.Modular.size_multiply_le (2 * W + 3)
    omega
  have hr1_s : (barrettRem1 q W).size ≤ 63 * (2 * W + 4) ^ 2 + 84 * (W + 1) ^ 2 + 6 := by
    unfold barrettRem1; dsimp only
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.id, Circuit.size_wiring,
      size_constNat]
    have hm2 := Cslib.Circuits.Boolean.Modular.size_multiply_le W
    have hs := Cslib.Circuits.Boolean.Modular.size_subtract_le W
    omega
  unfold barrettMod; dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_muxCircuit, size_constNat]
  have hs := Cslib.Circuits.Boolean.Modular.size_subtract_le W
  have hl := size_ltCircuit_le W
  have hsq1 : (2 * W + 4) ^ 2 = 4 * (W + 2) ^ 2 := by ring
  have hsq2 : (W + 1) ^ 2 ≤ (W + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1sq : 1 ≤ (W + 2) ^ 2 := Nat.one_le_pow 2 (W + 2) (by omega)
  have hlin : W ≤ (W + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) (W + 2))
  omega

/-! ### Arbitrary-modulus addition `(a + b) % q` (`O(log w)` depth) -/

private def addModSum (w : ℕ) : Circuit Boolean.signature (w + w) (w + 1) :=
  let padA := (zeroPad w (w + 1) (by omega)).mapInputs (fun i : Fin w => Fin.castAdd w i)
  let padB := (zeroPad w (w + 1) (by omega)).mapInputs (fun i : Fin w => Fin.natAdd w i)
  (carryLookaheadAdd (w + 1)).comp (padA.append padB)

/-- Modular addition `(a + b) % q` on `w`-bit residues (`a, b < q ≤ 2 ^ w`) in depth `O(log w)`
and size `O(w ^ 2)`. -/
def addMod (q w : ℕ) : Circuit Boolean.signature (w + w) w :=
  let sumC := addModSum w
  let cmpC := (ltCircuit (w + 1)).comp (sumC.append (constNat (w + w) (w + 1) q))
  let subC := (Cslib.Circuits.Boolean.Modular.subtract (w + 1)).comp
    (sumC.append (constNat (w + w) (w + 1) q))
  (slice (w + 1) 0 w (by omega)).comp ((muxCircuit (w + 1)).comp (cmpC.append (sumC.append subC)))

theorem val_eval_addMod {q w : ℕ} (hqw : q ≤ 2 ^ w) (a b : BitString w)
    (ha : (BitString.equivFin w a : ℕ) < q) (hb : (BitString.equivFin w b : ℕ) < q) :
    (BitString.equivFin w ((addMod q w).eval Boolean.interpretation (Fin.append a b)) : ℕ) =
      ((BitString.equivFin w a : ℕ) + (BitString.equivFin w b : ℕ)) % q := by
  set A := (BitString.equivFin w a : ℕ)
  set B := (BitString.equivFin w b : ℕ)
  have hAB_lt : A + B < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hq_lt : q < 2 ^ (w + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega); omega
  have hsum_eval : (BitString.equivFin (w + 1)
      ((addModSum w).eval Boolean.interpretation (Fin.append a b)) : ℕ) = A + B := by
    unfold addModSum; dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append]
    have hA : ((zeroPad w (w + 1) (by omega)).mapInputs
        (fun i : Fin w => Fin.castAdd w i)).eval Boolean.interpretation (Fin.append a b) =
        (zeroPad w (w + 1) (by omega)).eval Boolean.interpretation a := by
      rw [Circuit.eval_mapInputs]; congr 1; funext i; exact Fin.append_left a b i
    have hB : ((zeroPad w (w + 1) (by omega)).mapInputs
        (fun i : Fin w => Fin.natAdd w i)).eval Boolean.interpretation (Fin.append a b) =
        (zeroPad w (w + 1) (by omega)).eval Boolean.interpretation b := by
      rw [Circuit.eval_mapInputs]; congr 1; funext i; exact Fin.append_right a b i
    rw [hA, hB, val_eval_carryLookaheadAdd, val_eval_zeroPad, val_eval_zeroPad,
      Nat.mod_eq_of_lt hAB_lt]
  unfold addMod; dsimp only
  rw [Circuit.eval_comp, val_eval_slice, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_append]
  have hcmp : (((ltCircuit (w + 1)).comp
      ((addModSum w).append (constNat (w + w) (w + 1) q))).eval
        Boolean.interpretation (Fin.append a b)) = fun _ : Fin 1 => decide (A + B < q) := by
    funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Circuit.eval_comp, Circuit.eval_append, eval_ltCircuit, hsum_eval,
      val_eval_constNat, Nat.mod_eq_of_lt hq_lt]
  rw [hcmp, eval_muxCircuit, pow_zero, Nat.div_one]
  by_cases hlt : A + B < q
  · simp only [decide_eq_true hlt, ↓reduceIte]
    rw [hsum_eval, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqw), Nat.mod_eq_of_lt hlt]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    rw [Circuit.eval_comp, Circuit.eval_append, Cslib.Circuits.Boolean.Modular.val_eval_subtract,
      hsum_eval, val_eval_constNat, Nat.mod_eq_of_lt hq_lt]
    have hsub : 2 ^ (w + 1) - q + (A + B) = (A + B - q) + 2 ^ (w + 1) := by omega
    have hlt_w : A + B - q < 2 ^ w := by omega
    have hlt_w1 : A + B - q < 2 ^ (w + 1) := by rw [pow_succ]; omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_w1, Nat.mod_eq_of_lt hlt_w]
    have heq : A + B = (A + B - q) + q := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem depth_addMod_le (q w : ℕ) :
    (addMod q w).depth ≤ 22 + 4 * Nat.clog 2 (w + 2) := by
  have hsum : (addModSum w).depth ≤ 9 + 2 * Nat.clog 2 (w + 2) := by
    unfold addModSum; dsimp only
    refine (Circuit.depth_comp_le _ _).trans ?_
    have ha : (carryLookaheadAdd (w + 1)).depth ≤ 8 + 2 * Nat.clog 2 (w + 2) := by
      simpa only [Nat.add_assoc] using depth_carryLookaheadAdd_le (w + 1)
    have h1 := (depth_mapInputs_le (fun i : Fin w => Fin.castAdd w i)
      (zeroPad w (w + 1) (by omega))).trans (depth_zeroPad_le w (w + 1) (by omega))
    have h2 := (depth_mapInputs_le (fun i : Fin w => Fin.natAdd w i)
      (zeroPad w (w + 1) (by omega))).trans (depth_zeroPad_le w (w + 1) (by omega))
    have hp := (Circuit.depth_append_le _ _).trans (max_le h1 h2)
    omega
  unfold addMod; dsimp only
  have hcmp : ((ltCircuit (w + 1)).comp ((addModSum w).append (constNat (w + w) (w + 1) q))).depth ≤
      18 + 4 * Nat.clog 2 (w + 2) := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hl : (ltCircuit (w + 1)).depth ≤ 9 + 2 * Nat.clog 2 (w + 2) := by
      simpa only [Nat.add_assoc] using depth_ltCircuit_le (w + 1)
    have ha := (Circuit.depth_append_le (addModSum w) (constNat (w + w) (w + 1) q)).trans
      (max_le hsum ((depth_constNat_le _ _ _).trans (by omega)))
    omega
  have hsub : ((Cslib.Circuits.Boolean.Modular.subtract (w + 1)).comp
      ((addModSum w).append (constNat (w + w) (w + 1) q))).depth ≤
      17 + 4 * Nat.clog 2 (w + 2) := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hs : (Cslib.Circuits.Boolean.Modular.subtract (w + 1)).depth ≤
        8 + 2 * Nat.clog 2 (w + 2) := by
      simpa only [Nat.add_assoc] using Cslib.Circuits.Boolean.Modular.depth_subtract_le (w + 1)
    have ha := (Circuit.depth_append_le (addModSum w) (constNat (w + w) (w + 1) q)).trans
      (max_le hsum ((depth_constNat_le _ _ _).trans (by omega)))
    omega
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_slice, zero_add]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hmux := depth_muxCircuit_le (w + 1)
  have ha1 := (Circuit.depth_append_le (addModSum w) _).trans
    (max_le (hsum.trans (by omega)) hsub)
  have ha2 := (Circuit.depth_append_le _ _).trans (max_le hcmp (ha1.trans (by omega)))
  omega

theorem size_addMod_le (q w : ℕ) :
    (addMod q w).size ≤ 200 * (w + 2) ^ 2 := by
  have hsum : (addModSum w).size ≤ 21 * (w + 2) ^ 2 + 4 := by
    unfold addModSum; dsimp only
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size, size_zeroPad]
    have ha : (carryLookaheadAdd (w + 1)).size ≤ 21 * (w + 2) ^ 2 := by
      simpa only [Nat.add_assoc] using size_carryLookaheadAdd_le (w + 1)
    omega
  unfold addMod; dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_slice, size_muxCircuit, size_constNat]
  have hs : (Cslib.Circuits.Boolean.Modular.subtract (w + 1)).size ≤ 21 * (w + 2) ^ 2 := by
    simpa only [Nat.add_assoc] using Cslib.Circuits.Boolean.Modular.size_subtract_le (w + 1)
  have hl : (ltCircuit (w + 1)).size ≤ 20 * (w + 2) ^ 2 + (w + 1) + 3 := by
    simpa only [Nat.add_assoc] using size_ltCircuit_le (w + 1)
  have h1sq : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow 2 (w + 2) (by omega)
  have hlin : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by omega) (w + 2)
  omega

end CslibFrontier.Circuits.Boolean.Modular
