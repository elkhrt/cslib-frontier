module

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Complexity.Classes.LogSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Circuit Complexity Classes and `NC` Reductions

This module builds the parallel circuit reduction framework on top of
`Cslib.Circuits.Boolean.NC` and `Cslib.Circuits.Boolean.oracleSignature`:

* `NCAll`: the union `⋃ i, NC i` of all polylogarithmic-depth polynomial-size De Morgan circuit
  classes.
* `InFNC`: multi-output functions computed by polynomial-size `O((log n)^i)`-depth De Morgan
  circuit families, closed under identity, wire permutations/projections, sequential composition,
  and parallel pairing.
* `NCReducible`: many-one `NC^i`-reducibility between Boolean languages, with closure of `NC`
  (`NCReducible.mem_NC`, `NCReducible.mem_NCAll`).
* `NCOracle` and `NCTuringReducible`: adaptive oracle-Turing `NC^i`-reducibility using
  `Cslib.Circuits.Boolean.oracleSignature` and `inlineOracle`, proving that `NC` is closed under
  oracle-Turing `NC` reductions (`NCTuringReducible.mem_NC`, `NCTuringReducible.mem_NCAll`) and
  that oracle-Turing `NC` reductions compose (`NCTuringReducible.trans`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Logarithmic growth under polynomial bounds -/

section LogArithmetic

/-- If `q ≤ c * (n + 1) ^ d`, then `Nat.log 2 q + 1 ≤ (Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1)`. -/
theorem nat_log_two_add_one_le_of_poly {c d n q : ℕ} (hq : q ≤ c * (n + 1) ^ d) :
    Nat.log 2 q + 1 ≤ (Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1) := by
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hc : c < 2 ^ (Nat.log 2 c + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
  have hq_lt : q < 2 ^ ((Nat.log 2 c + 1) + d * (Nat.log 2 n + 1)) := by
    calc
      q ≤ c * (n + 1) ^ d := hq
      _ ≤ c * (2 ^ (Nat.log 2 n + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn d)
      _ = c * 2 ^ (d * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm (Nat.log 2 n + 1) d]
      _ < 2 ^ (Nat.log 2 c + 1) * 2 ^ (d * (Nat.log 2 n + 1)) :=
        Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
      _ = 2 ^ ((Nat.log 2 c + 1) + d * (Nat.log 2 n + 1)) := (pow_add 2 _ _).symm
  have hM : (Nat.log 2 c + 1) + d * (Nat.log 2 n + 1) ≤
      (Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1) := by
    have hpos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  have hq_lt' : q < 2 ^ ((Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1)) :=
    lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hM)
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp only [Nat.log_zero_right, zero_add]
    have h1 : 1 ≤ Nat.log 2 c + 1 + d := by omega
    have h2 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  · have hpow : 2 ^ Nat.log 2 q < 2 ^ ((Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1)) :=
      lt_of_le_of_lt (Nat.pow_log_le_self 2 (Nat.ne_of_gt hqpos)) hq_lt'
    have hlog : Nat.log 2 q < (Nat.log 2 c + 1 + d) * (Nat.log 2 n + 1) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega

/-- Any polynomially bounded length function satisfies `Nat.log 2 (m n) + 1 ≤ K * (Nat.log 2 n + 1)`
for a uniform constant `K`. -/
theorem exists_log_bound_of_polynomiallyBounded {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    ∃ K : ℕ, ∀ n q, q ≤ m n → Nat.log 2 q + 1 ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hm
  exact ⟨Nat.log 2 c + 1 + d, fun n q hq =>
    nat_log_two_add_one_le_of_poly (hq.trans (hcd n))⟩

end LogArithmetic

/-! ### Fan-in-guarded weighted depth bound -/

section FanInDepth

private theorem program_wireDepthsWith_le_mul_of_fanInAtMost {σ : Signature} {n g r b : ℕ}
    (p : Program σ n g) (cost : σ.Op → ℕ)
    (hfan : p.FanInAtMost r) (hcost : ∀ op, σ.Arity op ≤ r → cost op ≤ b)
    (w : Wire n g) :
    p.wireDepthsWith cost w ≤ b * p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input _ => simp
    | gate j => exact j.elim0
  | gate q line ih =>
    rcases hfan with ⟨hqfan, hline⟩
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
        Program.wireDepths_gateWire, Program.depths_gate_last,
        Line.depthWith_eq_sup, ← Line.depthWith_one, Line.depthWith_eq_sup, Pi.one_apply]
      have hsup : (Finset.univ.sup fun a => q.wireDepthsWith cost (line.wires a)) ≤
          b * (Finset.univ.sup fun a => q.wireDepths (line.wires a)) := by
        refine Finset.sup_le fun a _ => ?_
        exact (ih hqfan (line.wires a)).trans
          (Nat.mul_le_mul_left b (Finset.le_sup (f := fun a => q.wireDepths (line.wires a))
            (Finset.mem_univ a)))
      have hc : cost line.op ≤ b := hcost line.op hline
      calc
        (Finset.univ.sup fun a => q.wireDepthsWith cost (line.wires a)) + cost line.op
            ≤ b * (Finset.univ.sup fun a => q.wireDepths (line.wires a)) + b :=
          Nat.add_le_add hsup hc
        _ = b * ((Finset.univ.sup fun a => q.wireDepths (line.wires a)) + 1) := by ring
    · rw [Program.wireDepthsWith_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact ih hqfan w'

/-- If every gate of `C` has fan-in at most `r` and every operation of arity `≤ r` has cost at
most `b`, then `C.depthWith cost ≤ b * C.depth`. -/
theorem circuit_depthWith_le_mul_of_fanInAtMost {σ : Signature} {n m r b : ℕ}
    (C : Circuit σ n m) (cost : σ.Op → ℕ)
    (hfan : C.FanInAtMost r) (hcost : ∀ op, σ.Arity op ≤ r → cost op ≤ b) :
    C.depthWith cost ≤ b * C.depth := by
  refine (Circuit.depthWith_le_iff cost _).mpr fun o => ?_
  calc
    C.program.wireDepthsWith cost (C.outputs o) ≤ b * C.program.wireDepths (C.outputs o) :=
      program_wireDepthsWith_le_mul_of_fanInAtMost C.program cost hfan hcost (C.outputs o)
    _ ≤ b * C.depth := Nat.mul_le_mul_left b (C.outputDepths_le_depth o)

/-- If every gate of `C` has fan-in at most `r` and every operation of arity `≤ r` is replaced
by a circuit of fan-in at most `r'`, then `C.simulate impl` has fan-in at most `r'`. -/
private theorem program_fanInAtMost_append {σ : Signature} {n k g₁ g₂ r : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂)
    (hp : p.FanInAtMost r) (hq : q.FanInAtMost r) :
    (p.append feed q).FanInAtMost r := by
  induction q with
  | empty => exact hp
  | gate q' line ih =>
    rcases hq with ⟨hq', hline⟩
    exact ⟨ih hq', hline⟩

private theorem program_fanInAtMost_simulate {σ τ : Signature} {n g r r' : ℕ}
    (p : Program σ n g) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (hp : p.FanInAtMost r) (himpl : ∀ op, σ.Arity op ≤ r → (impl op).FanInAtMost r') :
    (p.simulateProgram impl).FanInAtMost r' := by
  induction p with
  | empty => trivial
  | gate q line ih =>
    rcases hp with ⟨hq, hline⟩
    exact program_fanInAtMost_append _ _ _ (ih hq) (himpl line.op hline)

/-- Simulation preserves a uniform fan-in bound when every replacement circuit for arities `≤ r`
satisfies `FanInAtMost r'`. -/
theorem circuit_fanInAtMost_simulate {σ τ : Signature} {n m r r' : ℕ}
    (C : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (hC : C.FanInAtMost r) (himpl : ∀ op, σ.Arity op ≤ r → (impl op).FanInAtMost r') :
    (C.simulate impl).FanInAtMost r' :=
  program_fanInAtMost_simulate C.program impl hC himpl

end FanInDepth

/-! ### `NCAll`, `InFNC`, and many-one `NC` reductions -/

section ManyOneNC

/-- The nonuniform class `NC = ⋃ i, NC i`: languages decided by polynomial-size De Morgan circuits
of polylogarithmic depth. -/
def NCAll : Set (Language Bool) := ⋃ i : ℕ, NC i

/-- Membership in `NCAll` means membership in `NC i` for some `i`. -/
theorem mem_NCAll_iff {L : Language Bool} : L ∈ NCAll ↔ ∃ i, L ∈ NC i := by
  simp [NCAll]

/-- A multi-output function family `f` with output length `m n` is in `FNC i` if `m` is
polynomially bounded and each slice `f n` is computed by a De Morgan circuit of polynomial size
and depth `O((log n)^i)`. -/
def InFNC (i : ℕ) (m : ℕ → ℕ) (f : ∀ n, (Fin n → Bool) → (Fin (m n) → Bool)) : Prop :=
  PolynomiallyBounded m ∧ ∃ (c : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
    ∀ n, ∃ C : Circuit signature n (m n),
      C.Computes interpretation (f n) ∧
      C.depth ≤ c * (Nat.log 2 n + 1) ^ i ∧
      C.size ≤ s n

/-- `InFNC` is monotone in the polylogarithmic depth exponent `i`. -/
theorem InFNC.mono_level {i j : ℕ} {m : ℕ → ℕ}
    {f : ∀ n, (Fin n → Bool) → (Fin (m n) → Bool)}
    (hij : i ≤ j) (hf : InFNC i m f) : InFNC j m f := by
  rcases hf with ⟨hm, c, s, hs, hC⟩
  refine ⟨hm, c, s, hs, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz⟩ := hC n
  exact ⟨C, hc, hd.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) hij)), hsz⟩

/-- A pure wire-routing circuit of size `0` and depth `0`. -/
def wireCircuit {σ : Signature} {n m : ℕ} (idx : Fin m → Fin n) : Circuit σ n m :=
  ⟨.empty, fun o => .input (idx o)⟩

/-- `wireCircuit idx` computes `fun x o => x (idx o)`. -/
theorem wireCircuit_computes {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {n m : ℕ} (idx : Fin m → Fin n) :
    (wireCircuit (σ := σ) idx).Computes I (fun x o => x (idx o)) :=
  fun _ => funext fun _ => rfl

/-- `wireCircuit idx` has size `0`. -/
@[simp] theorem wireCircuit_size {σ : Signature} {n m : ℕ} (idx : Fin m → Fin n) :
    (wireCircuit (σ := σ) idx).size = 0 := by simp [wireCircuit]

/-- `wireCircuit idx` has depth `0`. -/
@[simp] theorem wireCircuit_depth {σ : Signature} {n m : ℕ} (idx : Fin m → Fin n) :
    (wireCircuit (σ := σ) idx).depth = 0 :=
  Nat.le_zero.mp ((Circuit.depth_le_iff (wireCircuit (σ := σ) idx)).mpr fun _ => le_rfl)

/-- Any polynomially bounded wire projection/duplication/reordering is in `FNC 0`. -/
theorem InFNC.wireMap {m : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (idx : ∀ n, Fin (m n) → Fin n) :
    InFNC 0 m (fun n x o => x (idx n o)) :=
  ⟨hm, 0, fun _ => 0, by fun_prop, fun n =>
    ⟨wireCircuit (idx n), wireCircuit_computes interpretation (idx n), by simp, le_rfl⟩⟩

/-- The identity family is in `FNC 0`. -/
theorem InFNC.id : InFNC 0 (fun n => n) (fun _ x => x) :=
  InFNC.wireMap (by fun_prop) (fun _ => _root_.id)

/-- `InFNC` is closed under sequential composition. -/
theorem InFNC.comp {i j : ℕ} {m₁ m₂ : ℕ → ℕ}
    {f : ∀ n, (Fin n → Bool) → (Fin (m₁ n) → Bool)}
    {g : ∀ n, (Fin n → Bool) → (Fin (m₂ n) → Bool)}
    (hf : InFNC i m₁ f) (hg : InFNC j m₂ g) :
    InFNC (max i j) (fun n => m₂ (m₁ n)) (fun n x => g (m₁ n) (f n x)) := by
  rcases hf with ⟨hm₁, cf, sf, hsf, hCf⟩
  rcases hg with ⟨hm₂, cg, sg, hsg, hCg⟩
  obtain ⟨K, hK⟩ := exists_log_bound_of_polynomiallyBounded hm₁
  refine ⟨by fun_prop, cg * K ^ j + cf, fun n => sf n + sg (m₁ n), by fun_prop, fun n => ?_⟩
  obtain ⟨Cf, hCf_eval, hCf_d, hCf_s⟩ := hCf n
  obtain ⟨Cg, hCg_eval, hCg_d, hCg_s⟩ := hCg (m₁ n)
  refine ⟨Cg.comp Cf, hCf_eval.comp hCg_eval, ?_, ?_⟩
  · have hlog : Nat.log 2 (m₁ n) + 1 ≤ K * (Nat.log 2 n + 1) := hK n (m₁ n) le_rfl
    have hpow_g : (Nat.log 2 (m₁ n) + 1) ^ j ≤ K ^ j * (Nat.log 2 n + 1) ^ max i j :=
      calc
        (Nat.log 2 (m₁ n) + 1) ^ j ≤ (K * (Nat.log 2 n + 1)) ^ j := Nat.pow_le_pow_left hlog j
        _ = K ^ j * (Nat.log 2 n + 1) ^ j := Nat.mul_pow K _ j
        _ ≤ K ^ j * (Nat.log 2 n + 1) ^ max i j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right i j))
    have hpow_f : (Nat.log 2 n + 1) ^ i ≤ (Nat.log 2 n + 1) ^ max i j :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left i j)
    calc
      (Cg.comp Cf).depth ≤ Cg.depth + Cf.depth := Circuit.depth_comp_le Cg Cf
      _ ≤ cg * (Nat.log 2 (m₁ n) + 1) ^ j + cf * (Nat.log 2 n + 1) ^ i :=
        Nat.add_le_add hCg_d hCf_d
      _ ≤ cg * (K ^ j * (Nat.log 2 n + 1) ^ max i j) + cf * (Nat.log 2 n + 1) ^ max i j :=
        Nat.add_le_add (Nat.mul_le_mul_left cg hpow_g) (Nat.mul_le_mul_left cf hpow_f)
      _ = (cg * K ^ j + cf) * (Nat.log 2 n + 1) ^ max i j := by ring
  · rw [Circuit.size_comp]
    exact Nat.add_le_add hCf_s hCg_s

/-- `InFNC` is closed under parallel pairing (`Fin.append`). -/
theorem InFNC.append {i j : ℕ} {m₁ m₂ : ℕ → ℕ}
    {f : ∀ n, (Fin n → Bool) → (Fin (m₁ n) → Bool)}
    {g : ∀ n, (Fin n → Bool) → (Fin (m₂ n) → Bool)}
    (hf : InFNC i m₁ f) (hg : InFNC j m₂ g) :
    InFNC (max i j) (fun n => m₁ n + m₂ n) (fun n x => Fin.append (f n x) (g n x)) := by
  rcases hf with ⟨hm₁, cf, sf, hsf, hCf⟩
  rcases hg with ⟨hm₂, cg, sg, hsg, hCg⟩
  refine ⟨by fun_prop, max cf cg, fun n => sf n + sg n, by fun_prop, fun n => ?_⟩
  obtain ⟨Cf, hCf_eval, hCf_d, hCf_s⟩ := hCf n
  obtain ⟨Cg, hCg_eval, hCg_d, hCg_s⟩ := hCg n
  refine ⟨Cf.append Cg, hCf_eval.append hCg_eval, ?_, ?_⟩
  · refine (Circuit.depth_append_le Cf Cg).trans (max_le ?_ ?_)
    · exact hCf_d.trans (Nat.mul_le_mul (le_max_left cf cg)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left i j)))
    · exact hCg_d.trans (Nat.mul_le_mul (le_max_right cf cg)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right i j)))
  · rw [Circuit.size_append]
    exact Nat.add_le_add hCf_s hCg_s

/-- Many-one `NC^i`-reducibility between Boolean languages: there is an `FNC i` map `f`
preserving language membership on every input length. -/
def NCReducible (i : ℕ) (A B : Language Bool) : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, (Fin n → Bool) → (Fin (m n) → Bool)),
    InFNC i m f ∧ ∀ n (x : Fin n → Bool), List.ofFn x ∈ A ↔ List.ofFn (f n x) ∈ B

/-- Every language reduces to itself in `NC^0`. -/
theorem NCReducible.refl (A : Language Bool) : NCReducible 0 A A :=
  ⟨fun n => n, fun _ x => x, InFNC.id, fun _ _ => Iff.rfl⟩

/-- `NCReducible` is monotone in the depth exponent. -/
theorem NCReducible.mono_level {i j : ℕ} {A B : Language Bool}
    (hij : i ≤ j) (h : NCReducible i A B) : NCReducible j A B := by
  rcases h with ⟨m, f, hf, hmem⟩
  exact ⟨m, f, hf.mono_level hij, hmem⟩

/-- Many-one `NC` reductions compose. -/
theorem NCReducible.trans {i j : ℕ} {A B C : Language Bool}
    (hAB : NCReducible i A B) (hBC : NCReducible j B C) :
    NCReducible (max i j) A C := by
  rcases hAB with ⟨m₁, f, hf, hmem1⟩
  rcases hBC with ⟨m₂, g, hg, hmem2⟩
  exact ⟨fun n => m₂ (m₁ n), fun n x => g (m₁ n) (f n x), hf.comp hg,
    fun n x => (hmem1 n x).trans (hmem2 (m₁ n) (f n x))⟩

/-- `NC` is closed under many-one `NC` reductions: if `A ≤_{NC^i} B` and `B ∈ NC^j`, then
`A ∈ NC^{max i j}`. -/
theorem NCReducible.mem_NC {i j : ℕ} {A B : Language Bool}
    (hAB : NCReducible i A B) (hB : B ∈ NC j) : A ∈ NC (max i j) := by
  rcases hAB with ⟨m, f, ⟨hm, cf, sf, hsf, hCf⟩, hmem⟩
  rcases hB with ⟨cB, sB, hsB, hCB⟩
  obtain ⟨K, hK⟩ := exists_log_bound_of_polynomiallyBounded hm
  refine ⟨cB * K ^ j + cf, fun n => sf n + sB (m n), by fun_prop, fun n => ?_⟩
  obtain ⟨Cf, hCf_eval, hCf_d, hCf_s⟩ := hCf n
  obtain ⟨CB, hCB_eval, hCB_d, hCB_s⟩ := hCB (m n)
  refine ⟨CB.comp Cf, ?_, ?_, ?_⟩
  · intro x
    rw [Circuit.eval_comp, hCf_eval x, hCB_eval (f n x)]
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    simp only [single]
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
    exact (hmem n x).symm
  · have hlog : Nat.log 2 (m n) + 1 ≤ K * (Nat.log 2 n + 1) := hK n (m n) le_rfl
    have hpow_B : (Nat.log 2 (m n) + 1) ^ j ≤ K ^ j * (Nat.log 2 n + 1) ^ max i j :=
      calc
        (Nat.log 2 (m n) + 1) ^ j ≤ (K * (Nat.log 2 n + 1)) ^ j := Nat.pow_le_pow_left hlog j
        _ = K ^ j * (Nat.log 2 n + 1) ^ j := Nat.mul_pow K _ j
        _ ≤ K ^ j * (Nat.log 2 n + 1) ^ max i j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right i j))
    have hpow_f : (Nat.log 2 n + 1) ^ i ≤ (Nat.log 2 n + 1) ^ max i j :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left i j)
    calc
      (CB.comp Cf).depth ≤ CB.depth + Cf.depth := Circuit.depth_comp_le CB Cf
      _ ≤ cB * (Nat.log 2 (m n) + 1) ^ j + cf * (Nat.log 2 n + 1) ^ i :=
        Nat.add_le_add hCB_d hCf_d
      _ ≤ cB * (K ^ j * (Nat.log 2 n + 1) ^ max i j) + cf * (Nat.log 2 n + 1) ^ max i j :=
        Nat.add_le_add (Nat.mul_le_mul_left cB hpow_B) (Nat.mul_le_mul_left cf hpow_f)
      _ = (cB * K ^ j + cf) * (Nat.log 2 n + 1) ^ max i j := by ring
  · rw [Circuit.size_comp]
    exact Nat.add_le_add hCf_s hCB_s

/-- `NCAll` is closed under many-one `NC` reductions. -/
theorem NCReducible.mem_NCAll {i : ℕ} {A B : Language Bool}
    (hAB : NCReducible i A B) (hB : B ∈ NCAll) : A ∈ NCAll := by
  obtain ⟨j, hj⟩ := mem_NCAll_iff.mp hB
  exact mem_NCAll_iff.mpr ⟨max i j, hAB.mem_NC hj⟩

end ManyOneNC

/-! ### Adaptive Oracle-Turing `NC` Reductions -/

section OracleNC

/-- `NC^i` relative to an oracle language `B`: polynomial-size oracle circuits over
`Cslib.Circuits.Boolean.oracleSignature` of depth `O((log n)^i)` and polynomially bounded gate
fan-in. Each oracle gate contributes unit depth, modeling parallel adaptive queries. -/
def NCOracle (i : ℕ) (B : Language Bool) : Set (Language Bool) :=
  {A | ∃ (c : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation B) (single (A.slice n)) ∧
      C.depth ≤ c * (Nat.log 2 n + 1) ^ i ∧
      C.size ≤ s n ∧
      C.FanInAtMost (s n)}

/-- Adaptive oracle-Turing `NC^i`-reducibility from `A` to `B`. -/
def NCTuringReducible (i : ℕ) (A B : Language Bool) : Prop :=
  A ∈ NCOracle i B

/-- Every language in `NC^i` is in `NCOracle i B` for any oracle `B`. -/
theorem NC_subset_NCOracle (i : ℕ) (B : Language Bool) : NC i ⊆ NCOracle i B := by
  rintro A ⟨c, s, hs, hC⟩
  refine ⟨c, fun n => s n + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  refine ⟨C.mapOp toOracle, hCc.mapOp, by simpa using hCd, ?_, ?_⟩
  · rw [Circuit.size_mapOp]
    exact hCs.trans (Nat.le_add_right _ _)
  · exact fanInAtMost_mapOp_toOracle _ (Nat.le_add_left 2 (s n))

/-- `NCTuringReducible` is monotone in the depth exponent. -/
theorem NCTuringReducible.mono_level {i j : ℕ} {A B : Language Bool}
    (hij : i ≤ j) (h : NCTuringReducible i A B) : NCTuringReducible j A B := by
  rcases h with ⟨c, s, hs, hC⟩
  refine ⟨c, s, hs, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs, hCf⟩ := hC n
  exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) hij)),
    hCs, hCf⟩

/-- Every language is oracle-Turing `NC^0`-reducible to itself via a single oracle gate. -/
theorem NCTuringReducible.refl (A : Language Bool) : NCTuringReducible 0 A A := by
  refine ⟨1, fun n => n + 1, by fun_prop, fun n => ?_⟩
  let C : Circuit oracleSignature n 1 := Circuit.oneGate (.query n) id
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    rfl
  · simp [C, Circuit.depth_oneGate]
  · change 1 ≤ n + 1; omega
  · change Program.FanInAtMost (Program.empty.gate _) (n + 1)
    exact ⟨trivial, by change n ≤ n + 1; omega⟩

/-- Every many-one `NC^i` reduction yields an oracle-Turing `NC^i` reduction. -/
theorem NCReducible.toTuring {i : ℕ} {A B : Language Bool}
    (hAB : NCReducible i A B) : NCTuringReducible i A B := by
  rcases hAB with ⟨m, f, ⟨hm, cf, sf, hsf, hCf⟩, hmem⟩
  refine ⟨cf + 1, fun n => sf n + m n + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨Cf, hCf_eval, hCf_d, hCf_s⟩ := hCf n
  let Q : Circuit oracleSignature (m n) 1 := Circuit.oneGate (.query (m n)) id
  let C : Circuit oracleSignature n 1 := Q.comp (Cf.mapOp toOracle)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x
    change (Q.comp (Cf.mapOp toOracle)).eval (oracleInterpretation B) x = single (A.slice n) x
    rw [Circuit.eval_comp, hCf_eval.mapOp x]
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    simp only [Q, Circuit.eval_oneGate, single, oracleInterpretation_query]
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
    exact (hmem n x).symm
  · have hQ_d : Q.depth = 1 := Circuit.depth_oneGate (σ := oracleSignature) (.query (m n)) id
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ i := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      C.depth ≤ Q.depth + (Cf.mapOp toOracle).depth := Circuit.depth_comp_le Q _
      _ = 1 + Cf.depth := by simp [hQ_d]
      _ ≤ 1 + cf * (Nat.log 2 n + 1) ^ i := Nat.add_le_add_left hCf_d 1
      _ ≤ (cf + 1) * (Nat.log 2 n + 1) ^ i := by nlinarith
  · change (Cf.mapOp toOracle).size + Q.size ≤ sf n + m n + 2
    have hQ_s : Q.size = 1 := rfl
    rw [Circuit.size_mapOp, hQ_s]
    omega
  · change ((Cf.mapOp toOracle).program.append _ Q.program).FanInAtMost (sf n + m n + 2)
    refine program_fanInAtMost_append _ _ _
      (fanInAtMost_mapOp_toOracle _ (by omega)) ⟨trivial, ?_⟩
    change m n ≤ sf n + m n + 2
    omega

/-- **Oracle inlining in `NC`**: if `A ∈ NCOracle i B` and `B ∈ NC j`, then `A ∈ NC (i + j)`. -/
theorem NCTuringReducible.mem_NC {i j : ℕ} {A B : Language Bool}
    (hAB : NCTuringReducible i A B) (hB : B ∈ NC j) : A ∈ NC (i + j) := by
  rcases hAB with ⟨cA, sA, hsA, hCA⟩
  rcases hB with ⟨cB, sB, hsB, hCB⟩
  choose D hD_eval hD_d hD_s using hCB
  obtain ⟨c_sB, d_sB, h_sB⟩ := polynomiallyBounded_iff_le.mp hsB
  obtain ⟨K, hK⟩ := exists_log_bound_of_polynomiallyBounded hsA
  refine ⟨(cB * K ^ j + 1) * cA, fun n => sA n * (1 + c_sB * (sA n + 1) ^ d_sB),
    by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs, hCf⟩ := hCA n
  refine ⟨inlineOracle C D, ?_, ?_, ?_⟩
  · intro x
    rw [eval_inlineOracle C hD_eval]
    exact hCc x
  · let b : ℕ := (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j
    have hcost : ∀ op : oracleSignature.Op, oracleSignature.Arity op ≤ sA n →
        oracleDepth D op ≤ b := by
      intro op hop
      cases op with
      | base _ =>
        change 1 ≤ (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j
        have h1 : 1 ≤ cB * K ^ j + 1 := Nat.succ_pos _
        have h2 : 1 ≤ (Nat.log 2 n + 1) ^ j := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      | query q =>
        change (D q).depth ≤ (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j
        have hlog : Nat.log 2 q + 1 ≤ K * (Nat.log 2 n + 1) := hK n q hop
        calc
          (D q).depth ≤ cB * (Nat.log 2 q + 1) ^ j := hD_d q
          _ ≤ cB * (K * (Nat.log 2 n + 1)) ^ j :=
            Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlog j)
          _ = (cB * K ^ j) * (Nat.log 2 n + 1) ^ j := by rw [Nat.mul_pow, mul_assoc]
          _ ≤ (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
    calc
      (inlineOracle C D).depth ≤ C.depthWith (oracleDepth D) := depth_inlineOracle_le C D
      _ ≤ b * C.depth := circuit_depthWith_le_mul_of_fanInAtMost C (oracleDepth D) hCf hcost
      _ ≤ b * (cA * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left b hCd
      _ = ((cB * K ^ j + 1) * cA) * (Nat.log 2 n + 1) ^ (i + j) := by
        dsimp only [b]; rw [pow_add]; ring
  · refine (size_inlineOracle_le C D hCf fun q hq => (hD_s q).trans ((h_sB q).trans
        (Nat.mul_le_mul_left c_sB (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) d_sB)))).trans ?_
    exact Nat.mul_le_mul hCs (max_le (Nat.le_add_right 1 _) (Nat.le_add_left _ 1))

/-- **`NCAll` is closed under oracle-Turing `NC` reductions.** -/
theorem NCTuringReducible.mem_NCAll {i : ℕ} {A B : Language Bool}
    (hAB : NCTuringReducible i A B) (hB : B ∈ NCAll) : A ∈ NCAll := by
  obtain ⟨j, hj⟩ := mem_NCAll_iff.mp hB
  exact mem_NCAll_iff.mpr ⟨i + j, hAB.mem_NC hj⟩

/-- Oracle-Turing `NC` reductions compose (`A ≤_{NC^i}^T B` and `B ≤_{NC^j}^T C` imply
`A ≤_{NC^{i+j}}^T C`). -/
theorem NCTuringReducible.trans {i j : ℕ} {A B C : Language Bool}
    (hAB : NCTuringReducible i A B) (hBC : NCTuringReducible j B C) :
    NCTuringReducible (i + j) A C := by
  rcases hAB with ⟨cA, sA, hsA, hCA⟩
  rcases hBC with ⟨cB, sB, hsB, hCB⟩
  choose D hD_eval hD_d hD_s hD_f using hCB
  obtain ⟨c_sB, d_sB, h_sB⟩ := polynomiallyBounded_iff_le.mp hsB
  obtain ⟨K, hK⟩ := exists_log_bound_of_polynomiallyBounded hsA
  let impl : ∀ op : oracleSignature.Op, Circuit oracleSignature (oracleSignature.Arity op) 1
    | .base op => Circuit.oneGate (.base op) id
    | .query q => D q
  let sOut : ℕ → ℕ := fun n => (sA n + 2) * (1 + c_sB * (sA n + 1) ^ d_sB) + 2
  refine ⟨(cB * K ^ j + 1) * cA, sOut, by fun_prop, fun n => ?_⟩
  obtain ⟨CA, hCA_eval, hCA_d, hCA_s, hCA_f⟩ := hCA n
  refine ⟨CA.simulate impl, ?_, ?_, ?_, ?_⟩
  · intro x
    have hsim : (CA.simulate impl).eval (oracleInterpretation C) =
        CA.eval (oracleInterpretation B) :=
      CA.eval_simulate impl fun op => by
        cases op with
        | base op => exact fun y => funext fun _ => rfl
        | query q => exact hD_eval q
    rw [hsim]
    exact hCA_eval x
  · let b : ℕ := (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j
    have hcost : ∀ op : oracleSignature.Op, oracleSignature.Arity op ≤ sA n →
        (impl op).depth ≤ b := by
      intro op hop
      cases op with
      | base op =>
        have h1d : (impl (.base op)).depth = 1 :=
          Circuit.depth_oneGate (σ := oracleSignature) (.base op) id
        rw [h1d]
        have h1 : 1 ≤ cB * K ^ j + 1 := Nat.succ_pos _
        have h2 : 1 ≤ (Nat.log 2 n + 1) ^ j := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp only [b]
        nlinarith
      | query q =>
        have hlog : Nat.log 2 q + 1 ≤ K * (Nat.log 2 n + 1) := hK n q hop
        calc
          (D q).depth ≤ cB * (Nat.log 2 q + 1) ^ j := hD_d q
          _ ≤ cB * (K * (Nat.log 2 n + 1)) ^ j :=
            Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlog j)
          _ = (cB * K ^ j) * (Nat.log 2 n + 1) ^ j := by rw [Nat.mul_pow, mul_assoc]
          _ ≤ (cB * K ^ j + 1) * (Nat.log 2 n + 1) ^ j :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
    calc
      (CA.simulate impl).depth ≤ CA.depthWith (fun op => (impl op).depth) :=
        CA.depth_simulate_le impl
      _ ≤ b * CA.depth := circuit_depthWith_le_mul_of_fanInAtMost CA _ hCA_f hcost
      _ ≤ b * (cA * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left b hCA_d
      _ = ((cB * K ^ j + 1) * cA) * (Nat.log 2 n + 1) ^ (i + j) := by
        dsimp only [b]; rw [pow_add]; ring
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hfan := Program.fanInAtMost_iff.mp hCA_f
    have hbound : ∑ k : Fin CA.size, (impl (CA.program.lines k).op).size ≤
        CA.size * (1 + c_sB * (sA n + 1) ^ d_sB) := by
      calc
        ∑ k : Fin CA.size, (impl (CA.program.lines k).op).size
            ≤ ∑ _k : Fin CA.size, (1 + c_sB * (sA n + 1) ^ d_sB) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hfan k
          revert hk
          cases (CA.program.lines k).op with
          | base _ => exact fun _ => Nat.le_add_right 1 _
          | query q =>
            intro hq
            have h1 : (D q).size ≤ c_sB * (sA n + 1) ^ d_sB :=
              (hD_s q).trans ((h_sB q).trans
                (Nat.mul_le_mul_left c_sB (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) d_sB)))
            change (D q).size ≤ 1 + c_sB * (sA n + 1) ^ d_sB
            omega
        _ = CA.size * (1 + c_sB * (sA n + 1) ^ d_sB) := by simp
    have hmul := Nat.mul_le_mul_right (1 + c_sB * (sA n + 1) ^ d_sB)
      (hCA_s.trans (Nat.le_add_right (sA n) 2))
    exact hbound.trans (hmul.trans (Nat.le_add_right _ 2))
  · refine circuit_fanInAtMost_simulate CA impl hCA_f fun op hop => ?_
    cases op with
    | base op =>
      refine ⟨trivial, ?_⟩
      have h2 : signature.Arity op ≤ 2 := by cases op <;> simp
      change signature.Arity op ≤ (sA n + 2) * (1 + c_sB * (sA n + 1) ^ d_sB) + 2
      omega
    | query q =>
      have hfq : (D q).FanInAtMost (sB q) := hD_f q
      have hle : sB q ≤ sOut n := by
        have h1 : sB q ≤ c_sB * (sA n + 1) ^ d_sB :=
          (h_sB q).trans (Nat.mul_le_mul_left c_sB
            (Nat.pow_le_pow_left (Nat.add_le_add_right hop 1) d_sB))
        have h2 : 1 ≤ sA n + 2 := by omega
        dsimp only [sOut]
        nlinarith
      exact Program.fanInAtMost_iff.mpr fun k => (Program.fanInAtMost_iff.mp hfq k).trans hle

end OracleNC

/-! ### Language encodings for decision problems -/

section EncodedLanguages

/-- The Boolean language of valid encodings of elements of `A : Set α` under an injective binary
encoding `enc : α ↪ List Bool`. -/
def EncLanguage {α : Type*} (enc : α ↪ List Bool) (A : Set α) : Language Bool :=
  {w | ∃ a ∈ A, enc a = w}

/-- `enc a ∈ EncLanguage enc A ↔ a ∈ A`. -/
theorem mem_encLanguage_iff {α : Type*} (enc : α ↪ List Bool) (A : Set α) (a : α) :
    enc a ∈ EncLanguage enc A ↔ a ∈ A := by
  constructor
  · rintro ⟨a', ha', heq⟩
    rwa [← enc.injective heq]
  · exact fun ha => ⟨a, ha, rfl⟩

end EncodedLanguages

end CslibFrontier.Computability.Circuit.Boolean

end
