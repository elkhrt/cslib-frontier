module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Circuit.Quantum.OutputSupport
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Quantum Circuit Gadgets for `PP ⊆ PostBQP`

This internal module provides the Hadamard–Toffoli circuit gadgets used to prove `PP ⊆ PostBQP`:

- Heterogeneous parallel circuit composition (`matrix_flatMap_mapWires_hetero`).
- Exact classical uncomputation via reversed gate lists (`classicalRun_append_reverse`).
- Single-qubit and block Hadamard amplitude formulas (`eval_hadamard_single_apply`,
  `eval_hadamardCodes_apply_zero`).
- A three-gate Hadamard–Toffoli amplitude halving gadget (`scaleStepCodes`, `scaleCodes`).
- The per-block `PP` bias circuit (`ppBlockCodes`) and its exact postselected amplitudes
  (`eval_ppBlockCodes_apply`).
- The shifted `PP` verifier (`shiftedPPVerifier`), multi-block input framing
  (`copyFrameBlocksCodes`), and polynomial-time counter compilation
  (`computableInPolyTime_counterCodes`).
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Finset Turing.MultiTapeTM

namespace CslibFrontier.Complexity

variable {α : Type}

private theorem getD_of_length_le {β : Type*} (l : List β) (d : β) {n : ℕ} (h : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

private theorem getD_append_left {β : Type*} (l₁ l₂ : List β) (d : β) {n : ℕ} (h : n < l₁.length) :
    (l₁ ++ l₂).getD n d = l₁.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {β : Type*} (l₁ l₂ : List β) (d : β) {n : ℕ}
    (h : l₁.length ≤ n) : (l₁ ++ l₂).getD n d = l₂.getD (n - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem list_all_congr {β : Type*} {l : List β} {p q : β → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Heterogeneous parallel circuit matrix identity: a list of circuits placed on pairwise disjoint
wire embeddings acts independently across all blocks. -/
theorem matrix_flatMap_mapWires_hetero {m N : ℕ}
    (L : List ((Fin m ↪ Fin N) × Circuit m))
    (hL : (L.map Prod.fst).Pairwise fun e e' => ∀ i i', e i ≠ e' i') (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap fun p => Circuit.mapWires p.1 p.2) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ p ∈ L, ∀ i, p.1 i ≠ j) → y j = x j then
        (L.map fun p => (Circuit.matrix p.2 : Matrix _ _ ℂ) (y ∘ p.1) (x ∘ p.1)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons p L ih =>
    obtain ⟨e, C⟩ := p
    rw [List.map_cons, List.pairwise_cons] at hL
    obtain ⟨he, hL⟩ := hL
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hL, Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ (j : Fin N) : Bool := if ∃ i, e i = j then y j else x j
    have hdisj (q : (Fin m ↪ Fin N) × Circuit m) (hq : q ∈ L) (i i' : Fin m) : q.1 i ≠ e i' :=
      fun h => he q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) i' i h.symm
    rw [sum_eq_single z₀]
    · have hz₀e : z₀ ∘ e = y ∘ e := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff e z₀ x := fun j hj => ite_eq_right (by simpa using hj)
      have hcond : (∀ j, (∀ q ∈ L, ∀ i, q.1 i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ q ∈ (e, C) :: L, ∀ i, q.1 i ≠ j) → y j = x j :=
        ⟨fun h j hj => (h j fun q hq => hj q (List.mem_cons_of_mem _ hq)).trans
            (ite_eq_right fun ⟨i, hi⟩ => hj (e, C) List.mem_cons_self i hi),
          fun h j hj => by
            by_cases hj' : ∃ i, e i = j
            · exact (ite_eq_left hj').symm
            · exact (h j (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hj', hj⟩)).trans
                (ite_eq_right hj').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀e, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (q : (Fin m ↪ Fin N) × Circuit m) (hq : q ∈ L) : z₀ ∘ q.1 = x ∘ q.1 :=
          funext fun i => ite_eq_right fun ⟨i', hi'⟩ => hdisj q hq i i' hi'.symm
        rw [List.map_congr_left fun q hq => by rw [hz₀L q hq], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (e i) fun q hq i' => hdisj q hq i' i).symm.trans (ite_eq_left ⟨i, rfl⟩).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans (ite_eq_right hj).symm
    · exact fun h => absurd (mem_univ _) h

/-- Reversing a list of classical gates executes `classicalUnrun`, giving exact uncomputation. -/
theorem classicalRun_reverse {m : ℕ} (gs : List GateCode) (x : Fin m → Bool) :
    GateCode.classicalRun gs.reverse x = GateCode.classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, GateCode.classicalRun_append, ih]
    rfl

/-- Running `gs` followed by `gs.reverse` is the identity for any well-formed classical circuit. -/
theorem classicalRun_append_reverse {m : ℕ} {gs : List GateCode}
    (h : GateCode.IsClassical m gs) (x : Fin m → Bool) :
    GateCode.classicalRun (gs ++ gs.reverse) x = x := by
  rw [GateCode.classicalRun_append, classicalRun_reverse, GateCode.classicalUnrun_classicalRun h]

theorem isClassical_reverse {m : ℕ} {gs : List GateCode}
    (h : GateCode.IsClassical m gs) : GateCode.IsClassical m gs.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

/-- Amplitude action of a single Hadamard gate on wire `t < N`. -/
theorem eval_hadamard_single_apply {N t : ℕ} (ht : t < N) (ψ : Qubits N)
    (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N [(true, t, [])]) ψ).ofLp Y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update Y ⟨t, ht⟩ false) +
          (if Y ⟨t, ht⟩ then -1 else 1) * ψ.ofLp (Function.update Y ⟨t, ht⟩ true)) := by
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr
      (show GateCode.WellFormed N (true, t, []) from ⟨ht, rfl⟩))
  have hC : Circuit.ofCodes N [(true, t, [])] = [pg] := by simp [Circuit.ofCodes, hpg]
  rw [hC, ← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Circuit.eval_cons,
    Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, WithLp.ofLp_sum,
    Finset.sum_apply, ket_apply]
  have hsplit : ∀ X : Fin N → Bool,
      ψ.ofLp X * (∑ c : Bool,
        (if X ⟨t, ht⟩ && c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if Y = Function.update X ⟨t, ht⟩ c then 1 else 0)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if X = Function.update Y ⟨t, ht⟩ false then ψ.ofLp X
         else if X = Function.update Y ⟨t, ht⟩ true then (if Y ⟨t, ht⟩ then -1 else 1) * ψ.ofLp X
         else 0) := by
    intro X
    rw [Fintype.sum_bool]
    have hiff (c : Bool) : Y = Function.update X ⟨t, ht⟩ c ↔
        (Y ⟨t, ht⟩ = c ∧ X = Function.update Y ⟨t, ht⟩ (X ⟨t, ht⟩)) := by
      constructor
      · intro h
        subst h
        refine ⟨by simp, ?_⟩
        ext i
        by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp
        · simp [hi]
      · rintro ⟨hc, hX⟩
        ext i
        by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp [hc]
        · rw [Function.update_of_ne hi, hX, Function.update_of_ne hi]
    by_cases hX0 : X = Function.update Y ⟨t, ht⟩ false
    · have hXne : X ≠ Function.update Y ⟨t, ht⟩ true := by
        intro h; have := congrFun (hX0.symm.trans h) ⟨t, ht⟩; simp at this
      have hXt : X ⟨t, ht⟩ = false := by rw [hX0]; simp
      have h0 : Y = Function.update X ⟨t, ht⟩ false ↔ Y ⟨t, ht⟩ = false := by
        rw [hiff, hXt, and_iff_left hX0]
      have h1 : Y = Function.update X ⟨t, ht⟩ true ↔ Y ⟨t, ht⟩ = true := by
        rw [hiff, hXt, and_iff_left hX0]
      simp only [ite_eq_left hX0, hXt, h0, h1]
      cases Y ⟨t, ht⟩ <;> simp <;> ring
    · by_cases hX1 : X = Function.update Y ⟨t, ht⟩ true
      · have hXt : X ⟨t, ht⟩ = true := by rw [hX1]; simp
        have h0 : Y = Function.update X ⟨t, ht⟩ false ↔ Y ⟨t, ht⟩ = false := by
          rw [hiff, hXt, and_iff_left hX1]
        have h1 : Y = Function.update X ⟨t, ht⟩ true ↔ Y ⟨t, ht⟩ = true := by
          rw [hiff, hXt, and_iff_left hX1]
        simp only [ite_eq_right hX0, ite_eq_left hX1, hXt, h0, h1]
        cases Y ⟨t, ht⟩ <;> simp <;> ring
      · have hno : ∀ c : Bool, Y ≠ Function.update X ⟨t, ht⟩ c := by
          intro c hc
          have hx := (hiff c).mp hc |>.2
          cases hxt : X ⟨t, ht⟩
          · exact hX0 (by simpa [hxt] using hx)
          · exact hX1 (by simpa [hxt] using hx)
        simp only [ite_eq_right hX0, ite_eq_right hX1, ite_eq_right (hno true),
          ite_eq_right (hno false), mul_zero, add_zero]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  congr 1
  have hne : Function.update Y ⟨t, ht⟩ false ≠ Function.update Y ⟨t, ht⟩ true := by
    intro h; have := congrFun h ⟨t, ht⟩; simp at this
  have hadd : ∀ X : Fin N → Bool,
      (if X = Function.update Y ⟨t, ht⟩ false then ψ.ofLp X
       else if X = Function.update Y ⟨t, ht⟩ true then (if Y ⟨t, ht⟩ then -1 else 1) * ψ.ofLp X
       else 0) =
      (if X = Function.update Y ⟨t, ht⟩ false then ψ.ofLp X else 0) +
      (if X = Function.update Y ⟨t, ht⟩ true then (if Y ⟨t, ht⟩ then -1 else 1) * ψ.ofLp X
       else 0) := by
    intro X
    by_cases h0 : X = Function.update Y ⟨t, ht⟩ false
    · subst h0; simp [hne]
    · simp [h0]
  simp_rw [hadd]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- Amplitude of `hadamardCodes o m` at a state `Y` whose block `o .. o + m - 1` is all `false`:
it is `2^{-m/2}` times the sum over all `r : Fin m → Bool`. -/
theorem eval_hadamardCodes_apply_zero {N o m : ℕ} (h : o + m ≤ N) (ψ : Qubits N)
    (Y : Fin N → Bool) (hY : ∀ i : Fin m, Y (blockEmb o h i) = false) :
    (Circuit.eval (Circuit.ofCodes N (hadamardCodes o m)) ψ).ofLp Y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * ∑ r : Fin m → Bool, ψ.ofLp (glue (blockEmb o h) r Y) := by
  induction m generalizing Y with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r Y = Y := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardCodes, hg]
  | succ m ih =>
    have h' : o + m ≤ N := by omega
    have ht : o + m < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range m).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o m
      from rfl]
    change (Circuit.eval (Circuit.ofCodes N [(true, o + m, [])])
      (Circuit.eval (Circuit.ofCodes N (hadamardCodes o m)) ψ)).ofLp Y = _
    rw [eval_hadamard_single_apply ht]
    have hYlast : Y ⟨o + m, ht⟩ = false := by
      have := hY (Fin.last m)
      simpa [blockEmb, add_comm] using this
    simp only [hYlast, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hupd0 : Function.update Y ⟨o + m, ht⟩ false = Y := by
      ext i
      by_cases hi : i = ⟨o + m, ht⟩
      · subst hi; simp [hYlast]
      · simp [hi]
    rw [hupd0]
    have hY' : ∀ i : Fin m, Y (blockEmb o h' i) = false := fun i => by
      have heq : blockEmb o h' i = blockEmb o h (Fin.castSucc i) := Fin.ext rfl
      rw [heq]
      exact hY (Fin.castSucc i)
    have hY1' : ∀ i : Fin m, (Function.update Y ⟨o + m, ht⟩ true) (blockEmb o h' i) = false := by
      intro i
      have hne : blockEmb o h' i ≠ ⟨o + m, ht⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [Function.update_of_ne hne]
      exact hY' i
    rw [ih h' Y hY', ih h' (Function.update Y ⟨o + m, ht⟩ true) hY1', ← mul_add, ← mul_assoc,
      ← pow_succ', ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fintype.sum_bool]
    rw [add_comm (∑ x : Fin m → Bool, _)]
    congr 1
    have hgl (c : Bool) (r : Fin m → Bool) :
        glue (blockEmb o h) (Fin.snoc r c) Y =
          glue (blockEmb o h') r (Function.update Y ⟨o + m, ht⟩ c) := by
      funext i
      rw [glue_blockEmb_apply, glue_blockEmb_apply]
      by_cases hi : o ≤ (i : ℕ) ∧ (i : ℕ) < o + m
      · rw [dite_eq_left ⟨hi.1, by omega⟩, dite_eq_left hi]
        have : (⟨i - o, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i - o, by omega⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · by_cases hil : (i : ℕ) = o + m
        · rw [dite_eq_left (by omega), dite_eq_right hi]
          have : (⟨i - o, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
          rw [this, Fin.snoc_last]
          have hi' : i = ⟨o + m, ht⟩ := Fin.ext hil
          rw [hi', Function.update_self]
        · rw [dite_eq_right (by omega), dite_eq_right hi,
            Function.update_of_ne (fun heq => hil (congrArg Fin.val heq))]
    simp only [Fin.snocEquiv_apply, hgl, Finset.sum_add_distrib, hupd0]

/-- One step of the Hadamard–Toffoli amplitude halving gadget: `H w; Toffoli(b, w → a); H w`. -/
def scaleStepCodes (b w a : ℕ) : List GateCode :=
  [(true, w, []), (false, a, [b, w]), (true, w, [])]

theorem wellFormed_scaleStepCodes {N b w a : ℕ}
    (hb : b < N) (hw : w < N) (ha : a < N) (hbw : b ≠ w) (hba : b ≠ a) (hwa : w ≠ a) :
    ∀ g ∈ scaleStepCodes b w a, GateCode.WellFormed N g := by
  intro g hg
  simp only [scaleStepCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨hw, rfl⟩
  · refine ⟨by simp, ?_, ?_⟩
    · simp [hba.symm, hwa.symm, hbw]
    · simp [ha, hb, hw]
  · exact ⟨hw, rfl⟩

/-- **Exact amplitude halving**: if `ψ` vanishes whenever `w = true` or `a = true`, then after
`scaleStepCodes b w a`, the amplitude at any basis state `Y` with `Y w = false` and `Y a = false`
is multiplied by `1 / 2` when `Y b = true` and unchanged when `Y b = false`. -/
theorem eval_scaleStepCodes_apply {N b w a : ℕ}
    (hb : b < N) (hw : w < N) (ha : a < N) (hbw : b ≠ w) (hba : b ≠ a) (hwa : w ≠ a)
    (ψ : Qubits N)
    (hsupp : ∀ Z : Fin N → Bool, (Z ⟨w, hw⟩ = true ∨ Z ⟨a, ha⟩ = true) → ψ.ofLp Z = 0)
    (Y : Fin N → Bool) (hYw : Y ⟨w, hw⟩ = false) (hYa : Y ⟨a, ha⟩ = false) :
    (Circuit.eval (Circuit.ofCodes N (scaleStepCodes b w a)) ψ).ofLp Y =
      (if Y ⟨b, hb⟩ then (2 : ℂ)⁻¹ else 1) * ψ.ofLp Y := by
  have htof : GateCode.IsClassical N [(false, a, [b, w])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp, by simp [hba.symm, hwa.symm, hbw], by simp [ha, hb, hw]⟩
  have hsplit : scaleStepCodes b w a = [(true, w, [])] ++ [(false, a, [b, w])] ++ [(true, w, [])] :=
    rfl
  rw [hsplit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.eval_append, eval_hadamard_single_apply hw]
  simp only [hYw, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hupd0 : Function.update Y ⟨w, hw⟩ false = Y := by
    ext i; by_cases hi : i = ⟨w, hw⟩
    · subst hi; simp [hYw]
    · simp [hi]
  rw [hupd0, Circuit.eval_ofCodes_apply htof, Circuit.eval_ofCodes_apply htof]
  have hunrun (Z : Fin N → Bool) :
      GateCode.classicalUnrun [(false, a, [b, w])] Z =
        Function.update Z ⟨a, ha⟩ (Z ⟨a, ha⟩ ^^ (Z ⟨b, hb⟩ && Z ⟨w, hw⟩)) := by
    simp [GateCode.classicalUnrun, GateCode.classicalStep, ha, readBit_of_lt _ hb,
      readBit_of_lt _ hw]
  rw [hunrun Y, hunrun (Function.update Y ⟨w, hw⟩ true)]
  have hne_ba : (⟨b, hb⟩ : Fin N) ≠ ⟨a, ha⟩ := fun h => hba (Fin.mk.inj h)
  have hne_wa : (⟨w, hw⟩ : Fin N) ≠ ⟨a, ha⟩ := fun h => hwa (Fin.mk.inj h)
  have hne_bw : (⟨b, hb⟩ : Fin N) ≠ ⟨w, hw⟩ := fun h => hbw (Fin.mk.inj h)
  have hY_noflip : Function.update Y ⟨a, ha⟩ (Y ⟨a, ha⟩ ^^ (Y ⟨b, hb⟩ && Y ⟨w, hw⟩)) = Y := by
    rw [hYw, Bool.and_false, Bool.xor_false]
    ext i; by_cases hi : i = ⟨a, ha⟩
    · subst hi; simp
    · simp [hi]
  rw [hY_noflip, eval_hadamard_single_apply hw, eval_hadamard_single_apply hw]
  have h1 : (Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩
      ((Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ ^^
        ((Function.update Y ⟨w, hw⟩ true) ⟨b, hb⟩ &&
          (Function.update Y ⟨w, hw⟩ true) ⟨w, hw⟩))) =
      Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ (Y ⟨b, hb⟩) := by
    simp [Function.update_of_ne hne_wa.symm, Function.update_of_ne hne_bw, hYa]
  rw [h1]
  have hw_at : (Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ (Y ⟨b, hb⟩)) ⟨w, hw⟩ =
      true := by
    rw [Function.update_of_ne hne_wa, Function.update_self]
  simp only [hYw, hw_at, Bool.false_eq_true, ↓reduceIte, one_mul, hupd0]
  have hψ_wtrue : ψ.ofLp (Function.update Y ⟨w, hw⟩ true) = 0 :=
    hsupp _ (Or.inl (by simp))
  rw [hψ_wtrue, add_zero]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases hYb : Y ⟨b, hb⟩
  · have ha_same : Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ false =
        Function.update Y ⟨w, hw⟩ true := by
      ext i
      by_cases hi : i = ⟨a, ha⟩
      · subst hi; rw [Function.update_self, Function.update_of_ne hne_wa.symm, hYa]
      · rw [Function.update_of_ne hi]
    rw [ha_same]
    have hupd_back : Function.update (Function.update Y ⟨w, hw⟩ true) ⟨w, hw⟩ false = Y := by
      rw [Function.update_idem, hupd0]
    have hupd_true : Function.update (Function.update Y ⟨w, hw⟩ true) ⟨w, hw⟩ true =
        Function.update Y ⟨w, hw⟩ true := Function.update_idem _ _ _
    rw [hupd_back, hupd_true, hψ_wtrue, mul_zero, add_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← mul_add, ← mul_assoc, hsq]
    ring
  · have hz1 : ψ.ofLp (Function.update
        (Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ true) ⟨w, hw⟩ false) = 0 :=
      hsupp _ (Or.inr (by rw [Function.update_of_ne hne_wa.symm, Function.update_self]))
    have hz2 : ψ.ofLp (Function.update
        (Function.update (Function.update Y ⟨w, hw⟩ true) ⟨a, ha⟩ true) ⟨w, hw⟩ true) = 0 :=
      hsupp _ (Or.inr (by rw [Function.update_of_ne hne_wa.symm, Function.update_self]))
    rw [hz1, hz2]
    simp only [↓reduceIte, mul_zero, add_zero, ← mul_assoc, hsq]

/-- `k` repeated amplitude-halving steps on pairs `(base + 2*j, base + 2*j + 1)` for `j < k`. -/
def scaleCodes (b base k : ℕ) : List GateCode :=
  (List.range k).flatMap fun j => scaleStepCodes b (base + 2 * j) (base + 2 * j + 1)

theorem wellFormed_scaleCodes {N b base k : ℕ}
    (hb : b < base) (hN : base + 2 * k ≤ N) :
    ∀ g ∈ scaleCodes b base k, GateCode.WellFormed N g := by
  intro g hg
  obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
  have hj := List.mem_range.mp hj
  exact wellFormed_scaleStepCodes (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) g hg

theorem eval_scaleCodes_apply {N b base k : ℕ}
    (hb : b < base) (hN : base + 2 * k ≤ N) (ψ : Qubits N)
    (hsupp : ∀ Z : Fin N → Bool,
      (∃ (j : ℕ) (hj : j < 2 * k), Z ⟨base + j, by omega⟩ = true) → ψ.ofLp Z = 0)
    (Y : Fin N → Bool) (hY : ∀ (j : ℕ) (hj : j < 2 * k), Y ⟨base + j, by omega⟩ = false) :
    (Circuit.eval (Circuit.ofCodes N (scaleCodes b base k)) ψ).ofLp Y =
      (if Y ⟨b, by omega⟩ then ((2 : ℂ)⁻¹) ^ k else 1) * ψ.ofLp Y := by
  induction k generalizing Y with
  | zero =>
    simp [scaleCodes]
  | succ k ih =>
    have hstep : scaleCodes b base (k + 1) =
        scaleCodes b base k ++ scaleStepCodes b (base + 2 * k) (base + 2 * k + 1) := by
      simp [scaleCodes, List.range_succ, List.flatMap_append]
    rw [hstep, Circuit.ofCodes_append, Circuit.eval_append]
    have hsupp_k : ∀ Z : Fin N → Bool,
        (Z ⟨base + 2 * k, by omega⟩ = true ∨ Z ⟨base + 2 * k + 1, by omega⟩ = true) →
        (Circuit.eval (Circuit.ofCodes N (scaleCodes b base k)) ψ).ofLp Z = 0 := by
      intro Z hZ
      rw [← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun X _ => ?_
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hX : X ⟨base + 2 * k, by omega⟩ = true ∨ X ⟨base + 2 * k + 1, by omega⟩ = true
      · have hψX : ψ.ofLp X = 0 := by
          rcases hX with h0 | h1
          · exact hsupp X ⟨2 * k, by omega, h0⟩
          · exact hsupp X ⟨2 * k + 1, by omega, h1⟩
        rw [hψX, zero_mul]
      · push Not at hX
        rcases hZ with hZ0 | hZ1
        · have hnot : base + 2 * k ∉ GateCode.targets (scaleCodes b base k) := by
            rw [GateCode.mem_targets_iff]
            simp only [scaleCodes, List.mem_flatMap, List.mem_range, scaleStepCodes,
              List.mem_cons, List.not_mem_nil, or_false]
            rintro ⟨g, ⟨j, hj, rfl | rfl | rfl⟩, hg⟩ <;> simp at hg <;> omega
          have hrun := run_ofCodes_apply_eq_zero_of_not_mem_targets
            (wellFormed_scaleCodes hb (by omega)) X Z ⟨base + 2 * k, by omega⟩ hnot
            (by rw [hZ0]; exact ne_of_eq_of_ne rfl (Ne.symm hX.1))
          change ψ.ofLp X * (Circuit.run (Circuit.ofCodes N (scaleCodes b base k)) X).ofLp Z = 0
          rw [hrun, mul_zero]
        · have hnot : base + 2 * k + 1 ∉ GateCode.targets (scaleCodes b base k) := by
            rw [GateCode.mem_targets_iff]
            simp only [scaleCodes, List.mem_flatMap, List.mem_range, scaleStepCodes,
              List.mem_cons, List.not_mem_nil, or_false]
            rintro ⟨g, ⟨j, hj, rfl | rfl | rfl⟩, hg⟩ <;> simp at hg <;> omega
          have hrun := run_ofCodes_apply_eq_zero_of_not_mem_targets
            (wellFormed_scaleCodes hb (by omega)) X Z ⟨base + 2 * k + 1, by omega⟩ hnot
            (by rw [hZ1]; exact ne_of_eq_of_ne rfl (Ne.symm hX.2))
          change ψ.ofLp X * (Circuit.run (Circuit.ofCodes N (scaleCodes b base k)) X).ofLp Z = 0
          rw [hrun, mul_zero]
    rw [eval_scaleStepCodes_apply (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) _ hsupp_k Y (hY (2 * k) (by omega)) (hY (2 * k + 1) (by omega)),
      ih (by omega) (fun Z ⟨j, hj, hZj⟩ => hsupp Z ⟨j, by omega, hZj⟩) Y
        (fun j hj => hY j (by omega)), ← mul_assoc]
    congr 1
    cases Y ⟨b, by omega⟩ <;> simp [pow_succ']

/-- Single-block quantum circuit for a Boolean circuit `code` on `2n + 1 + m` input bits (`frame x`
plus `m` random bits `r`), scaled by relative weight `2^{-k}` on the `|0⟩` branch of bias qubit
`b = 2n + 1 + m + code.1.length + 1`. Total block width is `2n + 1 + m + code.1.length + 2 + 2m`. -/
def ppBlockCodes (n m k : ℕ) (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    List GateCode :=
  let L := 2 * n + 1 + m
  let z := L + code.1.length
  let b := z + 1
  let out := Reversible.outQubit z (code.2.getD 0 0)
  let rev := Reversible.codes L z code.1
  hadamardCodes (2 * n + 1) m ++
    rev ++ [(false, b, [out])] ++ rev.reverse ++
    [(false, b, []), (true, b, [])] ++
    hadamardCodes (2 * n + 1) m ++
    [(false, b, [])] ++
    scaleCodes b (b + 1) k ++
    [(false, b, []), (true, b, [])]

theorem wellFormed_ppBlockCodes {n m k : ℕ} (hk : k ≤ m)
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    ∀ g ∈ ppBlockCodes n m k code,
      GateCode.WellFormed (2 * n + 1 + m + code.1.length + 2 + 2 * m) g := by
  let L := 2 * n + 1 + m
  let z := L + code.1.length
  let b := z + 1
  let W := L + code.1.length + 2 + 2 * m
  have hrev : GateCode.IsClassical W (Reversible.codes L z code.1) :=
    Reversible.isClassical_codes le_rfl (by dsimp only [W, z, L]; omega)
  have hout_lt : Reversible.outQubit z (code.2.getD 0 0) < b := by
    dsimp only [b, z, L, Reversible.outQubit]; omega
  intro g hg
  simp only [ppBlockCodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((((((((hg | hg) | rfl) | hg) | rfl | rfl) | hg) | rfl) | hg) | rfl | rfl)
  · exact wellFormed_hadamardCodes (by omega) g hg
  · exact (hrev g hg).2
  · refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      dsimp only [b, z, L] at hout_lt
      exact ⟨hout_lt.ne', not_false⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by omega, hout_lt.trans (by dsimp only [W, b, z, L]; omega)⟩
  · exact (isClassical_reverse hrev g hg).2
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact ⟨by omega, rfl⟩
  · exact wellFormed_hadamardCodes (by omega) g hg
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact wellFormed_scaleCodes (by omega) (by omega) g hg
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact ⟨by omega, rfl⟩

private theorem reversible_codes_lt {L z b : ℕ} (hz : z < b)
    (gates : List (Circuits.Boolean.Op × List ℕ)) (hLz : L + gates.length ≤ z) :
    ∀ g ∈ Reversible.codes L z gates, g.2.1 < b ∧ ∀ c ∈ g.2.2, c < b := by
  intro g hg
  obtain ⟨⟨⟨op, args⟩, idx⟩, hp, hg⟩ := List.mem_flatMap.mp hg
  have hp' := (List.mem_zipIdx hp).2.1
  have hsub : L + idx < z := by omega
  have harg_lt (i : ℕ) : Reversible.argQubit z (L + idx) args i < b := by
    rcases Reversible.argQubit_lt_or_eq z (L + idx) args i with h1 | h1 <;> omega
  cases op with
  | const v =>
    cases v
    · simp [Reversible.gateCodes] at hg
    · simp only [Reversible.gateCodes, ↓reduceIte, List.mem_singleton] at hg
      subst hg; simp; omega
  | not =>
    simp only [Reversible.gateCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [harg_lt] <;> omega
  | and =>
    simp only [Reversible.gateCodes] at hg
    split_ifs at hg <;> simp only [List.mem_singleton] at hg <;> subst hg <;>
      simp [harg_lt] <;> omega
  | or =>
    simp only [Reversible.gateCodes] at hg
    split_ifs at hg <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    · subst hg; simp [harg_lt]; omega
    · rcases hg with rfl | rfl | rfl <;> simp [harg_lt] <;> omega

/-- Exact postselected amplitudes of `ppBlockCodes`: starting from
`|frame x⟩ |0^m⟩ |0^{G+1}⟩ |0⟩ |0^{2m}⟩`, every basis state `Y` whose `r`-block (`2n+1..L-1`)
and `scale`-block (`b+1..b+2m`) are all `false` has nonzero amplitude only when `Y` agrees with
`frame x` on `0..2n` and has `0^{G+1}` on `L..L+G`, in which case its amplitude is
`((2 : ℂ)⁻¹ ^ k + Δ / 2^m) / 2` for `Y b = false` and `((2 : ℂ)⁻¹ ^ k - Δ / 2^m) / 2` for
`Y b = true`, where `Δ = 2 s - 2^m`. -/
theorem eval_ppBlockCodes_apply {n m k : ℕ} (hk : k ≤ m)
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) (x : List Bool) (hx : x.length = n)
    (Y : Fin (2 * n + 1 + m + code.1.length + 2 + 2 * m) → Bool)
    (hYr : ∀ i : Fin m, Y ⟨2 * n + 1 + i.1, by omega⟩ = false)
    (hYs : ∀ (j : ℕ) (hj : j < 2 * m),
      Y ⟨2 * n + 1 + m + code.1.length + 2 + j, by omega⟩ = false) :
    let W := 2 * n + 1 + m + code.1.length + 2 + 2 * m
    let X₀ : Fin W → Bool := inputState W (frame x)
    let b := 2 * n + 1 + m + code.1.length + 1
    let s : ℕ := (univ.filter fun r : Fin m → Bool =>
      Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true).card
    let Δ : ℂ := ((2 * (s : ℤ) - (2 ^ m : ℤ) : ℤ) : ℂ)
    (Circuit.eval (Circuit.ofCodes W (ppBlockCodes n m k code)) (ket X₀)).ofLp Y =
      if ∀ q : Fin W, q.1 ≠ b → Y q = X₀ q then
        if Y ⟨b, by omega⟩ then (((2 : ℂ)⁻¹) ^ k - Δ / (2 : ℂ) ^ m) / 2
        else (((2 : ℂ)⁻¹) ^ k + Δ / (2 : ℂ) ^ m) / 2
      else 0 := by
  intro W X₀ b s Δ
  let L := 2 * n + 1 + m
  let z := L + code.1.length
  let out := Reversible.outQubit z (code.2.getD 0 0)
  let rev := Reversible.codes L z code.1
  have hb_lt_W : b < W := by dsimp only [b, W]; omega
  have hL : (frame x).length = 2 * n + 1 := by simp [length_frame, hx]
  have hX₀_bit (q : ℕ) : readBit X₀ q = (frame x).getD q false :=
    readBit_inputState (by dsimp only [W]; omega) q
  have hX₀_ge (q : ℕ) (hq : 2 * n + 1 ≤ q) : readBit X₀ q = false :=
    readBit_inputState_of_le (by omega)
  have hrev_cl : GateCode.IsClassical W rev :=
    Reversible.isClassical_codes le_rfl (by dsimp only [W, z, L]; omega)
  have hstep_cl : GateCode.IsClassical W (rev ++ [(false, b, [out])] ++ rev.reverse) := by
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨hrev_cl, ?_⟩,
      isClassical_reverse hrev_cl⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    have hout : out < b := by dsimp only [out, b, z, L, Reversible.outQubit]; omega
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hrm : (2 * n + 1) + m ≤ W := by dsimp only [W]; omega
  have hrev_lt : ∀ g ∈ rev, g.2.1 < b ∧ ∀ c ∈ g.2.2, c < b :=
    reversible_codes_lt (by dsimp only [b, z, L]; omega) code.1 le_rfl
  have hcompute (r : Fin m → Bool) :
      GateCode.classicalRun (rev ++ [(false, b, [out])] ++ rev.reverse)
          (glue (blockEmb (2 * n + 1) hrm) r X₀) =
        Function.update (glue (blockEmb (2 * n + 1) hrm) r X₀) ⟨b, hb_lt_W⟩
          (Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)) := by
    let Xr := glue (blockEmb (2 * n + 1) hrm) r X₀
    have hXr_read (p : ℕ) : readBit Xr p = (frame x ++ List.ofFn r).getD p false := by
      by_cases hp : p < W
      · rw [readBit_of_lt _ hp]
        dsimp only [Xr]
        rw [glue_blockEmb_apply]
        split_ifs with h1
        · dsimp only at h1
          rw [getD_append_right _ _ _ (by omega), hL, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_ofFn]
        · dsimp only at h1
          by_cases hp2 : p < 2 * n + 1
          · rw [getD_append_left _ _ _ (by omega)]
            exact readBit_of_lt X₀ hp ▸ hX₀_bit p
          · rw [getD_of_length_le _ _ (by simp [hL]; omega)]
            exact readBit_of_lt X₀ hp ▸ hX₀_ge p (by omega)
      · rw [readBit_of_le _ (not_lt.mp hp),
          getD_of_length_le _ _ (by simp [hL]; dsimp only [W] at hp; omega)]
    have hrev_read := Reversible.readBit_classicalRun_codes (W := W) (n := L) (z := z)
      (gates := code.1) le_rfl (by dsimp only [W, z, L]; omega)
      (xs := frame x ++ List.ofFn r) (by simp [hL, L]) hXr_read
    have hout_val : readBit (GateCode.classicalRun rev Xr) out =
        Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) := by
      rw [hrev_read, Circuits.Boolean.evalOutput]
      dsimp only [out, Reversible.outQubit]
      have hlen : (Circuits.evalCode Circuits.Boolean.interpretation false
          (frame x ++ List.ofFn r) code.1).length = z := by simp [hL, L, z]
      rcases le_or_gt z (code.2.getD 0 0) with hle | hlt
      · rw [min_eq_left hle, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right hlt.le]
    have hcomm (gs : List GateCode) (hgs : ∀ g ∈ gs, g.2.1 < b ∧ ∀ c ∈ g.2.2, c < b)
        (Z : Fin W → Bool) (v : Bool) :
        GateCode.classicalRun gs (Function.update Z ⟨b, hb_lt_W⟩ v) =
          Function.update (GateCode.classicalRun gs Z) ⟨b, hb_lt_W⟩ v := by
      induction gs generalizing Z with
      | nil => rfl
      | cons g gs ih =>
        obtain ⟨ht, hcs⟩ := hgs g List.mem_cons_self
        have hstep_comm (U : Fin W → Bool) :
            GateCode.classicalStep g (Function.update U ⟨b, hb_lt_W⟩ v) =
              Function.update (GateCode.classicalStep g U) ⟨b, hb_lt_W⟩ v := by
          refine funext_readBit fun c => ?_
          have hall : g.2.2.all (readBit (Function.update U ⟨b, hb_lt_W⟩ v)) =
              g.2.2.all (readBit U) :=
            list_all_congr fun q hq => by
              have hqb : q < b := hcs q hq
              have hqW : q < W := hqb.trans hb_lt_W
              rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
                Function.update_of_ne (fun h => by
                  have hval : q = b := congrArg Fin.val h
                  omega)]
          by_cases hcb : c = b
          · subst hcb
            rw [GateCode.readBit_classicalStep, readBit_of_lt _ hb_lt_W, readBit_of_lt _ hb_lt_W,
              Function.update_self, Function.update_self,
              show decide (b = g.2.1 ∧ g.2.1 < W) = false by
                rw [decide_eq_false_iff_not]; omega, Bool.false_and, Bool.xor_false]
          · by_cases hcW : c < W
            · have hne_cb : (⟨c, hcW⟩ : Fin W) ≠ ⟨b, hb_lt_W⟩ := fun h => hcb (congrArg Fin.val h)
              rw [GateCode.readBit_classicalStep, readBit_of_lt _ hcW,
                Function.update_of_ne hne_cb, ← readBit_of_lt U hcW, hall,
                readBit_of_lt (Function.update (g.classicalStep U) ⟨b, hb_lt_W⟩ v) hcW,
                Function.update_of_ne hne_cb, ← readBit_of_lt (g.classicalStep U) hcW,
                GateCode.readBit_classicalStep]
            · rw [GateCode.readBit_classicalStep, readBit_of_le _ (not_lt.mp hcW),
                readBit_of_le _ (not_lt.mp hcW),
                show decide (c = g.2.1 ∧ g.2.1 < W) = false by
                  rw [decide_eq_false_iff_not]; omega, Bool.false_and, Bool.xor_false]
        rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, hstep_comm Z,
          ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
    rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
    have hcnot : GateCode.classicalRun [(false, b, [out])] (GateCode.classicalRun rev Xr) =
        Function.update (GateCode.classicalRun rev Xr) ⟨b, hb_lt_W⟩
          (Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)) := by
      have hb0 : readBit (GateCode.classicalRun rev Xr) b = false := by
        rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => (hrev_lt g hg).1.ne),
          hXr_read, getD_of_length_le _ _ (by simp [hL]; dsimp only [b]; omega)]
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep,
        GateCode.target_mk, GateCode.controls_mk, hb_lt_W, ↓reduceDIte,
        List.all_cons, List.all_nil, Bool.and_true, hout_val]
      have hb0' : (GateCode.classicalRun rev Xr) ⟨b, hb_lt_W⟩ = false := by
        rwa [← readBit_of_lt (GateCode.classicalRun rev Xr) hb_lt_W]
      rw [hb0', Bool.false_xor]
    rw [hcnot, hcomm rev.reverse (fun g hg => hrev_lt g (List.mem_reverse.mp hg)),
      classicalRun_reverse, GateCode.classicalUnrun_classicalRun hrev_cl]
  let pre := hadamardCodes (2 * n + 1) m ++ rev ++ [(false, b, [out])] ++ rev.reverse ++
    [(false, b, []), (true, b, [])] ++ hadamardCodes (2 * n + 1) m
  let ψ₁ := Circuit.eval (Circuit.ofCodes W pre) (ket X₀)
  have hpre_eq : ppBlockCodes n m k code =
      pre ++ [(false, b, [])] ++ scaleCodes b (b + 1) k ++ [(false, b, []), (true, b, [])] := by
    simp only [ppBlockCodes, pre, rev, out, b, z, L, List.append_assoc]
  have hψ₁_zero (Z : Fin W → Bool) (hZr : ∀ i : Fin m, Z (blockEmb (2 * n + 1) hrm i) = false) :
      ψ₁.ofLp Z =
        if ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q then
          if Z ⟨b, hb_lt_W⟩ then Δ / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ))
          else 1 / (Real.sqrt 2 : ℂ)
        else 0 := by
    set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := by
      dsimp only [s2]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hs2_pow : s2 ^ m * s2 ^ m = ((2 : ℂ) ^ m)⁻¹ := by
      rw [← mul_pow, hs2_sq, inv_pow]
    set mid := hadamardCodes (2 * n + 1) m ++ rev ++ [(false, b, [out])] ++ rev.reverse ++
      [(false, b, []), (true, b, [])]
    set φ := Circuit.eval (Circuit.ofCodes W mid) (ket X₀)
    have hpre_mid : pre = mid ++ hadamardCodes (2 * n + 1) m := rfl
    have hψ₁_eq : ψ₁ = Circuit.eval (Circuit.ofCodes W (hadamardCodes (2 * n + 1) m)) φ := by
      dsimp only [ψ₁, φ]
      rw [hpre_mid, Circuit.ofCodes_append, Circuit.eval_append]
    rw [hψ₁_eq, eval_hadamardCodes_apply_zero hrm φ Z hZr]
    have hφ_eq : φ = ∑ r : Fin m → Bool,
        (s2 ^ m * s2) •
          (ket (Function.update (glue (blockEmb (2 * n + 1) hrm) r X₀) ⟨b, hb_lt_W⟩ false) +
           (if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)
            then (1 : ℂ) else -1) •
             ket (Function.update (glue (blockEmb (2 * n + 1) hrm) r X₀) ⟨b, hb_lt_W⟩ true)) := by
      have hmid_split : mid =
          hadamardCodes (2 * n + 1) m ++ (rev ++ [(false, b, [out])] ++ rev.reverse) ++
          [(false, b, [])] ++ [(true, b, [])] := by
        simp only [mid, List.append_assoc, List.cons_append, List.nil_append]
      have hX_cl : GateCode.IsClassical W [(false, b, [])] := fun g hg => by
        rw [List.mem_singleton.mp hg]; exact ⟨rfl, by simp, by simp, by simp; omega⟩
      have hX₀_r : ∀ i : Fin m, X₀ (blockEmb (2 * n + 1) hrm i) = false := fun i => by
        rw [← readBit_fin X₀, blockEmb_apply_val]; exact hX₀_ge _ (by omega)
      dsimp only [φ]
      rw [hmid_split, Circuit.ofCodes_append, Circuit.ofCodes_append,
        Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
        eval_hadamardCodes_ket hrm X₀ hX₀_r, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, map_smul, map_smul, Circuit.eval_ofCodes_ket hstep_cl, hcompute r,
        Circuit.eval_ofCodes_ket hX_cl]
      have hflip : GateCode.classicalRun [(false, b, [])]
          (Function.update (glue (blockEmb (2 * n + 1) hrm) r X₀) ⟨b, hb_lt_W⟩
            (Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0))) =
          Function.update (glue (blockEmb (2 * n + 1) hrm) r X₀) ⟨b, hb_lt_W⟩
            !(Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)) := by
        simp [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep,
          hb_lt_W, Function.update_idem]
      rw [hflip]
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (GateCode.isSome_toPlacedGate?_iff.mpr
          (show GateCode.WellFormed W (true, b, []) from ⟨hb_lt_W, rfl⟩))
      have hC : Circuit.ofCodes W [(true, b, [])] = [pg] := by simp [Circuit.ofCodes, hpg]
      rw [hC, Circuit.eval_cons, Circuit.eval_nil,
        GateCode.eval_toPlacedGate_hadamard_ket hpg hb_lt_W, Fintype.sum_bool, add_comm]
      simp only [Function.update_self, Function.update_idem, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, one_mul, smul_add, smul_smul]
      cases Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) <;>
        simp [s2, mul_comm]
    have hφ_at (r : Fin m → Bool) :
        φ.ofLp (glue (blockEmb (2 * n + 1) hrm) r Z) =
          if ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q then
            (s2 ^ m * s2) *
              (if Z ⟨b, hb_lt_W⟩ then
                if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)
                then 1 else -1
               else 1)
          else 0 := by
      rw [hφ_eq, WithLp.ofLp_sum, Finset.sum_apply]
      have hterm (r' : Fin m → Bool) :
          ((s2 ^ m * s2) •
            (ket (Function.update (glue (blockEmb (2 * n + 1) hrm) r' X₀) ⟨b, hb_lt_W⟩ false) +
             (if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r') code.1 (code.2.getD 0 0)
              then (1 : ℂ) else -1) •
               ket (Function.update (glue (blockEmb (2 * n + 1) hrm) r' X₀)
                 ⟨b, hb_lt_W⟩ true))).ofLp
            (glue (blockEmb (2 * n + 1) hrm) r Z) =
          if r' = r ∧ ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q then
            (s2 ^ m * s2) *
              (if Z ⟨b, hb_lt_W⟩ then
                if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0)
                then 1 else -1
               else 1)
          else 0 := by
        have hgl_eq (c : Bool) :
            glue (blockEmb (2 * n + 1) hrm) r Z =
              Function.update (glue (blockEmb (2 * n + 1) hrm) r' X₀) ⟨b, hb_lt_W⟩ c ↔
            r' = r ∧ Z ⟨b, hb_lt_W⟩ = c ∧ ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q := by
          constructor
          · intro h
            have hrr : r' = r := by
              funext i
              have hi := congrFun h (blockEmb (2 * n + 1) hrm i)
              have hne : blockEmb (2 * n + 1) hrm i ≠ ⟨b, hb_lt_W⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this; dsimp only [b] at this; omega
              rw [glue_apply_emb, Function.update_of_ne hne, glue_apply_emb] at hi
              exact hi.symm
            have hZb : Z ⟨b, hb_lt_W⟩ = c := by
              have hb' := congrFun h ⟨b, hb_lt_W⟩
              rw [Function.update_self, glue_of_not _ _ _ (fun i heq => by
                have := congrArg Fin.val heq; simp at this; dsimp only [b] at this; omega)] at hb'
              exact hb'
            refine ⟨hrr, hZb, fun q hq => ?_⟩
            by_cases hqm : ∃ i : Fin m, blockEmb (2 * n + 1) hrm i = q
            · obtain ⟨i, rfl⟩ := hqm
              rw [hZr i, ← readBit_fin X₀, blockEmb_apply_val, hX₀_ge _ (by omega)]
            · have hq' := congrFun h q
              rw [Function.update_of_ne (fun heq => hq (congrArg Fin.val heq)),
                glue_of_not _ _ _ (forall_not_of_not_exists hqm),
                glue_of_not _ _ _ (forall_not_of_not_exists hqm)] at hq'
              exact hq'
          · rintro ⟨rfl, hZb, hrest⟩
            funext q
            by_cases hqb : q = ⟨b, hb_lt_W⟩
            · subst hqb
              rw [Function.update_self, glue_of_not _ _ _ (fun i heq => by
                have := congrArg Fin.val heq; simp at this; dsimp only [b] at this; omega), hZb]
            · rw [Function.update_of_ne hqb]
              by_cases hqm : ∃ i : Fin m, blockEmb (2 * n + 1) hrm i = q
              · obtain ⟨i, rfl⟩ := hqm; simp
              · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqm),
                  glue_of_not _ _ _ (forall_not_of_not_exists hqm)]
                exact hrest q (fun h => hqb (Fin.ext h))
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          ket_apply, hgl_eq]
        by_cases hcond : r' = r ∧ ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q
        · obtain ⟨rfl, hrest⟩ := hcond
          cases hZb : Z ⟨b, hb_lt_W⟩ <;> simp
        · have hnot0 : ¬(r' = r ∧ Z ⟨b, hb_lt_W⟩ = false ∧ ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q) :=
            fun h => hcond ⟨h.1, h.2.2⟩
          have hnot1 : ¬(r' = r ∧ Z ⟨b, hb_lt_W⟩ = true ∧ ∀ q : Fin W, q.1 ≠ b → Z q = X₀ q) :=
            fun h => hcond ⟨h.1, h.2.2⟩
          simp [hcond, hnot0, hnot1]
      simp_rw [hterm]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [hr']
      · intro hr; exact (hr (mem_univ r)).elim
    simp_rw [hφ_at]
    split_ifs with hrest hZb
    · rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hs2_pow]
      have hsum_pm : (∑ r : Fin m → Bool,
          if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true
          then (1 : ℂ) else -1) = Δ := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin m → Bool)))
          (p := fun r => Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1
            (code.2.getD 0 0) = true)
          (f := fun r => if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1
            (code.2.getD 0 0) = true then (1 : ℂ) else -1)
        rw [← hpart]
        have h1 : (∑ r ∈ univ.filter (fun r : Fin m → Bool =>
            Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true),
            if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true
            then (1 : ℂ) else -1) = (s : ℂ) := by
          rw [Finset.sum_congr rfl (fun r hr => ite_eq_left (Finset.mem_filter.mp hr).2),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : (∑ r ∈ univ.filter (fun r : Fin m → Bool =>
            ¬Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true),
            if Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1 (code.2.getD 0 0) = true
            then (1 : ℂ) else -1) = -(((2 ^ m - s : ℕ) : ℂ)) := by
          rw [Finset.sum_congr rfl (fun r hr => ite_eq_right (Finset.mem_filter.mp hr).2),
            Finset.sum_const, nsmul_eq_mul, mul_neg_one]
          congr 1
          have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
            (fun r => Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) code.1
              (code.2.getD 0 0) = true)
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool] at hcard
          exact_mod_cast (show _ = 2 ^ m - s by omega)
        have hsle : s ≤ 2 ^ m := by
          calc s ≤ (univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
            _ = 2 ^ m := by simp
        rw [h1, h2]
        simp only [Δ]
        rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow,
          Int.cast_ofNat, Nat.cast_sub hsle, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hsum_pm]
      simp only [s2, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
      ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2ne : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      calc
        s2 ^ m * ((2 : ℂ) ^ m * (s2 ^ m * s2 * 1))
          = (s2 ^ m * s2 ^ m) * (2 : ℂ) ^ m * s2 := by ring
        _ = ((2 : ℂ) ^ m)⁻¹ * (2 : ℂ) ^ m * s2 := by rw [hs2_pow]
        _ = s2 := by rw [inv_mul_cancel₀ h2ne, one_mul]
        _ = 1 / (Real.sqrt 2 : ℂ) := by simp [s2, div_eq_mul_inv]
    · simp
  have hX_cl : GateCode.IsClassical W [(false, b, [])] := fun g hg => by
    rw [List.mem_singleton.mp hg]; exact ⟨rfl, by simp, by simp, by simp; omega⟩
  have hsupp_Xψ₁ : ∀ Z : Fin W → Bool,
      (∃ (j : ℕ) (hj : j < 2 * k), Z ⟨(b + 1) + j, by dsimp only [b, W]; omega⟩ = true) →
      (Circuit.eval (Circuit.ofCodes W [(false, b, [])]) ψ₁).ofLp Z = 0 := by
    intro Z ⟨j, hj, hZj⟩
    rw [Circuit.eval_ofCodes_apply hX_cl]
    have hZ_un : GateCode.classicalUnrun [(false, b, [])] Z =
        Function.update Z ⟨b, hb_lt_W⟩ (!Z ⟨b, hb_lt_W⟩) := by
      simp [GateCode.classicalUnrun, GateCode.classicalStep, hb_lt_W]
    rw [hZ_un]
    have hnot : (b + 1) + j ∉ GateCode.targets pre := by
      rw [GateCode.mem_targets_iff]
      simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨g, (((((hg | hg) | rfl) | hg) | rfl | rfl) | hg), hgt⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi := List.mem_range.mp hi; simp at hgt; dsimp only [b] at hgt; omega
      · have := (hrev_lt g hg).1; dsimp only [GateCode.target] at hgt; omega
      · simp at hgt; omega
      · have := (hrev_lt g (List.mem_reverse.mp hg)).1; dsimp only [GateCode.target] at hgt; omega
      · simp at hgt; omega
      · simp at hgt; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi := List.mem_range.mp hi; simp at hgt; dsimp only [b] at hgt; omega
    have hwf_pre : ∀ g ∈ pre, GateCode.WellFormed W g := fun g hg =>
      wellFormed_ppBlockCodes hk code g (by rw [hpre_eq]; simp [hg])
    have hbj : (b + 1) + j < W := by dsimp only [b, W]; omega
    have hne : (Function.update Z ⟨b, hb_lt_W⟩ (!Z ⟨b, hb_lt_W⟩)) ⟨(b + 1) + j, hbj⟩ ≠
        X₀ ⟨(b + 1) + j, hbj⟩ := by
      rw [Function.update_of_ne
          (fun h => by have hval : (b + 1) + j = b := congrArg Fin.val h; omega),
        hZj, ← readBit_fin X₀, hX₀_ge _ (by dsimp only [b]; omega)]
      simp
    exact run_ofCodes_apply_eq_zero_of_not_mem_targets hwf_pre X₀ _ ⟨(b + 1) + j, hbj⟩ hnot hne
  have hmid_val (c : Bool) :
      (Circuit.eval (Circuit.ofCodes W (pre ++ [(false, b, [])] ++ scaleCodes b (b + 1) k ++
          [(false, b, [])])) (ket X₀)).ofLp (Function.update Y ⟨b, hb_lt_W⟩ c) =
        if ∀ q : Fin W, q.1 ≠ b → Y q = X₀ q then
          if c then Δ / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ))
          else ((2 : ℂ)⁻¹) ^ k / (Real.sqrt 2 : ℂ)
        else 0 := by
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      Circuit.eval_ofCodes_apply hX_cl]
    have hb' : b < 2 * n + 1 + m + code.1.length + 2 + 2 * m := hb_lt_W
    have hun : GateCode.classicalUnrun [(false, b, [])] (Function.update Y ⟨b, hb_lt_W⟩ c) =
        Function.update Y ⟨b, hb_lt_W⟩ (!c) := by
      funext i
      by_cases hi : i = ⟨b, hb_lt_W⟩
      · subst hi; simp [GateCode.classicalUnrun, GateCode.classicalStep, hb']
      · simp [GateCode.classicalUnrun, GateCode.classicalStep, hb', hi]
    rw [hun]
    have hYc_s : ∀ (j : ℕ) (hj : j < 2 * k),
        (Function.update Y ⟨b, hb_lt_W⟩ (!c)) ⟨(b + 1) + j, by dsimp only [b, W]; omega⟩ =
        false := by
      intro j hj
      rw [Function.update_of_ne
        (fun h => by have hval : (b + 1) + j = b := congrArg Fin.val h; omega)]
      exact hYs j (by omega)
    rw [eval_scaleCodes_apply (by omega) (by dsimp only [b, W]; omega) _ hsupp_Xψ₁ _ hYc_s,
      Circuit.eval_ofCodes_apply hX_cl]
    have hun2 : GateCode.classicalUnrun [(false, b, [])] (Function.update Y ⟨b, hb_lt_W⟩ (!c)) =
        Function.update Y ⟨b, hb_lt_W⟩ c := by
      funext i
      by_cases hi : i = ⟨b, hb_lt_W⟩
      · subst hi; simp [GateCode.classicalUnrun, GateCode.classicalStep, hb']
      · simp [GateCode.classicalUnrun, GateCode.classicalStep, hb', hi]
    rw [hun2, hψ₁_zero _ (fun i => by
      rw [Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; simp at this; dsimp only [b] at this; omega)]
      have hi_eq : blockEmb (2 * n + 1) hrm i = ⟨2 * n + 1 + i.1, by dsimp only [W]; omega⟩ :=
        Fin.ext (by simp [add_comm])
      rw [hi_eq]; exact hYr i)]
    have hiff : (∀ q : Fin W, q.1 ≠ b → (Function.update Y ⟨b, hb_lt_W⟩ c) q = X₀ q) ↔
        ∀ q : Fin W, q.1 ≠ b → Y q = X₀ q :=
      forall_congr' fun q => imp_congr_right fun hq => by
        rw [Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
    simp only [hiff, Function.update_self]
    cases c <;> by_cases hrest : ∀ q : Fin W, q.1 ≠ b → Y q = X₀ q <;>
      simp [eq_true hrest, hrest, div_eq_mul_inv]
  rw [hpre_eq, show pre ++ [(false, b, [])] ++ scaleCodes b (b + 1) k ++
      [(false, b, []), (true, b, [])] =
      (pre ++ [(false, b, [])] ++ scaleCodes b (b + 1) k ++ [(false, b, [])]) ++ [(true, b, [])] by
        simp only [List.append_assoc, List.cons_append, List.nil_append],
    Circuit.ofCodes_append, Circuit.eval_append, eval_hadamard_single_apply hb_lt_W,
    hmid_val false, hmid_val true]
  have hsqrt_inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  by_cases hrest : ∀ q : Fin W, q.1 ≠ b → Y q = X₀ q
  · simp only [eq_true hrest, ↓reduceIte, Bool.false_eq_true]
    cases hYb : Y ⟨b, hb_lt_W⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, div_eq_mul_inv, mul_inv]
      linear_combination (((2 : ℂ)⁻¹) ^ k + Δ * ((2 : ℂ) ^ m)⁻¹) * hsqrt_inv
    · simp only [↓reduceIte, div_eq_mul_inv, mul_inv]
      linear_combination (((2 : ℂ)⁻¹) ^ k - Δ * ((2 : ℂ) ^ m)⁻¹) * hsqrt_inv
  · simp [hrest]

/-- The shifted PP verifier `V'` on `m = p(n) + 3` bits so that `Δ = 2 s' - 2^m` satisfies
`Δ ≥ 2` on yes-instances, `Δ ≤ -2` on no-instances, and `|Δ| ≤ 2^m`. -/
def shiftedPPVerifier (V : α × List Bool → Bool) : α × List Bool → Bool :=
  fun q =>
    match q.2 with
    | false :: _ :: _ :: r => V (q.1, r)
    | true :: false :: b₂ :: r => !(b₂ == false && r.all (!·))
    | _ => false

theorem computableInPolyTime_shiftedPPVerifier {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool) :
    ComputableInPolyTime (shiftedPPVerifier V) (encPair enc encBits) encBool := by
  have heq : shiftedPPVerifier V = fun q : α × List Bool =>
      if 3 ≤ q.2.length then
        if q.2.getD 0 false = false then V (q.1, q.2.drop 3)
        else if q.2.getD 1 false = false then
          !((q.2.getD 2 false == false) && (q.2.drop 3).all (!·))
        else false
      else false := by
    funext ⟨a, w⟩
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, r⟩⟩⟩ <;> simp [shiftedPPVerifier]
    cases b₀ <;> cases b₁ <;> simp
  rw [heq]
  have h1 := ComputableInPolyTime.fst enc encBits
  have h2 := ComputableInPolyTime.snd enc encBits
  have hdrop : ComputableInPolyTime (fun q : α × List Bool => q.2.drop 3)
      (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput h2 (ComputableInPolyTime.const 3)
  have hall : ComputableInPolyTime (fun q : α × List Bool => (q.2.drop 3).all (!·))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits) (encP := encBool)
      (test := fun p : Bool × Bool => !p.2) (par := fun _ => false)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))
      (ComputableInPolyTime.const false) hdrop
  have hget (k : ℕ) : ComputableInPolyTime (fun q : α × List Bool => q.2.getD k false)
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput h2 (ComputableInPolyTime.const k) false
  have hlen : ComputableInPolyTime (fun q : α × List Bool => decide (3 ≤ q.2.length))
      (encPair enc encBits) encBool := by
    have := ComputableInPolyTime.length_bits.comp h2
    fun_prop
  have hV' : ComputableInPolyTime (fun q : α × List Bool => V (q.1, q.2.drop 3))
      (encPair enc encBits) encBool := hV.comp (h1.prod hdrop)
  have h0 := hget 0
  have h1' := hget 1
  have h2' := hget 2
  fun_prop

/-- Exact accepting-certificate count of `shiftedPPVerifier V` on `m + 3` bits:
`s' = 4 * acceptCount V a m + 2 * 2 ^ m - 1`. -/
theorem acceptCount_shiftedPPVerifier (V : α × List Bool → Bool) (a : α) (m : ℕ) :
    acceptCount (shiftedPPVerifier V) a (m + 3) = 4 * acceptCount V a m + 2 * 2 ^ m - 1 := by
  unfold acceptCount
  let e : (Fin (m + 3) → Bool) ≃ Bool × Bool × Bool × (Fin m → Bool) :=
    { toFun := fun f => (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
        fun i => f ⟨i.1 + 3, by omega⟩)
      invFun := fun ⟨b₀, b₁, b₂, r⟩ j =>
        if h0 : j.1 = 0 then b₀
        else if h1 : j.1 = 1 then b₁
        else if h2 : j.1 = 2 then b₂
        else r ⟨j.1 - 3, by omega⟩
      left_inv := fun f => by
        funext j
        rcases j with ⟨_ | _ | _ | k, hk⟩ <;> simp
      right_inv := fun ⟨b₀, b₁, b₂, r⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
        funext i
        simp }
  have hofFn (f : Fin (m + 3) → Bool) :
      List.ofFn f = (e f).1 :: (e f).2.1 :: (e f).2.2.1 :: List.ofFn (e f).2.2.2 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rcases i with _ | _ | _ | k <;> simp [e]
    congr 1
  have hcard : (univ.filter fun f : Fin (m + 3) → Bool =>
      shiftedPPVerifier V (a, List.ofFn f) = true).card =
      (univ.filter fun q : Bool × Bool × Bool × (Fin m → Bool) =>
        shiftedPPVerifier V (a, q.1 :: q.2.1 :: q.2.2.1 :: List.ofFn q.2.2.2) = true).card := by
    refine Finset.card_bij (fun f _ => e f) (fun f hf => ?_) (fun f₁ _ f₂ _ h => e.injective h)
      (fun q hq => ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
    · simp only [mem_filter, mem_univ, true_and] at hf ⊢
      rwa [← hofFn]
    · simp only [mem_filter, mem_univ, true_and] at hq ⊢
      rw [hofFn, e.apply_symm_apply]; exact hq
  rw [hcard]
  have hsum : (univ.filter fun q : Bool × Bool × Bool × (Fin m → Bool) =>
      shiftedPPVerifier V (a, q.1 :: q.2.1 :: q.2.2.1 :: List.ofFn q.2.2.2) = true).card =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (univ.filter fun r : Fin m → Bool =>
          shiftedPPVerifier V (a, b₀ :: b₁ :: b₂ :: List.ofFn r) = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₂ _ => (Finset.card_filter _ _).symm
  rw [hsum]
  simp only [Fintype.sum_bool]
  have hc_false (b₁ b₂ : Bool) :
      (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, false :: b₁ :: b₂ :: List.ofFn r) = true).card =
      (univ.filter fun r : Fin m → Bool => V (a, List.ofFn r) = true).card := rfl
  have hc_tt (b₂ : Bool) :
      (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, true :: true :: b₂ :: List.ofFn r) = true).card = 0 := by
    simp [shiftedPPVerifier]
  have hc_tft :
      (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, true :: false :: true :: List.ofFn r) = true).card = 2 ^ m := by
    have heq : (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, true :: false :: true :: List.ofFn r) = true) = univ := by
      ext r; simp [shiftedPPVerifier]
    rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hc_tff :
      (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, true :: false :: false :: List.ofFn r) = true).card =
        2 ^ m - 1 := by
    have heq : (univ.filter fun r : Fin m → Bool =>
        shiftedPPVerifier V (a, true :: false :: false :: List.ofFn r) = true) =
        univ.erase (fun _ : Fin m => false) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, shiftedPPVerifier,
        beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff, List.all_eq_true,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, funext_iff, and_true]
    rw [heq, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hc_false, hc_false, hc_false, hc_false, hc_tt, hc_tt, hc_tft, hc_tff]
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Classical wiring copying `frame x` onto the first `2n + 1` qubits of each of `K` disjoint
blocks starting at offset `base` with stride `W_b`. -/
def copyFrameBlocksCodes (n base W_b K : ℕ) : List GateCode :=
  (List.range K).flatMap fun t => NPVerifier.frameCodes n 0 (base + t * W_b)

theorem isClassical_copyFrameBlocksCodes {n base W_b K N : ℕ}
    (hbase : n ≤ base) (hWb : 2 * n + 1 ≤ W_b) (hN : base + K * W_b ≤ N) :
    GateCode.IsClassical N (copyFrameBlocksCodes n base W_b K) := by
  refine GateCode.IsClassical.flatMap fun t ht => ?_
  have ht := List.mem_range.mp ht
  have h1 : (t + 1) * W_b ≤ K * W_b := Nat.mul_le_mul_right W_b (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact NPVerifier.isClassical_frameCodes (by omega) (by omega)

/-- The `copyFrameBlocksCodes` circuit writes `frame x` on `[base + t * W_b, base + t * W_b + 2n]`
for every `t < K` and leaves every other qubit untouched. -/
theorem readBit_classicalRun_copyFrameBlocksCodes {n base W_b K N : ℕ}
    (hbase : n ≤ base) (hWb : 2 * n + 1 ≤ W_b) (hN : base + K * W_b ≤ N)
    {x : List Bool} (hx : x.length = n) (p : ℕ) :
    readBit (GateCode.classicalRun (copyFrameBlocksCodes n base W_b K) (inputState N x)) p =
      if ∃ t < K, base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1) then
        (frame x).getD ((p - base) % W_b) false
      else readBit (inputState N x) p := by
  set X := inputState N x
  have hnot_in_block (t : ℕ) (hp : ¬(base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1)))
      (Y : Fin N → Bool) :
      readBit (GateCode.classicalRun (NPVerifier.frameCodes n 0 (base + t * W_b)) Y) p =
        readBit Y p := by
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y
    rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨_, hj, _⟩
    · simp; omega
    · simp; omega
    · omega
  suffices h : ∀ k ≤ K,
      readBit (GateCode.classicalRun (copyFrameBlocksCodes n base W_b k) X) p =
        if ∃ t < k, base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1) then
          (frame x).getD ((p - base) % W_b) false
        else readBit X p from h K le_rfl
  intro k hk
  induction k with
  | zero => simp [copyFrameBlocksCodes]
  | succ k ih =>
    have hsplit : copyFrameBlocksCodes n base W_b (k + 1) =
        copyFrameBlocksCodes n base W_b k ++ NPVerifier.frameCodes n 0 (base + k * W_b) := by
      simp [copyFrameBlocksCodes, List.range_succ, List.flatMap_append]
    rw [hsplit, GateCode.classicalRun_append]
    set Y := GateCode.classicalRun (copyFrameBlocksCodes n base W_b k) X
    by_cases hpk : base + k * W_b ≤ p ∧ p < base + k * W_b + (2 * n + 1)
    · have hex : ∃ t < k + 1, base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1) :=
        ⟨k, by omega, hpk⟩
      rw [ite_eq_left hex]
      have hY_eq_X : ∀ q, q < n ∨ base + k * W_b ≤ q → readBit Y q = readBit X q := by
        intro q hq
        refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
        obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
        have ht := List.mem_range.mp ht
        have htW : (t + 1) * W_b ≤ k * W_b := Nat.mul_le_mul_right W_b (by omega)
        rw [Nat.add_mul, Nat.one_mul] at htW
        rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨_, hj, _⟩
        · simp; omega
        · simp; omega
        · omega
      have hsame_out :
          readBit (GateCode.classicalRun (NPVerifier.frameCodes n 0 (base + k * W_b)) Y) p =
            readBit (GateCode.classicalRun (NPVerifier.frameCodes n 0 (base + k * W_b)) X) p := by
        have hfc_cl : GateCode.IsClassical N (NPVerifier.frameCodes n 0 (base + k * W_b)) := by
          have hkW : (k + 1) * W_b ≤ K * W_b := Nat.mul_le_mul_right W_b hk
          rw [Nat.add_mul, Nat.one_mul] at hkW
          exact NPVerifier.isClassical_frameCodes (by omega) (by omega)
        have hfc_read : ∀ g ∈ NPVerifier.frameCodes n 0 (base + k * W_b),
            ∀ g' ∈ NPVerifier.frameCodes n 0 (base + k * W_b), g.2.1 ∉ g'.2.2 := by
          intro g hg g' hg'
          rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨_, hj, _⟩
          · rcases NPVerifier.mem_frameCodes.mp hg' with ⟨i', hi', rfl | rfl⟩ | ⟨_, hj', _⟩
            · simp
            · simp; omega
            · omega
          · rcases NPVerifier.mem_frameCodes.mp hg' with ⟨i', hi', rfl | rfl⟩ | ⟨_, hj', _⟩
            · simp
            · simp; omega
            · omega
          · omega
        rw [GateCode.readBit_classicalRun_of_forall_notMem hfc_cl hfc_read,
          GateCode.readBit_classicalRun_of_forall_notMem hfc_cl hfc_read,
          hY_eq_X p (Or.inr hpk.1)]
        refine List.foldl_ext _ _ _ fun b g hg => ?_
        congr 2
        refine list_all_congr fun q hq => ?_
        rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨_, hj, _⟩
        · simp at hq
        · simp only [GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
          rw [hq]; exact hY_eq_X i (Or.inl hi)
        · omega
      rw [hsame_out]
      have hkW : (k + 1) * W_b ≤ K * W_b := Nat.mul_le_mul_right W_b hk
      rw [Nat.add_mul, Nat.one_mul] at hkW
      have hfr := NPVerifier.readBit_classicalRun_frameCodes (M := N) (n := n) (p := 0)
        (o := base + k * W_b) (by omega) (by omega) hx Fin.elim0 (p - (base + k * W_b))
      have hadd : base + k * W_b + (p - (base + k * W_b)) = p := by omega
      have hnil : x ++ List.ofFn (Fin.elim0 : Fin 0 → Bool) = x := by simp
      have hfnil : frame x ++ List.ofFn (Fin.elim0 : Fin 0 → Bool) = frame x := by simp
      rw [hadd, hnil, hfnil] at hfr
      have hmod : (p - base) % W_b = p - (base + k * W_b) := by
        have hp_eq : p - base = (p - (base + k * W_b)) + k * W_b := by omega
        rw [hp_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact hfr
    · rw [hnot_in_block k hpk, ih (by omega)]
      have hiff : (∃ t < k, base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1)) ↔
          ∃ t < k + 1, base + t * W_b ≤ p ∧ p < base + t * W_b + (2 * n + 1) := by
        constructor
        · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, by omega, h1, h2⟩
        · rintro ⟨t, ht, h1, h2⟩
          by_cases htk : t = k
          · subst htk; exact (hpk ⟨h1, h2⟩).elim
          · exact ⟨t, by omega, h1, h2⟩
      rw [if_congr hiff rfl rfl]

/-- Polynomial-time computability of `Counter.codes` with arbitrary poly-time parameters. -/
theorem computableInPolyTime_counterCodes {γ : Type} {eγ : γ ↪ List Bool}
    {bs T k : γ → ℕ} {src : γ → ℕ → ℕ}
    (hbs : ComputableInPolyTime bs eγ encUnary)
    (hT : ComputableInPolyTime T eγ encUnary)
    (hk : ComputableInPolyTime k eγ encUnary)
    (hsrc : ComputableInPolyTime (fun q : γ × ℕ => src q.1 q.2) (encPair eγ encUnary) encUnary) :
    ComputableInPolyTime (fun c => Counter.codes (bs c) (T c) (src c) (k c)) eγ
      (encList encGateCode) := by
  have hstage := Amplify.computableInPolyTime_stage (enc := encPair eγ encUnary)
    (base := fun q => bs q.1) (T := fun q => T q.1) (b := fun q => src q.1 q.2) (s := fun q => q.2)
    (by fun_prop) (by fun_prop) hsrc (by fun_prop)
  unfold Counter.codes
  fun_prop

/-- Polynomial-time computability of `copyFrameBlocksCodes`. -/
theorem computableInPolyTime_copyFrameBlocksCodes {γ : Type} {eγ : γ ↪ List Bool}
    {n base W_b K : γ → ℕ}
    (hn : ComputableInPolyTime n eγ encUnary)
    (hbase : ComputableInPolyTime base eγ encUnary)
    (hWb : ComputableInPolyTime W_b eγ encUnary)
    (hK : ComputableInPolyTime K eγ encUnary) :
    ComputableInPolyTime (fun c => copyFrameBlocksCodes (n c) (base c) (W_b c) (K c)) eγ
      (encList encGateCode) := by
  have hfc : ComputableInPolyTime (fun q : γ × ℕ => NPVerifier.frameCodes (n q.1) 0
      (base q.1 + q.2 * W_b q.1)) (encPair eγ encUnary) (encList encGateCode) :=
    NPVerifier.computableInPolyTime_frameCodes (by fun_prop) (ComputableInPolyTime.const 0)
      (by fun_prop)
  unfold copyFrameBlocksCodes
  fun_prop

/-- Polynomial-time computability of `scaleCodes`. -/
theorem computableInPolyTime_scaleCodes {γ : Type} {eγ : γ ↪ List Bool}
    {b s k : γ → ℕ}
    (hb : ComputableInPolyTime b eγ encUnary)
    (hs : ComputableInPolyTime s eγ encUnary)
    (hk : ComputableInPolyTime k eγ encUnary) :
    ComputableInPolyTime (fun c => scaleCodes (b c) (s c) (k c)) eγ (encList encGateCode) := by
  unfold scaleCodes scaleStepCodes
  fun_prop

private theorem computableInPolyTime_ppBlockAssemble {γ : Type} {eγ : γ ↪ List Bool}
    {b out : γ → ℕ} {had rev sc : γ → List GateCode}
    (hb : ComputableInPolyTime b eγ encUnary)
    (hout : ComputableInPolyTime out eγ encUnary)
    (hhad : ComputableInPolyTime had eγ (encList encGateCode))
    (hrev : ComputableInPolyTime rev eγ (encList encGateCode))
    (hsc : ComputableInPolyTime sc eγ (encList encGateCode)) :
    ComputableInPolyTime (fun c =>
      had c ++ rev c ++ [(false, b c, [out c])] ++ (rev c).reverse ++
        [(false, b c, []), (true, b c, [])] ++ had c ++ [(false, b c, [])] ++ sc c ++
        [(false, b c, []), (true, b c, [])]) eγ (encList encGateCode) := by
  fun_prop

/-- Polynomial-time computability of `ppBlockCodes`. -/
theorem computableInPolyTime_ppBlockCodes {γ : Type} {eγ : γ ↪ List Bool}
    {n m k : γ → ℕ} {code : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n eγ encUnary)
    (hm : ComputableInPolyTime m eγ encUnary)
    (hk : ComputableInPolyTime k eγ encUnary)
    (hcode : ComputableInPolyTime code eγ Circuits.Boolean.encCode) :
    ComputableInPolyTime (fun c => ppBlockCodes (n c) (m c) (k c) (code c)) eγ
      (encList encGateCode) := by
  have hcode1 : ComputableInPolyTime (fun c => (code c).1) eγ
      (encList Circuits.Boolean.encGate) := (ComputableInPolyTime.fst _ _).comp hcode
  have hcode2 : ComputableInPolyTime (fun c => (code c).2) eγ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hcode
  have hlen : ComputableInPolyTime (fun c => (code c).1.length) eγ encUnary :=
    (ComputableInPolyTime.length_list Circuits.Boolean.encGate).comp hcode1
  have hL : ComputableInPolyTime (fun c => 2 * n c + 1 + m c) eγ encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun c => 2 * n c + 1 + m c + (code c).1.length) eγ encUnary :=
    ComputableInPolyTime.unary_add.comp (hL.prod hlen)
  have hb : ComputableInPolyTime (fun c => 2 * n c + 1 + m c + (code c).1.length + 1) eγ encUnary :=
    ComputableInPolyTime.unary_add.comp (hz.prod (ComputableInPolyTime.const 1))
  have hbs : ComputableInPolyTime
      (fun c => 2 * n c + 1 + m c + (code c).1.length + 1 + 1) eγ encUnary :=
    ComputableInPolyTime.unary_add.comp (hb.prod (ComputableInPolyTime.const 1))
  have hrev : ComputableInPolyTime
      (fun c => Reversible.codes (2 * n c + 1 + m c) (2 * n c + 1 + m c + (code c).1.length)
        (code c).1) eγ (encList encGateCode) :=
    Reversible.computableInPolyTime_codes hL hz hcode1
  have hhad : ComputableInPolyTime (fun c => hadamardCodes (2 * n c + 1) (m c)) eγ
      (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by fun_prop) hm
  have hsc : ComputableInPolyTime
      (fun c => scaleCodes (2 * n c + 1 + m c + (code c).1.length + 1)
        (2 * n c + 1 + m c + (code c).1.length + 1 + 1) (k c)) eγ (encList encGateCode) :=
    computableInPolyTime_scaleCodes hb hbs hk
  have hget : ComputableInPolyTime (fun c => (code c).2.getD 0 0) eγ encNat :=
    ComputableInPolyTime.listGetDWithInput hcode2 (ComputableInPolyTime.const 0) 0
  have hout : ComputableInPolyTime
      (fun c => Reversible.outQubit (2 * n c + 1 + m c + (code c).1.length)
        ((code c).2.getD 0 0)) eγ encUnary :=
    ComputableInPolyTime.binary_min_unary' hz hget
  exact computableInPolyTime_ppBlockAssemble hb hout hhad hrev hsc

end CslibFrontier.Complexity
