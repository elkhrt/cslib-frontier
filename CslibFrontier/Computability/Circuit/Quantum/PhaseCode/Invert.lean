module

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode

/-!
# Gate-Level Inversion of `PhaseGateCode` Circuits and Classical Compute-XOR-Uncompute

Exact syntactic inversion for `PhaseGateCode` quantum circuits (`phaseCodeInv`, `invertPhaseCodes`)
and general reversible compute-XOR-uncompute for classical `GateCode` circuits.

## Main definitions

- `phaseCodeInv`: syntactic inverse of a single `PhaseGateCode`.
- `invertPhaseCodes`: syntactic inverse of a list of `PhaseGateCode`s.

## Main results

- `wellFormed_phaseCodeInv`, `wellFormed_invertPhaseCodes`: inversion preserves well-formedness.
- `matrix_ofPhaseCodes_invertPhaseCodes`, `eval_ofPhaseCodes_invertPhaseCodes`,
  `eval_ofPhaseCodes_invertPhaseCodes_right`: `invertPhaseCodes` realizes the exact unitary inverse.
- `classicalRun_reverse_eq_classicalUnrun`, `classicalRun_compute_xor_uncompute`: reversible
  compute-XOR-uncompute semantics for classical `GateCode` lists.
-/

public section

namespace CslibFrontier.Quantum

open Cslib Cslib.Quantum Finset

/-- Invert a single `PhaseGateCode` (Hadamard and classical gates are self-inverse; phase gates
toggle their `inv` flag). -/
@[expose] def phaseCodeInv : PhaseGateCode → PhaseGateCode
  | (false, g) => (false, g)
  | (true, inv, t, cs) => (true, !inv, t, cs)

/-- Invert a list of `PhaseGateCode`s by inverting each gate and reversing the list. -/
@[expose] def invertPhaseCodes (gs : List PhaseGateCode) : List PhaseGateCode :=
  (gs.map phaseCodeInv).reverse

theorem wellFormed_phaseCodeInv {m : ℕ} {c : PhaseGateCode} :
    (phaseCodeInv c).WellFormed m ↔ c.WellFormed m := by
  rcases c with ⟨b, inv, t, cs⟩
  cases b <;> rfl

theorem wellFormed_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) :
    ∀ c ∈ invertPhaseCodes gs, c.WellFormed m := by
  intro c hc
  rw [invertPhaseCodes, List.mem_reverse] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact wellFormed_phaseCodeInv.mpr (hgs c' hc')

private theorem mul_self_toPlacedGate_gateCode {m : ℕ} {g : GateCode} {p : PlacedGate m}
    (hp : GateCode.toPlacedGate? m g = some p) : p.matrix * p.matrix = 1 := by
  have hofPerm_sq : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)),
      (∀ x, σ (σ x) = x) → Gate.ofPerm σ * Gate.ofPerm σ = 1 := fun σ hσ => by
    apply Subtype.ext
    change (Gate.ofPerm σ).1 * (Gate.ofPerm σ).1 = 1
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Gate.ofPerm_apply]
    rw [Finset.sum_eq_single (σ x)]
    · simp only [↓reduceIte, mul_one]
      exact if_congr ⟨fun h => by rw [h, hσ], fun h => by rw [h, hσ]⟩ rfl rfl
    · intro z _ hz
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hofInv_sq : ∀ {k : ℕ} {f : (Fin k → Bool) → Fin k → Bool} (hf : Function.Involutive f),
      Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := fun hf =>
    hofPerm_sq (hf.toPerm _) hf
  have hgate_sq : p.gate * p.gate = 1 := by
    match g, hp with
    | (true, t, []), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact Gate.hadamard_mul_self
    | (true, t, _ :: _), hp => simp [GateCode.toPlacedGate?] at hp
    | (false, t, []), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, [c]), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, [c₁, c₂]), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, _ :: _ :: _ :: _), hp => simp [GateCode.toPlacedGate?] at hp
  unfold PlacedGate.matrix
  rw [← map_mul, hgate_sq, map_one]

private theorem mul_ctrlPhase_matrix {m k : ℕ} (inv : Bool) (e : Fin k ↪ Fin m) :
    (PlacedGate.ctrlPhase (!inv) e).matrix * (PlacedGate.ctrlPhase inv e).matrix = 1 := by
  apply Subtype.ext
  change (PlacedGate.ctrlPhase (!inv) e).matrix.1 * (PlacedGate.ctrlPhase inv e).matrix.1 = 1
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [PlacedGate.ctrlPhase_matrix_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx
      by_cases h : ∀ i, y (e i) = true
      · cases inv <;> simp [h]
      · simp [h]
    · simp [hyx]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_toPlacedGate_phaseCodeInv {m : ℕ} {c : PhaseGateCode} {p p' : PlacedGate m}
    (hp : PhaseGateCode.toPlacedGate? m c = some p)
    (hp' : PhaseGateCode.toPlacedGate? m (phaseCodeInv c) = some p') :
    p'.matrix * p.matrix = 1 := by
  match c, hp, hp' with
  | (false, g), hp, hp' =>
    have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst heq
    exact mul_self_toPlacedGate_gateCode hp
  | (true, inv, t, []), hp, hp' =>
    obtain ⟨ht, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp'
    exact mul_ctrlPhase_matrix inv _
  | (true, inv, t, [c]), hp, hp' =>
    obtain ⟨h, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp'
    exact mul_ctrlPhase_matrix inv _
  | (true, _, _, _ :: _ :: _), hp, _ => simp [PhaseGateCode.toPlacedGate?] at hp

theorem matrix_ofPhaseCodes_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) :
    Circuit.matrix (Circuit.ofPhaseCodes m (invertPhaseCodes gs)) =
      (Circuit.matrix (Circuit.ofPhaseCodes m gs))⁻¹ := by
  induction gs with
  | nil => simp [invertPhaseCodes, Circuit.ofPhaseCodes]
  | cons c gs ih =>
    have hc : c.WellFormed m := hgs c List.mem_cons_self
    have hgs' : ∀ c' ∈ gs, c'.WellFormed m := fun c' hc' => hgs c' (List.mem_cons_of_mem _ hc')
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hc)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp
      (PhaseGateCode.isSome_toPlacedGate?_iff.mpr (wellFormed_phaseCodeInv.mpr hc))
    have hinv_cons : invertPhaseCodes (c :: gs) = invertPhaseCodes gs ++ [phaseCodeInv c] := by
      simp [invertPhaseCodes]
    have hfilt_app : Circuit.ofPhaseCodes m (invertPhaseCodes gs ++ [phaseCodeInv c]) =
        Circuit.ofPhaseCodes m (invertPhaseCodes gs) ++ [p'] := by
      simp [Circuit.ofPhaseCodes, List.filterMap_append, hp']
    have hfilt_cons : Circuit.ofPhaseCodes m (c :: gs) = p :: Circuit.ofPhaseCodes m gs := by
      simp [Circuit.ofPhaseCodes, hp]
    rw [hinv_cons, hfilt_app, hfilt_cons, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ih hgs', mul_inv_rev]
    congr 1
    exact eq_inv_of_mul_eq_one_left (mul_toPlacedGate_phaseCodeInv hp hp')

theorem eval_ofPhaseCodes_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofPhaseCodes m (invertPhaseCodes gs))
      (Circuit.eval (Circuit.ofPhaseCodes m gs) ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
    matrix_ofPhaseCodes_invertPhaseCodes hgs, inv_mul_cancel, unitaryEquiv_one]

theorem eval_ofPhaseCodes_invertPhaseCodes_right {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofPhaseCodes m gs)
      (Circuit.eval (Circuit.ofPhaseCodes m (invertPhaseCodes gs)) ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
    matrix_ofPhaseCodes_invertPhaseCodes hgs, mul_inv_cancel, unitaryEquiv_one]

theorem classicalRun_reverse_eq_classicalUnrun {N : ℕ} (gs : List GateCode) (x : Fin N → Bool) :
    GateCode.classicalRun gs.reverse x = GateCode.classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.classicalUnrun_cons, ih]

theorem classicalStep_update_of_not_mem {N : ℕ} (g : GateCode) (r : Fin N) (b : Bool)
    (ht : g.2.1 ≠ r.val) (hc : r.val ∉ g.2.2) (x : Fin N → Bool) :
    GateCode.classicalStep g (Function.update x r b) =
      Function.update (GateCode.classicalStep g x) r b := by
  refine funext_readBit fun p => ?_
  have hall : g.2.2.all (readBit (Function.update x r b)) = g.2.2.all (readBit x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    refine forall₂_congr fun c hc' => ?_
    have hcr : c ≠ r.val := fun h => hc (h ▸ hc')
    by_cases hcN : c < N
    · rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN,
        Function.update_of_ne (fun h => hcr (congrArg Fin.val h))]
    · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
  by_cases hpr : p = r.val
  · subst hpr
    rw [GateCode.readBit_classicalStep, readBit_of_lt _ r.isLt, readBit_of_lt _ r.isLt,
      Function.update_self, Function.update_self]
    simp [Ne.symm ht]
  · rw [GateCode.readBit_classicalStep, hall]
    by_cases hpN : p < N
    · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN,
        Function.update_of_ne (fun h => hpr (congrArg Fin.val h)),
        Function.update_of_ne (fun h => hpr (congrArg Fin.val h)),
        ← readBit_of_lt x hpN, ← readBit_of_lt (GateCode.classicalStep g x) hpN,
        GateCode.readBit_classicalStep]
    · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
      simp [show ¬(p = g.2.1 ∧ g.2.1 < N) by omega]

theorem classicalRun_compute_xor_uncompute {N : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical N gs) {r src : ℕ} (hr : r < N) (_hsrc : src < N) (_hne : r ≠ src)
    (ht : ∀ g ∈ gs, g.2.1 ≠ r) (hc : ∀ g ∈ gs, r ∉ g.2.2) (x : Fin N → Bool) :
    GateCode.classicalRun (gs ++ [(false, r, [src])] ++ gs.reverse) x =
      Function.update x ⟨r, hr⟩ (x ⟨r, hr⟩ ^^ readBit (GateCode.classicalRun gs x) src) := by
  have hunrun_upd : ∀ (L : List GateCode) (b : Bool) (y : Fin N → Bool),
      (∀ g ∈ L, g.2.1 ≠ r) → (∀ g ∈ L, r ∉ g.2.2) →
      GateCode.classicalUnrun L (Function.update y ⟨r, hr⟩ b) =
        Function.update (GateCode.classicalUnrun L y) ⟨r, hr⟩ b := by
    intro L b y htL hcL
    induction L generalizing y with
    | nil => rfl
    | cons g L ih =>
      rw [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_cons,
        ih y (fun g' hg' => htL g' (List.mem_cons_of_mem _ hg'))
          (fun g' hg' => hcL g' (List.mem_cons_of_mem _ hg')),
        classicalStep_update_of_not_mem g ⟨r, hr⟩ b (htL g List.mem_cons_self)
          (hcL g List.mem_cons_self)]
  have hstep : GateCode.classicalStep (false, r, [src]) (GateCode.classicalRun gs x) =
      Function.update (GateCode.classicalRun gs x) ⟨r, hr⟩
        ((GateCode.classicalRun gs x) ⟨r, hr⟩ ^^ readBit (GateCode.classicalRun gs x) src) := by
    simp [GateCode.classicalStep, hr]
  have hkeep_r : (GateCode.classicalRun gs x) ⟨r, hr⟩ = x ⟨r, hr⟩ := by
    rw [← readBit_fin (GateCode.classicalRun gs x) ⟨r, hr⟩,
      ← readBit_fin x ⟨r, hr⟩]
    exact GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ht g hg) x
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil, hstep, hkeep_r, classicalRun_reverse_eq_classicalUnrun,
    hunrun_upd gs _ _ ht hc, GateCode.classicalUnrun_classicalRun hgs]

theorem isClassical_reverse {N : ℕ} {gs : List GateCode} (hgs : GateCode.IsClassical N gs) :
    GateCode.IsClassical N gs.reverse := fun g hg => hgs g (List.mem_reverse.mp hg)

end CslibFrontier.Quantum
