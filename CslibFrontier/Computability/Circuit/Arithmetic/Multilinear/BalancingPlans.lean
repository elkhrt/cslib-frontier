module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.BalancedProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Balancing Plans and Target Compilation Helpers

Provides reachability and exponential syntactic degree-vector bounds, pure arithmetic lemmas for
five-factor adaptive balancing, initial constant-1 and unit-pad construction, generic
`SummandPlan` compilation into balanced addition gates, weight-sorted `BalTarget` infrastructure,
and `makeGatePlans` for balanced circuit construction.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.InitPadResult`: Initial constant-1 and unit-pad
  circuit prefix.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.SummandPlan`: Balanced product summand plan
  (`≤ 4` factors or five-factor adaptive regroupings).
* `CslibFrontier.Circuits.Arithmetic.Multilinear.BalTarget`: Balancing target (`[u]` or `[u : v]`).

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.arithVarVec_le_two_pow_card_reachableWires`:
  Exponential upper bound on coordinatewise variable degrees in a binary arithmetic circuit.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.buildTargetFromPlans`: Compiles valid
  `SummandPlan`s plus exact padding into a single balanced addition gate with exact `spVarVec`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.makeGatePlans`: Produces valid `SummandPlan`s
  for a gate target `[u]` of weight at least `2`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.finset_sum_eq_toList_map_sum`: Helper converting
  finite sums over `Finset`s into `List.sum` over `.toList`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Reachability and exponential degree-vector bounds -/

/-- Every wire reachable from `w` has wire number at most `w.toNat`. -/
theorem toNat_le_of_mem_reachableWires {σ : Signature} {n g : ℕ} (p : Program σ n g)
    {u w : Wire n g} (hu : u ∈ reachableWires p w) : u.toNat ≤ w.toNat := by
  induction p with
  | empty =>
    rw [reachableWires_empty, Finset.mem_singleton] at hu
    subst hu
    exact le_rfl
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [reachableWires_gate_last] at hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact le_rfl
      · rcases Finset.mem_biUnion.mp hmem with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp ha with ⟨u₀, hu₀, rfl⟩
        have h1 := ih hu₀
        have h2 : (line.wires a).toNat < n + g := by
          cases line.wires a with
          | input i => simp only [Wire.toNat_input]; omega
          | gate j => simp only [Wire.toNat_gate]; omega
        have h3 : u₀.castSucc.toNat = u₀.toNat := by
          cases u₀ <;> simp [Wire.toNat_input, Wire.toNat_gate]
        rw [h3, Wire.toNat_gate]
        simp only [Fin.val_last]
        omega
    | castSucc w' =>
      rw [reachableWires_gate_castSucc] at hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      have h1 : u₀.castSucc.toNat = u₀.toNat := by
        cases u₀ <;> simp [Wire.toNat_input, Wire.toNat_gate]
      have h2 : w'.castSucc.toNat = w'.toNat := by
        cases w' <;> simp [Wire.toNat_input, Wire.toNat_gate]
      rw [h1, h2]
      exact ih hu₀

/-- Transitivity of `reachableWires`: if `u ∈ reachableWires p v` and `v ∈ reachableWires p w`,
then `u ∈ reachableWires p w`. -/
theorem reachableWires_subset_of_mem {σ : Signature} {n g : ℕ} (p : Program σ n g)
    {v w : Wire n g} (hv : v ∈ reachableWires p w) :
    reachableWires p v ⊆ reachableWires p w := by
  induction p with
  | empty =>
    rw [reachableWires_empty, Finset.mem_singleton] at hv
    subst hv
    exact Finset.Subset.rfl
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [reachableWires_gate_last] at hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact Finset.Subset.rfl
      · rcases Finset.mem_biUnion.mp hmem with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp ha with ⟨v₀, hv₀, rfl⟩
        rw [reachableWires_gate_castSucc, reachableWires_gate_last]
        intro u hu
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
        exact Finset.image_subset_image (ih hv₀) hu
    | castSucc w' =>
      rw [reachableWires_gate_castSucc] at hv
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      rw [reachableWires_gate_castSucc, reachableWires_gate_castSucc]
      exact Finset.image_subset_image (ih hv₀)

/-- Children of a reachable binary addition gate are reachable. -/
theorem lineGate_add_mem_reachableWires {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {w : Wire n g} {k : Fin g} {w₀ w₁ : Wire n g}
    (hk : Wire.gate k ∈ reachableWires p w) (hl : lineGate (p.lines k) = .add w₀ w₁) :
    w₀ ∈ reachableWires p w ∧ w₁ ∈ reachableWires p w := by
  have hc := fun a ↦ child_mem_reachableWires p hk a
  revert hl hc
  rcases hline : p.lines k with ⟨op, wires⟩
  cases op with
  | const _ => intro hl; rw [lineGate_const] at hl; cases hl
  | mul => intro hl; rw [lineGate_mul] at hl; cases hl
  | add =>
    intro hl hc
    rw [lineGate_add] at hl
    cases hl
    exact ⟨hc 0, hc 1⟩

/-- Children of a reachable binary multiplication gate are reachable. -/
theorem lineGate_mul_mem_reachableWires {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {w : Wire n g} {k : Fin g} {wL wR : Wire n g}
    (hk : Wire.gate k ∈ reachableWires p w) (hl : lineGate (p.lines k) = .mul wL wR) :
    wL ∈ reachableWires p w ∧ wR ∈ reachableWires p w := by
  have hc := fun a ↦ child_mem_reachableWires p hk a
  revert hl hc
  rcases hline : p.lines k with ⟨op, wires⟩
  cases op with
  | const _ => intro hl; rw [lineGate_const] at hl; cases hl
  | add => intro hl; rw [lineGate_add] at hl; cases hl
  | mul =>
    intro hl hc
    rw [lineGate_mul] at hl
    cases hl
    exact ⟨hc 0, hc 1⟩

/-- Any wire on a rightmost path from a reachable wire `u` is itself reachable. -/
theorem mem_reachableWires_of_hasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {w u v : Wire n g}
    (hu : u ∈ reachableWires p w) (hr : HasRightPath p u v) :
    v ∈ reachableWires p w := by
  obtain ⟨T⟩ := (hasRightPath_iff p u v).mp hr
  clear hr
  induction T with
  | snip => exact hu
  | addLeft k _ w₀ w₁ hl _ ih => exact ih (lineGate_add_mem_reachableWires p hu hl).1
  | addRight k _ w₀ w₁ hl _ ih => exact ih (lineGate_add_mem_reachableWires p hu hl).2
  | mul k _ wL wR hl _ _ ih => exact ih (lineGate_mul_mem_reachableWires p hu hl).2

/-- Every entry of `arithVarVec p w` is at most `2 ^ (reachableWires p w).card`. -/
theorem arithVarVec_le_two_pow_card_reachableWires {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) (i : Fin n) :
    arithVarVec p w i ≤ 2 ^ (reachableWires p w).card := by
  refine arith_wire_induction p
    (P := fun w ↦ arithVarVec p w i ≤ 2 ^ (reachableWires p w).card) ?_ ?_ ?_ ?_ w
  · intro j
    rw [arithVarVec_input, reachableWires_input, Finset.card_singleton]
    dsimp only
    split_ifs <;> omega
  · intro k c hl
    rw [arithVarVec_const p hl]
    exact Nat.zero_le _
  · intro k w₀ w₁ hl ih₀ ih₁
    have hlt := lineGate_add_toNat_lt p hl
    have hmem := lineGate_add_mem_reachableWires p (self_mem_reachableWires p (.gate k)) hl
    have hcard : ∀ z, z ∈ reachableWires p (.gate k) → z.toNat < (Wire.gate k : Wire n g).toNat →
        (reachableWires p z).card + 1 ≤ (reachableWires p (.gate k)).card := by
      intro z hz hzlt
      have hsub := reachableWires_subset_of_mem p hz
      have hnot : Wire.gate k ∉ reachableWires p z := fun h ↦ by
        have := toNat_le_of_mem_reachableWires p h; omega
      have hssub : reachableWires p z ⊂ reachableWires p (.gate k) :=
        Finset.ssubset_iff_of_subset hsub |>.mpr ⟨.gate k, self_mem_reachableWires p _, hnot⟩
      exact Finset.card_lt_card hssub
    have hc0 := hcard w₀ hmem.1 hlt.1
    have hc1 := hcard w₁ hmem.2 hlt.2
    rw [arithVarVec_add p hl]
    refine max_le (ih₀.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (ih₁.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro k wL wR hl ihL ihR
    have hlt := lineGate_mul_toNat_lt p hl
    have hmem := lineGate_mul_mem_reachableWires p (self_mem_reachableWires p (.gate k)) hl
    have hcard : ∀ z, z ∈ reachableWires p (.gate k) → z.toNat < (Wire.gate k : Wire n g).toNat →
        (reachableWires p z).card + 1 ≤ (reachableWires p (.gate k)).card := by
      intro z hz hzlt
      have hsub := reachableWires_subset_of_mem p hz
      have hnot : Wire.gate k ∉ reachableWires p z := fun h ↦ by
        have := toNat_le_of_mem_reachableWires p h; omega
      have hssub : reachableWires p z ⊂ reachableWires p (.gate k) :=
        Finset.ssubset_iff_of_subset hsub |>.mpr ⟨.gate k, self_mem_reachableWires p _, hnot⟩
      exact Finset.card_lt_card hssub
    have hcL := hcard wL hmem.1 hlt.1
    have hcR := hcard wR hmem.2 hlt.2
    have hpos : 1 ≤ (reachableWires p (.gate k)).card := by omega
    rw [arithVarVec_mul p hl, Pi.add_apply]
    have h1 : arithVarVec p wL i ≤ 2 ^ ((reachableWires p (.gate k)).card - 1) :=
      ihL.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : arithVarVec p wR i ≤ 2 ^ ((reachableWires p (.gate k)).card - 1) :=
      ihR.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow : 2 ^ ((reachableWires p (.gate k)).card - 1) +
        2 ^ ((reachableWires p (.gate k)).card - 1) = 2 ^ (reachableWires p (.gate k)).card := by
      rw [← Nat.two_mul, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega

/-! ### Pure arithmetic lemmas for Subcases B1 and B2 -/

/-- Pure arithmetic lemma for Subcase B1 (`u₁, u₂ ≥ 1`, `t_w ≥ 2 * max u₁ u₂ + 1`): either a
5-factor product `(u₁, u₂, v₁, v₂, v₃)` is already balanced, or two distinct factors `(p, q)` can
be paired to weight `2 * w q ≤ t / 2` within the available slack `t - ∑ w`. -/
theorem exists_pair_B1 (w : Fin 5 → ℕ) (t tw : ℕ)
    (h01 : w 0 + w 1 + tw ≤ t)
    (htw : 2 * max (w 0) (w 1) + 1 ≤ tw)
    (hv1 : w 2 ≤ tw / 2) (hv23 : w 3 ≤ w 4) (hv3 : w 4 ≤ tw / 2)
    (hsum23 : tw / 2 + 1 ≤ w 3 + w 4) :
    (∀ j : Fin 5, 2 * w j ≤ ∑ j' : Fin 5, w j') ∨
      ∃ (p q : Fin 5), p ≠ q ∧ w p ≤ w q ∧ 2 * w q ≤ t / 2 ∧
        w q - w p ≤ t - ∑ j' : Fin 5, w j' := by
  by_cases hbal : ∀ j : Fin 5, 2 * w j ≤ ∑ j' : Fin 5, w j'
  · exact Or.inl hbal
  · right
    have htot : ∑ j' : Fin 5, w j' = w 0 + w 1 + w 2 + w 3 + w 4 := by
      simp [Fin.sum_univ_five, add_assoc]
    have h4gt : w 0 + w 1 + w 2 + w 3 < w 4 := by
      push Not at hbal
      rcases hbal with ⟨j, hj⟩
      rw [htot] at hj
      fin_cases j <;> simp at hj <;> omega
    let S4 : Finset (Fin 5) := {0, 1, 2, 3}
    have hS4ne : S4.Nonempty := ⟨0, by simp [S4]⟩
    obtain ⟨p, hpS4, hpmin⟩ := Finset.exists_min_image S4 w hS4ne
    have hS4card : S4.card = 4 := by decide
    have hS3ne : (S4.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpS4, hS4card]; omega
    obtain ⟨q, hqS3, hqmin⟩ := Finset.exists_min_image (S4.erase p) w hS3ne
    have hpq : p ≠ q := (Finset.mem_erase.mp hqS3).1.symm
    have hqS4 : q ∈ S4 := (Finset.mem_erase.mp hqS3).2
    have hwpq : w p ≤ w q := hpmin q hqS4
    have hS2ne : ((S4.erase p).erase q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hqS3, Finset.card_erase_of_mem hpS4,
        hS4card]
      omega
    obtain ⟨r, hrS2⟩ := hS2ne
    have hrS3 : r ∈ S4.erase p := (Finset.mem_erase.mp hrS2).2
    have hrne : r ≠ q := (Finset.mem_erase.mp hrS2).1
    have hwqr : w q ≤ w r := hqmin r hrS3
    have hsumS4 : ∑ j ∈ S4, w j = w 0 + w 1 + w 2 + w 3 := by
      have : (∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), w j) = w 0 + w 1 + w 2 + w 3 := by
        simp [Finset.sum_insert, add_assoc]
      exact this
    have h2qLe : 2 * w q ≤ w 0 + w 1 + w 2 + w 3 := by
      have hsub : ({q, r} : Finset (Fin 5)) ⊆ S4 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hqS4
        · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_erase.mp hrS3).2
      have hle := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_pair hrne.symm, hsumS4] at hle
      omega
    have hqLe01 : w q ≤ max (w 0) (w 1) := by
      by_cases hp0 : p = 0
      · have h1mem : (1 : Fin 5) ∈ S4.erase p := by simp [S4, hp0]
        exact (hqmin 1 h1mem).trans (le_max_right _ _)
      · have h0mem : (0 : Fin 5) ∈ S4.erase p := by
          exact Finset.mem_erase.mpr ⟨Ne.symm hp0, by simp [S4]⟩
        exact (hqmin 0 h0mem).trans (le_max_left _ _)
    refine ⟨p, q, hpq, hwpq, ?_, ?_⟩
    · omega
    · rw [htot]; omega

/-- Pure arithmetic lemma for Subcase B2 (`1 ≤ min u₁ u₂`, `t_w ≤ 2 * max u₁ u₂`): when unbalanced,
the unique largest factor is `U = max u₁ u₂` and all remaining 4 factors and the gap `U - R` are
at most `U / 2`. -/
theorem bounds_B2 (uMin U v1 v2 v3 t tw : ℕ)
    (huMin : 1 ≤ uMin) (huLe : uMin ≤ U) (hsumT : uMin + U + tw ≤ t)
    (htwLo : t / 2 < tw) (htwHi : tw ≤ 2 * U)
    (hv1 : v1 ≤ tw - (U / 2 + 1)) (hv23 : v2 ≤ v3) (hv3 : v3 ≤ U / 2)
    (hsum23 : U / 2 + 1 ≤ v2 + v3)
    (hunbal : ¬ (2 * U ≤ U + uMin + v1 + v2 + v3 ∧ 2 * uMin ≤ U + uMin + v1 + v2 + v3 ∧
      2 * v1 ≤ U + uMin + v1 + v2 + v3 ∧ 2 * v2 ≤ U + uMin + v1 + v2 + v3 ∧
      2 * v3 ≤ U + uMin + v1 + v2 + v3)) :
    uMin + v1 + v2 + v3 < U ∧ 2 * uMin ≤ U ∧ 2 * v1 ≤ U ∧ 2 * v2 ≤ U ∧ 2 * v3 ≤ U ∧
      2 * (U - (uMin + v1 + v2 + v3)) ≤ U := by
  have hU2 : 2 ≤ U := by omega
  have h1 : uMin + v1 + v2 + v3 < U := by omega
  omega

/-! ### Initial constant-1 and unit-pad circuit prefix -/

/-- Result of building the initial constant-1 wire and unit zero-pad gates for all variables in
`S`. -/
structure InitPadResult {K : Type*} [CommRing K] {n : ℕ} (V : Fin n → ℕ) (B : ℕ)
    (S : Finset (Fin n)) where
  /-- Number of gates in the prefix. -/
  size : ℕ
  /-- Resulting balanced builder state. -/
  st : BalancedState K n V B size
  /-- Wire computing constant `1` with zero syntactic variable vector. -/
  wireOne : Wire n size
  /-- Specification of `wireOne`. -/
  hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0
  /-- Family of unit constant-1 zero-pad wires indexed by variables. -/
  unitPad : Fin n → Wire n size
  /-- Specification of `unitPad` on `S`. -/
  hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
    spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0
  /-- Gate count upper bound. -/
  size_le : size ≤ 1 + S.card
  /-- Edge count upper bound. -/
  edge_le : edgeCountProgram st.prog ≤ 3 * S.card

private structure UnitPadResult {K : Type*} [CommRing K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (L : List (Fin n)) where
  size' : ℕ
  st' : BalancedState K n V B size'
  ext : ProgExtends st.prog st'.prog
  mapW : Fin n → Wire n size'
  hunit : ∀ i ∈ L, spPoly st'.prog (mapW i) = 1 ∧
    spVarVec st'.prog (mapW i) = fun j ↦ if i = j then 1 else 0
  size_le : size' ≤ g + L.length
  edge_le : edgeCountProgram st'.prog ≤ edgeCountProgram st.prog + 3 * L.length

/-- Helper pushing unit zero-pad gates for each variable in a list `L`. -/
private noncomputable def pushUnitPads {K : Type*} [CommRing K] {n : ℕ} {V : Fin n → ℕ}
    {B : ℕ} (hB : 3 ≤ B) :
    (L : List (Fin n)) → (∀ i ∈ L, 1 ≤ V i) →
    {g : ℕ} → (st : BalancedState K n V B g) → (wireOne : Wire n g) →
    (spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0) →
    UnitPadResult st L
  | [], _, g, st, wireOne, _ =>
    { size' := g
      st' := st
      ext := ProgExtends.refl st.prog
      mapW := fun _ ↦ wireOne
      hunit := fun _ hi ↦ False.elim (List.not_mem_nil hi)
      size_le := le_rfl
      edge_le := le_rfl }
  | i₀ :: rest, hV, g, st, wireOne, hOne => by
    let ws : Fin 3 → Wire n g := ![wireOne, .input i₀, .input i₀]
    let c : Fin 3 → K := ![1, 1, -1]
    have hv : ∀ j : Fin 3, spVarVec st.prog (ws j) ≤ V := fun j k ↦ by
      fin_cases j
      · change spVarVec st.prog wireOne k ≤ V k; rw [hOne.2]; exact Nat.zero_le _
      · change spVarVec st.prog (.input i₀) k ≤ V k
        rw [spVarVec_input]; dsimp only
        split_ifs with h
        · subst h; exact hV i₀ (by simp)
        · exact Nat.zero_le _
      · change spVarVec st.prog (.input i₀) k ≤ V k
        rw [spVarVec_input]; dsimp only
        split_ifs with h
        · subst h; exact hV i₀ (by simp)
        · exact Nat.zero_le _
    set st₁ := st.pushAdd 3 hB c ws hv
    have ext₁ : ProgExtends st.prog st₁.prog := st.pushAdd_extends 3 hB c ws hv
    let wPad : Wire n (g + 1) := .gate (Fin.last g)
    have hwPadPoly : spPoly st₁.prog wPad = 1 := by
      rw [BalancedState.spPoly_pushAdd_last, Fin.sum_univ_three]
      change C (1 : K) * spPoly st.prog wireOne + C (1 : K) * spPoly st.prog (.input i₀) +
        C (-1 : K) * spPoly st.prog (.input i₀) = 1
      rw [hOne.1, spPoly_input, map_one, map_neg, map_one]
      ring
    have hwPadVar : spVarVec st₁.prog wPad = fun j ↦ if i₀ = j then 1 else 0 := by
      funext k
      rw [BalancedState.spVarVec_pushAdd_last]; dsimp only
      apply le_antisymm
      · refine Finset.sup_le fun j _ ↦ ?_
        fin_cases j
        · change spVarVec st.prog wireOne k ≤ _; rw [hOne.2]; exact Nat.zero_le _
        · change spVarVec st.prog (.input i₀) k ≤ _; rw [spVarVec_input]
        · change spVarVec st.prog (.input i₀) k ≤ _; rw [spVarVec_input]
      · have h1 := Finset.le_sup (f := fun j : Fin 3 ↦ spVarVec st.prog (ws j) k)
          (Finset.mem_univ (1 : Fin 3))
        change spVarVec st.prog (.input i₀) k ≤ _ at h1
        rw [spVarVec_input] at h1
        exact h1
    let wireOne₁ := liftWire ext₁.le wireOne
    have hOne₁ : spPoly st₁.prog wireOne₁ = 1 ∧ spVarVec st₁.prog wireOne₁ = 0 :=
      ⟨by rw [ext₁.spPoly_liftWire, hOne.1], by rw [ext₁.spVarVec_liftWire, hOne.2]⟩
    rcases pushUnitPads hB rest (fun i hi ↦ hV i (by simp [hi])) st₁ wireOne₁ hOne₁ with
      ⟨size', st', extRest, mapW, hunitRest, hsizeRest, hedgeRest⟩
    let map' : Fin n → Wire n size' :=
      fun i ↦ if i = i₀ then liftWire extRest.le wPad else mapW i
    exact
      { size' := size'
        st' := st'
        ext := ext₁.trans extRest
        mapW := map'
        hunit := fun i hi ↦ by
          by_cases hi0 : i = i₀
          · subst hi0
            simp only [map', ↓reduceIte, extRest.spPoly_liftWire, extRest.spVarVec_liftWire]
            exact ⟨hwPadPoly, hwPadVar⟩
          · simp only [map', hi0, ↓reduceIte]
            have hmem : i ∈ rest := by
              rcases List.mem_cons.mp hi with rfl | h
              · exact absurd rfl hi0
              · exact h
            exact hunitRest i hmem
        size_le := by simp only [List.length_cons]; omega
        edge_le := by
          have h2 : edgeCountProgram st₁.prog = edgeCountProgram st.prog + 3 :=
            BalancedState.edgeCount_pushAdd st 3 hB c ws hv
          simp only [List.length_cons]
          omega }

/-- Build the initial `BalancedState` with `wireOne` (`= 1`) and `unitPad i` for all `i ∈ S`. -/
noncomputable def buildInitPad {K : Type*} [CommRing K] {n : ℕ} (V : Fin n → ℕ) (B : ℕ)
    (hB : 3 ≤ B) (S : Finset (Fin n)) (hV : ∀ i ∈ S, 1 ≤ V i) : InitPadResult (K := K) V B S :=
  let st0 := BalancedState.empty K n V B
  let st1 := st0.pushConst 1
  let wireOne1 : Wire n 1 := .gate (Fin.last 0)
  have hOne1 : spPoly st1.prog wireOne1 = 1 ∧ spVarVec st1.prog wireOne1 = 0 :=
    ⟨by rw [BalancedState.spPoly_pushConst_last, map_one],
     BalancedState.spVarVec_pushConst_last st0 1⟩
  let r := pushUnitPads hB S.toList (fun i hi ↦ hV i (Finset.mem_toList.mp hi)) st1 wireOne1 hOne1
  { size := r.size'
    st := r.st'
    wireOne := liftWire r.ext.le wireOne1
    hOne := ⟨by rw [r.ext.spPoly_liftWire, hOne1.1], by rw [r.ext.spVarVec_liftWire, hOne1.2]⟩
    unitPad := r.mapW
    hunit := fun i hi ↦ r.hunit i (Finset.mem_toList.mpr hi)
    size_le := by have := r.size_le; rw [Finset.length_toList] at this; omega
    edge_le := by
      have h1 := r.edge_le
      have h2 : edgeCountProgram st1.prog = edgeCountProgram st0.prog :=
        BalancedState.edgeCount_pushConst st0 1
      have h0 : edgeCountProgram st0.prog = 0 := by cases st0.prog; exact edgeCountProgram_empty
      rw [Finset.length_toList] at h1
      omega }

/-! ### Generic summand-plan compiler -/

/-- A plan describing a single balanced product summand in a balanced addition gate. -/
inductive SummandPlan (K : Type*) (n g : ℕ) where
  /-- Scalar multiple of a product of `r ≤ 4` wires. -/
  | le4 (coeff : K) (r : ℕ) (hr : r ≤ 4) (ws : Fin r → Wire n g)
  /-- 5-factor product handled by Subcase B1 (direct or pair-and-pad). -/
  | fiveB1 (ws : Fin 5 → Wire n g)
  /-- 5-factor product in Subcase B2 (dominant factor `wU` times 4 remaining factors). -/
  | fiveB2 (wU : Wire n g) (ws4 : Fin 4 → Wire n g)

/-- Scalar coefficient attached to a `SummandPlan`. -/
@[expose] def SummandPlan.coeff {K : Type*} [One K] {n g : ℕ} : SummandPlan K n g → K
  | .le4 c _ _ _ => c
  | .fiveB1 _ => 1
  | .fiveB2 _ _ => 1

/-- Polynomial represented by a `SummandPlan` in program `p`. -/
@[expose] noncomputable def SummandPlan.poly {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) : SummandPlan K n g → MvPolynomial (Fin n) K
  | .le4 c _ _ ws => C c * ∏ j, spPoly p (ws j)
  | .fiveB1 ws => ∏ j, spPoly p (ws j)
  | .fiveB2 wU ws4 => spPoly p wU * ∏ j, spPoly p (ws4 j)

/-- Validity predicate guaranteeing that a `SummandPlan` compiles into a balanced product wire
with variable-degree vector bounded by `targetV`. -/
@[expose] def SummandPlan.Valid {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (targetV : Fin n → ℕ) : SummandPlan K n g → Prop
  | .le4 _ _ _ ws =>
    (fun i ↦ ∑ j, spVarVec p (ws j) i) ≤ targetV ∧
      ∀ j, 2 * varWeight (spVarVec p (ws j)) ≤ varWeight targetV
  | .fiveB1 ws =>
    (fun i ↦ ∑ j : Fin 5, spVarVec p (ws j) i) ≤ targetV ∧
      (∀ j : Fin 5, 2 * varWeight (spVarVec p (ws j)) ≤ varWeight targetV) ∧
      ((∀ j : Fin 5, 2 * varWeight (spVarVec p (ws j)) ≤
          ∑ j' : Fin 5, varWeight (spVarVec p (ws j'))) ∨
        ∃ (a b : Fin 5), a ≠ b ∧
          varWeight (spVarVec p (ws a)) ≤ varWeight (spVarVec p (ws b)) ∧
          2 * varWeight (spVarVec p (ws b)) ≤ varWeight targetV / 2 ∧
          varWeight (spVarVec p (ws b)) - varWeight (spVarVec p (ws a)) ≤
            varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec p (ws j)))
  | .fiveB2 wU ws4 =>
    (fun i ↦ spVarVec p wU i + ∑ j : Fin 4, spVarVec p (ws4 j) i) ≤ targetV ∧
      2 * varWeight (spVarVec p wU) ≤ varWeight targetV ∧
      ∑ j : Fin 4, varWeight (spVarVec p (ws4 j)) < varWeight (spVarVec p wU) ∧
      (∀ j : Fin 4, 2 * varWeight (spVarVec p (ws4 j)) ≤ varWeight (spVarVec p wU)) ∧
      2 * (varWeight (spVarVec p wU) - ∑ j : Fin 4, varWeight (spVarVec p (ws4 j))) ≤
        varWeight (spVarVec p wU)

/-- Evaluation of a `≤ 4`-factor `SummandPlan`. -/
@[simp] theorem SummandPlan.poly_le4 {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (c : K) (r : ℕ) (hr : r ≤ 4) (ws : Fin r → Wire n g) :
    (SummandPlan.le4 c r hr ws).poly p = C c * ∏ j, spPoly p (ws j) := rfl

/-- Evaluation of a Subcase-B1 5-factor `SummandPlan`. -/
@[simp] theorem SummandPlan.poly_fiveB1 {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (ws : Fin 5 → Wire n g) :
    (SummandPlan.fiveB1 ws).poly p = ∏ j, spPoly p (ws j) := rfl

/-- Evaluation of a Subcase-B2 5-factor `SummandPlan`. -/
@[simp] theorem SummandPlan.poly_fiveB2 {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (wU : Wire n g) (ws4 : Fin 4 → Wire n g) :
    (SummandPlan.fiveB2 wU ws4).poly p = spPoly p wU * ∏ j, spPoly p (ws4 j) := rfl

/-- Characterization of `SummandPlan.Valid` for `.le4`. -/
theorem SummandPlan.valid_le4_iff {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (targetV : Fin n → ℕ)
    (c : K) (r : ℕ) (hr : r ≤ 4) (ws : Fin r → Wire n g) :
    (SummandPlan.le4 c r hr ws).Valid p targetV ↔
      (fun i ↦ ∑ j, spVarVec p (ws j) i) ≤ targetV ∧
        ∀ j, 2 * varWeight (spVarVec p (ws j)) ≤ varWeight targetV := Iff.rfl

/-- Characterization of `SummandPlan.Valid` for `.fiveB1`. -/
theorem SummandPlan.valid_fiveB1_iff {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (targetV : Fin n → ℕ) (ws : Fin 5 → Wire n g) :
    (SummandPlan.fiveB1 ws).Valid p targetV ↔
      (fun i ↦ ∑ j : Fin 5, spVarVec p (ws j) i) ≤ targetV ∧
        (∀ j : Fin 5, 2 * varWeight (spVarVec p (ws j)) ≤ varWeight targetV) ∧
        ((∀ j : Fin 5, 2 * varWeight (spVarVec p (ws j)) ≤
            ∑ j' : Fin 5, varWeight (spVarVec p (ws j'))) ∨
          ∃ (a b : Fin 5), a ≠ b ∧
            varWeight (spVarVec p (ws a)) ≤ varWeight (spVarVec p (ws b)) ∧
            2 * varWeight (spVarVec p (ws b)) ≤ varWeight targetV / 2 ∧
            varWeight (spVarVec p (ws b)) - varWeight (spVarVec p (ws a)) ≤
              varWeight targetV - ∑ j : Fin 5, varWeight (spVarVec p (ws j))) := Iff.rfl

/-- Characterization of `SummandPlan.Valid` for `.fiveB2`. -/
theorem SummandPlan.valid_fiveB2_iff {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (targetV : Fin n → ℕ)
    (wU : Wire n g) (ws4 : Fin 4 → Wire n g) :
    (SummandPlan.fiveB2 wU ws4).Valid p targetV ↔
      (fun i ↦ spVarVec p wU i + ∑ j : Fin 4, spVarVec p (ws4 j) i) ≤ targetV ∧
        2 * varWeight (spVarVec p wU) ≤ varWeight targetV ∧
        ∑ j : Fin 4, varWeight (spVarVec p (ws4 j)) < varWeight (spVarVec p wU) ∧
        (∀ j : Fin 4, 2 * varWeight (spVarVec p (ws4 j)) ≤ varWeight (spVarVec p wU)) ∧
        2 * (varWeight (spVarVec p wU) - ∑ j : Fin 4, varWeight (spVarVec p (ws4 j))) ≤
          varWeight (spVarVec p wU) := Iff.rfl

private def SummandPlan.lift {K : Type*} {n g g' : ℕ} (h : g ≤ g') :
    SummandPlan K n g → SummandPlan K n g'
  | .le4 c r hr ws => .le4 c r hr (fun j ↦ liftWire h (ws j))
  | .fiveB1 ws => .fiveB1 (fun j ↦ liftWire h (ws j))
  | .fiveB2 wU ws4 => .fiveB2 (liftWire h wU) (fun j ↦ liftWire h (ws4 j))

private theorem SummandPlan.poly_lift {K : Type*} [CommSemiring K] {n g g' : ℕ}
    {p : Program (sigmaPiSignature K) n g} {p' : Program (sigmaPiSignature K) n g'}
    (ext : ProgExtends p p') (pl : SummandPlan K n g) :
    (pl.lift ext.le).poly p' = pl.poly p := by
  cases pl with
  | le4 c r hr ws => simp [SummandPlan.lift, SummandPlan.poly, ext.spPoly_liftWire]
  | fiveB1 ws => simp [SummandPlan.lift, SummandPlan.poly, ext.spPoly_liftWire]
  | fiveB2 wU ws4 => simp [SummandPlan.lift, SummandPlan.poly, ext.spPoly_liftWire]

private theorem SummandPlan.valid_lift {K : Type*} {n g g' : ℕ}
    {p : Program (sigmaPiSignature K) n g} {p' : Program (sigmaPiSignature K) n g'}
    (ext : ProgExtends p p') {targetV : Fin n → ℕ} {pl : SummandPlan K n g}
    (hv : pl.Valid p targetV) : (pl.lift ext.le).Valid p' targetV := by
  cases pl with
  | le4 c r hr ws =>
    simpa only [SummandPlan.lift, SummandPlan.Valid, ext.spVarVec_liftWire] using hv
  | fiveB1 ws =>
    simpa only [SummandPlan.lift, SummandPlan.Valid, ext.spVarVec_liftWire] using hv
  | fiveB2 wU ws4 =>
    simpa only [SummandPlan.lift, SummandPlan.Valid, ext.spVarVec_liftWire] using hv

/-- Compile a single valid `SummandPlan` into a balanced product wire. -/
private noncomputable def buildOnePlan {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (S : Finset (Fin n)) (M : ℕ) (st : BalancedState K n V B g)
    (wireOne : Wire n g) (hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M)
    (pl : SummandPlan K n g) (hpl : pl.Valid st.prog targetV) :
    { r : Σ g' : ℕ, BalancedState K n V B g' × Wire n g' //
      ∃ _ext : ProgExtends st.prog r.2.1.prog,
        C pl.coeff * spPoly r.2.1.prog r.2.2 = pl.poly st.prog ∧
        spVarVec r.2.1.prog r.2.2 ≤ targetV ∧
        r.1 ≤ g + (2 * ((M + 2) * (S.card + 1)) + 2) ∧
        edgeCountProgram r.2.1.prog ≤
          edgeCountProgram st.prog + (6 * ((M + 2) * (S.card + 1)) + 8) } := by
  cases pl with
  | le4 c r hr ws =>
    let res := buildProdLe4 S M st wireOne hOne unitPad hunit targetV hTV hTsupp hTbound
      r hr ws hpl.1 hpl.2
    exact ⟨⟨res.size', res.st', res.wire⟩, res.ext,
      by simp [SummandPlan.coeff, SummandPlan.poly, res.poly_eq],
      res.var_le, by dsimp only; have := res.size_le; omega,
      by dsimp only; have := res.edge_le; omega⟩
  | fiveB1 ws =>
    let res := buildProdFivePair S M st wireOne hOne unitPad hunit targetV hTV hTsupp hTbound
      ws hpl.1 hpl.2.1 hpl.2.2
    exact ⟨⟨res.size', res.st', res.wire⟩, res.ext,
      by simp [SummandPlan.coeff, SummandPlan.poly, res.poly_eq],
      res.var_le, res.size_le, res.edge_le⟩
  | fiveB2 wU ws4 =>
    let res := buildProdFiveB2 S M st unitPad hunit targetV hTV hTsupp hTbound
      wU ws4 hpl.1 hpl.2.1 hpl.2.2.1 hpl.2.2.2.1 hpl.2.2.2.2
    exact ⟨⟨res.size', res.st', res.wire⟩, res.ext,
      by simp [SummandPlan.coeff, SummandPlan.poly, res.poly_eq],
      res.var_le, by dsimp only; have := res.size_le; omega,
      by dsimp only; have := res.edge_le; omega⟩

private structure PlanListResult {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (S : Finset (Fin n)) (M : ℕ)
    (targetV : Fin n → ℕ) (st : BalancedState K n V B g)
    (plans : List (SummandPlan K n g)) where
  size' : ℕ
  st' : BalancedState K n V B size'
  ext : ProgExtends st.prog st'.prog
  coeffs : Fin plans.length → K
  wires : Fin plans.length → Wire n size'
  sum_eq : (∑ j : Fin plans.length, C (coeffs j) * spPoly st'.prog (wires j)) =
    (plans.map (SummandPlan.poly st.prog)).sum
  var_le : ∀ j : Fin plans.length, spVarVec st'.prog (wires j) ≤ targetV
  size_le : size' ≤ g + plans.length * (2 * ((M + 2) * (S.card + 1)) + 2)
  edge_le : edgeCountProgram st'.prog ≤
    edgeCountProgram st.prog + plans.length * (6 * ((M + 2) * (S.card + 1)) + 8)

/-- Compile a list of valid `SummandPlan`s into a parallel array of wires and scalar weights. -/
private noncomputable def buildPlanList {K : Type*} [CommSemiring K] {n : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (S : Finset (Fin n)) (M : ℕ)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M) :
    (fuel : ℕ) → {g : ℕ} → (st : BalancedState K n V B g) →
    (wireOne : Wire n g) → (spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0) →
    (unitPad : Fin n → Wire n g) →
    (∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0) →
    (plans : List (SummandPlan K n g)) → plans.length ≤ fuel →
    (∀ pl ∈ plans, pl.Valid st.prog targetV) →
    PlanListResult S M targetV st plans
  | 0, g, st, _, _, _, _, [], _, _ =>
    { size' := g
      st' := st
      ext := ProgExtends.refl st.prog
      coeffs := Fin.elim0
      wires := Fin.elim0
      sum_eq := by simp
      var_le := fun j ↦ j.elim0
      size_le := by simp
      edge_le := by simp }
  | 0, _, _, _, _, _, _, _ :: _, hfuel, _ =>
    False.elim (by simp at hfuel)
  | _ + 1, g, st, _, _, _, _, [], _, _ =>
    { size' := g
      st' := st
      ext := ProgExtends.refl st.prog
      coeffs := Fin.elim0
      wires := Fin.elim0
      sum_eq := by simp
      var_le := fun j ↦ j.elim0
      size_le := by simp
      edge_le := by simp }
  | fuel + 1, g, st, wireOne, hOne, unitPad, hunit, pl :: rest, hfuel, hvalid =>
    let r1 := buildOnePlan S M st wireOne hOne unitPad hunit targetV hTV hTsupp hTbound
      pl (hvalid pl (by simp))
    let ext1 := Classical.choose r1.2
    have hr1 := Classical.choose_spec r1.2
    let wireOne1 := liftWire ext1.le wireOne
    have hOne1 : spPoly r1.1.2.1.prog wireOne1 = 1 ∧ spVarVec r1.1.2.1.prog wireOne1 = 0 :=
      ⟨by rw [ext1.spPoly_liftWire, hOne.1], by rw [ext1.spVarVec_liftWire, hOne.2]⟩
    let unitPad1 := fun i ↦ liftWire ext1.le (unitPad i)
    have hunit1 : ∀ i ∈ S, spPoly r1.1.2.1.prog (unitPad1 i) = 1 ∧
        spVarVec r1.1.2.1.prog (unitPad1 i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
      ⟨by rw [ext1.spPoly_liftWire]; exact (hunit i hi).1,
       by rw [ext1.spVarVec_liftWire]; exact (hunit i hi).2⟩
    let restLifted := rest.map (SummandPlan.lift ext1.le)
    have hlenEq : restLifted.length = rest.length := List.length_map _
    have hvalidRest : ∀ pl' ∈ restLifted, pl'.Valid r1.1.2.1.prog targetV := by
      intro pl' hmem
      rcases List.mem_map.mp hmem with ⟨pl₀, hpl₀, rfl⟩
      exact SummandPlan.valid_lift ext1 (hvalid pl₀ (by simp [hpl₀]))
    let r2 := buildPlanList S M targetV hTV hTsupp hTbound fuel r1.1.2.1 wireOne1 hOne1
      unitPad1 hunit1 restLifted (by simp only [List.length_cons] at hfuel; omega) hvalidRest
    let cs : Fin (rest.length + 1) → K :=
      Fin.cons pl.coeff (fun j : Fin rest.length ↦ r2.coeffs (j.cast hlenEq.symm))
    let ws : Fin (rest.length + 1) → Wire n r2.size' :=
      Fin.cons (liftWire r2.ext.le r1.1.2.2)
        (fun j : Fin rest.length ↦ r2.wires (j.cast hlenEq.symm))
    { size' := r2.size'
      st' := r2.st'
      ext := ext1.trans r2.ext
      coeffs := cs
      wires := ws
      sum_eq := by
        change (∑ j : Fin (rest.length + 1), C (cs j) * spPoly r2.st'.prog (ws j)) = _
        rw [Fin.sum_univ_succ]
        simp only [cs, ws, Fin.cons_zero, Fin.cons_succ, r2.ext.spPoly_liftWire, hr1.1,
          List.map_cons, List.sum_cons]
        congr 1
        have hreidx : (∑ j : Fin rest.length, C (r2.coeffs (j.cast hlenEq.symm)) *
            spPoly r2.st'.prog (r2.wires (j.cast hlenEq.symm))) =
            ∑ j : Fin restLifted.length, C (r2.coeffs j) * spPoly r2.st'.prog (r2.wires j) :=
          Fintype.sum_equiv (finCongr hlenEq.symm) _ _ (fun _ ↦ rfl)
        rw [hreidx, r2.sum_eq]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left fun pl₀ _ ↦ SummandPlan.poly_lift ext1 pl₀
      var_le := fun j ↦ by
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp only [ws, Fin.cons_zero, r2.ext.spVarVec_liftWire]; exact hr1.2.1
        · simp only [ws, Fin.cons_succ]; exact r2.var_le _
      size_le := by
        calc r2.size'
            ≤ r1.1.1 + restLifted.length * (2 * ((M + 2) * (S.card + 1)) + 2) := r2.size_le
          _ = r1.1.1 + rest.length * (2 * ((M + 2) * (S.card + 1)) + 2) := by rw [hlenEq]
          _ ≤ (g + (2 * ((M + 2) * (S.card + 1)) + 2)) +
              rest.length * (2 * ((M + 2) * (S.card + 1)) + 2) := Nat.add_le_add_right hr1.2.2.1 _
          _ = g + (pl :: rest).length * (2 * ((M + 2) * (S.card + 1)) + 2) := by
              simp only [List.length_cons, Nat.succ_mul]; ring
      edge_le := by
        calc edgeCountProgram r2.st'.prog
            ≤ edgeCountProgram r1.1.2.1.prog +
              restLifted.length * (6 * ((M + 2) * (S.card + 1)) + 8) := r2.edge_le
          _ = edgeCountProgram r1.1.2.1.prog +
              rest.length * (6 * ((M + 2) * (S.card + 1)) + 8) := by rw [hlenEq]
          _ ≤ (edgeCountProgram st.prog + (6 * ((M + 2) * (S.card + 1)) + 8)) +
              rest.length * (6 * ((M + 2) * (S.card + 1)) + 8) := Nat.add_le_add_right hr1.2.2.2 _
          _ = edgeCountProgram st.prog +
              (pl :: rest).length * (6 * ((M + 2) * (S.card + 1)) + 8) := by
              simp only [List.length_cons, Nat.succ_mul]; ring }

/-- Combine `≤ Lmax` valid `SummandPlan`s (`Lmax + 2 ≤ B`) with `+ Z(targetV) - Z(targetV)`
to emit a single balanced addition gate computing `(plans.map poly).sum` with EXACT
`spVarVec = targetV` (for `0 < varWeight targetV`). -/
noncomputable def buildTargetFromPlans {K : Type*} [CommRing K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (S : Finset (Fin n)) (M Lmax : ℕ) (hLB : Lmax + 2 ≤ B)
    (st : BalancedState K n V B g)
    (wireOne : Wire n g) (hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (targetV : Fin n → ℕ) (hTV : targetV ≤ V) (hTpos : 0 < varWeight targetV)
    (hTsupp : ∀ i, 0 < targetV i → i ∈ S) (hTbound : ∀ i, targetV i ≤ 2 ^ M)
    (plans : List (SummandPlan K n g)) (hlen : plans.length ≤ Lmax)
    (hvalid : ∀ pl ∈ plans, pl.Valid st.prog targetV) :
    { r : Σ g' : ℕ, BalancedState K n V B g' × Wire n g' //
      ∃ _ext : ProgExtends st.prog r.2.1.prog,
        spPoly r.2.1.prog r.2.2 = (plans.map (SummandPlan.poly st.prog)).sum ∧
        spVarVec r.2.1.prog r.2.2 = targetV ∧
        r.1 ≤ g + Lmax * (2 * ((M + 2) * (S.card + 1)) + 2) + (M + 2) * (S.card + 1) + 1 ∧
        edgeCountProgram r.2.1.prog ≤
          edgeCountProgram st.prog + Lmax * (6 * ((M + 2) * (S.card + 1)) + 8) +
            3 * ((M + 2) * (S.card + 1)) + (Lmax + 2) } := by
  let rl := buildPlanList S M targetV hTV hTsupp hTbound plans.length st wireOne hOne unitPad
    hunit plans le_rfl hvalid
  let unitPad1 := fun i ↦ liftWire rl.ext.le (unitPad i)
  have hunit1 : ∀ i ∈ S, spPoly rl.st'.prog (unitPad1 i) = 1 ∧
      spVarVec rl.st'.prog (unitPad1 i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
    ⟨by rw [rl.ext.spPoly_liftWire]; exact (hunit i hi).1,
     by rw [rl.ext.spVarVec_liftWire]; exact (hunit i hi).2⟩
  let rZ := buildZeroPad S M rl.st' unitPad1 hunit1 targetV hTpos hTsupp hTV hTbound
  let cs : Fin (plans.length + 2) → K :=
    Fin.snoc (Fin.snoc rl.coeffs 1) (-1)
  let ws : Fin (plans.length + 2) → Wire n rZ.size' :=
    Fin.snoc (Fin.snoc (fun j ↦ liftWire rZ.ext.le (rl.wires j)) rZ.wire) rZ.wire
  have hv : ∀ j : Fin (plans.length + 2), spVarVec rZ.st'.prog (ws j) ≤ V := by
    intro j
    refine Fin.lastCases ?_ (fun j1 ↦ ?_) j
    · simp only [ws, Fin.snoc_last, rZ.var_eq]; exact hTV
    · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j1
      · simp only [ws, Fin.snoc_castSucc, Fin.snoc_last, rZ.var_eq]; exact hTV
      · simp only [ws, Fin.snoc_castSucc, rZ.ext.spVarVec_liftWire]
        exact le_trans (rl.var_le j0) hTV
  let stFin := rZ.st'.pushAdd (plans.length + 2) (by omega) cs ws hv
  let extFin := rZ.st'.pushAdd_extends (plans.length + 2) (by omega) cs ws hv
  refine ⟨⟨rZ.size' + 1, stFin, .gate (Fin.last rZ.size')⟩,
    (rl.ext.trans rZ.ext).trans extFin, ?_, ?_, ?_, ?_⟩
  · rw [BalancedState.spPoly_pushAdd_last, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [cs, ws, Fin.snoc_last, Fin.snoc_castSucc, rZ.ext.spPoly_liftWire, rZ.poly_eq,
      mul_one, map_one, map_neg, rl.sum_eq]
    ring
  · funext i
    rw [BalancedState.spVarVec_pushAdd_last]
    apply le_antisymm
    · refine Finset.sup_le fun j _ ↦ ?_
      refine Fin.lastCases ?_ (fun j1 ↦ ?_) j
      · simp only [ws, Fin.snoc_last, rZ.var_eq]; exact le_rfl
      · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j1
        · simp only [ws, Fin.snoc_castSucc, Fin.snoc_last, rZ.var_eq]; exact le_rfl
        · simp only [ws, Fin.snoc_castSucc, rZ.ext.spVarVec_liftWire]
          exact rl.var_le j0 i
    · have hle := Finset.le_sup (f := fun j : Fin (plans.length + 2) ↦
        spVarVec rZ.st'.prog (ws j) i) (Finset.mem_univ (Fin.last (plans.length + 1)))
      simp only [ws, Fin.snoc_last, rZ.var_eq] at hle
      exact hle
  · dsimp only
    have h1 := rl.size_le
    have h2 := rZ.size_le
    have hmul : plans.length * (2 * ((M + 2) * (S.card + 1)) + 2) ≤
        Lmax * (2 * ((M + 2) * (S.card + 1)) + 2) := Nat.mul_le_mul_right _ hlen
    omega
  · dsimp only
    have h1 := rl.edge_le
    have h2 := rZ.edge_le
    rw [BalancedState.edgeCount_pushAdd]
    have hmul : plans.length * (6 * ((M + 2) * (S.card + 1)) + 8) ≤
        Lmax * (6 * ((M + 2) * (S.card + 1)) + 8) := Nat.mul_le_mul_right _ hlen
    omega

/-! ### Balancing targets sorted by weight -/

/-- A target polynomial to materialize in the balanced circuit: either `[u]` or `[u : v]`. -/
inductive BalTarget (n g : ℕ) where
  /-- Gate polynomial `[u]`. -/
  | gate (u : Wire n g)
  /-- Snipped quotient polynomial `[u : v]`. -/
  | quot (u v : Wire n g)
  deriving DecidableEq

/-- Polynomial associated with a balancing target `τ`. -/
@[expose] noncomputable def BalTarget.poly {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) : BalTarget n g → MvPolynomial (Fin n) K
  | .gate u => gatePoly p u
  | .quot u v => gateQuotient p u v

/-- Syntactic variable-degree vector associated with a balancing target `τ`. -/
@[expose] noncomputable def BalTarget.varVec {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) : BalTarget n g → (Fin n → ℕ)
  | .gate u => arithVarVec p u
  | .quot u v => snippedVarVec p u v

/-- Weight (`varWeight`) associated with a balancing target `τ`. -/
@[expose] noncomputable def BalTarget.weight {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (τ : BalTarget n g) : ℕ :=
  varWeight (τ.varVec p)

/-- Membership of a balancing target's endpoints in a wire set `R`. -/
@[expose] def BalTarget.InR {n g : ℕ} (R : Finset (Wire n g)) : BalTarget n g → Prop
  | .gate u => u ∈ R
  | .quot u v => u ∈ R ∧ v ∈ R

/-- Polynomial of a gate target `.gate u`. -/
@[simp] theorem BalTarget.poly_gate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    (BalTarget.gate u).poly p = gatePoly p u := rfl

/-- Polynomial of a quotient target `.quot u v`. -/
@[simp] theorem BalTarget.poly_quot {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    (BalTarget.quot u v).poly p = gateQuotient p u v := rfl

/-- Degree vector of a gate target `.gate u`. -/
@[simp] theorem BalTarget.varVec_gate {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    (BalTarget.gate u).varVec p = arithVarVec p u := rfl

/-- Degree vector of a quotient target `.quot u v`. -/
@[simp] theorem BalTarget.varVec_quot {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    (BalTarget.quot u v).varVec p = snippedVarVec p u v := rfl

/-- Weight of a balancing target equals `varWeight` of its degree vector. -/
theorem BalTarget.weight_eq {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (τ : BalTarget n g) :
    τ.weight p = varWeight (τ.varVec p) := rfl

/-- Weight of a gate target `.gate u`. -/
@[simp] theorem BalTarget.weight_gate {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    (BalTarget.gate u).weight p = varWeight (arithVarVec p u) := rfl

/-- Weight of a quotient target `.quot u v`. -/
@[simp] theorem BalTarget.weight_quot {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    (BalTarget.quot u v).weight p = varWeight (snippedVarVec p u v) := rfl

/-- Simple insertion helper for `sortBy`. -/
private def insertBy {α : Type*} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

/-- Insertion sort by a `ℕ`-valued key. -/
def sortBy {α : Type*} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)

private theorem length_insertBy {α : Type*} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertBy]
    split_ifs <;> simp [ih]

private theorem mem_insertBy {α : Type*} (key : α → ℕ) (x z : α) (l : List α) :
    z ∈ insertBy key x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insertBy {α : Type*} (key : α → ℕ) (x : α) (l : List α)
    (hl : l.Pairwise fun a b ↦ key a ≤ key b) :
    (insertBy key x l).Pairwise fun a b ↦ key a ≤ key b := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    rw [List.pairwise_cons] at hl
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact le_trans hxy (hl.1 z hzys)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      rcases (mem_insertBy key x z ys).mp hz with rfl | hzys
      · omega
      · exact hl.1 z hzys

/-- `sortBy` preserves list length. -/
theorem length_sortBy {α : Type*} (key : α → ℕ) (l : List α) :
    (sortBy key l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortBy, length_insertBy, ih]

/-- `sortBy` preserves list membership. -/
theorem mem_sortBy {α : Type*} (key : α → ℕ) (z : α) (l : List α) :
    z ∈ sortBy key l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, mem_insertBy, ih]

/-- `sortBy` produces a key-sorted list. -/
theorem pairwise_sortBy {α : Type*} (key : α → ℕ) (l : List α) :
    (sortBy key l).Pairwise fun a b ↦ key a ≤ key b := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => exact pairwise_insertBy key x _ ih

/-- Every `τ` has variable degree bounded by `τ.varVec p`. -/
theorem BalTarget.degreeOf_le {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (τ : BalTarget n g) (i : Fin n) :
    MvPolynomial.degreeOf i (τ.poly p) ≤ τ.varVec p i := by
  cases τ with
  | gate u => exact degreeOf_gatePoly_le p u i
  | quot u v => exact degreeOf_gateQuotient_le p u v i

/-- Convert a finite sum over a `Finset` into a `List.sum` of `List.map` over `s.toList`. -/
theorem finset_sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (f : α → β) : (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- Build the list of valid `SummandPlan`s for `[u]` when `2 ≤ |Var(u)|`. -/
noncomputable def makeGatePlans {K : Type*} [CommSemiring K] {n g g' : ℕ}
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (out : Wire n g)
    (u : Wire n g) (huR : u ∈ reachableWires p out) (ht : 2 ≤ varWeight (arithVarVec p u))
    (prog' : Program (sigmaPiSignature K) n g')
    (wireOf : BalTarget n g → Wire n g')
    (hready : ∀ τ : BalTarget n g, τ.InR (reachableWires p out) →
      τ.weight p < varWeight (arithVarVec p u) →
      spPoly prog' (wireOf τ) = τ.poly p ∧ spVarVec prog' (wireOf τ) = τ.varVec p) :
    { plans : List (SummandPlan K n g') //
      (plans.map (SummandPlan.poly prog')).sum = gatePoly p u ∧
      (∀ pl ∈ plans, pl.Valid prog' (arithVarVec p u)) ∧
      plans.length ≤ 2 * (reachableWires p out).card } := by
  classical
  let R := reachableWires p out
  let t := varWeight (arithVarVec p u)
  let m := t / 2 + 1
  let Smul := (mulFrontier p m).filter fun k ↦
    @decide (HasRightPath p u (.gate k)) (Classical.propDecidable _)
  let Sadd := (addFrontier p m).filter fun e ↦
    @decide (HasRightPath p u (.gate e.1)) (Classical.propDecidable _)
  let mkMul : Fin g → SummandPlan K n g' := fun k ↦
    match lineGate (p.lines k) with
    | .mul wL wR =>
      .le4 1 3 (by omega) ![wireOf (.quot u (.gate k)), wireOf (.gate wL), wireOf (.gate wR)]
    | _ => .le4 0 0 (by omega) Fin.elim0
  let mkAdd : Fin g × Fin 2 → SummandPlan K n g' := fun e ↦
    match lineGate (p.lines e.1) with
    | .add w₀ w₁ =>
      .le4 1 2 (by omega) ![wireOf (.quot u (.gate e.1)),
        wireOf (.gate (if e.2 = 0 then w₀ else w₁))]
    | _ => .le4 0 0 (by omega) Fin.elim0
  let plans := Smul.toList.map mkMul ++ Sadd.toList.map mkAdd
  have hcard2 : Smul.card + Sadd.card ≤ 2 * R.card := by
    let imgMul : Finset (Wire n g × Fin 2) := Smul.image fun k ↦ (.gate k, 0)
    let imgAdd : Finset (Wire n g × Fin 2) := Sadd.image fun e ↦ (.gate e.1, e.2)
    have hdisj : Disjoint imgMul imgAdd := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨e, he, heq⟩
      have hk1 : e.1 = k := Wire.gate.inj (Prod.mk.inj heq).1
      rcases (mem_mulFrontier p m k).mp (Finset.mem_filter.mp hk).1 with ⟨_, _, hl1, _, _⟩
      rcases (mem_addFrontier p m e).mp (Finset.mem_filter.mp he).1 with ⟨_, _, hl2, _, _⟩
      rw [hk1, hl1] at hl2; cases hl2
    have hsub : imgMul ∪ imgAdd ⊆ R ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
        have hr : HasRightPath p u (.gate k) := of_decide_eq_true (Finset.mem_filter.mp hk).2
        exact Finset.mem_product.mpr
          ⟨mem_reachableWires_of_hasRightPath p huR hr, Finset.mem_univ _⟩
      · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
        have hr : HasRightPath p u (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp he).2
        exact Finset.mem_product.mpr
          ⟨mem_reachableWires_of_hasRightPath p huR hr, Finset.mem_univ _⟩
    have h1 : imgMul.card = Smul.card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ Wire.gate.inj (Prod.mk.inj h).1
    have h2 : imgAdd.card = Sadd.card :=
      Finset.card_image_of_injective _ fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦
        Prod.ext (Wire.gate.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, h1, h2, Finset.card_product, Finset.card_univ,
      Fintype.card_fin] at hu
    omega
  refine ⟨plans, ?_, ?_, ?_⟩
  · rw [gatePoly_frontier_decomp_rightPath p (m := m) (by omega) (by omega)]
    rw [finset_sum_eq_toList_map_sum Smul, finset_sum_eq_toList_map_sum Sadd]
    simp only [plans, List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun k hk ↦ ?_
      have hkf := Finset.mem_toList.mp hk
      have hr : HasRightPath p u (.gate k) := of_decide_eq_true (Finset.mem_filter.mp hkf).2
      rcases (mem_mulFrontier p m k).mp (Finset.mem_filter.mp hkf).1 with
        ⟨wL, wR, hl, hwk, hwRlt⟩
      have hkR : Wire.gate k ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have hLR := lineGate_mul_mem_reachableWires p hkR hl
      have hobs := varWeight_mono (snippedVarVec_add_arithVarVec_le p hr)
      rw [varWeight_add] at hobs
      have hrhk := (isRightHeavy_iff p).mp hrh k wL wR hl
      have rQ := hready (.quot u (.gate k)) ⟨huR, hkR⟩
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rL := hready (.gate wL) hLR.1 (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rR := hready (.gate wR) hLR.2 (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      rw [mulFrontierTerm_of_lineGate p u hl]
      simp only [Function.comp_apply, mkMul, hl, SummandPlan.poly_le4, map_one,
        one_mul, Fin.prod_univ_three]
      change spPoly prog' (wireOf (.quot u (.gate k))) * spPoly prog' (wireOf (.gate wL)) *
        spPoly prog' (wireOf (.gate wR)) = _
      rw [rQ.1, rL.1, rR.1]; rfl
    · congr 1
      refine List.map_congr_left fun e he ↦ ?_
      have hef := Finset.mem_toList.mp he
      have hr : HasRightPath p u (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
      rcases (mem_addFrontier p m e).mp (Finset.mem_filter.mp hef).1 with
        ⟨w₀, w₁, hl, hwk, hwjlt⟩
      have hkR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have h01R := lineGate_add_mem_reachableWires p hkR hl
      have hobs := varWeight_mono (snippedVarVec_add_arithVarVec_le p hr)
      rw [varWeight_add] at hobs
      let wj := if e.2 = 0 then w₀ else w₁
      have hwjlt' : varWeight (arithVarVec p wj) < m := hwjlt
      have hwjR : wj ∈ R := by dsimp [wj]; split_ifs <;> [exact h01R.1; exact h01R.2]
      have rQ := hready (.quot u (.gate e.1)) ⟨huR, hkR⟩
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rJ := hready (.gate wj) hwjR
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      rw [addFrontierTerm_of_lineGate p u hl]
      simp only [Function.comp_apply, mkAdd, hl, SummandPlan.poly_le4, map_one,
        one_mul, Fin.prod_univ_two]
      change spPoly prog' (wireOf (.quot u (.gate e.1))) *
        spPoly prog' (wireOf (.gate wj)) = _
      rw [rQ.1, rJ.1]; rfl
  · intro pl hpl
    rcases List.mem_append.mp hpl with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, hk, rfl⟩
      have hkf := Finset.mem_toList.mp hk
      have hr : HasRightPath p u (.gate k) := of_decide_eq_true (Finset.mem_filter.mp hkf).2
      rcases (mem_mulFrontier p m k).mp (Finset.mem_filter.mp hkf).1 with
        ⟨wL, wR, hl, hwk, hwRlt⟩
      have hkR : Wire.gate k ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have hLR := lineGate_mul_mem_reachableWires p hkR hl
      have hobsVec := snippedVarVec_add_arithVarVec_le p hr
      have hobs := varWeight_mono hobsVec
      rw [varWeight_add] at hobs
      have hrhk := (isRightHeavy_iff p).mp hrh k wL wR hl
      have rQ := hready (.quot u (.gate k)) ⟨huR, hkR⟩
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rL := hready (.gate wL) hLR.1 (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rR := hready (.gate wR) hLR.2 (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      simp only [mkMul, hl, SummandPlan.Valid]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        rw [Fin.sum_univ_three]
        change spVarVec prog' (wireOf (.quot u (.gate k))) i +
          spVarVec prog' (wireOf (.gate wL)) i + spVarVec prog' (wireOf (.gate wR)) i ≤ _
        rw [rQ.2, rL.2, rR.2]
        have hmulV := congrFun (arithVarVec_mul p hl) i
        have hi := hobsVec i
        simp only [BalTarget.varVec, Pi.add_apply] at hi hmulV ⊢
        omega
      · fin_cases j
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ t
          rw [rQ.2]; simp only [BalTarget.varVec]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.gate wL))) ≤ t
          rw [rL.2]; simp only [BalTarget.varVec]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.gate wR))) ≤ t
          rw [rR.2]; simp only [BalTarget.varVec]; omega
    · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
      have hef := Finset.mem_toList.mp he
      have hr : HasRightPath p u (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
      rcases (mem_addFrontier p m e).mp (Finset.mem_filter.mp hef).1 with
        ⟨w₀, w₁, hl, hwk, hwjlt⟩
      have hkR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have h01R := lineGate_add_mem_reachableWires p hkR hl
      have hobsVec := snippedVarVec_add_arithVarVec_le p hr
      have hobs := varWeight_mono hobsVec
      rw [varWeight_add] at hobs
      let wj := if e.2 = 0 then w₀ else w₁
      have hwjlt' : varWeight (arithVarVec p wj) < m := hwjlt
      have hwjR : wj ∈ R := by dsimp [wj]; split_ifs <;> [exact h01R.1; exact h01R.2]
      have rQ := hready (.quot u (.gate e.1)) ⟨huR, hkR⟩
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      have rJ := hready (.gate wj) hwjR
        (by simp [BalTarget.weight, BalTarget.varVec]; omega)
      simp only [mkAdd, hl, SummandPlan.Valid]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        rw [Fin.sum_univ_two]
        change spVarVec prog' (wireOf (.quot u (.gate e.1))) i +
          spVarVec prog' (wireOf (.gate wj)) i ≤ _
        rw [rQ.2, rJ.2]
        have haddV := congrFun (arithVarVec_add p hl) i
        have hi := hobsVec i
        have hle : arithVarVec p wj i ≤ arithVarVec p (.gate e.1) i := by
          rw [haddV]; dsimp [wj]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        simp only [BalTarget.varVec, Pi.add_apply] at hi ⊢
        omega
      · fin_cases j
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate e.1)))) ≤ t
          rw [rQ.2]; simp only [BalTarget.varVec]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.gate wj))) ≤ t
          rw [rJ.2]; simp only [BalTarget.varVec]; omega
  · simp only [plans, List.length_append, List.length_map, Finset.length_toList]
    exact hcard2

end CslibFrontier.Circuits.Arithmetic.Multilinear
