module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.BalancingPlans
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Balancing Syntactically Multi-$k$-ic Circuits

Proves that every algebraic circuit `C` (either binary `Circuit (arithSignature K) n 1` or
unbounded fan-in `SPCircuit K n`) over any commutative ring `K` of edge count `s` admits an
equivalent balanced `SPCircuit` `C'` of polynomial size (`C'.size + edgeCount C' ≤ 548 * (s + 1)^6`
for binary circuits) such that:

* all addition gates in `C'` have fan-in at most `7 * (s + 1) ^ 2`,
* all multiplication gates in `C'` have fan-in at most `5`,
* every child `h` of every multiplication gate `g` in `C'` satisfies
  `2 * varWeight (spVarVec C'.program h) ≤ varWeight (spVarVec C'.program g)`,
* every gate wire `k` satisfies `spVarVec C'.program (.gate k) ≤ arithVarVec C.program out`
  coordinatewise, preserving syntactic multi-$k$-icity.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.balancing_circuits`: Polynomial-size balancing
  for binary arithmetic circuits `Circuit (arithSignature K) n 1`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.balancing_circuits_sp`: Polynomial-size balancing
  for unbounded fan-in `SPCircuit K n`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: build the list of valid `SummandPlan`s for a single multiplication frontier gate `k`
in the decomposition of `[u : v]` (Cases A, B0, B1, B2). -/
private noncomputable def makeQuotMulGatePlans {K : Type*} [CommSemiring K] {n g g' : ℕ}
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (out : Wire n g)
    (u v : Wire n g) (huR : u ∈ reachableWires p out) (hvR : v ∈ reachableWires p out)
    (ht : 2 ≤ varWeight (snippedVarVec p u v))
    (k : Fin g) (hk : k ∈ mulFrontierRel p (varWeight (snippedVarVec p u v) / 2 + 1) v)
    (hr : HasRightPath p u (.gate k))
    (prog' : Program (sigmaPiSignature K) n g')
    (wireOf : BalTarget n g → Wire n g')
    (hready : ∀ τ : BalTarget n g, τ.InR (reachableWires p out) →
      τ.weight p < varWeight (snippedVarVec p u v) →
      spPoly prog' (wireOf τ) = τ.poly p ∧ spVarVec prog' (wireOf τ) = τ.varVec p) :
    { plans : List (SummandPlan K n g') //
      (plans.map (SummandPlan.poly prog')).sum = mulFrontierRelTerm p u v k ∧
      (∀ pl ∈ plans, pl.Valid prog' (snippedVarVec p u v)) ∧
      plans.length ≤ 2 * (reachableWires p out).card } := by
  classical
  let R := reachableWires p out
  let t := varWeight (snippedVarVec p u v)
  let m := t / 2 + 1
  have hkMem := (mem_mulFrontierRel p m v k).mp hk
  let wL : Wire n g := Classical.choose hkMem
  have hwLspec := Classical.choose_spec hkMem
  let wR : Wire n g := Classical.choose hwLspec
  have hspec : lineGate (p.lines k) = .mul wL wR ∧
      m ≤ varWeight (snippedVarVec p (.gate k) v) ∧ varWeight (snippedVarVec p wR v) < m :=
    Classical.choose_spec hwLspec
  have hl := hspec.1
  have hwk := hspec.2.1
  have hwRlt := hspec.2.2
  have hkR : Wire.gate k ∈ R := mem_reachableWires_of_hasRightPath p huR hr
  have hLR := lineGate_mul_mem_reachableWires p hkR hl
  have hrkv : HasRightPath p (.gate k) v :=
    hasRightPath_of_varWeight_snippedVarVec_pos p (by omega)
  have hkne : Wire.gate k ≠ v := fun heq ↦ by
    rw [heq, snippedVarVec_self, varWeight_zero] at hwk; omega
  have hrRv : HasRightPath p wR v := by
    rcases (hasRightPath_iff p (.gate k) v).mp hrkv with ⟨T⟩
    exact (hasRightPath_iff p wR v).mpr ⟨(snippedProofTreeMulNeEquiv p k hkne hl T).2⟩
  have hmulVec : snippedVarVec p (.gate k) v = arithVarVec p wL + snippedVarVec p wR v :=
    snippedVarVec_mul_of_hasRightPath p hkne hl hrRv
  have hobsVec : snippedVarVec p u (.gate k) + snippedVarVec p (.gate k) v ≤
      snippedVarVec p u v := snippedVarVec_add_snippedVarVec_le p hr hrkv
  have hsum3Vec : snippedVarVec p u (.gate k) + arithVarVec p wL + snippedVarVec p wR v ≤
      snippedVarVec p u v := by
    intro i; have h1 := hobsVec i; have h2 := congrFun hmulVec i
    simp only [Pi.add_apply] at h1 h2 ⊢; omega
  have hobs : varWeight (snippedVarVec p u (.gate k)) +
      varWeight (snippedVarVec p (.gate k) v) ≤ t := by
    have := varWeight_mono hobsVec; rwa [varWeight_add] at this
  let u₁ := varWeight (snippedVarVec p u (.gate k))
  let u₂ := varWeight (snippedVarVec p wR v)
  let tw := varWeight (arithVarVec p wL)
  have hsum3Wt : u₁ + u₂ + tw ≤ t := by
    have := varWeight_mono hsum3Vec; simp only [varWeight_add] at this; omega
  have hu₁h : 2 * u₁ ≤ t := by omega
  have hu₂h : 2 * u₂ ≤ t := by omega
  have rQ1 := hready (.quot u (.gate k)) ⟨huR, hkR⟩
    (by rw [BalTarget.weight_quot]; omega)
  have rQ2 := hready (.quot wR v) ⟨hLR.2, hvR⟩
    (by rw [BalTarget.weight_quot]; omega)
  have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨u, huR⟩
  by_cases htwLe : tw ≤ t / 2
  · -- Case A: |Var(wL)| ≤ t / 2
    have rL := hready (.gate wL) hLR.1 (by rw [BalTarget.weight_gate]; omega)
    let pl : SummandPlan K n g' :=
      .le4 1 3 (by omega) ![wireOf (.quot u (.gate k)), wireOf (.gate wL), wireOf (.quot wR v)]
    refine ⟨[pl], ?_, ?_, by simp only [List.length_singleton]; dsimp only [R] at hRpos; omega⟩
    · rw [mulFrontierRelTerm_of_lineGate p u v hl]
      simp only [List.map_singleton, List.sum_singleton, pl, SummandPlan.poly_le4, map_one, one_mul,
        Fin.prod_univ_three]
      change spPoly prog' (wireOf (.quot u (.gate k))) * spPoly prog' (wireOf (.gate wL)) *
        spPoly prog' (wireOf (.quot wR v)) = _
      rw [rQ1.1, rL.1, rQ2.1]; rfl
    · intro pl' hpl'
      rw [List.mem_singleton.mp hpl']
      dsimp only [pl]
      rw [SummandPlan.valid_le4_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only; rw [Fin.sum_univ_three]
        change spVarVec prog' (wireOf (.quot u (.gate k))) i +
          spVarVec prog' (wireOf (.gate wL)) i + spVarVec prog' (wireOf (.quot wR v)) i ≤ _
        rw [rQ1.2, rL.2, rQ2.2, BalTarget.varVec_quot, BalTarget.varVec_gate, BalTarget.varVec_quot]
        have hi := hsum3Vec i
        simp only [Pi.add_apply] at hi
        omega
      · fin_cases j
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ t
          rw [rQ1.2, BalTarget.varVec_quot]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.gate wL))) ≤ t
          rw [rL.2, BalTarget.varVec_gate]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot wR v))) ≤ t
          rw [rQ2.2, BalTarget.varVec_quot]; omega
  · -- Case B: |Var(wL)| > t / 2 (hence 2 ≤ tw)
    have htwGt : t / 2 < tw := Nat.lt_of_not_le htwLe
    let U := max u₁ u₂
    let uMin := min u₁ u₂
    let isB2 : Prop := 1 ≤ uMin ∧ tw ≤ 2 * U
    let mw : ℕ := if isB2 then U / 2 + 1 else tw / 2 + 1
    have hmw2 : 2 ≤ mw := by
      dsimp only [mw]
      split_ifs with hb2
      · have hU2 : 2 ≤ U := by omega
        omega
      · omega
    have hmwLe : mw ≤ tw := by
      dsimp only [mw]
      split_ifs with hb2
      · omega
      · omega
    let SmulW := (mulFrontier p mw).filter fun h ↦
      @decide (HasRightPath p wL (.gate h)) (Classical.propDecidable _)
    let SaddW := (addFrontier p mw).filter fun e ↦
      @decide (HasRightPath p wL (.gate e.1)) (Classical.propDecidable _)
    have hcardW : SmulW.card + SaddW.card ≤ 2 * R.card := by
      let imgMul : Finset (Wire n g × Fin 2) := SmulW.image fun h ↦ (.gate h, 0)
      let imgAdd : Finset (Wire n g × Fin 2) := SaddW.image fun e ↦ (.gate e.1, e.2)
      have hdisj : Disjoint imgMul imgAdd := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨h, hh, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨e, he, heq⟩
        have he1 : e.1 = h := Wire.gate.inj (Prod.mk.inj heq).1
        rcases (mem_mulFrontier p mw h).mp (Finset.mem_filter.mp hh).1 with ⟨_, _, hl1, _, _⟩
        rcases (mem_addFrontier p mw e).mp (Finset.mem_filter.mp he).1 with ⟨_, _, hl2, _, _⟩
        rw [he1, hl1] at hl2; cases hl2
      have hsub : imgMul ∪ imgAdd ⊆ R ×ˢ (Finset.univ : Finset (Fin 2)) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨h, hh, rfl⟩
          have hrhw : HasRightPath p wL (.gate h) := of_decide_eq_true (Finset.mem_filter.mp hh).2
          exact Finset.mem_product.mpr ⟨mem_reachableWires_of_hasRightPath p hLR.1 hrhw,
            Finset.mem_univ _⟩
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          have hrhw : HasRightPath p wL (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp he).2
          exact Finset.mem_product.mpr ⟨mem_reachableWires_of_hasRightPath p hLR.1 hrhw,
            Finset.mem_univ _⟩
      have h1 : imgMul.card = SmulW.card :=
        Finset.card_image_of_injective _ fun _ _ h ↦ Wire.gate.inj (Prod.mk.inj h).1
      have h2 : imgAdd.card = SaddW.card :=
        Finset.card_image_of_injective _ fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦
          Prod.ext (Wire.gate.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hu := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, h1, h2, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] at hu
      omega
    have hmwUpper : ∀ v, v < mw → 2 * v ≤ t := by
      intro v hv
      dsimp only [mw] at hv
      split_ifs at hv <;> omega
    have hremUpper : 2 * (tw - mw) ≤ t := by
      dsimp only [mw]
      split_ifs with hb2
      · omega
      · omega
    let mkAddW : Fin g × Fin 2 → SummandPlan K n g' := fun e ↦
      match lineGate (p.lines e.1) with
      | .add a₀ a₁ =>
        .le4 1 4 (by omega) ![wireOf (.quot u (.gate k)), wireOf (.quot wR v),
          wireOf (.quot wL (.gate e.1)), wireOf (.gate (if e.2 = 0 then a₀ else a₁))]
      | _ => .le4 0 0 (by omega) Fin.elim0
    let mkMulW : Fin g → SummandPlan K n g' := fun h ↦
      match lineGate (p.lines h) with
      | .mul hL hR =>
        let ws5 : Fin 5 → Wire n g' := ![wireOf (.quot u (.gate k)), wireOf (.quot wR v),
          wireOf (.quot wL (.gate h)), wireOf (.gate hL), wireOf (.gate hR)]
        if hu10 : u₁ = 0 then
          .le4 ((gateQuotient p u (.gate k)).coeff 0) 4 (by omega)
            ![wireOf (.quot wR v), wireOf (.quot wL (.gate h)), wireOf (.gate hL),
              wireOf (.gate hR)]
        else if hu20 : u₂ = 0 then
          .le4 ((gateQuotient p wR v).coeff 0) 4 (by omega)
            ![wireOf (.quot u (.gate k)), wireOf (.quot wL (.gate h)), wireOf (.gate hL),
              wireOf (.gate hR)]
        else if hB2 : isB2 then
          if hbal5 : ∀ j : Fin 5, 2 * varWeight (spVarVec prog' (ws5 j)) ≤
              ∑ j' : Fin 5, varWeight (spVarVec prog' (ws5 j')) then
            .fiveB1 ws5
          else if u₁ ≤ u₂ then
            .fiveB2 (wireOf (.quot wR v)) ![wireOf (.quot u (.gate k)),
              wireOf (.quot wL (.gate h)), wireOf (.gate hL), wireOf (.gate hR)]
          else
            .fiveB2 (wireOf (.quot u (.gate k))) ![wireOf (.quot wR v),
              wireOf (.quot wL (.gate h)), wireOf (.gate hL), wireOf (.gate hR)]
        else
          .fiveB1 ws5
      | _ => .le4 0 0 (by omega) Fin.elim0
    let plans := SmulW.toList.map mkMulW ++ SaddW.toList.map mkAddW
    refine ⟨plans, ?_, ?_, ?_⟩
    · -- Polynomial identity
      have hdecomp : gatePoly p wL =
          (∑ h ∈ SmulW, mulFrontierTerm p wL h) + (∑ e ∈ SaddW, addFrontierTerm p wL e) :=
        gatePoly_frontier_decomp_rightPath p hmw2 hmwLe
      rw [mulFrontierRelTerm_of_lineGate p u v hl]
      rw [hdecomp, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul, finset_sum_eq_toList_map_sum SmulW, finset_sum_eq_toList_map_sum SaddW]
      simp only [plans, List.map_append, List.sum_append, List.map_map]
      congr 1
      · congr 1
        refine List.map_congr_left fun h hh ↦ ?_
        have hhf := Finset.mem_toList.mp hh
        have hrhw : HasRightPath p wL (.gate h) := of_decide_eq_true (Finset.mem_filter.mp hhf).2
        rcases (mem_mulFrontier p mw h).mp (Finset.mem_filter.mp hhf).1 with
          ⟨hL, hR, hlh, hwh, hhRlt⟩
        have hhR : Wire.gate h ∈ R := mem_reachableWires_of_hasRightPath p hLR.1 hrhw
        have hhLR := lineGate_mul_mem_reachableWires p hhR hlh
        have hobsW := varWeight_mono (snippedVarVec_add_arithVarVec_le p hrhw)
        rw [varWeight_add] at hobsW
        have hrhh := (isRightHeavy_iff p).mp hrh h hL hR hlh
        have hrem1 : 2 * varWeight (snippedVarVec p wL (.gate h)) ≤ t :=
          le_trans (Nat.mul_le_mul_left 2 (by omega)) hremUpper
        have hrL2 : 2 * varWeight (arithVarVec p hL) ≤ t := hmwUpper _ (by omega)
        have hrR2 : 2 * varWeight (arithVarVec p hR) ≤ t := hmwUpper _ hhRlt
        have rW1 := hready (.quot wL (.gate h)) ⟨hLR.1, hhR⟩
          (by rw [BalTarget.weight_quot]; omega)
        have rWL := hready (.gate hL) hhLR.1 (by rw [BalTarget.weight_gate]; omega)
        have rWR := hready (.gate hR) hhLR.2 (by rw [BalTarget.weight_gate]; omega)
        rw [mulFrontierTerm_of_lineGate p wL hlh]
        simp only [Function.comp_apply, mkMulW, hlh]
        by_cases hu10 : u₁ = 0
        · simp only [hu10, ↓reduceDIte]
          have hC1 : gateQuotient p u (.gate k) = C ((gateQuotient p u (.gate k)).coeff 0) :=
            eq_C_of_varWeight_zero (degreeOf_gateQuotient_le p u (.gate k)) hu10
          simp only [SummandPlan.poly_le4, Fin.prod_univ_four]
          change C ((gateQuotient p u (.gate k)).coeff 0) * (spPoly prog' (wireOf (.quot wR v)) *
            spPoly prog' (wireOf (.quot wL (.gate h))) * spPoly prog' (wireOf (.gate hL)) *
            spPoly prog' (wireOf (.gate hR))) = _
          rw [← hC1, rQ2.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
            BalTarget.poly_gate, BalTarget.poly_gate]; ring
        · simp only [hu10, ↓reduceDIte]
          by_cases hu20 : u₂ = 0
          · simp only [hu20, ↓reduceDIte]
            have hC2 : gateQuotient p wR v = C ((gateQuotient p wR v).coeff 0) :=
              eq_C_of_varWeight_zero (degreeOf_gateQuotient_le p wR v) hu20
            simp only [SummandPlan.poly_le4, Fin.prod_univ_four]
            change C ((gateQuotient p wR v).coeff 0) * (spPoly prog' (wireOf (.quot u (.gate k))) *
              spPoly prog' (wireOf (.quot wL (.gate h))) * spPoly prog' (wireOf (.gate hL)) *
              spPoly prog' (wireOf (.gate hR))) = _
            rw [← hC2, rQ1.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
              BalTarget.poly_gate, BalTarget.poly_gate]; ring
          · simp only [hu20, ↓reduceDIte]
            split_ifs
            · simp only [SummandPlan.poly_fiveB1, Fin.prod_univ_five]
              change spPoly prog' (wireOf (.quot u (.gate k))) *
                spPoly prog' (wireOf (.quot wR v)) * spPoly prog' (wireOf (.quot wL (.gate h))) *
                spPoly prog' (wireOf (.gate hL)) * spPoly prog' (wireOf (.gate hR)) = _
              rw [rQ1.1, rQ2.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
                BalTarget.poly_quot, BalTarget.poly_gate, BalTarget.poly_gate]; ring
            · simp only [SummandPlan.poly_fiveB2, Fin.prod_univ_four]
              change spPoly prog' (wireOf (.quot wR v)) *
                (spPoly prog' (wireOf (.quot u (.gate k))) *
                spPoly prog' (wireOf (.quot wL (.gate h))) * spPoly prog' (wireOf (.gate hL)) *
                spPoly prog' (wireOf (.gate hR))) = _
              rw [rQ1.1, rQ2.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
                BalTarget.poly_quot, BalTarget.poly_gate, BalTarget.poly_gate]; ring
            · simp only [SummandPlan.poly_fiveB2, Fin.prod_univ_four]
              change spPoly prog' (wireOf (.quot u (.gate k))) *
                (spPoly prog' (wireOf (.quot wR v)) *
                spPoly prog' (wireOf (.quot wL (.gate h))) * spPoly prog' (wireOf (.gate hL)) *
                spPoly prog' (wireOf (.gate hR))) = _
              rw [rQ1.1, rQ2.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
                BalTarget.poly_quot, BalTarget.poly_gate, BalTarget.poly_gate]; ring
            · simp only [SummandPlan.poly_fiveB1, Fin.prod_univ_five]
              change spPoly prog' (wireOf (.quot u (.gate k))) *
                spPoly prog' (wireOf (.quot wR v)) * spPoly prog' (wireOf (.quot wL (.gate h))) *
                spPoly prog' (wireOf (.gate hL)) * spPoly prog' (wireOf (.gate hR)) = _
              rw [rQ1.1, rQ2.1, rW1.1, rWL.1, rWR.1, BalTarget.poly_quot, BalTarget.poly_quot,
                BalTarget.poly_quot, BalTarget.poly_gate, BalTarget.poly_gate]; ring
      · congr 1
        refine List.map_congr_left fun e he ↦ ?_
        have hef := Finset.mem_toList.mp he
        have hrhw : HasRightPath p wL (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
        rcases (mem_addFrontier p mw e).mp (Finset.mem_filter.mp hef).1 with
          ⟨a₀, a₁, hle, hwe, hajlt⟩
        have heR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p hLR.1 hrhw
        have haR := lineGate_add_mem_reachableWires p heR hle
        have hobsW := varWeight_mono (snippedVarVec_add_arithVarVec_le p hrhw)
        rw [varWeight_add] at hobsW
        let aj := if e.2 = 0 then a₀ else a₁
        have hajlt' : varWeight (arithVarVec p aj) < mw := hajlt
        have hajR : aj ∈ R := by dsimp [aj]; split_ifs <;> [exact haR.1; exact haR.2]
        have hrem1 : 2 * varWeight (snippedVarVec p wL (.gate e.1)) ≤ t :=
          le_trans (Nat.mul_le_mul_left 2 (by omega)) hremUpper
        have haj2 : 2 * varWeight (arithVarVec p aj) ≤ t := hmwUpper _ hajlt
        have rW1 := hready (.quot wL (.gate e.1)) ⟨hLR.1, heR⟩
          (by rw [BalTarget.weight_quot]; omega)
        have rWJ := hready (.gate aj) hajR (by rw [BalTarget.weight_gate]; omega)
        rw [addFrontierTerm_of_lineGate p wL hle]
        simp only [Function.comp_apply, mkAddW, hle, SummandPlan.poly_le4, map_one,
          one_mul, Fin.prod_univ_four]
        change spPoly prog' (wireOf (.quot u (.gate k))) * spPoly prog' (wireOf (.quot wR v)) *
          spPoly prog' (wireOf (.quot wL (.gate e.1))) * spPoly prog' (wireOf (.gate aj)) = _
        rw [rQ1.1, rQ2.1, rW1.1, rWJ.1, BalTarget.poly_quot, BalTarget.poly_quot,
          BalTarget.poly_quot, BalTarget.poly_gate]; ring
    · -- Validity of every plan
      intro pl hpl
      rcases List.mem_append.mp hpl with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨h, hh, rfl⟩
        have hhf := Finset.mem_toList.mp hh
        have hrhw : HasRightPath p wL (.gate h) := of_decide_eq_true (Finset.mem_filter.mp hhf).2
        rcases (mem_mulFrontier p mw h).mp (Finset.mem_filter.mp hhf).1 with
          ⟨hL, hR, hlh, hwh, hhRlt⟩
        have hhR : Wire.gate h ∈ R := mem_reachableWires_of_hasRightPath p hLR.1 hrhw
        have hhLR := lineGate_mul_mem_reachableWires p hhR hlh
        have hobsWVec := snippedVarVec_add_arithVarVec_le p hrhw
        have hobsW := varWeight_mono hobsWVec
        rw [varWeight_add] at hobsW
        have hrhh := (isRightHeavy_iff p).mp hrh h hL hR hlh
        have hrem1 : 2 * varWeight (snippedVarVec p wL (.gate h)) ≤ t :=
          le_trans (Nat.mul_le_mul_left 2 (by omega)) hremUpper
        have hrL2 : 2 * varWeight (arithVarVec p hL) ≤ t := hmwUpper _ (by omega)
        have hrR2 : 2 * varWeight (arithVarVec p hR) ≤ t := hmwUpper _ hhRlt
        have rW1 := hready (.quot wL (.gate h)) ⟨hLR.1, hhR⟩
          (by rw [BalTarget.weight_quot]; omega)
        have rWL := hready (.gate hL) hhLR.1 (by rw [BalTarget.weight_gate]; omega)
        have rWR := hready (.gate hR) hhLR.2 (by rw [BalTarget.weight_gate]; omega)
        have hsum5Vec : ∀ i, snippedVarVec p u (.gate k) i + snippedVarVec p wR v i +
            snippedVarVec p wL (.gate h) i + arithVarVec p hL i + arithVarVec p hR i ≤
            snippedVarVec p u v i := fun i ↦ by
          have h1 := hsum3Vec i
          have h2 := hobsWVec i
          have h3 := congrFun (arithVarVec_mul p hlh) i
          simp only [Pi.add_apply] at h1 h2 h3
          omega
        simp only [mkMulW, hlh]
        by_cases hu10 : u₁ = 0
        · simp only [hu10, ↓reduceDIte]
          rw [SummandPlan.valid_le4_iff]
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · dsimp only; rw [Fin.sum_univ_four]
            change spVarVec prog' (wireOf (.quot wR v)) i +
              spVarVec prog' (wireOf (.quot wL (.gate h))) i +
              spVarVec prog' (wireOf (.gate hL)) i + spVarVec prog' (wireOf (.gate hR)) i ≤ _
            rw [rQ2.2, rW1.2, rWL.2, rWR.2, BalTarget.varVec_quot, BalTarget.varVec_quot,
              BalTarget.varVec_gate, BalTarget.varVec_gate]
            have := hsum5Vec i; omega
          · fin_cases j
            · change 2 * varWeight (spVarVec prog' (wireOf (.quot wR v))) ≤ t
              rw [rQ2.2, BalTarget.varVec_quot]; omega
            · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) ≤ t
              rw [rW1.2, BalTarget.varVec_quot]; omega
            · change 2 * varWeight (spVarVec prog' (wireOf (.gate hL))) ≤ t
              rw [rWL.2, BalTarget.varVec_gate]; omega
            · change 2 * varWeight (spVarVec prog' (wireOf (.gate hR))) ≤ t
              rw [rWR.2, BalTarget.varVec_gate]; omega
        · simp only [hu10, ↓reduceDIte]
          by_cases hu20 : u₂ = 0
          · simp only [hu20, ↓reduceDIte]
            rw [SummandPlan.valid_le4_iff]
            refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
            · dsimp only; rw [Fin.sum_univ_four]
              change spVarVec prog' (wireOf (.quot u (.gate k))) i +
                spVarVec prog' (wireOf (.quot wL (.gate h))) i +
                spVarVec prog' (wireOf (.gate hL)) i + spVarVec prog' (wireOf (.gate hR)) i ≤ _
              rw [rQ1.2, rW1.2, rWL.2, rWR.2, BalTarget.varVec_quot, BalTarget.varVec_quot,
                BalTarget.varVec_gate, BalTarget.varVec_gate]
              have := hsum5Vec i; omega
            · fin_cases j
              · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ t
                rw [rQ1.2, BalTarget.varVec_quot]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) ≤ t
                rw [rW1.2, BalTarget.varVec_quot]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.gate hL))) ≤ t
                rw [rWL.2, BalTarget.varVec_gate]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.gate hR))) ≤ t
                rw [rWR.2, BalTarget.varVec_gate]; omega
          · simp only [hu20, ↓reduceDIte]
            let ws5 : Fin 5 → Wire n g' := ![wireOf (.quot u (.gate k)), wireOf (.quot wR v),
              wireOf (.quot wL (.gate h)), wireOf (.gate hL), wireOf (.gate hR)]
            have hw5Vec : (fun i ↦ ∑ j : Fin 5, spVarVec prog' (ws5 j) i) ≤
                snippedVarVec p u v := by
              intro i
              dsimp only; rw [Fin.sum_univ_five]
              change spVarVec prog' (wireOf (.quot u (.gate k))) i +
                spVarVec prog' (wireOf (.quot wR v)) i +
                spVarVec prog' (wireOf (.quot wL (.gate h))) i +
                spVarVec prog' (wireOf (.gate hL)) i + spVarVec prog' (wireOf (.gate hR)) i ≤ _
              rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2]
              exact hsum5Vec i
            have hw5Half : ∀ j : Fin 5, 2 * varWeight (spVarVec prog' (ws5 j)) ≤ t := fun j ↦ by
              fin_cases j
              · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ t
                rw [rQ1.2, BalTarget.varVec_quot]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.quot wR v))) ≤ t
                rw [rQ2.2, BalTarget.varVec_quot]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) ≤ t
                rw [rW1.2, BalTarget.varVec_quot]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.gate hL))) ≤ t
                rw [rWL.2, BalTarget.varVec_gate]; omega
              · change 2 * varWeight (spVarVec prog' (wireOf (.gate hR))) ≤ t
                rw [rWR.2, BalTarget.varVec_gate]; omega
            have hmulWt : varWeight (arithVarVec p (.gate h)) =
                varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) := by
              rw [arithVarVec_mul p hlh, varWeight_add]
            by_cases hB2 : isB2
            · simp only [hB2, ↓reduceDIte]
              have hmwEq : mw = U / 2 + 1 := by simp only [mw, hB2, ↓reduceIte]
              have hv1Le : varWeight (snippedVarVec p wL (.gate h)) ≤ tw - (U / 2 + 1) := by omega
              have hv3Le : varWeight (arithVarVec p hR) ≤ U / 2 := by omega
              have hv23Ge : U / 2 + 1 ≤ varWeight (arithVarVec p hL) +
                  varWeight (arithVarVec p hR) := by omega
              have h5eq : ∀ j : Fin 5, varWeight (spVarVec prog' (ws5 j)) =
                  ![u₁, u₂, varWeight (snippedVarVec p wL (.gate h)),
                    varWeight (arithVarVec p hL), varWeight (arithVarVec p hR)] j := fun j ↦ by
                fin_cases j
                · change varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) = u₁
                  rw [rQ1.2]; rfl
                · change varWeight (spVarVec prog' (wireOf (.quot wR v))) = u₂
                  rw [rQ2.2]; rfl
                · change varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) = _
                  rw [rW1.2]; rfl
                · change varWeight (spVarVec prog' (wireOf (.gate hL))) = _
                  rw [rWL.2]; rfl
                · change varWeight (spVarVec prog' (wireOf (.gate hR))) = _
                  rw [rWR.2]; rfl
              have hsum5Eq : ∑ j' : Fin 5, varWeight (spVarVec prog' (ws5 j')) =
                  u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                    varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) := by
                rw [Fin.sum_univ_five, h5eq 0, h5eq 1, h5eq 2, h5eq 3, h5eq 4]
                simp [add_assoc]
              split_ifs with hbal5 hu12
              · exact ⟨hw5Vec, hw5Half, Or.inl hbal5⟩
              · have hUeq : U = u₂ := max_eq_right hu12
                have huMeq : uMin = u₁ := min_eq_left hu12
                have hunb : ¬ (2 * u₂ ≤ u₂ + u₁ + varWeight (snippedVarVec p wL (.gate h)) +
                    varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * u₁ ≤ u₂ + u₁ + varWeight (snippedVarVec p wL (.gate h)) +
                    varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (snippedVarVec p wL (.gate h)) ≤
                      u₂ + u₁ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (arithVarVec p hL) ≤
                      u₂ + u₁ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (arithVarVec p hR) ≤
                      u₂ + u₁ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR)) := by
                  intro hall
                  apply hbal5
                  intro j
                  change 2 * varWeight (spVarVec prog' (ws5 j)) ≤
                    ∑ j' : Fin 5, varWeight (spVarVec prog' (ws5 j'))
                  rw [hsum5Eq, h5eq j]
                  fin_cases j <;> simp <;> omega
                have hb := bounds_B2 u₁ u₂ (varWeight (snippedVarVec p wL (.gate h)))
                  (varWeight (arithVarVec p hL)) (varWeight (arithVarVec p hR)) t tw
                  (by omega) hu12 (by omega) htwGt (by omega)
                  (hUeq ▸ hv1Le) hrhh (hUeq ▸ hv3Le) (hUeq ▸ hv23Ge) hunb
                rw [SummandPlan.valid_fiveB2_iff]
                refine ⟨fun i ↦ ?_, ?_, ?_, fun j ↦ ?_, ?_⟩
                · dsimp only; rw [Fin.sum_univ_four]
                  change spVarVec prog' (wireOf (.quot wR v)) i +
                    (spVarVec prog' (wireOf (.quot u (.gate k))) i +
                    spVarVec prog' (wireOf (.quot wL (.gate h))) i +
                    spVarVec prog' (wireOf (.gate hL)) i +
                    spVarVec prog' (wireOf (.gate hR)) i) ≤ _
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2, BalTarget.varVec_quot,
                    BalTarget.varVec_quot, BalTarget.varVec_quot, BalTarget.varVec_gate,
                    BalTarget.varVec_gate]
                  have := hsum5Vec i; omega
                · rw [rQ2.2, BalTarget.varVec_quot]; exact hu₂h
                · rw [Fin.sum_univ_four]
                  change varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) +
                    varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) +
                    varWeight (spVarVec prog' (wireOf (.gate hL))) +
                    varWeight (spVarVec prog' (wireOf (.gate hR))) <
                    varWeight (spVarVec prog' (wireOf (.quot wR v)))
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2]; exact hb.1
                · rw [rQ2.2]
                  fin_cases j
                  · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ u₂
                    rw [rQ1.2]; exact hb.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) ≤ u₂
                    rw [rW1.2]; exact hb.2.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.gate hL))) ≤ u₂
                    rw [rWL.2]; exact hb.2.2.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.gate hR))) ≤ u₂
                    rw [rWR.2]; exact hb.2.2.2.2.1
                · rw [Fin.sum_univ_four]
                  change 2 * (varWeight (spVarVec prog' (wireOf (.quot wR v))) -
                    (varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) +
                    varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) +
                    varWeight (spVarVec prog' (wireOf (.gate hL))) +
                    varWeight (spVarVec prog' (wireOf (.gate hR))))) ≤
                    varWeight (spVarVec prog' (wireOf (.quot wR v)))
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2]; exact hb.2.2.2.2.2
              · have hu21 : u₂ ≤ u₁ := by omega
                have hUeq : U = u₁ := max_eq_left hu21
                have huMeq : uMin = u₂ := min_eq_right hu21
                have hunb : ¬ (2 * u₁ ≤ u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                    varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * u₂ ≤ u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                    varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (snippedVarVec p wL (.gate h)) ≤
                      u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (arithVarVec p hL) ≤
                      u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR) ∧
                    2 * varWeight (arithVarVec p hR) ≤
                      u₁ + u₂ + varWeight (snippedVarVec p wL (.gate h)) +
                      varWeight (arithVarVec p hL) + varWeight (arithVarVec p hR)) := by
                  intro hall
                  apply hbal5
                  intro j
                  change 2 * varWeight (spVarVec prog' (ws5 j)) ≤
                    ∑ j' : Fin 5, varWeight (spVarVec prog' (ws5 j'))
                  rw [hsum5Eq, h5eq j]
                  fin_cases j <;> simp <;> omega
                have hb := bounds_B2 u₂ u₁ (varWeight (snippedVarVec p wL (.gate h)))
                  (varWeight (arithVarVec p hL)) (varWeight (arithVarVec p hR)) t tw
                  (by omega) hu21 (by omega) htwGt (by omega)
                  (hUeq ▸ hv1Le) hrhh (hUeq ▸ hv3Le) (hUeq ▸ hv23Ge) hunb
                rw [SummandPlan.valid_fiveB2_iff]
                refine ⟨fun i ↦ ?_, ?_, ?_, fun j ↦ ?_, ?_⟩
                · dsimp only; rw [Fin.sum_univ_four]
                  change spVarVec prog' (wireOf (.quot u (.gate k))) i +
                    (spVarVec prog' (wireOf (.quot wR v)) i +
                    spVarVec prog' (wireOf (.quot wL (.gate h))) i +
                    spVarVec prog' (wireOf (.gate hL)) i +
                    spVarVec prog' (wireOf (.gate hR)) i) ≤ _
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2, BalTarget.varVec_quot,
                    BalTarget.varVec_quot, BalTarget.varVec_quot, BalTarget.varVec_gate,
                    BalTarget.varVec_gate]
                  have := hsum5Vec i; omega
                · rw [rQ1.2, BalTarget.varVec_quot]; exact hu₁h
                · rw [Fin.sum_univ_four]
                  change varWeight (spVarVec prog' (wireOf (.quot wR v))) +
                    varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) +
                    varWeight (spVarVec prog' (wireOf (.gate hL))) +
                    varWeight (spVarVec prog' (wireOf (.gate hR))) <
                    varWeight (spVarVec prog' (wireOf (.quot u (.gate k))))
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2]; exact hb.1
                · rw [rQ1.2]
                  fin_cases j
                  · change 2 * varWeight (spVarVec prog' (wireOf (.quot wR v))) ≤ u₁
                    rw [rQ2.2]; exact hb.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) ≤ u₁
                    rw [rW1.2]; exact hb.2.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.gate hL))) ≤ u₁
                    rw [rWL.2]; exact hb.2.2.2.1
                  · change 2 * varWeight (spVarVec prog' (wireOf (.gate hR))) ≤ u₁
                    rw [rWR.2]; exact hb.2.2.2.2.1
                · rw [Fin.sum_univ_four]
                  change 2 * (varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) -
                    (varWeight (spVarVec prog' (wireOf (.quot wR v))) +
                    varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) +
                    varWeight (spVarVec prog' (wireOf (.gate hL))) +
                    varWeight (spVarVec prog' (wireOf (.gate hR))))) ≤
                    varWeight (spVarVec prog' (wireOf (.quot u (.gate k))))
                  rw [rQ1.2, rQ2.2, rW1.2, rWL.2, rWR.2]; exact hb.2.2.2.2.2
            · -- Subcase B1: 2 * U + 1 ≤ tw
              simp only [hB2, ↓reduceDIte]
              have hmwEq : mw = tw / 2 + 1 := by simp only [mw, hB2, ↓reduceIte]
              have htwB1 : 2 * max u₁ u₂ + 1 ≤ tw := by
                have huMin1 : 1 ≤ uMin := by omega
                dsimp only [isB2] at hB2
                omega
              let w5 : Fin 5 → ℕ := fun j ↦ varWeight (spVarVec prog' (ws5 j))
              have hw50 : w5 0 = u₁ := by
                change varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) = u₁
                rw [rQ1.2]; rfl
              have hw51 : w5 1 = u₂ := by
                change varWeight (spVarVec prog' (wireOf (.quot wR v))) = u₂
                rw [rQ2.2]; rfl
              have hw52 : w5 2 = varWeight (snippedVarVec p wL (.gate h)) := by
                change varWeight (spVarVec prog' (wireOf (.quot wL (.gate h)))) = _
                rw [rW1.2]; rfl
              have hw53 : w5 3 = varWeight (arithVarVec p hL) := by
                change varWeight (spVarVec prog' (wireOf (.gate hL))) = _
                rw [rWL.2]; rfl
              have hw54 : w5 4 = varWeight (arithVarVec p hR) := by
                change varWeight (spVarVec prog' (wireOf (.gate hR))) = _
                rw [rWR.2]; rfl
              have hb1 := exists_pair_B1 w5 t tw
                (by rw [hw50, hw51]; exact hsum3Wt) (by rw [hw50, hw51]; exact htwB1)
                (by rw [hw52]; omega) (by rw [hw53, hw54]; exact hrhh)
                (by rw [hw54]; omega) (by rw [hw53, hw54]; omega)
              exact ⟨hw5Vec, hw5Half, hb1⟩
      · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        have hef := Finset.mem_toList.mp he
        have hrhw : HasRightPath p wL (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
        rcases (mem_addFrontier p mw e).mp (Finset.mem_filter.mp hef).1 with
          ⟨a₀, a₁, hle, hwe, hajlt⟩
        have heR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p hLR.1 hrhw
        have haR := lineGate_add_mem_reachableWires p heR hle
        have hobsWVec := snippedVarVec_add_arithVarVec_le p hrhw
        have hobsW := varWeight_mono hobsWVec
        rw [varWeight_add] at hobsW
        let aj := if e.2 = 0 then a₀ else a₁
        have hajlt' : varWeight (arithVarVec p aj) < mw := hajlt
        have hajR : aj ∈ R := by dsimp [aj]; split_ifs <;> [exact haR.1; exact haR.2]
        have hrem1 : 2 * varWeight (snippedVarVec p wL (.gate e.1)) ≤ t :=
          le_trans (Nat.mul_le_mul_left 2 (by omega)) hremUpper
        have haj2 : 2 * varWeight (arithVarVec p aj) ≤ t := hmwUpper _ hajlt
        have rW1 := hready (.quot wL (.gate e.1)) ⟨hLR.1, heR⟩
          (by rw [BalTarget.weight_quot]; omega)
        have rWJ := hready (.gate aj) hajR (by rw [BalTarget.weight_gate]; omega)
        simp only [mkAddW, hle]
        rw [SummandPlan.valid_le4_iff]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · dsimp only; rw [Fin.sum_univ_four]
          change spVarVec prog' (wireOf (.quot u (.gate k))) i +
            spVarVec prog' (wireOf (.quot wR v)) i +
            spVarVec prog' (wireOf (.quot wL (.gate e.1))) i +
            spVarVec prog' (wireOf (.gate aj)) i ≤ _
          rw [rQ1.2, rQ2.2, rW1.2, rWJ.2, BalTarget.varVec_quot, BalTarget.varVec_quot,
            BalTarget.varVec_quot, BalTarget.varVec_gate]
          have h1 := hsum3Vec i
          have h2 := hobsWVec i
          have haddV := congrFun (arithVarVec_add p hle) i
          have hleA : arithVarVec p aj i ≤ arithVarVec p (.gate e.1) i := by
            rw [haddV]; dsimp [aj]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
          simp only [Pi.add_apply] at h1 h2
          omega
        · fin_cases j
          · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate k)))) ≤ t
            rw [rQ1.2, BalTarget.varVec_quot]; omega
          · change 2 * varWeight (spVarVec prog' (wireOf (.quot wR v))) ≤ t
            rw [rQ2.2, BalTarget.varVec_quot]; omega
          · change 2 * varWeight (spVarVec prog' (wireOf (.quot wL (.gate e.1)))) ≤ t
            rw [rW1.2, BalTarget.varVec_quot]; omega
          · change 2 * varWeight (spVarVec prog' (wireOf (.gate aj))) ≤ t
            rw [rWJ.2, BalTarget.varVec_gate]; omega
    · simp only [plans, List.length_append, List.length_map, Finset.length_toList]
      exact hcardW

/-- Helper: build the full list of valid `SummandPlan`s for `[u : v]` when `2 ≤ |Var(u : v)|`. -/
private noncomputable def makeQuotPlans {K : Type*} [CommSemiring K] {n g g' : ℕ}
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (out : Wire n g)
    (u v : Wire n g) (huR : u ∈ reachableWires p out) (hvR : v ∈ reachableWires p out)
    (ht : 2 ≤ varWeight (snippedVarVec p u v))
    (prog' : Program (sigmaPiSignature K) n g')
    (wireOf : BalTarget n g → Wire n g')
    (hready : ∀ τ : BalTarget n g, τ.InR (reachableWires p out) →
      τ.weight p < varWeight (snippedVarVec p u v) →
      spPoly prog' (wireOf τ) = τ.poly p ∧ spVarVec prog' (wireOf τ) = τ.varVec p) :
    { plans : List (SummandPlan K n g') //
      (plans.map (SummandPlan.poly prog')).sum = gateQuotient p u v ∧
      (∀ pl ∈ plans, pl.Valid prog' (snippedVarVec p u v)) ∧
      plans.length ≤ 2 * (reachableWires p out).card ^ 2 + 2 * (reachableWires p out).card } := by
  classical
  let R := reachableWires p out
  let t := varWeight (snippedVarVec p u v)
  let m := t / 2 + 1
  let Smul := (mulFrontierRel p m v).filter fun k ↦
    @decide (HasRightPath p u (.gate k)) (Classical.propDecidable _)
  let Sadd := (addFrontierRel p m v).filter fun e ↦
    @decide (HasRightPath p u (.gate e.1)) (Classical.propDecidable _)
  have hSmulCard : Smul.card ≤ R.card := by
    have hsub : Smul.image (Wire.gate : Fin g → Wire n g) ⊆ R := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
      exact mem_reachableWires_of_hasRightPath p huR (of_decide_eq_true (Finset.mem_filter.mp hk).2)
    have hinj : Function.Injective (Wire.gate : Fin g → Wire n g) := fun _ _ h ↦ Wire.gate.inj h
    calc Smul.card = (Smul.image Wire.gate).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ R.card := Finset.card_le_card hsub
  have hSaddCard : Sadd.card ≤ 2 * R.card := by
    let imgAdd : Finset (Wire n g × Fin 2) := Sadd.image fun e ↦ (.gate e.1, e.2)
    have hsub : imgAdd ⊆ R ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact Finset.mem_product.mpr ⟨mem_reachableWires_of_hasRightPath p huR
        (of_decide_eq_true (Finset.mem_filter.mp he).2), Finset.mem_univ _⟩
    have hcard : imgAdd.card = Sadd.card :=
      Finset.card_image_of_injective _ fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦
        Prod.ext (Wire.gate.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    omega
  let mulChunk : Fin g → List (SummandPlan K n g') := fun k ↦
    if hk : k ∈ Smul then
      (makeQuotMulGatePlans p hrh out u v huR hvR ht k (Finset.mem_filter.mp hk).1
        (of_decide_eq_true (Finset.mem_filter.mp hk).2) prog' wireOf hready).1
    else []
  let mkAdd : Fin g × Fin 2 → SummandPlan K n g' := fun e ↦
    match lineGate (p.lines e.1) with
    | .add w₀ w₁ =>
      .le4 1 2 (by omega) ![wireOf (.quot u (.gate e.1)),
        wireOf (.quot (if e.2 = 0 then w₀ else w₁) v)]
    | _ => .le4 0 0 (by omega) Fin.elim0
  let plans := Smul.toList.flatMap mulChunk ++ Sadd.toList.map mkAdd
  refine ⟨plans, ?_, ?_, ?_⟩
  · rw [gateQuotient_frontier_decomp_rightPath p (m := m) (by omega) (by omega)]
    rw [finset_sum_eq_toList_map_sum Smul, finset_sum_eq_toList_map_sum Sadd]
    simp only [plans, List.map_append, List.sum_append, List.map_flatMap, List.map_map]
    rw [list_sum_flatMap]
    congr 1
    · congr 1
      refine List.map_congr_left fun k hk ↦ ?_
      have hkf := Finset.mem_toList.mp hk
      simp only [mulChunk, hkf, ↓reduceDIte]
      exact (makeQuotMulGatePlans p hrh out u v huR hvR ht k (Finset.mem_filter.mp hkf).1
        (of_decide_eq_true (Finset.mem_filter.mp hkf).2) prog' wireOf hready).2.1
    · congr 1
      refine List.map_congr_left fun e he ↦ ?_
      have hef := Finset.mem_toList.mp he
      have hr : HasRightPath p u (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
      rcases (mem_addFrontierRel p m v e).mp (Finset.mem_filter.mp hef).1 with
        ⟨w₀, w₁, hl, hwk, hwjlt⟩
      have hkR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have h01R := lineGate_add_mem_reachableWires p hkR hl
      have hrkv : HasRightPath p (.gate e.1) v :=
        hasRightPath_of_varWeight_snippedVarVec_pos p (by omega)
      have hobs := varWeight_mono (snippedVarVec_add_snippedVarVec_le p hr hrkv)
      rw [varWeight_add] at hobs
      let wj := if e.2 = 0 then w₀ else w₁
      have hwjlt' : varWeight (snippedVarVec p wj v) < m := hwjlt
      have hwjR : wj ∈ R := by dsimp [wj]; split_ifs <;> [exact h01R.1; exact h01R.2]
      have rQ1 := hready (.quot u (.gate e.1)) ⟨huR, hkR⟩
        (by rw [BalTarget.weight_quot]; omega)
      have rQ2 := hready (.quot wj v) ⟨hwjR, hvR⟩
        (by rw [BalTarget.weight_quot]; omega)
      rw [addFrontierRelTerm_of_lineGate p u v hl]
      simp only [Function.comp_apply, mkAdd, hl, SummandPlan.poly_le4, map_one,
        one_mul, Fin.prod_univ_two]
      change spPoly prog' (wireOf (.quot u (.gate e.1))) * spPoly prog' (wireOf (.quot wj v)) = _
      rw [rQ1.1, rQ2.1]; rfl
  · intro pl hpl
    rcases List.mem_append.mp hpl with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨k, hk, hmem⟩
      have hkf := Finset.mem_toList.mp hk
      simp only [mulChunk, hkf, ↓reduceDIte] at hmem
      exact (makeQuotMulGatePlans p hrh out u v huR hvR ht k (Finset.mem_filter.mp hkf).1
        (of_decide_eq_true (Finset.mem_filter.mp hkf).2) prog' wireOf hready).2.2.1 pl hmem
    · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
      have hef := Finset.mem_toList.mp he
      have hr : HasRightPath p u (.gate e.1) := of_decide_eq_true (Finset.mem_filter.mp hef).2
      rcases (mem_addFrontierRel p m v e).mp (Finset.mem_filter.mp hef).1 with
        ⟨w₀, w₁, hl, hwk, hwjlt⟩
      have hkR : Wire.gate e.1 ∈ R := mem_reachableWires_of_hasRightPath p huR hr
      have h01R := lineGate_add_mem_reachableWires p hkR hl
      have hrkv : HasRightPath p (.gate e.1) v :=
        hasRightPath_of_varWeight_snippedVarVec_pos p (by omega)
      have hobsVec := snippedVarVec_add_snippedVarVec_le p hr hrkv
      have hobs := varWeight_mono hobsVec
      rw [varWeight_add] at hobs
      let wj := if e.2 = 0 then w₀ else w₁
      have hwjlt' : varWeight (snippedVarVec p wj v) < m := hwjlt
      have hwjR : wj ∈ R := by dsimp [wj]; split_ifs <;> [exact h01R.1; exact h01R.2]
      have rQ1 := hready (.quot u (.gate e.1)) ⟨huR, hkR⟩
        (by rw [BalTarget.weight_quot]; omega)
      have rQ2 := hready (.quot wj v) ⟨hwjR, hvR⟩
        (by rw [BalTarget.weight_quot]; omega)
      simp only [mkAdd, hl]
      rw [SummandPlan.valid_le4_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only; rw [Fin.sum_univ_two]
        change spVarVec prog' (wireOf (.quot u (.gate e.1))) i +
          spVarVec prog' (wireOf (.quot wj v)) i ≤ _
        rw [rQ1.2, rQ2.2, BalTarget.varVec_quot, BalTarget.varVec_quot]
        have haddV := congrFun (snippedVarVec_add p hl v) i
        have hi := hobsVec i
        have hle : snippedVarVec p wj v i ≤ snippedVarVec p (.gate e.1) v i := by
          rw [haddV]; dsimp [wj]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        simp only [Pi.add_apply] at hi
        omega
      · fin_cases j
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot u (.gate e.1)))) ≤ t
          rw [rQ1.2, BalTarget.varVec_quot]; omega
        · change 2 * varWeight (spVarVec prog' (wireOf (.quot wj v))) ≤ t
          rw [rQ2.2, BalTarget.varVec_quot]; omega
  · simp only [plans, List.length_append, List.length_flatMap, List.length_map,
      Finset.length_toList]
    have hsumLe : (Smul.toList.map fun k ↦ (mulChunk k).length).sum ≤ Smul.card * (2 * R.card) := by
      calc
        (Smul.toList.map fun k ↦ (mulChunk k).length).sum
            ≤ (Smul.toList.map fun _ ↦ 2 * R.card).sum := by
              refine List.sum_le_sum fun k hk ↦ ?_
              have hkf := Finset.mem_toList.mp hk
              simp only [mulChunk, hkf, ↓reduceDIte]
              exact (makeQuotMulGatePlans p hrh out u v huR hvR ht k (Finset.mem_filter.mp hkf).1
                (of_decide_eq_true (Finset.mem_filter.mp hkf).2) prog' wireOf hready).2.2.2
        _ = Smul.toList.length * (2 * R.card) := list_sum_map_const _ _
        _ = Smul.card * (2 * R.card) := by rw [Finset.length_toList]
    have hmulLe : Smul.card * (2 * R.card) ≤ 2 * R.card ^ 2 := by
      have := Nat.mul_le_mul_right (2 * R.card) hSmulCard
      calc Smul.card * (2 * R.card) ≤ R.card * (2 * R.card) := this
        _ = 2 * R.card ^ 2 := by ring
    dsimp only [R] at hsumLe hmulLe hSaddCard
    omega

/-- Build one target `τ` on top of the current `BalancedState`. -/
private noncomputable def buildOneTarget {K : Type*} [CommRing K] {n g g' : ℕ}
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (out : Wire n g)
    (st : BalancedState K n (arithVarVec p out) (4 * (1 + edgeCountProgram p) ^ 2 + 3) g')
    (wireOne : Wire n g') (hOne : spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0)
    (unitPad : Fin n → Wire n g')
    (hunit : ∀ i ∈ p.wireSupport out, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (wireOf : BalTarget n g → Wire n g')
    (τ : BalTarget n g) (hτR : τ.InR (reachableWires p out))
    (hready : ∀ τ' : BalTarget n g, τ'.InR (reachableWires p out) →
      τ'.weight p < τ.weight p →
      spPoly st.prog (wireOf τ') = τ'.poly p ∧ spVarVec st.prog (wireOf τ') = τ'.varVec p) :
    { r : Σ g'' : ℕ, BalancedState K n (arithVarVec p out)
        (4 * (1 + edgeCountProgram p) ^ 2 + 3) g'' × Wire n g'' //
      ∃ _ext : ProgExtends st.prog r.2.1.prog,
        spPoly r.2.1.prog r.2.2 = τ.poly p ∧
        spVarVec r.2.1.prog r.2.2 = τ.varVec p ∧
        r.1 ≤ g' + 63 * (1 + edgeCountProgram p) ^ 4 ∧
        edgeCountProgram r.2.1.prog ≤
          edgeCountProgram st.prog + 208 * (1 + edgeCountProgram p) ^ 4 } := by
  classical
  let R := reachableWires p out
  let S := p.wireSupport out
  let M := 1 + edgeCountProgram p
  let V := arithVarVec p out
  let B := 4 * M ^ 2 + 3
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hRle : R.card ≤ M := card_reachableWires_le p out
  have hSle : S.card ≤ M := card_wireSupport_le p out
  have hTV : τ.varVec p ≤ V := by
    cases τ with
    | gate u => exact arithVarVec_le_of_mem_reachableWires p hτR
    | quot u v =>
      exact le_trans (snippedVarVec_le_arithVarVec p u v)
        (arithVarVec_le_of_mem_reachableWires p hτR.1)
  have hTsupp : ∀ i, 0 < τ.varVec p i → i ∈ S := fun i hi ↦
    (arithVarVec_pos_iff_mem_wireSupport p out i).mp (lt_of_lt_of_le hi (hTV i))
  have hTbound : ∀ i, τ.varVec p i ≤ 2 ^ M := fun i ↦
    le_trans (hTV i) (le_trans (arithVarVec_le_two_pow_card_reachableWires p out i)
      (Nat.pow_le_pow_right (by omega) hRle))
  by_cases ht0 : τ.weight p = 0
  · have hC : τ.poly p = C ((τ.poly p).coeff 0) :=
      eq_C_of_varWeight_zero (τ.degreeOf_le p) ht0
    have hV0 : τ.varVec p = 0 := funext fun i ↦ by
      have hle : τ.varVec p i ≤ τ.weight p := by
        rw [BalTarget.weight_eq, varWeight_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [Pi.zero_apply]; omega
    let st₁ := st.pushConst ((τ.poly p).coeff 0)
    exact ⟨⟨g' + 1, st₁, .gate (Fin.last g')⟩, st.pushConst_extends _,
      by rw [BalancedState.spPoly_pushConst_last, ← hC],
      by rw [BalancedState.spVarVec_pushConst_last, hV0],
      by dsimp only; have h1M : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1; dsimp only [M] at h1M; omega,
      by dsimp only; rw [BalancedState.edgeCount_pushConst]; omega⟩
  · by_cases ht1 : τ.weight p = 1
    · have hlin := eq_linear_of_varWeight_one (τ.degreeOf_le p) ht1
      let i₀ : Fin n := Classical.choose hlin
      have hi₀ : τ.varVec p = (fun j ↦ if i₀ = j then 1 else 0) ∧
          τ.poly p = C ((τ.poly p).coeff (Finsupp.single i₀ 1)) * X i₀ + C ((τ.poly p).coeff 0) :=
        Classical.choose_spec hlin
      let cs : Fin 2 → K := ![(τ.poly p).coeff (Finsupp.single i₀ 1), (τ.poly p).coeff 0]
      let ws : Fin 2 → Wire n g' := ![.input i₀, wireOne]
      have hv : ∀ j : Fin 2, spVarVec st.prog (ws j) ≤ V := fun j ↦ by
        fin_cases j
        · change spVarVec st.prog (.input i₀) ≤ V
          rw [spVarVec_input, ← hi₀.1]; exact hTV
        · change spVarVec st.prog wireOne ≤ V
          rw [hOne.2]; intro i; exact Nat.zero_le _
      have h2B : 2 ≤ B := by dsimp [B]; omega
      let st₁ := st.pushAdd 2 h2B cs ws hv
      exact ⟨⟨g' + 1, st₁, .gate (Fin.last g')⟩, st.pushAdd_extends 2 h2B cs ws hv,
        by
          rw [BalancedState.spPoly_pushAdd_last, Fin.sum_univ_two]
          change C ((τ.poly p).coeff (Finsupp.single i₀ 1)) * spPoly st.prog (.input i₀) +
            C ((τ.poly p).coeff 0) * spPoly st.prog wireOne = _
          rw [spPoly_input, hOne.1, mul_one, ← hi₀.2],
        by
          funext i
          rw [BalancedState.spVarVec_pushAdd_last]; dsimp only
          have hsup : (Finset.univ.sup fun j : Fin 2 ↦ spVarVec st.prog (ws j) i) =
              max (spVarVec st.prog (.input i₀) i) (spVarVec st.prog wireOne i) := by
            apply le_antisymm
            · refine Finset.sup_le fun j _ ↦ ?_
              fin_cases j
              · exact le_max_left _ _
              · exact le_max_right _ _
            · exact max_le
                (Finset.le_sup (f := fun j : Fin 2 ↦ spVarVec st.prog (ws j) i) (Finset.mem_univ 0))
                (Finset.le_sup (f := fun j : Fin 2 ↦ spVarVec st.prog (ws j) i) (Finset.mem_univ 1))
          rw [hsup, hOne.2, Pi.zero_apply, spVarVec_input, Nat.max_zero, hi₀.1],
        by dsimp only; have h1M : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1; dsimp only [M] at h1M; omega,
        by dsimp only; rw [BalancedState.edgeCount_pushAdd]
           have h1M : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1; dsimp only [M] at h1M; omega⟩
    · have ht2 : 2 ≤ τ.weight p := by omega
      let Lmax := 4 * M ^ 2
      have hLB : Lmax + 2 ≤ B := by dsimp [Lmax, B]; omega
      have hpadLe : (M + 2) * (S.card + 1) ≤ 6 * M ^ 2 := by
        calc
          (M + 2) * (S.card + 1) ≤ (M + 2 * M) * (M + M) :=
            Nat.mul_le_mul (by omega) (by omega)
          _ = 6 * M ^ 2 := by ring
      have hM24 : M ^ 2 ≤ M ^ 4 := by
        calc M ^ 2 = M ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 M hM1)
          _ = M ^ 4 := by ring
      have h1M4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1
      have hGbound : Lmax * (2 * ((M + 2) * (S.card + 1)) + 2) + (M + 2) * (S.card + 1) + 1 ≤
          63 * M ^ 4 := by
        have h1 : 2 * ((M + 2) * (S.card + 1)) + 2 ≤ 14 * M ^ 2 := by
          have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1; omega
        have h2 : Lmax * (2 * ((M + 2) * (S.card + 1)) + 2) ≤ (4 * M ^ 2) * (14 * M ^ 2) :=
          Nat.mul_le_mul_left Lmax h1
        have h3 : (4 * M ^ 2) * (14 * M ^ 2) = 56 * M ^ 4 := by ring
        omega
      have hEbound : Lmax * (6 * ((M + 2) * (S.card + 1)) + 8) +
          3 * ((M + 2) * (S.card + 1)) + (Lmax + 2) ≤ 208 * M ^ 4 := by
        have h1 : 6 * ((M + 2) * (S.card + 1)) + 8 ≤ 44 * M ^ 2 := by
          have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1; omega
        have h2 : Lmax * (6 * ((M + 2) * (S.card + 1)) + 8) ≤ (4 * M ^ 2) * (44 * M ^ 2) :=
          Nat.mul_le_mul_left Lmax h1
        have h3 : (4 * M ^ 2) * (44 * M ^ 2) = 176 * M ^ 4 := by ring
        omega
      cases τ with
      | gate u =>
        let rpl := makeGatePlans p hrh out u hτR ht2 st.prog wireOf hready
        have hlen : rpl.1.length ≤ Lmax := by
          have h1 := rpl.2.2.2
          have h2 : M ≤ M ^ 2 := by
            calc M = M * 1 := (Nat.mul_one _).symm
              _ ≤ M * M := Nat.mul_le_mul_left _ hM1
              _ = M ^ 2 := by ring
          dsimp only [Lmax, R, M] at h1 h2 hRle ⊢; omega
        let res := buildTargetFromPlans S M Lmax hLB st wireOne hOne unitPad hunit
          (arithVarVec p u) hTV (by rw [BalTarget.weight_gate] at ht2; omega)
          hTsupp hTbound rpl.1 hlen rpl.2.2.1
        let ext := Classical.choose res.2
        have hres := Classical.choose_spec res.2
        exact ⟨res.1, ext, by rw [hres.1, rpl.2.1]; rfl, hres.2.1,
          by have h1 := hres.2.2.1; dsimp only [Lmax, M, S] at hGbound h1 ⊢; omega,
          by have h1 := hres.2.2.2; dsimp only [Lmax, M, S] at hEbound h1 ⊢; omega⟩
      | quot u v =>
        let rpl := makeQuotPlans p hrh out u v hτR.1 hτR.2 ht2 st.prog wireOf hready
        have hlen : rpl.1.length ≤ Lmax := by
          have h1 := rpl.2.2.2
          have hR2 : R.card ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hRle 2
          have hM12 : M ≤ M ^ 2 := by
            calc M = M * 1 := (Nat.mul_one _).symm
              _ ≤ M * M := Nat.mul_le_mul_left _ hM1
              _ = M ^ 2 := by ring
          dsimp only [Lmax, R, M] at h1 hR2 hM12 hRle ⊢; omega
        let res := buildTargetFromPlans S M Lmax hLB st wireOne hOne unitPad hunit
          (snippedVarVec p u v) hTV
          (by rw [BalTarget.weight_quot] at ht2; omega)
          hTsupp hTbound rpl.1 hlen rpl.2.2.1
        let ext := Classical.choose res.2
        have hres := Classical.choose_spec res.2
        exact ⟨res.1, ext, by rw [hres.1, rpl.2.1]; rfl, hres.2.1,
          by have h1 := hres.2.2.1; dsimp only [Lmax, M, S] at hGbound h1 ⊢; omega,
          by have h1 := hres.2.2.2; dsimp only [Lmax, M, S] at hEbound h1 ⊢; omega⟩

/-- Iterate over the weight-sorted list of targets `todo`, building each target and updating
`wireOf`. -/
private noncomputable def buildTargetLoop {K : Type*} [CommRing K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (out : Wire n g) :
    (done todo : List (BalTarget n g)) →
    (∀ τ : BalTarget n g, τ.InR (reachableWires p out) → τ ∈ done ∨ τ ∈ todo) →
    (∀ τ ∈ todo, τ.InR (reachableWires p out)) →
    todo.Pairwise (fun a b ↦ a.weight p ≤ b.weight p) →
    {g' : ℕ} →
    (st : BalancedState K n (arithVarVec p out) (4 * (1 + edgeCountProgram p) ^ 2 + 3) g') →
    (wireOne : Wire n g') → (spPoly st.prog wireOne = 1 ∧ spVarVec st.prog wireOne = 0) →
    (unitPad : Fin n → Wire n g') →
    (∀ i ∈ p.wireSupport out, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0) →
    (wireOf : BalTarget n g → Wire n g') →
    (∀ τ ∈ done, spPoly st.prog (wireOf τ) = τ.poly p ∧ spVarVec st.prog (wireOf τ) = τ.varVec p) →
    { r : Σ g'' : ℕ, BalancedState K n (arithVarVec p out)
        (4 * (1 + edgeCountProgram p) ^ 2 + 3) g'' × (BalTarget n g → Wire n g'') //
      (∀ τ : BalTarget n g, τ.InR (reachableWires p out) →
        spPoly r.2.1.prog (r.2.2 τ) = τ.poly p ∧ spVarVec r.2.1.prog (r.2.2 τ) = τ.varVec p) ∧
      r.1 ≤ g' + todo.length * (63 * (1 + edgeCountProgram p) ^ 4) ∧
      edgeCountProgram r.2.1.prog ≤
        edgeCountProgram st.prog + todo.length * (208 * (1 + edgeCountProgram p) ^ 4) }
  | done, [], hcov, _, _, g', st, _, _, _, _, wireOf, hdone =>
    ⟨⟨g', st, wireOf⟩, fun τ hτ ↦ hdone τ ((hcov τ hτ).resolve_right (List.not_mem_nil)),
      by simp, by simp⟩
  | done, τ :: rest, hcov, htodoR, hpw, g', st, wireOne, hOne, unitPad, hunit, wireOf, hdone =>
    have hpwCons := List.pairwise_cons.mp hpw
    have hready : ∀ τ' : BalTarget n g, τ'.InR (reachableWires p out) →
        τ'.weight p < τ.weight p →
        spPoly st.prog (wireOf τ') = τ'.poly p ∧ spVarVec st.prog (wireOf τ') = τ'.varVec p := by
      intro τ' hτ'R hlt
      rcases hcov τ' hτ'R with hmem | hmem
      · exact hdone τ' hmem
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · omega
        · have := hpwCons.1 τ' hrest; omega
    let r1 := buildOneTarget p hrh out st wireOne hOne unitPad hunit wireOf τ
      (htodoR τ (by simp)) hready
    let ext1 := Classical.choose r1.2
    have hr1 := Classical.choose_spec r1.2
    let wireOne1 := liftWire ext1.le wireOne
    have hOne1 : spPoly r1.1.2.1.prog wireOne1 = 1 ∧ spVarVec r1.1.2.1.prog wireOne1 = 0 :=
      ⟨by rw [ext1.spPoly_liftWire, hOne.1], by rw [ext1.spVarVec_liftWire, hOne.2]⟩
    let unitPad1 := fun i ↦ liftWire ext1.le (unitPad i)
    have hunit1 : ∀ i ∈ p.wireSupport out, spPoly r1.1.2.1.prog (unitPad1 i) = 1 ∧
        spVarVec r1.1.2.1.prog (unitPad1 i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
      ⟨by rw [ext1.spPoly_liftWire]; exact (hunit i hi).1,
       by rw [ext1.spVarVec_liftWire]; exact (hunit i hi).2⟩
    let wireOf1 : BalTarget n g → Wire n r1.1.1 :=
      fun τ' ↦ if τ' = τ then r1.1.2.2 else liftWire ext1.le (wireOf τ')
    have hdone1 : ∀ τ' ∈ τ :: done,
        spPoly r1.1.2.1.prog (wireOf1 τ') = τ'.poly p ∧
        spVarVec r1.1.2.1.prog (wireOf1 τ') = τ'.varVec p := by
      intro τ' hmem
      by_cases heq : τ' = τ
      · subst heq; simp only [wireOf1, ↓reduceIte]; exact ⟨hr1.1, hr1.2.1⟩
      · simp only [wireOf1, heq, ↓reduceIte, ext1.spPoly_liftWire, ext1.spVarVec_liftWire]
        have hd : τ' ∈ done := (List.mem_cons.mp hmem).resolve_left heq
        exact hdone τ' hd
    let rRest := buildTargetLoop p hrh out (τ :: done) rest
      (fun τ' hτ' ↦ by
        rcases hcov τ' hτ' with h | h
        · exact Or.inl (by simp [h])
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl (by simp)
          · exact Or.inr h')
      (fun τ' hτ' ↦ htodoR τ' (by simp [hτ']))
      hpwCons.2 r1.1.2.1 wireOne1 hOne1 unitPad1 hunit1 wireOf1 hdone1
    ⟨rRest.1, rRest.2.1,
      by
        calc rRest.1.1
            ≤ r1.1.1 + rest.length * (63 * (1 + edgeCountProgram p) ^ 4) := rRest.2.2.1
          _ ≤ (g' + 63 * (1 + edgeCountProgram p) ^ 4) +
              rest.length * (63 * (1 + edgeCountProgram p) ^ 4) := Nat.add_le_add_right hr1.2.2.1 _
          _ = g' + (τ :: rest).length * (63 * (1 + edgeCountProgram p) ^ 4) := by
              rw [List.length_cons]; ring,
      by
        calc edgeCountProgram rRest.1.2.1.prog
            ≤ edgeCountProgram r1.1.2.1.prog +
              rest.length * (208 * (1 + edgeCountProgram p) ^ 4) := rRest.2.2.2
          _ ≤ (edgeCountProgram st.prog + 208 * (1 + edgeCountProgram p) ^ 4) +
              rest.length * (208 * (1 + edgeCountProgram p) ^ 4) := Nat.add_le_add_right hr1.2.2.2 _
          _ = edgeCountProgram st.prog +
              (τ :: rest).length * (208 * (1 + edgeCountProgram p) ^ 4) := by
              rw [List.length_cons]; ring⟩

/-! ### Circuit balancing for binary and unbounded fan-in arithmetic circuits -/

/-- Polynomial-size circuit balancing for binary arithmetic circuits
over any commutative ring `K` (in particular any field): every binary arithmetic circuit `C` of
edge count `s` has an equivalent balanced `SPCircuit` `C'` of size and edge count at most
`548 * (s + 1) ^ 6`, with addition fan-in at most `7 * (s + 1) ^ 2`, multiplication fan-in at most
`5`, literal balancing `2 * |\mathrm{Var}(h)| ≤ |\mathrm{Var}(g)|` at every multiplication gate, and
coordinatewise
`\mathrm{Var}_{C'}(.gate k) ≤ \mathrm{Var}_C(out)` on every gate wire (preserving syntactic
multi-$k$-icity). -/
theorem balancing_circuits {K : Type*} [CommRing K] {n : ℕ}
    (C : Circuit (arithSignature K) n 1) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial 0 ∧
      C'.size + edgeCount C' ≤ 548 * (edgeCount C + 1) ^ 6 ∧
      AddFanInAtMost (7 * (edgeCount C + 1) ^ 2) C' ∧
      IsBalancedSP C' ∧
      (∀ (k : Fin C'.size), spVarVec C'.program (.gate k) ≤ arithVarVec C.program (C.outputs 0)) ∧
      (∀ k, IsArithMultiKic k C → IsSPMultiKic k C') := by
  classical
  let p := makeRightHeavy C.program
  have hrh : IsRightHeavy p := isRightHeavy_makeRightHeavy C.program
  let out := C.outputs 0
  have hedge : edgeCountProgram p = edgeCount C := by
    rw [edgeCount_eq]; exact edgeCountProgram_makeRightHeavy C.program
  have hvarOut : arithVarVec p out = arithVarVec C.program out :=
    arithVarVec_makeRightHeavy C.program out
  have hpolyOut : gatePoly p out = C.polynomial 0 := by
    rw [arithCircuit_polynomial_eq_gatePoly, gatePoly_makeRightHeavy]
  let R := reachableWires p out
  let S := p.wireSupport out
  let M := 1 + edgeCountProgram p
  let V := arithVarVec p out
  let B := 4 * M ^ 2 + 3
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hMeq : M = edgeCount C + 1 := by simp only [M, hedge]; omega
  have hRle : R.card ≤ M := card_reachableWires_le p out
  have hSle : S.card ≤ M := card_wireSupport_le p out
  have hB3 : 3 ≤ B := by dsimp [B]; omega
  have hVS : ∀ i ∈ S, 1 ≤ V i := fun i hi ↦
    (arithVarVec_pos_iff_mem_wireSupport p out i).mpr hi
  let init := buildInitPad (K := K) V B hB3 S hVS
  let rawTargets : List (BalTarget n C.size) :=
    R.toList.map BalTarget.gate ++
      R.toList.flatMap fun u ↦ R.toList.map fun v ↦ BalTarget.quot u v
  let sortedTargets := sortBy (BalTarget.weight p) rawTargets
  have hlenTargets : sortedTargets.length ≤ 2 * M ^ 2 := by
    rw [length_sortBy]
    have hflat : (R.toList.flatMap fun u ↦ R.toList.map fun v ↦ BalTarget.quot u v).length =
        R.card * R.card := by
      rw [List.length_flatMap]
      have hmap : (R.toList.map fun u ↦ (R.toList.map fun v ↦ BalTarget.quot u v).length) =
          R.toList.map fun _ ↦ R.card :=
        List.map_congr_left fun _ _ ↦ by simp [Finset.length_toList]
      rw [hmap, list_sum_map_const, Finset.length_toList]
    have hraw : rawTargets.length = R.card + R.card * R.card := by
      simp only [rawTargets, List.length_append, List.length_map, Finset.length_toList, hflat]
    have hR2 : R.card * R.card ≤ M ^ 2 := by
      calc R.card * R.card ≤ M * M := Nat.mul_le_mul hRle hRle
        _ = M ^ 2 := by ring
    have hR1 : R.card ≤ M ^ 2 := by
      calc R.card ≤ M := hRle
        _ = M * 1 := (Nat.mul_one _).symm
        _ ≤ M * M := Nat.mul_le_mul_left _ hM1
        _ = M ^ 2 := by ring
    omega
  have hcov : ∀ τ : BalTarget n C.size, τ.InR R → τ ∈ ([] : List _) ∨ τ ∈ sortedTargets := by
    intro τ hτ
    right
    rw [mem_sortBy]
    cases τ with
    | gate u =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hτ, rfl⟩)
    | quot u v =>
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, Finset.mem_toList.mpr hτ.1, ?_⟩)
      exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hτ.2, rfl⟩
  have htodoR : ∀ τ ∈ sortedTargets, τ.InR R := by
    intro τ hτ
    rw [mem_sortBy] at hτ
    rcases List.mem_append.mp hτ with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
      exact Finset.mem_toList.mp hu
    · rcases List.mem_flatMap.mp h2 with ⟨u, hu, h2'⟩
      rcases List.mem_map.mp h2' with ⟨v, hv, rfl⟩
      exact ⟨Finset.mem_toList.mp hu, Finset.mem_toList.mp hv⟩
  let loop := buildTargetLoop p hrh out [] sortedTargets hcov htodoR
    (pairwise_sortBy (BalTarget.weight p) rawTargets) init.st init.wireOne init.hOne init.unitPad
    init.hunit (fun _ ↦ init.wireOne) (fun _ h ↦ False.elim (List.not_mem_nil h))
  let C' : SPCircuit K n := loop.1.2.1.toSPCircuit (loop.1.2.2 (.gate out))
  have houtRes := loop.2.1 (.gate out) (self_mem_reachableWires p out)
  refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BalancedState.polynomial_toSPCircuit, houtRes.1]
    exact hpolyOut
  · rw [BalancedState.size_toSPCircuit, BalancedState.edgeCount_toSPCircuit]
    have hG1 := init.size_le
    have hE1 := init.edge_le
    have hG2 := loop.2.2.1
    have hE2 := loop.2.2.2
    have hM16 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM1
    have hM6 : M ≤ M ^ 6 := by
      calc M = M * 1 := (Nat.mul_one _).symm
        _ ≤ M * M ^ 5 := Nat.mul_le_mul_left _ (Nat.one_le_pow 5 M hM1)
        _ = M ^ 6 := by ring
    have hGmul : sortedTargets.length * (63 * M ^ 4) ≤ 126 * M ^ 6 := by
      calc sortedTargets.length * (63 * M ^ 4) ≤ (2 * M ^ 2) * (63 * M ^ 4) :=
            Nat.mul_le_mul_right _ hlenTargets
        _ = 126 * M ^ 6 := by ring
    have hEmul : sortedTargets.length * (208 * M ^ 4) ≤ 416 * M ^ 6 := by
      calc sortedTargets.length * (208 * M ^ 4) ≤ (2 * M ^ 2) * (208 * M ^ 4) :=
            Nat.mul_le_mul_right _ hlenTargets
        _ = 416 * M ^ 6 := by ring
    have hG2' : loop.1.1 ≤ init.size + sortedTargets.length * (63 * M ^ 4) := hG2
    have hE2' : edgeCountProgram loop.1.2.1.prog ≤
        edgeCountProgram init.st.prog + sortedTargets.length * (208 * M ^ 4) := hE2
    rw [← hMeq]
    omega
  · have haddB := loop.1.2.1.addFanInAtMost_toSPCircuit (loop.1.2.2 (.gate out))
    rw [addFanInAtMost_iff] at haddB ⊢
    intro k m c hop
    have hle := haddB k m c hop
    have h1M2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
    have hMdef : 1 + edgeCountProgram p = M := rfl
    rw [hMdef] at hle
    rw [← hMeq]
    omega
  · exact loop.1.2.1.isBalancedSP_toSPCircuit _
  · intro k
    have hle := loop.1.2.1.varLe_toSPCircuit (loop.1.2.2 (.gate out)) k
    exact le_trans hle (le_of_eq hvarOut)
  · intro k hmk
    rw [isSPMultiKic_iff]
    intro w i
    cases w with
    | input j =>
      have hin := (isArithMultiKic_iff k C).mp hmk (.input j) i
      simpa only [spVarVec_input, arithVarVec_input] using hin
    | gate g' =>
      have hle := loop.1.2.1.varLe_toSPCircuit (loop.1.2.2 (.gate out)) g' i
      have hout := (isArithMultiKic_iff k C).mp hmk out i
      exact le_trans hle (by rw [hvarOut]; exact hout)

/-- Polynomial-size circuit balancing for unbounded fan-in
`SPCircuit`s over any commutative ring `K`: binarizing `C` into a binary arithmetic circuit of
edge count at most `4 * edgeCount C` and applying `balancing_circuits` yields an equivalent
balanced `SPCircuit` `C'` of size and edge count at most `548 * (4 * edgeCount C + 1) ^ 6`, with
addition fan-in at most `7 * (4 * edgeCount C + 1) ^ 2`, literal balancing `IsBalancedSP C'`,
gate-wire degree vectors bounded by `spVarVec C.program (C.outputs 0)`, and syntactic
multi-$k$-icity preserved. -/
theorem balancing_circuits_sp {K : Type*} [CommRing K] {n : ℕ} (C : SPCircuit K n) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      C'.size + edgeCount C' ≤ 548 * (4 * edgeCount C + 1) ^ 6 ∧
      AddFanInAtMost (7 * (4 * edgeCount C + 1) ^ 2) C' ∧
      IsBalancedSP C' ∧
      (∀ (k : Fin C'.size),
        spVarVec C'.program (.gate k) ≤ spVarVec C.program (C.outputs 0)) ∧
      (∀ k, IsSPMultiKic k C → IsSPMultiKic k C') := by
  let Cb := binarizeSP C
  obtain ⟨C', hpoly, hsize, hadd, hbal, hvar, -⟩ := balancing_circuits Cb
  have hedge : edgeCount Cb ≤ 4 * edgeCount C := edgeCount_binarizeSP_le C
  have houtV : arithVarVec Cb.program (Cb.outputs 0) = spVarVec C.program (C.outputs 0) :=
    arithVarVec_binarizeSP_out C
  refine ⟨C', ?_, ?_, ?_, hbal, ?_, ?_⟩
  · rw [hpoly, polynomial_binarizeSP]
  · exact le_trans hsize
      (Nat.mul_le_mul_left 548 (Nat.pow_le_pow_left (Nat.add_le_add_right hedge 1) 6))
  · rw [addFanInAtMost_iff] at hadd ⊢
    intro g m c hop
    exact le_trans (hadd g m c hop)
      (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (Nat.add_le_add_right hedge 1) 2))
  · intro g
    rw [← houtV]
    exact hvar g
  · intro k hmk
    rw [isSPMultiKic_iff]
    intro w i
    cases w with
    | input j =>
      have hin := (isSPMultiKic_iff k C).mp hmk (.input j) i
      simpa only [spVarVec_input] using hin
    | gate g' =>
      have h1 := hvar g' i
      rw [houtV] at h1
      exact le_trans h1 ((isSPMultiKic_iff k C).mp hmk (C.outputs 0) i)

end CslibFrontier.Circuits.Arithmetic.Multilinear
