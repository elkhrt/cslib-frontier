module

public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Exact Solution Count for Satisfiable Tseitin Formulas

Computes the exact number of satisfying Boolean edge assignments of a Tseitin formula on any
connected finite multigraph with even total vertex charge.

## Main results

- `CslibFrontier.Logics.Propositional.Tseitin.card_tseitin_solutions_connected`: if a finite
  multigraph `(V, E, ends)` is connected and `parityOn univ χ = false`, then
  `CNF.tseitinFormula ends χ` has exactly `2 ^ (|E| + 1 - |V|)` satisfying assignments,
  independent of the charge vector `χ`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Tseitin

open Cslib Cslib.BitString Cslib.Logic.PL Finset

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod2_parityOn {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod2 (parityOn s f) = ∑ i ∈ s, boolToZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parityOn, boolToZMod2]
  | insert a s ha ih =>
    rw [parityOn_insert ha, boolToZMod2_xor, ih, sum_insert ha]

/-- Exact solution count for Tseitin formulas on any connected finite multigraph: if the total
vertex charge is even (`parityOn univ χ = false`), then the number of satisfying edge assignments
is `2 ^ (Fintype.card E + 1 - Fintype.card V)`, independent of the charge vector `χ`. -/
theorem card_tseitin_solutions_connected {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) {χ : V → Bool}
    (heven : parityOn univ χ = false) :
    #{σ : E → Bool | (CNF.tseitinFormula ends χ).eval σ = true} =
      2 ^ (Fintype.card E + 1 - Fintype.card V) := by
  classical
  let L : (E → Bool) → (V → Bool) := fun σ v => parityOn (Multigraph.incidence ends v) σ
  have hL_xor : ∀ σ τ : E → Bool, L (fun e => σ e ^^ τ e) = fun v => L σ v ^^ L τ v := by
    intro σ τ
    funext v
    have h1 := boolToZMod2_parityOn (Multigraph.incidence ends v) (fun e => σ e ^^ τ e)
    simp only [boolToZMod2_xor, Finset.sum_add_distrib, ← boolToZMod2_parityOn] at h1
    rw [← boolToZMod2_xor] at h1
    cases ha : L (fun e => σ e ^^ τ e) v <;> cases hb : L σ v ^^ L τ v <;>
      simp [L, ha, hb, boolToZMod2] at h1 ⊢
  have hsol : ∀ σ, (CNF.tseitinFormula ends χ).eval σ = true ↔ L σ = χ := by
    intro σ
    rw [CNF.eval_tseitinFormula_eq_true_iff, funext_iff]
  let K : Finset (E → Bool) := univ.filter fun σ => L σ = fun _ => false
  have hfiber : ∀ ψ : V → Bool, parityOn univ ψ = false →
      #(univ.filter fun σ => L σ = ψ) = #K := by
    intro ψ hψ
    obtain ⟨σ₀, hσ₀⟩ := (CNF.satisfiable_tseitinFormula_iff hG).2 hψ
    have hLσ₀ : L σ₀ = ψ := (CNF.eval_tseitinFormula_eq_true_iff σ₀).1 hσ₀ |> funext
    refine card_bij (fun σ _ => fun e => σ e ^^ σ₀ e) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hL_xor, hσ.2, hLσ₀]
      funext v; simp
    · intro σ₁ _ σ₂ _ heq
      funext e
      have := congrFun heq e
      cases h1 : σ₁ e <;> cases h2 : σ₂ e <;> cases h0 : σ₀ e <;> simp_all
    · intro τ hτ
      rw [mem_filter] at hτ
      refine ⟨fun e => τ e ^^ σ₀ e, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hL_xor, hτ.2, hLσ₀]; funext v; simp
      · funext e; dsimp only; cases τ e <;> cases σ₀ e <;> rfl
  let EvenV : Finset (V → Bool) := univ.filter fun ψ => parityOn univ ψ = false
  have hpart : 2 ^ Fintype.card E = #EvenV * #K := by
    calc 2 ^ Fintype.card E
        = #(univ : Finset (E → Bool)) := by simp [Fintype.card_bool]
      _ = ∑ ψ ∈ EvenV, #(univ.filter fun σ => L σ = ψ) := by
          rw [← card_biUnion]
          · congr 1
            ext σ
            simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
            exact ⟨L σ, mem_filter.2 ⟨mem_univ _,
              Cslib.Logic.PL.Tseitin.parityOn_univ_parityOn_incidence_eq_false σ⟩, rfl⟩
          · intro ψ₁ _ ψ₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro σ h₁ h₂
            rw [mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
      _ = ∑ _ψ ∈ EvenV, #K := sum_congr rfl fun ψ hψ => hfiber ψ (mem_filter.1 hψ).2
      _ = #EvenV * #K := by simp
  obtain ⟨v₀⟩ := hG.nonempty
  let rest : Finset V := univ.erase v₀
  have hEvenV : #EvenV = 2 ^ (Fintype.card V - 1) := by
    have hcard_rest : Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {v : V // v = v₀} = 1 := Fintype.card_unique
      rw [h1]
    rw [← hcard_rest, ← Fintype.card_bool, ← Fintype.card_fun, ← card_univ]
    refine card_bij (fun ψ _ => fun v : {v : V // v ≠ v₀} => ψ v.1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro ψ₁ h₁ ψ₂ h₂ heq
      have hp₁ := (mem_filter.1 h₁).2
      have hp₂ := (mem_filter.1 h₂).2
      have hrest : ∀ v ∈ rest, ψ₁ v = ψ₂ v := fun v hv =>
        congrFun heq ⟨v, (mem_erase.1 hv).1⟩
      funext v
      by_cases hv : v = v₀
      · rw [hv]
        have hins : univ = insert v₀ rest := (insert_erase (mem_univ v₀)).symm
        have hnot : v₀ ∉ rest := notMem_erase v₀ univ
        rw [hins, parityOn_insert hnot] at hp₁ hp₂
        rw [parityOn_congr hrest] at hp₁
        cases h1v : ψ₁ v₀ <;> cases h2v : ψ₂ v₀ <;>
          cases hr : parityOn rest ψ₂ <;> simp_all
      · exact hrest v (mem_erase.2 ⟨hv, mem_univ v⟩)
    · intro f _
      let ψ : V → Bool := fun v =>
        if h : v = v₀ then parityOn rest (fun w => if hw : w = v₀ then false else f ⟨w, hw⟩)
        else f ⟨v, h⟩
      refine ⟨ψ, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · have hins : univ = insert v₀ rest := (insert_erase (mem_univ v₀)).symm
        rw [hins, parityOn_insert (notMem_erase v₀ univ)]
        have hψv₀ : ψ v₀ = parityOn rest ψ := by
          simp only [ψ, ↓reduceDIte]
          refine parityOn_congr fun w hw => ?_
          have hne : w ≠ v₀ := (mem_erase.1 hw).1
          simp [hne]
        rw [hψv₀, Bool.xor_self]
      · funext ⟨v, hv⟩
        simp [ψ, hv]
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  have hle : Fintype.card V - 1 ≤ Fintype.card E := by
    by_contra hlt
    have hKpos : 0 < #K := by
      refine Finset.card_pos.2 ⟨fun _ => false, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      funext v; simp [L, parityOn]
    rw [hEvenV] at hpart
    have hpow : 2 ^ Fintype.card E < 2 ^ (Fintype.card V - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have : 2 ^ (Fintype.card V - 1) ≤ 2 ^ (Fintype.card V - 1) * #K :=
      Nat.le_mul_of_pos_right _ hKpos
    omega
  have hKeq : #K = 2 ^ (Fintype.card E + 1 - Fintype.card V) := by
    rw [hEvenV] at hpart
    have hexp : Fintype.card E = (Fintype.card V - 1) + (Fintype.card E + 1 - Fintype.card V) := by
      omega
    rw [hexp, pow_add] at hpart
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (Fintype.card V - 1)) hpart.symm
  have hfilt : (univ.filter fun σ => (CNF.tseitinFormula ends χ).eval σ = true) =
      univ.filter fun σ => L σ = χ := by
    ext σ; simp [hsol]
  rw [hfilt, hfiber χ heven, hKeq]

end CslibFrontier.Logics.Propositional.Tseitin
