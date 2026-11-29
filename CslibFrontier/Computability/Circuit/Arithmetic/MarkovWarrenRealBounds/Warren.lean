/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.MarkovWarrenRealBounds.AlgebraicSard
public import CslibFrontier.Computability.Circuit.Arithmetic.MarkovWarrenRealBounds.MilnorThom
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Warren sign-pattern bounds for real polynomial families

This module formalizes Warren's topological cutting method and derives both combinatorial and
closed-form `(O(s d / n)) ^ n` bounds on the number of strict and full `{-1, 0, +1}` sign patterns
realized by a family of `s` real polynomials of total degree at most `d` in `n` variables.

For a regular polynomial family `Q : Fin s → MvPolynomial (Fin n) ℝ`, the implicit function
theorem shows that every locally closed stratum
`regularLocus Q I S = {x | (∀ i ∈ I, Qᵢ(x) = 0) ∧ (∀ j ∈ S, Qⱼ(x) ≠ 0)}`
is locally connected, and that removing an additional hypersurface `Qⱼ = 0` (`j ∉ I ∪ S`) adds at
most one connected component per connected component of the cut locus
`regularLocus Q (insert j I) S` (`finite_and_card_connectedComponents_cut_le`). Unrolling this
recurrence over `S` and applying the pure-power Milnor–Thom bound `(2 d + 1) ^ n` to each base
intersection `I` of size at most `n` bounds the number of connected components of
`ℝⁿ \ ⋃ᵢ Z(Qᵢ)` by `(2 d + 1) ^ n * ∑ k ≤ n, s.choose k`
(`finite_and_card_connectedComponents_compl_le_of_regular`).

Applying `exists_regular_shift` to perturb a general family `P₁, …, Pₛ` yields:

* **Strict sign patterns** (`{-1, +1}ˢ`): at most `(2 d + 1) ^ n * ∑ k ≤ n, s.choose k`
  (`ncard_strictSignPatterns_le`), and at most `(3 * exp 1 * s * d / n) ^ n` for `1 ≤ n ≤ s`,
  `1 ≤ d` (`ncard_strictSignPatterns_le_pow`).
* **Full sign patterns** (`{-1, 0, +1}ˢ`): duplicating each polynomial into `Pᵢ + δᵢ⁺` and
  `Pᵢ - δᵢ⁻` reduces full sign patterns to strict sign patterns of `2 s` polynomials, yielding at
  most `(2 d + 1) ^ n * ∑ k ≤ n, (2 * s).choose k` (`ncard_signPatterns_le`), and at most
  `(6 * exp 1 * s * d / n) ^ n` for `1 ≤ n ≤ 2 * s`, `1 ≤ d` (`ncard_signPatterns_le_pow`).

## Main definitions

* `Cslib.Circuits.Arithmetic.regularLocus`: the locally closed stratum where polynomials in `I`
  vanish and polynomials in `S` are nonzero.
* `Cslib.Circuits.Arithmetic.signVector`: the `SignType`-valued sign vector of a polynomial family
  at a real point.
* `Cslib.Circuits.Arithmetic.strictSignPatterns`: the set of realized strict (nowhere-zero) sign
  patterns.
* `Cslib.Circuits.Arithmetic.signPatterns`: the set of all realized `{-1, 0, +1}` sign patterns.

## Main results

* `Cslib.Circuits.Arithmetic.finite_and_card_connectedComponents_compl_le_of_regular`: Warren's
  component bound for the complement of a regular family of real polynomial hypersurfaces.
* `Cslib.Circuits.Arithmetic.ncard_strictSignPatterns_le`,
  `Cslib.Circuits.Arithmetic.ncard_strictSignPatterns_le_pow`: Warren's strict sign-pattern bounds.
* `Cslib.Circuits.Arithmetic.ncard_signPatterns_le`,
  `Cslib.Circuits.Arithmetic.ncard_signPatterns_le_pow`: Warren–Milnor–Thom full sign-pattern
  bounds `≤ (O(s d / n)) ^ n`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

/-! ### Abstract edge-merging bound on quotient cardinalities -/

/-- A homeomorphism induces an equivalence on connected components. -/
private def connectedComponentsEquivOfHomeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) : ConnectedComponents α ≃ ConnectedComponents β where
  toFun := Quot.lift (fun a => ConnectedComponents.mk (e a)) fun a₁ a₂ h => by
    have hmem : a₁ ∈ connectedComponent a₂ := h ▸ mem_connectedComponent
    have himg : e a₁ ∈ connectedComponent (e a₂) :=
      (isPreconnected_connectedComponent.image e
        e.continuous.continuousOn).subset_connectedComponent
        ⟨a₂, mem_connectedComponent, rfl⟩ ⟨a₁, hmem, rfl⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq himg).symm
  invFun := Quot.lift (fun b => ConnectedComponents.mk (e.symm b)) fun b₁ b₂ h => by
    have hmem : b₁ ∈ connectedComponent b₂ := h ▸ mem_connectedComponent
    have himg : e.symm b₁ ∈ connectedComponent (e.symm b₂) :=
      (isPreconnected_connectedComponent.image e.symm
        e.symm.continuous.continuousOn).subset_connectedComponent
        ⟨b₂, mem_connectedComponent, rfl⟩ ⟨b₁, hmem, rfl⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq himg).symm
  left_inv c := Quot.inductionOn c fun a => by
    change ConnectedComponents.mk (e.symm (e a)) = ConnectedComponents.mk a
    rw [e.symm_apply_apply]
  right_inv c := Quot.inductionOn c fun b => by
    change ConnectedComponents.mk (e (e.symm b)) = ConnectedComponents.mk b
    rw [e.apply_symm_apply]

/-- Adding `|B|` edges `(e₁ b, e₂ b)` to a vertex set `V` decreases the number of connected
components by at most `|B|`: if the quotient `Quot (EqvGen r)` is finite, then `V` is finite and
`Nat.card V ≤ Nat.card (Quot (EqvGen r)) + Nat.card B`. -/
private theorem finite_and_card_le_add_of_quotient {V B : Type*} [Finite B]
    (e₁ e₂ : B → V)
    (hfin : Finite (Quot (Relation.EqvGen (fun u v => ∃ b : B, u = e₁ b ∧ v = e₂ b)))) :
    Finite V ∧
      Nat.card V ≤
        Nat.card (Quot (Relation.EqvGen (fun u v => ∃ b : B, u = e₁ b ∧ v = e₂ b))) +
          Nat.card B := by
  classical
  have : Fintype B := Fintype.ofFinite B
  suffices h : ∀ E : Finset B,
      Finite (Quot (Relation.EqvGen (fun u v => ∃ b ∈ E, u = e₁ b ∧ v = e₂ b))) →
        Finite V ∧
          Nat.card V ≤
            Nat.card (Quot (Relation.EqvGen (fun u v => ∃ b ∈ E, u = e₁ b ∧ v = e₂ b))) +
              E.card by
    have heq : (fun u v : V => ∃ b : B, u = e₁ b ∧ v = e₂ b) =
        (fun u v : V => ∃ b ∈ (Finset.univ : Finset B), u = e₁ b ∧ v = e₂ b) := by
      ext u v
      simp
    rw [heq] at hfin ⊢
    simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using h Finset.univ hfin
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro hfinE
    have hiff : ∀ u v : V, Relation.EqvGen (fun u v => ∃ b ∈ (∅ : Finset B), u = e₁ b ∧ v = e₂ b)
        u v ↔ u = v := by
      intro u v
      constructor
      · intro h
        induction h with
        | rel _ _ hrel => rcases hrel with ⟨b, hb, _⟩; exact absurd hb (Finset.notMem_empty b)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      · rintro rfl
        exact Relation.EqvGen.refl _
    let eqv : V ≃ Quot (Relation.EqvGen (fun u v => ∃ b ∈ (∅ : Finset B), u = e₁ b ∧ v = e₂ b)) :=
      { toFun := Quot.mk _
        invFun := Quot.lift id fun _ _ h => (hiff _ _).mp h
        left_inv := fun _ => rfl
        right_inv := fun q => Quot.inductionOn q fun _ => rfl }
    refine ⟨Finite.of_equiv _ eqv.symm, ?_⟩
    rw [Nat.card_congr eqv]
    simp
  | @insert b E hb ih =>
    intro hfinI
    let rE : V → V → Prop := fun u v => ∃ c ∈ E, u = e₁ c ∧ v = e₂ c
    let rI : V → V → Prop := fun u v => ∃ c ∈ insert b E, u = e₁ c ∧ v = e₂ c
    let QE := Quot (Relation.EqvGen rE)
    let QI := Quot (Relation.EqvGen rI)
    have : Finite QI := hfinI
    let π : QE → QI := Quot.lift (Quot.mk _) fun u v huv => by
      apply Quot.sound
      induction huv with
      | rel x y hxy =>
        rcases hxy with ⟨c, hc, hx, hy⟩
        exact Relation.EqvGen.rel x y ⟨c, Finset.mem_insert_of_mem hc, hx, hy⟩
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ h' => exact Relation.EqvGen.symm _ _ h'
      | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂
    let q₁ : QE := Quot.mk _ (e₁ b)
    let q₂ : QE := Quot.mk _ (e₂ b)
    let R' : V → V → Prop := fun u v =>
      Quot.mk (Relation.EqvGen rE) u = Quot.mk (Relation.EqvGen rE) v ∨
        ((Quot.mk (Relation.EqvGen rE) u = q₁ ∨ Quot.mk (Relation.EqvGen rE) u = q₂) ∧
         (Quot.mk (Relation.EqvGen rE) v = q₁ ∨ Quot.mk (Relation.EqvGen rE) v = q₂))
    have hR'_eqv : Equivalence R' := by
      refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      · intro x y hxy
        rcases hxy with h | ⟨hx, hy⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨hy, hx⟩
      · intro x y z hxy hyz
        rcases hxy with h₁ | ⟨hx, hy⟩
        · rcases hyz with h₂ | ⟨hy', hz⟩
          · exact Or.inl (h₁.trans h₂)
          · exact Or.inr ⟨h₁.symm ▸ hy', hz⟩
        · rcases hyz with h₂ | ⟨_, hz⟩
          · exact Or.inr ⟨hx, h₂ ▸ hy⟩
          · exact Or.inr ⟨hx, hz⟩
    have hrI_le : ∀ u v, Relation.EqvGen rI u v → R' u v := by
      intro u v huv
      induction huv with
      | rel x y hxy =>
        rcases hxy with ⟨c, hc, rfl, rfl⟩
        rcases Finset.mem_insert.mp hc with rfl | hcE
        · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl (Quot.sound (Relation.EqvGen.rel _ _ ⟨c, hcE, rfl, rfl⟩))
      | refl x => exact hR'_eqv.refl x
      | symm _ _ _ ih' => exact hR'_eqv.symm ih'
      | trans _ _ _ _ _ ih₁ ih₂ => exact hR'_eqv.trans ih₁ ih₂
    have hπ_rel : ∀ u v : V, π (Quot.mk _ u) = π (Quot.mk _ v) → R' u v := by
      intro u v hπ
      let sR' : Setoid V := ⟨R', hR'_eqv⟩
      let ψ : QI → Quotient sR' :=
        Quot.lift (Quotient.mk sR') fun a b h => Quotient.sound (hrI_le a b h)
      exact Quotient.exact (congrArg ψ hπ)
    let f : QE → Option QI := fun q => if q = q₁ then none else some (π q)
    have hf_inj : Function.Injective f := by
      intro x y
      refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v hxy => ?_))
      by_cases hx : Quot.mk (Relation.EqvGen rE) u = q₁
      · by_cases hy : Quot.mk (Relation.EqvGen rE) v = q₁
        · exact hx.trans hy.symm
        · simp [f, hx, hy] at hxy
      · by_cases hy : Quot.mk (Relation.EqvGen rE) v = q₁
        · simp [f, hx, hy] at hxy
        · simp only [f, hx, hy, ite_false, Option.some.injEq] at hxy
          rcases hπ_rel u v hxy with h | ⟨hu, hv⟩
          · exact h
          · exact (hu.resolve_left hx).trans (hv.resolve_left hy).symm
    have hfinQE : Finite QE := Finite.of_injective f hf_inj
    have hcardQE : Nat.card QE ≤ Nat.card QI + 1 := by
      have h1 : Nat.card QE ≤ Nat.card (Option QI) := Nat.card_le_card_of_injective f hf_inj
      have : Fintype QI := Fintype.ofFinite QI
      simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using h1
    obtain ⟨hfinV, hcardV⟩ := ih hfinQE
    refine ⟨hfinV, ?_⟩
    rw [Finset.card_insert_of_notMem hb]
    have hstep : Nat.card V ≤ Nat.card QI + 1 + E.card :=
      hcardV.trans (Nat.add_le_add_right hcardQE E.card)
    simpa only [QI, Nat.add_assoc, Nat.add_comm 1 E.card] using hstep

/-! ### Regular loci and local connectedness -/

/-- The locally closed subset of `ℝⁿ` where polynomials in `I` vanish and polynomials in `S` are
nonzero. -/
@[expose] def regularLocus {n s : ℕ} (Q : Fin s → MvPolynomial (Fin n) ℝ)
    (I S : Finset (Fin s)) : Set (Fin n → ℝ) :=
  {x | (∀ i ∈ I, eval x (Q i) = 0) ∧ (∀ j ∈ S, eval x (Q j) ≠ 0)}

/-- A zero-set stratum of a regular family is locally connected, by the implicit function
theorem. -/
private theorem locallyConnectedSpace_regularLocus_empty {n s : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q) (I : Finset (Fin s)) :
    LocallyConnectedSpace (regularLocus Q I ∅) := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨a, ha⟩ U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hεpos, hεU⟩ := hU
  let f : (Fin n → ℝ) → (I → ℝ) := fun y i => eval y (Q i)
  let f' : (Fin n → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i : I =>
      ∑ l : Fin n,
        eval a (pderiv l (Q i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l
  have hf : HasStrictFDerivAt f f' a := hasStrictFDerivAt_mvPolynomial_tuple (fun i : I => Q i) a
  have hf'_eq : fderiv ℝ f a = f' := hf.hasFDerivAt.fderiv
  have hsurj : Function.Surjective f' := by
    rw [← hf'_eq]
    exact hQ I a ha.1
  have hf'range : f'.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let e : OpenPartialHomeomorph (Fin n → ℝ) ((I → ℝ) × f'.ker) :=
    hf.implicitToOpenPartialHomeomorph f f' hf'range
  have ha_src : a ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source hf'range
  have hfa : f a = 0 := funext fun i => ha.1 i.1 i.2
  have hea : e a = (0, 0) := by
    have h := hf.implicitToOpenPartialHomeomorph_self hf'range
    simpa only [e, hfa] using h
  have htgt : ((0 : I → ℝ), (0 : f'.ker)) ∈ e.target := by
    rw [← hea]
    exact e.map_source ha_src
  let W_src : Set (Fin n → ℝ) := Metric.ball a ε ∩ e.source
  have hW_src_open : IsOpen W_src := Metric.isOpen_ball.inter e.open_source
  have hW_tgt_open : IsOpen (e.target ∩ e.symm ⁻¹' W_src) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW_src_open
  have h0_mem : ((0 : I → ℝ), (0 : f'.ker)) ∈ e.target ∩ e.symm ⁻¹' W_src := by
    refine ⟨htgt, ?_⟩
    change e.symm (0, 0) ∈ Metric.ball a ε ∩ e.source
    rw [← hea, e.left_inv ha_src]
    exact ⟨Metric.mem_ball_self hεpos, ha_src⟩
  rw [Metric.isOpen_iff] at hW_tgt_open
  obtain ⟨r, hrpos, hrsub⟩ := hW_tgt_open _ h0_mem
  let B : Set f'.ker := Metric.ball (0 : f'.ker) r
  let V : Set (regularLocus Q I ∅) :=
    Subtype.val ⁻¹' (e.symm '' ({(0 : I → ℝ)} ×ˢ B))
  refine ⟨V, ?_, ?_, ?_⟩
  · -- `V ∈ 𝓝 ⟨a, ha⟩`
    let N : Set (Fin n → ℝ) := e.source ∩ e ⁻¹' (Metric.ball (0 : I → ℝ) r ×ˢ B)
    have hNopen : IsOpen N :=
      e.continuousOn.isOpen_inter_preimage e.open_source
        (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have haN : a ∈ N := by
      refine ⟨ha_src, ?_⟩
      change e a ∈ Metric.ball (0 : I → ℝ) r ×ˢ B
      rw [hea]
      exact ⟨Metric.mem_ball_self hrpos, Metric.mem_ball_self hrpos⟩
    have hNsub : Subtype.val ⁻¹' N ⊆ V := by
      rintro ⟨x, hx⟩ ⟨hxsrc, hxball⟩
      change x ∈ e.symm '' ({(0 : I → ℝ)} ×ˢ B)
      refine ⟨e x, ?_, e.left_inv hxsrc⟩
      have hfst : (e x).1 = 0 := by
        rw [hf.implicitToOpenPartialHomeomorph_fst]
        exact funext fun i => hx.1 i.1 i.2
      exact ⟨hfst, hxball.2⟩
    exact Filter.mem_of_superset ((hNopen.preimage continuous_subtype_val).mem_nhds haN) hNsub
  · -- `IsPreconnected V`
    have hBsub : {(0 : I → ℝ)} ×ˢ B ⊆ e.target ∩ e.symm ⁻¹' W_src := fun p ⟨hp1, hp2⟩ => by
      apply hrsub
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Set.mem_singleton_iff.mp hp1, dist_self]; exact hrpos,
        by simpa [B, Metric.mem_ball] using hp2⟩
    have hmaps : ∀ p ∈ {(0 : I → ℝ)} ×ˢ B, e.symm p ∈ regularLocus Q I ∅ := by
      intro p hp
      refine ⟨fun i hi => ?_, fun j hj => absurd hj (Finset.notMem_empty j)⟩
      have hright := e.right_inv (hBsub hp).1
      have hfst : f (e.symm p) = p.1 := by
        rw [← hf.implicitToOpenPartialHomeomorph_fst (hf' := hf'range)]
        exact congrArg Prod.fst hright
      have hp1 : p.1 = 0 := Set.mem_singleton_iff.mp hp.1
      rw [hp1] at hfst
      exact congrFun hfst ⟨i, hi⟩
    have himg_preconn : IsPreconnected (e.symm '' ({(0 : I → ℝ)} ×ˢ B)) := by
      have hprod : IsPreconnected ({(0 : I → ℝ)} ×ˢ B) :=
        isPreconnected_singleton.prod (convex_ball (0 : f'.ker) r).isPreconnected
      exact hprod.image _ (e.continuousOn_symm.mono (fun p hp => (hBsub hp).1))
    have hVimg : Subtype.val '' V = e.symm '' ({(0 : I → ℝ)} ×ˢ B) := by
      ext x
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨e.symm p, hmaps p hp⟩, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hVimg] at himg_preconn
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp himg_preconn
  · -- `V ⊆ U`
    rintro ⟨x, hx⟩ ⟨p, ⟨hp1, hp2⟩, hpx⟩
    have hpball : p ∈ Metric.ball ((0 : I → ℝ), (0 : f'.ker)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa [B, Metric.mem_ball] using hp2⟩
      rw [Set.mem_singleton_iff.mp hp1, dist_self]
      exact hrpos
    have hmem : e.symm p ∈ W_src := (hrsub hpball).2
    rw [hpx] at hmem
    exact hεU (show dist (⟨x, hx⟩ : regularLocus Q I ∅) ⟨a, ha⟩ < ε from hmem.1)

/-- Every stratum `regularLocus Q I S` of a regular polynomial family is locally connected. -/
theorem locallyConnectedSpace_regularLocus {n s : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q) (I S : Finset (Fin s)) :
    LocallyConnectedSpace (regularLocus Q I S) := by
  have : LocallyConnectedSpace (regularLocus Q I ∅) := locallyConnectedSpace_regularLocus_empty hQ I
  let W : Set (regularLocus Q I ∅) := {z | ∀ j ∈ S, eval z.1 (Q j) ≠ 0}
  have hWopen : IsOpen W := by
    have hEq : W = ⋂ j ∈ S, {z : regularLocus Q I ∅ | eval z.1 (Q j) ≠ 0} := by
      ext z; simp [W]
    rw [hEq]
    refine isOpen_biInter_finset fun j _ => ?_
    exact isOpen_ne_fun ((continuous_eval (Q j)).comp continuous_subtype_val) continuous_const
  have : LocallyConnectedSpace W := hWopen.locallyConnectedSpace
  let e : regularLocus Q I S ≃ₜ W :=
    { toFun := fun z => ⟨⟨z.1, z.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.isOpenEmbedding.locallyConnectedSpace

/-! ### Warren's topological cutting lemma -/

/-- Removing one regular hypersurface `Qⱼ = 0` (`j ∉ I ∪ S`) from `regularLocus Q I S` increases
the number of connected components by at most the number of connected components of the cut locus
`regularLocus Q (insert j I) S`. -/
private theorem finite_and_card_connectedComponents_cut_le {n s : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q)
    {I S : Finset (Fin s)} {j : Fin s} (hjI : j ∉ I) (hjS : j ∉ S)
    (hXfin : Finite (ConnectedComponents (regularLocus Q I S)))
    (hZfin : Finite (ConnectedComponents (regularLocus Q (insert j I) S))) :
    Finite (ConnectedComponents (regularLocus Q I (insert j S))) ∧
      Nat.card (ConnectedComponents (regularLocus Q I (insert j S))) ≤
        Nat.card (ConnectedComponents (regularLocus Q I S)) +
          Nat.card (ConnectedComponents (regularLocus Q (insert j I) S)) := by
  classical
  let X := regularLocus Q I S
  let Z := regularLocus Q (insert j I) S
  let U := regularLocus Q I (insert j S)
  have : LocallyConnectedSpace X := locallyConnectedSpace_regularLocus hQ I S
  have : LocallyConnectedSpace Z := locallyConnectedSpace_regularLocus hQ (insert j I) S
  have : LocallyConnectedSpace U := locallyConnectedSpace_regularLocus hQ I (insert j S)
  -- Continuous inclusions `Z → X` and `U → X`.
  let ιZ : Z → X := fun z => ⟨z.1, fun i hi => z.2.1 i (Finset.mem_insert_of_mem hi), z.2.2⟩
  let ιU : U → X := fun u => ⟨u.1, u.2.1, fun k hk => u.2.2 k (Finset.mem_insert_of_mem hk)⟩
  -- For every `z ∈ Z`, build a local chart splitting an open neighborhood `W` of `ιZ z` in `X`
  -- into three connected pieces: `W ∩ Z`, `W ∩ {Q j > 0}`, and `W ∩ {Q j < 0}`, with both sides
  -- accumulating at `ιZ z`.
  have hchart : ∀ z : Z, ∃ W : Set X, IsOpen W ∧ ιZ z ∈ W ∧
      IsPreconnected (ιZ ⁻¹' W) ∧
      (∃ u : U, ιU u ∈ W ∧ 0 < eval u.1 (Q j)) ∧
      (∃ u : U, ιU u ∈ W ∧ eval u.1 (Q j) < 0) ∧
      IsPreconnected {u : U | ιU u ∈ W ∧ 0 < eval u.1 (Q j)} ∧
      IsPreconnected {u : U | ιU u ∈ W ∧ eval u.1 (Q j) < 0} ∧
      (∀ W' : Set X, IsOpen W' → ιZ z ∈ W' →
        (∃ u : U, ιU u ∈ W' ∧ 0 < eval u.1 (Q j)) ∧
        (∃ u : U, ιU u ∈ W' ∧ eval u.1 (Q j) < 0)) := by
    intro z
    let a : Fin n → ℝ := z.1
    let g : (Fin n → ℝ) → ((I → ℝ) × ℝ) := fun y => (fun i : I => eval y (Q i), eval y (Q j))
    let g' : (Fin n → ℝ) →L[ℝ] ((I → ℝ) × ℝ) :=
      (ContinuousLinearMap.pi fun i : I =>
        ∑ l : Fin n,
          eval a (pderiv l (Q i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).prod
        (∑ l : Fin n,
          eval a (pderiv l (Q j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l)
    have hg : HasStrictFDerivAt g g' a :=
      (hasStrictFDerivAt_mvPolynomial_tuple (fun i : I => Q i) a).prodMk
        (hasStrictFDerivAt_mvPolynomial_eval (Q j) a)
    have hsurj : Function.Surjective g' := by
      have hreg := hQ (insert j I) a z.2.1
      rintro ⟨vI, vj⟩
      let v : ↥(insert j I) → ℝ := fun k =>
        if hk : k.1 = j then vj else vI ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
      obtain ⟨u, hu⟩ := hreg v
      refine ⟨u, Prod.ext (funext fun i => ?_) ?_⟩
      · have hi_mem : i.1 ∈ insert j I := Finset.mem_insert_of_mem i.2
        have hstep := congrFun hu ⟨i.1, hi_mem⟩
        rw [fderiv_mvPolynomial_tuple_apply] at hstep
        have hne : i.1 ≠ j := fun h => hjI (h ▸ i.2)
        have hv : v ⟨i.1, hi_mem⟩ = vI i := by simp [v, hne]
        rw [hv] at hstep
        simpa only [g', ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, sum_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using hstep
      · have hj_mem : j ∈ insert j I := Finset.mem_insert_self j I
        have hstep := congrFun hu ⟨j, hj_mem⟩
        rw [fderiv_mvPolynomial_tuple_apply] at hstep
        have hv : v ⟨j, hj_mem⟩ = vj := by simp [v]
        rw [hv] at hstep
        simpa only [g', ContinuousLinearMap.prod_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul] using hstep
    have hg'range : g'.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    let e : OpenPartialHomeomorph (Fin n → ℝ) (((I → ℝ) × ℝ) × g'.ker) :=
      hg.implicitToOpenPartialHomeomorph g g' hg'range
    have ha_src : a ∈ e.source := hg.mem_implicitToOpenPartialHomeomorph_source hg'range
    have hga : g a = (0, 0) :=
      Prod.ext (funext fun i => z.2.1 i.1 (Finset.mem_insert_of_mem i.2))
        (z.2.1 j (Finset.mem_insert_self j I))
    have hea : e a = ((0, 0), 0) := by
      have h := hg.implicitToOpenPartialHomeomorph_self hg'range
      simpa only [e, hga] using h
    have htgt : (((0 : I → ℝ), (0 : ℝ)), (0 : g'.ker)) ∈ e.target := by
      rw [← hea]
      exact e.map_source ha_src
    let O : Set (Fin n → ℝ) := {y | ∀ k ∈ S, eval y (Q k) ≠ 0} ∩ e.source
    have hOopen : IsOpen O := by
      have hSopen : IsOpen {y : Fin n → ℝ | ∀ k ∈ S, eval y (Q k) ≠ 0} := by
        have hEq : {y : Fin n → ℝ | ∀ k ∈ S, eval y (Q k) ≠ 0} =
            ⋂ k ∈ S, {y : Fin n → ℝ | eval y (Q k) ≠ 0} := by ext y; simp
        rw [hEq]
        exact isOpen_biInter_finset fun k _ =>
          isOpen_ne_fun (continuous_eval (Q k)) continuous_const
      exact hSopen.inter e.open_source
    have hOtgt_open : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hOopen
    have h0_mem : (((0 : I → ℝ), (0 : ℝ)), (0 : g'.ker)) ∈ e.target ∩ e.symm ⁻¹' O := by
      refine ⟨htgt, ?_⟩
      change e.symm ((0, 0), 0) ∈ O
      rw [← hea, e.left_inv ha_src]
      exact ⟨z.2.2, ha_src⟩
    rw [Metric.isOpen_iff] at hOtgt_open
    obtain ⟨r, hrpos, hrsub⟩ := hOtgt_open _ h0_mem
    let Bker : Set g'.ker := Metric.ball (0 : g'.ker) r
    let box : Set (((I → ℝ) × ℝ) × g'.ker) :=
      (Metric.ball (0 : I → ℝ) r ×ˢ Metric.ball (0 : ℝ) r) ×ˢ Bker
    have hbox_open : IsOpen box :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball
    have hbox_sub : box ⊆ e.target ∩ e.symm ⁻¹' O := by
      intro p hp
      apply hrsub
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa [box, Bker, Metric.mem_ball] using hp.2⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [box, Metric.mem_ball] using hp.1.1,
        by simpa [box, Metric.mem_ball] using hp.1.2⟩
    let Wamb : Set (Fin n → ℝ) := e.source ∩ e ⁻¹' box
    have hWamb_open : IsOpen Wamb := e.continuousOn.isOpen_inter_preimage e.open_source hbox_open
    let W : Set X := Subtype.val ⁻¹' Wamb
    have hWopen : IsOpen W := hWamb_open.preimage continuous_subtype_val
    have hzW : ιZ z ∈ W := by
      refine ⟨ha_src, ?_⟩
      change e a ∈ box
      rw [hea]
      exact ⟨⟨Metric.mem_ball_self hrpos, Metric.mem_ball_self hrpos⟩, Metric.mem_ball_self hrpos⟩
    have hmem_slice : ∀ (t : ℝ) (v : g'.ker), t ∈ Set.Ioo (-r) r → v ∈ Bker →
        let p : ((I → ℝ) × ℝ) × g'.ker := ((0, t), v)
        p ∈ box ∧ e.symm p ∈ Wamb ∧ (∀ i ∈ I, eval (e.symm p) (Q i) = 0) ∧
          eval (e.symm p) (Q j) = t ∧ (∀ k ∈ S, eval (e.symm p) (Q k) ≠ 0) := by
      intro t v ht hv
      have hpbox : (((0 : I → ℝ), t), v) ∈ box := by
        refine ⟨⟨Metric.mem_ball_self hrpos, ?_⟩, hv⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ht
      have hpO := hbox_sub hpbox
      have hsrc : e.symm ((0, t), v) ∈ e.source := hpO.2.2
      have hright : e (e.symm ((0, t), v)) = ((0, t), v) := e.right_inv hpO.1
      have hWmem : e.symm ((0, t), v) ∈ Wamb :=
        ⟨hsrc, by simpa only [Set.mem_preimage, hright] using hpbox⟩
      have hge : g (e.symm ((0, t), v)) = (0, t) := by
        rw [← hg.implicitToOpenPartialHomeomorph_fst (hf' := hg'range)]
        exact congrArg Prod.fst hright
      refine ⟨hpbox, hWmem, fun i hi => ?_, ?_, hpO.2.1⟩
      · exact congrFun (congrArg Prod.fst hge) ⟨i, hi⟩
      · exact congrArg Prod.snd hge
    have hpreconn_Z : IsPreconnected (ιZ ⁻¹' W) := by
      let S₀ : Set (((I → ℝ) × ℝ) × g'.ker) := ({(0 : I → ℝ)} ×ˢ {(0 : ℝ)}) ×ˢ Bker
      have hS₀_conn : IsPreconnected S₀ :=
        (isPreconnected_singleton.prod isPreconnected_singleton).prod
          (convex_ball (0 : g'.ker) r).isPreconnected
      have hS₀_sub : S₀ ⊆ e.target := fun p hp =>
        (hbox_sub ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1.1]; exact Metric.mem_ball_self hrpos,
          by rw [Set.mem_singleton_iff.mp hp.1.2]; exact Metric.mem_ball_self hrpos⟩, hp.2⟩).1
      have himg : Subtype.val '' (ιZ ⁻¹' W) = e.symm '' S₀ := by
        ext x
        constructor
        · rintro ⟨w, hwW, rfl⟩
          refine ⟨e w.1, ?_, e.left_inv hwW.1⟩
          have hfst : (e w.1).1 = (0, 0) := by
            rw [hg.implicitToOpenPartialHomeomorph_fst]
            exact Prod.ext (funext fun i => w.2.1 i.1 (Finset.mem_insert_of_mem i.2))
              (w.2.1 j (Finset.mem_insert_self j I))
          exact ⟨⟨congrArg Prod.fst hfst, congrArg Prod.snd hfst⟩, hwW.2.2⟩
        · rintro ⟨⟨⟨uI, t⟩, v⟩, ⟨⟨huI, ht⟩, hv⟩, rfl⟩
          dsimp only at huI ht hv
          rw [Set.mem_singleton_iff.mp huI, Set.mem_singleton_iff.mp ht]
          have hslice := hmem_slice 0 v ⟨by linarith, hrpos⟩ hv
          have hz_mem : e.symm ((0, 0), v) ∈ Z := by
            refine ⟨fun i hi => ?_, hslice.2.2.2.2⟩
            rcases Finset.mem_insert.mp hi with rfl | hiI
            · exact hslice.2.2.2.1
            · exact hslice.2.2.1 i hiI
          exact ⟨⟨e.symm ((0, 0), v), hz_mem⟩, hslice.2.1, rfl⟩
      have hpre := hS₀_conn.image e.symm (e.continuousOn_symm.mono hS₀_sub)
      rw [← himg] at hpre
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
    have hpos_ne : ∃ u : U, ιU u ∈ W ∧ 0 < eval u.1 (Q j) := by
      have hslice := hmem_slice (r / 2) 0 ⟨by linarith, by linarith⟩ (Metric.mem_ball_self hrpos)
      have hu_mem : e.symm ((0, r / 2), 0) ∈ U := by
        refine ⟨hslice.2.2.1, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · rw [hslice.2.2.2.1]; positivity
        · exact hslice.2.2.2.2 k hkS
      exact ⟨⟨e.symm ((0, r / 2), 0), hu_mem⟩, hslice.2.1, by rw [hslice.2.2.2.1]; positivity⟩
    have hneg_ne : ∃ u : U, ιU u ∈ W ∧ eval u.1 (Q j) < 0 := by
      have hslice := hmem_slice (-(r / 2)) 0 ⟨by linarith, by linarith⟩ (Metric.mem_ball_self hrpos)
      have hu_mem : e.symm ((0, -(r / 2)), 0) ∈ U := by
        refine ⟨hslice.2.2.1, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · rw [hslice.2.2.2.1]; linarith
        · exact hslice.2.2.2.2 k hkS
      exact ⟨⟨e.symm ((0, -(r / 2)), 0), hu_mem⟩, hslice.2.1, by rw [hslice.2.2.2.1]; linarith⟩
    have hpreconn_pos : IsPreconnected {u : U | ιU u ∈ W ∧ 0 < eval u.1 (Q j)} := by
      let Spos : Set (((I → ℝ) × ℝ) × g'.ker) := ({(0 : I → ℝ)} ×ˢ Set.Ioo (0 : ℝ) r) ×ˢ Bker
      have hSpos_conn : IsPreconnected Spos :=
        (isPreconnected_singleton.prod isPreconnected_Ioo).prod
          (convex_ball (0 : g'.ker) r).isPreconnected
      have hSpos_sub : Spos ⊆ e.target := fun p hp =>
        (hbox_sub ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1.1]; exact Metric.mem_ball_self hrpos,
          by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by linarith [hp.1.2.1], hp.1.2.2⟩⟩, hp.2⟩).1
      have himg : Subtype.val '' {u : U | ιU u ∈ W ∧ 0 < eval u.1 (Q j)} = e.symm '' Spos := by
        ext x
        constructor
        · rintro ⟨u, ⟨huW, hupos⟩, rfl⟩
          refine ⟨e u.1, ?_, e.left_inv huW.1⟩
          have hfst : (e u.1).1 = (0, eval u.1 (Q j)) := by
            rw [hg.implicitToOpenPartialHomeomorph_fst]
            exact Prod.ext (funext fun i => u.2.1 i.1 i.2) rfl
          have htlt : eval u.1 (Q j) < r := by
            have hb := huW.2.1.2
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
            have hfst2 : (e u.1).1.2 = eval u.1 (Q j) := congrArg Prod.snd hfst
            exact hfst2 ▸ hb.2
          exact ⟨⟨congrArg Prod.fst hfst, by
            rw [congrArg Prod.snd hfst]
            exact ⟨hupos, htlt⟩⟩, huW.2.2⟩
        · rintro ⟨⟨⟨uI, t⟩, v⟩, ⟨⟨huI, ht⟩, hv⟩, rfl⟩
          dsimp only at huI ht hv
          rw [Set.mem_singleton_iff.mp huI]
          have hslice := hmem_slice t v ⟨by linarith [ht.1], ht.2⟩ hv
          have hu_mem : e.symm ((0, t), v) ∈ U := by
            refine ⟨hslice.2.2.1, fun k hk => ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hkS
            · rw [hslice.2.2.2.1]; exact ht.1.ne'
            · exact hslice.2.2.2.2 k hkS
          exact ⟨⟨e.symm ((0, t), v), hu_mem⟩,
            ⟨hslice.2.1, by rw [hslice.2.2.2.1]; exact ht.1⟩, rfl⟩
      have hpre := hSpos_conn.image e.symm (e.continuousOn_symm.mono hSpos_sub)
      rw [← himg] at hpre
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
    have hpreconn_neg : IsPreconnected {u : U | ιU u ∈ W ∧ eval u.1 (Q j) < 0} := by
      let Sneg : Set (((I → ℝ) × ℝ) × g'.ker) := ({(0 : I → ℝ)} ×ˢ Set.Ioo (-r) (0 : ℝ)) ×ˢ Bker
      have hSneg_conn : IsPreconnected Sneg :=
        (isPreconnected_singleton.prod isPreconnected_Ioo).prod
          (convex_ball (0 : g'.ker) r).isPreconnected
      have hSneg_sub : Sneg ⊆ e.target := fun p hp =>
        (hbox_sub ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1.1]; exact Metric.mem_ball_self hrpos,
          by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨hp.1.2.1, by linarith [hp.1.2.2]⟩⟩, hp.2⟩).1
      have himg : Subtype.val '' {u : U | ιU u ∈ W ∧ eval u.1 (Q j) < 0} = e.symm '' Sneg := by
        ext x
        constructor
        · rintro ⟨u, ⟨huW, huneg⟩, rfl⟩
          refine ⟨e u.1, ?_, e.left_inv huW.1⟩
          have hfst : (e u.1).1 = (0, eval u.1 (Q j)) := by
            rw [hg.implicitToOpenPartialHomeomorph_fst]
            exact Prod.ext (funext fun i => u.2.1 i.1 i.2) rfl
          have htgt' : -r < eval u.1 (Q j) := by
            have hb := huW.2.1.2
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
            have hfst2 : (e u.1).1.2 = eval u.1 (Q j) := congrArg Prod.snd hfst
            exact hfst2 ▸ hb.1
          exact ⟨⟨congrArg Prod.fst hfst, by
            rw [congrArg Prod.snd hfst]
            exact ⟨htgt', huneg⟩⟩, huW.2.2⟩
        · rintro ⟨⟨⟨uI, t⟩, v⟩, ⟨⟨huI, ht⟩, hv⟩, rfl⟩
          dsimp only at huI ht hv
          rw [Set.mem_singleton_iff.mp huI]
          have hslice := hmem_slice t v ⟨ht.1, by linarith [ht.2]⟩ hv
          have hu_mem : e.symm ((0, t), v) ∈ U := by
            refine ⟨hslice.2.2.1, fun k hk => ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hkS
            · rw [hslice.2.2.2.1]; exact ht.2.ne
            · exact hslice.2.2.2.2 k hkS
          exact ⟨⟨e.symm ((0, t), v), hu_mem⟩,
            ⟨hslice.2.1, by rw [hslice.2.2.2.1]; exact ht.2⟩, rfl⟩
      have hpre := hSneg_conn.image e.symm (e.continuousOn_symm.mono hSneg_sub)
      rw [← himg] at hpre
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
    have hdense : ∀ W' : Set X, IsOpen W' → ιZ z ∈ W' →
        (∃ u : U, ιU u ∈ W' ∧ 0 < eval u.1 (Q j)) ∧
        (∃ u : U, ιU u ∈ W' ∧ eval u.1 (Q j) < 0) := by
      intro W' hW'open hzW'
      rw [isOpen_induced_iff] at hW'open
      obtain ⟨O', hO'open, rfl⟩ := hW'open
      have hO'tgt : IsOpen (e.target ∩ e.symm ⁻¹' (O' ∩ e.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hO'open.inter e.open_source)
      have h0' : (((0 : I → ℝ), (0 : ℝ)), (0 : g'.ker)) ∈
          e.target ∩ e.symm ⁻¹' (O' ∩ e.source) := by
        refine ⟨htgt, ?_⟩
        change e.symm ((0, 0), 0) ∈ O' ∩ e.source
        rw [← hea, e.left_inv ha_src]
        exact ⟨hzW', ha_src⟩
      rw [Metric.isOpen_iff] at hO'tgt
      obtain ⟨r', hr'pos, hr'sub⟩ := hO'tgt _ h0'
      let δ : ℝ := min r r' / 2
      have hδpos : 0 < δ := by positivity
      have hδr : δ < r := by
        have hle : min r r' ≤ r := min_le_left r r'
        dsimp only [δ]
        linarith
      have hδr' : δ < r' := by
        have hle : min r r' ≤ r' := min_le_right r r'
        dsimp only [δ]
        linarith
      constructor
      · have hslice := hmem_slice δ 0 ⟨by linarith, hδr⟩ (Metric.mem_ball_self hrpos)
        have hball' : (((0 : I → ℝ), δ), (0 : g'.ker)) ∈
            Metric.ball (((0 : I → ℝ), (0 : ℝ)), (0 : g'.ker)) r' := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by rw [dist_self]; exact hr'pos⟩
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by rw [dist_self]; exact hr'pos, by
            rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]; exact hδr'⟩
        have hu_mem : e.symm ((0, δ), 0) ∈ U := by
          refine ⟨hslice.2.2.1, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · rw [hslice.2.2.2.1]; exact hδpos.ne'
          · exact hslice.2.2.2.2 k hkS
        exact ⟨⟨e.symm ((0, δ), 0), hu_mem⟩,
          (hr'sub hball').2.1, by rw [hslice.2.2.2.1]; exact hδpos⟩
      · have hslice := hmem_slice (-δ) 0 ⟨by linarith, by linarith⟩ (Metric.mem_ball_self hrpos)
        have hball' : (((0 : I → ℝ), -δ), (0 : g'.ker)) ∈
            Metric.ball (((0 : I → ℝ), (0 : ℝ)), (0 : g'.ker)) r' := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by rw [dist_self]; exact hr'pos⟩
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by rw [dist_self]; exact hr'pos, by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδpos]; exact hδr'⟩
        have hu_mem : e.symm ((0, -δ), 0) ∈ U := by
          refine ⟨hslice.2.2.1, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · rw [hslice.2.2.2.1]; linarith
          · exact hslice.2.2.2.2 k hkS
        exact ⟨⟨e.symm ((0, -δ), 0), hu_mem⟩, (hr'sub hball').2.1, by rw [hslice.2.2.2.1]; linarith⟩
    exact ⟨W, hWopen, hzW, hpreconn_Z, hpos_ne, hneg_ne, hpreconn_pos, hpreconn_neg, hdense⟩
  choose W hWopen hzW hW_Z hW_pos_ne hW_neg_ne hW_pos_conn hW_neg_conn hW_dense using hchart
  -- Positive and negative side components at each `z ∈ Z`.
  let cPos : Z → ConnectedComponents U := fun z => ConnectedComponents.mk (hW_pos_ne z).choose
  let cNeg : Z → ConnectedComponents U := fun z => ConnectedComponents.mk (hW_neg_ne z).choose
  have hcPos_eq : ∀ (z : Z) (u : U), ιU u ∈ W z → 0 < eval u.1 (Q j) →
      ConnectedComponents.mk u = cPos z := by
    intro z u huW hupos
    have hspec := (hW_pos_ne z).choose_spec
    have hmem : u ∈ connectedComponent (hW_pos_ne z).choose :=
      (hW_pos_conn z).subset_connectedComponent hspec ⟨huW, hupos⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hmem).symm
  have hcNeg_eq : ∀ (z : Z) (u : U), ιU u ∈ W z → eval u.1 (Q j) < 0 →
      ConnectedComponents.mk u = cNeg z := by
    intro z u huW huneg
    have hspec := (hW_neg_ne z).choose_spec
    have hmem : u ∈ connectedComponent (hW_neg_ne z).choose :=
      (hW_neg_conn z).subset_connectedComponent hspec ⟨huW, huneg⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hmem).symm
  have hιZ_cont : Continuous ιZ := continuous_subtype_val.subtype_mk _
  have hcPos_loc : IsLocallyConstant cPos := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hmem : ιZ ⁻¹' W z ∈ nhds z := ((hWopen z).preimage hιZ_cont).mem_nhds (hzW z)
    filter_upwards [hmem] with z' hz'
    obtain ⟨u, huW, hupos⟩ := (hW_dense z' (W z ∩ W z') ((hWopen z).inter (hWopen z'))
      ⟨hz', hzW z'⟩).1
    exact (hcPos_eq z' u huW.2 hupos).symm.trans (hcPos_eq z u huW.1 hupos)
  have hcNeg_loc : IsLocallyConstant cNeg := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hmem : ιZ ⁻¹' W z ∈ nhds z := ((hWopen z).preimage hιZ_cont).mem_nhds (hzW z)
    filter_upwards [hmem] with z' hz'
    obtain ⟨u, huW, huneg⟩ := (hW_dense z' (W z ∩ W z') ((hWopen z).inter (hWopen z'))
      ⟨hz', hzW z'⟩).2
    exact (hcNeg_eq z' u huW.2 huneg).symm.trans (hcNeg_eq z u huW.1 huneg)
  have hcPos_const : ∀ z₁ z₂ : Z,
      ConnectedComponents.mk z₁ = ConnectedComponents.mk z₂ → cPos z₁ = cPos z₂ := by
    intro z₁ z₂ hcc
    have hmem : z₁ ∈ connectedComponent z₂ := by
      have heq := ConnectedComponents.coe_eq_coe.mp hcc
      exact heq ▸ mem_connectedComponent
    exact hcPos_loc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hmem
      mem_connectedComponent
  have hcNeg_const : ∀ z₁ z₂ : Z,
      ConnectedComponents.mk z₁ = ConnectedComponents.mk z₂ → cNeg z₁ = cNeg z₂ := by
    intro z₁ z₂ hcc
    have hmem : z₁ ∈ connectedComponent z₂ := by
      have heq := ConnectedComponents.coe_eq_coe.mp hcc
      exact heq ▸ mem_connectedComponent
    exact hcNeg_loc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hmem
      mem_connectedComponent
  let ePos : ConnectedComponents Z → ConnectedComponents U :=
    Quot.lift cPos fun z₁ z₂ h => hcPos_const z₁ z₂ (ConnectedComponents.coe_eq_coe.mpr h)
  let eNeg : ConnectedComponents Z → ConnectedComponents U :=
    Quot.lift cNeg fun z₁ z₂ h => hcNeg_const z₁ z₂ (ConnectedComponents.coe_eq_coe.mpr h)
  let rel : ConnectedComponents U → ConnectedComponents U → Prop :=
    fun a b => ∃ c : ConnectedComponents Z, a = ePos c ∧ b = eNeg c
  let Qtop := Quot (Relation.EqvGen rel)
  -- Assign to every point of `X` its class in `Qtop`.
  let classify : X → Qtop := fun x =>
    if h0 : eval x.1 (Q j) = 0 then
      Quot.mk _ (cPos ⟨x.1, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact h0
        · exact x.2.1 i hiI, x.2.2⟩)
    else
      Quot.mk _ (ConnectedComponents.mk ⟨x.1, x.2.1, fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact h0
        · exact x.2.2 k hkS⟩)
  have hclassify_U : ∀ u : U, classify (ιU u) = Quot.mk _ (ConnectedComponents.mk u) := by
    intro u
    have hne : eval u.1 (Q j) ≠ 0 := u.2.2 j (Finset.mem_insert_self j S)
    simp only [classify, ιU, dite_eq_right_of_eq_false (eq_false hne)]
  have hclassify_Z : ∀ z : Z, classify (ιZ z) = Quot.mk _ (cPos z) := by
    intro z
    have h0 : eval z.1 (Q j) = 0 := z.2.1 j (Finset.mem_insert_self j I)
    simp only [classify, ιZ, dite_eq_left_of_eq_true (eq_true h0)]
  have hclassify_loc : IsLocallyConstant classify := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases h0 : eval x.1 (Q j) = 0
    · let z : Z := ⟨x.1, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact h0
        · exact x.2.1 i hiI, x.2.2⟩
      have hx_eq : x = ιZ z := rfl
      have hmem : W z ∈ nhds x := (hWopen z).mem_nhds (hx_eq ▸ hzW z)
      filter_upwards [hmem] with y hyW
      rw [hx_eq, hclassify_Z z]
      rcases lt_trichotomy (eval y.1 (Q j)) 0 with hlt | heq | hgt
      · let u : U := ⟨y.1, y.2.1, fun k hk => by
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact hlt.ne
          · exact y.2.2 k hkS⟩
        have hy_eq : y = ιU u := rfl
        rw [hy_eq, hclassify_U u, hcNeg_eq z u (hy_eq ▸ hyW) hlt]
        exact (Quot.sound (Relation.EqvGen.rel _ _ ⟨ConnectedComponents.mk z, rfl, rfl⟩)).symm
      · let z' : Z := ⟨y.1, fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hiI
          · exact heq
          · exact y.2.1 i hiI, y.2.2⟩
        have hy_eq : y = ιZ z' := rfl
        rw [hy_eq, hclassify_Z z']
        have hz'W : z' ∈ ιZ ⁻¹' W z := by
          change ιZ z' ∈ W z
          exact hy_eq ▸ hyW
        have hc : cPos z' = cPos z :=
          hcPos_loc.apply_eq_of_isPreconnected (hW_Z z) hz'W (hzW z)
        rw [hc]
      · let u : U := ⟨y.1, y.2.1, fun k hk => by
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact hgt.ne'
          · exact y.2.2 k hkS⟩
        have hy_eq : y = ιU u := rfl
        rw [hy_eq, hclassify_U u, hcPos_eq z u (hy_eq ▸ hyW) hgt]
    · let u : U := ⟨x.1, x.2.1, fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact h0
        · exact x.2.2 k hkS⟩
      have hx_eq : x = ιU u := rfl
      let V : Set X := {y : X | ∃ u' : U, ιU u' = y ∧ u' ∈ connectedComponent u}
      have hVopen : IsOpen V := by
        let Uopen : Set X := {y : X | eval y.1 (Q j) ≠ 0}
        have hUopen : IsOpen Uopen :=
          isOpen_ne_fun ((continuous_eval (Q j)).comp continuous_subtype_val) continuous_const
        let eUX : U ≃ₜ Uopen :=
          { toFun := fun w => ⟨ιU w, w.2.2 j (Finset.mem_insert_self j S)⟩
            invFun := fun w => ⟨w.1.1, w.1.2.1, fun k hk => by
              rcases Finset.mem_insert.mp hk with rfl | hkS
              · exact w.2
              · exact w.1.2.2 k hkS⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        have hVeq : V = Subtype.val '' (eUX '' connectedComponent u) := by
          ext y
          constructor
          · rintro ⟨u', rfl, hu'⟩
            exact ⟨eUX u', ⟨u', hu', rfl⟩, rfl⟩
          · rintro ⟨w, ⟨u', hu', rfl⟩, rfl⟩
            exact ⟨u', rfl, hu'⟩
        rw [hVeq]
        exact hUopen.isOpenMap_subtype_val _ (eUX.isOpenMap _ isOpen_connectedComponent)
      have hxV : x ∈ V := ⟨u, hx_eq.symm, mem_connectedComponent⟩
      filter_upwards [hVopen.mem_nhds hxV] with y hyV
      rcases hyV with ⟨u', rfl, hu'⟩
      rw [hx_eq, hclassify_U u, hclassify_U u']
      exact congrArg (Quot.mk _)
        (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hu').symm)
  let πX : ConnectedComponents X → Qtop :=
    Quot.lift classify fun x₁ x₂ h =>
      hclassify_loc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        (h ▸ mem_connectedComponent) mem_connectedComponent
  have hπX_surj : Function.Surjective πX := by
    intro q
    refine Quot.inductionOn q fun c => ?_
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨ConnectedComponents.mk (ιU u), ?_⟩
    exact hclassify_U u
  have hQfin : Finite Qtop := Finite.of_surjective πX hπX_surj
  have hQcard : Nat.card Qtop ≤ Nat.card (ConnectedComponents X) :=
    Nat.card_le_card_of_surjective πX hπX_surj
  obtain ⟨hUfin, hUcard⟩ := finite_and_card_le_add_of_quotient ePos eNeg hQfin
  exact ⟨hUfin, hUcard.trans (Nat.add_le_add_right hQcard _)⟩

/-! ### Warren's regular complement bound and sign-pattern theorems -/

/-- If `I.card > n`, then a regular family has no common zeros on `I`. -/
private theorem regularLocus_eq_empty_of_lt_card {n s : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q)
    {I S : Finset (Fin s)} (hcard : n < I.card) :
    regularLocus Q I S = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hsurj := hQ I x hx.1
  have hle : Module.finrank ℝ (I → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  omega

/-- Inductive component bound for every stratum `regularLocus Q I S` of a regular polynomial family.
-/
private theorem finite_and_card_connectedComponents_regularLocus_le {n s d : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) :
    ∀ (S I : Finset (Fin s)), Disjoint I S →
      Finite (ConnectedComponents (regularLocus Q I S)) ∧
        Nat.card (ConnectedComponents (regularLocus Q I S)) ≤
          ∑ T ∈ S.powerset, Nat.card (ConnectedComponents (regularLocus Q (I ∪ T) ∅)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro I _
    have : LocallyConnectedSpace (regularLocus Q I ∅) :=
      locallyConnectedSpace_regularLocus hQ I ∅
    let e : regularLocus Q I ∅ ≃ₜ commonRealZeroSet I Q :=
      { toFun := fun z => ⟨z.1, z.2.1⟩
        invFun := fun z => ⟨z.1, z.2, fun _ h => absurd h (Finset.notMem_empty _)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have : LocallyConnectedSpace (commonRealZeroSet I Q) :=
      e.symm.isOpenEmbedding.locallyConnectedSpace
    obtain ⟨hfin0, _⟩ :=
      finite_and_card_connectedComponents_commonZeroSet_le I Q (fun i _ => hdeg i)
    have hfin : Finite (ConnectedComponents (regularLocus Q I ∅)) :=
      Finite.of_equiv _ (connectedComponentsEquivOfHomeomorph e).symm
    refine ⟨hfin, ?_⟩
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty]
  | @insert j S hjS ih =>
    intro I hdisj
    have hjI : j ∉ I := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self j S)
    have hdisj₁ : Disjoint I S :=
      Finset.disjoint_of_subset_right (Finset.subset_insert j S) hdisj
    have hdisj₂ : Disjoint (insert j I) S := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hjS, hdisj₁⟩
    obtain ⟨hfin₁, hcard₁⟩ := ih I hdisj₁
    obtain ⟨hfin₂, hcard₂⟩ := ih (insert j I) hdisj₂
    obtain ⟨hfin, hcard⟩ :=
      finite_and_card_connectedComponents_cut_le hQ hjI hjS hfin₁ hfin₂
    refine ⟨hfin, hcard.trans ((Nat.add_le_add hcard₁ hcard₂).trans_eq ?_)⟩
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.insert_union, Finset.union_insert]
      · intro T₁ hT₁ T₂ hT₂ hEq
        have hj₁ : j ∉ T₁ := fun h => hjS (Finset.mem_powerset.mp hT₁ h)
        have hj₂ : j ∉ T₂ := fun h => hjS (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U : Finset (Fin s) => U.erase j) hEq
        simpa only [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using this
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨T', _, rfl⟩
      exact hjS (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self j T'))

/-- **Warren's regular complement bound**: for a regular family of `s` real polynomials of total
degree at most `d` in `n` variables, the complement `ℝⁿ \ ⋃ᵢ Z(Qᵢ)` has finitely many connected
components, at most `(2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), s.choose k`. -/
theorem finite_and_card_connectedComponents_compl_le_of_regular {n s d : ℕ}
    {Q : Fin s → MvPolynomial (Fin n) ℝ} (hQ : IsRegularFamily Q)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) :
    Finite (ConnectedComponents (regularLocus Q ∅ Finset.univ)) ∧
      Nat.card (ConnectedComponents (regularLocus Q ∅ Finset.univ)) ≤
        (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), s.choose k := by
  classical
  obtain ⟨hfin, hcard⟩ :=
    finite_and_card_connectedComponents_regularLocus_le hQ hdeg Finset.univ ∅
      (Finset.disjoint_empty_left _)
  refine ⟨hfin, hcard.trans ?_⟩
  have hterm : ∀ T : Finset (Fin s),
      Nat.card (ConnectedComponents (regularLocus Q (∅ ∪ T) ∅)) ≤
        if T.card ≤ n then (2 * d + 1) ^ n else 0 := by
    intro T
    rw [Finset.empty_union]
    by_cases hT : T.card ≤ n
    · simp only [hT, ite_true]
      have : LocallyConnectedSpace (regularLocus Q T ∅) :=
        locallyConnectedSpace_regularLocus hQ T ∅
      let e : regularLocus Q T ∅ ≃ₜ commonRealZeroSet T Q :=
        { toFun := fun z => ⟨z.1, z.2.1⟩
          invFun := fun z => ⟨z.1, z.2, fun _ h => absurd h (Finset.notMem_empty _)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      have : LocallyConnectedSpace (commonRealZeroSet T Q) :=
        e.symm.isOpenEmbedding.locallyConnectedSpace
      have hbound :=
        (finite_and_card_connectedComponents_commonZeroSet_le T Q (fun i _ => hdeg i)).2
      rw [Nat.card_congr (connectedComponentsEquivOfHomeomorph e)]
      exact hbound
    · simp only [hT, ite_false]
      have hempty : regularLocus Q T ∅ = ∅ :=
        regularLocus_eq_empty_of_lt_card hQ (Nat.lt_of_not_ge hT)
      have : IsEmpty (regularLocus Q T ∅) := by
        rw [hempty]
        exact Set.isEmpty_coe_sort.mpr rfl
      have : IsEmpty (ConnectedComponents (regularLocus Q T ∅)) :=
        ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => IsEmpty.false x⟩
      simp
  calc ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset,
          Nat.card (ConnectedComponents (regularLocus Q (∅ ∪ T) ∅))
      ≤ ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset,
          (if T.card ≤ n then (2 * d + 1) ^ n else 0) :=
        Finset.sum_le_sum fun T _ => hterm T
    _ = ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset.filter (fun T => T.card ≤ n),
          (2 * d + 1) ^ n := by rw [Finset.sum_filter]
    _ = ((Finset.univ : Finset (Fin s)).powerset.filter (fun T => T.card ≤ n)).card *
          (2 * d + 1) ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), s.choose k := by
        rw [mul_comm]
        congr 1
        have hbi : (Finset.univ : Finset (Fin s)).powerset.filter (fun T => T.card ≤ n) =
            (Finset.range (n + 1)).biUnion
              (fun k => (Finset.univ : Finset (Fin s)).powersetCard k) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
          exact ⟨fun h => ⟨T.card, h, rfl⟩, fun ⟨k, hk, hcard⟩ => hcard ▸ hk⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro T hT₁ hT₂
          exact hne
            ((Finset.mem_powersetCard.mp hT₁).2.symm.trans (Finset.mem_powersetCard.mp hT₂).2)

/-- The `SignType`-valued sign vector of a polynomial family `P` at a real point `x`. -/
@[expose] noncomputable def signVector {n s : ℕ} (P : Fin s → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin s) : SignType :=
  SignType.sign (eval x (P i))

/-- The set of realized strict (nowhere-zero) sign patterns of `P`. -/
@[expose] noncomputable def strictSignPatterns {n s : ℕ} (P : Fin s → MvPolynomial (Fin n) ℝ) :
    Set (Fin s → SignType) :=
  {σ | ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ signVector P x = σ}

/-- The set of all realized `{-1, 0, +1}` sign patterns of `P`. -/
@[expose] noncomputable def signPatterns {n s : ℕ} (P : Fin s → MvPolynomial (Fin n) ℝ) :
    Set (Fin s → SignType) :=
  Set.range (signVector P)

/-- On the nowhere-zero locus `regularLocus Q ∅ Finset.univ`, the sign vector is locally constant
and therefore constant on each connected component. -/
private theorem signVector_eq_of_connectedComponent_eq {n s : ℕ}
    (Q : Fin s → MvPolynomial (Fin n) ℝ) {x y : regularLocus Q ∅ Finset.univ}
    (hcc : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    signVector Q x.1 = signVector Q y.1 := by
  have hloc : IsLocallyConstant (fun z : regularLocus Q ∅ Finset.univ => signVector Q z.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hopen : IsOpen {w : regularLocus Q ∅ Finset.univ |
        ∀ i : Fin s, SignType.sign (eval w.1 (Q i)) = SignType.sign (eval z.1 (Q i))} := by
      have hEq : {w : regularLocus Q ∅ Finset.univ |
          ∀ i : Fin s, SignType.sign (eval w.1 (Q i)) = SignType.sign (eval z.1 (Q i))} =
          ⋂ i : Fin s, {w : regularLocus Q ∅ Finset.univ |
            if 0 < eval z.1 (Q i) then 0 < eval w.1 (Q i) else eval w.1 (Q i) < 0} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun i => ?_
        have hzne : eval z.1 (Q i) ≠ 0 := z.2.2 i (Finset.mem_univ i)
        rcases lt_or_gt_of_ne hzne with hzlt | hzgt
        · simp only [not_lt.mpr hzlt.le, ite_false, sign_neg hzlt]
          exact sign_eq_neg_one_iff
        · simp only [hzgt, ite_true, sign_pos hzgt]
          exact sign_eq_one_iff
      rw [hEq]
      refine isOpen_iInter_of_finite fun i => ?_
      split_ifs
      · exact isOpen_lt continuous_const ((continuous_eval (Q i)).comp continuous_subtype_val)
      · exact isOpen_lt ((continuous_eval (Q i)).comp continuous_subtype_val) continuous_const
    filter_upwards [hopen.mem_nhds (fun _ => rfl)] with w hw
    exact funext hw
  have hmem : x ∈ connectedComponent y := by
    have heq := ConnectedComponents.coe_eq_coe.mp hcc
    exact heq ▸ mem_connectedComponent
  exact hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hmem
    mem_connectedComponent

/-- **Warren's strict sign-pattern theorem (combinatorial form)**: a family of `s` real polynomials
of total degree at most `d` in `n` variables realizes at most
`(2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), s.choose k` strict sign patterns. -/
theorem ncard_strictSignPatterns_le {n s d : ℕ}
    (P : Fin s → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (strictSignPatterns P).ncard ≤
      (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), s.choose k := by
  classical
  have hfin : (strictSignPatterns P).Finite := Set.toFinite _
  let S : Finset (Fin s → SignType) := hfin.toFinset
  have hwit : ∀ σ ∈ S, ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ signVector P x = σ :=
    fun σ hσ => hfin.mem_toFinset.mp hσ
  choose x hxne hxsign using hwit
  -- Pick `ε > 0` strictly smaller than `|eval (x σ hσ) (P i)|` for all `σ ∈ S` and `i : Fin s`.
  let vals : Finset ℝ :=
    S.attach.biUnion fun σ => Finset.univ.image fun i : Fin s => |eval (x σ.1 σ.2) (P i)|
  have hexε : ∃ ε : ℝ, 0 < ε ∧ ∀ (σ : S) (i : Fin s), ε < |eval (x σ.1 σ.2) (P i)| := by
    by_cases hne : vals.Nonempty
    · let m := vals.min' hne
      have hmpos : 0 < m := by
        have hm := Finset.min'_mem vals hne
        rcases Finset.mem_biUnion.mp hm with ⟨σ, _, hi⟩
        rcases Finset.mem_image.mp hi with ⟨i, _, hEq⟩
        dsimp only [m]
        rw [← hEq]
        exact abs_pos.mpr (hxne σ.1 σ.2 i)
      refine ⟨m / 2, by positivity, fun σ i => ?_⟩
      have hmem : |eval (x σ.1 σ.2) (P i)| ∈ vals :=
        Finset.mem_biUnion.mpr ⟨σ, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      have hle : m ≤ |eval (x σ.1 σ.2) (P i)| := Finset.min'_le vals _ hmem
      linarith
    · refine ⟨1, zero_lt_one, fun σ i => ?_⟩
      exact absurd ⟨|eval (x σ.1 σ.2) (P i)|,
        Finset.mem_biUnion.mpr ⟨σ, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩ hne
  obtain ⟨ε, hεpos, hεlt⟩ := hexε
  obtain ⟨δ, hδbox, hreg⟩ :=
    exists_regular_shift P (fun _ => -ε) (fun _ => ε) (fun _ => by linarith)
  let Q : Fin s → MvPolynomial (Fin n) ℝ := fun i => P i - C (δ i)
  have hQdeg : ∀ i, (Q i).totalDegree ≤ d := fun i => by
    dsimp only [Q]
    rw [sub_eq_add_neg, ← map_neg]
    exact (totalDegree_add _ _).trans (max_le (hdeg i) (by rw [totalDegree_C]; omega))
  have hQsign : ∀ (σ : S) (i : Fin s),
      eval (x σ.1 σ.2) (Q i) ≠ 0 ∧
        SignType.sign (eval (x σ.1 σ.2) (Q i)) = SignType.sign (eval (x σ.1 σ.2) (P i)) := by
    intro σ i
    have hδabs : |δ i| < ε := abs_lt.mpr (hδbox i)
    have hlt := hεlt σ i
    have hev : eval (x σ.1 σ.2) (Q i) = eval (x σ.1 σ.2) (P i) - δ i := by simp [Q]
    rw [hev]
    rcases lt_or_gt_of_ne (hxne σ.1 σ.2 i) with hneg | hpos
    · have hsub : eval (x σ.1 σ.2) (P i) - δ i < 0 := by
        rw [abs_of_neg hneg] at hlt
        linarith [(abs_lt.mp hδabs).1]
      exact ⟨hsub.ne, by rw [sign_neg hsub, sign_neg hneg]⟩
    · have hsub : 0 < eval (x σ.1 σ.2) (P i) - δ i := by
        rw [abs_of_pos hpos] at hlt
        linarith [(abs_lt.mp hδabs).2]
      exact ⟨hsub.ne', by rw [sign_pos hsub, sign_pos hpos]⟩
  let f : S → ConnectedComponents (regularLocus Q ∅ Finset.univ) := fun σ =>
    ConnectedComponents.mk ⟨x σ.1 σ.2, fun _ h => absurd h (Finset.notMem_empty _),
      fun i _ => (hQsign σ i).1⟩
  have hfinj : Function.Injective f := by
    intro σ₁ σ₂ hEq
    have hsv := signVector_eq_of_connectedComponent_eq Q hEq
    apply Subtype.ext
    rw [← hxsign σ₁.1 σ₁.2, ← hxsign σ₂.1 σ₂.2]
    ext i
    have hi := congrFun hsv i
    simp only [signVector] at hi ⊢
    rw [(hQsign σ₁ i).2, (hQsign σ₂ i).2] at hi
    exact hi
  obtain ⟨hccFin, hccCard⟩ :=
    finite_and_card_connectedComponents_compl_le_of_regular hreg hQdeg
  have hle : S.card ≤ Nat.card (ConnectedComponents (regularLocus Q ∅ Finset.univ)) := by
    have := Nat.card_le_card_of_injective f hfinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using this
  have hncard : (strictSignPatterns P).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hncard]
  exact hle.trans hccCard

/-- **Warren–Milnor–Thom full sign-pattern theorem (combinatorial form)**: a family of `s` real
polynomials of total degree at most `d` in `n` variables realizes at most
`(2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), (2 * s).choose k` full `{-1, 0, +1}` sign patterns.
-/
theorem ncard_signPatterns_le {n s d : ℕ}
    (P : Fin s → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (signPatterns P).ncard ≤
      (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), (2 * s).choose k := by
  classical
  have hfin : (signPatterns P).Finite := Set.toFinite _
  let S : Finset (Fin s → SignType) := hfin.toFinset
  have hwit : ∀ σ ∈ S, ∃ x : Fin n → ℝ, signVector P x = σ :=
    fun σ hσ => hfin.mem_toFinset.mp hσ
  choose x hxsign using hwit
  -- Pick `ε > 0` strictly smaller than every nonzero `|eval (x σ hσ) (P i)|`.
  let vals : Finset ℝ :=
    (S.attach.biUnion fun σ => Finset.univ.image fun i : Fin s => |eval (x σ.1 σ.2) (P i)|).filter
      (fun v => 0 < v)
  have hexε : ∃ ε : ℝ, 0 < ε ∧
      ∀ (σ : S) (i : Fin s), eval (x σ.1 σ.2) (P i) ≠ 0 → ε < |eval (x σ.1 σ.2) (P i)| := by
    by_cases hne : vals.Nonempty
    · let m := vals.min' hne
      have hmpos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2
      refine ⟨m / 2, by positivity, fun σ i hnz => ?_⟩
      have hmem : |eval (x σ.1 σ.2) (P i)| ∈ vals := by
        refine Finset.mem_filter.mpr ⟨?_, abs_pos.mpr hnz⟩
        exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      have hle : m ≤ |eval (x σ.1 σ.2) (P i)| := Finset.min'_le vals _ hmem
      linarith
    · refine ⟨1, zero_lt_one, fun σ i hnz => ?_⟩
      exact absurd ⟨|eval (x σ.1 σ.2) (P i)|, Finset.mem_filter.mpr ⟨
        Finset.mem_biUnion.mpr ⟨σ, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, abs_pos.mpr hnz⟩⟩ hne
  obtain ⟨ε, hεpos, hεlt⟩ := hexε
  -- Duplicate each polynomial: indices `< s` shifted into `(-ε, 0)` (`Pᵢ + |δ|`), indices `≥ s`
  -- shifted into `(0, ε)` (`Pᵢ - δ`).
  let P₂ : Fin (s + s) → MvPolynomial (Fin n) ℝ := fun r =>
    if h : r.1 < s then P ⟨r.1, h⟩ else P ⟨r.1 - s, by omega⟩
  let a₂ : Fin (s + s) → ℝ := fun r => if r.1 < s then -ε else 0
  let b₂ : Fin (s + s) → ℝ := fun r => if r.1 < s then 0 else ε
  have hab₂ : ∀ r : Fin (s + s), a₂ r < b₂ r := by
    intro r
    by_cases h : r.1 < s <;> simp [a₂, b₂, h, hεpos]
  obtain ⟨δ, hδbox, hreg⟩ := exists_regular_shift P₂ a₂ b₂ hab₂
  let Q : Fin (s + s) → MvPolynomial (Fin n) ℝ := fun r => P₂ r - C (δ r)
  have hQdeg : ∀ r, (Q r).totalDegree ≤ d := by
    intro r
    dsimp only [Q]
    rw [sub_eq_add_neg, ← map_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    dsimp only [P₂]
    split_ifs
    · exact hdeg _
    · exact hdeg _
  let leftIdx (i : Fin s) : Fin (s + s) := ⟨i.1, by omega⟩
  let rightIdx (i : Fin s) : Fin (s + s) := ⟨s + i.1, by omega⟩
  have hQleft (i : Fin s) (y : Fin n → ℝ) :
      eval y (Q (leftIdx i)) = eval y (P i) - δ (leftIdx i) := by
    simp [Q, P₂, leftIdx, i.2]
  have hQright (i : Fin s) (y : Fin n → ℝ) :
      eval y (Q (rightIdx i)) = eval y (P i) - δ (rightIdx i) := by
    have hnot : ¬ (s + i.1 < s) := by omega
    simp only [Q, P₂, rightIdx, hnot, dite_false, map_sub, eval_C]
    have hsub : (⟨s + i.1 - s, by omega⟩ : Fin s) = i := Fin.ext (Nat.add_sub_cancel_left s i.1)
    rw [hsub]
  have hδleft (i : Fin s) : -ε < δ (leftIdx i) ∧ δ (leftIdx i) < 0 := by
    have h := hδbox (leftIdx i)
    simpa [a₂, b₂, leftIdx, i.2] using h
  have hδright (i : Fin s) : 0 < δ (rightIdx i) ∧ δ (rightIdx i) < ε := by
    have h := hδbox (rightIdx i)
    have hnot : ¬ (s + i.1 < s) := by omega
    simpa [a₂, b₂, rightIdx, hnot] using h
  have hQne : ∀ (σ : S) (r : Fin (s + s)), eval (x σ.1 σ.2) (Q r) ≠ 0 := by
    intro σ r
    by_cases h : r.1 < s
    · let i : Fin s := ⟨r.1, h⟩
      have hr : r = leftIdx i := Fin.ext rfl
      rw [hr, hQleft]
      have hδ := hδleft i
      rcases lt_trichotomy (eval (x σ.1 σ.2) (P i)) 0 with hneg | hzero | hpos
      · have hlt := hεlt σ i hneg.ne
        rw [abs_of_neg hneg] at hlt
        linarith
      · linarith
      · linarith
    · let i : Fin s := ⟨r.1 - s, by omega⟩
      have hr : r = rightIdx i := Fin.ext (by dsimp [rightIdx, i]; omega)
      rw [hr, hQright]
      have hδ := hδright i
      rcases lt_trichotomy (eval (x σ.1 σ.2) (P i)) 0 with hneg | hzero | hpos
      · linarith
      · linarith
      · have hlt := hεlt σ i hpos.ne'
        rw [abs_of_pos hpos] at hlt
        linarith
  have hrecover : ∀ (σ : S) (i : Fin s),
      SignType.sign (eval (x σ.1 σ.2) (P i)) =
        if SignType.sign (eval (x σ.1 σ.2) (Q (rightIdx i))) = 1 then 1
        else if SignType.sign (eval (x σ.1 σ.2) (Q (leftIdx i))) = -1 then -1
        else 0 := by
    intro σ i
    have hδL := hδleft i
    have hδR := hδright i
    rw [hQleft, hQright]
    rcases lt_trichotomy (eval (x σ.1 σ.2) (P i)) 0 with hneg | hzero | hpos
    · have hlt := hεlt σ i hneg.ne
      rw [abs_of_neg hneg] at hlt
      have hLneg : eval (x σ.1 σ.2) (P i) - δ (leftIdx i) < 0 := by linarith
      have hRneg : eval (x σ.1 σ.2) (P i) - δ (rightIdx i) < 0 := by linarith
      rw [sign_neg hneg, sign_neg hLneg, sign_neg hRneg]
      decide
    · have hLpos : 0 < eval (x σ.1 σ.2) (P i) - δ (leftIdx i) := by linarith
      have hRneg : eval (x σ.1 σ.2) (P i) - δ (rightIdx i) < 0 := by linarith
      rw [sign_pos hLpos, sign_neg hRneg, hzero, sign_zero]
      decide
    · have hlt := hεlt σ i hpos.ne'
      rw [abs_of_pos hpos] at hlt
      have hRpos : 0 < eval (x σ.1 σ.2) (P i) - δ (rightIdx i) := by linarith
      simp only [sign_pos hpos, sign_pos hRpos, ite_true]
  let f : S → ConnectedComponents (regularLocus Q ∅ Finset.univ) := fun σ =>
    ConnectedComponents.mk ⟨x σ.1 σ.2, fun _ h => absurd h (Finset.notMem_empty _),
      fun r _ => hQne σ r⟩
  have hfinj : Function.Injective f := by
    intro σ₁ σ₂ hEq
    have hsv := signVector_eq_of_connectedComponent_eq Q hEq
    apply Subtype.ext
    rw [← hxsign σ₁.1 σ₁.2, ← hxsign σ₂.1 σ₂.2]
    ext i
    change SignType.sign (eval (x σ₁.1 σ₁.2) (P i)) = SignType.sign (eval (x σ₂.1 σ₂.2) (P i))
    rw [hrecover σ₁ i, hrecover σ₂ i]
    have hL := congrFun hsv (leftIdx i)
    have hR := congrFun hsv (rightIdx i)
    simp only [signVector] at hL hR
    rw [hL, hR]
  obtain ⟨hccFin, hccCard⟩ :=
    finite_and_card_connectedComponents_compl_le_of_regular hreg hQdeg
  have hle : S.card ≤ Nat.card (ConnectedComponents (regularLocus Q ∅ Finset.univ)) := by
    have := Nat.card_le_card_of_injective f hfinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using this
  have hncard : (signPatterns P).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hncard, show 2 * s = s + s by omega]
  exact hle.trans hccCard

/-! ### Closed-form `(O(s d / n)) ^ n` Warren–Milnor–Thom bounds -/

/-- Standard binomial-tail bound: for `1 ≤ n ≤ m`,
`∑ k ≤ n, m.choose k ≤ (Real.exp 1 * m / n) ^ n`. -/
theorem sum_choose_le_exp_mul_div_pow {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((∑ k ∈ Finset.range (n + 1), m.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * m / n) ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast (hn.trans hnm)
  let x : ℝ := (n : ℝ) / m
  have hxpos : 0 < x := div_pos hnR hmR
  have hxle1 : x ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hnm)
  have hxpow_pos : 0 < x ^ n := pow_pos hxpos n
  have hmul : x ^ n * ((∑ k ∈ Finset.range (n + 1), m.choose k : ℕ) : ℝ) ≤ Real.exp n := by
    calc x ^ n * ((∑ k ∈ Finset.range (n + 1), m.choose k : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * x ^ n := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * x ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hxpos.le hxle1 hkn)
            (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hnm)) fun k _ _ => by positivity
      _ = (x + 1) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Real.exp x) ^ m := by
          exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) m
      _ = Real.exp (m * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp n := by
          congr 1
          dsimp only [x]
          field_simp [hmR.ne']
  have hRHS : Real.exp n / x ^ n = (Real.exp 1 * m / n) ^ n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul, ← div_pow]
    congr 1
    dsimp only [x]
    field_simp [hnR.ne', hmR.ne']
  rw [← hRHS]
  exact (le_div_iff₀ hxpow_pos).mpr (by linarith)

/-- **Warren's strict sign-pattern bound (`(O(s d / n)) ^ n` form)**: for `1 ≤ n ≤ s` and `1 ≤ d`,
`s` real polynomials of total degree at most `d` in `n` variables have at most
`(3 * exp 1 * s * d / n) ^ n` strict sign patterns. -/
theorem ncard_strictSignPatterns_le_pow {n s d : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) (hd : 1 ≤ d)
    (P : Fin s → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    ((strictSignPatterns P).ncard : ℝ) ≤ (3 * Real.exp 1 * s * d / n) ^ n := by
  have hcomb : ((strictSignPatterns P).ncard : ℝ) ≤
      ((2 * d + 1 : ℕ) : ℝ) ^ n * ((∑ k ∈ Finset.range (n + 1), s.choose k : ℕ) : ℝ) := by
    exact_mod_cast ncard_strictSignPatterns_le P hdeg
  have htail := sum_choose_le_exp_mul_div_pow hn hns
  have hd3 : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by
    have : 2 * d + 1 ≤ 3 * d := by omega
    exact_mod_cast this
  calc ((strictSignPatterns P).ncard : ℝ)
      ≤ ((2 * d + 1 : ℕ) : ℝ) ^ n * (Real.exp 1 * s / n) ^ n :=
        hcomb.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (((2 * d + 1 : ℕ) : ℝ) * (Real.exp 1 * s / n)) ^ n := (mul_pow _ _ _).symm
    _ ≤ (3 * Real.exp 1 * s * d / n) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hfac : 3 * Real.exp 1 * s * d / n = (3 * d) * (Real.exp 1 * s / n) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hd3 (by positivity)

/-- **Warren–Milnor–Thom full sign-pattern bound (`(O(s d / n)) ^ n` form)**: for `1 ≤ n ≤ 2 * s`
and `1 ≤ d`, `s` real polynomials of total degree at most `d` in `n` variables have at most
`(6 * exp 1 * s * d / n) ^ n` full `{-1, 0, +1}` sign patterns. -/
theorem ncard_signPatterns_le_pow {n s d : ℕ} (hn : 1 ≤ n) (hns : n ≤ 2 * s) (hd : 1 ≤ d)
    (P : Fin s → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    ((signPatterns P).ncard : ℝ) ≤ (6 * Real.exp 1 * s * d / n) ^ n := by
  have hcomb : ((signPatterns P).ncard : ℝ) ≤
      ((2 * d + 1 : ℕ) : ℝ) ^ n * ((∑ k ∈ Finset.range (n + 1), (2 * s).choose k : ℕ) : ℝ) := by
    exact_mod_cast ncard_signPatterns_le P hdeg
  have htail := sum_choose_le_exp_mul_div_pow hn hns
  have hd3 : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by
    have : 2 * d + 1 ≤ 3 * d := by omega
    exact_mod_cast this
  calc ((signPatterns P).ncard : ℝ)
      ≤ ((2 * d + 1 : ℕ) : ℝ) ^ n * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n) ^ n :=
        hcomb.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (((2 * d + 1 : ℕ) : ℝ) * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n)) ^ n :=
        (mul_pow _ _ _).symm
    _ ≤ (6 * Real.exp 1 * s * d / n) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hfac : 6 * Real.exp 1 * s * d / n =
            (3 * d) * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n) := by push_cast; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hd3 (by positivity)

end Cslib.Circuits.Arithmetic
