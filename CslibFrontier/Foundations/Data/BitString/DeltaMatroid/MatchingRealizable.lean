module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.MatchingGadget

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Characterization of Matching-Realizable Symmetric Boolean Relations

Proves that a finite-arity symmetric Boolean relation (encoded as a degree constraint) is
realizable by a finite matching gadget if and only if its feasible Hamming weights form an
interval or a parity interval.

Explicit bipartite matching gadgets realize interval constraints, paired-vertex matching gadgets
realize parity-interval constraints, and the alternating-component singleton-and-pair partition
theorem rules out mixed gap lengths `0` and `1`.

## Main definitions

* `CslibFrontier.DegreeConstraint.IsMatchingRealizable`: matching realizability of the symmetric
  Boolean relation associated with a degree constraint.

## Main results

* `CslibFrontier.DegreeConstraint.IsInterval.isMatchingRealizable`: every interval degree
  constraint is matching realizable.
* `CslibFrontier.DegreeConstraint.IsParityInterval.isMatchingRealizable`: every parity-interval
  degree constraint is matching realizable.
* `CslibFrontier.DegreeConstraint.isMatchingRealizable_iff_same_gap`: a degree constraint with gaps
  of length at most `1` is matching realizable if and only if all gaps have uniform length (`0` or
  `1`).
* `CslibFrontier.DegreeConstraint.isMatchingRealizable_iff_isInterval_or_isParityInterval`: an
  arbitrary degree constraint is matching realizable if and only if it is an interval or a parity
  interval.
-/

public section

open Finset Function
open scoped BigOperators

namespace CslibFrontier

namespace DegreeConstraint

/-- A degree constraint `D` is matching realizable if its symmetric Boolean relation
`D.toBitStringRel` is matching realizable. -/
@[expose]
def IsMatchingRealizable (D : DegreeConstraint) : Prop :=
  IsMatchingRealizableRel D.toBitStringRel

/-- Explicit bipartite matching gadget realizing any interval degree constraint
`{g, g + 1, …, f}` (`g ≤ f ≤ n`) of arity `n`. -/
theorem IsInterval.isMatchingRealizable {D : DegreeConstraint} (hD : D.IsInterval) :
    D.IsMatchingRealizable := by
  classical
  rcases hD with ⟨g, f, hgf, hfn, hdeg⟩
  set n := D.arity
  let r := f - g
  let V := Fin n ⊕ Fin (n - g)
  let gad : MatchingGadget V n := {
    graph := {
      Adj := fun a b ↦
        match a, b with
        | .inl u, .inr (.inl v₁) => u = v₁
        | .inr (.inl v₁), .inl u => u = v₁
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inr (.inl _) => True
        | _, _ => False
      symm := ⟨fun a b h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact h
          | inr b' =>
            cases b' with
            | inl _ => exact h
            | inr _ => exact h
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact h
            | inr b' => cases b' <;> exact h
          | inr _ =>
            cases b with
            | inl _ => exact h
            | inr b' => cases b' <;> exact h⟩
      loopless := ⟨fun a h ↦ by
        cases a with
        | inl _ => exact h
        | inr a' => cases a' <;> exact h⟩
    }
    deg_dangling_eq_one := fun u ↦ by
      let G0 : SimpleGraph (Fin n ⊕ V) := {
        Adj := fun a b ↦
          match a, b with
          | .inl u', .inr (.inl v₁) => u' = v₁
          | .inr (.inl v₁), .inl u' => u' = v₁
          | .inr (.inl _), .inr (.inr _) => True
          | .inr (.inr _), .inr (.inl _) => True
          | _, _ => False
        symm := ⟨fun a b h ↦ by
          cases a with
          | inl _ =>
            cases b with
            | inl _ => exact h
            | inr b' =>
              cases b' with
              | inl _ => exact h
              | inr _ => exact h
          | inr a' =>
            cases a' with
            | inl _ =>
              cases b with
              | inl _ => exact h
              | inr b' => cases b' <;> exact h
            | inr _ =>
              cases b with
              | inl _ => exact h
              | inr b' => cases b' <;> exact h⟩
        loopless := ⟨fun a h ↦ by
          cases a with
          | inl _ => exact h
          | inr a' => cases a' <;> exact h⟩
      }
      have hsing : G0.neighborFinset (.inl u) = {.inr (.inl u)} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases z with
        | inl _ => simp [G0]
        | inr z' =>
          cases z' with
          | inl v₁ => simp [G0, V, eq_comm]
          | inr _ => simp [G0]
      have hd1 : G0.degree (.inl u) = 1 := by
        rw [← G0.card_neighborFinset_eq_degree (.inl u), hsing, Finset.card_singleton]
      exact (degree_congr_inst _).trans hd1
    no_dangling_adj := fun _ _ h ↦ h
    mustCover := fun v ↦
      match v with
      | .inl _ => true
      | .inr j => decide (r ≤ j.1)
  }
  refine IsMatchingRealizableRel.of_fintype gad fun α ↦ ?_
  rw [mem_toBitStringRel_iff, hdeg, Finset.mem_Icc]
  set k := Cslib.BitString.weight α
  have hkn : k ≤ n := (Finset.card_filter_le _ _).trans (by simp [n])
  let Ubar : Finset (Fin n) := Finset.univ.filter (fun i ↦ α i = false)
  have hUbar_card : Ubar.card = n - k := by
    have hdisj_U : Disjoint (Finset.univ.filter (fun i : Fin n ↦ α i = true)) Ubar := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      simp [ha1] at ha2
    have hunion_U : (Finset.univ.filter (fun i : Fin n ↦ α i = true)) ∪ Ubar = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ubar]
      cases α i <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj_U
    rw [hunion_U, Finset.card_fin] at hsum
    change n = k + Ubar.card at hsum
    omega
  constructor
  · rintro ⟨hgk, hkf⟩
    let HighV2 : Finset (Fin (n - g)) := Finset.univ.filter (fun j : Fin (n - g) ↦ k - g ≤ j.1)
    have hHigh_card : HighV2.card = n - k := by
      have hbij : HighV2.card = (Finset.Ico (k - g) (n - g)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    let bij : Ubar ≃ HighV2 := Finset.equivOfCardEq (hUbar_card.trans hHigh_card.symm)
    let M : gad.graph.Subgraph := {
      verts := {z | match z with
        | .inl u => α u = true
        | .inr (.inl _) => True
        | .inr (.inr j) => k - g ≤ j.1}
      Adj := fun a b ↦
        match a, b with
        | .inl u, .inr (.inl v₁) => u = v₁ ∧ α u = true
        | .inr (.inl v₁), .inl u => u = v₁ ∧ α u = true
        | .inr (.inl v₁), .inr (.inr j) => ∃ hv : v₁ ∈ Ubar, (bij ⟨v₁, hv⟩).1 = j
        | .inr (.inr j), .inr (.inl v₁) => ∃ hv : v₁ ∈ Ubar, (bij ⟨v₁, hv⟩).1 = j
        | _, _ => False
      adj_sub := fun {a b} h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact False.elim h
          | inr b' =>
            cases b' with
            | inl _ => exact h.1
            | inr _ => exact False.elim h
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact h.1
            | inr b' =>
              cases b' with
              | inl _ => exact False.elim h
              | inr _ => trivial
          | inr _ =>
            cases b with
            | inl _ => exact False.elim h
            | inr b' =>
              cases b' with
              | inl _ => trivial
              | inr _ => exact False.elim h
      edge_vert := fun {a b} h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact False.elim h
          | inr b' =>
            cases b' with
            | inl _ => exact h.2
            | inr _ => exact False.elim h
        | inr a' =>
          cases a' with
          | inl _ => trivial
          | inr _ =>
            cases b with
            | inl _ => exact False.elim h
            | inr b' =>
              cases b' with
              | inl v₁ =>
                obtain ⟨hv, rfl⟩ := h
                exact (Finset.mem_filter.mp (bij ⟨v₁, hv⟩).2).2
              | inr _ => exact False.elim h
      symm := ⟨fun a b h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact h
          | inr b' => cases b' <;> exact h
        | inr a' =>
          cases a' <;> cases b with
          | inl _ => exact h
          | inr b' => cases b' <;> exact h⟩
    }
    refine ⟨M, ?_, fun _ ↦ Iff.rfl, ?_⟩
    · rintro z hz
      cases z with
      | inl u =>
        refine ⟨.inr (.inl u), ⟨rfl, hz⟩, fun q hq ↦ ?_⟩
        cases q with
        | inl _ => exact False.elim hq
        | inr q' =>
          cases q' with
          | inl _ => simp [hq.1]
          | inr _ => exact False.elim hq
      | inr z' =>
        cases z' with
        | inl v₁ =>
          cases hα : α v₁
          · have hvU : v₁ ∈ Ubar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
            refine ⟨.inr (.inr (bij ⟨v₁, hvU⟩).1), ⟨hvU, rfl⟩, fun q hq ↦ ?_⟩
            cases q with
            | inl _ =>
              rcases hq with ⟨rfl, htrue⟩
              simp [hα] at htrue
            | inr q' =>
              cases q' with
              | inl _ => exact False.elim hq
              | inr _ =>
                rcases hq with ⟨_, rfl⟩
                rfl
          · refine ⟨.inl v₁, ⟨rfl, hα⟩, fun q hq ↦ ?_⟩
            cases q with
            | inl _ => simp [hq.1]
            | inr q' =>
              cases q' with
              | inl _ => exact False.elim hq
              | inr _ =>
                rcases hq with ⟨hvU, _⟩
                have := (Finset.mem_filter.mp hvU).2
                simp [hα] at this
        | inr j =>
          have hjH : j ∈ HighV2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          let v_sub := bij.symm ⟨j, hjH⟩
          refine ⟨.inr (.inl v_sub.1), ⟨v_sub.2, by simp [v_sub]⟩, fun q hq ↦ ?_⟩
          cases q with
          | inl _ => exact False.elim hq
          | inr q' =>
            cases q' with
            | inl v' =>
              rcases hq with ⟨hv', hbij_eq⟩
              have hsub_eq : (⟨v', hv'⟩ : Ubar) = v_sub :=
                bij.injective (Subtype.ext (by simpa [v_sub] using hbij_eq))
              exact congrArg (fun t : Ubar ↦ Sum.inr (Sum.inl t.1)) hsub_eq
            | inr _ => exact False.elim hq
    · rintro (v₁ | j) hmc
      · trivial
      · simp only [gad, decide_eq_true_eq] at hmc
        change k - g ≤ j.1
        omega
  · rintro ⟨M, hM, hu, hv⟩
    have hpartner_in_V2 : ∀ v₁ ∈ Ubar,
        ∃ j : Fin (n - g), M.Adj (.inr (.inl v₁)) (.inr (.inr j)) := by
      intro v₁ hv₁
      obtain ⟨w, hw, _⟩ := hM (hv (.inl v₁) rfl)
      cases w with
      | inl u =>
        have huv : u = v₁ := M.adj_sub hw
        subst huv
        have hαt : α u = true := (hu u).mp (M.edge_vert hw.symm)
        have hαf : α u = false := (Finset.mem_filter.mp hv₁).2
        simp [hαt] at hαf
      | inr w' =>
        cases w' with
        | inl _ => exact False.elim (M.adj_sub hw)
        | inr j => exact ⟨j, hw⟩
    choose toV2 htoV2 using hpartner_in_V2
    have htoV2_inj : ∀ v₁ (hv₁ : v₁ ∈ Ubar) v₂ (hv₂ : v₂ ∈ Ubar),
        toV2 v₁ hv₁ = toV2 v₂ hv₂ → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ heq
      have ha₁ := (htoV2 v₁ hv₁).symm
      have ha₂ := heq ▸ (htoV2 v₂ hv₂).symm
      obtain ⟨_, _, huniq⟩ := hM (M.edge_vert ha₁)
      have := (huniq _ ha₁).trans (huniq _ ha₂).symm
      exact Sum.inl.inj (Sum.inr.inj this)
    have hle_ng : Ubar.card ≤ n - g := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset Ubar))
        (t := (Finset.univ : Finset (Fin (n - g))))
        (fun v : Ubar ↦ toV2 v.1 v.2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (htoV2_inj a.1 a.2 b.1 b.2 h))
      simpa using this
    let ReqV2 : Finset (Fin (n - g)) := Finset.univ.filter (fun j : Fin (n - g) ↦ r ≤ j.1)
    have hReq_card : ReqV2.card = n - f := by
      have hbij : ReqV2.card = (Finset.Ico r (n - g)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    have hpartner_in_Ubar : ∀ j ∈ ReqV2,
        ∃ v₁ ∈ Ubar, M.Adj (.inr (.inr j)) (.inr (.inl v₁)) := by
      intro j hj
      have hmc : gad.mustCover (.inr j) = true := by
        simp [gad, (Finset.mem_filter.mp hj).2]
      obtain ⟨w, hw, _⟩ := hM (hv (.inr j) hmc)
      cases w with
      | inl _ => exact False.elim (M.adj_sub hw)
      | inr w' =>
        cases w' with
        | inl v₁ =>
          refine ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hw⟩
          cases hα : α v₁
          · rfl
          · have hu_in : Sum.inl v₁ ∈ M.verts := (hu v₁).mpr hα
            obtain ⟨q, hq, _⟩ := hM hu_in
            have hqv₁ : q = .inr (.inl v₁) := by
              cases q with
              | inl _ => exact False.elim (M.adj_sub hq)
              | inr q' =>
                cases q' with
                | inl v' =>
                  have : v₁ = v' := M.adj_sub hq
                  simp [this]
                | inr _ => exact False.elim (M.adj_sub hq)
            subst hqv₁
            obtain ⟨_, _, huniq⟩ := hM (M.edge_vert hw.symm)
            have heq := (huniq _ hw.symm).trans (huniq _ hq.symm).symm
            simp at heq
        | inr _ => exact False.elim (M.adj_sub hw)
    choose toUbar htoUbar_mem htoUbar_adj using hpartner_in_Ubar
    have hle_Ubar : ReqV2.card ≤ Ubar.card := by
      by_cases hReq_ne : ReqV2.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hReq_ne
        refine Finset.card_le_card_of_injOn
          (fun j ↦ if hj : j ∈ ReqV2 then toUbar j hj else toUbar j₀ hj₀) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe] at hj ⊢
          simpa [hj] using htoUbar_mem j hj
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe] at hj₁ hj₂
          simp only [hj₁, hj₂, ↓reduceDIte] at heq
          have ha₁ := (htoUbar_adj j₁ hj₁).symm
          have ha₂ := heq ▸ (htoUbar_adj j₂ hj₂).symm
          obtain ⟨_, _, huniq⟩ := hM (M.edge_vert ha₁)
          have := (huniq _ ha₁).trans (huniq _ ha₂).symm
          exact Sum.inr.inj (Sum.inr.inj this)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hReq_ne, Finset.card_empty]
        omega
    omega

/-- Explicit paired-vertex matching gadget realizing any parity-interval degree
constraint `{g, g + 2, …, f}` (`g ≤ f ≤ n`, `g % 2 = f % 2`) of arity `n`. -/
theorem IsParityInterval.isMatchingRealizable {D : DegreeConstraint} (hD : D.IsParityInterval) :
    D.IsMatchingRealizable := by
  classical
  rcases hD with ⟨g, f, hgf, hfn, hpar, hdeg⟩
  set n := D.arity
  let r := (f - g) / 2
  have hfg : f = g + 2 * r := by omega
  let V := Fin n ⊕ Fin (n - g)
  let pairedInV2 : Fin (n - g) → Fin (n - g) → Prop :=
    fun j₁ j₂ ↦ j₁ ≠ j₂ ∧ j₁.1 / 2 = j₂.1 / 2 ∧ j₁.1 / 2 < r
  let G0 : SimpleGraph (Fin n ⊕ V) := {
    Adj := fun a b ↦
      match a, b with
      | .inl u, .inr (.inl v₁) => u = v₁
      | .inr (.inl v₁), .inl u => u = v₁
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr j₁), .inr (.inr j₂) => pairedInV2 j₁ j₂
      | _, _ => False
    symm := ⟨fun a b h ↦ by
      cases a with
      | inl _ =>
        cases b with
        | inl _ => exact h
        | inr b' =>
          cases b' with
          | inl _ => exact h
          | inr _ => exact h
      | inr a' =>
        cases a' with
        | inl _ =>
          cases b with
          | inl _ => exact h
          | inr b' => cases b' <;> exact h
        | inr _ =>
          cases b with
          | inl _ => exact h
          | inr b' =>
            cases b' with
            | inl _ => exact h
            | inr _ => exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
    loopless := ⟨fun a h ↦ by
      cases a with
      | inl _ => exact h
      | inr a' =>
        cases a' with
        | inl _ => exact h
        | inr _ => exact h.1 rfl⟩
  }
  let gad : MatchingGadget V n := {
    graph := G0
    deg_dangling_eq_one := fun u ↦ by
      have hsing : G0.neighborFinset (.inl u) = {.inr (.inl u)} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases z with
        | inl _ => simp [G0]
        | inr z' =>
          cases z' with
          | inl v₁ => simp [G0, V, eq_comm]
          | inr _ => simp [G0]
      have hd1 : G0.degree (.inl u) = 1 := by
        rw [← G0.card_neighborFinset_eq_degree (.inl u), hsing, Finset.card_singleton]
      exact (degree_congr_inst _).trans hd1
    no_dangling_adj := fun _ _ h ↦ h
    mustCover := fun _ ↦ true
  }
  refine IsMatchingRealizableRel.of_fintype gad fun α ↦ ?_
  rw [mem_toBitStringRel_iff, hdeg, Finset.mem_filter, Finset.mem_Icc]
  set k := Cslib.BitString.weight α
  have hkn : k ≤ n := (Finset.card_filter_le _ _).trans (by simp [n])
  let Ubar : Finset (Fin n) := Finset.univ.filter (fun i ↦ α i = false)
  have hUbar_card : Ubar.card = n - k := by
    have hdisj_U : Disjoint (Finset.univ.filter (fun i : Fin n ↦ α i = true)) Ubar := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      simp [ha1] at ha2
    have hunion_U : (Finset.univ.filter (fun i : Fin n ↦ α i = true)) ∪ Ubar = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ubar]
      cases α i <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj_U
    rw [hunion_U, Finset.card_fin] at hsum
    change n = k + Ubar.card at hsum
    omega
  constructor
  · rintro ⟨⟨hgk, hkf⟩, hmod⟩
    let t := (k - g) / 2
    have hkg : k - g = 2 * t := by omega
    have htr : t ≤ r := by omega
    let HighV2 : Finset (Fin (n - g)) := Finset.univ.filter (fun j : Fin (n - g) ↦ 2 * t ≤ j.1)
    have hHigh_card : HighV2.card = n - k := by
      have hbij : HighV2.card = (Finset.Ico (2 * t) (n - g)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    let bij : Ubar ≃ HighV2 := Finset.equivOfCardEq (hUbar_card.trans hHigh_card.symm)
    let M : gad.graph.Subgraph := {
      verts := {z | match z with
        | .inl u => α u = true
        | .inr _ => True}
      Adj := fun a b ↦
        match a, b with
        | .inl u, .inr (.inl v₁) => u = v₁ ∧ α u = true
        | .inr (.inl v₁), .inl u => u = v₁ ∧ α u = true
        | .inr (.inl v₁), .inr (.inr j) => ∃ hv : v₁ ∈ Ubar, (bij ⟨v₁, hv⟩).1 = j
        | .inr (.inr j), .inr (.inl v₁) => ∃ hv : v₁ ∈ Ubar, (bij ⟨v₁, hv⟩).1 = j
        | .inr (.inr j₁), .inr (.inr j₂) => j₁ ≠ j₂ ∧ j₁.1 / 2 = j₂.1 / 2 ∧ j₁.1 / 2 < t
        | _, _ => False
      adj_sub := fun {a b} h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact False.elim h
          | inr b' =>
            cases b' with
            | inl _ => exact h.1
            | inr _ => exact False.elim h
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact h.1
            | inr b' =>
              cases b' with
              | inl _ => exact False.elim h
              | inr _ => trivial
          | inr _ =>
            cases b with
            | inl _ => exact False.elim h
            | inr b' =>
              cases b' with
              | inl _ => trivial
              | inr _ => exact ⟨h.1, h.2.1, lt_of_lt_of_le h.2.2 htr⟩
      edge_vert := fun {a b} h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact False.elim h
          | inr b' =>
            cases b' with
            | inl _ => exact h.2
            | inr _ => exact False.elim h
        | inr _ => trivial
      symm := ⟨fun a b h ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact h
          | inr b' => cases b' <;> exact h
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact h
            | inr b' => cases b' <;> exact h
          | inr _ =>
            cases b with
            | inl _ => exact h
            | inr b' =>
              cases b' with
              | inl _ => exact h
              | inr _ => exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
    }
    refine ⟨M, ?_, fun _ ↦ Iff.rfl, fun _ _ ↦ trivial⟩
    rintro z hz
    cases z with
    | inl u =>
      refine ⟨.inr (.inl u), ⟨rfl, hz⟩, fun q hq ↦ ?_⟩
      cases q with
      | inl _ => exact False.elim hq
      | inr q' =>
        cases q' with
        | inl _ => simp [hq.1]
        | inr _ => exact False.elim hq
    | inr z' =>
      cases z' with
      | inl v₁ =>
        cases hα : α v₁
        · have hvU : v₁ ∈ Ubar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
          refine ⟨.inr (.inr (bij ⟨v₁, hvU⟩).1), ⟨hvU, rfl⟩, fun q hq ↦ ?_⟩
          cases q with
          | inl _ =>
            rcases hq with ⟨rfl, htrue⟩
            simp [hα] at htrue
          | inr q' =>
            cases q' with
            | inl _ => exact False.elim hq
            | inr _ =>
              rcases hq with ⟨_, rfl⟩
              rfl
        · refine ⟨.inl v₁, ⟨rfl, hα⟩, fun q hq ↦ ?_⟩
          cases q with
          | inl _ => simp [hq.1]
          | inr q' =>
            cases q' with
            | inl _ => exact False.elim hq
            | inr _ =>
              rcases hq with ⟨hvU, _⟩
              have := (Finset.mem_filter.mp hvU).2
              simp [hα] at this
      | inr j =>
        by_cases hlt : j.1 < 2 * t
        · let mate : Fin (n - g) :=
            if hp : j.1 % 2 = 0 then ⟨j.1 + 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
          have hpair : j ≠ mate ∧ j.1 / 2 = mate.1 / 2 ∧ j.1 / 2 < t := by
            by_cases hp : j.1 % 2 = 0 <;>
              simp only [mate, hp, ↓reduceDIte, ne_eq, Fin.ext_iff] <;> omega
          refine ⟨.inr (.inr mate), hpair, fun q hq ↦ ?_⟩
          cases q with
          | inl _ => exact False.elim hq
          | inr q' =>
            cases q' with
            | inl v₁ =>
              rcases hq with ⟨hv, hbij_eq⟩
              have hge := (Finset.mem_filter.mp (bij ⟨v₁, hv⟩).2).2
              rw [hbij_eq] at hge
              omega
            | inr j' =>
              rcases hq with ⟨hnej', hdiv, _⟩
              have hneq_val : j.1 ≠ j'.1 := fun h ↦ hnej' (Fin.ext h)
              have hj'_eq : j' = mate := by
                ext
                by_cases hp : j.1 % 2 = 0 <;> simp only [mate, hp, ↓reduceDIte] <;> omega
              simp [hj'_eq]
        · have hjH : j ∈ HighV2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          let v_sub := bij.symm ⟨j, hjH⟩
          refine ⟨.inr (.inl v_sub.1), ⟨v_sub.2, by simp [v_sub]⟩, fun q hq ↦ ?_⟩
          cases q with
          | inl _ => exact False.elim hq
          | inr q' =>
            cases q' with
            | inl v' =>
              rcases hq with ⟨hv', hbij_eq⟩
              have hsub_eq : (⟨v', hv'⟩ : Ubar) = v_sub :=
                bij.injective (Subtype.ext (by simpa [v_sub] using hbij_eq))
              exact congrArg (fun x : Ubar ↦ Sum.inr (Sum.inl x.1)) hsub_eq
            | inr _ =>
              rcases hq with ⟨_, _, hdiv_lt⟩
              omega
  · rintro ⟨M, hM, hu, hv⟩
    let InV2 : Finset (Fin (n - g)) :=
      Finset.univ.filter (fun j : Fin (n - g) ↦
        ∃ j' : Fin (n - g), M.Adj (.inr (.inr j)) (.inr (.inr j')))
    let ToV1 : Finset (Fin (n - g)) :=
      Finset.univ.filter (fun j : Fin (n - g) ↦
        ∃ v₁ : Fin n, M.Adj (.inr (.inr j)) (.inr (.inl v₁)))
    have hpart_V2 : InV2.card + ToV1.card = n - g := by
      have hdisj : Disjoint InV2 ToV1 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨j', haj'⟩ := (Finset.mem_filter.mp hj1).2
        obtain ⟨v₁, hav₁⟩ := (Finset.mem_filter.mp hj2).2
        obtain ⟨_, _, huniq⟩ := hM (hv (.inr j) rfl)
        have := (huniq _ haj').trans (huniq _ hav₁).symm
        simp at this
      have hunion : InV2 ∪ ToV1 = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        obtain ⟨w, hw, _⟩ := hM (hv (.inr j) rfl)
        cases w with
        | inl _ => exact False.elim (M.adj_sub hw)
        | inr w' =>
          cases w' with
          | inl v₁ => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₁, hw⟩)
          | inr j' => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hw⟩)
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at this
      exact this.symm
    have hToV1_card : ToV1.card = Ubar.card := by
      have hv_to_j : ∀ v₁ ∈ Ubar, ∃ j ∈ ToV1, M.Adj (.inr (.inl v₁)) (.inr (.inr j)) := by
        intro v₁ hv₁
        obtain ⟨w, hw, _⟩ := hM (hv (.inl v₁) rfl)
        cases w with
        | inl u =>
          have huv : u = v₁ := M.adj_sub hw
          subst huv
          have h1 := (hu u).mp (M.edge_vert hw.symm)
          have h2 := (Finset.mem_filter.mp hv₁).2
          simp [h1] at h2
        | inr w' =>
          cases w' with
          | inl _ => exact False.elim (M.adj_sub hw)
          | inr j =>
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₁, hw.symm⟩, hw⟩
      choose f_vj hf_mem hf_adj using hv_to_j
      refine (Finset.card_bij (fun v hv ↦ f_vj v hv) (fun v hv ↦ hf_mem v hv) ?_ ?_).symm
      · intro v₁ hv₁ v₂ hv₂ heq
        have ha₁ := (hf_adj v₁ hv₁).symm
        have ha₂ := heq ▸ (hf_adj v₂ hv₂).symm
        obtain ⟨_, _, huniq⟩ := hM (M.edge_vert ha₁)
        have := (huniq _ ha₁).trans (huniq _ ha₂).symm
        exact Sum.inl.inj (Sum.inr.inj this)
      · intro j hj
        obtain ⟨v₁, hav₁⟩ := (Finset.mem_filter.mp hj).2
        have hv₁U : v₁ ∈ Ubar := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases hα : α v₁
          · rfl
          · obtain ⟨q, hq, _⟩ := hM ((hu v₁).mpr hα)
            have hqv : q = .inr (.inl v₁) := by
              cases q with
              | inl _ => exact False.elim (M.adj_sub hq)
              | inr q' =>
                cases q' with
                | inl v' =>
                  have : v₁ = v' := M.adj_sub hq
                  simp [this]
                | inr _ => exact False.elim (M.adj_sub hq)
            subst hqv
            obtain ⟨_, _, huniq⟩ := hM (hv (.inl v₁) rfl)
            have := (huniq _ hav₁.symm).trans (huniq _ hq.symm).symm
            simp at this
        refine ⟨v₁, hv₁U, ?_⟩
        obtain ⟨_, _, huniq⟩ := hM (hv (.inl v₁) rfl)
        have := (huniq _ (hf_adj v₁ hv₁U)).trans (huniq _ hav₁.symm).symm
        exact Sum.inr.inj (Sum.inr.inj this)
    have hInV2_le : InV2.card ≤ 2 * r := by
      have hsub : InV2 ⊆ Finset.univ.filter (fun j : Fin (n - g) ↦ j.1 < 2 * r) := by
        intro j hj
        obtain ⟨j', haj'⟩ := (Finset.mem_filter.mp hj).2
        have hp : pairedInV2 j j' := M.adj_sub haj'
        have := hp.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hle_2r : (Finset.univ.filter (fun j : Fin (n - g) ↦ j.1 < 2 * r)).card ≤
          (Finset.range (2 * r)).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h)
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
      exact (Finset.card_le_card hsub).trans (hle_2r.trans (by simp))
    let M_V2 : SimpleGraph InV2 := {
      Adj := fun a b ↦ M.Adj (.inr (.inr a.1)) (.inr (.inr b.1))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ gad.graph.loopless.irrefl _ (M.adj_sub h)⟩
    }
    have hM_V2_deg1 : ∀ x : InV2, M_V2.degree x = 1 := by
      rintro ⟨j, hj⟩
      obtain ⟨j', haj'⟩ := (Finset.mem_filter.mp hj).2
      have hj'_mem : j' ∈ InV2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, haj'.symm⟩
      have hsing : M_V2.neighborFinset ⟨j, hj⟩ = {⟨j', hj'_mem⟩} := by
        ext ⟨q, hq⟩
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ haj'⟩
        obtain ⟨_, _, huniq⟩ := hM (hv (.inr j) rfl)
        have := (huniq _ h).trans (huniq _ haj').symm
        exact Sum.inr.inj (Sum.inr.inj this)
      rw [← M_V2.card_neighborFinset_eq_degree ⟨j, hj⟩, hsing, Finset.card_singleton]
    have heven_InV2 : Even InV2.card := by
      have hodd_set : (Finset.univ.filter (fun x : InV2 ↦ Odd (M_V2.degree x))) = Finset.univ := by
        ext x; simp [hM_V2_deg1 x]
      have hev := M_V2.even_card_odd_degree_vertices
      rw [hodd_set, Finset.card_univ, Fintype.card_coe] at hev
      exact hev
    obtain ⟨m_ev, hm_ev⟩ := heven_InV2
    omega

/-- A degree constraint `D` with gaps of length at most `1` is matching realizable if and only if
all of its gaps have the same length (`0` or `1`). -/
theorem isMatchingRealizable_iff_same_gap {D : DegreeConstraint} (hmax : D.HasMaxGapLeOne) :
    D.IsMatchingRealizable ↔
      ((∀ k, D.HasGap k → k = 0) ∨ (∀ k, D.HasGap k → k = 1)) := by
  rw [same_gap_iff_isInterval_or_isParityInterval hmax]
  constructor
  · intro hreal
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnotI, hnotP⟩
    have hex0 : ∃ q, D.HasGapAt 0 q := by
      by_contra hno0
      push Not at hno0
      apply hnotP
      refine isParityInterval_of_hasMaxGapLeOne_of_forall_hasGap_eq_one hmax fun k hk ↦ ?_
      have hle := hmax k hk
      rcases hk with ⟨q, hq⟩
      by_cases hk0 : k = 0
      · subst hk0; exact False.elim (hno0 q hq)
      · omega
    have hex1 : ∃ p, D.HasGapAt 1 p := by
      by_contra hno1
      push Not at hno1
      apply hnotI
      refine isInterval_of_forall_hasGap_eq_zero fun k hk ↦ ?_
      have hle := hmax k hk
      rcases hk with ⟨p, hp⟩
      by_cases hk1 : k = 1
      · subst hk1; exact False.elim (hno1 p hp)
      · omega
    obtain ⟨q, hq, hq1, _⟩ := hex0
    obtain ⟨p, hp, hp2_raw, hp_miss⟩ := hex1
    have hp2 : p + 2 ∈ D.degrees := by simpa using hp2_raw
    have hp1_not : p + 1 ∉ D.degrees := hp_miss 1 le_rfl le_rfl
    have hno2 := (hasMaxGapLeOne_iff_no_double_hole D).mp hmax
    have hex_triple : ∃ a, a ∈ D.degrees ∧ a + 3 ∈ D.degrees ∧
        ((a + 1 ∈ D.degrees ∧ a + 2 ∉ D.degrees) ∨
         (a + 1 ∉ D.degrees ∧ a + 2 ∈ D.degrees)) := by
      by_cases hqp : q < p + 1
      · have hqp' : q ≤ p := by omega
        let Pairs := D.degrees.filter (fun r ↦ r ≤ p ∧ r + 1 ∈ D.degrees)
        have hPne : Pairs.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqp', hq1⟩⟩
        let a := Pairs.max' hPne
        obtain ⟨haD, hap, ha1D⟩ := Finset.mem_filter.mp (Finset.max'_mem Pairs hPne)
        have ha2_not : a + 2 ∉ D.degrees := by
          intro ha2D
          have hap1 : a + 1 ≤ p := by
            by_contra hgt
            have : a + 1 = p + 1 := by omega
            exact hp1_not (this ▸ ha1D)
          have := Finset.le_max' Pairs (a + 1) (Finset.mem_filter.mpr ⟨ha1D, hap1, ha2D⟩)
          omega
        have ha3D : a + 3 ∈ D.degrees := by
          by_cases heq : a = p
          · exact False.elim (hp1_not (heq ▸ ha1D))
          · have ha3_le : a + 3 ≤ p + 2 := by omega
            rcases eq_or_lt_of_le ha3_le with heq3 | hlt3
            · exact heq3.symm ▸ hp2
            · rcases hno2 a haD (p + 2) hp2 (a + 2) (by omega) (by omega) with h2 | h3
              · exact False.elim (ha2_not h2)
              · exact h3
        exact ⟨a, haD, ha3D, Or.inl ⟨ha1D, ha2_not⟩⟩
      · have hpq : p + 2 ≤ q := by
          by_contra hlt
          have : q = p + 1 := by omega
          exact hp1_not (this ▸ hq)
        let Pairs := D.degrees.filter (fun b ↦ p + 2 ≤ b ∧ b + 1 ∈ D.degrees)
        have hPne : Pairs.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hpq, hq1⟩⟩
        let b := Pairs.min' hPne
        obtain ⟨hbD, hpb, hb1D⟩ := Finset.mem_filter.mp (Finset.min'_mem Pairs hPne)
        have hb1_not : b - 1 ∉ D.degrees := by
          intro hbm1
          by_cases heq : b = p + 2
          · have : b - 1 = p + 1 := by omega
            exact hp1_not (this ▸ hbm1)
          · have hge : p + 2 ≤ b - 1 := by omega
            have hbm1_1 : b - 1 + 1 = b := by omega
            have hb_mem' : b - 1 + 1 ∈ D.degrees := by rw [hbm1_1]; exact hbD
            have := Finset.min'_le Pairs (b - 1)
              (Finset.mem_filter.mpr ⟨hbm1, hge, hb_mem'⟩)
            omega
        have hb2D : b - 2 ∈ D.degrees := by
          by_cases heq : b = p + 2
          · have : b - 2 = p := by omega
            exact this.symm ▸ hp
          · rcases hno2 p hp b hbD (b - 2) (by omega) (by omega) with h2 | h1
            · exact h2
            · have : b - 2 + 1 = b - 1 := by omega
              exact False.elim (hb1_not (this ▸ h1))
        refine ⟨b - 2, hb2D, ?_, Or.inr ⟨?_, ?_⟩⟩
        · have : b - 2 + 3 = b + 1 := by omega
          rwa [this]
        · have : b - 2 + 1 = b - 1 := by omega
          rwa [this]
        · have : b - 2 + 2 = b := by omega
          rwa [this]
    obtain ⟨a, haD, ha3D, hholes⟩ := hex_triple
    have ha3_le : a + 3 ≤ D.arity := D.degrees_subset (a + 3) ha3D
    let α₁ := canonicalBitString D.arity a
    let α₂ := canonicalBitString D.arity (a + 3)
    have hα₁ : α₁ ∈ D.toBitStringRel := by
      rw [mem_toBitStringRel_iff, weight_canonicalBitString (by omega)]
      exact haD
    have hα₂ : α₂ ∈ D.toBitStringRel := by
      rw [mem_toBitStringRel_iff, weight_canonicalBitString ha3_le]
      exact ha3D
    obtain ⟨parts, hcard, hdisj, hunion, hflip⟩ := hreal.exists_singleton_pair_partition hα₁ hα₂
    let i₀ : Fin D.arity := ⟨a, by omega⟩
    let i₁ : Fin D.arity := ⟨a + 1, by omega⟩
    let i₂ : Fin D.arity := ⟨a + 2, by omega⟩
    have hI_eq : Finset.univ.filter (fun u : Fin D.arity ↦ α₁ u ≠ α₂ u) = {i₀, i₁, i₂} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, α₁, α₂, canonicalBitString, Fin.ext_iff, i₀, i₁, i₂]
      by_cases hlt1 : u.1 < a
      · have hlt2 : u.1 < a + 3 := by omega
        simp [hlt1, hlt2]; omega
      · by_cases hlt2 : u.1 < a + 3
        · simp [hlt1, hlt2]; omega
        · simp [hlt1, hlt2]; omega
    have hI_card : (parts.biUnion id).card = 3 := by
      rw [hunion, hI_eq]
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
      have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hex_sing : ∃ B ∈ parts, B.card = 1 := by
      by_contra hall2
      push Not at hall2
      have hcard_sum : (parts.biUnion id).card = ∑ B ∈ parts, B.card :=
        Finset.card_biUnion hdisj
      have hall_eq2 : ∀ B ∈ parts, B.card = 2 := by
        intro B hBp
        rcases hcard B hBp with hc1 | hc2
        · exact False.elim (hall2 B hBp hc1)
        · exact hc2
      have hsum2 : ∑ B ∈ parts, B.card = 2 * parts.card := by
        rw [Finset.sum_congr rfl hall_eq2, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    obtain ⟨B, hBp, hB1⟩ := hex_sing
    obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hB1
    have hu₀_in : u₀ ∈ ({i₀, i₁, i₂} : Finset (Fin D.arity)) := by
      rw [← hI_eq, ← hunion]
      exact Finset.mem_biUnion.mpr ⟨{u₀}, hBp, Finset.mem_singleton_self u₀⟩
    have hα₁_u₀ : α₁ u₀ = false := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_in
      rcases hu₀_in with rfl | rfl | rfl <;> simp [α₁, canonicalBitString, i₀, i₁, i₂]
    have hα₂_u₀ : α₂ u₀ = true := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_in
      rcases hu₀_in with rfl | rfl | rfl <;> simp [α₂, canonicalBitString, i₀, i₁, i₂]
    have hboth := hflip {{u₀}} (Finset.singleton_subset_iff.mpr hBp)
    simp only [Finset.singleton_biUnion, id_eq] at hboth
    have hfl1 := hboth.1
    have hfl2 := hboth.2
    rw [mem_toBitStringRel_iff] at hfl1 hfl2
    have hw1 : Cslib.BitString.weight (Cslib.BitString.flipOn {u₀} α₁) = a + 1 := by
      have hupd : Cslib.BitString.flipOn {u₀} α₁ = Function.update α₁ u₀ true := by
        ext j; by_cases hj : j = u₀ <;> simp [Cslib.BitString.flipOn, hj, hα₁_u₀]
      rw [hupd, Cslib.BitString.weight_update_true hα₁_u₀,
        weight_canonicalBitString (by omega)]
    have hw2 : Cslib.BitString.weight (Cslib.BitString.flipOn {u₀} α₂) = a + 2 := by
      have hupd : Cslib.BitString.flipOn {u₀} α₂ = Function.update α₂ u₀ false := by
        ext j; by_cases hj : j = u₀ <;> simp [Cslib.BitString.flipOn, hj, hα₂_u₀]
      have := Cslib.BitString.weight_update_false hα₂_u₀
      rw [hupd, weight_canonicalBitString ha3_le] at *
      omega
    rw [hw1] at hfl1
    rw [hw2] at hfl2
    rcases hholes with ⟨_, ha2_not⟩ | ⟨ha1_not, _⟩
    · exact ha2_not hfl2
    · exact ha1_not hfl1
  · rintro (hI | hP)
    · exact hI.isMatchingRealizable
    · exact hP.isMatchingRealizable

/-- **Characterization of Matching-Realizable Degree Constraints**: an arbitrary degree constraint
`D` (with no a priori gap bound) is matching realizable if and only if `D` is an interval or a
parity interval. -/
theorem isMatchingRealizable_iff_isInterval_or_isParityInterval (D : DegreeConstraint) :
    D.IsMatchingRealizable ↔ (D.IsInterval ∨ D.IsParityInterval) := by
  constructor
  · intro hreal
    have hne : D.toBitStringRel.Nonempty := by
      obtain ⟨d, hd⟩ := D.nonempty
      exact ⟨canonicalBitString D.arity d,
        by rw [mem_toBitStringRel_iff, weight_canonicalBitString (D.degrees_subset d hd)]; exact hd⟩
    have hmax : D.HasMaxGapLeOne :=
      (D.isDeltaMatroid_toBitStringRel_iff).mp (hreal.isDeltaMatroid hne)
    exact (D.same_gap_iff_isInterval_or_isParityInterval hmax).mp
      ((isMatchingRealizable_iff_same_gap hmax).mp hreal)
  · rintro (hI | hP)
    · exact hI.isMatchingRealizable
    · exact hP.isMatchingRealizable

end DegreeConstraint

end CslibFrontier
