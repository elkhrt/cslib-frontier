/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `T`-Layered Label Cover Hardness

This module defines path-transitive `T`-Layered Label Cover (`LayeredInstance`) and proves that for
every fixed `T ≥ 2` and every target pairwise soundness `η ∈ (0, 1)`, distinguishing fully
satisfiable `T`-Layered Label Cover instances from instances whose pairwise layer value is at most
`η` between every pair of layers `t₁ < t₂` is NP-hard.

The reduction lifts a binary `GapTwoCSP` instance through the bipartite incidence Label Cover
construction (`LabelCoverIncidence.reduce`) and applies the `(T - 1)k`-fold layered parallel
repetition construction `mkLayered` (Dinur–Guruswami–Khot–Regev), combining completeness
preservation, Raz–Holenstein parallel repetition soundness on every layer pair `t₁ < t₂`, and
native multi-tape polynomial-time computability.

## Main definitions

* `CslibFrontier.PCP.LayeredLabelCover.TransitiveProj`: transitive family of
  projection maps `π_{t₁, t₂} : L t₁ → L t₂` across `T` layers.
* `CslibFrontier.PCP.LayeredLabelCover.LayeredPath` and
  `CslibFrontier.PCP.LayeredLabelCover.LayeredInstance`: path-transitive `T`-Layered
  Label Cover instances.
* `CslibFrontier.PCP.LayeredLabelCover.GapLayeredLabelCover`: promise gap problem
  separating fully satisfiable instances from those with pairwise layer value at most `η`.
* `CslibFrontier.PCP.LayeredLabelCover.mkLayered`: polynomial-time layered parallel
  repetition construction.

## Main results

* `CslibFrontier.PCP.LayeredLabelCover.satisfiable_mkLayered`: completeness preservation.
* `CslibFrontier.PCP.LayeredLabelCover.pairSatFrac_mkLayered_le`: pairwise soundness
  bound for every pair of layers `t₁ < t₂`.
* `CslibFrontier.PCP.LayeredLabelCover.isPolyTime_mkLayered`: native multi-tape
  polynomial-time certificate.
* `CslibFrontier.PCP.LayeredLabelCover.GapLayeredLabelCover_npHard_pow` and
  `CslibFrontier.PCP.LayeredLabelCover.exists_GapLayeredLabelCover_npHard`: NP-hardness
  of `T`-Layered Label Cover with arbitrarily small constant pairwise soundness.
-/

public section

namespace CslibFrontier.PCP.LayeredLabelCover

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Encoded.LabelCoverRepetition
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Path-Transitive `T`-Layered Label Cover -/

/-- A transitive projection family across `T` layers with alphabets `L : Fin T → Type`. -/
@[ext]
structure TransitiveProj (T : ℕ) (L : Fin T → Type) where
  /-- Projection map `π_{t₁, t₂} : L t₁ → L t₂` for each pair `t₁ < t₂`. -/
  map : ∀ (t₁ t₂ : Fin T), t₁ < t₂ → L t₁ → L t₂
  /-- Transitivity along paths: `π_{t₂, t₃} ∘ π_{t₁, t₂} = π_{t₁, t₃}`. -/
  comp : ∀ (t₁ t₂ t₃ : Fin T) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (x : L t₁),
    map t₂ t₃ h23 (map t₁ t₂ h12 x) = map t₁ t₃ (h12.trans h23) x

instance instFiniteTransitiveProj (T : ℕ) (L : Fin T → Type) [∀ t, Finite (L t)] :
    Finite (TransitiveProj T L) :=
  Finite.of_injective TransitiveProj.map fun _ _ h ↦ TransitiveProj.ext h

/-- One path in a `T`-Layered Label Cover instance: one vertex per layer together with a
transitive family of projections between all pairs `t₁ < t₂`. -/
@[ext]
structure LayeredPath (T : ℕ) (L : Fin T → Type) where
  /-- Layer-`t` vertex index on this path. -/
  v : Fin T → ℕ
  /-- Transitive family of projections along this path. -/
  proj : TransitiveProj T L

/-- A `T`-Layered Label Cover instance given as a finite list (multiset) of transitive paths. -/
abbrev LayeredInstance (T : ℕ) (L : Fin T → Type) := List (LayeredPath T L)

/-- Framing bit-string encoding for a `Fin m → α` table as `List.ofFn`. -/
private noncomputable def encFinFun (m : ℕ) {α : Type} (enc : α ↪ List Bool) :
    (Fin m → α) ↪ List Bool where
  toFun f := encList enc (List.ofFn f)
  inj' := fun _ _ h ↦ List.ofFn_injective ((encList enc).injective h)

/-- Framing bit-string encoding for a `LayeredPath T L` (for fixed `T` and finite alphabets `L`). -/
noncomputable def encLayeredPath (T : ℕ) (L : Fin T → Type) [∀ t, Finite (L t)] :
    LayeredPath T L ↪ List Bool where
  toFun p := encPair (encFinFun T encUnary) (encFinite (TransitiveProj T L))
    (p.v, p.proj)
  inj' := fun p₁ p₂ h ↦ by
    have hp := (encPair _ _).injective h
    exact LayeredPath.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Framing bit-string encoding for a `LayeredInstance T L`. -/
noncomputable abbrev encLayeredInstance (T : ℕ) (L : Fin T → Type) [∀ t, Finite (L t)] :
    LayeredInstance T L ↪ List Bool :=
  encList (encLayeredPath T L)

private lemma isPolyTime_listGetD_const {α : Type} (enc : α ↪ List Bool) (d : α) :
    ∀ n : ℕ, ComputableInPolyTime (fun l : List α ↦ l.getD n d) (encList enc) enc
  | 0 => (ComputableInPolyTime.headD d).of_enc_eq fun l ↦ by cases l <;> rfl
  | n + 1 => ((isPolyTime_listGetD_const enc d n).comp
      (ComputableInPolyTime.listTail enc)).of_enc_eq fun l ↦ by cases l <;> rfl

/-- Extracting the layer-`t` vertex index (in unary) from an encoded `LayeredPath` is
polynomial-time. -/
theorem isPolyTime_layeredPath_v (T : ℕ) (L : Fin T → Type) [∀ t, Finite (L t)] (t : Fin T) :
    ComputableInPolyTime (fun p : LayeredPath T L ↦ p.v t) (encLayeredPath T L) encUnary := by
  have hpair : ComputableInPolyTime (fun p : LayeredPath T L ↦ (p.v, p.proj))
      (encLayeredPath T L) (encPair (encFinFun T encUnary) (encFinite (TransitiveProj T L))) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hlist : ComputableInPolyTime (fun p : LayeredPath T L ↦ List.ofFn p.v)
      (encLayeredPath T L) (encList encUnary) :=
    (ComputableInPolyTime.of_eq fun _ ↦ rfl).comp
      ((ComputableInPolyTime.fst _ _).comp hpair)
  exact ((isPolyTime_listGetD_const encUnary 0 t.1).comp hlist).of_enc_eq fun p ↦ by
    simp [List.getD_eq_getElem?_getD]

/-- Extracting the finite transitive projection family from an encoded `LayeredPath` is
polynomial-time. -/
theorem isPolyTime_layeredPath_proj (T : ℕ) (L : Fin T → Type) [∀ t, Finite (L t)] :
    ComputableInPolyTime (fun p : LayeredPath T L ↦ p.proj)
      (encLayeredPath T L) (encFinite (TransitiveProj T L)) := by
  have hpair : ComputableInPolyTime (fun p : LayeredPath T L ↦ (p.v, p.proj))
      (encLayeredPath T L) (encPair (encFinFun T encUnary) (encFinite (TransitiveProj T L))) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.snd _ _).comp hpair

namespace LayeredInstance

variable {T : ℕ} {L : Fin T → Type}

/-- Full satisfiability of a `T`-Layered Label Cover instance: one labeling per layer satisfying
every projection on every path. -/
@[expose] def Satisfiable (H : LayeredInstance T L) : Prop :=
  ∃ σ : ∀ t : Fin T, ℕ → L t,
    ∀ p ∈ H, ∀ (t₁ t₂ : Fin T) (h : t₁ < t₂),
      p.proj.map t₁ t₂ h (σ t₁ (p.v t₁)) = σ t₂ (p.v t₂)

/-- Fraction of paths on which `(σ₁, σ₂)` satisfies the `(t₁, t₂)` projection (`1` if `H = []`). -/
@[expose] noncomputable def pairSatFrac [∀ t, DecidableEq (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂) : ℝ :=
  if H.isEmpty then 1
  else (H.countP (fun p ↦ decide (p.proj.map t₁ t₂ h (σ₁ (p.v t₁)) = σ₂ (p.v t₂))) : ℝ) / H.length

theorem pairSatFrac_nonneg [∀ t, DecidableEq (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂) :
    0 ≤ H.pairSatFrac h σ₁ σ₂ := by
  unfold pairSatFrac; split_ifs <;> positivity

theorem pairSatFrac_le_one [∀ t, DecidableEq (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂) :
    H.pairSatFrac h σ₁ σ₂ ≤ 1 := by
  unfold pairSatFrac
  split_ifs with he
  · exact le_rfl
  · have hpos : (0 : ℝ) < H.length :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp (by simpa using he)))
    rw [div_le_one hpos]
    exact_mod_cast List.countP_le_length

/-- Maximum fraction of constraints between layers `t₁` and `t₂` satisfiable by any pair of
labelings. -/
@[expose] noncomputable def layerVal [∀ t, DecidableEq (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) : ℝ :=
  sSup (Set.range fun σ : (ℕ → L t₁) × (ℕ → L t₂) ↦ H.pairSatFrac h σ.1 σ.2)

theorem pairSatFrac_le_layerVal [∀ t, DecidableEq (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂) :
    H.pairSatFrac h σ₁ σ₂ ≤ H.layerVal h := by
  refine le_csSup ?_ ⟨(σ₁, σ₂), rfl⟩
  exact ⟨1, by rintro _ ⟨σ, rfl⟩; exact H.pairSatFrac_le_one h σ.1 σ.2⟩

theorem layerVal_le_iff [∀ t, DecidableEq (L t)] [∀ t, Nonempty (L t)] (H : LayeredInstance T L)
    {t₁ t₂ : Fin T} (h : t₁ < t₂) {η : ℝ} :
    H.layerVal h ≤ η ↔ ∀ (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂), H.pairSatFrac h σ₁ σ₂ ≤ η := by
  constructor
  · intro hle σ₁ σ₂; exact (H.pairSatFrac_le_layerVal h σ₁ σ₂).trans hle
  · intro hall
    refine csSup_le ⟨_, ⟨(fun _ ↦ Classical.arbitrary _, fun _ ↦ Classical.arbitrary _), rfl⟩⟩
      (by rintro _ ⟨⟨σ₁, σ₂⟩, rfl⟩; exact hall σ₁ σ₂)

end LayeredInstance

/-! ### Dinur–Guruswami–Khot–Regev Construction `mkLayered` -/

/-- Layer-`t` alphabet of the `(T - 1)k`-fold layered parallel repetition of a `(β → γ)`
Label Cover instance: `t · k` right labels (`γ`) and `(T - 1 - t) · k` left labels (`β`). -/
abbrev LayerAlpha (β γ : Type) (T k : ℕ) (t : Fin T) : Type :=
  (Fin (t.1 * k) → γ) × (Fin ((T - 1 - t.1) * k) → β)

/-- Projection family induced by an `((T - 1) * k)`-tuple of edge constraints `c`. -/
@[expose] def layerProjOfConstraints {β γ : Type} (T k : ℕ)
    (c : Fin ((T - 1) * k) → β → γ) : TransitiveProj T (LayerAlpha β γ T k) where
  map t₁ t₂ h a :=
    (fun i ↦
      if hi : i.1 < t₁.1 * k then a.1 ⟨i.1, hi⟩
      else
        have h1 : i.1 < (T - 1) * k :=
          lt_of_lt_of_le i.2 (Nat.mul_le_mul_right k (Nat.le_sub_one_of_lt t₂.2))
        have h2 : i.1 - t₁.1 * k < (T - 1 - t₁.1) * k := by
          have hsub : (T - 1 - t₁.1) * k = (T - 1) * k - t₁.1 * k := Nat.sub_mul _ _ _
          omega
        c ⟨i.1, h1⟩ (a.2 ⟨i.1 - t₁.1 * k, h2⟩),
     fun j ↦
      have h3 : (t₂.1 - t₁.1) * k + j.1 < (T - 1 - t₁.1) * k := by
        have := j.2; have := t₂.2; have hlt : t₁.1 < t₂.1 := h
        have hadd : (t₂.1 - t₁.1) * k + (T - 1 - t₂.1) * k = (T - 1 - t₁.1) * k := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      a.2 ⟨(t₂.1 - t₁.1) * k + j.1, h3⟩)
  comp t₁ t₂ t₃ h12 h23 a := by
    apply Prod.ext
    · funext i
      by_cases hi1 : i.1 < t₁.1 * k
      · have hi2 : i.1 < t₂.1 * k := lt_of_lt_of_le hi1 (Nat.mul_le_mul_right k (le_of_lt h12))
        simp [hi1, hi2]
      · by_cases hi2 : i.1 < t₂.1 * k
        · simp [hi1, hi2]
        · simp only [hi1, hi2, ↓reduceDIte]
          congr 1
          apply congrArg a.2
          apply Fin.ext
          dsimp only
          have hmul : (t₂.1 - t₁.1) * k = t₂.1 * k - t₁.1 * k := Nat.sub_mul _ _ _
          have hle1 : t₁.1 * k ≤ t₂.1 * k := Nat.mul_le_mul_right k (le_of_lt h12)
          omega
    · funext j
      apply congrArg a.2
      apply Fin.ext
      have hadd : (t₂.1 - t₁.1) * k + (t₃.1 - t₂.1) * k = (t₃.1 - t₁.1) * k := by
        rw [← Nat.add_mul]; congr 1
        have : t₁.1 < t₂.1 := h12
        have : t₂.1 < t₃.1 := h23
        omega
      dsimp only
      omega

/-- Layer-`t` vertex code induced by an `((T - 1) * k)`-tuple of edges `p`. -/
@[expose] def layerVertexOfEdges {β γ : Type} (T k : ℕ)
    (p : Fin ((T - 1) * k) → Edge (β → γ)) (t : Fin T) : ℕ :=
  Nat.pair
    (tupleCode (t.1 * k) fun i ↦
      (p ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right k (by have := t.2; omega))⟩).dst)
    (tupleCode ((T - 1 - t.1) * k) fun j ↦
      (p ⟨t.1 * k + j.1, by
        have := j.2; have := t.2
        have hadd : t.1 * k + (T - 1 - t.1) * k = (T - 1) * k := by
          rw [← Nat.add_mul]; congr 1; omega
        omega⟩).src)

/-- Build a single `LayeredPath` from an `((T - 1) * k)`-tuple of edges of `g`. -/
@[expose] def mkLayeredPath {β γ : Type} (T k : ℕ)
    (p : Fin ((T - 1) * k) → Edge (β → γ)) : LayeredPath T (LayerAlpha β γ T k) where
  v := layerVertexOfEdges T k p
  proj := layerProjOfConstraints T k fun i ↦ (p i).constraint

/-- Construct a `T`-Layered Label Cover instance from a Label Cover graph `g : Graph (β → γ)`. -/
@[expose] def mkLayered {β γ : Type} (T k : ℕ) (g : Graph (β → γ)) :
    LayeredInstance T (LayerAlpha β γ T k) :=
  (tuples ((T - 1) * k) g.edges).map (mkLayeredPath T k)

/-- **Completeness**: if `g` is satisfiable as a Label Cover instance, then `mkLayered T k g` is
fully satisfiable across all `T` layers. -/
theorem satisfiable_mkLayered {β γ : Type} [DecidableEq γ] (T k : ℕ) {g : Graph (β → γ)}
    (hsat : (g.toGraph projectionEval).Satisfiable) :
    (mkLayered T k g).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  have hedge : ∀ d ∈ g.edges, d.constraint (σ d.src).1 = (σ d.dst).2 := by
    intro d hd
    obtain ⟨idx, rfl⟩ := List.get_of_mem hd
    exact of_decide_eq_true (hσ idx)
  refine ⟨fun t v ↦
    (fun i ↦ (σ (tupleDecode (t.1 * k) (Nat.unpair v).1 i)).2,
     fun j ↦ (σ (tupleDecode ((T - 1 - t.1) * k) (Nat.unpair v).2 j)).1), ?_⟩
  intro path hpath t₁ t₂ h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpath
  have hp_mem : ∀ m : Fin ((T - 1) * k), p m ∈ g.edges := by
    have htups : ∀ (n : ℕ) (l : List (Edge (β → γ))) (q : Fin n → Edge (β → γ)),
        q ∈ tuples n l → ∀ m : Fin n, q m ∈ l := by
      intro n l
      induction n with
      | zero => intro q _ m; exact m.elim0
      | succ n ih =>
        intro q hq m
        rw [tuples, List.mem_flatMap] at hq
        obtain ⟨d, hd, hmap⟩ := hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hmap
        exact Fin.cases hd (fun i ↦ ih q' hq' i) m
    exact htups ((T - 1) * k) g.edges p hp
  apply Prod.ext
  · funext i
    simp only [mkLayeredPath, layerVertexOfEdges, layerProjOfConstraints, Nat.unpair_pair,
      tupleDecode_tupleCode]
    split_ifs with hi
    · rfl
    · have hidx : (⟨t₁.1 * k + (i.1 - t₁.1 * k), by
          have := i.2; have := t₂.2
          have h1 : i.1 < (T - 1) * k :=
            lt_of_lt_of_le i.2 (Nat.mul_le_mul_right k (Nat.le_sub_one_of_lt t₂.2))
          omega⟩ : Fin ((T - 1) * k)) =
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right k (Nat.le_sub_one_of_lt t₂.2))⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hedge _ (hp_mem _)
  · funext j
    simp only [mkLayeredPath, layerVertexOfEdges, layerProjOfConstraints, Nat.unpair_pair,
      tupleDecode_tupleCode]
    exact congrArg (fun x ↦ (σ (p x).src).1) (Fin.ext (by
      dsimp only
      have hmul : (t₂.1 - t₁.1) * k = t₂.1 * k - t₁.1 * k := Nat.sub_mul _ _ _
      have hle : t₁.1 * k ≤ t₂.1 * k := Nat.mul_le_mul_right k (le_of_lt h)
      omega))

/-- **Pairwise Soundness**: for every pair of layers `t₁ < t₂`, conditioning on coordinates outside
the middle block `[t₁ · k, t₂ · k)` reduces the `(t₁, t₂)`-layer value to the `((t₂ - t₁) · k)`-fold
parallel repetition `LabelCoverRepetition.pow`, yielding Holenstein's parallel-repetition bound. -/
theorem pairSatFrac_mkLayered_le {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β]
    [DecidableEq γ] {T k : ℕ} (hk : 0 < k) {g : Graph (β → γ)}
    (hpar : g.NoParallelEdges) (hg : g.edges ≠ [])
    (hβγ : 2 ≤ Fintype.card β * Fintype.card γ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (g.toGraph projectionEval).unsatVal)
    {t₁ t₂ : Fin T} (h : t₁ < t₂)
    (σ₁ : ℕ → LayerAlpha β γ T k t₁) (σ₂ : ℕ → LayerAlpha β γ T k t₂) :
    (mkLayered T k g).pairSatFrac h σ₁ σ₂ ≤
      (1 - ε ^ 3 / 6000) ^ ((k : ℝ) / Real.logb 2 (Fintype.card β * Fintype.card γ)) := by
  classical
  have hβ : Nonempty β := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp_all)
  have hγ : Nonempty γ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp_all)
  let M := (T - 1) * k
  let a := t₁.1 * k
  let d := (t₂.1 - t₁.1) * k
  let b := (T - 1 - t₂.1) * k
  have habd : a + d + b = M := by
    dsimp only [M, a, d, b]
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    have := t₁.2; have := t₂.2; have : t₁.1 < t₂.1 := h
    omega
  have had : a + d = t₂.1 * k := by
    dsimp only [a, d]
    rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt h)]
  have hdb : d + b = (T - 1 - t₁.1) * k := by
    dsimp only [d, b]
    rw [← Nat.add_mul]
    congr 1
    have := t₁.2; have := t₂.2; have : t₁.1 < t₂.1 := h
    omega
  have hd_ge : k ≤ d := by
    have h1 : 1 ≤ t₂.1 - t₁.1 := Nat.sub_pos_of_lt h
    exact le_trans (by simp) (Nat.mul_le_mul_right k h1)
  have hε1 : ε ≤ 1 := hε.trans ((g.toGraph projectionEval).unsatVal_le_one)
  have hbase0 : 0 ≤ 1 - ε ^ 3 / 6000 := by
    have : ε ^ 3 ≤ 1 := pow_le_one₀ hε0 hε1
    linarith
  have hbase1 : 1 - ε ^ 3 / 6000 ≤ 1 := by
    have : 0 ≤ ε ^ 3 := pow_nonneg hε0 3
    linarith
  have hlog : 0 < Real.logb 2 (Fintype.card β * Fintype.card γ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hβγ)
  set bound := (1 - ε ^ 3 / 6000) ^ ((d : ℝ) / Real.logb 2 (Fintype.card β * Fintype.card γ))
  have hbound_le : bound ≤
      (1 - ε ^ 3 / 6000) ^ ((k : ℝ) / Real.logb 2 (Fintype.card β * Fintype.card γ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge' hbase0 hbase1
      (div_pos (by exact_mod_cast hk) hlog).le ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd_ge) hlog.le
  refine le_trans ?_ hbound_le
  -- Express `pairSatFrac` as an average over `Fin M → Fin g.edges.length`.
  have hmlen_pos : 0 < g.edges.length := List.length_pos_iff.mpr hg
  have hlen_mk : (mkLayered T k g).length = g.edges.length ^ M := by
    simp [mkLayered, M]
  have hne_mk : (mkLayered T k g).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hlen_mk]
    exact pow_pos hmlen_pos M
  simp only [LayeredInstance.pairSatFrac, hne_mk, Bool.false_eq_true, ↓reduceIte, hlen_mk]
  rw [mkLayered, List.countP_map, countP_tuples]
  -- Split `Fin M → Fin m` into `(pre : Fin a → Fin m, mid : Fin d → Fin m, suf : Fin b → Fin m)`.
  let splitEquiv :
      (Fin M → Fin g.edges.length) ≃
        ((Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length)) ×
          (Fin d → Fin g.edges.length) :=
    { toFun := fun f ↦
        ((fun i ↦ f ⟨i.1, by omega⟩, fun j ↦ f ⟨a + d + j.1, by omega⟩),
         fun r ↦ f ⟨a + r.1, by omega⟩)
      invFun := fun ⟨⟨pre, suf⟩, mid⟩ m ↦
        if h1 : m.1 < a then pre ⟨m.1, h1⟩
        else if h2 : m.1 < a + d then mid ⟨m.1 - a, by omega⟩
        else suf ⟨m.1 - (a + d), by omega⟩
      left_inv := fun f ↦ funext fun m ↦ by
        by_cases h1 : m.1 < a
        · simp [h1]
        · by_cases h2 : m.1 < a + d
          · simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          · simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨⟨pre, suf⟩, mid⟩ ↦ by
        apply Prod.ext
        · apply Prod.ext
          · funext i; simp [i.2]
          · funext j
            have h1 : ¬ a + d + j.1 < a := by omega
            have h2 : ¬ a + d + j.1 < a + d := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
        · funext r
          have h1 : ¬ a + r.1 < a := by omega
          have h2 : a + r.1 < a + d := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega }
  -- For each fixed outer pair `(pre, suf)`, count satisfying middle tuples `mid` via `pow d g`.
  let satPred (t : Fin M → Fin g.edges.length) : Prop :=
    let path := mkLayeredPath T k fun i ↦ g.edges.get (t i)
    path.proj.map t₁ t₂ h (σ₁ (path.v t₁)) = σ₂ (path.v t₂)
  have hinner_le (outer : (Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length)) :
      ((Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
        satPred (splitEquiv.symm (outer, mid))).card : ℝ) ≤ bound * (g.edges.length ^ d : ℝ) := by
    let pre := outer.1
    let suf := outer.2
    -- Construct a labeling `τ` of `pow d g` from `σ₁, σ₂` conditioned on `(pre, suf)`.
    let preDstCode : ℕ := tupleCode a fun i ↦ (g.edges.get (pre i)).dst
    let sufSrcCode : ℕ := tupleCode b fun j ↦ (g.edges.get (suf j)).src
    let τL (u : ℕ) : Fin d → β :=
      let v₁ := Nat.pair preDstCode
        (tupleCode ((T - 1 - t₁.1) * k) fun j ↦
          if hj : j.1 < d then tupleDecode d u ⟨j.1, hj⟩
          else (g.edges.get (suf ⟨j.1 - d, by have := j.2; omega⟩)).src)
      fun r ↦ (σ₁ v₁).2 ⟨r.1, by have := r.2; omega⟩
    let τR (w : ℕ) : Fin d → γ :=
      let v₂ := Nat.pair
        (tupleCode (t₂.1 * k) fun i ↦
          if hi : i.1 < a then (g.edges.get (pre ⟨i.1, hi⟩)).dst
          else tupleDecode d w ⟨i.1 - a, by have := i.2; omega⟩)
        sufSrcCode
      fun r ↦ (σ₂ v₂).1 ⟨a + r.1, by have := r.2; omega⟩
    let τ : ℕ → (Fin d → β) × (Fin d → γ) := fun x ↦ (τL x, τR x)
    have hpow_le : 1 - ((pow d g).toGraph projectionEval).unsatFrac τ ≤ bound := by
      refine le_trans (sub_le_sub_left (((pow d g).toGraph projectionEval).unsatVal_le τ) 1) ?_
      exact one_sub_unsatVal_pow_le hpar hβγ hε d
    have hpow_ne : (pow d g).edges ≠ [] := by
      rw [← List.length_pos_iff, length_edges_pow]; exact pow_pos hmlen_pos d
    have hpow_frac : 1 - ((pow d g).toGraph projectionEval).unsatFrac τ =
        ((Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
          (∀ r : Fin d, (g.edges.get (mid r)).constraint
            (τL (tupleCode d fun r ↦ (g.edges.get (mid r)).src) r) =
            τR (tupleCode d fun r ↦ (g.edges.get (mid r)).dst) r)).card : ℝ) /
          (g.edges.length ^ d : ℝ) := by
      have hcnt : ((pow d g).edges.countP fun e ↦
          projectionEval e.constraint (τ e.src) (τ e.dst)) =
          (Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
            (∀ r : Fin d, (g.edges.get (mid r)).constraint
              (τL (tupleCode d fun r ↦ (g.edges.get (mid r)).src) r) =
              τR (tupleCode d fun r ↦ (g.edges.get (mid r)).dst) r)).card := by
        rw [edges_pow, List.countP_map, countP_tuples]
        congr 1
        ext mid
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          projectionEval, decide_eq_true_eq, funext_iff, τ]
        rfl
      have h1 : 1 - ((pow d g).toGraph projectionEval).unsatFrac τ =
          (((pow d g).edges.countP fun e ↦
            projectionEval e.constraint (τ e.src) (τ e.dst)) : ℝ) / ((pow d g).edges.length : ℝ)
              := by
        have hlen_p : ((pow d g).edges.length : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hpow_ne).ne'
        have hsum := List.length_eq_countP_add_countP
          (fun e : Edge ((Fin d → β) → Fin d → γ) ↦
            projectionEval e.constraint (τ e.src) (τ e.dst)) (l := (pow d g).edges)
        have hneg : (fun e : Edge ((Fin d → β) → Fin d → γ) ↦
            decide (¬ projectionEval e.constraint (τ e.src) (τ e.dst) = true)) =
            (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) := funext fun _ ↦ by simp
        rw [Graph.unsatFrac_toGraph]
        have hsum' : ((pow d g).edges.countP fun e ↦
            projectionEval e.constraint (τ e.src) (τ e.dst)) +
            ((pow d g).edges.countP fun e ↦
            !projectionEval e.constraint (τ e.src) (τ e.dst)) = (pow d g).edges.length := hsum.symm
        rw [← hneg] at hsum'
        have hcast : (((pow d g).edges.countP fun e ↦
            projectionEval e.constraint (τ e.src) (τ e.dst)) : ℝ) +
            (((pow d g).edges.countP fun e ↦
            !projectionEval e.constraint (τ e.src) (τ e.dst)) : ℝ) =
            ((pow d g).edges.length : ℝ) := by exact_mod_cast hsum.symm
        field_simp
        linarith
      rw [h1, hcnt, length_edges_pow, Nat.cast_pow]
    have hcard_le :
        (Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
          satPred (splitEquiv.symm (outer, mid))).card ≤
        (Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
          ∀ r : Fin d, (g.edges.get (mid r)).constraint
            (τL (tupleCode d fun r ↦ (g.edges.get (mid r)).src) r) =
            τR (tupleCode d fun r ↦ (g.edges.get (mid r)).dst) r).card := by
      refine Finset.card_le_card fun mid hmid ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmid ⊢
      let t := splitEquiv.symm (outer, mid)
      have hv1_eq : (mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₁ =
          Nat.pair preDstCode
            (tupleCode ((T - 1 - t₁.1) * k) fun j ↦
              if hj : j.1 < d then
                tupleDecode d (tupleCode d fun r ↦ (g.edges.get (mid r)).src) ⟨j.1, hj⟩
              else (g.edges.get (suf ⟨j.1 - d, by have := j.2; omega⟩)).src) := by
        simp only [mkLayeredPath, layerVertexOfEdges, preDstCode, tupleDecode_tupleCode]
        congr 1
        · congr 1; funext i
          have : t ⟨i.1, by have := i.2; omega⟩ = pre i := by
            have hi : i.1 < a := i.2
            simp [t, splitEquiv, hi, pre]
          rw [this]
        · congr 1; funext j
          split_ifs with hj
          · have : t ⟨t₁.1 * k + j.1, by have := j.2; dsimp [M, a, d, b] at *; omega⟩ =
                mid ⟨j.1, hj⟩ := by
              have h1 : ¬ a + j.1 < a := by omega
              have h2 : a + j.1 < a + d := by omega
              simp only [t, splitEquiv, Equiv.coe_fn_symm_mk, a, h1, h2, ↓reduceDIte]
              congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
            rw [this]
          · have : t ⟨t₁.1 * k + j.1, by have := j.2; dsimp [M, a, d, b] at *; omega⟩ =
                suf ⟨j.1 - d, by have := j.2; omega⟩ := by
              have h1 : ¬ a + j.1 < a := by omega
              have h2 : ¬ a + j.1 < a + d := by omega
              simp only [t, splitEquiv, Equiv.coe_fn_symm_mk, a, suf, h1, h2, ↓reduceDIte]
              apply congrArg outer.2
              apply Fin.ext
              change t₁.1 * k + j.1 - (t₁.1 * k + d) = j.1 - d
              omega
            rw [this]
      have hv2_eq : (mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₂ =
          Nat.pair
            (tupleCode (t₂.1 * k) fun i ↦
              if hi : i.1 < a then (g.edges.get (pre ⟨i.1, hi⟩)).dst
              else tupleDecode d (tupleCode d fun r ↦ (g.edges.get (mid r)).dst) ⟨i.1 - a, by
                have := i.2; dsimp [a, d] at *; omega⟩)
            sufSrcCode := by
        simp only [mkLayeredPath, layerVertexOfEdges, sufSrcCode, tupleDecode_tupleCode]
        congr 1
        · congr 1; funext i
          split_ifs with hi
          · have : t ⟨i.1, by have := i.2; omega⟩ = pre ⟨i.1, hi⟩ := by
              simp [t, splitEquiv, hi, pre]
            rw [this]
          · have : t ⟨i.1, by have := i.2; omega⟩ = mid ⟨i.1 - a, by have := i.2; omega⟩ := by
              have h2 : i.1 < a + d := by
                have := i.2; omega
              simp [t, splitEquiv, hi, h2]
            rw [this]
        · congr 1; funext j
          have : t ⟨t₂.1 * k + j.1, by
              have := j.2; have hM : M = t₂.1 * k + (T - 1 - t₂.1) * k := by
                dsimp [M]; rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_sub_one_of_lt t₂.2)]
              omega⟩ = suf j := by
            have heq : t₂.1 * k = a + d := had.symm
            have h1 : ¬ t₂.1 * k + j.1 < a := by omega
            have h2 : ¬ t₂.1 * k + j.1 < a + d := by omega
            simp only [t, splitEquiv, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
            apply congrArg outer.2
            apply Fin.ext
            change t₂.1 * k + j.1 - (a + d) = j.1
            omega
          rw [this]
      intro r
      have hcoord := congrFun (congrArg Prod.fst hmid) ⟨a + r.1, by have := r.2; omega⟩
      simp only [mkLayeredPath, layerProjOfConstraints] at hcoord
      have hna : ¬ a + r.1 < a := by omega
      simp only [a, hna, ↓reduceDIte] at hcoord
      have ht_r : t ⟨a + r.1, by have := r.2; omega⟩ = mid r := by
        have h1 : ¬ a + r.1 < a := by omega
        have h2 : a + r.1 < a + d := by omega
        simp only [t, splitEquiv, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
        apply congrArg mid
        apply Fin.ext
        exact Nat.add_sub_cancel_left _ _
      have hsub_r : (⟨a + r.1 - a, by have := r.2; omega⟩ : Fin ((T - 1 - t₁.1) * k)) =
          ⟨r.1, by have := r.2; omega⟩ := Fin.ext (by dsimp; omega)
      simp only [mkLayeredPath] at hv1_eq hv2_eq
      dsimp only [t, a] at hv1_eq hv2_eq ht_r hsub_r
      rw [hv1_eq, hv2_eq, ht_r, hsub_r] at hcoord
      exact hcoord
    have hdiv_le : ((Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
        satPred (splitEquiv.symm (outer, mid))).card : ℝ) / (g.edges.length ^ d : ℝ) ≤ bound := by
      refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)) ?_
      rwa [← hpow_frac]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < g.edges.length ^ d)).mp hdiv_le
  -- Sum over all outer tuples `(pre, suf)`.
  have htotal : ((Finset.univ.filter fun t : Fin M → Fin g.edges.length ↦
      decide ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).proj.map t₁ t₂ h
        (σ₁ ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₁)) =
        σ₂ ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₂)) = true).card : ℝ) ≤
      bound * (g.edges.length ^ M : ℝ) := by
    have hcard_eq : (Finset.univ.filter fun t : Fin M → Fin g.edges.length ↦
        decide ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).proj.map t₁ t₂ h
          (σ₁ ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₁)) =
          σ₂ ((mkLayeredPath T k fun i ↦ g.edges.get (t i)).v t₂)) = true).card =
        ∑ outer : (Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length),
          (Finset.univ.filter fun mid : Fin d → Fin g.edges.length ↦
            satPred (splitEquiv.symm (outer, mid))).card := by
      simp only [decide_eq_true_eq]
      rw [Finset.card_filter, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun outer _ ↦ ?_
      rw [Finset.card_filter]
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ outer : (Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length),
          ((Finset.univ.filter fun mid ↦ satPred (splitEquiv.symm (outer, mid))).card : ℝ)
        ≤ ∑ _outer : (Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length),
            bound * (g.edges.length ^ d : ℝ) :=
          Finset.sum_le_sum fun outer _ ↦ hinner_le outer
      _ = ((Fintype.card ((Fin a → Fin g.edges.length) × (Fin b → Fin g.edges.length)) : ℕ) : ℝ) *
            (bound * (g.edges.length ^ d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = bound * (g.edges.length ^ M : ℝ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
          have hpow : (g.edges.length : ℝ) ^ a * (g.edges.length : ℝ) ^ b *
              (g.edges.length : ℝ) ^ d = (g.edges.length : ℝ) ^ M := by
            rw [← pow_add, ← pow_add, show a + b + d = M by omega]
          calc (g.edges.length : ℝ) ^ a * (g.edges.length : ℝ) ^ b *
                (bound * (g.edges.length : ℝ) ^ d)
              = bound * ((g.edges.length : ℝ) ^ a * (g.edges.length : ℝ) ^ b *
                  (g.edges.length : ℝ) ^ d) := by ring
            _ = bound * (g.edges.length : ℝ) ^ M := by rw [hpow]
  rw [Nat.cast_pow]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (g.edges.length : ℝ) ^ M)).mpr htotal

/-! ### Polynomial-Time Certificate for `mkLayered` -/

private theorem isPolyTime_ofFn {m : ℕ} {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.ofFn (α := α) (n := m)) (encFinFun m enc) (encList enc) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem isPolyTime_finCons {m : ℕ} {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : α × (Fin m → α) ↦ Fin.cons p.1 p.2)
      (encPair enc (encFinFun m enc)) (encFinFun (m + 1) enc) :=
  ((ComputableInPolyTime.cons enc).comp
    ((ComputableInPolyTime.fst enc (encFinFun m enc)).prod
      ((isPolyTime_ofFn enc).comp (ComputableInPolyTime.snd enc (encFinFun m enc))))).of_enc_eq
    fun ⟨a, f⟩ ↦ by simp [encFinFun, List.ofFn_succ]

private theorem isPolyTime_finEval {m : ℕ} {α : Type} (enc : α ↪ List Bool) (d₀ : α)
    (i : Fin m) :
    ComputableInPolyTime (fun f : Fin m → α ↦ f i) (encFinFun m enc) enc := by
  have hget : ComputableInPolyTime (fun f : Fin m → α ↦ (List.ofFn f).getD i.1 d₀)
      (encFinFun m enc) enc :=
    (ComputableInPolyTime.listGetD d₀).comp ((isPolyTime_ofFn enc).prod (.const i.1))
  refine hget.of_enc_eq fun f ↦ ?_
  have hlt : i.1 < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_ofFn]

private theorem isPolyTime_finMk {m : ℕ} {Input α : Type} {encIn : Input ↪ List Bool}
    {enc : α ↪ List Bool} {f : Input → Fin m → α}
    (hf : ∀ i : Fin m, ComputableInPolyTime (fun x ↦ f x i) encIn enc) :
    ComputableInPolyTime f encIn (encFinFun m enc) := by
  induction m with
  | zero =>
    exact (ComputableInPolyTime.const Fin.elim0).of_enc_eq fun x ↦ by
      congr 1; funext i; exact i.elim0
  | succ m ih =>
    have htl : ComputableInPolyTime (fun x ↦ fun j : Fin m ↦ f x j.succ) encIn (encFinFun m enc) :=
      ih fun j ↦ hf j.succ
    exact ((isPolyTime_finCons enc).comp ((hf 0).prod htl)).of_enc_eq fun x ↦ by
      congr 1
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Native multi-tape polynomial-time computability of `mkLayered T k` for fixed `T, k`. -/
theorem isPolyTime_mkLayered {β γ : Type} [Fintype β] [Finite γ] [Nonempty γ]
    (encG : γ ↪ List Bool) (T k : ℕ) :
    ComputableInPolyTime (mkLayered (β := β) (γ := γ) T k)
      (Graph.encoding (encPi (Index := β) encG))
      (encLayeredInstance T (LayerAlpha β γ T k)) := by
  let M := (T - 1) * k
  let encE := Edge.encoding (encPi (Index := β) encG)
  let e₀ : Edge (β → γ) := ⟨0, 0, fun _ ↦ Classical.arbitrary γ⟩
  -- Helper: compute `tuples m g.edges` for any fixed `m : ℕ` in polynomial time.
  have htuples : ∀ m : ℕ,
      ComputableInPolyTime (fun g : Graph (β → γ) ↦ tuples m g.edges)
        (Graph.encoding (encPi (Index := β) encG)) (encList (encFinFun m encE)) := by
    intro m
    induction m with
    | zero => exact .const [Fin.elim0]
    | succ m ih =>
      have hinner : ComputableInPolyTime
          (fun p : Graph (β → γ) × Edge (β → γ) ↦ (tuples m p.1.edges).map (Fin.cons p.2))
          (encPair (Graph.encoding (encPi (Index := β) encG)) encE)
          (encList (encFinFun (m + 1) encE)) :=
        ComputableInPolyTime.mapWithInput (ih.comp (.fst _ _))
          ((isPolyTime_finCons encE).comp
            (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))
      exact ComputableInPolyTime.flatMapWithInput (Graph.isPolyTime_edges .id') hinner
  -- Helper: `tupleCode` on a fixed-size `Fin m → ℕ` is polynomial-time.
  have htupleCode : ∀ m : ℕ,
      ComputableInPolyTime (tupleCode m) (encFinFun m encUnary) encUnary := by
    intro m
    induction m with
    | zero => exact .const 0
    | succ m ih =>
      have hhd : ComputableInPolyTime (fun f : Fin (m + 1) → ℕ ↦ f 0)
          (encFinFun (m + 1) encUnary) encUnary :=
        isPolyTime_finEval encUnary 0 0
      have htl : ComputableInPolyTime (fun f : Fin (m + 1) → ℕ ↦ Fin.tail f)
          (encFinFun (m + 1) encUnary) (encFinFun m encUnary) :=
        ((ComputableInPolyTime.listTail encUnary).comp (isPolyTime_ofFn encUnary)).of_enc_eq
          fun f ↦ by simp [encFinFun, List.ofFn_succ]; rfl
      exact ComputableInPolyTime.unary_pair.comp (hhd.prod (ih.comp htl))
  -- Map each `Fin M → Edge (β → γ)` to `LayeredPath T (LayerAlpha β γ T k)` in polynomial time.
  let encTuple := encFinFun M encE
  have hv_coord (t : Fin T) :
      ComputableInPolyTime (fun p : Fin M → Edge (β → γ) ↦ layerVertexOfEdges T k p t)
        encTuple encUnary := by
    have hdst : ComputableInPolyTime
        (fun p : Fin M → Edge (β → γ) ↦
          fun i : Fin (t.1 * k) ↦
            (p ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right k (Nat.le_sub_one_of_lt t.2))⟩).dst)
        encTuple (encFinFun (t.1 * k) encUnary) :=
      isPolyTime_finMk fun i ↦
        Edge.isPolyTime_dst (isPolyTime_finEval encE e₀ _)
    have hsrc : ComputableInPolyTime
        (fun p : Fin M → Edge (β → γ) ↦
          fun j : Fin ((T - 1 - t.1) * k) ↦
            (p ⟨t.1 * k + j.1, by
              have := j.2; have := t.2
              have hadd : t.1 * k + (T - 1 - t.1) * k = (T - 1) * k := by
                rw [← Nat.add_mul]; congr 1; omega
              omega⟩).src)
        encTuple (encFinFun ((T - 1 - t.1) * k) encUnary) :=
      isPolyTime_finMk fun j ↦
        Edge.isPolyTime_src (isPolyTime_finEval encE e₀ _)
    exact ComputableInPolyTime.unary_pair.comp
      (((htupleCode (t.1 * k)).comp hdst).prod ((htupleCode ((T - 1 - t.1) * k)).comp hsrc))
  have hv_all : ComputableInPolyTime
      (fun p : Fin M → Edge (β → γ) ↦ layerVertexOfEdges T k p)
      encTuple (encFinFun T encUnary) :=
    isPolyTime_finMk hv_coord
  have hcons_all : ComputableInPolyTime
      (fun p : Fin M → Edge (β → γ) ↦ fun i : Fin M ↦ (p i).constraint)
      encTuple (encFinFun M (encPi (Index := β) encG)) :=
    isPolyTime_finMk fun i ↦
      Edge.isPolyTime_constraint (isPolyTime_finEval encE e₀ i)
  have hproj : ComputableInPolyTime
      (fun p : Fin M → Edge (β → γ) ↦ layerProjOfConstraints T k fun i ↦ (p i).constraint)
      encTuple (encFinite (TransitiveProj T (LayerAlpha β γ T k))) :=
    (ComputableInPolyTime.of_finite (layerProjOfConstraints (β := β) (γ := γ) T k)).comp hcons_all
  have hpath : ComputableInPolyTime (mkLayeredPath (β := β) (γ := γ) T k)
      encTuple (encLayeredPath T (LayerAlpha β γ T k)) :=
    (hv_all.prod hproj).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.map hpath).comp (htuples M)

/-! ### NP-Hardness of `T`-Layered Label Cover (Dinur–Guruswami–Khot–Regev) -/

/-- Gap `T`-Layered Label Cover promise problem: YES instances are fully satisfiable; NO instances
are nonempty and have `pairSatFrac ≤ η` across EVERY pair of layers `t₁ < t₂`.
-/
@[expose] def GapLayeredLabelCover (T : ℕ) (L : Fin T → Type) [∀ t, DecidableEq (L t)]
    (η : ℝ) (hT : 2 ≤ T) (hη1 : η < 1) : PromiseProblem (LayeredInstance T L) where
  yes := {H | H.Satisfiable}
  no := {H | H ≠ [] ∧ ∀ (t₁ t₂ : Fin T) (h : t₁ < t₂)
    (σ₁ : ℕ → L t₁) (σ₂ : ℕ → L t₂), H.pairSatFrac h σ₁ σ₂ ≤ η}
  disjoint := Set.disjoint_left.mpr fun H ⟨σ, hσ⟩ ⟨hne, hno⟩ ↦ by
    let t₁ : Fin T := ⟨0, by omega⟩
    let t₂ : Fin T := ⟨1, by omega⟩
    have hlt : t₁ < t₂ := Nat.zero_lt_one
    have h1 : H.pairSatFrac hlt (σ t₁) (σ t₂) = 1 := by
      unfold LayeredInstance.pairSatFrac
      have his : H.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [his, Bool.false_eq_true, ↓reduceIte]
      have hcnt : H.countP (fun p ↦ decide (p.proj.map t₁ t₂ hlt (σ t₁ (p.v t₁)) = σ t₂ (p.v t₂)))
          = H.length :=
        List.countP_eq_length.mpr fun p hp ↦ decide_eq_true (hσ p hp t₁ t₂ hlt)
      rw [hcnt]
      have hpos : (H.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'
      exact div_self hpos
    linarith [hno t₁ t₂ hlt (σ t₁) (σ t₂)]

private theorem polyTimeReducible_GapTwoCSP_GapLayeredLabelCover_pow {α : Type} [Fintype α]
    [DecidableEq α] (a b : α) (hab : a ≠ b) (encA : α ↪ List Bool) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {T k : ℕ} (hT : 2 ≤ T) (hk : 0 < k) :
    let s : ℝ := (1 - (ε / 2) ^ 3 / 6000) ^
      ((k : ℝ) / Real.logb 2 (Fintype.card (α × α) * Fintype.card α))
    have hs1 : s < 1 := by
      have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
      have hcard : 2 ≤ Fintype.card (α × α) * Fintype.card α := by
        rw [Fintype.card_prod]
        exact h2.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
      have hlog : 0 < Real.logb 2 (Fintype.card (α × α) * Fintype.card α) :=
        Real.logb_pos one_lt_two (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hcard)
      have he0 : 0 < (ε / 2) ^ 3 := by positivity
      have he1 : (ε / 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact Real.rpow_lt_one (by linarith) (by linarith) (div_pos (by exact_mod_cast hk) hlog)
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (encLayeredInstance T (LayerAlpha (α × α) α T k))
      (GapTwoCSP α (1 - ε))
      (GapLayeredLabelCover T (LayerAlpha (α × α) α T k) s hT hs1) := by
  intro s hs1
  have : Nonempty α := ⟨a⟩
  let pairs : List (α × α) := Finset.univ.toList
  have hpairs : ∀ p, p ∈ pairs := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have hcard : 2 ≤ Fintype.card (α × α) * Fintype.card α := by
    rw [Fintype.card_prod]
    exact h2.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  let red : Graph (α → α → Bool) → LayeredInstance T (LayerAlpha (α × α) α T k) :=
    fun g ↦ mkLayered T k (LabelCoverIncidence.reduce pairs a b (Graph.deloop g))
  have hpt : ComputableInPolyTime red (Graph.encoding encConstraintTable)
      (encLayeredInstance T (LayerAlpha (α × α) α T k)) :=
    (isPolyTime_mkLayered encA T k).comp
      ((LabelCoverIncidence.isPolyTime_reduce pairs a b encA).comp Graph.isPolyTime_deloop)
  refine ⟨red, hpt, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · exact satisfiable_mkLayered T k
      (LabelCoverIncidence.satisfiable_reduce pairs hpairs a b
        ((Graph.satisfiable_deloop_iff g).mpr (mem_yes_GapTwoCSP.mp hg)))
  · have hno := (mem_no_GapTwoCSP (by linarith)).mp hg
    have hgap := LabelCoverIncidence.half_unsatVal_le_reduce pairs a b hab (Graph.deloop g)
    rw [Graph.unsatVal_deloop] at hgap
    let g' := LabelCoverIncidence.reduce pairs a b (Graph.deloop g)
    have hpar : g'.NoParallelEdges :=
      LabelCoverIncidence.noParallelEdges_reduce pairs a b (Graph.isLoopless_deloop g)
    have hg'_ne : g'.edges ≠ [] := by
      intro hemp
      have h0 : (g'.toGraph projectionEval).unsatVal = 0 := by
        have : IsEmpty (Fin g'.edges.length) := ⟨fun i ↦ by simpa [hemp] using i.2⟩
        exact (g'.toGraph projectionEval).unsatVal_of_isEmpty
      linarith
    have hred_ne : red g ≠ [] := by
      rw [← List.length_pos_iff]
      simp only [red, mkLayered, List.length_map, length_tuples]
      exact pow_pos (List.length_pos_iff.mpr hg'_ne) _
    refine ⟨hred_ne, fun t₁ t₂ h σ₁ σ₂ ↦ ?_⟩
    exact pairSatFrac_mkLayered_le hk hpar hg'_ne hcard (by positivity) (by linarith) h σ₁ σ₂

/-- Explicit NP-hardness bound for `T`-Layered Label Cover: for any `T ≥ 2` and `k ≥ 1`, `T`-Layered
Label Cover with
alphabets `LayerAlpha (α × α) α T k` (`α = Bool × (Fin 6 → Bool)`) is NP-hard at completeness `1`
and pairwise soundness `(1 - 1 / (6000 * 2 ^ 186)) ^ (k / 21)`. -/
theorem GapLayeredLabelCover_npHard_pow {T k : ℕ} (hT : 2 ≤ T) (hk : 0 < k) :
    let α := Bool × (Fin 6 → Bool)
    PromiseProblem.NPHard
      (encLayeredInstance T (LayerAlpha (α × α) α T k))
      (GapLayeredLabelCover T (LayerAlpha (α × α) α T k)
        ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / 21)) hT
        (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))) := by
  have hred := polyTimeReducible_GapTwoCSP_GapLayeredLabelCover_pow
    (false, fun _ : Fin 6 ↦ false) (true, fun _ : Fin 6 ↦ false) (by decide)
    (encPair encBool (encPi encBool)) (ε := 1 / 2 ^ 61) (by positivity) (by norm_num) hT hk
  have hcard : Real.logb 2
      (Fintype.card ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) *
        Fintype.card (Bool × (Fin 6 → Bool))) = 21 := by
    rw [show (Fintype.card ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) *
        Fintype.card (Bool × (Fin 6 → Bool)) : ℝ) = 2 ^ (21 : ℝ) by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hval : (1 - (1 / 2 ^ 61 / 2 : ℝ) ^ 3 / 6000) ^
      ((k : ℝ) / Real.logb 2
        (Fintype.card ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) *
          Fintype.card (Bool × (Fin 6 → Bool)))) =
      (1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / 21) := by
    rw [hcard]
    norm_num
  refine (GapTwoCSP_npHard.trans hred).mono (fun _ h ↦ h) fun H ⟨hne, hno⟩ ↦
    ⟨hne, fun t₁ t₂ h σ₁ σ₂ ↦ ?_⟩
  rw [← hval]
  convert hno t₁ t₂ h σ₁ σ₂

/-- NP-hardness of `T`-Layered Label Cover: for every `T ≥ 2` and every
target soundness `η ∈ (0, 1)`, there is a constant `k ≥ 1` such that `T`-Layered Label Cover with
`128^{(2T-2-t)k}` labels at layer `t` is NP-hard at completeness `1` and pairwise soundness `η`. -/
theorem exists_GapLayeredLabelCover_npHard {T : ℕ} (hT : 2 ≤ T) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) :
    let α := Bool × (Fin 6 → Bool)
    ∃ k : ℕ, 0 < k ∧
      PromiseProblem.NPHard
        (encLayeredInstance T (LayerAlpha (α × α) α T k))
        (GapLayeredLabelCover T (LayerAlpha (α × α) α T k) η hT hη1) := by
  let α := Bool × (Fin 6 → Bool)
  set c : ℝ := 1 - 1 / (6000 * 2 ^ 186) with hc
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have hc1 : c < 1 := by rw [hc]; norm_num
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη hc1
  refine ⟨21 * (n + 1), by positivity, ?_⟩
  refine (GapLayeredLabelCover_npHard_pow hT (k := 21 * (n + 1)) (by positivity)).mono
    (fun _ h ↦ h) fun H ⟨hne, hno⟩ ↦ ⟨hne, fun t₁ t₂ h σ₁ σ₂ ↦ ?_⟩
  have hpow : c ^ (((21 * (n + 1) : ℕ) : ℝ) / 21) = c ^ (n + 1) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  refine (hno t₁ t₂ h σ₁ σ₂).trans ?_
  rw [show (1 - 1 / (6000 * 2 ^ 186) : ℝ) = c from hc.symm, hpow]
  exact (pow_le_pow_of_le_one hc0 hc1.le (Nat.le_succ n)).trans hn.le

end CslibFrontier.PCP.LayeredLabelCover
