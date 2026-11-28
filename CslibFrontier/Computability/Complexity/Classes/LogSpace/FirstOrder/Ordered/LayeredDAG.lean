module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.DomainInterpretation
public import CslibFrontier.Logics.FirstOrder.Ordered.Reduction

import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.ConfigurationGraph
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Composition
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Power
import CslibFrontier.Logics.FirstOrder.Ordered.TupleSuccessor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Unconditional Ordered First-Order `L`-Hardness via Layered Functional DAGs

This module develops deterministic logarithmic-space (`Cslib.Complexity.L`) hardness under ordered
first-order reductions (`Cslib.Logic.FO.Ordered.Reduces`) via time-layered functional directed
acyclic graphs (out-degree at most `1`) over the relational signature `{R₀⁽¹⁾, R₁⁽¹⁾, E⁽²⁾}`:

- **Time-layered configuration graph reduction** (`exists_layeredFunctionalDAG_of_mem_L`): every
  ordered query whose framed bit-string encoding belongs to deterministic `L` reduces via a
  full-tuple first-order interpretation (with arbitrary size lower bound `p`) to source-to-target
  unreachability in a finite layered functional DAG.
- **Zero-crossing and two-chain homomorphism characterization**
  (`IsLayeredFunctionalDAG.canReachTgt_iff_of_edge`, `IsLayeredFunctionalDAG.nonempty_hom_iff`):
  a layered functional DAG maps homomorphically into any template admitting two edge-chains from
  `R₀` and to `R₁` with no `R₀`-to-`R₁` path iff no `R₀`-source reaches an `R₁`-target.
- **Boolean equality template** (`BoolEqStructure`, `csp_boolEq_isLHardUnderFOLarge`,
  `csp_boolEq_isLHardUnderFO`): the homomorphism problem `CSP({0, 1}, {0}, {1}, =)` is
  unconditionally `L`-hard under ordered first-order reductions.

## Main definitions

* `CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.L01Eq`:
  the relational signature `{R₀⁽¹⁾, R₁⁽¹⁾, E⁽²⁾}`.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.BoolEqStructure`:
  the two-element equality template `({0, 1}, {0}, {1}, =)`.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.IsLHardUnderFO`,
  `IsLHardUnderFOLarge`: ordered first-order `L`-hardness of classes of finite structures.
* `IsLayeredFunctionalDAG`: time-layered directed acyclic graphs with out-degree at most `1`.

## Main results

* `IsLayeredFunctionalDAG.nonempty_hom_iff`: homomorphism criterion for layered functional DAGs.
* `exists_layeredFunctionalDAG_of_mem_L`: full-tuple FO reduction from any ordered query in `L` to
  layered functional DAG unreachability.
* `csp_boolEq_isLHardUnderFO`: unconditional ordered FO `L`-hardness of `CSP({0, 1}, {0}, {1}, =)`.
-/

public section

namespace CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered

open _root_.FirstOrder _root_.FirstOrder.Language CategoryTheory

/-- Relation symbols `{R₀⁽¹⁾, R₁⁽¹⁾, E⁽²⁾}` for layered functional DAGs and the two-element
equality CSP template. -/
inductive L01EqRel : ℕ → Type
  | r0 : L01EqRel 1
  | r1 : L01EqRel 1
  | eq : L01EqRel 2
  deriving DecidableEq

/-- The relational signature `{R₀⁽¹⁾, R₁⁽¹⁾, E⁽²⁾}`. -/
@[expose]
def L01Eq : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := L01EqRel

instance : L01Eq.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance : Finite (Σ r, L01Eq.Relations r) := by
  let f : (Σ r, L01Eq.Relations r) → Fin 3
    | ⟨1, .r0⟩ => 0
    | ⟨1, .r1⟩ => 1
    | ⟨2, .eq⟩ => 2
  refine Finite.of_injective f ?_
  rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
  cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h (by decide)

/-- The canonical two-element equality structure `({0, 1}, {0}, {1}, =)` on `Bool`. -/
@[expose, instance_reducible]
def BoolEqStructure : L01Eq.Structure Bool where
  funMap f := isEmptyElim f
  RelMap
    | .r0, x => x 0 = false
    | .r1, x => x 0 = true
    | .eq, x => x 0 = x 1

/-- The constraint satisfaction problem `CSP(A)` of a relational template `A`: the class of all
finite `L`-structures admitting a homomorphism into `A`. -/
@[expose]
def CSP (L : FirstOrder.Language.{0, 0}) (A : Type*) [L.Structure A] :
    Set (Bundled.{0} L.Structure) :=
  {M | Finite M ∧ Nonempty (M →[L] A)}

/-- The ordered query associated to a class of finite `L`-structures. -/
@[expose]
def orderedQueryOfClass {L : FirstOrder.Language.{0, 0}}
    (C : Set (Bundled.{0} L.Structure)) : Cslib.Logic.FO.Ordered.Query L :=
  {M | Bundled.of (c := L.Structure) (M : Type) ∈ C}

/-- A class `C` of finite `L`-structures is `L`-hard under ordered first-order reductions if every
ordered query in `Cslib.Complexity.L` reduces to `orderedQueryOfClass C` via
`Cslib.Logic.FO.Ordered.Reduces`. -/
@[expose]
def IsLHardUnderFO {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (C : Set (Bundled.{0} L.Structure)) : Prop :=
  ∀ (L₀ : FirstOrder.Language.{0, 0}) [L₀.IsRelational] (v₀ : Cslib.Logic.Vocabulary L₀)
    (K₀ : Cslib.Logic.FO.Ordered.Query L₀),
    K₀.encodedLanguage v₀ ∈ Cslib.Complexity.L Cslib.Logic.encStructure →
    Cslib.Logic.FO.Ordered.Reduces K₀ (orderedQueryOfClass C)

/-- Strengthened full-tuple ordered FO `L`-hardness carrying an arbitrary size lower bound `p`. -/
@[expose]
def IsLHardUnderFOLarge {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (C : Set (Bundled.{0} L.Structure)) : Prop :=
  ∀ (L₀ : FirstOrder.Language.{0, 0}) [L₀.IsRelational] (v₀ : Cslib.Logic.Vocabulary L₀)
    (K₀ : Cslib.Logic.FO.Ordered.Query L₀),
    K₀.encodedLanguage v₀ ∈ Cslib.Complexity.L Cslib.Logic.encStructure →
    ∀ p : ℕ, ∃ (d : ℕ) (hd : 0 < d) (I : Cslib.Logic.FO.Ordered.FullTupleInterpretation L₀ L d),
      (∀ M : Cslib.Logic.FO.Ordered.Structure L₀, p ≤ M.size ^ d) ∧
      (∀ M : Cslib.Logic.FO.Ordered.Structure L₀,
        M ∈ K₀ ↔
          I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hd) M ∈
            orderedQueryOfClass C)

/-- `IsLHardUnderFOLarge` implies `IsLHardUnderFO`. -/
theorem IsLHardUnderFOLarge.isLHardUnderFO {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {C : Set (Bundled.{0} L.Structure)} (h : IsLHardUnderFOLarge C) :
    IsLHardUnderFO C := fun L₀ _ v₀ K₀ hL => by
  obtain ⟨d, hd, I, _, hI⟩ := h L₀ v₀ K₀ hL 0
  exact I.reduces hd hI

/-- A finite `L01Eq`-structure is a layered functional DAG of `T ≥ 1` layers if sources lie at layer
`0`, targets lie at layer `T - 1`, edges step strictly from layer `l` to `l + 1`, and every vertex
has out-degree at most `1`. -/
structure IsLayeredFunctionalDAG {V : Type*} [sV : L01Eq.Structure V] (T : ℕ) where
  /-- Number of layers is positive. -/
  T_pos : 1 ≤ T
  /-- Layer assignment of each vertex. -/
  layer : V → Fin T
  /-- Sources lie at layer `0`. -/
  src_layer : ∀ u, sV.RelMap L01EqRel.r0 ![u] → (layer u).val = 0
  /-- Targets lie at layer `T - 1`. -/
  tgt_layer : ∀ u, sV.RelMap L01EqRel.r1 ![u] → (layer u).val = T - 1
  /-- Every edge increases the layer by exactly `1`. -/
  edge_layer : ∀ u v, sV.RelMap L01EqRel.eq ![u, v] → (layer v).val = (layer u).val + 1
  /-- Every vertex has out-degree at most `1`. -/
  out_deg_le_one : ∀ u v₁ v₂,
    sV.RelMap L01EqRel.eq ![u, v₁] → sV.RelMap L01EqRel.eq ![u, v₂] → v₁ = v₂

/-- Reachability of some `r1`-marked target vertex in an `L01Eq`-structure. -/
@[expose]
def CanReachTgt {V : Type*} [sV : L01Eq.Structure V] (u : V) : Prop :=
  ∃ w, Relation.ReflTransGen (fun x y => sV.RelMap L01EqRel.eq ![x, y]) u w ∧
    sV.RelMap L01EqRel.r1 ![w]

/-- Zero-crossing lemma: in any layered functional DAG, every edge preserves `CanReachTgt` in both
directions. -/
theorem IsLayeredFunctionalDAG.canReachTgt_iff_of_edge {V : Type*} [sV : L01Eq.Structure V]
    {T : ℕ} (hDAG : IsLayeredFunctionalDAG (sV := sV) T) {u v : V}
    (huv : sV.RelMap L01EqRel.eq ![u, v]) :
    CanReachTgt u ↔ CanReachTgt v := by
  constructor
  · rintro ⟨w, hpath, hw⟩
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hlu := hDAG.tgt_layer u hw
      have hlv := hDAG.edge_layer u v huv
      have hlt := (hDAG.layer v).isLt
      omega
    | head hu' hrest _ =>
      have heq := hDAG.out_deg_le_one u _ v hu' huv
      exact ⟨w, heq ▸ hrest, hw⟩
  · rintro ⟨w, hpath, hw⟩
    exact ⟨w, Relation.ReflTransGen.head huv hpath, hw⟩

/-- Two-chain homomorphism criterion for layered functional DAGs: if `T'` admits two chains
`a₁, a₂ : Fin T → T'` (with `a₁ 0 ∈ R₀`, `a₂ (T - 1) ∈ R₁`, and edges along each chain) and no
path in `T'` goes from `R₀` to `R₁`, then a layered functional DAG maps homomorphically to `T'`
iff no `R₀`-source reaches an `R₁`-target. -/
theorem IsLayeredFunctionalDAG.nonempty_hom_iff {V T' : Type*}
    [sV : L01Eq.Structure V] [sT : L01Eq.Structure T'] {T : ℕ}
    (hDAG : IsLayeredFunctionalDAG (sV := sV) T)
    (a₁ a₂ : Fin T → T')
    (ha₁_src : sT.RelMap L01EqRel.r0 ![a₁ ⟨0, hDAG.T_pos⟩])
    (ha₂_tgt : sT.RelMap L01EqRel.r1 ![a₂ ⟨T - 1, Nat.sub_lt hDAG.T_pos Nat.one_pos⟩])
    (ha₁_step : ∀ (i : Fin T) (hi : i.val + 1 < T),
      sT.RelMap L01EqRel.eq ![a₁ i, a₁ ⟨i.val + 1, hi⟩])
    (ha₂_step : ∀ (i : Fin T) (hi : i.val + 1 < T),
      sT.RelMap L01EqRel.eq ![a₂ i, a₂ ⟨i.val + 1, hi⟩])
    (hNoPath : ∀ x y : T', sT.RelMap L01EqRel.r0 ![x] →
      Relation.ReflTransGen (fun p q => sT.RelMap L01EqRel.eq ![p, q]) x y →
      ¬ sT.RelMap L01EqRel.r1 ![y]) :
    Nonempty (V →[L01Eq] T') ↔ ¬ ∃ s : V, sV.RelMap L01EqRel.r0 ![s] ∧ CanReachTgt s := by
  classical
  constructor
  · rintro ⟨h⟩ ⟨s, hs, w, hpath, hw⟩
    have hpath' : Relation.ReflTransGen (fun p q => sT.RelMap L01EqRel.eq ![p, q]) (h s) (h w) :=
      Relation.ReflTransGen.lift h (fun x y hxy => by
        have h1 := h.map_rel L01EqRel.eq ![x, y] hxy
        have hEq : (h ∘ ![x, y] : Fin 2 → T') = ![h x, h y] :=
          funext fun i => by fin_cases i <;> rfl
        rwa [hEq] at h1) s w hpath
    have hs' : sT.RelMap L01EqRel.r0 ![h s] := by
      have h1 := h.map_rel L01EqRel.r0 ![s] hs
      have hEq : (h ∘ ![s] : Fin 1 → T') = ![h s] := funext fun i => by fin_cases i; rfl
      rwa [hEq] at h1
    have hw' : sT.RelMap L01EqRel.r1 ![h w] := by
      have h1 := h.map_rel L01EqRel.r1 ![w] hw
      have hEq : (h ∘ ![w] : Fin 1 → T') = ![h w] := funext fun i => by fin_cases i; rfl
      rwa [hEq] at h1
    exact hNoPath (h s) (h w) hs' hpath' hw'
  · intro hno
    let f : V → T' := fun u => if CanReachTgt u then a₂ (hDAG.layer u) else a₁ (hDAG.layer u)
    refine ⟨⟨f, fun g => isEmptyElim g, fun {r} R x hx => ?_⟩⟩
    cases R with
    | r0 =>
      have hx' : sV.RelMap L01EqRel.r0 ![x 0] := by
        rwa [show (![x 0] : Fin 1 → V) = x from funext fun i => by fin_cases i; rfl]
      have hnc : ¬ CanReachTgt (x 0) := fun hc => hno ⟨x 0, hx', hc⟩
      have hlay : hDAG.layer (x 0) = ⟨0, hDAG.T_pos⟩ := Fin.ext (hDAG.src_layer (x 0) hx')
      have hEq : f ∘ x = ![a₁ ⟨0, hDAG.T_pos⟩] := by
        funext i; fin_cases i; simp [f, hnc, hlay]
      rwa [hEq]
    | r1 =>
      have hx' : sV.RelMap L01EqRel.r1 ![x 0] := by
        rwa [show (![x 0] : Fin 1 → V) = x from funext fun i => by fin_cases i; rfl]
      have hc : CanReachTgt (x 0) := ⟨x 0, .refl, hx'⟩
      have hlay : hDAG.layer (x 0) = ⟨T - 1, Nat.sub_lt hDAG.T_pos Nat.one_pos⟩ :=
        Fin.ext (hDAG.tgt_layer (x 0) hx')
      have hEq : f ∘ x = ![a₂ ⟨T - 1, Nat.sub_lt hDAG.T_pos Nat.one_pos⟩] := by
        funext i; fin_cases i; simp [f, hc, hlay]
      rwa [hEq]
    | eq =>
      have hx' : sV.RelMap L01EqRel.eq ![x 0, x 1] := by
        rwa [show (![x 0, x 1] : Fin 2 → V) = x from funext fun i => by fin_cases i <;> rfl]
      have hiff := hDAG.canReachTgt_iff_of_edge hx'
      have hlay := hDAG.edge_layer (x 0) (x 1) hx'
      have hlt : (hDAG.layer (x 0)).val + 1 < T := hlay ▸ (hDAG.layer (x 1)).isLt
      have hlayFin : hDAG.layer (x 1) = ⟨(hDAG.layer (x 0)).val + 1, hlt⟩ := Fin.ext hlay
      by_cases hc : CanReachTgt (x 0)
      · have hc1 : CanReachTgt (x 1) := hiff.mp hc
        have hEq : f ∘ x = ![a₂ (hDAG.layer (x 0)), a₂ ⟨(hDAG.layer (x 0)).val + 1, hlt⟩] := by
          funext i; fin_cases i
          · simp [f, hc]
          · simp [f, hc1, hlayFin]
        rw [hEq]
        exact ha₂_step (hDAG.layer (x 0)) hlt
      · have hc1 : ¬ CanReachTgt (x 1) := mt hiff.mpr hc
        have hEq : f ∘ x = ![a₁ (hDAG.layer (x 0)), a₁ ⟨(hDAG.layer (x 0)).val + 1, hlt⟩] := by
          funext i; fin_cases i
          · simp [f, hc]
          · simp [f, hc1, hlayFin]
        rw [hEq]
        exact ha₁_step (hDAG.layer (x 0)) hlt

section LayeredConfigGraph

open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Cslib.Complexity Cslib.Complexity.ConfigurationGraph
open Turing Turing.MultiTapeNTM.ConfigurationGraph

private theorem relMap_of_structure_eq {L : FirstOrder.Language}
    {M₁ M₂ : Ordered.Structure L} (h : M₁ = M₂) {r : ℕ} (R : L.Relations r) (x : Fin r → M₁) :
    M₁.input.RelMap R x ↔ M₂.input.RelMap R (Fin.cast (congrArg Ordered.Structure.size h) ∘ x) := by
  subst h
  rfl

private theorem exists_short_path {α : Type*} [Fintype α] {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) :
    ∃ (m : ℕ) (p : Fin (m + 1) → α),
      m + 1 ≤ Fintype.card α ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      ∀ (i : ℕ) (hi : i < m), R (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by
  classical
  have hEx : ∃ m : ℕ, ∃ p : Fin (m + 1) → α,
      p 0 = x ∧ p (Fin.last m) = y ∧
      ∀ (i : ℕ) (hi : i < m), R (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ hi => by omega⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, p, hp0, hpm, hstep⟩
      let q : Fin (m + 2) → α := fun k =>
        if hk : k.1 < m + 1 then p ⟨k.1, hk⟩ else c
      refine ⟨m + 1, q, ?_, ?_, fun i hi => ?_⟩
      · simp [q, hp0]
      · simp [q]
      · by_cases him : i < m
        · simp only [q, show i < m + 1 by omega, show i + 1 < m + 1 by omega, ↓reduceDIte]
          exact hstep i him
        · have heq : i = m := by omega
          subst heq
          simp only [q, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceDIte]
          exact hpm ▸ hbc
  let m := Nat.find hEx
  obtain ⟨p, hp0, hpm, hstep⟩ := Nat.find_spec hEx
  refine ⟨m, p, ?_, hp0, hpm, hstep⟩
  by_contra hgt
  have hcard : Fintype.card α < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hi_lt : i.1 < m + 1 := i.isLt
  have hj_lt : j.1 < m + 1 := j.isLt
  have hij_lt : i.1 < j.1 := hlt
  let d : ℕ := j.1 - i.1
  have hd_add : i.1 + d = j.1 := by dsimp only [d]; omega
  have hm' : m - d < m := by omega
  let q : Fin (m - d + 1) → α := fun k =>
    if hk : k.1 ≤ i.1 then p ⟨k.1, by omega⟩ else p ⟨k.1 + d, by omega⟩
  have hq0 : q 0 = x := by
    simp only [q, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hp0
  have hqm : q (Fin.last (m - d)) = y := by
    dsimp only [q]
    have hlast : (Fin.last (m - d)).1 = m - d := Fin.val_last (m - d)
    by_cases hk : (Fin.last (m - d)).1 ≤ i.1
    · simp only [hk, ↓reduceDIte]
      have h1 : (⟨(Fin.last (m - d)).1, by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      have h2 : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [h1, hpij, h2]
      exact hpm
    · simp only [hk, ↓reduceDIte]
      have h1 : (⟨(Fin.last (m - d)).1 + d, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [h1]
      exact hpm
  have hqstep : ∀ (k : ℕ) (hk : k < m - d), R (q ⟨k, by omega⟩) (q ⟨k + 1, by omega⟩) := by
    intro k hk
    have hkd_lt : k + d < m := by omega
    dsimp only [q]
    by_cases hki : k < i.1
    · simp only [show k ≤ i.1 by omega, show k + 1 ≤ i.1 by omega, ↓reduceDIte]
      exact hstep k (by omega)
    · by_cases hkeq : k = i.1
      · simp only [show k ≤ i.1 by omega, show ¬ k + 1 ≤ i.1 by omega, ↓reduceDIte]
        have h1 : (⟨k, by omega⟩ : Fin (m + 1)) = i := Fin.ext hkeq
        have hj_lt_m : j.1 < m := by omega
        have h2 : (⟨k + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, hpij, h2]
        exact hstep j.1 hj_lt_m
      · simp only [show ¬ k ≤ i.1 by omega, show ¬ k + 1 ≤ i.1 by omega, ↓reduceDIte]
        have h2 : (⟨k + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨k + d + 1, by omega⟩ :=
          Fin.ext (Nat.add_right_comm k 1 d)
        rw [h2]
        exact hstep (k + d) hkd_lt
  exact Nat.find_min hEx hm' ⟨q, hq0, hqm, hqstep⟩

private noncomputable def layeredConfigInterpretation (L : FirstOrder.Language) {k : ℕ}
    {State : Type} [Fintype State]
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (lengthFormula : (Ordered.language L).Formula (Fin 1))
    (tm : MultiTapeTM k Bool State) :
    FullTupleInterpretation L L01Eq (Fintype.card (Register k) + Fintype.card (Register k)) where
  rel
    | .r0 =>
      let d := Fintype.card (Register k)
      (Formula.iInf fun i : Fin d =>
          Term.equal (.var (0, Fin.castAdd d i)) (Ordered.zero L)) ⊓
        startFormula L tm.toMultiTapeNTM
          (fun r => .var (0, Fin.natAdd d (Fintype.equivFin (Register k) r)))
    | .r1 =>
      let d := Fintype.card (Register k)
      (Formula.iInf fun i : Fin d =>
          Term.equal (.var (0, Fin.castAdd d i)) (Ordered.max L)) ⊓
        acceptFormula L State
          (fun r => .var (0, Fin.natAdd d (Fintype.equivFin (Register k) r)))
    | .eq =>
      let d := Fintype.card (Register k)
      (tupleSucc L d).relabel (fun p => (p.1, Fin.castAdd d p.2)) ⊓
        stepFormula L inputFormula lengthFormula tm.toMultiTapeNTM
          (fun r => .var (0, Fin.natAdd d (Fintype.equivFin (Register k) r)))
          (fun r => .var (1, Fin.natAdd d (Fintype.equivFin (Register k) r)))

/-- Every ordered query in `Cslib.Complexity.L` reduces via a full-tuple FO interpretation to
layered functional DAG unreachability, with arbitrary power-universe padding `p ≤ M.size ^ d`. -/
theorem exists_layeredFunctionalDAG_of_mem_L {L₀ : FirstOrder.Language.{0, 0}} [L₀.IsRelational]
    (v₀ : Vocabulary L₀) {K₀ : Ordered.Query L₀}
    (hL : K₀.encodedLanguage v₀ ∈ Cslib.Complexity.L encStructure) (p : ℕ) :
    ∃ (d : ℕ) (hd : 0 < d) (I : FullTupleInterpretation L₀ L01Eq d),
      (∀ M : Ordered.Structure L₀, p ≤ M.size ^ d) ∧
      (∀ M : Ordered.Structure L₀,
        let G := I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hd) M
        ∃ (T : ℕ), Nonempty (IsLayeredFunctionalDAG (sV := G.input) T) ∧
          (M ∈ K₀ ↔ ¬ ∃ s : G, G.input.RelMap L01EqRel.r0 ![s] ∧
            CanReachTgt (sV := G.input) s)) := by
  have hCompl : (K₀.encodedLanguage v₀)ᶜ ∈ Cslib.Complexity.L encStructure :=
    Cslib.Complexity.compl_mem_L hL
  obtain ⟨f, ⟨t, c, k, State, _, tm, htm⟩, hA⟩ := hCompl
  let _ := Fintype.ofFinite State
  have hdec := htm.decidesInSpace hA
  obtain ⟨K₀', hK₀', har₀, hpow₀⟩ := v₀.exists_pow_fits State c
  let K' : ℕ := max K₀' p
  have hK' : 1 ≤ K' := hK₀'.trans (le_max_left _ _)
  have har : ∀ i : Fin v₀.count, v₀.arity i ≤ K' := fun i => (har₀ i).trans (le_max_left _ _)
  let dReg : ℕ := Fintype.card (Register k)
  have hdReg : 0 < dReg := Fintype.card_pos_iff.mpr ⟨Register.inputPos⟩
  let dCfg : ℕ := dReg + dReg
  have hdCfg : 0 < dCfg := by omega
  let IPow := v₀.orderedPowerInterpretation K' har
  let J := layeredConfigInterpretation v₀.powerLanguage v₀.inputSymbol v₀.inputLength tm
  let I := J.comp IPow
  have hd : 0 < dCfg * K' := Nat.mul_pos hdCfg hK'
  refine ⟨dCfg * K', hd, I, fun M => ?_, fun M => ?_⟩
  · have h2M : 2 ≤ M.size := M.size_ge_two
    have hK'le : p ≤ dCfg * K' := by
      have : K' ≤ dCfg * K' := Nat.le_mul_of_pos_left K' hdCfg
      exact (le_max_right K₀' p).trans this
    exact (Nat.lt_two_pow_self (n := p)).le.trans
      ((Nat.pow_le_pow_right (by omega) hK'le).trans (Nat.pow_le_pow_left h2M _))
  · dsimp only
    let G := I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hd) M
    let a := Ordered.encode v₀ M
    have ha : v₀.WellFormed a := v₀.wellFormed_encode M (Equiv.refl M)
    obtain ⟨hdec_all, -⟩ := hdec
    obtain ⟨hspace, hacc⟩ := hdec_all a
    obtain ⟨hn₀, hfit₀⟩ := hpow₀ a ha M.size_ge_two hspace
    have hpow_le : M.size ^ K₀' ≤ M.size ^ K' :=
      Nat.pow_le_pow_right (Nat.zero_lt_of_lt M.size_ge_two) (le_max_left _ _)
    let N : ℕ := M.size ^ K'
    have hN2 : 2 ≤ N := FullTupleInterpretation.two_le_pow (n := M.size) hK'
    have hn : (encStructure a).length < N := lt_of_lt_of_le hn₀ hpow_le
    have hfit : ∀ u, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
        (tm.toMultiTapeNTM.initView (encStructure a)) u → Fits N (registers u) := fun u hu r =>
      lt_of_lt_of_le (hfit₀ u hu r) hpow_le
    let P : Ordered.Structure v₀.powerLanguage :=
      IPow.toDomainInterpretation.map (IPow.admissible_toDomainInterpretation hK') M
    have hG_eq : G = J.toDomainInterpretation.map (J.admissible_toDomainInterpretation hdCfg) P :=
      FullTupleInterpretation.map_comp J IPow hK' hdCfg M
    have hP_size : P.size = N := IPow.card_toDomainInterpretation M
    let _ : Fact (2 ≤ N) := ⟨hN2⟩
    let _ := v₀.powerStructure a N
    have hP_input : IPow.inputStructure (n := M.size) = v₀.powerStructure a N :=
      v₀.inputStructure_orderedPowerInterpretation K' har hK' M
    let hP_equiv : P ≃[Ordered.language v₀.powerLanguage] Fin N :=
      { finCongr hP_size with
        map_fun' := fun {r} f x => by
          cases f with
          | inl f => exact isEmptyElim f
          | inr f =>
            cases f <;> apply Fin.ext
            · rfl
            · rfl
            · exact congrArg (· - 1) hP_size
        map_rel' := fun {r} R x => by
          cases R with
          | inl R =>
            have h1 := IPow.relMap_map_toDomainInterpretation (M := M) hK' R x
            rw [hP_input] at h1
            exact h1.symm
          | inr R => cases R <;> rfl }
    have hinputP : ∀ s (x : Fin P.size),
        (v₀.inputSymbol s).Realize (M := P) ![x] ↔ inputAt (encStructure a) x.val = s := by
      intro s x
      rw [← StrongHomClass.realize_formula hP_equiv (v₀.inputSymbol s)]
      have hEq : (hP_equiv ∘ ![x] : Fin 1 → Fin N) = ![Fin.cast hP_size x] := by
        funext i; fin_cases i; rfl
      rw [hEq, v₀.realize_inputSymbol ha hn]
      rfl
    have hlenP : ∀ x : Fin P.size,
        v₀.inputLength.Realize (M := P) ![x] ↔ (encStructure a).length = x.val := by
      intro x
      rw [← StrongHomClass.realize_formula hP_equiv v₀.inputLength]
      have hEq : (hP_equiv ∘ ![x] : Fin 1 → Fin N) = ![Fin.cast hP_size x] := by
        funext i; fin_cases i; rfl
      rw [hEq, v₀.realize_inputLength ha hn]
      rfl
    have hnP : (encStructure a).length < P.size := hP_size.symm ▸ hn
    have hfitP : ∀ u, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
        (tm.toMultiTapeNTM.initView (encStructure a)) u → Fits P.size (registers u) :=
      hP_size.symm ▸ hfit
    let hcG : G.size = P.size ^ dCfg := by rw [hG_eq]; exact J.card_toDomainInterpretation P
    let unrk (u : G) : Fin dCfg → Fin P.size := lexEquiv.symm (Fin.cast hcG u)
    let timeOf (u : G) : Fin dReg → Fin P.size := fun i => unrk u (Fin.castAdd dReg i)
    let regOf (u : G) : Register k → Fin P.size :=
      fun r => unrk u (Fin.natAdd dReg (Fintype.equivFin (Register k) r))
    have hunrk_inj : Function.Injective unrk := fun u v h =>
      Fin.cast_injective hcG (lexEquiv.symm.injective h)
    have hpair_inj : ∀ u v : G, timeOf u = timeOf v → regOf u = regOf v → u = v := by
      intro u v ht hr
      apply hunrk_inj
      funext idx
      refine Fin.addCases (fun i => congrFun ht i) (fun j => ?_) idx
      have := congrFun hr ((Fintype.equivFin (Register k)).symm j)
      simpa [regOf] using this
    have hpair_surj : ∀ (t : Fin dReg → Fin P.size) (X : Register k → Fin P.size),
        ∃ u : G, timeOf u = t ∧ regOf u = X := by
      intro t X
      let tup : Fin dCfg → Fin P.size :=
        Fin.addCases t (fun j => X ((Fintype.equivFin (Register k)).symm j))
      let u : G := Fin.cast hcG.symm (lexEquiv tup)
      refine ⟨u, funext fun i => ?_, funext fun r => ?_⟩
      · simp [timeOf, unrk, u, tup, dCfg, Fin.addCases_left]
      · have hu : unrk u = tup := by simp [unrk, u]
        change unrk u (Fin.natAdd dReg (Fintype.equivFin (Register k) r)) = X r
        rw [hu]
        dsimp only [tup]
        rw [Fin.addCases_right]
        simp
    have hRel {r : ℕ} (R : L01Eq.Relations r) (x : Fin r → G) :
        G.input.RelMap R x ↔ (J.rel R).Realize (M := P) (fun q => unrk (x q.1) q.2) := by
      rw [relMap_of_structure_eq hG_eq R x, J.relMap_map_toDomainInterpretation hdCfg R]
      rfl
    have hR0 (u : G) : G.input.RelMap L01EqRel.r0 ![u] ↔
        (∀ i, timeOf u i = 0) ∧ (∀ r, (regOf u r).val = startRegisters tm.toMultiTapeNTM r) := by
      rw [hRel L01EqRel.r0 (![u])]
      simp only [J, layeredConfigInterpretation, Formula.realize_inf, Formula.realize_iInf,
        Formula.realize_equal, Term.realize_var, realize_startFormula]
      rfl
    have hR1 (u : G) : G.input.RelMap L01EqRel.r1 ![u] ↔
        (∀ i, (timeOf u i).val = P.size - 1) ∧
          (regOf u .control).val = stateCode (none : Option State) ∧ (regOf u .output).val = 1 := by
      rw [hRel L01EqRel.r1 (![u])]
      simp only [J, layeredConfigInterpretation, Formula.realize_inf, Formula.realize_iInf,
        Formula.realize_equal, Term.realize_var, realize_acceptFormula, Fin.ext_iff]
      rfl
    have hEq (u v : G) : G.input.RelMap L01EqRel.eq ![u, v] ↔
        lexRank (timeOf v) = lexRank (timeOf u) + 1 ∧
          RegisterStep tm.toMultiTapeNTM (encStructure a)
            (fun r => (regOf u r).val) (fun r => (regOf v r).val) := by
      rw [hRel L01EqRel.eq (![u, v])]
      simp only [J, layeredConfigInterpretation, Formula.realize_inf, Formula.realize_relabel,
        realize_tupleSucc, realize_stepFormula hinputP hlenP hnP, Term.realize_var]
      rfl
    let T : ℕ := P.size ^ dReg
    have hTpos : 1 ≤ T := Nat.one_le_pow dReg P.size (by have := P.size_ge_two; omega)
    let hDAG : IsLayeredFunctionalDAG (sV := G.input) T :=
      { T_pos := hTpos
        layer := fun u => lexEquiv (timeOf u)
        src_layer := fun u hu => by
          have ht := (hR0 u).mp hu |>.1
          have htz : timeOf u = tupleZero := funext fun i => Fin.ext (by simp [ht i, tupleZero])
          change lexRank (timeOf u) = 0
          rw [htz, lexRank_tupleZero]
        tgt_layer := fun u hu => by
          have ht := (hR1 u).mp hu |>.1
          have htm : timeOf u = tupleMax := funext fun i => Fin.ext (by simp [ht i, tupleMax])
          change lexRank (timeOf u) = P.size ^ dReg - 1
          rw [htm, lexRank_tupleMax]
        edge_layer := fun u v huv => ((hEq u v).mp huv).1
        out_deg_le_one := fun u v₁ v₂ h1 h2 => by
          obtain ⟨ht1, hr1⟩ := (hEq u v₁).mp h1
          obtain ⟨ht2, hr2⟩ := (hEq u v₂).mp h2
          exact hpair_inj v₁ v₂
            (lexRank_injective (ht1.trans ht2.symm))
            (rightUnique_registerStep_fin tm.deterministic hr1 hr2) }
    refine ⟨T, ⟨hDAG⟩, ?_⟩
    have hMK : M ∈ K₀ ↔ ¬ tm.toMultiTapeNTM.Accepts (encStructure a) := by
      have h1 : a ∈ (K₀.encodedLanguage v₀)ᶜ ↔ tm.toMultiTapeNTM.Accepts (encStructure a) := hacc
      rw [Set.mem_compl_iff, mem_encodedLanguage_encode] at h1
      tauto
    rw [hMK, accepts_iff_registerStep_fin hfitP]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨X₀, Xacc, hX₀, hpath, hctrl, hout⟩
      have hcard : Fintype.card (Register k → Fin P.size) = T := by
        rw [Fintype.card_fun, Fintype.card_fin]
      obtain ⟨m, pth, hm_le, hp0, hpm, hstep⟩ := exists_short_path hpath
      rw [hcard] at hm_le
      let pad (i : ℕ) : Register k → Fin P.size :=
        if hi : i ≤ m then pth ⟨i, by omega⟩ else Xacc
      have hpad0 : pad 0 = X₀ := by simp [pad, hp0]
      have hpadT : pad (T - 1) = Xacc := by
        dsimp only [pad]
        split_ifs with hi
        · have heq : (⟨T - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
          rw [heq]; exact hpm
        · rfl
      have hpad_step : ∀ i : ℕ, i + 1 < T →
          RegisterStep tm.toMultiTapeNTM (encStructure a)
            (fun r => (pad i r).val) (fun r => (pad (i + 1) r).val) := by
        intro i hi
        dsimp only [pad]
        by_cases h1 : i < m
        · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceDIte]
          exact hstep i h1
        · by_cases h2 : i = m
          · subst h2
            simp only [le_refl, show ¬ i + 1 ≤ i by omega, ↓reduceDIte]
            have heq : pth ⟨i, by omega⟩ = Xacc := by
              change pth (Fin.last i) = Xacc; exact hpm
            rw [heq]
            exact Or.inl ⟨hctrl, rfl⟩
          · simp only [show ¬ i ≤ m by omega, show ¬ i + 1 ≤ m by omega, ↓reduceDIte]
            exact Or.inl ⟨hctrl, rfl⟩
      let vert (i : Fin T) : G := (hpair_surj (lexEquiv.symm i) (pad i.1)).choose
      have hvert_t (i : Fin T) : timeOf (vert i) = lexEquiv.symm i :=
        (hpair_surj (lexEquiv.symm i) (pad i.1)).choose_spec.1
      have hvert_r (i : Fin T) : regOf (vert i) = pad i.1 :=
        (hpair_surj (lexEquiv.symm i) (pad i.1)).choose_spec.2
      have hchain : ∀ (i : ℕ) (hi : i < T),
          Relation.ReflTransGen (fun x y => G.input.RelMap L01EqRel.eq ![x, y])
            (vert ⟨0, hTpos⟩) (vert ⟨i, hi⟩) := by
        intro i
        induction i with
        | zero => intro _; exact .refl
        | succ i ih =>
          intro hi
          refine (ih (by omega)).tail ?_
          rw [hEq, hvert_t, hvert_t, hvert_r, hvert_r]
          refine ⟨?_, hpad_step i hi⟩
          have h1 : lexRank (lexEquiv.symm (⟨i + 1, hi⟩ : Fin T)) = i + 1 :=
            congrArg Fin.val (lexEquiv.apply_symm_apply ⟨i + 1, hi⟩)
          have h0 : lexRank (lexEquiv.symm (⟨i, by omega⟩ : Fin T)) = i :=
            congrArg Fin.val (lexEquiv.apply_symm_apply ⟨i, by omega⟩)
          omega
      refine ⟨vert ⟨0, hTpos⟩, ?_, vert ⟨T - 1, Nat.sub_lt hTpos Nat.one_pos⟩,
        hchain (T - 1) _, ?_⟩
      · rw [hR0, hvert_t, hvert_r, hpad0]
        refine ⟨fun j => ?_, hX₀⟩
        have hz : lexEquiv.symm (⟨0, hTpos⟩ : Fin T) = tupleZero :=
          lexRank_injective (by
            have h0 : lexRank (lexEquiv.symm (⟨0, hTpos⟩ : Fin T)) = 0 :=
              congrArg Fin.val (lexEquiv.apply_symm_apply ⟨0, hTpos⟩)
            rw [h0, lexRank_tupleZero])
        rw [hz]; rfl
      · rw [hR1, hvert_t, hvert_r, hpadT]
        refine ⟨fun j => ?_, hctrl, hout⟩
        have hm : lexEquiv.symm (⟨T - 1, Nat.sub_lt hTpos Nat.one_pos⟩ : Fin T) = tupleMax :=
          lexRank_injective (by
            have h1 : lexRank (lexEquiv.symm (⟨T - 1, Nat.sub_lt hTpos Nat.one_pos⟩ : Fin T)) =
                T - 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
            rw [h1, lexRank_tupleMax])
        rw [hm]; rfl
    · rintro ⟨s, hs, w, hpath, hw⟩
      refine ⟨regOf s, regOf w, ((hR0 s).mp hs).2, ?_,
        ((hR1 w).mp hw).2.1, ((hR1 w).mp hw).2.2⟩
      exact Relation.ReflTransGen.lift regOf (fun u v huv => ((hEq u v).mp huv).2) s w hpath

end LayeredConfigGraph

/-- Unconditional ordered FO `L`-hardness of `CSP({0, 1}, {0}, {1}, =)` with arbitrary size lower
bound `p`. -/
theorem csp_boolEq_isLHardUnderFOLarge :
    IsLHardUnderFOLarge (@CSP L01Eq Bool BoolEqStructure) := by
  intro L₀ _ v₀ K₀ hL p
  obtain ⟨d, hd, I, hsz, hDAG⟩ := exists_layeredFunctionalDAG_of_mem_L v₀ hL p
  refine ⟨d, hd, I, hsz, fun M => ?_⟩
  obtain ⟨T, ⟨hM⟩, hiff⟩ := hDAG M
  rw [hiff]
  have hhom := hM.nonempty_hom_iff (sT := BoolEqStructure)
    (fun _ => false) (fun _ => true) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y hx hpath hy => by
      have heq : x = y := by
        clear hx hy
        induction hpath with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans hstep
      rw [← heq] at hy
      exact Bool.false_ne_true (hx.symm.trans hy))
  exact hhom.symm.trans ⟨fun h => ⟨inferInstanceAs (Finite (Fin _)), h⟩, fun h => h.2⟩

/-- Unconditional ordered FO `L`-hardness of `CSP({0, 1}, {0}, {1}, =)`. -/
theorem csp_boolEq_isLHardUnderFO :
    IsLHardUnderFO (@CSP L01Eq Bool BoolEqStructure) :=
  csp_boolEq_isLHardUnderFOLarge.isLHardUnderFO

end CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered
