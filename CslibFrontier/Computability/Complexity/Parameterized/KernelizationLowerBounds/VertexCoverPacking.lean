/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.OracleProtocol
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic OR-packing and sparsification lower bounds for Vertex Cover

This module constructs a polynomial-time quadratic OR-packing from `IndependentSet` into
`IndependentSet` and `VertexCover`, and establishes matching conditional lower bounds and
upper bounds for sparsification, compression, kernelization, and oracle communication protocols.

## Construction

Two `IndependentSet` instances are related by `Cslib.Complexity.indepSetEquiv` when they have the
same number `m` of distinct declared vertices and the same capped target `q = min (m + 1) target`.
This is a polynomial equivalence relation (`Cslib.Complexity.isPolyEquivalence_indepSetEquiv`).

Given `L` pairwise equivalent instances with `1 ≤ q ≤ m`, let `r = ceilRoot 2 L` be the smallest
integer with `L ≤ r ^ 2`. The packed graph `packIndependentSet` has `2 * q * r * m` vertices
organized into `2 * q` cliques `L_0, …, L_{q-1}` and `R_0, …, R_{q-1}` of size `r * m` each:

* Vertices of `L_a` are indexed by `(i, u) ∈ Fin r × Fin m`; non-edges across distinct `L_a, L_{a'}`
  enforce a common row index `i` and distinct vertices `u_a ≠ u_{a'}`.
* Vertices of `R_b` are indexed by `(j, v) ∈ Fin r × Fin m`; non-edges across distinct `R_b, R_{b'}`
  enforce a common column index `j`.
* Between `L_a` and `R_a`, non-edges enforce `u_a = v_a`.
* Between `L_a` and `R_b` (`a ≠ b`), edges mirror the adjacency relation of instance `(i, j)` in
  the grid, forcing `{u_0, …, u_{q-1}}` to be an independent set in instance `(i, j)`.

Applying the standard complement reduction `IndependentSet.toVertexCover` produces a `VertexCover`
instance on the same `2 * q * r * m` vertices with cover target `2 * q * r * m - 2 * q`, so both
the vertex count and the cover-size parameter are bounded by `2 * r * (n + 1) ^ 2`.

## Main results

* `Cslib.Complexity.ceilRoot`: least `r` with `L ≤ r ^ d`, computable in polynomial time.
* `Cslib.Complexity.isPolyEquivalence_indepSetEquiv`: polynomial equivalence equating vertex count
  and capped target.
* `Cslib.Complexity.packIndependentSet_mem_iff`, `Cslib.Complexity.packVertexCover_mem_iff`: exact
  OR-packing correctness into `IndependentSet` and `VertexCover`.
* `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_param`: for every real `e < 2`,
  any `O(|V| ^ e)` or `O(k ^ e)` oracle communication protocol, compression, or kernelization for
  `VertexCover` collapses `coNP ⊆ NP/poly` (and `PH = Σ₃`).
* `Cslib.Complexity.VertexCover_hasExpOracleProtocol_two`,
  `Cslib.Complexity.VertexCover_hasExpCompression_two`,
  `Cslib.Complexity.VertexCover_hasExpKernel_six`: matching upper bounds witnessing non-vacuity and
  tightness of the threshold exponent `2`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Ceiling `d`-th root in unary -/

/-- The smallest natural number `r ≤ L` with `L ≤ r ^ d` (defaulting to `L`). -/
@[expose] def ceilRoot (d L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun r => decide (L ≤ r ^ d)).getD L

/-- Computing `ceilRoot d` in unary is polynomial-time for any fixed degree `d`. -/
@[fun_prop]
theorem computableInPolyTime_ceilRoot (d : ℕ) :
    ComputableInPolyTime (ceilRoot d) encUnary encUnary := by
  unfold ceilRoot
  have hrange : ComputableInPolyTime (fun L : ℕ => List.range (L + 1)) encUnary
      (encList encUnary) :=
    range.comp (unary_add.comp (id'.prod (const 1)))
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2 ^ d))
      (encPair encUnary encUnary) encBool :=
    unary_le' (fst _ _) ((unary_pow d).comp (snd _ _))
  exact optionGetDWithInput (findWithInput hrange htest) id'

theorem ceilRoot_le (d L : ℕ) : ceilRoot d L ≤ L := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none => exact le_rfl
  | some r =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp only [Option.getD_some]
    omega

theorem le_ceilRoot_pow {d L : ℕ} (hd : 1 ≤ d) : L ≤ (ceilRoot d L) ^ d := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none =>
    simp only [Option.getD_none]
    exact Nat.le_self_pow (by omega) L
  | some r =>
    have hsat := List.find?_some h
    simpa only [Option.getD_some, decide_eq_true_eq] using hsat

theorem ceilRoot_pos {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) : 1 ≤ ceilRoot d L := by
  by_contra h0
  have heq : ceilRoot d L = 0 := by omega
  have hle := le_ceilRoot_pow (d := d) (L := L) hd
  rw [heq, zero_pow (by omega)] at hle
  omega

/-- Splitting `List.range n` around an element `u < n`. -/
theorem range_split {n u : ℕ} (hu : u < n) :
    List.range n = List.range u ++ u :: (List.range (n - (u + 1))).map (· + (u + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : u = n
    · subst h
      simp [List.range_succ]
    · have hu' : u < n := by omega
      have hsub : n + 1 - (u + 1) = (n - (u + 1)) + 1 := by omega
      rw [List.range_succ, ih hu', hsub, List.range_succ, List.map_append, List.map_singleton]
      simp only [List.append_assoc, List.cons_append]
      congr 2
      have : n - (u + 1) + (u + 1) = n := by omega
      rw [this]

theorem ceilRoot_pow_eq {d s : ℕ} (hd : 1 ≤ d) : ceilRoot d (s ^ d) = s := by
  unfold ceilRoot
  have hs_le : s ≤ s ^ d := Nat.le_self_pow (by omega) s
  have hfind : ((List.range (s ^ d + 1)).find? fun r => decide (s ^ d ≤ r ^ d)) = some s := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp, List.range s, (List.range (s ^ d + 1 - (s + 1))).map (· + (s + 1)),
      range_split (Nat.lt_succ_of_le hs_le), fun r hr => ?_⟩
    rw [List.mem_range] at hr
    have hlt := Nat.pow_lt_pow_left hr (by omega : d ≠ 0)
    simp [hlt]
  rw [hfind]
  rfl

/-! ### Polynomial equivalence relation and indexed characterization of `IndependentSet` -/

/-- Capped target `min (|V| + 1) m` of an `IndependentSet` instance, in unary. -/
@[expose] def indepSetCap (x : IndependentSetInstance) : ℕ :=
  min (x.graph.distinctVertices.length + 1) x.m

@[fun_prop]
theorem computableInPolyTime_indepSetCap :
    ComputableInPolyTime indepSetCap encIndependentSetInstance encUnary := by
  unfold indepSetCap
  exact binary_min_unary'
    (unary_add.comp (((length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))).prod (const 1)))
    (by fun_prop)

/-- Polynomial-time unary key encoding `(distinctVertices.length, indepSetCap x)` injectively. -/
@[expose] def indepSetEquivKey (x : IndependentSetInstance) : ℕ :=
  x.graph.distinctVertices.length * (x.graph.distinctVertices.length + 2) + indepSetCap x

@[fun_prop]
theorem computableInPolyTime_indepSetEquivKey :
    ComputableInPolyTime indepSetEquivKey encIndependentSetInstance encUnary := by
  unfold indepSetEquivKey
  have hn : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  exact unary_add.comp
    ((unary_mul.comp (hn.prod (unary_add.comp (hn.prod (const 2))))).prod
      computableInPolyTime_indepSetCap)

/-- Equivalence relation on `IndependentSet` instances equating vertex count and capped target. -/
@[expose] def indepSetEquiv (p : IndependentSetInstance × IndependentSetInstance) : Bool :=
  decide (indepSetEquivKey p.1 = indepSetEquivKey p.2)

theorem isPolyEquivalence_indepSetEquiv :
    IsPolyEquivalence encIndependentSetInstance indepSetEquiv :=
  IsPolyEquivalence.of_key computableInPolyTime_indepSetEquivKey

theorem indepSetEquiv_eq_true_iff {x y : IndependentSetInstance} :
    indepSetEquiv (x, y) = true ↔
      x.graph.distinctVertices.length = y.graph.distinctVertices.length ∧
        indepSetCap x = indepSetCap y := by
  simp only [indepSetEquiv, decide_eq_true_eq]
  unfold indepSetEquivKey
  constructor
  · intro h
    have hx : indepSetCap x ≤ x.graph.distinctVertices.length + 1 := Nat.min_le_left _ _
    have hy : indepSetCap y ≤ y.graph.distinctVertices.length + 1 := Nat.min_le_left _ _
    set m₁ := x.graph.distinctVertices.length
    set m₂ := y.graph.distinctVertices.length
    have hm : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m₁ + 1 ≤ m₂ := hlt
        nlinarith
      · have : m₂ + 1 ≤ m₁ := hgt
        nlinarith
    exact ⟨hm, by rw [hm] at h; omega⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- **Indexed characterization of `IndependentSet`.** An instance `(G, q)` is in `IndependentSet`
iff there is an injective map `f : Fin q → ℕ` into `Fin |V|` whose chosen distinct vertices are
pairwise non-adjacent under `G.adjBool`. -/
theorem mem_IndependentSet_iff_exists_fin (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔
      ∃ f : Fin x.m → ℕ, (∀ a, f a < x.graph.distinctVertices.length) ∧ Function.Injective f ∧
        ∀ a b, a ≠ b →
          x.graph.adjBool
            (x.graph.distinctVertices.getD (f a) 0)
            (x.graph.distinctVertices.getD (f b) 0) = false := by
  classical
  rw [IndependentSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hInd, hCard⟩
    let e : Fin x.m ≃ S := (Fintype.equivFinOfCardEq (by simp [hCard])).symm
    let f : Fin x.m → ℕ := fun a => (x.graph.vertexEquiv.symm (e a).1).val
    refine ⟨f, fun a => (x.graph.vertexEquiv.symm (e a).1).isLt, fun a b hab => ?_,
      fun a b hab => ?_⟩
    · have hfin : x.graph.vertexEquiv.symm (e a).1 = x.graph.vertexEquiv.symm (e b).1 :=
        Fin.ext hab
      exact e.injective (Subtype.ext (x.graph.vertexEquiv.symm.injective hfin))
    · have hget (c : Fin x.m) :
          x.graph.distinctVertices.getD (f c) 0 = ((e c).1 : ℕ) := by
        have := x.graph.vertexEquiv_apply (x.graph.vertexEquiv.symm (e c).1)
        simpa [f] using this.symm
      rw [hget a, hget b, Graph.adjBool_eq_false_iff]
      have hne : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
      exact hInd (e a).2 (e b).2 hne
  · rintro ⟨f, hflt, hfinj, hnonadj⟩
    let g : Fin x.m → {v // v ∈ x.graph.vertices} := fun a => x.graph.vertexEquiv ⟨f a, hflt a⟩
    have hginj : Function.Injective g := fun a b hab => by
      have := x.graph.vertexEquiv.injective hab
      exact hfinj (congrArg Fin.val this)
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have hna := hnonadj a b hab
      rw [Graph.adjBool_eq_false_iff] at hna
      have hga : (g a : ℕ) = x.graph.distinctVertices.getD (f a) 0 :=
        x.graph.vertexEquiv_apply ⟨f a, hflt a⟩
      have hgb : (g b : ℕ) = x.graph.distinctVertices.getD (f b) 0 :=
        x.graph.vertexEquiv_apply ⟨f b, hflt b⟩
      simpa only [Graph.induced_adj, hga, hgb] using hna
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

/-! ### Quadratic OR-packing into `IndependentSet` and `VertexCover` -/

namespace QuadraticPack

/-- Left vertex identifier `(a, i, u) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def leftV (r m a i u : ℕ) : ℕ := (a * r + i) * m + u

/-- Right vertex identifier `(b, j, v) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def rightV (q r m b j v : ℕ) : ℕ := q * r * m + (b * r + j) * m + v

theorem leftV_lt {q r m a i u : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
    leftV r m a i u < q * r * m := by
  unfold leftV
  have h1 : a * r + i + 1 ≤ q * r := by nlinarith
  have h2 : (a * r + i) * m + u < (a * r + i + 1) * m := by nlinarith
  have h3 : (a * r + i + 1) * m ≤ q * r * m := Nat.mul_le_mul_right m h1
  omega

theorem rightV_ge (q r m b j v : ℕ) : q * r * m ≤ rightV q r m b j v := by
  unfold rightV; omega

theorem rightV_lt {q r m b j v : ℕ} (hb : b < q) (hj : j < r) (hv : v < m) :
    rightV q r m b j v < 2 * (q * r * m) := by
  unfold rightV
  have h := leftV_lt hb hj hv
  unfold leftV at h
  omega

theorem leftV_inj {r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (hi₁ : i₁ < r) (hu₁ : u₁ < m) (hi₂ : i₂ < r) (hu₂ : u₂ < m)
    (h : leftV r m a₁ i₁ u₁ = leftV r m a₂ i₂ u₂) :
    a₁ = a₂ ∧ i₁ = i₂ ∧ u₁ = u₂ := by
  unfold leftV at h
  have hpair : a₁ * r + i₁ = a₂ * r + i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hu : u₁ = u₂ := by rw [hpair] at h; omega
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hi : i₁ = i₂ := by rw [ha] at hpair; omega
  exact ⟨ha, hi, hu⟩

theorem rightV_inj {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hj₂ : j₂ < r) (hv₂ : v₂ < m)
    (h : rightV q r m b₁ j₁ v₁ = rightV q r m b₂ j₂ v₂) :
    b₁ = b₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
  unfold rightV at h
  exact leftV_inj hj₁ hv₁ hj₂ hv₂ (by unfold leftV; omega)

/-- Enumerate all triples `(a, (i, u))` with `a < q`, `i < r`, `u < m`. -/
@[expose] def triples (q r m : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range q).flatMap fun a =>
    (List.range r).flatMap fun i =>
      (List.range m).map fun u => (a, (i, u))

theorem mem_triples_iff {q r m a i u : ℕ} :
    (a, (i, u)) ∈ triples q r m ↔ a < q ∧ i < r ∧ u < m := by
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a', ha', i', hi', u', hu', h⟩
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ i' = i ∧ u' = u := by simpa using h
    exact ⟨ha', hi', hu'⟩
  · rintro ⟨ha, hi, hu⟩
    exact ⟨a, ha, i, hi, u, hu, rfl⟩

/-- Edges among left vertices enforcing a single choice per clique, common row `i`, and distinct
vertices `u`. -/
@[expose] def leftEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun p₁ =>
    ((triples q r m).filter fun p₂ =>
      decide (p₁.1 = p₂.1) || decide (p₁.2.1 ≠ p₂.2.1) || decide (p₁.2.2 = p₂.2.2)).map fun p₂ =>
      (leftV r m p₁.1 p₁.2.1 p₁.2.2, leftV r m p₂.1 p₂.2.1 p₂.2.2)

/-- Edges among right vertices enforcing a single choice per clique and common column `j`. -/
@[expose] def rightEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun p₁ =>
    ((triples q r m).filter fun p₂ =>
      decide (p₁.1 = p₂.1) || decide (p₁.2.1 ≠ p₂.2.1)).map fun p₂ =>
      (rightV q r m p₁.1 p₁.2.1 p₁.2.2, rightV q r m p₂.1 p₂.2.1 p₂.2.2)

/-- Cross edges between left and right vertices enforcing `u_a = v_a` on matching slots and
non-adjacency in grid instance `(i, j)` across distinct slots. -/
@[expose] def crossEdges (l : List IndependentSetInstance) (q r m : ℕ) : List (ℕ × ℕ) :=
  let x₀ := l.headD default
  (triples q r m).flatMap fun p₁ =>
    ((triples q r m).filter fun p₂ =>
      if decide (p₁.1 = p₂.1) then decide (p₁.2.2 ≠ p₂.2.2)
      else
        let x := l.getD (p₁.2.1 * r + p₂.2.1) x₀
        x.graph.adjBool
          (x.graph.distinctVertices.getD p₁.2.2 0)
          (x.graph.distinctVertices.getD p₂.2.2 0)).map fun p₂ =>
      (leftV r m p₁.1 p₁.2.1 p₁.2.2, rightV q r m p₂.1 p₂.2.1 p₂.2.2)

/-- The packed `IndependentSet` graph for `l` with parameters `(q, r, m)`. -/
@[expose] def packedGraph (l : List IndependentSetInstance) (q r m : ℕ) : Graph :=
  ⟨List.range (2 * (q * r * m)), leftEdges q r m ++ rightEdges q r m ++ crossEdges l q r m⟩

private theorem mem_leftEdges_iff {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ leftEdges q r m ↔
      ∃ a₁ i₁ u₁ a₂ i₂ u₂, a₁ < q ∧ i₁ < r ∧ u₁ < m ∧ a₂ < q ∧ i₂ < r ∧ u₂ < m ∧
        (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) ∧
        e = (leftV r m a₁ i₁ u₁, leftV r m a₂ i₂ u₂) := by
  simp only [leftEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, mem_triples_iff]
  constructor
  · rintro ⟨a₁, i₁, u₁, ⟨ha₁, hi₁, hu₁⟩, a₂, i₂, u₂, ⟨⟨ha₂, hi₂, hu₂⟩, hcond⟩, rfl⟩
    exact ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, by tauto, rfl⟩
  · rintro ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, hcond, rfl⟩
    exact ⟨a₁, i₁, u₁, ⟨ha₁, hi₁, hu₁⟩, a₂, i₂, u₂, ⟨⟨ha₂, hi₂, hu₂⟩, by tauto⟩, rfl⟩

private theorem mem_rightEdges_iff {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ rightEdges q r m ↔
      ∃ b₁ j₁ v₁ b₂ j₂ v₂, b₁ < q ∧ j₁ < r ∧ v₁ < m ∧ b₂ < q ∧ j₂ < r ∧ v₂ < m ∧
        (b₁ = b₂ ∨ j₁ ≠ j₂) ∧
        e = (rightV q r m b₁ j₁ v₁, rightV q r m b₂ j₂ v₂) := by
  simp only [rightEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, mem_triples_iff]
  constructor
  · rintro ⟨b₁, j₁, v₁, ⟨hb₁, hj₁, hv₁⟩, b₂, j₂, v₂, ⟨⟨hb₂, hj₂, hv₂⟩, hcond⟩, rfl⟩
    exact ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hcond, rfl⟩
  · rintro ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hcond, rfl⟩
    exact ⟨b₁, j₁, v₁, ⟨hb₁, hj₁, hv₁⟩, b₂, j₂, v₂, ⟨⟨hb₂, hj₂, hv₂⟩, hcond⟩, rfl⟩

private theorem mem_crossEdges_iff {l : List IndependentSetInstance} {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ crossEdges l q r m ↔
      ∃ a i u b j v, a < q ∧ i < r ∧ u < m ∧ b < q ∧ j < r ∧ v < m ∧
        (if a = b then u ≠ v
         else
           let x := l.getD (i * r + j) (l.headD default)
           x.graph.adjBool
             (x.graph.distinctVertices.getD u 0)
             (x.graph.distinctVertices.getD v 0) = true) ∧
        e = (leftV r m a i u, rightV q r m b j v) := by
  simp only [crossEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    mem_triples_iff]
  constructor
  · rintro ⟨a, i, u, ⟨ha, hi, hu⟩, b, j, v, ⟨⟨hb, hj, hv⟩, hcond⟩, rfl⟩
    refine ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, ?_, rfl⟩
    by_cases hab : a = b
    · simp only [hab, decide_true, ↓reduceIte, decide_eq_true_eq] at hcond ⊢
      exact hcond
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      exact hcond
  · rintro ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, hcond, rfl⟩
    refine ⟨a, i, u, ⟨ha, hi, hu⟩, b, j, v, ⟨⟨hb, hj, hv⟩, ?_⟩, rfl⟩
    by_cases hab : a = b
    · simp only [hab, decide_true, ↓reduceIte, decide_eq_true_eq] at hcond ⊢
      exact hcond
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      exact hcond

private theorem adj_left_left {l : List IndependentSetInstance} {q r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (ha₁ : a₁ < q) (hi₁ : i₁ < r) (hu₁ : u₁ < m) (ha₂ : a₂ < q) (hi₂ : i₂ < r) (hu₂ : u₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a₁ i₁ u₁) (leftV r m a₂ i₂ u₂) ↔
      leftV r m a₁ i₁ u₁ ≠ leftV r m a₂ i₂ u₂ ∧ (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) := by
  rw [Graph.toSimpleGraph_adj]
  refine and_congr_right fun _ => ?_
  have hlt₁ := leftV_lt ha₁ hi₁ hu₁
  have hlt₂ := leftV_lt ha₂ hi₂ hu₂
  simp only [packedGraph, List.mem_append, mem_leftEdges_iff, mem_rightEdges_iff,
    mem_crossEdges_iff]
  constructor
  · rintro (((h | h) | h) | ((h | h) | h))
    · obtain ⟨_, _, _, _, _, _, _, hi₁', hu₁', _, hi₂', hu₂', hc, he⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₁ hu₁ hi₁' hu₁' h1
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₂ hu₂ hi₂' hu₂' h2
      exact hc
    · obtain ⟨b', j', v', _, _, _, _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, b', j', v', _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).2
      omega
    · obtain ⟨_, _, _, _, _, _, _, hi₁', hu₁', _, hi₂', hu₂', hc, he⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₂ hu₂ hi₁' hu₁' h1
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₁ hu₁ hi₂' hu₂' h2
      rcases hc with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    · obtain ⟨b', j', v', _, _, _, _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, b', j', v', _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).2
      omega
  · intro hc
    exact Or.inl (Or.inl (Or.inl ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, hc, rfl⟩))

private theorem adj_right_right {l : List IndependentSetInstance} {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hb₁ : b₁ < q) (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hb₂ : b₂ < q) (hj₂ : j₂ < r) (hv₂ : v₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj
        (rightV q r m b₁ j₁ v₁) (rightV q r m b₂ j₂ v₂) ↔
      rightV q r m b₁ j₁ v₁ ≠ rightV q r m b₂ j₂ v₂ ∧ (b₁ = b₂ ∨ j₁ ≠ j₂) := by
  rw [Graph.toSimpleGraph_adj]
  refine and_congr_right fun _ => ?_
  have hge₁ := rightV_ge q r m b₁ j₁ v₁
  have hge₂ := rightV_ge q r m b₂ j₂ v₂
  simp only [packedGraph, List.mem_append, mem_leftEdges_iff, mem_rightEdges_iff,
    mem_crossEdges_iff]
  constructor
  · rintro (((h | h) | h) | ((h | h) | h))
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, _, _, _, _, hj₁', hv₁', _, hj₂', hv₂', hc, he⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₁ hv₁ hj₁' hv₁' h1
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₂ hv₂ hj₂' hv₂' h2
      exact hc
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, _, _, _, _, hj₁', hv₁', _, hj₂', hv₂', hc, he⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₂ hv₂ hj₁' hv₁' h1
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₁ hv₁ hj₂' hv₂' h2
      rcases hc with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
  · intro hc
    exact Or.inl (Or.inl (Or.inr ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hc, rfl⟩))

private theorem adj_left_right {l : List IndependentSetInstance} {q r m a i u b j v : ℕ}
    (ha : a < q) (hi : i < r) (hu : u < m) (hb : b < q) (hj : j < r) (hv : v < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a i u) (rightV q r m b j v) ↔
      (if a = b then u ≠ v
       else
         let x := l.getD (i * r + j) (l.headD default)
         x.graph.adjBool
           (x.graph.distinctVertices.getD u 0)
           (x.graph.distinctVertices.getD v 0) = true) := by
  have hlt := leftV_lt ha hi hu
  have hge := rightV_ge q r m b j v
  have hne : leftV r m a i u ≠ rightV q r m b j v := by omega
  rw [Graph.toSimpleGraph_adj, and_iff_right hne]
  simp only [packedGraph, List.mem_append, mem_leftEdges_iff, mem_rightEdges_iff,
    mem_crossEdges_iff]
  constructor
  · rintro (((h | h) | h) | ((h | h) | h))
    · obtain ⟨_, _, _, _, _, _, _, _, _, ha', hi', hu', _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).2
      omega
    · obtain ⟨b', j', v', _, _, _, _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, _, _, _, _, hi', hu', _, hj', hv', hc, he⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi hu hi' hu' h1
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj hv hj' hv' h2
      exact hc
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
    · obtain ⟨_, _, _, b', j', v', _, _, _, _, _, _, _, he⟩ := h
      have := rightV_ge q r m b' j' v'
      have := (Prod.mk.inj he).2
      omega
    · obtain ⟨_, _, _, _, _, _, ha', hi', hu', _, _, _, _, he⟩ := h
      have := leftV_lt ha' hi' hu'
      have := (Prod.mk.inj he).1
      omega
  · intro hc
    exact Or.inl (Or.inr ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, hc, rfl⟩)

/-- Every vertex `< 2 * (q * r * m)` decodes uniquely to a left or right triple. -/
private theorem decode_vertex {q r m w : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hw : w < 2 * (q * r * m)) :
    (∃ a i u, a < q ∧ i < r ∧ u < m ∧ w = leftV r m a i u) ∨
    (∃ b j v, b < q ∧ j < r ∧ v < m ∧ w = rightV q r m b j v) := by
  have hmpos : 0 < m := by omega
  have hrpos : 0 < r := by omega
  by_cases hlt : w < q * r * m
  · left
    let qm := w / m
    refine ⟨qm / r, qm % r, w % m, ?_, Nat.mod_lt _ hrpos, Nat.mod_lt _ hmpos, ?_⟩
    · have hqm : qm < q * r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    · unfold leftV
      rw [mul_comm (qm / r) r, Nat.div_add_mod qm r, mul_comm qm m, Nat.div_add_mod w m]
  · right
    let w' := w - q * r * m
    have hw' : w' < q * r * m := by omega
    let qm := w' / m
    refine ⟨qm / r, qm % r, w' % m, ?_, Nat.mod_lt _ hrpos, Nat.mod_lt _ hmpos, ?_⟩
    · have hqm : qm < q * r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    · unfold rightV
      have h1 : (qm / r * r + qm % r) * m + w' % m = w' := by
        rw [mul_comm (qm / r) r, Nat.div_add_mod qm r, mul_comm qm m, Nat.div_add_mod w' m]
      omega

private theorem div_leftV {r m a i u : ℕ} (hi : i < r) (hu : u < m) :
    (leftV r m a i u / m) / r = a := by
  unfold leftV
  have h1 : ((a * r + i) * m + u) / m = a * r + i := by
    rw [mul_comm (a * r + i) m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
  have h2 : (a * r + i) / r = a := by
    rw [mul_comm a r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  rw [h1, h2]

private theorem div_rightV {q r m b j v : ℕ} (hj : j < r) (hv : v < m) :
    ((rightV q r m b j v - q * r * m) / m) / r = b := by
  have hsub : rightV q r m b j v - q * r * m = leftV r m b j v := by
    unfold rightV leftV; omega
  rw [hsub, div_leftV hj hv]

/-- **Core correctness of the quadratic packing graph** when `1 ≤ q ≤ m` and every entry of `l`
has `m` distinct vertices and target `q`. -/
theorem packedGraph_mem_IndependentSet_iff {l : List IndependentSetInstance} {q r m : ℕ}
    (hl : l ≠ []) (hq : 1 ≤ q) (hqm : q ≤ m) (hr : 1 ≤ r) (hLr : l.length ≤ r ^ 2)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q) :
    (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet ↔
      ∃ x ∈ l, x ∈ IndependentSet := by
  classical
  have hm : 1 ≤ m := le_trans hq hqm
  have hx₀_mem : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have hgetD_mem (idx : ℕ) : l.getD idx (l.headD default) ∈ l := by
    by_cases hlt : idx < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact hx₀_mem
  rw [mem_IndependentSet_iff]
  constructor
  · rintro ⟨S, hSV, hNInd⟩
    have hInd : (packedGraph l q r m).toSimpleGraph.IsIndepSet (S : Set ℕ) := hNInd.1
    have hCard : S.card = 2 * q := hNInd.2
    let slot : ℕ → ℕ := fun w =>
      if w < q * r * m then (w / m) / r else q + ((w - q * r * m) / m) / r
    have hslotL {a i u : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
        slot (leftV r m a i u) = a := by
      simp only [slot, leftV_lt ha hi hu, ↓reduceIte, div_leftV hi hu]
    have hslotR {b j v : ℕ} (hj : j < r) (hv : v < m) :
        slot (rightV q r m b j v) = q + b := by
      have hnlt : ¬ rightV q r m b j v < q * r * m := Nat.not_lt.2 (rightV_ge q r m b j v)
      simp only [slot, hnlt, ↓reduceIte, div_rightV hj hv]
    have hslot_lt : ∀ w ∈ S, slot w < 2 * q := fun w hw => by
      rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
          ⟨a, i, u, ha, hi, hu, rfl⟩ | ⟨b, j, v, hb, hj, hv, rfl⟩
      · rw [hslotL ha hi hu]; omega
      · rw [hslotR hj hv]; omega
    have hslot_inj : Set.InjOn slot S := by
      intro w₁ hw₁ w₂ hw₂ hseq
      by_contra hne
      have hna := hInd hw₁ hw₂ hne
      rcases decode_vertex hr hm (List.mem_range.1 (hSV w₁ hw₁)) with
          ⟨a₁, i₁, u₁, ha₁, hi₁, hu₁, rfl⟩ | ⟨b₁, j₁, v₁, hb₁, hj₁, hv₁, rfl⟩ <;>
        rcases decode_vertex hr hm (List.mem_range.1 (hSV w₂ hw₂)) with
          ⟨a₂, i₂, u₂, ha₂, hi₂, hu₂, rfl⟩ | ⟨b₂, j₂, v₂, hb₂, hj₂, hv₂, rfl⟩
      · rw [hslotL ha₁ hi₁ hu₁, hslotL ha₂ hi₂ hu₂] at hseq
        exact hna ((adj_left_left ha₁ hi₁ hu₁ ha₂ hi₂ hu₂).2 ⟨hne, Or.inl hseq⟩)
      · rw [hslotL ha₁ hi₁ hu₁, hslotR hj₂ hv₂] at hseq; omega
      · rw [hslotR hj₁ hv₁, hslotL ha₂ hi₂ hu₂] at hseq; omega
      · rw [hslotR hj₁ hv₁, hslotR hj₂ hv₂] at hseq
        exact hna ((adj_right_right hb₁ hj₁ hv₁ hb₂ hj₂ hv₂).2 ⟨hne, Or.inl (by omega)⟩)
    have himg : S.image slot = Finset.range (2 * q) :=
      Finset.eq_of_subset_of_card_le
        (fun s hs => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
          exact Finset.mem_range.2 (hslot_lt w hw))
        (by rw [Finset.card_image_of_injOn hslot_inj, Finset.card_range, hCard])
    have hexL : ∀ a < q, ∃ i u, i < r ∧ u < m ∧ leftV r m a i u ∈ S := fun a ha => by
      have hmem : a ∈ S.image slot := by rw [himg, Finset.mem_range]; omega
      obtain ⟨w, hw, hsw⟩ := Finset.mem_image.1 hmem
      rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
          ⟨a', i, u, ha', hi, hu, rfl⟩ | ⟨b', j, v, hb', hj, hv, rfl⟩
      · rw [hslotL ha' hi hu] at hsw
        subst hsw
        exact ⟨i, u, hi, hu, hw⟩
      · rw [hslotR hj hv] at hsw; omega
    have hexR : ∀ b < q, ∃ j v, j < r ∧ v < m ∧ rightV q r m b j v ∈ S := fun b hb => by
      have hmem : q + b ∈ S.image slot := by rw [himg, Finset.mem_range]; omega
      obtain ⟨w, hw, hsw⟩ := Finset.mem_image.1 hmem
      rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
          ⟨a', i, u, ha', hi, hu, rfl⟩ | ⟨b', j, v, hb', hj, hv, rfl⟩
      · rw [hslotL ha' hi hu] at hsw; omega
      · rw [hslotR hj hv] at hsw
        have : b' = b := by omega
        subst this
        exact ⟨j, v, hj, hv, hw⟩
    choose iL uL hiL huL hLS using fun a : Fin q => hexL a.1 a.2
    choose jR vR hjR hvR hRS using fun b : Fin q => hexR b.1 b.2
    let a0 : Fin q := ⟨0, hq⟩
    let i0 := iL a0
    let j0 := jR a0
    have hi_eq : ∀ a : Fin q, iL a = i0 := fun a => by
      by_cases ha0 : a = a0
      · rw [ha0]
      · by_contra hne
        have hveq : leftV r m a.1 (iL a) (uL a) ≠ leftV r m a0.1 i0 (uL a0) := fun h =>
          ha0 (Fin.ext (leftV_inj (hiL a) (huL a) (hiL a0) (huL a0) h).1)
        exact hInd (hLS a) (hLS a0) hveq
          ((adj_left_left a.2 (hiL a) (huL a) a0.2 (hiL a0) (huL a0)).2
            ⟨hveq, Or.inr (Or.inl hne)⟩)
    have hj_eq : ∀ b : Fin q, jR b = j0 := fun b => by
      by_cases hb0 : b = a0
      · rw [hb0]
      · by_contra hne
        have hveq : rightV q r m b.1 (jR b) (vR b) ≠ rightV q r m a0.1 j0 (vR a0) := fun h =>
          hb0 (Fin.ext (rightV_inj (hjR b) (hvR b) (hjR a0) (hvR a0) h).1)
        exact hInd (hRS b) (hRS a0) hveq
          ((adj_right_right b.2 (hjR b) (hvR b) a0.2 (hjR a0) (hvR a0)).2
            ⟨hveq, Or.inr hne⟩)
    have huv_eq : ∀ a : Fin q, uL a = vR a := fun a => by
      by_contra hne
      have hneV : leftV r m a.1 (iL a) (uL a) ≠ rightV q r m a.1 (jR a) (vR a) := by
        have := leftV_lt a.2 (hiL a) (huL a)
        have := rightV_ge q r m a.1 (jR a) (vR a)
        omega
      exact hInd (hLS a) (hRS a) hneV
        ((adj_left_right a.2 (hiL a) (huL a) a.2 (hjR a) (hvR a)).2 (by simp [hne]))
    have hu_inj : Function.Injective uL := fun a b hab => by
      by_contra hne
      have hneV : leftV r m a.1 (iL a) (uL a) ≠ leftV r m b.1 (iL b) (uL b) := fun h =>
        hne (Fin.ext (leftV_inj (hiL a) (huL a) (hiL b) (huL b) h).1)
      exact hInd (hLS a) (hLS b) hneV
        ((adj_left_left a.2 (hiL a) (huL a) b.2 (hiL b) (huL b)).2
          ⟨hneV, Or.inr (Or.inr hab)⟩)
    let x := l.getD (i0 * r + j0) (l.headD default)
    have hxmem : x ∈ l := hgetD_mem (i0 * r + j0)
    obtain ⟨hxm, hxq⟩ := heq x hxmem
    refine ⟨x, hxmem, (mem_IndependentSet_iff_exists_fin x).2 ?_⟩
    refine ⟨fun a => uL ⟨a.1, hxq ▸ a.2⟩, fun a => by rw [hxm]; exact huL _,
      fun a b hab => Fin.ext (congrArg (fun z : Fin q => z.1) (hu_inj hab)), fun a b hab => ?_⟩
    let fa : Fin q := ⟨a.1, hxq ▸ a.2⟩
    let fb : Fin q := ⟨b.1, hxq ▸ b.2⟩
    have hfab : fa.1 ≠ fb.1 := fun h => hab (Fin.ext h)
    have hneV : leftV r m fa.1 (iL fa) (uL fa) ≠ rightV q r m fb.1 (jR fb) (vR fb) := by
      have := leftV_lt fa.2 (hiL fa) (huL fa)
      have := rightV_ge q r m fb.1 (jR fb) (vR fb)
      omega
    have hnotAdj : ¬ (packedGraph l q r m).toSimpleGraph.Adj
        (leftV r m fa.1 (iL fa) (uL fa)) (rightV q r m fb.1 (jR fb) (vR fb)) :=
      hInd (hLS fa) (hRS fb) hneV
    rw [adj_left_right fa.2 (hiL fa) (huL fa) fb.2 (hjR fb) (hvR fb)] at hnotAdj
    simp only [hfab, ↓reduceIte, hi_eq fa, hj_eq fb, ← huv_eq fb] at hnotAdj
    exact Bool.eq_false_iff.2 hnotAdj
  · rintro ⟨x, hxl, hxInd⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hxl
    have hidx_r2 : idx < r * r := by
      have : r ^ 2 = r * r := sq r
      omega
    let i0 := idx / r
    let j0 := idx % r
    have hi0 : i0 < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj0 : j0 < r := Nat.mod_lt idx (by omega)
    have hgrid : i0 * r + j0 = idx := by
      rw [mul_comm i0 r]
      exact Nat.div_add_mod idx r
    have hxget : l.getD (i0 * r + j0) (l.headD default) = x := by
      rw [hgrid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
        hidx_eq]
    obtain ⟨hxm, hxq⟩ := heq x hxl
    obtain ⟨f, hflt, hfinj, hnonadj⟩ := (mem_IndependentSet_iff_exists_fin x).1 hxInd
    let u : Fin q → ℕ := fun a => f ⟨a.1, hxq.symm ▸ a.2⟩
    have hu_lt (a : Fin q) : u a < m := hxm ▸ hflt _
    have hu_inj : Function.Injective u := fun a b hab => by
      have h := hfinj hab
      exact Fin.ext (congrArg (fun z : Fin x.m => z.1) h)
    let S₁ : Finset ℕ := Finset.univ.image fun a : Fin q => leftV r m a.1 i0 (u a)
    let S₂ : Finset ℕ := Finset.univ.image fun b : Fin q => rightV q r m b.1 j0 (u b)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hw₁
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.1 hw₂
      have := leftV_lt a.2 hi0 (hu_lt a)
      have := rightV_ge q r m b.1 j0 (u b)
      omega
    have hinj₁ : Function.Injective (fun a : Fin q => leftV r m a.1 i0 (u a)) := fun a b h =>
      Fin.ext (leftV_inj hi0 (hu_lt a) hi0 (hu_lt b) h).1
    have hinj₂ : Function.Injective (fun b : Fin q => rightV q r m b.1 j0 (u b)) := fun a b h =>
      Fin.ext (rightV_inj hj0 (hu_lt a) hj0 (hu_lt b) h).1
    refine ⟨S₁ ∪ S₂, fun w hw => ?_, ⟨?_, ?_⟩⟩
    · simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
      simp only [packedGraph, List.mem_range]
      rcases hw with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have := leftV_lt a.2 hi0 (hu_lt a); omega
      · exact rightV_lt b.2 hj0 (hu_lt b)
    · intro w₁ hw₁ w₂ hw₂ hne
      simp only [S₁, S₂, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hw₁ hw₂
      rcases hw₁ with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hw₂ with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · rw [adj_left_left a.2 hi0 (hu_lt a) a'.2 hi0 (hu_lt a')]
        rintro ⟨_, h | h | h⟩
        · have ha : a = a' := Fin.ext h
          subst ha; exact hne rfl
        · exact h rfl
        · have ha : a = a' := hu_inj h
          subst ha; exact hne rfl
      · rw [adj_left_right a.2 hi0 (hu_lt a) b'.2 hj0 (hu_lt b')]
        split_ifs with hab
        · have : a = b' := Fin.ext hab
          subst this
          exact fun h => h rfl
        · rw [hxget]
          have hfa := hnonadj ⟨a.1, hxq.symm ▸ a.2⟩ ⟨b'.1, hxq.symm ▸ b'.2⟩
            (fun h => hab (congrArg (fun z : Fin x.m => z.1) h))
          exact fun h => by
            dsimp only [u] at h
            rw [hfa] at h
            exact Bool.false_ne_true h
      · rw [SimpleGraph.adj_comm, adj_left_right a'.2 hi0 (hu_lt a') b.2 hj0 (hu_lt b)]
        split_ifs with hab
        · have : a' = b := Fin.ext hab
          subst this
          exact fun h => h rfl
        · rw [hxget]
          have hfa := hnonadj ⟨a'.1, hxq.symm ▸ a'.2⟩ ⟨b.1, hxq.symm ▸ b.2⟩
            (fun h => hab (congrArg (fun z : Fin x.m => z.1) h))
          exact fun h => by
            dsimp only [u] at h
            rw [hfa] at h
            exact Bool.false_ne_true h
      · rw [adj_right_right b.2 hj0 (hu_lt b) b'.2 hj0 (hu_lt b')]
        rintro ⟨_, h | h⟩
        · have hb : b = b' := Fin.ext h
          subst hb; exact hne rfl
        · exact h rfl
    · rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega

end QuadraticPack

/-- **Quadratic OR-packing of `IndependentSet` into `IndependentSet`.**
On a nonempty list of equivalent instances with common `(m, q)`:
- if `q = 0`, outputs the trivial yes-instance `(⟨[], []⟩, 0)`;
- if `q > m`, outputs the trivial no-instance `(⟨[], []⟩, 1)`;
- if `1 ≤ q ≤ m`, outputs `(packedGraph l q (ceilRoot 2 l.length) m, 2 * q)`. -/
@[expose] def packIndependentSet (l : List IndependentSetInstance) : IndependentSetInstance :=
  let x₀ := l.headD default
  let m := x₀.graph.distinctVertices.length
  let q := indepSetCap x₀
  if q = 0 then ⟨⟨[], []⟩, 0⟩
  else if m < q then ⟨⟨[], []⟩, 1⟩
  else ⟨QuadraticPack.packedGraph l q (ceilRoot 2 l.length) m, 2 * q⟩

/-- **Quadratic OR-packing of `IndependentSet` into `VertexCover`.** -/
@[expose] def packVertexCover (l : List IndependentSetInstance) : VertexCoverInstance :=
  IndependentSet.toVertexCover (packIndependentSet l)

/-- Correctness of `packIndependentSet` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packIndependentSet_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packIndependentSet l ∈ IndependentSet ↔ ∃ x ∈ l, x ∈ IndependentSet := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have hall : ∀ x ∈ l,
      x.graph.distinctVertices.length = (l.headD default).graph.distinctVertices.length ∧
        indepSetCap x = indepSetCap (l.headD default) := fun x hx =>
    indepSetEquiv_eq_true_iff.1 (hrel x hx _ hx₀)
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · refine ⟨fun _ => ⟨l.headD default, hx₀, ?_⟩, fun _ => ?_⟩
    · have hm0 : (l.headD default).m = 0 := by
        unfold indepSetCap at hq0
        omega
      rw [mem_IndependentSet_iff]
      exact ⟨∅, by simp, ⟨fun _ hv => by simp at hv, by rw [hm0]; simp⟩⟩
    · rw [mem_IndependentSet_iff]
      exact ⟨∅, by simp, ⟨fun _ hv => by simp at hv, by simp⟩⟩
  · refine ⟨fun h => ?_, fun ⟨x, hx, hxInd⟩ => ?_⟩
    · rw [mem_IndependentSet_iff] at h
      obtain ⟨S, hSV, _, hcard⟩ := h
      have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => by
        simpa using hSV v hv
      simp [hS0] at hcard
    · obtain ⟨hxm, hxq⟩ := hall x hx
      have hgt : x.graph.distinctVertices.length < x.m := by
        unfold indepSetCap at hxq hmq
        omega
      rw [mem_IndependentSet_iff] at hxInd
      obtain ⟨S, hSV, _, hcard⟩ := hxInd
      have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv => List.mem_toFinset.2 (hSV v hv)
      have hle := Finset.card_le_card hsub
      rw [← Graph.length_distinctVertices, hcard] at hle
      omega
  · have hq1 : 1 ≤ indepSetCap (l.headD default) := by omega
    have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.distinctVertices.length := by
      omega
    have hL1 : 1 ≤ l.length := List.length_pos_iff.2 hl
    have hr1 : 1 ≤ ceilRoot 2 l.length := ceilRoot_pos (by omega) hL1
    have hLr : l.length ≤ (ceilRoot 2 l.length) ^ 2 := le_ceilRoot_pow (by omega)
    refine QuadraticPack.packedGraph_mem_IndependentSet_iff hl hq1 hqm hr1 hLr fun x hx => ?_
    obtain ⟨hxm, hxq⟩ := hall x hx
    refine ⟨hxm, ?_⟩
    have hxq' : min ((l.headD default).graph.distinctVertices.length + 1) x.m =
        indepSetCap (l.headD default) := by
      unfold indepSetCap at hxq
      rwa [hxm] at hxq
    omega

/-- Correctness of `packVertexCover` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packVertexCover_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packVertexCover l ∈ VertexCover ↔ ∃ x ∈ l, x ∈ IndependentSet :=
  (IndependentSet.toVertexCover_mem_iff _).trans (packIndependentSet_mem_iff hl hrel)

/-- Vertex-count bound for `packIndependentSet`. -/
theorem packIndependentSet_vertices_le (l : List IndependentSetInstance) :
    (packIndependentSet l).graph.distinctVertices.length ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 := by
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · simp [Graph.length_distinctVertices]
  · simp [Graph.length_distinctVertices]
  · simp only [QuadraticPack.packedGraph, Graph.length_distinctVertices, List.toFinset_range,
      Finset.card_range]
    have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.vertices.toFinset.card := by
      rw [← Graph.length_distinctVertices]
      omega
    set m := (l.headD default).graph.vertices.toFinset.card
    set q := indepSetCap (l.headD default)
    set r := ceilRoot 2 l.length
    have hqm' : q ≤ m := hqm
    have h1 : q * m ≤ (m + 1) ^ 2 := by nlinarith
    change 2 * (q * r * m) ≤ 2 * r * (m + 1) ^ 2
    calc 2 * (q * r * m) = 2 * r * (q * m) := by ring
      _ ≤ 2 * r * (m + 1) ^ 2 := Nat.mul_le_mul_left _ h1

/-- Vertex-count bound for `packVertexCover` (same underlying graph as `packIndependentSet`). -/
theorem packVertexCover_vertices_le (l : List IndependentSetInstance) :
    (packVertexCover l).graph.distinctVertices.length ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 :=
  packIndependentSet_vertices_le l

/-- Parameter bound for `packVertexCover`: the cover target is at most the vertex count + 1,
and in particular at most `2 * r * (m + 1) ^ 2` when `1 ≤ r` or `1 ≤ m`. -/
theorem packVertexCover_k_le (l : List IndependentSetInstance) :
    (packVertexCover l).k ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 + 1 := by
  unfold packVertexCover IndependentSet.toVertexCover
  dsimp only
  have hV := packIndependentSet_vertices_le l
  rw [Graph.length_distinctVertices] at hV
  split_ifs <;> omega

/-! ### Polynomial-time computability of the quadratic packing -/

section PolyTime

private theorem computableInPolyTime_triples :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.triples p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary)
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary := (fst _ _).fst'
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary := (fst _ _).snd'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  unfold QuadraticPack.triples
  refine flatMapWithInput (range.comp hq) ?_
  refine flatMapWithInput (range.comp (hr.comp (fst _ _))) ?_
  refine mapWithInput (range.comp (hm.comp ((fst _ _).comp (fst _ _)))) ?_
  exact ((snd _ _).comp ((fst _ _).comp (fst _ _))).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))

private theorem computableInPolyTime_leftEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.leftEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encT := encPair encUnary (encPair encUnary encUnary)
  unfold QuadraticPack.leftEdges
  refine flatMapWithInput computableInPolyTime_triples ?_
  have hflt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
        (QuadraticPack.triples q.1.1.1 q.1.1.2 q.1.2).filter fun p₂ =>
          decide (q.2.1 = p₂.1) || decide (q.2.2.1 ≠ p₂.2.1) || decide (q.2.2.2 = p₂.2.2))
      (encPair encIn encT) (encList encT) := by
    refine filterWithInput (computableInPolyTime_triples.comp (fst _ _)) ?_
    have hp1 : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2)
        (encPair (encPair encIn encT) encT) encT := (fst _ _).snd'
    have hp2 : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2)
        (encPair (encPair encIn encT) encT) encT := snd _ _
    exact bool_or' (bool_or' (decide_eq' hp1.fst' hp2.fst')
      (ComputableInPolyTime.of_enc_eq
        (ite' (decide_eq' hp1.snd'.fst' hp2.snd'.fst') (const false) (const true))
        (fun s => congrArg encBool (by by_cases h : s.1.2.2.1 = s.2.2.1 <;> simp [h]))))
      (decide_eq' hp1.snd'.snd' hp2.snd'.snd')
  refine mapWithInput hflt ?_
  have hr : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.1.2)
      (encPair (encPair encIn encT) encT) encUnary := (fst _ _).fst'.fst'.snd'
  have hm : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.2)
      (encPair (encPair encIn encT) encT) encUnary := (fst _ _).fst'.snd'
  have hp1 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2)
      (encPair (encPair encIn encT) encT) encT := (fst _ _).snd'
  have hp2 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2)
      (encPair (encPair encIn encT) encT) encT := snd _ _
  have hv1 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.leftV s.1.1.1.2 s.1.1.2 s.1.2.1 s.1.2.2.1 s.1.2.2.2)
      (encPair (encPair encIn encT) encT) encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp1.fst'.prod hr)).prod hp1.snd'.fst')).prod hm)).prod hp1.snd'.snd'))
  have hv2 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.leftV s.1.1.1.2 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2)
      (encPair (encPair encIn encT) encT) encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp2.fst'.prod hr)).prod hp2.snd'.fst')).prod hm)).prod hp2.snd'.snd'))
  exact hv1.prod hv2

private theorem computableInPolyTime_rightEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.rightEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encT := encPair encUnary (encPair encUnary encUnary)
  unfold QuadraticPack.rightEdges
  refine flatMapWithInput computableInPolyTime_triples ?_
  have hflt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
        (QuadraticPack.triples q.1.1.1 q.1.1.2 q.1.2).filter fun p₂ =>
          decide (q.2.1 = p₂.1) || decide (q.2.2.1 ≠ p₂.2.1))
      (encPair encIn encT) (encList encT) := by
    refine filterWithInput (computableInPolyTime_triples.comp (fst _ _)) ?_
    have hp1 : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2)
        (encPair (encPair encIn encT) encT) encT := (fst _ _).snd'
    have hp2 : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2)
        (encPair (encPair encIn encT) encT) encT := snd _ _
    exact bool_or' (decide_eq' hp1.fst' hp2.fst')
      (ComputableInPolyTime.of_enc_eq
        (ite' (decide_eq' hp1.snd'.fst' hp2.snd'.fst') (const false) (const true))
        (fun s => congrArg encBool (by by_cases h : s.1.2.2.1 = s.2.2.1 <;> simp [h])))
  refine mapWithInput hflt ?_
  have hq : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.1.1)
      (encPair (encPair encIn encT) encT) encUnary := (fst _ _).fst'.fst'.fst'
  have hr : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.1.2)
      (encPair (encPair encIn encT) encT) encUnary := (fst _ _).fst'.fst'.snd'
  have hm : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.2)
      (encPair (encPair encIn encT) encT) encUnary := (fst _ _).fst'.snd'
  have hB : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.1.1 * s.1.1.1.2 * s.1.1.2)
      (encPair (encPair encIn encT) encT) encUnary :=
    unary_mul.comp ((unary_mul.comp (hq.prod hr)).prod hm)
  have hp1 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2)
      (encPair (encPair encIn encT) encT) encT := (fst _ _).snd'
  have hp2 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2)
      (encPair (encPair encIn encT) encT) encT := snd _ _
  have hv1 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.rightV s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2.1 s.1.2.2.1 s.1.2.2.2)
      (encPair (encPair encIn encT) encT) encNat :=
    unary_to_binary.comp (unary_add.comp ((unary_add.comp (hB.prod
      (unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp1.fst'.prod hr)).prod hp1.snd'.fst')).prod hm)))).prod hp1.snd'.snd'))
  have hv2 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.rightV s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2)
      (encPair (encPair encIn encT) encT) encNat :=
    unary_to_binary.comp (unary_add.comp ((unary_add.comp (hB.prod
      (unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp2.fst'.prod hr)).prod hp2.snd'.fst')).prod hm)))).prod hp2.snd'.snd'))
  exact hv1.prod hv2

private theorem computableInPolyTime_crossEdges :
    ComputableInPolyTime
      (fun p : List IndependentSetInstance × ((ℕ × ℕ) × ℕ) =>
        QuadraticPack.crossEdges p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encList encIndependentSetInstance) (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encNat encNat)) := by
  let encL := encList encIndependentSetInstance
  let encQRM := encPair (encPair encUnary encUnary) encUnary
  let encIn := encPair encL encQRM
  let encT := encPair encUnary (encPair encUnary encUnary)
  unfold QuadraticPack.crossEdges
  have htr : ComputableInPolyTime
      (fun p : List IndependentSetInstance × ((ℕ × ℕ) × ℕ) =>
        QuadraticPack.triples p.2.1.1 p.2.1.2 p.2.2) encIn (encList encT) :=
    computableInPolyTime_triples.comp (snd _ _)
  refine flatMapWithInput htr ?_
  have hflt : ComputableInPolyTime
      (fun q : (List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ) =>
        (QuadraticPack.triples q.1.2.1.1 q.1.2.1.2 q.1.2.2).filter fun p₂ =>
          if decide (q.2.1 = p₂.1) then decide (q.2.2.2 ≠ p₂.2.2)
          else
            let x := q.1.1.getD (q.2.2.1 * q.1.2.1.2 + p₂.2.1) (q.1.1.headD default)
            x.graph.adjBool
              (x.graph.distinctVertices.getD q.2.2.2 0)
              (x.graph.distinctVertices.getD p₂.2.2 0))
      (encPair encIn encT) (encList encT) := by
    refine filterWithInput (htr.comp (fst _ _)) ?_
    let encS := encPair (encPair encIn encT) encT
    have hl : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.1.1) encS encL := (fst _ _).fst'.fst'
    have hr : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.1.2.1.2) encS encUnary := (fst _ _).fst'.snd'.fst'.snd'
    have hp1 : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.2) encS encT := (fst _ _).snd'
    have hp2 : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.2) encS encT := snd _ _
    have hidx : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1) encS encUnary :=
      unary_add.comp ((unary_mul.comp (hp1.snd'.fst'.prod hr)).prod hp2.snd'.fst')
    have hx : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.1.1.getD (s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1) (s.1.1.1.headD default))
        encS encIndependentSetInstance := by
      have hget := listGetDWithInput hl hidx default
      have hlen := (length_list encIndependentSetInstance).comp hl
      have hhd := (headD (encA := encIndependentSetInstance) default).comp hl
      have heq :
          (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
            s.1.1.1.getD (s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1) (s.1.1.1.headD default)) =
          fun s =>
            if decide (s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1 < s.1.1.1.length) then
              s.1.1.1.getD (s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1) default
            else s.1.1.1.headD default := by
        funext s
        split_ifs with h
        · rw [decide_eq_true_eq] at h
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        · rw [Bool.not_eq_true, decide_eq_false_iff_not, not_lt] at h
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      rw [heq]
      exact ite' (unary_lt' hidx hlen) hget hhd
    have hG : ComputableInPolyTime
        (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (s.1.1.1.getD (s.1.2.2.1 * s.1.1.2.1.2 + s.2.2.1) (s.1.1.1.headD default)).graph)
        encS encGraph := encIndependentSetInstance_graph_polyTime hx
    have hdV := Graph.computableInPolyTime_distinctVertices.comp hG
    have hu := listGetDWithInput hdV hp1.snd'.snd' 0
    have hv := listGetDWithInput hdV hp2.snd'.snd' 0
    exact ite' (decide_eq' hp1.fst' hp2.fst')
      (ComputableInPolyTime.of_enc_eq
        (ite' (decide_eq' hp1.snd'.snd' hp2.snd'.snd') (const false) (const true))
        (fun s => congrArg encBool (by by_cases h : s.1.2.2.2 = s.2.2.2 <;> simp [h])))
      (Graph.computableInPolyTime_adjBool_comp hG hu hv)
  refine mapWithInput hflt ?_
  let encS := encPair (encPair encIn encT) encT
  have hq : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.2.1.1) encS encUnary := (fst _ _).fst'.snd'.fst'.fst'
  have hr : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.2.1.2) encS encUnary := (fst _ _).fst'.snd'.fst'.snd'
  have hm : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.2.2) encS encUnary := (fst _ _).fst'.snd'.snd'
  have hB : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.2.1.1 * s.1.1.2.1.2 * s.1.1.2.2) encS encUnary :=
    unary_mul.comp ((unary_mul.comp (hq.prod hr)).prod hm)
  have hp1 : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.2) encS encT := (fst _ _).snd'
  have hp2 : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.2) encS encT := snd _ _
  have hv1 : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.leftV s.1.1.2.1.2 s.1.1.2.2 s.1.2.1 s.1.2.2.1 s.1.2.2.2) encS encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp1.fst'.prod hr)).prod hp1.snd'.fst')).prod hm)).prod hp1.snd'.snd'))
  have hv2 : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        QuadraticPack.rightV s.1.1.2.1.1 s.1.1.2.1.2 s.1.1.2.2 s.2.1 s.2.2.1 s.2.2.2) encS encNat :=
    unary_to_binary.comp (unary_add.comp ((unary_add.comp (hB.prod
      (unary_mul.comp ((unary_add.comp
        ((unary_mul.comp (hp2.fst'.prod hr)).prod hp2.snd'.fst')).prod hm)))).prod hp2.snd'.snd'))
  exact hv1.prod hv2

/-- `packIndependentSet` is computable in polynomial time. -/
theorem computableInPolyTime_packIndependentSet :
    ComputableInPolyTime packIndependentSet (encList encIndependentSetInstance)
      encIndependentSetInstance := by
  let encL := encList encIndependentSetInstance
  have hx₀ : ComputableInPolyTime (fun l : List IndependentSetInstance => l.headD default)
      encL encIndependentSetInstance := headD (encA := encIndependentSetInstance) default
  have hm : ComputableInPolyTime
      (fun l : List IndependentSetInstance => (l.headD default).graph.distinctVertices.length)
      encL encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        (encIndependentSetInstance_graph_polyTime hx₀))
  have hq : ComputableInPolyTime
      (fun l : List IndependentSetInstance => indepSetCap (l.headD default)) encL encUnary :=
    computableInPolyTime_indepSetCap.comp hx₀
  have hr : ComputableInPolyTime
      (fun l : List IndependentSetInstance => ceilRoot 2 l.length) encL encUnary :=
    (computableInPolyTime_ceilRoot 2).comp (length_list encIndependentSetInstance)
  have hqrm := (hq.prod hr).prod hm
  have hB : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        indepSetCap (l.headD default) * ceilRoot 2 l.length *
          (l.headD default).graph.distinctVertices.length) encL encUnary :=
    unary_mul.comp ((unary_mul.comp (hq.prod hr)).prod hm)
  have hV : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        List.range (2 * (indepSetCap (l.headD default) * ceilRoot 2 l.length *
          (l.headD default).graph.distinctVertices.length))) encL (encList encNat) :=
    ((map unary_to_binary).comp (range.comp (unary_mul.comp ((const 2).prod hB)))).of_enc_eq
      fun _ => by simp
  have hE : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        QuadraticPack.leftEdges (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length ++
          QuadraticPack.rightEdges (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length ++
          QuadraticPack.crossEdges l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length)
      encL (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      (((listAppend (encPair encNat encNat)).comp
        ((computableInPolyTime_leftEdges.comp hqrm).prod
          (computableInPolyTime_rightEdges.comp hqrm))).prod
        (computableInPolyTime_crossEdges.comp (id'.prod hqrm)))
  have hG : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        QuadraticPack.packedGraph l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
          (l.headD default).graph.distinctVertices.length) encL encGraph :=
    encGraph_mk_polyTime hV hE
  have h2q : ComputableInPolyTime
      (fun l : List IndependentSetInstance => 2 * indepSetCap (l.headD default)) encL encNat :=
    unary_to_binary.comp (unary_mul.comp ((const 2).prod hq))
  have hbody := encIndependentSetInstance_mk_polyTime hG h2q
  have heq : packIndependentSet = fun l =>
      if decide (indepSetCap (l.headD default) = 0) then ⟨⟨[], []⟩, 0⟩
      else if decide
        ((l.headD default).graph.distinctVertices.length < indepSetCap (l.headD default))
        then ⟨⟨[], []⟩, 1⟩
      else ⟨QuadraticPack.packedGraph l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
        (l.headD default).graph.distinctVertices.length, 2 * indepSetCap (l.headD default)⟩ := by
    funext l
    simp only [packIndependentSet, decide_eq_true_eq]
  rw [heq]
  exact ite' (decide_eq' hq (const 0)) (const _) (ite' (unary_lt' hm hq) (const _) hbody)

/-- `packVertexCover` is computable in polynomial time. -/
theorem computableInPolyTime_packVertexCover :
    ComputableInPolyTime packVertexCover (encList encIndependentSetInstance)
      encVertexCoverInstance :=
  IndependentSet.computableInPolyTime_toVertexCover.comp computableInPolyTime_packIndependentSet

end PolyTime

/-! ### Conditional `O(|V| ^ (2 - ε))` and `O(k ^ (2 - ε))` lower bounds -/

private theorem head_distinctVertices_le_of_mem_len {l : List IndependentSetInstance} {n : ℕ}
    (hl : l ≠ []) (hlen : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (l.headD default).graph.distinctVertices.length ≤ n := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have h1 := (l.headD default).graph.length_distinctVertices_le
  have h2 : (encGraph (l.headD default).graph).length ≤
      (encIndependentSetInstance (l.headD default)).length := by
    rw [encIndependentSetInstance_apply]
    exact length_le_encPair_left encGraph encNat ((l.headD default).graph, (l.headD default).m)
  exact (h1.trans h2).trans (hlen _ hx₀)

/-- **Quadratic sparsification lower bound for `VertexCover` parameterized by `|V|` (oracle
protocols).** For every real `e < 2`, any oracle communication protocol for `VertexCover` of cost
`O(|V| ^ e)` bits collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  refine coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun l hl hrel => packVertexCover_mem_iff hl hrel) (K := 2) (E := 2)
    (fun n s l hs hlen hl _ => ?_) h encC
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hV := packVertexCover_vertices_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hV
  exact hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2))

/-- **Quadratic kernelization / oracle-protocol lower bound for `VertexCover` parameterized by
target `k`.** For every real `e < 2`, any oracle communication protocol for `VertexCover` of cost
`O(k ^ e)` bits collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  refine coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun l hl hrel => packVertexCover_mem_iff hl hrel) (K := 3) (E := 2)
    (fun n s l hs hlen hl _ => ?_) h encC
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hk := packVertexCover_k_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hk
  have h1 : 1 ≤ s * (n + 1) ^ 2 := Nat.mul_pos hs (Nat.one_le_pow 2 _ (Nat.succ_pos n))
  have h2 : 2 * s * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 ≤
      2 * s * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have h3 : 2 * s * (n + 1) ^ 2 + 1 ≤ 3 * s * (n + 1) ^ 2 := by nlinarith
  exact hk.trans (Nat.add_le_add_right h2 1 |>.trans h3)

/-- **Quadratic compression lower bound for `VertexCover` parameterized by target `k`.**
For every real `e < 2`, any compression of `VertexCover` of bit-size `O(k ^ e)` collapses
`coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expCompression_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpCompression encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  have hκPoly : PolyBounded (fun l : List IndependentSetInstance =>
      (encList encIndependentSetInstance l).length) (fun l => (packVertexCover l).k) := by
    have h1 : PolyBounded (fun l : List IndependentSetInstance =>
        (encList encIndependentSetInstance l).length)
        (fun l => 2 * (encList encIndependentSetInstance l).length *
          ((encList encIndependentSetInstance l).length + 1) ^ 2 + 1) := by growth_poly
    refine h1.mono fun l => (packVertexCover_k_le l).trans ?_
    have hr : ceilRoot 2 l.length ≤ (encList encIndependentSetInstance l).length :=
      (ceilRoot_le 2 l.length).trans (length_le_length_encList _ l)
    have hm : (l.headD default).graph.distinctVertices.length ≤
        (encList encIndependentSetInstance l).length := by
      cases l with
      | nil =>
        have : (default : IndependentSetInstance).graph.distinctVertices.length = 0 := by decide
        simp [this]
      | cons x xs =>
        have h1 := x.graph.length_distinctVertices_le
        have h2 : (encGraph x.graph).length ≤ (encIndependentSetInstance x).length := by
          rw [encIndependentSetInstance_apply]
          exact length_le_encPair_left encGraph encNat (x.graph, x.m)
        have h3 := SizedListEncoding.length_elem_le
          (encA := encIndependentSetInstance) (encL := encList encIndependentSetInstance)
          (x :: xs) x List.mem_cons_self
        exact (h1.trans h2).trans h3
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr)
        (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)) 1
  refine coNP_subset_NPPoly_of_expCompression_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    hκPoly (fun l hl hrel => packVertexCover_mem_iff hl hrel) (K := 3) (E := 2)
    (fun n s l hs hlen hl _ => ?_) h encC
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hk := packVertexCover_k_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hk
  have h1 : 1 ≤ s * (n + 1) ^ 2 := Nat.mul_pos hs (Nat.one_le_pow 2 _ (Nat.succ_pos n))
  have h2 : 2 * s * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 ≤
      2 * s * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have h3 : 2 * s * (n + 1) ^ 2 + 1 ≤ 3 * s * (n + 1) ^ 2 := by nlinarith
  exact hk.trans (Nat.add_le_add_right h2 1 |>.trans h3)

/-- **Quadratic kernelization lower bound for `VertexCover` parameterized by target `k`.** -/
theorem coNP_subset_NPPoly_of_expKernel_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he h.hasExpOracleProtocol encC

/-- **Quadratic sparsification lower bound for `IndependentSet` parameterized by `|V|`.** -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_IndependentSet_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encIndependentSetInstance
      (fun x => x.graph.distinctVertices.length) IndependentSet e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  refine coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packIndependentSet
    (fun l hl hrel => packIndependentSet_mem_iff hl hrel) (K := 2) (E := 2)
    (fun n s l hs hlen hl _ => ?_) h encC
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hV := packIndependentSet_vertices_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hV
  exact hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2))

/-- Polynomial-hierarchy collapse `PH = Σ₃` from any `O(k ^ e)` (`e < 2`) oracle communication
protocol for `VertexCover`. -/
theorem PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he h)

/-! ### Matching upper bounds (non-vacuity and sharpness at exponent `2`) -/

/-- Adjacency-matrix bit-string representation of a `VertexCover` instance of length
`|V| ^ 2 + |V| + 3`: unary prefix encoding `(q, |V|)` with `q = min (|V| + 1) k`, followed by the
`|V| × |V|` adjacency bits on `distinctVertices`. -/
@[expose] def vertexCoverMatrixCode (x : VertexCoverInstance) : List Bool :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let q := min (n + 1) x.k
  List.replicate q true ++ [false] ++ List.replicate (n + 1 - q) true ++ [false] ++
    (List.range n).flatMap fun u =>
      (List.range n).map fun v => x.graph.adjBool (vs.getD u 0) (vs.getD v 0)

theorem length_vertexCoverMatrixCode (x : VertexCoverInstance) :
    (vertexCoverMatrixCode x).length =
      x.graph.distinctVertices.length ^ 2 + x.graph.distinctVertices.length + 3 := by
  unfold vertexCoverMatrixCode
  dsimp only
  have hq : min (x.graph.distinctVertices.length + 1) x.k ≤ x.graph.distinctVertices.length + 1 :=
    Nat.min_le_left _ _
  have hflat : ((List.range x.graph.distinctVertices.length).flatMap fun u =>
      (List.range x.graph.distinctVertices.length).map fun v =>
        x.graph.adjBool (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).length =
      x.graph.distinctVertices.length * x.graph.distinctVertices.length := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [List.length_append, List.length_replicate, List.length_singleton, hflat, sq]
  omega

/-- Two `VertexCover` instances with the same `vertexCoverMatrixCode` have identical membership in
`VertexCover`. -/
theorem mem_VertexCover_iff_of_matrixCode_eq {x y : VertexCoverInstance}
    (heq : vertexCoverMatrixCode x = vertexCoverMatrixCode y) :
    x ∈ VertexCover ↔ y ∈ VertexCover := by
  set n₁ := x.graph.distinctVertices.length
  set n₂ := y.graph.distinctVertices.length
  set q₁ := min (n₁ + 1) x.k
  set q₂ := min (n₂ + 1) y.k
  have hq₁ : q₁ ≤ n₁ + 1 := Nat.min_le_left _ _
  have hq₂ : q₂ ≤ n₂ + 1 := Nat.min_le_left _ _
  have hsplit : ∀ a b : ℕ, ∀ rest₁ rest₂ : List Bool,
      List.replicate a true ++ false :: rest₁ = List.replicate b true ++ false :: rest₂ →
      a = b ∧ rest₁ = rest₂ := by
    intro a b rest₁ rest₂ h
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
    | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hab, hr⟩ := ih b h
        exact ⟨by omega, hr⟩
  have h1 : List.replicate q₁ true ++ false ::
      (List.replicate (n₁ + 1 - q₁) true ++ false ::
        ((List.range n₁).flatMap fun u => (List.range n₁).map fun v =>
          x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0))) =
      List.replicate q₂ true ++ false ::
      (List.replicate (n₂ + 1 - q₂) true ++ false ::
        ((List.range n₂).flatMap fun u => (List.range n₂).map fun v =>
          y.graph.adjBool (y.graph.distinctVertices.getD u 0)
            (y.graph.distinctVertices.getD v 0))) := by
    dsimp only [vertexCoverMatrixCode] at heq
    simpa only [n₁, n₂, q₁, q₂, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using heq
  obtain ⟨hq_eq, hrest₁⟩ := hsplit q₁ q₂ _ _ h1
  obtain ⟨hr_eq, hadj_eq⟩ := hsplit (n₁ + 1 - q₁) (n₂ + 1 - q₂) _ _ hrest₁
  have hn_eq : n₁ = n₂ := by omega
  have hadj : ∀ u v, u < n₁ → v < n₁ →
      x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0) =
      y.graph.adjBool (y.graph.distinctVertices.getD u 0) (y.graph.distinctVertices.getD v 0) := by
    intro u v hu hv
    have hget := congrArg (fun L : List Bool => L.getD (u * n₁ + v) false) hadj_eq
    have hidx (G : Graph) :
        ((List.range n₁).flatMap fun u' => (List.range n₁).map fun v' =>
            G.adjBool (G.distinctVertices.getD u' 0) (G.distinctVertices.getD v' 0)).getD
          (u * n₁ + v) false =
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
      let row : ℕ → List Bool := fun u' => (List.range n₁).map fun v' =>
        G.adjBool (G.distinctVertices.getD u' 0) (G.distinctVertices.getD v' 0)
      change ((List.range n₁).flatMap row).getD (u * n₁ + v) false = _
      rw [range_split hu, List.flatMap_append, List.flatMap_cons]
      have hprefLen : ((List.range u).flatMap row).length = u * n₁ := by
        rw [List.length_flatMap]
        simp only [row, List.length_map, List.length_range, List.map_const', List.sum_replicate,
          smul_eq_mul]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprefLen,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [row]; omega),
        List.getElem?_map, List.getElem?_range hv]
      rfl
    have hx' := hidx x.graph
    have hy' := hidx y.graph
    rw [hn_eq] at hget
    rw [← hx', ← hy']
    simpa [hn_eq] using hget
  -- Transfer vertex covers along the bijection `x.graph.vertexEquiv` and `y.graph.vertexEquiv`.
  let e : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ y.graph.vertices} :=
    x.graph.vertexEquiv.symm.trans ((finCongr hn_eq).trans y.graph.vertexEquiv)
  have he_adj : ∀ u v : {v // v ∈ x.graph.vertices},
      x.graph.induced.Adj u v ↔ y.graph.induced.Adj (e u) (e v) := fun u v => by
    have hu : (u : ℕ) = x.graph.distinctVertices.getD (x.graph.vertexEquiv.symm u).1 0 := by
      simpa using x.graph.vertexEquiv_apply (x.graph.vertexEquiv.symm u)
    have hv : (v : ℕ) = x.graph.distinctVertices.getD (x.graph.vertexEquiv.symm v).1 0 := by
      simpa using x.graph.vertexEquiv_apply (x.graph.vertexEquiv.symm v)
    have heu : (e u : ℕ) = y.graph.distinctVertices.getD (x.graph.vertexEquiv.symm u).1 0 := by
      simpa [e] using y.graph.vertexEquiv_apply (finCongr hn_eq (x.graph.vertexEquiv.symm u))
    have hev : (e v : ℕ) = y.graph.distinctVertices.getD (x.graph.vertexEquiv.symm v).1 0 := by
      simpa [e] using y.graph.vertexEquiv_apply (finCongr hn_eq (x.graph.vertexEquiv.symm v))
    rw [Graph.induced_adj, Graph.induced_adj, ← Graph.adjBool_eq_true_iff,
      ← Graph.adjBool_eq_true_iff, hu, hv, heu, hev,
      hadj _ _ (x.graph.vertexEquiv.symm u).2 (x.graph.vertexEquiv.symm v).2]
  by_cases hkx : x.k ≤ n₁
  · have hky : y.k = x.k := by
      have : q₁ = x.k := Nat.min_eq_right (by omega)
      have : min (n₂ + 1) y.k = x.k := hq_eq.symm.trans this
      omega
    simp only [VertexCover, Set.mem_ofPred_eq, hky]
    constructor
    · rintro ⟨S, hS, hcard⟩
      refine ⟨S.map e.toEmbedding, fun u v huv => ?_, by rw [Finset.card_map, hcard]⟩
      have huv' : x.graph.induced.Adj (e.symm u) (e.symm v) := by
        simpa using (he_adj (e.symm u) (e.symm v)).2 (by simpa using huv)
      exact (hS huv').imp
        (fun h => Finset.mem_map.2 ⟨e.symm u, h, by simp⟩)
        (fun h => Finset.mem_map.2 ⟨e.symm v, h, by simp⟩)
    · rintro ⟨S, hS, hcard⟩
      refine ⟨S.map e.symm.toEmbedding, fun u v huv => ?_, by rw [Finset.card_map, hcard]⟩
      exact (hS ((he_adj u v).1 huv)).imp
        (fun h => Finset.mem_map.2 ⟨e u, h, by simp⟩)
        (fun h => Finset.mem_map.2 ⟨e v, h, by simp⟩)
  · have hky : ¬ y.k ≤ n₂ := by
      have : q₁ = n₁ + 1 := Nat.min_eq_left (by omega)
      have : min (n₂ + 1) y.k = n₂ + 1 := by omega
      omega
    have hx_no : x ∉ VertexCover := fun h =>
      hkx (by
        simpa [n₁, Graph.length_distinctVertices] using (mem_VertexCover_iff_exists_card_le.1 h).1)
    have hy_no : y ∉ VertexCover := fun h =>
      hky (by
        simpa [n₂, Graph.length_distinctVertices] using (mem_VertexCover_iff_exists_card_le.1 h).1)
    exact iff_of_false hx_no hy_no

theorem computableInPolyTime_vertexCoverMatrixCode :
    ComputableInPolyTime vertexCoverMatrixCode encVertexCoverInstance encBits := by
  let encIn := encVertexCoverInstance
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph) encIn encGraph := by
    fun_prop
  have hvs : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encIn (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encIn encUnary := (length_list encNat).comp hvs
  have hq : ComputableInPolyTime
      (fun x : VertexCoverInstance => min (x.graph.distinctVertices.length + 1) x.k)
      encIn encUnary :=
    binary_min_unary' (unary_add.comp (hn.prod (const 1))) (by fun_prop)
  have hrep1 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.replicate (min (x.graph.distinctVertices.length + 1) x.k) true)
      encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).comp hq
  have hrep2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.replicate (x.graph.distinctVertices.length + 1 -
          min (x.graph.distinctVertices.length + 1) x.k) true)
      encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).comp (unary_sub.comp ((unary_add.comp (hn.prod (const 1))).prod hq))
  have hmatList : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).flatMap fun u =>
          (List.range x.graph.distinctVertices.length).map fun v =>
            x.graph.adjBool (x.graph.distinctVertices.getD u 0)
              (x.graph.distinctVertices.getD v 0))
      encIn (encList encBool) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (hn.comp (fst encIn encUnary))) ?_
    have hG' : ComputableInPolyTime (fun p : (VertexCoverInstance × ℕ) × ℕ => p.1.1.graph)
        (encPair (encPair encIn encUnary) encUnary) encGraph :=
      hG.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))
    have hvs' : ComputableInPolyTime
        (fun p : (VertexCoverInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices)
        (encPair (encPair encIn encUnary) encUnary) (encList encNat) :=
      hvs.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))
    exact Graph.computableInPolyTime_adjBool_comp hG'
      (listGetDWithInput hvs'
        ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)) 0)
      (listGetDWithInput hvs' (snd (encPair encIn encUnary) encUnary) 0)
  have hmatBits : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).flatMap fun u =>
          (List.range x.graph.distinctVertices.length).map fun v =>
            x.graph.adjBool (x.graph.distinctVertices.getD u 0)
              (x.graph.distinctVertices.getD v 0))
      encIn encBits :=
    (bits_encList_polyTime encBool).2.comp hmatList
  unfold vertexCoverMatrixCode
  exact bitsAppend
    (bitsAppend (bitsAppend (bitsAppend hrep1 (const [false])) hrep2) (const [false])) hmatBits

/-- **Tight quadratic compression upper bound for `VertexCover` parameterized by `|V|`.**
Witnesses non-vacuity and sharpness of the `O(|V| ^ (2 - ε))` lower bound. -/
theorem VertexCover_hasExpCompression_two :
    HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 := by
  refine ⟨vertexCoverMatrixCode '' VertexCover, vertexCoverMatrixCode,
    fun n => n ^ 2 + n + 3, 3, ?_, fun n => ?_⟩
  · obtain ⟨t, s, ht, hs, hcomp⟩ := computableInPolyTime_vertexCoverMatrixCode
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (ht.add hs)
    refine ⟨⟨fun m => c * (m + 1) ^ d, by fun_prop, hcomp.mono (fun x => ?_) (fun x => ?_)⟩,
      fun x => ?_, fun x => by simp [length_vertexCoverMatrixCode]⟩
    · have h1 := hcd (encVertexCoverInstance x).length
      have h2 : (encVertexCoverInstance x).length + 1 ≤
          (encVertexCoverInstance x).length + x.graph.distinctVertices.length + 1 := by omega
      have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)
      dsimp only
      omega
    · have h1 := hcd (encVertexCoverInstance x).length
      have h2 : (encVertexCoverInstance x).length + 1 ≤
          (encVertexCoverInstance x).length + x.graph.distinctVertices.length + 1 := by omega
      have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)
      dsimp only
      omega
    · constructor
      · rintro ⟨y, hy, hxy⟩
        exact (mem_VertexCover_iff_of_matrixCode_eq hxy).1 hy
      · intro hx
        exact ⟨x, hx, rfl⟩
  · rw [Real.rpow_two]
    have hnat : n ^ 2 + n + 3 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    exact_mod_cast hnat

/-- **Tight quadratic oracle communication protocol for `VertexCover` parameterized by `|V|`.** -/
theorem VertexCover_hasExpOracleProtocol_two :
    HasExpOracleProtocol encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 := by
  have hκ : PolyBounded (fun x : VertexCoverInstance => (encVertexCoverInstance x).length)
      (fun x => x.graph.distinctVertices.length) := by
    refine PolyBounded.self.mono fun x => ?_
    have h1 := x.graph.length_distinctVertices_le
    have h2 : (encGraph x.graph).length ≤ (encVertexCoverInstance x).length := by
      rw [encVertexCoverInstance_apply]
      exact length_le_encPair_left encGraph encNat (x.graph, x.k)
    exact h1.trans h2
  exact VertexCover_hasExpCompression_two.hasExpOracleProtocol_of_polyBounded_param hκ

/-- **Concrete polynomial-exponent kernel witness for `VertexCover` parameterized by `k`**,
obtained directly from Buss's kernel. -/
theorem VertexCover_hasExpKernel_six :
    HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover 6 :=
  ⟨VertexCover.bussKernel, fun k => 40 * (k + 1) ^ 6, 40, VertexCover.isKernelization_bussKernel,
    fun k => by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast le_rfl⟩

end Cslib.Complexity
