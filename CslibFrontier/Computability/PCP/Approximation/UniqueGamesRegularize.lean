module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGamesLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Power

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime

/-!
# Expander-Product Bi-Regularization for Loopless Unique Games

Replaces each vertex `v` of a loopless Unique Game by the cloud of its incident half-edges equipped
with the `s`-th power of `Cslib.RotationMap.arithmeticExpander`:

* Exact bi-regularity of degree `D ^ 2` where `D = (2 * 257 ^ 12) ^ s` (`regEdgeEquiv`).
* Exact completeness preservation (`reg_completeness`).
* Soundness bound `satFrac ≤ 4 * (1 - unsatVal g) + 2 * expMu ^ s` (`reg_soundness`).
* Polynomial-time computability of the regularized neighbor and constraint maps for fixed `L, s`.
-/

public section

namespace CslibFrontier.PCP

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Cslib.RotationMap Finset
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-- Edge-label type of `Cslib.RotationMap.arithmeticExpander`. -/
abbrev ExpStep : Type := AffinePlaneFamilyLabel (ZMod 257) 257

/-- Uniform spectral expansion bound of `Cslib.RotationMap.arithmeticExpander`. -/
noncomputable def expMu : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)

theorem expMu_pos : 0 < expMu := by unfold expMu; norm_num
theorem expMu_lt_one : expMu < 1 := by unfold expMu; norm_num

/-- Nonempty `ExpStep` instance. -/
instance instNonemptyExpStep : Nonempty ExpStep := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have hcard : Fintype.card ExpStep = 2 * 257 ^ 12 :=
    card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  exact Fintype.card_pos_iff.1 (by omega)

/-! ### Half-Edge Cloud Expander-Product Regularization -/

/-- Original endpoint of half-edge `h` (`2 * e` is `src`, `2 * e + 1` is `dst`). -/
def halfEndpt {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (h : ℕ) : ℕ :=
  let e := g.edges.getD (h / 2) (idEdge L)
  if h % 2 = 0 then e.src else e.dst

/-- Opposite half-edge across the same edge: swaps `2 * e` and `2 * e + 1`. -/
def halfOpp (h : ℕ) : ℕ :=
  if h % 2 = 0 then h + 1 else h - 1

theorem halfOpp_involutive (h : ℕ) : halfOpp (halfOpp h) = h := by
  unfold halfOpp
  split_ifs <;> omega

theorem halfOpp_lt {m h : ℕ} (hh : h < 2 * m) : halfOpp h < 2 * m := by
  unfold halfOpp
  split_ifs <;> omega

/-- Directed constraint along half-edge `h` (to `halfOpp h`): `π_e` on `2 * e`, `π_e⁻¹` on
`2 * e + 1`. -/
def halfConstraint {L : ℕ} (hL : 0 < L) (g : Encoded.Graph (Fin L → Fin L)) (h : ℕ) :
    Fin L → Fin L :=
  let e := g.edges.getD (h / 2) (idEdge L)
  if h % 2 = 0 then e.constraint else invFinFun hL e.constraint

theorem bijective_halfConstraint {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) {h : ℕ} (hh : h < 2 * g.edges.length) :
    Function.Bijective (halfConstraint hL g h) := by
  unfold halfConstraint
  have he : h / 2 < g.edges.length := by omega
  have hbij : Function.Bijective (g.edges.getD (h / 2) (idEdge L)).constraint := by
    rw [List.getD_eq_getElem _ _ he]
    exact hg _ (List.getElem_mem he)
  split_ifs
  · exact hbij
  · exact bijective_invFinFun hL hbij

theorem halfConstraint_opp_comp {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) {h : ℕ} (hh : h < 2 * g.edges.length) (x : Fin L) :
    halfConstraint hL g (halfOpp h) (halfConstraint hL g h x) = x := by
  have he : h / 2 < g.edges.length := by omega
  have hbij : Function.Bijective (g.edges.getD (h / 2) (idEdge L)).constraint := by
    rw [List.getD_eq_getElem _ _ he]
    exact hg _ (List.getElem_mem he)
  unfold halfConstraint halfOpp
  by_cases hmod : h % 2 = 0
  · have hmod' : (h + 1) % 2 ≠ 0 := by omega
    have hdiv' : (h + 1) / 2 = h / 2 := by omega
    simp only [hmod, ↓reduceIte, hmod', hdiv']
    exact invFinFun_apply_self hL hbij x
  · have hmod' : (h - 1) % 2 = 0 := by omega
    have hdiv' : (h - 1) / 2 = h / 2 := by omega
    simp only [hmod, ↓reduceIte, hmod', hdiv']
    exact apply_invFinFun hL hbij x

/-- Cloud of half-edges incident to vertex `v`, in ascending order. -/
def vertexCloud {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ) : List ℕ :=
  (List.range (2 * g.edges.length)).filter fun h' => decide (halfEndpt g h' = v)

/-- Position of half-edge `h` within its vertex's cloud. -/
def cloudPos {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (h : ℕ) : ℕ :=
  ((List.range h).filter fun h' => decide (halfEndpt g h' = halfEndpt g h)).length

/-- One expander step inside the cloud of half-edge `h` along label `a : ExpStep`. -/
def stepCloud {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (h : ℕ) (a : ExpStep) : ℕ :=
  let cloud := vertexCloud g (halfEndpt g h)
  let nextPos := (arithmeticExpanderRotate (cloud.length, cloudPos g h, a)).1
  cloud.getD nextPos 0

/-- Follow a list of expander steps inside the cloud of half-edge `h`. -/
def walkCloud {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (h : ℕ) : List ExpStep → ℕ
  | [] => h
  | a :: rest => walkCloud g (stepCloud g h a) rest

/-- Right endpoint in the regularized bipartite Unique Game reached from `u` along `(w₁, w₂)`. -/
def regNeighbor {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (u : ℕ) (w₁ w₂ : List ExpStep) : ℕ :=
  walkCloud g (halfOpp (walkCloud g u w₁)) w₂

/-- Constraint on edge `(u, w₁, w₂)` in the regularized bipartite Unique Game. -/
def regConstraint {L : ℕ} (hL : 0 < L) (g : Encoded.Graph (Fin L → Fin L)) (u : ℕ)
    (w₁ : List ExpStep) : Fin L → Fin L :=
  halfConstraint hL g (walkCloud g u w₁)

/-! ### Cloud Indexing Lemmas and Expander Walk Identification -/

private theorem mem_vertexCloud_iff {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {v h : ℕ} :
    h ∈ vertexCloud g v ↔ h < 2 * g.edges.length ∧ halfEndpt g h = v := by
  simp [vertexCloud]

private theorem pairwise_lt_vertexCloud {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ) :
    (vertexCloud g v).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem cloudPos_lt_length {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {h : ℕ}
    (hh : h < 2 * g.edges.length) :
    cloudPos g h < (vertexCloud g (halfEndpt g h)).length := by
  have hsub : List.range h ++ [h] = List.range (h + 1) := List.range_succ.symm
  have hle : h + 1 ≤ 2 * g.edges.length := hh
  have hpref : (List.range (h + 1)).Sublist (List.range (2 * g.edges.length)) := by
    have hsplit : List.range (2 * g.edges.length) =
        List.range (h + 1) ++ (List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hle]
    rw [hsplit]
    exact List.sublist_append_left _ _
  have hf := hpref.filter (fun h' => decide (halfEndpt g h' = halfEndpt g h))
  have hlen := hf.length_le
  rw [← hsub, List.filter_append] at hlen
  simp only [List.filter_cons, decide_true, List.filter_nil, List.length_append] at hlen
  simpa [cloudPos, vertexCloud] using hlen

private theorem getElem_vertexCloud_cloudPos {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {h : ℕ}
    (hh : h < 2 * g.edges.length) :
    (vertexCloud g (halfEndpt g h))[cloudPos g h]'(cloudPos_lt_length g hh) = h := by
  have hsplit : List.range (2 * g.edges.length) =
      List.range h ++ h :: (List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·) := by
    have h1 : List.range (2 * g.edges.length) =
        List.range (h + 1) ++ (List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hh]
    rw [h1, List.range_succ, List.append_assoc, List.singleton_append]
  have hfilt : vertexCloud g (halfEndpt g h) =
      (List.range h).filter (fun h' => decide (halfEndpt g h' = halfEndpt g h)) ++
      h :: ((List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·)).filter
        (fun h' => decide (halfEndpt g h' = halfEndpt g h)) := by
    unfold vertexCloud
    rw [hsplit, List.filter_append, List.filter_cons]
    simp
  have hget : (vertexCloud g (halfEndpt g h))[cloudPos g h]'(cloudPos_lt_length g hh) =
      ((List.range h).filter (fun h' => decide (halfEndpt g h' = halfEndpt g h)) ++
        h :: ((List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·)).filter
          (fun h' => decide (halfEndpt g h' = halfEndpt g h)))[cloudPos g h]'(by
            rw [← hfilt]; exact cloudPos_lt_length g hh) := by
    simp [hfilt]
  rw [hget]
  let l₁ := (List.range h).filter fun h' => decide (halfEndpt g h' = halfEndpt g h)
  let l₂ := h :: ((List.range (2 * g.edges.length - (h + 1))).map ((h + 1) + ·)).filter
    fun h' => decide (halfEndpt g h' = halfEndpt g h)
  have hlen : cloudPos g h = l₁.length := rfl
  change (l₁ ++ l₂)[l₁.length]'(by rw [← hlen, ← hfilt]; exact cloudPos_lt_length g hh) = h
  rw [List.getElem_append_right le_rfl]
  simp [l₂]

theorem cloudPos_getElem_vertexCloud {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ)
    {pos : ℕ} (hpos : pos < (vertexCloud g v).length) :
    let h := (vertexCloud g v)[pos]
    h < 2 * g.edges.length ∧ halfEndpt g h = v ∧ cloudPos g h = pos := by
  have hmem : (vertexCloud g v)[pos] ∈ vertexCloud g v := List.getElem_mem hpos
  obtain ⟨hlt, hend⟩ := (mem_vertexCloud_iff g).1 hmem
  refine ⟨hlt, hend, ?_⟩
  have hnd : (vertexCloud g v).Nodup := (pairwise_lt_vertexCloud g v).imp ne_of_lt
  have h1 := getElem_vertexCloud_cloudPos g hlt
  have hlt' : cloudPos g (vertexCloud g v)[pos] < (vertexCloud g v).length := by
    simpa [hend] using cloudPos_lt_length g hlt
  have h2 : (vertexCloud g v)[cloudPos g (vertexCloud g v)[pos]]'hlt' = (vertexCloud g v)[pos] := by
    simpa [hend] using h1
  exact (List.Nodup.getElem_inj_iff hnd).1 h2

/-- Conjugating `arithmeticExpander` on `Fin (vertexCloud g v).length` to the half-edges in
`vertexCloud g v` reproduces `stepCloud`. -/
theorem stepCloud_eq {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {h : ℕ}
    (hh : h < 2 * g.edges.length) (a : ExpStep) :
    let v := halfEndpt g h
    let d := (vertexCloud g v).length
    let pos : Fin d := ⟨cloudPos g h, cloudPos_lt_length g hh⟩
    let next : Fin d := (arithmeticExpander d).neighbor pos a
    stepCloud g h a = (vertexCloud g v)[next.1] ∧
      stepCloud g h a < 2 * g.edges.length ∧
      halfEndpt g (stepCloud g h a) = v ∧
      cloudPos g (stepCloud g h a) = next.1 := by
  intro v d pos next
  have hrot := arithmeticExpanderRotate_eq d pos a
  have hnext : (arithmeticExpanderRotate (d, pos.1, a)).1 = next.1 := congrArg Prod.fst hrot
  have hstep : stepCloud g h a = (vertexCloud g v)[next.1] := by
    unfold stepCloud
    change (vertexCloud g v).getD (arithmeticExpanderRotate (d, pos.1, a)).1 0 = _
    rw [hnext, List.getD_eq_getElem _ _ next.isLt]
  obtain ⟨hlt, hend, hcp⟩ := cloudPos_getElem_vertexCloud g v next.isLt
  exact ⟨hstep, hstep ▸ hlt, hstep ▸ hend, hstep ▸ hcp⟩

/-- Following `List.ofFn w` in `walkCloud` agrees identically with
`(arithmeticExpander d).pow s`. -/
theorem walkCloud_ofFn_eq {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {s : ℕ} {h : ℕ}
    (hh : h < 2 * g.edges.length) (w : Fin s → ExpStep) :
    let v := halfEndpt g h
    let d := (vertexCloud g v).length
    let pos : Fin d := ⟨cloudPos g h, cloudPos_lt_length g hh⟩
    let next : Fin d := ((arithmeticExpander d).pow s).neighbor pos w
    walkCloud g h (List.ofFn w) = (vertexCloud g v)[next.1] ∧
      walkCloud g h (List.ofFn w) < 2 * g.edges.length ∧
      halfEndpt g (walkCloud g h (List.ofFn w)) = v ∧
      cloudPos g (walkCloud g h (List.ofFn w)) = next.1 := by
  induction s generalizing h with
  | zero =>
    dsimp only
    refine ⟨?_, hh, rfl, ?_⟩
    · simp only [List.ofFn_zero, walkCloud, neighbor_pow_zero]
      exact (getElem_vertexCloud_cloudPos g hh).symm
    · simp only [List.ofFn_zero, walkCloud, neighbor_pow_zero]
  | succ s ih =>
    dsimp only
    rw [List.ofFn_succ, walkCloud]
    obtain ⟨_, hstep_lt, hstep_end, hstep_pos⟩ := stepCloud_eq g hh (w 0)
    have hrec := ih hstep_lt (Fin.tail w)
    have hnext_eq :
        ((arithmeticExpander (vertexCloud g (halfEndpt g h)).length).pow (s + 1)).neighbor
            ⟨cloudPos g h, cloudPos_lt_length g hh⟩ w =
          ((arithmeticExpander (vertexCloud g (halfEndpt g h)).length).pow s).neighbor
            ((arithmeticExpander (vertexCloud g (halfEndpt g h)).length).neighbor
              ⟨cloudPos g h, cloudPos_lt_length g hh⟩ (w 0))
            (Fin.tail w) :=
      neighbor_pow_succ (arithmeticExpander _) s _ w
    have h1 := hrec.1
    have h2 := hrec.2.1
    have h3 := hrec.2.2.1
    have h4 := hrec.2.2.2
    simp only [hnext_eq]
    have htrans : ∀ (v₁ v₂ : ℕ) (hveq : v₁ = v₂)
        (p₁ : Fin (vertexCloud g v₁).length) (p₂ : Fin (vertexCloud g v₂).length)
        (hp : p₁.1 = p₂.1),
        (vertexCloud g v₁)[(((arithmeticExpander (vertexCloud g v₁).length).pow s).neighbor
          p₁ (Fin.tail w)).1] =
        (vertexCloud g v₂)[(((arithmeticExpander (vertexCloud g v₂).length).pow s).neighbor
          p₂ (Fin.tail w)).1] ∧
        (((arithmeticExpander (vertexCloud g v₁).length).pow s).neighbor p₁ (Fin.tail w)).1 =
        (((arithmeticExpander (vertexCloud g v₂).length).pow s).neighbor p₂ (Fin.tail w)).1 := by
      rintro v₁ _ rfl p₁ p₂ hp
      have : p₁ = p₂ := Fin.ext hp
      subst this
      exact ⟨rfl, rfl⟩
    obtain ⟨hget_eq, hval_eq⟩ := htrans (halfEndpt g (stepCloud g h (w 0))) (halfEndpt g h)
      hstep_end
      ⟨cloudPos g (stepCloud g h (w 0)), cloudPos_lt_length g hstep_lt⟩
      ((arithmeticExpander (vertexCloud g (halfEndpt g h)).length).neighbor
        ⟨cloudPos g h, cloudPos_lt_length g hh⟩ (w 0))
      hstep_pos
    exact ⟨h1.trans hget_eq, h2, h3.trans hstep_end, h4.trans hval_eq⟩

/-- The `s`-step cloud walk on `Fin (2 * g.edges.length) × (Fin s → ExpStep)` defines an
involution (hence bijection) on `(u, w)`. -/
def cloudWalkRot {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ)
    (p : Fin (2 * g.edges.length) × (Fin s → ExpStep)) :
    Fin (2 * g.edges.length) × (Fin s → ExpStep) :=
  let v := halfEndpt g p.1.1
  let d := (vertexCloud g v).length
  let pos : Fin d := ⟨cloudPos g p.1.1, cloudPos_lt_length g p.1.2⟩
  let q := ((arithmeticExpander d).pow s).rot (pos, p.2)
  (⟨(vertexCloud g v)[q.1.1], (cloudPos_getElem_vertexCloud g v q.1.isLt).1⟩, q.2)

theorem cloudWalkRot_fst_val {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ)
    (p : Fin (2 * g.edges.length) × (Fin s → ExpStep)) :
    (cloudWalkRot g s p).1.1 = walkCloud g p.1.1 (List.ofFn p.2) := by
  exact (walkCloud_ofFn_eq g p.1.2 p.2).1.symm

theorem cloudWalkRot_involutive {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ) :
    Function.Involutive (cloudWalkRot g s) := by
  intro ⟨u, w⟩
  unfold cloudWalkRot
  dsimp only
  set v := halfEndpt g u.1
  set d := (vertexCloud g v).length
  set pos : Fin d := ⟨cloudPos g u.1, cloudPos_lt_length g u.2⟩
  set q := ((arithmeticExpander d).pow s).rot (pos, w)
  obtain ⟨hq_lt, hq_end, hq_pos⟩ := cloudPos_getElem_vertexCloud g v q.1.isLt
  have htrans : ∀ (v₁ v₂ : ℕ) (hveq : v₁ = v₂)
      (p₁ : Fin (vertexCloud g v₁).length) (p₂ : Fin (vertexCloud g v₂).length)
      (hp : p₁.1 = p₂.1) (w' : Fin s → ExpStep),
      let r₁ := ((arithmeticExpander (vertexCloud g v₁).length).pow s).rot (p₁, w')
      let r₂ := ((arithmeticExpander (vertexCloud g v₂).length).pow s).rot (p₂, w')
      (vertexCloud g v₁)[r₁.1.1] = (vertexCloud g v₂)[r₂.1.1] ∧ r₁.2 = r₂.2 := by
    rintro v₁ _ rfl p₁ p₂ hp w'
    have : p₁ = p₂ := Fin.ext hp
    subst this
    exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := htrans (halfEndpt g (vertexCloud g v)[q.1.1]) v hq_end
    ⟨cloudPos g (vertexCloud g v)[q.1.1], cloudPos_lt_length g hq_lt⟩ q.1 hq_pos q.2
  have hq_inv : ((arithmeticExpander d).pow s).rot (q.1, q.2) = (pos, w) :=
    ((arithmeticExpander d).pow s).rot_rot (pos, w)
  have hq1 : (((arithmeticExpander d).pow s).rot (q.1, q.2)).1 = pos := congrArg Prod.fst hq_inv
  have hq2 : (((arithmeticExpander d).pow s).rot (q.1, q.2)).2 = w := congrArg Prod.snd hq_inv
  refine Prod.ext (Fin.ext ?_) (h2.trans hq2)
  dsimp only
  rw [h1]
  change (vertexCloud g v)[(((arithmeticExpander d).pow s).rot (q.1, q.2)).1.1] = u.1
  simp only [hq1]
  exact getElem_vertexCloud_cloudPos g u.2

/-- Opposite half-edge involution on `Fin (2 * m)`. -/
private def halfOppFin (m : ℕ) (h : Fin (2 * m)) : Fin (2 * m) :=
  ⟨halfOpp h.1, halfOpp_lt h.2⟩

private theorem halfOppFin_involutive (m : ℕ) (h : Fin (2 * m)) :
    halfOppFin m (halfOppFin m h) = h :=
  Fin.ext (halfOpp_involutive h.1)

/-- Exact bi-regularity equivalence: `(u, w₁, w₂) ↦ (regNeighbor g u w₁ w₂, w₁_rev, w₂_rev)` is a
bijection on `Fin (2 * m) × (Fin s → ExpStep) × (Fin s → ExpStep)`. -/
def regEdgeEquiv {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ) :
    (Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep)) ≃
      (Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep)) where
  toFun := fun ⟨u, w₁, w₂⟩ =>
    let q₁ := cloudWalkRot g s (u, w₁)
    let q₂ := cloudWalkRot g s (halfOppFin g.edges.length q₁.1, w₂)
    (q₂.1, q₁.2, q₂.2)
  invFun := fun ⟨v, w₁', w₂'⟩ =>
    let q₂ := cloudWalkRot g s (v, w₂')
    let q₁ := cloudWalkRot g s (halfOppFin g.edges.length q₂.1, w₁')
    (q₁.1, q₁.2, q₂.2)
  left_inv := fun ⟨u, w₁, w₂⟩ => by
    dsimp only
    set q₁ := cloudWalkRot g s (u, w₁)
    set q₂ := cloudWalkRot g s (halfOppFin g.edges.length q₁.1, w₂)
    have h2 : cloudWalkRot g s (q₂.1, q₂.2) = (halfOppFin g.edges.length q₁.1, w₂) := by
      rw [Prod.mk.eta]; exact cloudWalkRot_involutive g s _
    have h2_1 : (cloudWalkRot g s (q₂.1, q₂.2)).1 = halfOppFin g.edges.length q₁.1 :=
      congrArg Prod.fst h2
    have h2_2 : (cloudWalkRot g s (q₂.1, q₂.2)).2 = w₂ := congrArg Prod.snd h2
    have h3 : cloudWalkRot g s (q₁.1, q₁.2) = (u, w₁) := by
      rw [Prod.mk.eta]; exact cloudWalkRot_involutive g s (u, w₁)
    rw [h2_1, h2_2, halfOppFin_involutive, h3]
  right_inv := fun ⟨v, w₁', w₂'⟩ => by
    dsimp only
    set q₂ := cloudWalkRot g s (v, w₂')
    set q₁ := cloudWalkRot g s (halfOppFin g.edges.length q₂.1, w₁')
    have h1 : cloudWalkRot g s (q₁.1, q₁.2) = (halfOppFin g.edges.length q₂.1, w₁') := by
      rw [Prod.mk.eta]; exact cloudWalkRot_involutive g s _
    have h1_1 : (cloudWalkRot g s (q₁.1, q₁.2)).1 = halfOppFin g.edges.length q₂.1 :=
      congrArg Prod.fst h1
    have h1_2 : (cloudWalkRot g s (q₁.1, q₁.2)).2 = w₁' := congrArg Prod.snd h1
    have h3 : cloudWalkRot g s (q₂.1, q₂.2) = (v, w₂') := by
      rw [Prod.mk.eta]; exact cloudWalkRot_involutive g s (v, w₂')
    rw [h1_1, h1_2, halfOppFin_involutive, h3]

theorem regEdgeEquiv_fst_val {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ)
    (u : Fin (2 * g.edges.length)) (w₁ w₂ : Fin s → ExpStep) :
    (regEdgeEquiv g s (u, w₁, w₂)).1.1 = regNeighbor g u.1 (List.ofFn w₁) (List.ofFn w₂) := by
  dsimp only [regEdgeEquiv, Equiv.coe_fn_mk, regNeighbor]
  rw [cloudWalkRot_fst_val]
  dsimp only [halfOppFin]
  rw [cloudWalkRot_fst_val]

theorem regNeighbor_lt {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) {s : ℕ}
    {u : ℕ} (hu : u < 2 * g.edges.length) (w₁ w₂ : Fin s → ExpStep) :
    regNeighbor g u (List.ofFn w₁) (List.ofFn w₂) < 2 * g.edges.length := by
  rw [← regEdgeEquiv_fst_val g s ⟨u, hu⟩ w₁ w₂]
  exact (regEdgeEquiv g s (⟨u, hu⟩, w₁, w₂)).1.2

theorem regConstraint_eq {L : ℕ} (hL : 0 < L) (g : Encoded.Graph (Fin L → Fin L)) (u : ℕ)
    (w₁ : List ExpStep) :
    regConstraint hL g u w₁ = halfConstraint hL g (walkCloud g u w₁) := by rfl

theorem bijective_regConstraint {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) {s u : ℕ} (hu : u < 2 * g.edges.length) (w₁ : Fin s → ExpStep) :
    Function.Bijective (regConstraint hL g u (List.ofFn w₁)) := by
  rw [regConstraint_eq]
  exact bijective_halfConstraint hL hg (walkCloud_ofFn_eq g hu w₁).2.1

/-! ### Completeness and Soundness of Expander-Product Regularization -/

private def regReidx {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (s : ℕ) :
    (Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep)) ≃
      (Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep)) where
  toFun := fun ⟨u, w₁, w₂⟩ => let q := cloudWalkRot g s (u, w₁); (q.1, q.2, w₂)
  invFun := fun ⟨h, w₁', w₂⟩ => let q := cloudWalkRot g s (h, w₁'); (q.1, q.2, w₂)
  left_inv := fun ⟨u, w₁, w₂⟩ => by
    dsimp only
    rw [Prod.mk.eta, cloudWalkRot_involutive g s (u, w₁)]
  right_inv := fun ⟨h, w₁', w₂⟩ => by
    dsimp only
    rw [Prod.mk.eta, cloudWalkRot_involutive g s (h, w₁')]

private def halfEdgePairEquiv (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun := fun ⟨e, b⟩ => ⟨2 * e.1 + if b then 1 else 0, by split_ifs <;> omega⟩
  invFun := fun h => (⟨h.1 / 2, by omega⟩, decide (h.1 % 2 ≠ 0))
  left_inv := fun ⟨e, b⟩ => by
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · simp
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · simp
  right_inv := fun h => Fin.ext <| by
    dsimp only
    by_cases hmod : h.1 % 2 = 0
    · simp only [hmod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [hmod, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      omega

/-- **Completeness of expander-product regularization**: lifting any labeling `σ : ℕ → Fin L` of
`g` to `σ_U(u) = σ_V(u) = σ (halfEndpt g u)` preserves the exact fraction of violated edges. -/
theorem reg_completeness {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) (s : ℕ) (σ : ℕ → Fin L) :
    let σ' : Fin (2 * g.edges.length) → Fin L := fun u => σ (halfEndpt g u.1)
    𝔼 p : Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep),
        (if regConstraint hL g p.1.1 (List.ofFn p.2.1) (σ' p.1) =
            σ' ⟨regNeighbor g p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
                regNeighbor_lt g p.1.2 p.2.1 p.2.2⟩
         then (0 : ℝ) else 1) =
      (g.toGraph permutationEval).unsatFrac σ := by
  intro σ'
  let reidx := regReidx g s
  have hrew : ∀ p : Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep),
      (if regConstraint hL g p.1.1 (List.ofFn p.2.1) (σ' p.1) =
          σ' ⟨regNeighbor g p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
              regNeighbor_lt g p.1.2 p.2.1 p.2.2⟩
       then (0 : ℝ) else 1) =
      if halfConstraint hL g (reidx p).1.1 (σ (halfEndpt g (reidx p).1.1)) =
          σ (halfEndpt g (halfOpp (reidx p).1.1))
      then 0 else 1 := by
    rintro ⟨u, w₁, w₂⟩
    have h1 := walkCloud_ofFn_eq g u.2 w₁
    have h2 := walkCloud_ofFn_eq g (halfOpp_lt h1.2.1) w₂
    have hre : (reidx (u, w₁, w₂)).1.1 = walkCloud g u.1 (List.ofFn w₁) :=
      cloudWalkRot_fst_val g s (u, w₁)
    dsimp only [σ', regConstraint, regNeighbor]
    simp only [hre, h1.2.2.1, h2.2.2.1]
  simp_rw [hrew]
  rw [Fintype.expect_equiv reidx
    (fun p => if halfConstraint hL g (reidx p).1.1 (σ (halfEndpt g (reidx p).1.1)) =
        σ (halfEndpt g (halfOpp (reidx p).1.1)) then (0 : ℝ) else 1)
    (fun q => if halfConstraint hL g q.1.1 (σ (halfEndpt g q.1.1)) =
        σ (halfEndpt g (halfOpp q.1.1)) then (0 : ℝ) else 1) (fun _ => rfl)]
  rw [Fintype.expect_prod_type]
  have hconst : ∀ a : Fin (2 * g.edges.length),
      𝔼 _b : (Fin s → ExpStep) × (Fin s → ExpStep),
        (if halfConstraint hL g a.1 (σ (halfEndpt g a.1)) = σ (halfEndpt g (halfOpp a.1))
         then (0 : ℝ) else 1) =
        if halfConstraint hL g a.1 (σ (halfEndpt g a.1)) = σ (halfEndpt g (halfOpp a.1))
        then (0 : ℝ) else 1 := fun _ => Fintype.expect_const _
  simp_rw [hconst]
  let pairE := halfEdgePairEquiv g.edges.length
  rw [← Fintype.expect_equiv pairE _ _ (fun _ => rfl), Fintype.expect_prod_type]
  have hboth (e : Fin g.edges.length) (b : Bool) :
      (if halfConstraint hL g (pairE (e, b)).1 (σ (halfEndpt g (pairE (e, b)).1)) =
          σ (halfEndpt g (halfOpp (pairE (e, b)).1))
       then (0 : ℝ) else 1) =
      if e ∈ (g.toGraph permutationEval).unsatEdges σ then 1 else 0 := by
    have hbij : Function.Bijective g.edges[e.1].constraint := hg _ (List.getElem_mem e.2)
    cases b
    · have h0 : (pairE (e, false)).1 = 2 * e.1 := by simp [pairE, halfEdgePairEquiv]
      have hdiv : 2 * e.1 / 2 = e.1 := by omega
      have hmod : 2 * e.1 % 2 = 0 := by omega
      have hopp : halfOpp (2 * e.1) = 2 * e.1 + 1 := by simp [halfOpp, hmod]
      have hdiv1 : (2 * e.1 + 1) / 2 = e.1 := by omega
      have hmod1 : (2 * e.1 + 1) % 2 ≠ 0 := by omega
      simp only [h0, hopp, halfConstraint, halfEndpt, hdiv, hdiv1, hmod, hmod1, ↓reduceIte,
        List.getD_eq_getElem _ _ e.2, ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies,
        Graph.toGraph, permutationEval, decide_eq_true_eq, List.get_eq_getElem]
      split_ifs <;> rfl
    · have h1 : (pairE (e, true)).1 = 2 * e.1 + 1 := by simp [pairE, halfEdgePairEquiv]
      have hdiv1 : (2 * e.1 + 1) / 2 = e.1 := by omega
      have hmod1 : (2 * e.1 + 1) % 2 ≠ 0 := by omega
      have hopp : halfOpp (2 * e.1 + 1) = 2 * e.1 := by simp [halfOpp]
      have hdiv0 : 2 * e.1 / 2 = e.1 := by omega
      have hmod0 : 2 * e.1 % 2 = 0 := by omega
      simp only [h1, hopp, halfConstraint, halfEndpt, hdiv1, hdiv0, hmod1, hmod0, ↓reduceIte,
        List.getD_eq_getElem _ _ e.2, ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies,
        Graph.toGraph, permutationEval, decide_eq_true_eq, List.get_eq_getElem]
      have hiff : invFinFun hL g.edges[e.1].constraint (σ g.edges[e.1].dst) = σ g.edges[e.1].src ↔
          g.edges[e.1].constraint (σ g.edges[e.1].src) = σ g.edges[e.1].dst := by
        constructor
        · intro heq
          rw [← heq, apply_invFinFun hL hbij]
        · intro heq
          rw [← heq, invFinFun_apply_self hL hbij]
      by_cases hsat : g.edges[e.1].constraint (σ g.edges[e.1].src) = σ g.edges[e.1].dst
      · rw [ite_eq_left (hiff.2 hsat), ite_eq_right (not_not.2 hsat)]
      · rw [ite_eq_right (mt hiff.1 hsat), ite_eq_left hsat]
  simp_rw [hboth, Fintype.expect_const]
  exact (g.toGraph permutationEval).expect_mem_unsatEdges σ

/-- Averaging a product distribution over independent vertex labels produces a concrete labeling
of a loopless Unique Game achieving at least the expected satisfaction fraction. -/
private theorem exists_labeling_of_prob_dist {L : ℕ} (hL : 0 < L)
    {g : Encoded.Graph (Fin L → Fin L)} (hloop : ∀ e ∈ g.edges, e.src ≠ e.dst)
    (hm : 0 < g.edges.length)
    (r : ℕ → Fin L → ℝ) (hr0 : ∀ v ℓ, 0 ≤ r v ℓ) (hr1 : ∀ v, ∑ ℓ, r v ℓ = 1) :
    𝔼 e : Fin g.edges.length, ∑ ℓ : Fin L,
        r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ) ≤
      1 - (g.toGraph permutationEval).unsatVal := by
  classical
  let V : Finset ℕ := (g.edges.flatMap fun e => [e.src, e.dst]).toFinset
  have hmem_src (e : Fin g.edges.length) : g.edges[e.1].src ∈ V := by
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨g.edges[e.1], List.getElem_mem e.2, Or.inl rfl⟩
  have hmem_dst (e : Fin g.edges.length) : g.edges[e.1].dst ∈ V := by
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨g.edges[e.1], List.getElem_mem e.2, Or.inr rfl⟩
  let W : (V → Fin L) → ℝ := fun σ => ∏ v : V, r v.1 (σ v)
  have hW0 (σ : V → Fin L) : 0 ≤ W σ := prod_nonneg fun v _ => hr0 v.1 (σ v)
  have hWsum : ∑ σ : V → Fin L, W σ = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun (v : V) (ℓ : Fin L) => r v.1 ℓ)]
    exact prod_eq_one fun v _ => hr1 v.1
  let ext (σ : V → Fin L) : ℕ → Fin L := fun v =>
    if hv : v ∈ V then σ ⟨v, hv⟩ else ⟨0, hL⟩
  have hmargin (e : Fin g.edges.length) :
      ∑ σ : V → Fin L, W σ *
          (if g.edges[e.1].constraint (ext σ g.edges[e.1].src) = ext σ g.edges[e.1].dst
           then (1 : ℝ) else 0) =
        ∑ ℓ : Fin L, r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ) := by
    let uV : V := ⟨g.edges[e.1].src, hmem_src e⟩
    let vV : V := ⟨g.edges[e.1].dst, hmem_dst e⟩
    have huv : uV ≠ vV := fun h => hloop _ (List.getElem_mem e.2) (congrArg Subtype.val h)
    have hext (σ : V → Fin L) :
        (if g.edges[e.1].constraint (ext σ g.edges[e.1].src) = ext σ g.edges[e.1].dst
         then (1 : ℝ) else 0) =
        ∑ ℓ : Fin L, (if σ uV = ℓ then (1 : ℝ) else 0) *
          (if σ vV = g.edges[e.1].constraint ℓ then (1 : ℝ) else 0) := by
      simp only [ext, hmem_src e, hmem_dst e, ↓reduceDIte]
      rw [sum_eq_single (σ uV)]
      · simp only [↓reduceIte, one_mul]
        by_cases h : g.edges[e.1].constraint (σ uV) = σ vV
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      · intro ℓ _ hℓ
        rw [ite_eq_right (Ne.symm hℓ), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hext, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    have hprod (σ : V → Fin L) :
        W σ * ((if σ uV = ℓ then (1 : ℝ) else 0) *
          (if σ vV = g.edges[e.1].constraint ℓ then (1 : ℝ) else 0)) =
        ∏ w : V, (r w.1 (σ w) * (if w = uV then (if σ w = ℓ then 1 else 0) else 1) *
          (if w = vV then (if σ w = g.edges[e.1].constraint ℓ then 1 else 0) else 1)) := by
      unfold W
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
      ring
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun (w : V) (a : Fin L) =>
        r w.1 a * (if w = uV then (if a = ℓ then 1 else 0) else 1) *
          (if w = vV then (if a = g.edges[e.1].constraint ℓ then 1 else 0) else 1))]
    have hfac (w : V) :
        ∑ a : Fin L, r w.1 a * (if w = uV then (if a = ℓ then 1 else 0) else 1) *
            (if w = vV then (if a = g.edges[e.1].constraint ℓ then 1 else 0) else 1) =
          if w = uV then r uV.1 ℓ
          else if w = vV then r vV.1 (g.edges[e.1].constraint ℓ)
          else 1 := by
      by_cases hwu : w = uV
      · subst hwu
        simp only [↓reduceIte, huv, mul_one, mul_ite, mul_zero, sum_ite_eq', mem_univ]
      · by_cases hwv : w = vV
        · subst hwv
          simp only [hwu, ↓reduceIte, mul_one, mul_ite, mul_zero, sum_ite_eq', mem_univ]
        · simp only [hwu, hwv, ↓reduceIte, mul_one, hr1 w.1]
    simp_rw [hfac]
    rw [← prod_erase_mul _ _ (mem_univ uV)]
    rw [← prod_erase_mul _ _ (mem_erase.2 ⟨huv.symm, mem_univ vV⟩)]
    have hrest : ∏ x ∈ (univ.erase uV).erase vV,
        (if x = uV then r uV.1 ℓ
         else if x = vV then r vV.1 (g.edges[e.1].constraint ℓ) else 1) = 1 :=
      prod_eq_one fun x hx => by
        have h1 : x ≠ vV := (mem_erase.1 hx).1
        have h2 : x ≠ uV := (mem_erase.1 (mem_erase.1 hx).2).1
        simp [h1, h2]
    rw [hrest, one_mul, ite_eq_left rfl, ite_eq_right huv.symm, ite_eq_left rfl, mul_comm]
  have havg :
      ∑ σ : V → Fin L, W σ * (1 - (g.toGraph permutationEval).unsatFrac (ext σ)) =
        𝔼 e : Fin g.edges.length, ∑ ℓ : Fin L,
          r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ) := by
    have hsat_exp (σ : V → Fin L) :
        1 - (g.toGraph permutationEval).unsatFrac (ext σ) =
          𝔼 e : Fin g.edges.length,
            if g.edges[e.1].constraint (ext σ g.edges[e.1].src) = ext σ g.edges[e.1].dst
            then (1 : ℝ) else 0 := by
      rw [← (g.toGraph permutationEval).expect_mem_unsatEdges (ext σ)]
      have h1 : (1 : ℝ) = 𝔼 _e : Fin g.edges.length, (1 : ℝ) := by
        have : Nonempty (Fin g.edges.length) := ⟨⟨0, hm⟩⟩
        exact (Fintype.expect_const (1 : ℝ)).symm
      conv_lhs => arg 1; rw [h1]
      rw [← expect_sub_distrib]
      refine expect_congr rfl fun e _ => ?_
      simp only [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies, Graph.toGraph,
        permutationEval, decide_eq_true_eq, List.get_eq_getElem]
      by_cases hsat : g.edges[e.1].constraint (ext σ g.edges[e.1].src) = ext σ g.edges[e.1].dst <;>
        simp [hsat]
    simp_rw [hsat_exp, mul_expect]
    rw [← expect_sum_comm]
    exact expect_congr rfl fun e _ => hmargin e
  calc 𝔼 e : Fin g.edges.length, ∑ ℓ : Fin L,
          r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ)
      = ∑ σ : V → Fin L, W σ * (1 - (g.toGraph permutationEval).unsatFrac (ext σ)) := havg.symm
    _ ≤ ∑ σ : V → Fin L, W σ * (1 - (g.toGraph permutationEval).unsatVal) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (sub_le_sub_left ((g.toGraph permutationEval).unsatVal_le (ext σ)) 1) (hW0 σ)
    _ = 1 - (g.toGraph permutationEval).unsatVal := by
        rw [← sum_mul, hWsum, one_mul]

/-- Rewriting a symmetric half-edge bilinear expectation in terms of original edges. -/
private theorem expect_halfEdge_r_eq {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) (r : ℕ → Fin L → ℝ) :
    𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
        r (halfEndpt g h.1) ℓ * r (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ) =
      𝔼 e : Fin g.edges.length, ∑ ℓ : Fin L,
        r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ) := by
  let pairE := halfEdgePairEquiv g.edges.length
  rw [← Fintype.expect_equiv pairE _ _ (fun _ => rfl), Fintype.expect_prod_type]
  refine expect_congr rfl fun e _ => ?_
  have hbij : Function.Bijective g.edges[e.1].constraint := hg _ (List.getElem_mem e.2)
  have hside (b : Bool) :
      ∑ ℓ : Fin L, r (halfEndpt g (pairE (e, b)).1) ℓ *
          r (halfEndpt g (halfOpp (pairE (e, b)).1)) (halfConstraint hL g (pairE (e, b)).1 ℓ) =
        ∑ ℓ : Fin L, r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ) := by
    cases b
    · have h0 : (pairE (e, false)).1 = 2 * e.1 := by simp [pairE, halfEdgePairEquiv]
      have hdiv : 2 * e.1 / 2 = e.1 := by omega
      have hmod : 2 * e.1 % 2 = 0 := by omega
      have hopp : halfOpp (2 * e.1) = 2 * e.1 + 1 := by simp [halfOpp, hmod]
      have hdiv1 : (2 * e.1 + 1) / 2 = e.1 := by omega
      have hmod1 : (2 * e.1 + 1) % 2 ≠ 0 := by omega
      simp only [h0, hopp, halfEndpt, halfConstraint, hdiv, hdiv1, hmod, hmod1, ↓reduceIte,
        List.getD_eq_getElem _ _ e.2]
    · have h1 : (pairE (e, true)).1 = 2 * e.1 + 1 := by simp [pairE, halfEdgePairEquiv]
      have hdiv1 : (2 * e.1 + 1) / 2 = e.1 := by omega
      have hmod1 : (2 * e.1 + 1) % 2 ≠ 0 := by omega
      have hopp : halfOpp (2 * e.1 + 1) = 2 * e.1 := by simp [halfOpp]
      have hdiv0 : 2 * e.1 / 2 = e.1 := by omega
      have hmod0 : 2 * e.1 % 2 = 0 := by omega
      simp only [h1, hopp, halfEndpt, halfConstraint, hdiv1, hdiv0, hmod1, hmod0, ↓reduceIte,
        List.getD_eq_getElem _ _ e.2]
      let eπ : Fin L ≃ Fin L := Equiv.ofBijective _ hbij
      exact (Fintype.sum_equiv eπ
        (fun ℓ => r g.edges[e.1].src ℓ * r g.edges[e.1].dst (g.edges[e.1].constraint ℓ))
        (fun ℓ' => r g.edges[e.1].dst ℓ' *
          r g.edges[e.1].src (invFinFun hL g.edges[e.1].constraint ℓ'))
        (fun ℓ => by
          dsimp only [eπ, Equiv.ofBijective_apply]
          rw [invFinFun_apply_self hL hbij, mul_comm])).symm
  simp_rw [hside, Fintype.expect_const]

/-- Variance identity `𝔼 (f - 𝔼 f)^2 = 𝔼 (f^2) - (𝔼 f)^2` on a finite nonempty type. -/
private theorem expect_sub_expect_sq_eq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    𝔼 i, (f i - 𝔼 j, f j) ^ 2 = (𝔼 i, f i ^ 2) - (𝔼 j, f j) ^ 2 := by
  set μ : ℝ := 𝔼 j, f j
  have hexp : ∀ i, (f i - μ) ^ 2 = f i ^ 2 - 2 * μ * f i + μ ^ 2 := fun i => by ring
  simp_rw [hexp]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  ring

/-- **Soundness of expander-product regularization**: for any loopless Unique Game `g` with
`0 < g.edges.length` and any bipartite labeling `(σ_U, σ_V)` of the `s`-step regularized game,
`satFrac(G_reg; σ_U, σ_V) ≤ 4 * (1 - unsatVal g) + 2 * expMu ^ s`. -/
theorem reg_soundness {L : ℕ} (hL : 0 < L) {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) (hloop : ∀ e ∈ g.edges, e.src ≠ e.dst) (hm : 0 < g.edges.length)
    (s : ℕ) (σU σV : Fin (2 * g.edges.length) → Fin L) :
    𝔼 p : Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep),
        (if regConstraint hL g p.1.1 (List.ofFn p.2.1) (σU p.1) =
            σV ⟨regNeighbor g p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
                regNeighbor_lt g p.1.2 p.2.1 p.2.2⟩
         then (1 : ℝ) else 0) ≤
      4 * (1 - (g.toGraph permutationEval).unsatVal) + 2 * expMu ^ s := by
  classical
  let reidx := regReidx g s
  let indU (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ := if σU h = ℓ then 1 else 0
  let indV (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ := if σV h = ℓ then 1 else 0
  let fU (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ :=
    𝔼 w₁ : Fin s → ExpStep,
      indU ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩ ℓ
  let fV (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ :=
    𝔼 w₂ : Fin s → ExpStep,
      indV ⟨walkCloud g h.1 (List.ofFn w₂), (walkCloud_ofFn_eq g h.2 w₂).2.1⟩ ℓ
  have hreidx_eq :
      𝔼 p : Fin (2 * g.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep),
          (if regConstraint hL g p.1.1 (List.ofFn p.2.1) (σU p.1) =
              σV ⟨regNeighbor g p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
                  regNeighbor_lt g p.1.2 p.2.1 p.2.2⟩
           then (1 : ℝ) else 0) =
        𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          fU h ℓ * fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) := by
    rw [← Fintype.expect_equiv reidx.symm _ _ (fun _ => rfl)]
    rw [Fintype.expect_prod_type]
    refine expect_congr rfl fun h _ => ?_
    rw [Fintype.expect_prod_type]
    have hpt (w₁ w₂ : Fin s → ExpStep) :
        let p := reidx.symm (h, w₁, w₂)
        (if regConstraint hL g p.1.1 (List.ofFn p.2.1) (σU p.1) =
            σV ⟨regNeighbor g p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
                regNeighbor_lt g p.1.2 p.2.1 p.2.2⟩
         then (1 : ℝ) else 0) =
        ∑ ℓ : Fin L,
          indU ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩ ℓ *
          indV ⟨walkCloud g (halfOpp h.1) (List.ofFn w₂),
              (walkCloud_ofFn_eq g (halfOpp_lt h.2) w₂).2.1⟩ (halfConstraint hL g h.1 ℓ) := by
      dsimp only [reidx, regReidx, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
      have hback := cloudWalkRot_involutive g s (h, w₁)
      have hwalk1 : walkCloud g (cloudWalkRot g s (h, w₁)).1.1
          (List.ofFn (cloudWalkRot g s (h, w₁)).2) = h.1 := by
        rw [← cloudWalkRot_fst_val g s (cloudWalkRot g s (h, w₁))]
        exact congrArg (fun q => q.1.1) hback
      have hu_eq : (cloudWalkRot g s (h, w₁)).1 =
          ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩ :=
        Fin.ext (cloudWalkRot_fst_val g s (h, w₁))
      have hv_eq : (⟨regNeighbor g (cloudWalkRot g s (h, w₁)).1.1
              (List.ofFn (cloudWalkRot g s (h, w₁)).2) (List.ofFn w₂),
            regNeighbor_lt g (cloudWalkRot g s (h, w₁)).1.2 (cloudWalkRot g s (h, w₁)).2 w₂⟩ :
            Fin (2 * g.edges.length)) =
          ⟨walkCloud g (halfOpp h.1) (List.ofFn w₂),
            (walkCloud_ofFn_eq g (halfOpp_lt h.2) w₂).2.1⟩ := by
        refine Fin.ext ?_
        dsimp only [regNeighbor]
        rw [hwalk1]
      have hcond_eq :
          (regConstraint hL g (cloudWalkRot g s (h, w₁)).1.1
              (List.ofFn (cloudWalkRot g s (h, w₁)).2)
              (σU (cloudWalkRot g s (h, w₁)).1) =
            σV ⟨regNeighbor g (cloudWalkRot g s (h, w₁)).1.1
                (List.ofFn (cloudWalkRot g s (h, w₁)).2) (List.ofFn w₂),
              regNeighbor_lt g (cloudWalkRot g s (h, w₁)).1.2 (cloudWalkRot g s (h, w₁)).2 w₂⟩) ↔
          (halfConstraint hL g h.1
              (σU ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩) =
            σV ⟨walkCloud g (halfOpp h.1) (List.ofFn w₂),
              (walkCloud_ofFn_eq g (halfOpp_lt h.2) w₂).2.1⟩) := by
        dsimp only [regConstraint]
        rw [hv_eq, hwalk1, hu_eq]
      rw [if_congr hcond_eq rfl rfl]
      dsimp only [indU, indV]
      rw [sum_eq_single (σU ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩)]
      · simp only [↓reduceIte, one_mul]
        by_cases hc : halfConstraint hL g h.1
            (σU ⟨walkCloud g h.1 (List.ofFn w₁), (walkCloud_ofFn_eq g h.2 w₁).2.1⟩) =
            σV ⟨walkCloud g (halfOpp h.1) (List.ofFn w₂),
              (walkCloud_ofFn_eq g (halfOpp_lt h.2) w₂).2.1⟩
        · rw [ite_eq_left hc, ite_eq_left hc.symm]
        · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc)]
      · intro ℓ _ hℓ
        rw [ite_eq_right (Ne.symm hℓ), zero_mul]
      · intro hmem; exact absurd (mem_univ _) hmem
    simp_rw [hpt, expect_sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [fU, fV, ← mul_expect, ← expect_mul]
  rw [hreidx_eq]
  let pU (v : ℕ) (ℓ : Fin L) : ℝ :=
    if hd : 0 < (vertexCloud g v).length then
      𝔼 i : Fin (vertexCloud g v).length,
        indU ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ
    else if ℓ = ⟨0, hL⟩ then 1 else 0
  let pV (v : ℕ) (ℓ : Fin L) : ℝ :=
    if hd : 0 < (vertexCloud g v).length then
      𝔼 i : Fin (vertexCloud g v).length,
        indV ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ
    else if ℓ = ⟨0, hL⟩ then 1 else 0
  have hsum_clouds (F : Fin (2 * g.edges.length) → ℝ) :
      let Vused : Finset ℕ := Finset.univ.image fun h : Fin (2 * g.edges.length) => halfEndpt g h.1
      ∑ h : Fin (2 * g.edges.length), F h =
        ∑ v ∈ Vused, ∑ i : Fin (vertexCloud g v).length,
          F ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ := by
    intro Vused
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun h : Fin (2 * g.edges.length) => halfEndpt g h.1)
      (fun h _ => Finset.mem_image.2 ⟨h, mem_univ h, rfl⟩)]
    refine sum_congr rfl fun v _ => (Finset.sum_bij
      (fun (i : Fin (vertexCloud g v).length) _ =>
        (⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ :
          Fin (2 * g.edges.length)))
      (fun i _ => Finset.mem_filter.2 ⟨mem_univ _, (cloudPos_getElem_vertexCloud g v i.2).2.1⟩)
      (fun i₁ _ i₂ _ hEq => by
        have h1 := (cloudPos_getElem_vertexCloud g v i₁.2).2.2
        have h2 := (cloudPos_getElem_vertexCloud g v i₂.2).2.2
        have hval : (vertexCloud g v)[i₁.1] = (vertexCloud g v)[i₂.1] := congrArg Fin.val hEq
        exact Fin.ext (by rw [← h1, ← h2, hval]))
      (fun h hh => by
        have hend : halfEndpt g h.1 = v := (Finset.mem_filter.1 hh).2
        have hlt : cloudPos g h.1 < (vertexCloud g v).length := by
          rw [← hend]; exact cloudPos_lt_length g h.2
        refine ⟨⟨cloudPos g h.1, hlt⟩, mem_univ _, Fin.ext ?_⟩
        simpa [hend] using getElem_vertexCloud_cloudPos g h.2)
      (fun _ _ => rfl)).symm
  have hvar_cloud (σ : Fin (2 * g.edges.length) → Fin L) :
      let ind (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ := if σ h = ℓ then 1 else 0
      let f (h : Fin (2 * g.edges.length)) (ℓ : Fin L) : ℝ :=
        𝔼 w : Fin s → ExpStep,
          ind ⟨walkCloud g h.1 (List.ofFn w), (walkCloud_ofFn_eq g h.2 w).2.1⟩ ℓ
      let p (v : ℕ) (ℓ : Fin L) : ℝ :=
        if hd : 0 < (vertexCloud g v).length then
          𝔼 i : Fin (vertexCloud g v).length,
            ind ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ
        else if ℓ = ⟨0, hL⟩ then 1 else 0
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, (f h ℓ - p (halfEndpt g h.1) ℓ) ^ 2 ≤
        expMu ^ (2 * s) := by
    intro ind f p
    let Vused : Finset ℕ := Finset.univ.image fun h : Fin (2 * g.edges.length) => halfEndpt g h.1
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hcard_pos : (0 : ℝ) < (2 * g.edges.length : ℕ) := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ hcard_pos, hsum_clouds]
    have hcloud_le (v : ℕ) (hv : v ∈ Vused) :
        ∑ i : Fin (vertexCloud g v).length,
          ∑ ℓ : Fin L,
            (f ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ -
              p (halfEndpt g (vertexCloud g v)[i.1]) ℓ) ^ 2 ≤
        expMu ^ (2 * s) * (vertexCloud g v).length := by
      obtain ⟨h₀, -, rfl⟩ := Finset.mem_image.1 hv
      have hd : 0 < (vertexCloud g (halfEndpt g h₀.1)).length :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (cloudPos_lt_length g h₀.2)
      have hdR : (0 : ℝ) < (vertexCloud g (halfEndpt g h₀.1)).length := Nat.cast_pos.2 hd
      have : Nonempty (Fin (vertexCloud g (halfEndpt g h₀.1)).length) := ⟨⟨0, hd⟩⟩
      let v := halfEndpt g h₀.1
      let d := (vertexCloud g v).length
      let cloudFun (ℓ : Fin L) (i : Fin d) : ℝ :=
        ind ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ
      have hf_eq (i : Fin d) (ℓ : Fin L) :
          f ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ =
            ((arithmeticExpander d).walk ^ s) (cloudFun ℓ) i := by
        rw [← walk_pow, walk_apply]
        refine expect_congr rfl fun w _ => ?_
        obtain ⟨hlt, hend, hcp⟩ := cloudPos_getElem_vertexCloud g v i.2
        have hw := walkCloud_ofFn_eq g hlt w
        have htrans : ∀ (v₁ v₂ : ℕ) (hveq : v₁ = v₂)
            (p₁ : Fin (vertexCloud g v₁).length) (p₂ : Fin (vertexCloud g v₂).length)
            (hp : p₁.1 = p₂.1),
            (vertexCloud g v₁)[(((arithmeticExpander (vertexCloud g v₁).length).pow s).neighbor
              p₁ w).1] =
            (vertexCloud g v₂)[(((arithmeticExpander (vertexCloud g v₂).length).pow s).neighbor
              p₂ w).1] := by
          rintro v₁ _ rfl p₁ p₂ hp
          have : p₁ = p₂ := Fin.ext hp
          subst this; rfl
        have hval : walkCloud g (vertexCloud g v)[i.1] (List.ofFn w) =
            (vertexCloud g v)[(((arithmeticExpander d).pow s).neighbor i w).1] :=
          hw.1.trans (htrans _ v hend ⟨cloudPos g (vertexCloud g v)[i.1], cloudPos_lt_length g hlt⟩
            i hcp)
        exact congrArg (fun h' => ind h' ℓ) (Fin.ext hval)
      have hp_eq (i : Fin d) (ℓ : Fin L) :
          p (halfEndpt g (vertexCloud g v)[i.1]) ℓ = 𝔼 j : Fin d, cloudFun ℓ j := by
        rw [(cloudPos_getElem_vertexCloud g v i.2).2.1]
        dsimp only [p, d, v]
        rw [dite_eq_left hd]
      have hsum_eq :
          ∑ i : Fin d, ∑ ℓ : Fin L,
              (f ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ -
                p (halfEndpt g (vertexCloud g v)[i.1]) ℓ) ^ 2 =
            ∑ i : Fin d, ∑ ℓ : Fin L,
              (((arithmeticExpander d).walk ^ s) (cloudFun ℓ) i - 𝔼 j : Fin d, cloudFun ℓ j) ^ 2 :=
        sum_congr rfl fun i _ => sum_congr rfl fun ℓ _ => by rw [hf_eq i ℓ, hp_eq i ℓ]
      change ∑ i : Fin d, ∑ ℓ : Fin L,
          (f ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ -
            p (halfEndpt g (vertexCloud g v)[i.1]) ℓ) ^ 2 ≤ expMu ^ (2 * s) * (d : ℝ)
      rw [hsum_eq, sum_comm]
      have hper_l (ℓ : Fin L) :
          ∑ i : Fin d, (((arithmeticExpander d).walk ^ s) (cloudFun ℓ) i - 𝔼 j, cloudFun ℓ j) ^ 2 ≤
            expMu ^ (2 * s) * (d : ℝ) * (𝔼 j, cloudFun ℓ j) := by
        have hmix := (arithmeticExpander d).expect_walk_pow_sub_expect_sq_le s (cloudFun ℓ)
        have hspec : (arithmeticExpander d).spectralExpansion ^ (2 * s) ≤ expMu ^ (2 * s) :=
          pow_le_pow_left₀ (arithmeticExpander d).spectralExpansion_nonneg
            (spectralExpansion_arithmeticExpander_le d) (2 * s)
        have hvar_le : 𝔼 j : Fin d, (cloudFun ℓ j - 𝔼 k, cloudFun ℓ k) ^ 2 ≤
            𝔼 j : Fin d, cloudFun ℓ j := by
          have h1 : 𝔼 j : Fin d, (cloudFun ℓ j - 𝔼 k, cloudFun ℓ k) ^ 2 ≤
              𝔼 j : Fin d, cloudFun ℓ j ^ 2 := by
            rw [expect_sub_expect_sq_eq]
            linarith [sq_nonneg (𝔼 j : Fin d, cloudFun ℓ j)]
          refine h1.trans (expect_le_expect fun j _ => ?_)
          dsimp only [cloudFun, ind]
          split_ifs <;> norm_num
        have hstep : 𝔼 i : Fin d,
            (((arithmeticExpander d).walk ^ s) (cloudFun ℓ) i - 𝔼 j, cloudFun ℓ j) ^ 2 ≤
            expMu ^ (2 * s) * (𝔼 j, cloudFun ℓ j) :=
          hmix.trans <| (mul_le_mul_of_nonneg_right hspec
            (expect_nonneg fun _ _ => sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hvar_le (pow_nonneg expMu_pos.le _))
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hdR] at hstep
        linarith
      calc ∑ ℓ : Fin L, ∑ i : Fin d,
              (((arithmeticExpander d).walk ^ s) (cloudFun ℓ) i - 𝔼 j, cloudFun ℓ j) ^ 2
          ≤ ∑ ℓ : Fin L, expMu ^ (2 * s) * (d : ℝ) * (𝔼 j, cloudFun ℓ j) :=
            sum_le_sum fun ℓ _ => hper_l ℓ
        _ = expMu ^ (2 * s) * (d : ℝ) * ∑ ℓ : Fin L, 𝔼 j, cloudFun ℓ j := by rw [← mul_sum]
        _ = expMu ^ (2 * s) * (d : ℝ) * 1 := by
            congr 1
            rw [← expect_sum_comm]
            have h1 (j : Fin d) : ∑ ℓ : Fin L, cloudFun ℓ j = 1 := by
              simp [cloudFun, ind]
            simp [h1]
        _ = expMu ^ (2 * s) * (d : ℝ) := mul_one _
    calc ∑ v ∈ Vused, ∑ i : Fin (vertexCloud g v).length,
            ∑ ℓ : Fin L,
              (f ⟨(vertexCloud g v)[i.1], (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ -
                p (halfEndpt g (vertexCloud g v)[i.1]) ℓ) ^ 2
        ≤ ∑ v ∈ Vused, expMu ^ (2 * s) * ((vertexCloud g v).length : ℝ) :=
          sum_le_sum fun v hv => hcloud_le v hv
      _ = expMu ^ (2 * s) * ∑ v ∈ Vused, ((vertexCloud g v).length : ℝ) := by rw [← mul_sum]
      _ = expMu ^ (2 * s) * ((2 * g.edges.length : ℕ) : ℝ) := by
          congr 1
          have htot := hsum_clouds (fun _ => (1 : ℝ))
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htot
          exact htot.symm
  have hvarU := hvar_cloud σU
  have hvarV := hvar_cloud σV
  have hcs (A B : Fin (2 * g.edges.length) → Fin L → ℝ) :
      (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, A h ℓ * B h ℓ) ^ 2 ≤
        (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, A h ℓ ^ 2) *
        (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, B h ℓ ^ 2) := by
    have h1 := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin (2 * g.edges.length) × Fin L))
      (fun x => A x.1 x.2) (fun x => B x.1 x.2)
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have hconv (F : Fin (2 * g.edges.length) → Fin L → ℝ) :
        𝔼 x : Fin (2 * g.edges.length) × Fin L, F x.1 x.2 =
          (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, F h ℓ) / (L : ℝ) := by
      rw [Fintype.expect_prod_type]
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
      ring
    rw [hconv (fun h ℓ => A h ℓ * B h ℓ), hconv (fun h ℓ => A h ℓ ^ 2),
      hconv (fun h ℓ => B h ℓ ^ 2)] at h1
    rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hLpos)] at h1
    exact h1
  have hfV_sum (h : Fin (2 * g.edges.length)) :
      ∑ ℓ : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) ^ 2 ≤ 1 := by
    let eπ : Fin L ≃ Fin L := Equiv.ofBijective _ (bijective_halfConstraint hL hg h.2)
    have hre : ∑ ℓ : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) ^ 2 =
        ∑ ℓ' : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' ^ 2 :=
      Fintype.sum_equiv eπ _ _ fun _ => rfl
    rw [hre]
    have h01 (ℓ' : Fin L) : 0 ≤ fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' ∧
        fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' ≤ 1 := by
      constructor
      · exact expect_nonneg fun _ _ => by dsimp [indV]; split_ifs <;> norm_num
      · calc fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ'
            ≤ 𝔼 _w : Fin s → ExpStep, (1 : ℝ) :=
              expect_le_expect fun _ _ => by dsimp [indV]; split_ifs <;> norm_num
          _ = 1 := Fintype.expect_const 1
    calc ∑ ℓ' : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' ^ 2
        ≤ ∑ ℓ' : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' :=
          sum_le_sum fun ℓ' _ => by have := h01 ℓ'; nlinarith
      _ = 𝔼 w : Fin s → ExpStep, ∑ ℓ' : Fin L,
            indV ⟨walkCloud g (halfOpp h.1) (List.ofFn w),
              (walkCloud_ofFn_eq g (halfOpp_lt h.2) w).2.1⟩ ℓ' := by
          rw [← expect_sum_comm]
      _ = 1 := by
          have h1 (w : Fin s → ExpStep) : ∑ ℓ' : Fin L,
              indV ⟨walkCloud g (halfOpp h.1) (List.ofFn w),
                (walkCloud_ofFn_eq g (halfOpp_lt h.2) w).2.1⟩ ℓ' = 1 := by
            simp [indV]
          simp [h1]
  have hpU_prob (v : ℕ) : (∀ ℓ, 0 ≤ pU v ℓ) ∧ ∑ ℓ : Fin L, pU v ℓ = 1 := by
    dsimp only [pU]
    split_ifs with hd
    · refine ⟨fun ℓ => expect_nonneg fun _ _ => by dsimp [indU]; split_ifs <;> norm_num, ?_⟩
      rw [← expect_sum_comm]
      have h1 (i : Fin (vertexCloud g v).length) :
          ∑ ℓ : Fin L, indU ⟨(vertexCloud g v)[i.1],
            (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ = 1 := by
        simp [indU]
      have : Nonempty (Fin (vertexCloud g v).length) := ⟨⟨0, hd⟩⟩
      simp [h1]
    · exact ⟨fun ℓ => by split_ifs <;> norm_num, by simp⟩
  have hpV_prob (v : ℕ) : (∀ ℓ, 0 ≤ pV v ℓ) ∧ ∑ ℓ : Fin L, pV v ℓ = 1 := by
    dsimp only [pV]
    split_ifs with hd
    · refine ⟨fun ℓ => expect_nonneg fun _ _ => by dsimp [indV]; split_ifs <;> norm_num, ?_⟩
      rw [← expect_sum_comm]
      have h1 (i : Fin (vertexCloud g v).length) :
          ∑ ℓ : Fin L, indV ⟨(vertexCloud g v)[i.1],
            (cloudPos_getElem_vertexCloud g v i.2).1⟩ ℓ = 1 := by
        simp [indV]
      have : Nonempty (Fin (vertexCloud g v).length) := ⟨⟨0, hd⟩⟩
      simp [h1]
    · exact ⟨fun ℓ => by split_ifs <;> norm_num, by simp⟩
  have hpU_sq (h : Fin (2 * g.edges.length)) : ∑ ℓ : Fin L, pU (halfEndpt g h.1) ℓ ^ 2 ≤ 1 := by
    have ⟨h0, h1⟩ := hpU_prob (halfEndpt g h.1)
    have hle1 (ℓ : Fin L) : pU (halfEndpt g h.1) ℓ ≤ 1 := by
      rw [← h1]
      exact single_le_sum (fun x _ => h0 x) (mem_univ ℓ)
    calc ∑ ℓ : Fin L, pU (halfEndpt g h.1) ℓ ^ 2
        ≤ ∑ ℓ : Fin L, pU (halfEndpt g h.1) ℓ :=
          sum_le_sum fun ℓ _ => by have := h0 ℓ; have := hle1 ℓ; nlinarith
      _ = 1 := h1
  have hvarV_opp :
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
            pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ)) ^ 2 ≤
        expMu ^ (2 * s) := by
    have hinner (h : Fin (2 * g.edges.length)) :
        ∑ ℓ : Fin L,
            (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
              pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ)) ^ 2 =
          ∑ ℓ' : Fin L,
            (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' - pV (halfEndpt g (halfOpp h.1)) ℓ') ^ 2 := by
      let eπ : Fin L ≃ Fin L := Equiv.ofBijective _ (bijective_halfConstraint hL hg h.2)
      exact Fintype.sum_equiv eπ _ _ (fun _ => rfl)
    simp_rw [hinner]
    let oppE : Fin (2 * g.edges.length) ≃ Fin (2 * g.edges.length) :=
      ⟨fun h => ⟨halfOpp h.1, halfOpp_lt h.2⟩, fun h => ⟨halfOpp h.1, halfOpp_lt h.2⟩,
        fun h => Fin.ext (halfOpp_involutive h.1), fun h => Fin.ext (halfOpp_involutive h.1)⟩
    have heq : 𝔼 h : Fin (2 * g.edges.length),
          ∑ ℓ' : Fin L, (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ ℓ' -
            pV (halfEndpt g (halfOpp h.1)) ℓ') ^ 2 =
        𝔼 h' : Fin (2 * g.edges.length),
          ∑ ℓ' : Fin L, (fV h' ℓ' - pV (halfEndpt g h'.1) ℓ') ^ 2 :=
      Fintype.expect_equiv oppE _ _ fun _ => rfl
    rw [heq]
    exact hvarV
  have herr1 :
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          (fU h ℓ - pU (halfEndpt g h.1) ℓ) *
            fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) ≤ expMu ^ s := by
    have h1 := hcs (fun h ℓ => fU h ℓ - pU (halfEndpt g h.1) ℓ)
      (fun h ℓ => fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ))
    have h2 : 𝔼 h : Fin (2 * g.edges.length),
        ∑ ℓ : Fin L, fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) ^ 2 ≤ 1 := by
      have : Nonempty (Fin (2 * g.edges.length)) := ⟨⟨0, by omega⟩⟩
      exact (expect_le_expect fun h _ => hfV_sum h).trans_eq (Fintype.expect_const 1)
    have hsq : (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
        (fU h ℓ - pU (halfEndpt g h.1) ℓ) *
          fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ)) ^ 2 ≤
        (expMu ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2]
      calc _ ≤ _ := h1
        _ ≤ expMu ^ (2 * s) * 1 :=
            mul_le_mul hvarU h2 (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
              (pow_nonneg expMu_pos.le _)
        _ = expMu ^ (2 * s) := mul_one _
    exact le_of_sq_le_sq hsq (pow_nonneg expMu_pos.le s)
  have herr2 :
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          pU (halfEndpt g h.1) ℓ *
            (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
              pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ)) ≤ expMu ^ s := by
    have h1 := hcs (fun h ℓ => pU (halfEndpt g h.1) ℓ)
      (fun h ℓ => fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
        pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ))
    have h2 : 𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L, pU (halfEndpt g h.1) ℓ ^ 2 ≤ 1 := by
      have : Nonempty (Fin (2 * g.edges.length)) := ⟨⟨0, by omega⟩⟩
      exact (expect_le_expect fun h _ => hpU_sq h).trans_eq (Fintype.expect_const 1)
    have hsq : (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
        pU (halfEndpt g h.1) ℓ *
          (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
            pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ))) ^ 2 ≤
        (expMu ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2]
      calc _ ≤ _ := h1
        _ ≤ 1 * expMu ^ (2 * s) :=
            mul_le_mul h2 hvarV_opp (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
              zero_le_one
        _ = expMu ^ (2 * s) := one_mul _
    exact le_of_sq_le_sq hsq (pow_nonneg expMu_pos.le s)
  let r (v : ℕ) (ℓ : Fin L) : ℝ := (pU v ℓ + pV v ℓ) / 2
  have hr0 (v : ℕ) (ℓ : Fin L) : 0 ≤ r v ℓ :=
    div_nonneg (add_nonneg ((hpU_prob v).1 ℓ) ((hpV_prob v).1 ℓ)) zero_le_two
  have hr1 (v : ℕ) : ∑ ℓ : Fin L, r v ℓ = 1 := by
    simp only [r, ← sum_div, sum_add_distrib, (hpU_prob v).2, (hpV_prob v).2]
    norm_num
  have hmain_le :
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          pU (halfEndpt g h.1) ℓ * pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ) ≤
        4 * (1 - (g.toGraph permutationEval).unsatVal) := by
    have h4r :
        𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
            pU (halfEndpt g h.1) ℓ * pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ) ≤
          4 * 𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
            r (halfEndpt g h.1) ℓ * r (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ) := by
      rw [mul_expect]
      refine expect_le_expect fun h _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun ℓ _ => ?_
      have h1 := (hpU_prob (halfEndpt g h.1)).1 ℓ
      have h2 := (hpV_prob (halfEndpt g h.1)).1 ℓ
      have h3 := (hpU_prob (halfEndpt g (halfOpp h.1))).1 (halfConstraint hL g h.1 ℓ)
      have h4 := (hpV_prob (halfEndpt g (halfOpp h.1))).1 (halfConstraint hL g h.1 ℓ)
      dsimp only [r]
      nlinarith
    rw [expect_halfEdge_r_eq hL hg r] at h4r
    exact h4r.trans (mul_le_mul_of_nonneg_left
      (exists_labeling_of_prob_dist hL hloop hm r hr0 hr1) (by norm_num))
  have hdecomp :
      𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          fU h ℓ * fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) =
        (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          pU (halfEndpt g h.1) ℓ * pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ)) +
        (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          (fU h ℓ - pU (halfEndpt g h.1) ℓ) *
            fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ)) +
        (𝔼 h : Fin (2 * g.edges.length), ∑ ℓ : Fin L,
          pU (halfEndpt g h.1) ℓ *
            (fV ⟨halfOpp h.1, halfOpp_lt h.2⟩ (halfConstraint hL g h.1 ℓ) -
              pV (halfEndpt g (halfOpp h.1)) (halfConstraint hL g h.1 ℓ))) := by
    rw [← expect_add_distrib, ← expect_add_distrib]
    refine expect_congr rfl fun h _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ _ => by ring
  linarith

/-! ### Polynomial-Time Certificates for Expander-Product Regularization -/

private theorem computableInPolyTime_halfEndpt (L : ℕ) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => halfEndpt p.1 p.2)
      (encPair (encUG L) encUnary) encUnary := by
  unfold halfEndpt
  have hg : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.1)
      (encPair (encUG L) encUnary) (encUG L) := fst _ _
  have hh : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2)
      (encPair (encUG L) encUnary) encUnary := snd _ _
  have hdiv : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2 / 2)
      (encPair (encUG L) encUnary) encUnary := (unary_div_const 2).comp' hh
  have hmod : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2 % 2)
      (encPair (encUG L) encUnary) encUnary :=
    unary_mod.comp' (hh.prod (const 2))
  have hedge : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.1.edges.getD (p.2 / 2) (idEdge L))
      (encPair (encUG L) encUnary) (encUGEdge L) :=
    listGetDWithInput (Encoded.Graph.isPolyTime_edges hg) hdiv (idEdge L)
  have hres := ite_decide (condition := fun p => p.2 % 2 = 0)
    (decide_eq' hmod (const 0)) (Edge.isPolyTime_src hedge) (Edge.isPolyTime_dst hedge)
  exact hres

private theorem computableInPolyTime_halfOpp :
    ComputableInPolyTime halfOpp encUnary encUnary := by
  unfold halfOpp
  have hmod : ComputableInPolyTime (fun h : ℕ => h % 2) encUnary encUnary :=
    unary_mod.comp' (id'.prod (const 2))
  have hres := ite_decide (condition := fun h => h % 2 = 0) (decide_eq' hmod (const 0))
    (unary_add' id' (const 1)) (unary_sub' id' (const 1))
  exact hres

private theorem computableInPolyTime_halfConstraint {L : ℕ} (hL : 0 < L) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => halfConstraint hL p.1 p.2)
      (encPair (encUG L) encUnary) (encPi (encFinEnum (Fin L))) := by
  unfold halfConstraint
  have hg : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.1)
      (encPair (encUG L) encUnary) (encUG L) := fst _ _
  have hh : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2)
      (encPair (encUG L) encUnary) encUnary := snd _ _
  have hdiv : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2 / 2)
      (encPair (encUG L) encUnary) encUnary := (unary_div_const 2).comp' hh
  have hmod : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.2 % 2)
      (encPair (encUG L) encUnary) encUnary := unary_mod.comp' (hh.prod (const 2))
  have hedge : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => p.1.edges.getD (p.2 / 2) (idEdge L))
      (encPair (encUG L) encUnary) (encUGEdge L) :=
    listGetDWithInput (Encoded.Graph.isPolyTime_edges hg) hdiv (idEdge L)
  have hc : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
        (p.1.edges.getD (p.2 / 2) (idEdge L)).constraint)
      (encPair (encUG L) encUnary) (encPi (encFinEnum (Fin L))) :=
    Edge.isPolyTime_constraint hedge
  have hinv := (ComputableInPolyTime.of_finite (encIn := encPi (encFinEnum (Fin L)))
    (encOut := encPi (encFinEnum (Fin L))) (invFinFun hL)).comp' hc
  have hres := ite_decide (condition := fun p => p.2 % 2 = 0) (decide_eq' hmod (const 0)) hc hinv
  exact hres

private theorem computableInPolyTime_vertexCloud (L : ℕ) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => vertexCloud p.1 p.2)
      (encPair (encUG L) encUnary) (encList encUnary) := by
  unfold vertexCloud
  have hlen : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => 2 * p.1.edges.length)
      (encPair (encUG L) encUnary) encUnary :=
    unary_mul' (const 2)
      ((length_list (encUGEdge L)).comp' (Encoded.Graph.isPolyTime_edges (fst _ _)))
  have hrange : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => List.range (2 * p.1.edges.length))
      (encPair (encUG L) encUnary) (encList encUnary) :=
    unary_range' hlen
  have hend : ComputableInPolyTime
      (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × ℕ => halfEndpt q.1.1 q.2)
      (encPair (encPair (encUG L) encUnary) encUnary) encUnary :=
    (computableInPolyTime_halfEndpt L).comp'
      (((fst (encUG L) encUnary).comp' (fst (encPair (encUG L) encUnary) encUnary)).prod
        (snd (encPair (encUG L) encUnary) encUnary))
  have hv : ComputableInPolyTime
      (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encUG L) encUnary) encUnary) encUnary :=
    (snd _ _).comp' (fst _ _)
  exact filterWithInput (test := fun p h' => decide (halfEndpt p.1 h' = p.2)) hrange
    (decide_eq' hend hv)

private theorem computableInPolyTime_cloudPos (L : ℕ) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => cloudPos p.1 p.2)
      (encPair (encUG L) encUnary) encUnary := by
  unfold cloudPos
  have hrange : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => List.range p.2)
      (encPair (encUG L) encUnary) (encList encUnary) :=
    unary_range' (snd _ _)
  have hend1 : ComputableInPolyTime
      (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × ℕ => halfEndpt q.1.1 q.2)
      (encPair (encPair (encUG L) encUnary) encUnary) encUnary :=
    (computableInPolyTime_halfEndpt L).comp'
      (((fst (encUG L) encUnary).comp' (fst (encPair (encUG L) encUnary) encUnary)).prod
        (snd (encPair (encUG L) encUnary) encUnary))
  have hend2 : ComputableInPolyTime
      (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × ℕ => halfEndpt q.1.1 q.1.2)
      (encPair (encPair (encUG L) encUnary) encUnary) encUnary :=
    (computableInPolyTime_halfEndpt L).comp' (fst (encPair (encUG L) encUnary) encUnary)
  exact (length_list encUnary).comp'
    (filterWithInput (test := fun p h' => decide (halfEndpt p.1 h' = halfEndpt p.1 p.2))
      hrange (decide_eq' hend1 hend2))

private theorem computableInPolyTime_stepCloud (L : ℕ) (a : ExpStep) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => stepCloud p.1 p.2 a)
      (encPair (encUG L) encUnary) encUnary := by
  unfold stepCloud
  have hcloud := (computableInPolyTime_vertexCloud L).comp'
    ((fst _ _).prod (computableInPolyTime_halfEndpt L))
  have hd := (length_list encUnary).comp' hcloud
  have hpos := computableInPolyTime_cloudPos L
  have hnext := ((polytime_arithmeticExpanderRotate (encFinite ExpStep)).fst').comp'
    (hd.prod (hpos.prod (const a)))
  exact listGetDWithInput hcloud hnext 0

theorem computableInPolyTime_walkCloud (L : ℕ) (w : List ExpStep) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => walkCloud p.1 p.2 w)
      (encPair (encUG L) encUnary) encUnary := by
  induction w with
  | nil => exact snd _ _
  | cons a rest ih =>
    have hstep := ih.comp' ((fst _ _).prod (computableInPolyTime_stepCloud L a))
    exact hstep

theorem computableInPolyTime_regNeighbor (L : ℕ) (w₁ w₂ : List ExpStep) :
    ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => regNeighbor p.1 p.2 w₁ w₂)
      (encPair (encUG L) encUnary) encUnary := by
  unfold regNeighbor
  have hw1 := computableInPolyTime_walkCloud L w₁
  have hopp := computableInPolyTime_halfOpp.comp' hw1
  have hres := (computableInPolyTime_walkCloud L w₂).comp' ((fst _ _).prod hopp)
  exact hres

theorem computableInPolyTime_regConstraint {L : ℕ} (hL : 0 < L) (w₁ : List ExpStep) :
    ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => regConstraint hL p.1 p.2 w₁)
      (encPair (encUG L) encUnary) (encPi (encFinEnum (Fin L))) := by
  unfold regConstraint
  have hres := (computableInPolyTime_halfConstraint hL).comp'
    ((fst _ _).prod (computableInPolyTime_walkCloud L w₁))
  exact hres

end CslibFrontier.PCP
