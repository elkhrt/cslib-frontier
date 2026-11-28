module

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Prod

/-!
# Read-Only Adaptive Cell-Probe Samplers, Non-Adaptive Locality, and Uncovered-Block Dichotomy

This module formalizes read-only adaptive cell-probe decision trees over arbitrary cell index types
and finite symbol alphabets, `d`-local (non-adaptive `d`-probe) functions, their
essential-coordinate
characterization, elementary adaptive-to-local simulations, and a hybrid-argument dichotomy for
multi-bit functions of independent discrete random variables in which no single input coordinate
affects all output bits.

## Main definitions

* `CslibFrontier.Computability.CellProbe.Sampling.CellProbeTree`: adaptive read-only cell-probe
  decision tree over cell index type `ι`, symbol alphabet `α`, and output type `β`, with evaluation
  (`eval`), worst-case depth (`depth`), and reachable probed-cell set (`allProbedCells`).
* `CslibFrontier.Computability.CellProbe.Sampling.IsAdaptiveSampleable`: exact sampling of a
  distribution over `Fin M → Bool` by at most `q` adaptive cell probes per output bit to independent
  uniform symbols from `Fin N`.
* `CslibFrontier.Computability.CellProbe.Sampling.IsLocal`: `d`-local (non-adaptive `d`-probe)
  function whose output coordinates each depend on at most `d` input cells.
* `CslibFrontier.Computability.CellProbe.Sampling.Affects`,
  `CslibFrontier.Computability.CellProbe.Sampling.essentialCoords`: coordinate influence predicate
  and finite set of essential input coordinates for an output bit.

## Main results

* `CslibFrontier.Computability.CellProbe.Sampling.CellProbeTree.card_allProbedCells_le`:
  geometric bound `|allProbedCells t| ≤ ∑ j < t.depth, |α| ^ j`.
* `CslibFrontier.Computability.CellProbe.Sampling.isLocal_iff_card_essentialCoords_le`:
  characterization of `d`-locality via essential-coordinate cardinality.
* `CslibFrontier.Computability.CellProbe.Sampling.one_probe_isLocal_one`: every 1-probe adaptive
  cell-probe sampler is 1-local.
* `CslibFrontier.Computability.CellProbe.Sampling.small_alphabet_adaptive_to_local`: every
  depth-`d` adaptive cell-probe sampler over alphabet `Fin s` is `(∑ j < d, s ^ j)`-local.
* `CslibFrontier.Computability.CellProbe.Sampling.uncovered_block_dichotomy`: hybrid-argument
  dichotomy showing that a `k`-bit function (`k ≥ 2`) of independent inputs with no single input
  affecting all `k` output bits is either non-constant with probability at least `1 / (100 * k)` or
  equals a fixed constant string `0^k` or `1^k` with probability at least `2 / 3`.
-/

public section

namespace CslibFrontier.Computability.CellProbe.Sampling

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-- An adaptive read-only cell-probe decision tree querying cells in `ι` with symbol alphabet `α`
and outputting a value in `β`. -/
inductive CellProbeTree (ι α β : Type*) : Type _ where
  /-- Output a value without making further probes. -/
  | leaf (val : β) : CellProbeTree ι α β
  /-- Probe `cell` and branch adaptively on the observed symbol in `α`. -/
  | query (cell : ι) (cont : α → CellProbeTree ι α β) : CellProbeTree ι α β

namespace CellProbeTree

variable {ι α β : Type*}

/-- Evaluate an adaptive cell-probe decision tree on a cell assignment `x : ι → α`. -/
@[expose] def eval : CellProbeTree ι α β → (ι → α) → β
  | .leaf b, _ => b
  | .query c cont, x => (cont (x c)).eval x

/-- Worst-case number of cell probes (tree depth) of an adaptive cell-probe decision tree over a
finite alphabet `α`. -/
@[expose] def depth [Fintype α] : CellProbeTree ι α β → ℕ
  | .leaf _ => 0
  | .query _ cont => Finset.univ.sup (fun v => (cont v).depth) + 1

/-- Set of all cells that can be probed along any root-to-leaf path of the tree. -/
@[expose] def allProbedCells [Fintype α] [DecidableEq ι] : CellProbeTree ι α β → Finset ι
  | .leaf _ => ∅
  | .query c cont => insert c (Finset.univ.biUnion fun v => (cont v).allProbedCells)

@[simp]
theorem eval_leaf (b : β) (x : ι → α) : (leaf b : CellProbeTree ι α β).eval x = b :=
  rfl

@[simp]
theorem eval_query (c : ι) (cont : α → CellProbeTree ι α β) (x : ι → α) :
    (query c cont).eval x = (cont (x c)).eval x :=
  rfl

@[simp]
theorem depth_leaf [Fintype α] (b : β) : (leaf b : CellProbeTree ι α β).depth = 0 :=
  rfl

@[simp]
theorem depth_query [Fintype α] (c : ι) (cont : α → CellProbeTree ι α β) :
    (query c cont).depth = Finset.univ.sup (fun v => (cont v).depth) + 1 :=
  rfl

theorem depth_query_le [Fintype α] {c : ι} {cont : α → CellProbeTree ι α β} {q : ℕ}
    (h : ∀ v, (cont v).depth ≤ q) : (query c cont).depth ≤ q + 1 :=
  Nat.add_le_add_right (Finset.sup_le fun v _ => h v) 1

/-- A cell-probe decision tree depends only on the cells in `allProbedCells`. -/
theorem eval_eq_of_eq_on_allProbedCells [Fintype α] [DecidableEq ι]
    (t : CellProbeTree ι α β) {x y : ι → α}
    (h : ∀ c ∈ t.allProbedCells, x c = y c) : t.eval x = t.eval y := by
  induction t with
  | leaf b => rfl
  | query c cont ih =>
    have hc : x c = y c := h c (Finset.mem_insert_self c _)
    simp only [eval_query, hc]
    refine ih (y c) fun c' hc' => h c' ?_
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y c, Finset.mem_univ _, hc'⟩)

/-- Geometric bound on the total number of cells probed along any path of a tree of depth `d` over
alphabet `α`: `|allProbedCells t| ≤ ∑ j < t.depth, |α| ^ j`. -/
theorem card_allProbedCells_le [Fintype α] [DecidableEq ι] (t : CellProbeTree ι α β) :
    t.allProbedCells.card ≤ ∑ j ∈ Finset.range t.depth, (Fintype.card α) ^ j := by
  induction t with
  | leaf b => simp [allProbedCells]
  | query c cont ih =>
    set d := Finset.univ.sup fun v => (cont v).depth
    have hcard :
        (query c cont).allProbedCells.card ≤
          1 + ∑ v : α, (cont v).allProbedCells.card := by
      calc (insert c (Finset.univ.biUnion fun v => (cont v).allProbedCells)).card
          ≤ (Finset.univ.biUnion fun v => (cont v).allProbedCells).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ v : α, (cont v).allProbedCells.card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ = 1 + ∑ v : α, (cont v).allProbedCells.card := Nat.add_comm _ _
    have hsub (v : α) :
        (cont v).allProbedCells.card ≤ ∑ j ∈ Finset.range d, (Fintype.card α) ^ j :=
      (ih v).trans (Finset.sum_le_sum_of_subset
        (Finset.range_mono (Finset.le_sup (f := fun u => (cont u).depth) (Finset.mem_univ v))))
    have hsum :
        ∑ v : α, (cont v).allProbedCells.card ≤
          Fintype.card α * ∑ j ∈ Finset.range d, (Fintype.card α) ^ j := by
      calc ∑ v : α, (cont v).allProbedCells.card
          ≤ ∑ _v : α, ∑ j ∈ Finset.range d, (Fintype.card α) ^ j :=
            Finset.sum_le_sum fun v _ => hsub v
        _ = Fintype.card α * ∑ j ∈ Finset.range d, (Fintype.card α) ^ j := by
            simp [Finset.sum_const, smul_eq_mul]
    have hgeom :
        1 + Fintype.card α * ∑ j ∈ Finset.range d, (Fintype.card α) ^ j =
          ∑ j ∈ Finset.range (d + 1), (Fintype.card α) ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      have hpow (j : ℕ) : Fintype.card α * (Fintype.card α) ^ j = (Fintype.card α) ^ (j + 1) := by
        rw [pow_succ']
      simp_rw [hpow]
      rw [Nat.add_comm]
    exact hcard.trans ((Nat.add_le_add_left hsum 1).trans hgeom.le)

end CellProbeTree

/-- A distribution `D` over `Fin M → Bool` is exactly sampleable by `q` adaptive cell probes to
independent uniform symbols from `Fin N` if there exist `m : ℕ` and adaptive decision trees
`T : Fin M → CellProbeTree (Fin m) (Fin N) Bool`, each of depth at most `q`, whose output on
uniform `(Fin N)^m` equals `D`. -/
def IsAdaptiveSampleable (q N : ℕ) [NeZero N] {M : ℕ} (D : PMF (Fin M → Bool)) : Prop :=
  ∃ (m : ℕ) (T : Fin M → CellProbeTree (Fin m) (Fin N) Bool),
    (∀ r : Fin M, (T r).depth ≤ q) ∧
    (PMF.uniformOfFintype (Fin m → Fin N)).map (fun x r => (T r).eval x) = D

/-- A function `f : (Fin m → α) → (ι → β)` is `d`-local (computable by at most `d` non-adaptive
cell probes per output coordinate) if each output coordinate `r` depends on at most `d` input
cells. -/
def IsLocal {m : ℕ} {α ι β : Type*} (d : ℕ) (f : (Fin m → α) → (ι → β)) : Prop :=
  ∀ r : ι, ∃ S : Finset (Fin m), S.card ≤ d ∧
    ∀ x y : Fin m → α, (∀ j ∈ S, x j = y j) → f x r = f y r

/-- Non-`@[simp]` unfolding characterization of `IsLocal`. -/
theorem isLocal_iff {m : ℕ} {α ι β : Type*} (d : ℕ) (f : (Fin m → α) → (ι → β)) :
    IsLocal d f ↔
      ∀ r : ι, ∃ S : Finset (Fin m), S.card ≤ d ∧
        ∀ x y : Fin m → α, (∀ j ∈ S, x j = y j) → f x r = f y r :=
  Iff.rfl

/-- Monotonicity of `IsLocal` in the locality bound `d`. -/
theorem IsLocal.mono {m : ℕ} {α ι β : Type*} {d₁ d₂ : ℕ} {f : (Fin m → α) → (ι → β)}
    (hf : IsLocal d₁ f) (hle : d₁ ≤ d₂) : IsLocal d₂ f := fun r => by
  obtain ⟨S, hcard, hdep⟩ := hf r
  exact ⟨S, hcard.trans hle, hdep⟩

/-- Pulling back output coordinates along any map `π : ι' → ι` preserves `d`-locality. -/
theorem IsLocal.comp_coord {m : ℕ} {α ι ι' β : Type*} {d : ℕ} {f : (Fin m → α) → (ι → β)}
    (hf : IsLocal d f) (π : ι' → ι) : IsLocal d (fun x r' => f x (π r')) :=
  fun r' => hf (π r')

/-- An input cell `c : Fin m` affects output coordinate `r` of `f` if changing cell `c` alone
can change the value of `f · r`. -/
def Affects {m : ℕ} {α ι β : Type*} (f : (Fin m → α) → (ι → β)) (c : Fin m) (r : ι) : Prop :=
  ∃ (x : Fin m → α) (v : α), f (Function.update x c v) r ≠ f x r

/-- Set of input cells that affect output coordinate `r` of `f`. -/
noncomputable def essentialCoords {m : ℕ} {α ι β : Type*}
    (f : (Fin m → α) → (ι → β)) (r : ι) : Finset (Fin m) :=
  let _ := Classical.decPred (fun c : Fin m => Affects f c r)
  Finset.univ.filter fun c => Affects f c r

@[simp]
theorem mem_essentialCoords_iff {m : ℕ} {α ι β : Type*}
    (f : (Fin m → α) → (ι → β)) (r : ι) (c : Fin m) :
    c ∈ essentialCoords f r ↔ Affects f c r := by
  classical
  simp [essentialCoords]

/-- If `x` and `y` agree on every input cell affecting coordinate `r`, then `f x r = f y r`. -/
theorem apply_eq_of_eq_on_essentialCoords {m : ℕ} {α ι β : Type*}
    (f : (Fin m → α) → (ι → β)) (r : ι) {x y : Fin m → α}
    (h : ∀ c ∈ essentialCoords f r, x c = y c) : f x r = f y r := by
  classical
  have haux : ∀ (D : Finset (Fin m)) (x y : Fin m → α),
      (∀ c ∉ D, x c = y c) → (∀ c ∈ D, ¬ Affects f c r) → f x r = f y r := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro x y hxy _
      have hfun : x = y := funext fun c => hxy c (Finset.notMem_empty c)
      rw [hfun]
    | @insert a D ha ih =>
      intro x y hxy hna
      have ha_na : ¬ Affects f a r := hna a (Finset.mem_insert_self a D)
      have hstep : f (Function.update x a (y a)) r = f x r := by
        by_contra hne
        exact ha_na ⟨x, y a, hne⟩
      rw [← hstep]
      refine ih (Function.update x a (y a)) y ?_ fun c hc =>
        hna c (Finset.mem_insert_of_mem hc)
      intro c hc
      by_cases hca : c = a
      · subst hca
        simp
      · rw [Function.update_of_ne hca]
        exact hxy c (by simp [hca, hc])
  refine haux (Finset.univ.filter fun c => x c ≠ y c) x y ?_ ?_
  · intro c hc
    by_contra hne
    exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
  · intro c hc haff
    have hne : x c ≠ y c := (Finset.mem_filter.mp hc).2
    exact hne (h c ((mem_essentialCoords_iff f r c).mpr haff))

/-- Semantic characterization of `d`-locality: `f` is `d`-local if and only if each output
coordinate is affected by at most `d` input cells. -/
theorem isLocal_iff_card_essentialCoords_le {m : ℕ} {α ι β : Type*}
    (d : ℕ) (f : (Fin m → α) → (ι → β)) :
    IsLocal d f ↔ ∀ r : ι, (essentialCoords f r).card ≤ d := by
  constructor
  · intro hf r
    obtain ⟨S, hcard, hdep⟩ := hf r
    have hsub : essentialCoords f r ⊆ S := by
      intro c hc
      by_contra hcS
      obtain ⟨x, v, hne⟩ := (mem_essentialCoords_iff f r c).mp hc
      exact hne (hdep (Function.update x c v) x fun j hj =>
        Function.update_of_ne (fun (h : j = c) => hcS (h ▸ hj)) v x)
    exact (Finset.card_le_card hsub).trans hcard
  · intro h r
    exact ⟨essentialCoords f r, h r, fun _ _ hxy =>
      apply_eq_of_eq_on_essentialCoords f r hxy⟩

/-- Any adaptive cell-probe sampler making at most 1 probe per output bit is 1-local. -/
theorem one_probe_isLocal_one {m N M : ℕ}
    (T : Fin M → CellProbeTree (Fin m) (Fin N) Bool)
    (hdepth : ∀ r : Fin M, (T r).depth ≤ 1) :
    IsLocal 1 (fun x r => (T r).eval x) := by
  intro r
  cases hT : T r with
  | leaf b =>
    refine ⟨∅, by simp, fun _ _ _ => by simp [hT]⟩
  | query c cont =>
    have hcont_zero (v : Fin N) : (cont v).depth = 0 := by
      have h := hdepth r
      rw [hT, CellProbeTree.depth] at h
      have hv : (cont v).depth ≤ Finset.univ.sup fun u => (cont u).depth :=
        Finset.le_sup (f := fun u => (cont u).depth) (Finset.mem_univ v)
      omega
    refine ⟨{c}, by simp, fun x y hxy => ?_⟩
    have hc : x c = y c := hxy c (Finset.mem_singleton_self c)
    simp only [hT, CellProbeTree.eval_query, hc]
    cases hsub : cont (y c) with
    | leaf b => rfl
    | query c' cont' =>
      have h0 := hcont_zero (y c)
      rw [hsub, CellProbeTree.depth] at h0
      omega

/-- Any adaptive cell-probe sampler of depth at most `d` over alphabet `Fin s` can be simulated
non-adaptively with locality `∑ j < d, s ^ j`. -/
theorem small_alphabet_adaptive_to_local {m s M d : ℕ}
    (T : Fin M → CellProbeTree (Fin m) (Fin s) Bool)
    (hdepth : ∀ r : Fin M, (T r).depth ≤ d) :
    IsLocal (∑ j ∈ Finset.range d, s ^ j) (fun x r => (T r).eval x) := by
  intro r
  refine ⟨(T r).allProbedCells, ?_, fun x y hxy => (T r).eval_eq_of_eq_on_allProbedCells hxy⟩
  have hcard := (T r).card_allProbedCells_le
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (hdepth r)))

private theorem toOuterMeasure_iUnion_toReal_le {α ι : Type*} [Finite α] [Fintype ι]
    (P : PMF α) (E : ι → Set α) :
    (P.toOuterMeasure (⋃ i : ι, E i)).toReal ≤ ∑ i : ι, (P.toOuterMeasure (E i)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ ⋃ i : ι, E i
  · rw [ite_eq_left ha]
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ha
    have hsingle :
        (if a ∈ E i₀ then (P a).toReal else 0) ≤ ∑ i : ι, if a ∈ E i then (P a).toReal else 0 :=
      Finset.single_le_sum (f := fun i => if a ∈ E i then (P a).toReal else 0)
        (fun i _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (Finset.mem_univ i₀)
    simpa [hi₀] using hsingle
  · rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Hybrid-argument dichotomy for uncovered blocks: let `Z` map a finite independent product
distribution to `k ≥ 2` bits such that no single input coordinate affects all `k` output bits.
Then either `Z` is non-constant with probability at least `1 / (100 * k)`, or `Z` equals a fixed
constant bitstring `0^k` or `1^k` with probability at least `2 / 3`. -/
theorem uncovered_block_dichotomy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Finite (α j)] (q : ∀ j, PMF (α j))
    {k : ℕ} (hk : 2 ≤ k) (Z : (∀ j : ι, α j) → (Fin k → Bool))
    (huncov : ∀ c : ι, ∃ a : Fin k, ∀ (x : ∀ j, α j) (v : α c),
      Z (Function.update x c v) a = Z x a) :
    let μ := Cslib.Probability.PMF.pi q
    (1 : ℝ) / (100 * k) ≤
        (μ.toOuterMeasure {x | Z x ≠ (fun _ => false) ∧ Z x ≠ (fun _ => true)}).toReal ∨
      ∃ b : Bool, (2 : ℝ) / 3 ≤ (μ.toOuterMeasure {x | Z x = fun _ => b}).toReal := by
  classical
  let _ (j : ι) := Fintype.ofFinite (α j)
  set μ := Cslib.Probability.PMF.pi q
  set p0 := (μ.toOuterMeasure {x | Z x = fun _ => false}).toReal
  set p1 := (μ.toOuterMeasure {x | Z x = fun _ => true}).toReal
  set δ := (μ.toOuterMeasure {x | Z x ≠ (fun _ => false) ∧ Z x ≠ (fun _ => true)}).toReal
  choose jOf hjOf using huncov
  let swap (r : ℕ) (p : (∀ j, α j) × (∀ j, α j)) : (∀ j, α j) × (∀ j, α j) :=
    (fun c => if (jOf c).val < r then p.2 c else p.1 c,
     fun c => if (jOf c).val < r then p.1 c else p.2 c)
  have hswap_inv (r : ℕ) : Function.Involutive (swap r) := by
    rintro ⟨A, B⟩
    ext c <;> (dsimp only [swap]; split_ifs <;> rfl)
  let μ2 : PMF ((∀ j, α j) × (∀ j, α j)) := μ.bind fun A => μ.map (A, ·)
  have hμ2_swap (r : ℕ) : μ2.map (swap r) = μ2 := by
    ext ⟨A, B⟩
    have hperm : swap r = ⇑(hswap_inv r).toPerm := rfl
    rw [hperm, Cslib.Probability.PMF.map_equiv_apply]
    change μ2 (swap r (A, B)) = μ2 (A, B)
    simp only [μ2, Cslib.Probability.PMF.bind_map_prodMk_apply, μ,
      Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    dsimp only [swap]
    split_ifs
    · exact mul_comm _ _
    · rfl
  have hmarg (r : ℕ) : μ2.map (fun p => (swap r p).1) = μ := by
    have hcomp : (fun p => (swap r p).1) = Prod.fst ∘ swap r := rfl
    rw [hcomp, ← PMF.map_comp, hμ2_swap r]
    exact Cslib.Probability.PMF.map_fst_bind_pair μ fun _ => μ
  have hstep_agree (a : Fin k) (p : (∀ j, α j) × (∀ j, α j)) :
      Z (swap a.val p).1 a = Z (swap (a.val + 1) p).1 a := by
    have haux : ∀ (D : Finset ι) (x y : ∀ j, α j),
        (∀ c ∉ D, x c = y c) →
        (∀ c ∈ D, ∀ (z : ∀ j, α j) (v : α c), Z (Function.update z c v) a = Z z a) →
        Z x a = Z y a := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro x y hxy _
        have hfun : x = y := funext fun c => hxy c (Finset.notMem_empty c)
        rw [hfun]
      | @insert c₀ D hc₀ ih =>
        intro x y hxy hna
        have hc₀_na := hna c₀ (Finset.mem_insert_self c₀ D) x (y c₀)
        rw [← hc₀_na]
        refine ih (Function.update x c₀ (y c₀)) y ?_
          fun c hc => hna c (Finset.mem_insert_of_mem hc)
        intro c hc
        by_cases hcc : c = c₀
        · subst hcc; simp
        · rw [Function.update_of_ne hcc]
          exact hxy c (by simp [hcc, hc])
    refine haux (Finset.univ.filter fun c => (jOf c) = a) (swap a.val p).1 (swap (a.val + 1) p).1
      ?_ ?_
    · intro c hc
      have hne : jOf c ≠ a := fun heq => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq⟩)
      have hval_ne : (jOf c).val ≠ a.val := fun hv => hne (Fin.ext hv)
      dsimp only [swap]
      by_cases hlt : (jOf c).val < a.val
      · have hlt' : (jOf c).val < a.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (jOf c).val < a.val + 1 := by omega
        simp [hlt, hlt']
    · intro c hc z v
      have heq : jOf c = a := (Finset.mem_filter.mp hc).2
      rw [← heq]
      exact hjOf c z v
  let E_opp : Set ((∀ j, α j) × (∀ j, α j)) :=
    {p | (Z p.1 = (fun _ => false) ∧ Z p.2 = (fun _ => true)) ∨
         (Z p.1 = (fun _ => true) ∧ Z p.2 = (fun _ => false))}
  let E_mid (r : Fin (k + 1)) : Set ((∀ j, α j) × (∀ j, α j)) :=
    {p | Z (swap r.val p).1 ≠ (fun _ => false) ∧ Z (swap r.val p).1 ≠ (fun _ => true)}
  have hsub_union : E_opp ⊆ ⋃ r : Fin (k + 1), E_mid r := by
    intro p hp
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    have hall_const : ∀ r : Fin (k + 1), ∃ b : Bool, Z (swap r.val p).1 = fun _ => b := by
      intro r
      have hr := hnot r
      dsimp only [E_mid, Set.mem_ofPred_eq] at hr
      by_cases hf : Z (swap r.val p).1 = fun _ => false
      · exact ⟨false, hf⟩
      · exact ⟨true, by_contra fun ht => hr ⟨hf, ht⟩⟩
    have hconst_step (r : ℕ) (hr : r < k) :
        Z (swap r p).1 = Z (swap (r + 1) p).1 := by
      obtain ⟨b₁, hb₁⟩ := hall_const ⟨r, Nat.lt_succ_of_lt hr⟩
      obtain ⟨b₂, hb₂⟩ := hall_const ⟨r + 1, Nat.succ_lt_succ hr⟩
      have hag := hstep_agree ⟨r, hr⟩ p
      rw [hb₁, hb₂] at hag
      have hbeq : b₁ = b₂ := hag
      rw [hb₁, hb₂, hbeq]
    have hsame_end : ∀ r ≤ k, Z (swap 0 p).1 = Z (swap r p).1 := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih => exact (ih (Nat.le_of_succ_le hr)).trans (hconst_step r hr)
    have h0k := hsame_end k le_rfl
    have hswap0 : (swap 0 p).1 = p.1 := by funext c; simp [swap]
    have hswapk : (swap k p).1 = p.2 := by funext c; simp [swap, (jOf c).isLt]
    rw [hswap0, hswapk] at h0k
    have h0 : Fin k := ⟨0, by omega⟩
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfalse := congrFun (h1.symm.trans (h0k.trans h2)) h0
      exact Bool.false_ne_true hfalse
    · have htrue := congrFun (h1.symm.trans (h0k.trans h2)) h0
      exact Bool.false_ne_true htrue.symm
  have hconst_ne : (fun _ : Fin k => false) ≠ (fun _ : Fin k => true) := fun h =>
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩)
  have hprob_opp : (μ2.toOuterMeasure E_opp).toReal = 2 * p0 * p1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hpt (A B : ∀ j, α j) :
        (if (A, B) ∈ E_opp then (μ2 (A, B)).toReal else 0) =
          (if Z A = fun _ => false then (μ A).toReal else 0) *
            (if Z B = fun _ => true then (μ B).toReal else 0) +
          (if Z A = fun _ => true then (μ A).toReal else 0) *
            (if Z B = fun _ => false then (μ B).toReal else 0) := by
      have hμ2_ab : (μ2 (A, B)).toReal = (μ A).toReal * (μ B).toReal := by
        rw [show μ2 (A, B) = μ A * μ B from
          Cslib.Probability.PMF.bind_map_prodMk_apply μ (fun _ => μ) (A, B), ENNReal.toReal_mul]
      rw [hμ2_ab]
      by_cases hA0 : Z A = fun _ => false
      · by_cases hB1 : Z B = fun _ => true
        · simp [E_opp, hA0, hB1, hconst_ne, hconst_ne.symm]
        · simp [E_opp, hA0, hB1, hconst_ne]
      · by_cases hA1 : Z A = fun _ => true
        · by_cases hB0 : Z B = fun _ => false
          · simp [E_opp, hA1, hB0, hconst_ne, hconst_ne.symm]
          · simp [E_opp, hA1, hB0, hconst_ne.symm]
        · simp [E_opp, hA0, hA1]
    trans ∑ A, ∑ B,
        ((if Z A = fun _ => false then (μ A).toReal else 0) *
          (if Z B = fun _ => true then (μ B).toReal else 0) +
        (if Z A = fun _ => true then (μ A).toReal else 0) *
          (if Z B = fun _ => false then (μ B).toReal else 0))
    · exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by convert hpt A B
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hp0_eq : ∑ A, (if Z A = fun _ => false then (μ A).toReal else 0) = p0 := by
      rw [show p0 = _ from Cslib.Probability.PMF.toOuterMeasure_apply_toReal μ _]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
    have hp1_eq : ∑ A, (if Z A = fun _ => true then (μ A).toReal else 0) = p1 := by
      rw [show p1 = _ from Cslib.Probability.PMF.toOuterMeasure_apply_toReal μ _]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
    rw [hp0_eq, hp1_eq]
    ring
  have hmid_eq (r : Fin (k + 1)) : (μ2.toOuterMeasure (E_mid r)).toReal = δ := by
    have hpre : E_mid r = (fun p => (swap r.val p).1) ⁻¹'
        {x | Z x ≠ (fun _ => false) ∧ Z x ≠ (fun _ => true)} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg r.val]
  have h2p0p1_le : 2 * p0 * p1 ≤ ((k : ℝ) + 1) * δ := by
    have hmono : (μ2.toOuterMeasure E_opp).toReal ≤
        (μ2.toOuterMeasure (⋃ r : Fin (k + 1), E_mid r)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_union)
    have hunion := toOuterMeasure_iUnion_toReal_le μ2 E_mid
    calc 2 * p0 * p1
        = (μ2.toOuterMeasure E_opp).toReal := hprob_opp.symm
      _ ≤ (μ2.toOuterMeasure (⋃ r : Fin (k + 1), E_mid r)).toReal := hmono
      _ ≤ ∑ r : Fin (k + 1), (μ2.toOuterMeasure (E_mid r)).toReal := hunion
      _ = ∑ _r : Fin (k + 1), δ := Finset.sum_congr rfl fun r _ => hmid_eq r
      _ = ((k : ℝ) + 1) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hpart : p0 + p1 + δ = 1 := by
    have hsum1 := Cslib.Probability.PMF.sum_toReal μ
    dsimp only [p0, p1, δ]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [← hsum1]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : Z x = fun _ => false
    · simp [h0, hconst_ne]
    · by_cases h1 : Z x = fun _ => true
      · simp [h1, hconst_ne.symm]
      · simp [h0, h1]
  by_contra hcontra
  dsimp only at hcontra
  push Not at hcontra
  obtain ⟨hδ_lt, hfixed_lt⟩ := hcontra
  have hp0_lt : p0 < 2 / 3 := hfixed_lt false
  have hp1_lt : p1 < 2 / 3 := hfixed_lt true
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ_le_200 : δ < 1 / 200 := by
    have h1 : (1 : ℝ) / (100 * k) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hδ_lt.trans_le h1
  have hp0_gt : (1 : ℝ) / 4 < p0 := by linarith
  have hp1_gt : (1 : ℝ) / 4 < p1 := by linarith
  have hlhs_gt : (1 : ℝ) / 8 < 2 * p0 * p1 := by nlinarith
  have hrhs_lt : ((k : ℝ) + 1) * δ < (3 : ℝ) / 200 := by
    have h1 : ((k : ℝ) + 1) * δ < ((k : ℝ) + 1) * (1 / (100 * k)) :=
      mul_lt_mul_of_pos_left hδ_lt (by positivity)
    have h2 : ((k : ℝ) + 1) * (1 / (100 * k)) ≤ 3 / 200 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h1.trans_le h2
  linarith

end CslibFrontier.Computability.CellProbe.Sampling
