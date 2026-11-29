module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Harper's Vertex Isoperimetric Theorem for the Binary Hypercube

This module proves Harper's vertex isoperimetric inequality for the `d`-dimensional binary
hypercube graph `hypercubeGraph d` on `Fin d → Bool` via codimension-1 simplicial-order
compressions:

* `hypercubeGraph`: the `d`-dimensional binary hypercube on `Fin d → Bool`, where two vertices are
  adjacent iff they differ in exactly one coordinate.
* `hammingWeight`, `card_hammingLayer`: Hamming weight and layer cardinalities `d.choose k`.
* `vertexBoundary`, `closedNeighborhood`: outer vertex boundary and closed neighborhood in finite
  simple graphs.
* `simplicialLt`, `simplicialRank`, `simplicialInit`: simplicial (weight-first
  reverse-lexicographic) order and initial segments on `Fin d → Bool`.
* `closedNeighborhood_simplicialInit_downward`: closed neighborhoods of initial segments remain
  initial segments in the simplicial order.
* `harper_closedNeighborhood_card_le`: for every subset `A : Finset (Fin d → Bool)`, the closed
  neighborhood of the initial segment `simplicialInit d A.card` has cardinality at most the
  cardinality of the closed neighborhood of `A`.
-/

open SimpleGraph

namespace CslibFrontier.Combinatorics

public section

/-- The `d`-dimensional binary hypercube graph on `Fin d → Bool`: two Boolean vectors are adjacent
iff they differ in exactly one coordinate. -/
@[expose] def hypercubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := ∃ i : Fin d, x i ≠ y i ∧ ∀ j : Fin d, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hne, hrest⟩ => ⟨i, hne.symm, fun j hj => (hrest j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ => hne rfl⟩

instance (d : ℕ) : DecidableRel (hypercubeGraph d).Adj := fun x y => by
  change Decidable (∃ i : Fin d, x i ≠ y i ∧ ∀ j : Fin d, j ≠ i → x j = y j)
  exact inferInstance

/-- Hamming weight `wt(x) = #{i : Fin d | x i = true}` of a Boolean vector `x : Fin d → Bool`. -/
def hammingWeight {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => x i = true).card

lemma hammingWeight_le {d : ℕ} (x : Fin d → Bool) : hammingWeight x ≤ d := by
  simpa [hammingWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) _

lemma hammingWeight_adj_diff {d : ℕ} {x y : Fin d → Bool} (h : (hypercubeGraph d).Adj x y) :
    hammingWeight x = hammingWeight y + 1 ∨ hammingWeight y = hammingWeight x + 1 := by
  obtain ⟨i, hne, hrest⟩ := h
  let sx := Finset.univ.filter fun j : Fin d => x j = true
  let sy := Finset.univ.filter fun j : Fin d => y j = true
  cases hx : x i <;> cases hy : y i
  · exact (hne (hx.trans hy.symm)).elim
  · right
    have hsy : sy = insert i sx := by
      ext j
      simp only [sy, sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hx, hy]
      · simp [hji, hrest j hji]
    have hnot : i ∉ sx := by simp [sx, hx]
    change sy.card = sx.card + 1
    rw [hsy, Finset.card_insert_of_notMem hnot]
  · left
    have hsx : sx = insert i sy := by
      ext j
      simp only [sx, sy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hx, hy]
      · simp [hji, hrest j hji]
    have hnot : i ∉ sy := by simp [sy, hy]
    change sx.card = sy.card + 1
    rw [hsx, Finset.card_insert_of_notMem hnot]
  · exact (hne (hx.trans hy.symm)).elim

/-- Cardinality of the `k`-th Hamming layer `{x : Fin d → Bool | hammingWeight x = k}` is
`d.choose k`. -/
theorem card_hammingLayer (d k : ℕ) :
    (Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = k).card = d.choose k := by
  let φ : (Fin d → Bool) → Finset (Fin d) :=
    fun x => Finset.univ.filter fun i : Fin d => x i = true
  have hbij : (Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = k).card =
      ((Finset.univ : Finset (Fin d)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      funext i
      have hmem := Finset.ext_iff.mp hEq i
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have : φ (fun i => decide (i ∈ s)) = s := by ext i; simp [φ]
        rw [hammingWeight]; change (φ _).card = k; rw [this, hs.2]
      · ext i; simp [φ]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]


/-- Outer vertex boundary `∂_G(A) = {v ∉ A | ∃ u ∈ A, G.Adj u v}` of a vertex set `A`. -/
def vertexBoundary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Aᶜ.filter fun v => ∃ u ∈ A, G.Adj u v

/-- Closed neighborhood `N_G[A] = A ∪ ∂_G(A)` of a vertex set `A`. -/
def closedNeighborhood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A ∪ vertexBoundary G A

lemma mem_closedNeighborhood_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (v : V) :
    v ∈ closedNeighborhood G A ↔ v ∈ A ∨ ∃ u ∈ A, G.Adj u v := by
  simp only [closedNeighborhood, vertexBoundary, Finset.mem_union, Finset.mem_filter,
    Finset.mem_compl]
  tauto

lemma card_closedNeighborhood_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    (closedNeighborhood G A).card = A.card + (vertexBoundary G A).card := by
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro v hv hbv
  exact Finset.mem_compl.mp (Finset.mem_filter.mp hbv).1 hv


lemma hammingWeight_def {d : ℕ} (x : Fin d → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin d => x i = true).card := by
  unfold hammingWeight; rfl

lemma vertexBoundary_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    vertexBoundary G A = Aᶜ.filter (fun v => ∃ u ∈ A, G.Adj u v) := by
  unfold vertexBoundary; rfl

lemma mem_vertexBoundary_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (v : V) :
    v ∈ vertexBoundary G A ↔ v ∉ A ∧ ∃ u ∈ A, G.Adj u v := by
  simp [vertexBoundary]


section HarperTheorem

/-- Weight-first reverse-lexicographic (**simplicial**) strict order on `Fin d → Bool`:
`x < y` iff `wt(x) < wt(y)`, OR `wt(x) = wt(y)` and at the **smallest** index `i` where
`x i ≠ y i`, `x i = true` and `y i = false`. -/
def simplicialLt {d : ℕ} (x y : Fin d → Bool) : Prop :=
  hammingWeight x < hammingWeight y ∨
    (hammingWeight x = hammingWeight y ∧
      ∃ i : Fin d, x i = true ∧ y i = false ∧ ∀ j : Fin d, j < i → x j = y j)

instance decidableSimplicialLt {d : ℕ} : DecidableRel (@simplicialLt d) := fun x y =>
  inferInstanceAs (Decidable (hammingWeight x < hammingWeight y ∨
    (hammingWeight x = hammingWeight y ∧
      ∃ i : Fin d, x i = true ∧ y i = false ∧ ∀ j : Fin d, j < i → x j = y j)))

lemma simplicialLt_irrefl {d : ℕ} (x : Fin d → Bool) : ¬ simplicialLt x x := by
  rintro (h | ⟨_, i, hx, hy, _⟩)
  · exact Nat.lt_irrefl _ h
  · rw [hx] at hy; exact Bool.noConfusion hy

lemma simplicialLt_trans {d : ℕ} {x y z : Fin d → Bool}
    (hxy : simplicialLt x y) (hyz : simplicialLt y z) : simplicialLt x z := by
  rcases hxy with h1 | ⟨hw1, i, hxi, hyi, hpre1⟩
  · rcases hyz with h2 | ⟨hw2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (hw2 ▸ h1)
  · rcases hyz with h2 | ⟨hw2, j, hyj, hzj, hpre2⟩
    · exact Or.inl (hw1 ▸ h2)
    · right
      refine ⟨hw1.trans hw2, ?_⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine ⟨i, hxi, ?_, fun k hk => (hpre1 k hk).trans (hpre2 k (lt_trans hk hij))⟩
        rw [← hpre2 i hij, hyi]
      · rw [hyi] at hyj; exact Bool.noConfusion hyj
      · refine ⟨j, ?_, hzj, fun k hk => (hpre1 k (lt_trans hk hji)).trans (hpre2 k hk)⟩
        rw [hpre1 j hji, hyj]

lemma simplicialLt_trichotomy {d : ℕ} (x y : Fin d → Bool) :
    simplicialLt x y ∨ x = y ∨ simplicialLt y x := by
  rcases lt_trichotomy (hammingWeight x) (hammingWeight y) with h | hw | h
  · exact Or.inl (Or.inl h)
  · by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · have hex : ∃ n : ℕ, ∃ hlt : n < d, x ⟨n, hlt⟩ ≠ y ⟨n, hlt⟩ := by
        by_contra hall
        push Not at hall
        apply hxy; funext i; exact hall i.val i.isLt
      let n0 := Nat.find hex
      obtain ⟨hn0, hne⟩ := Nat.find_spec hex
      let i : Fin d := ⟨n0, hn0⟩
      have hpre : ∀ j : Fin d, j < i → x j = y j := by
        intro j hj
        by_contra hjne
        exact Nat.find_min hex hj ⟨j.isLt, hjne⟩
      cases hxi : x i <;> cases hyi : y i
      · exact (hne (hxi.trans hyi.symm)).elim
      · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, i, hyi, hxi, fun j hj => (hpre j hj).symm⟩))
      · exact Or.inl (Or.inr ⟨hw, i, hxi, hyi, hpre⟩)
      · exact (hne (hxi.trans hyi.symm)).elim
  · exact Or.inr (Or.inr (Or.inl h))

/-- Simplicial rank of `x ∈ Q_d`: number of vertices strictly preceding `x` in `simplicialLt`. -/
def simplicialRank {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin d → Bool => simplicialLt z x).card

lemma simplicialRank_lt_iff {d : ℕ} {x y : Fin d → Bool} :
    simplicialRank x < simplicialRank y ↔ simplicialLt x y := by
  have hmono : ∀ a b : Fin d → Bool, simplicialLt a b → simplicialRank a < simplicialRank b := by
    intro a b hab
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        simplicialLt_trans (Finset.mem_filter.mp hz).2 hab⟩
    · have ha : a ∈ Finset.univ.filter fun z => simplicialLt z b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      exact simplicialLt_irrefl a (Finset.mem_filter.mp (hsub ha)).2
  constructor
  · intro hlt
    rcases simplicialLt_trichotomy x y with h | rfl | h
    · exact h
    · exact (Nat.lt_irrefl _ hlt).elim
    · exact (Nat.lt_asymm hlt (hmono y x h)).elim
  · exact hmono x y

lemma simplicialRank_injective {d : ℕ} : Function.Injective (@simplicialRank d) := by
  intro x y hEq
  rcases simplicialLt_trichotomy x y with h | h | h
  · exact (Nat.ne_of_lt (simplicialRank_lt_iff.mpr h) hEq).elim
  · exact h
  · exact (Nat.ne_of_gt (simplicialRank_lt_iff.mpr h) hEq).elim

lemma simplicialRank_lt {d : ℕ} (x : Fin d → Bool) : simplicialRank x < 2 ^ d := by
  have hnot : x ∉ Finset.univ.filter fun z : Fin d → Bool => simplicialLt z x := by
    simp [simplicialLt_irrefl]
  have hlt : (Finset.univ.filter fun z : Fin d → Bool => simplicialLt z x).card <
      (Finset.univ : Finset (Fin d → Bool)).card :=
    Finset.card_lt_card ⟨Finset.subset_univ _, fun h => hnot (h (Finset.mem_univ x))⟩
  simpa [simplicialRank, Fintype.card_fun, Fintype.card_fin] using hlt

/-- Initial segment of `Q_d` of cardinality `m` (for `m ≤ 2^d`) in simplicial order. -/
def simplicialInit (d m : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x : Fin d → Bool => simplicialRank x < m

lemma card_simplicialInit (d m : ℕ) (hm : m ≤ 2 ^ d) : (simplicialInit d m).card = m := by
  -- `simplicialRank` is a bijection `(Fin d → Bool) → Fin (2^d)`!
  have himg : Finset.univ.image (@simplicialRank d) = Finset.range (2 ^ d) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (simplicialRank_lt x)
    · rw [Finset.card_range, Finset.card_image_of_injective _ simplicialRank_injective,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hbij : (simplicialInit d m).image (@simplicialRank d) = Finset.range m := by
    ext k
    simp only [Finset.mem_image, simplicialInit, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hk
      have hk2 : k ∈ Finset.range (2 ^ d) := Finset.mem_range.mpr (lt_of_lt_of_le hk hm)
      rw [← himg] at hk2
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hk2
      exact ⟨x, hx.symm ▸ hk, hx⟩
  rw [← Finset.card_image_of_injective (simplicialInit d m) simplicialRank_injective, hbij,
    Finset.card_range]

lemma mem_simplicialInit_downward {d m : ℕ} {x y : Fin d → Bool}
    (hy : y ∈ simplicialInit d m) (hxy : simplicialLt x y) : x ∈ simplicialInit d m := by
  simp only [simplicialInit, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact lt_trans (simplicialRank_lt_iff.mpr hxy) hy

/-- A set `A ⊆ Q_d` is an initial segment of simplicial order iff it is downward-closed under
`simplicialLt`. -/
lemma eq_simplicialInit_of_downward {d : ℕ} (A : Finset (Fin d → Bool))
    (hdown : ∀ x y, y ∈ A → simplicialLt x y → x ∈ A) :
    A = simplicialInit d A.card := by
  have hcard : A.card ≤ 2 ^ d := by
    have := Finset.card_le_univ A
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
    (by rw [card_simplicialInit d A.card hcard])
  simp only [simplicialInit, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : Finset.univ.filter (fun z => simplicialLt z x) ⊂ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => hdown z x hx (Finset.mem_filter.mp hz).2, fun hEq => ?_⟩
    have hx' : x ∈ Finset.univ.filter (fun z => simplicialLt z x) := hEq ▸ hx
    exact simplicialLt_irrefl x (Finset.mem_filter.mp hx').2
  exact Finset.card_lt_card hsub

/-- **Key shadow property of simplicial order**: the closed neighborhood `N[I]` of any initial
segment `I = simplicialInit d m` is ALSO an initial segment of simplicial order! -/
theorem closedNeighborhood_simplicialInit_downward (d m : ℕ) :
    ∀ x y : Fin d → Bool, y ∈ closedNeighborhood (hypercubeGraph d) (simplicialInit d m) →
      simplicialLt x y → x ∈ closedNeighborhood (hypercubeGraph d) (simplicialInit d m) := by
  intro x y hy hxy
  rw [mem_closedNeighborhood_iff] at hy ⊢
  rcases hy with hyI | ⟨u, huI, huy⟩
  · exact Or.inl (mem_simplicialInit_downward hyI hxy)
  · -- If `wt(x) < wt(y)`, either `wt(x) = 0` (`x ≤_S u` so `x ∈ I`), or `wt(x) ≥ 1` and we can
    -- flip a `1` of `x` to get `v` with `wt(v) = wt(x) - 1 < wt(y) - 1 ≤ wt(u)`, so `v <_S u`!
    rcases lt_or_eq_of_le (show hammingWeight x ≤ hammingWeight y by
      rcases hxy with h | ⟨h, _⟩ <;> omega) with hlt | hweq
    · by_cases hx0 : hammingWeight x = 0
      · left
        have hxle : x = u ∨ simplicialLt x u := by
          rcases simplicialLt_trichotomy x u with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · -- `u <_S x` with `wt(x) = 0` impossible!
            rcases h with hlt' | ⟨hw', i, hui, hxi, _⟩
            · omega
            · have : x i = false := by
                by_contra hnot
                have hxt : x i = true := by cases h' : x i <;> simp_all
                have hpos : 0 < hammingWeight x :=
                  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩⟩
                omega
              have hne : u ≠ x := fun hEq => by rw [hEq, hxi] at hui; exact Bool.noConfusion hui
              have hu0 : hammingWeight u = 0 := hw' ▸ hx0
              have hpos : 0 < hammingWeight u :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩⟩
              omega
        rcases hxle with rfl | h
        · exact huI
        · exact mem_simplicialInit_downward huI h
      · -- `wt(x) ≥ 1`: flip the LAST `1` of `x` to `0` to get `v` adjacent to `x`!
        -- Wait: if `wt(u) ≥ wt(x)`, then `wt(v) = wt(x) - 1 < wt(u)`, so `v <_S u`!
        -- What if `wt(u) = wt(y) - 1 = wt(x)`? Then `wt(v) = wt(x) - 1 < wt(u)` STILL holds!
        have hpos : 0 < hammingWeight x := by omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        have hxk : x k = true := (Finset.mem_filter.mp hk).2
        let v : Fin d → Bool := Function.update x k false
        have hvx : (hypercubeGraph d).Adj v x := by
          refine ⟨k, by simp [v, hxk], fun j hj => by simp [v, hj]⟩
        have hwt_v : hammingWeight v + 1 = hammingWeight x := by
          have hs : (Finset.univ.filter fun j : Fin d => x j = true) =
              insert k (Finset.univ.filter fun j : Fin d => v j = true) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, v]
            by_cases hjk : j = k
            · subst hjk; simp [hxk]
            · simp [hjk]
          have hnot : k ∉ (Finset.univ.filter fun j : Fin d => v j = true) := by simp [v]
          simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
        have hwt_uy := hammingWeight_adj_diff huy
        have hvlt : hammingWeight v < hammingWeight u := by omega
        exact Or.inr ⟨v, mem_simplicialInit_downward huI (Or.inl hvlt), hvx⟩
    · -- Now `wt(x) = wt(y)` and `x <_S y`!
      -- Let `j0` be the unique coordinate where `u` and `y` differ.
      -- If `wt(u) ≥ wt(y)`, then `wt(x) = wt(y) ≤ wt(u)`:
      --   if `wt(u) > wt(y)` then `x <_S u` so `x ∈ I`!
      --   wait: `wt(u)` differs from `wt(y)` by `±1`, so EITHER `wt(u) = wt(y) + 1` (hence `x <_S
      -- u`,
      --   so `x ∈ I`!) OR `wt(u) = wt(y) - 1` (`y j0 = true`, `u j0 = false`).
      rcases hammingWeight_adj_diff huy with h1 | h2
      · -- `wt(u) = wt(y) + 1 > wt(x)`, so `x <_S u`, hence `x ∈ I`!
        exact Or.inl (mem_simplicialInit_downward huI (Or.inl (by omega)))
      · -- `wt(y) = wt(u) + 1`, so `y` is obtained from `u` by flipping `j0` from `false` to `true`!
        obtain ⟨j0, hj0_ne, hj0_rest⟩ := huy
        have hyj0 : y j0 = true ∧ u j0 = false := by
          cases hu0 : u j0 <;> cases hy0 : y j0
          · exact (hj0_ne (hu0.trans hy0.symm)).elim
          · exact ⟨rfl, rfl⟩
          · -- Would imply `wt(u) = wt(y) + 1`, contradiction!
            have hs : (Finset.univ.filter fun j : Fin d => u j = true) =
                insert j0 (Finset.univ.filter fun j : Fin d => y j = true) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hj : j = j0
              · subst hj; simp [hu0, hy0]
              · simp [hj, hj0_rest j hj]
            have hnot : j0 ∉ (Finset.univ.filter fun j : Fin d => y j = true) := by simp [hy0]
            have : hammingWeight u = hammingWeight y + 1 := by
              simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
            omega
          · exact (hj0_ne (hu0.trans hy0.symm)).elim
        -- Let `i0` be the smallest index where `x` and `y` differ (`x i0 = true, y i0 = false`).
        rcases hxy with hlt' | ⟨_, i0, hxi0, hyi0, hpre⟩
        · omega
        -- Compare `i0` and `j0`! Notice `i0 ≠ j0` since `y i0 = false` and `y j0 = true`.
        -- Case A: `j0 < i0`. Then `x j0 = y j0 = true`! Flip `j0` in `x` to `false` to get `v`!
        --   Then `wt(v) = wt(u)` and `v` agrees with `u` on `< i0` (since both are `false` at `j0`
        --   and agree with `y` elsewhere `< i0`), while `v i0 = x i0 = true` and `u i0 = y i0 =
        -- false`!
        --   So `v <_S u`, hence `v ∈ I` and `v ~ x`!
        -- Case B: `i0 < j0`. Flip `i0` in `x` to `false` to get `v`? Wait: `v` has `v i0 = false =
        -- u i0`
        --   Wait: `x` has `wt(x) = wt(y) ≥ 1`, and we want SOME `k` with `x k = true` such that
        --   `v = update x k false ≤_S u`!
        --   CHECK THIS! Take `k` to be the **LARGEST** index with `x k = true`!!
        --   Wait: if `i0 < j0`: since `y i0 = false` and `x i0 = true` and `x, y` agree on `< i0`
        -- and
        --   have the SAME weight, there MUST exist some `k > i0` with `x k = false` and `y k =
        -- true`,
        --   Wait — we want `x k = true`! If `k > i0` has `x k = true`, then `v = update x k false`
        --   STILL has `v i0 = true` and `u i0 = y i0 = false`, and agrees with `u` on `< i0`, so `v
        -- <_S u`!!
        --   What if NO `k > i0` has `x k = true`?!
        --   Then EVERY `1` of `x` is at `≤ i0`! Since `x` and `y` agree on `< i0`, `x` has the
        -- exact
        --   same `1`s as `y` on `< i0`, PLUS `x i0 = true` while `y i0 = false`, AND `x` has ZERO
        --   `1`s on `> i0`! Since `wt(x) = wt(y)`, `y` has EXACTLY ONE `1` on `> i0`, which MUST
        --   be `j0` (since `y j0 = true` and `j0 > i0`)!
        --   THEREFORE `u = update y j0 false` has the exact same `1`s as `y` on `< i0` and ZERO
        -- `1`s
        --   on `≥ i0` — WHICH IS LITERALLY `update x i0 false`!!
        --   So `u` ITSELF is adjacent to `x` (`v = u ∈ I`)!!
        -- WHOA!! CHECK THAT AGAIN!!
        -- Let `k` be ANY index with `x k = true`:
        by_cases hji : j0 < i0
        · -- Case A: `j0 < i0`, so `x j0 = y j0 = true`. Flip `j0` in `x` to `false`!
          have hxj0 : x j0 = true := (hpre j0 hji).trans hyj0.1
          let v : Fin d → Bool := Function.update x j0 false
          have hvx : (hypercubeGraph d).Adj v x :=
            ⟨j0, by simp [v, hxj0], fun j hj => by simp [v, hj]⟩
          have hwt_v : hammingWeight v = hammingWeight u := by
            have hs : (Finset.univ.filter fun j : Fin d => x j = true) =
                insert j0 (Finset.univ.filter fun j : Fin d => v j = true) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, v]
              by_cases hj : j = j0
              · subst hj; simp [hxj0]
              · simp [hj]
            have hnot : j0 ∉ (Finset.univ.filter fun j : Fin d => v j = true) := by simp [v]
            have : hammingWeight x = hammingWeight v + 1 := by
              simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
            omega
          have hvlt : simplicialLt v u := by
            right
            refine ⟨hwt_v, i0, ?_, ?_, fun j hj => ?_⟩
            · simp [v, ne_of_gt hji, hxi0]
            · rw [hj0_rest i0 (ne_of_gt hji), hyi0]
            · by_cases hjj : j = j0
              · subst hjj; simp [v, hyj0.2]
              · simp [v, hjj, hpre j hj, hj0_rest j hjj]
          exact Or.inr ⟨v, mem_simplicialInit_downward huI hvlt, hvx⟩
        · -- Case B: `i0 < j0` (since `i0 ≠ j0`).
          have hij : i0 < j0 := by
            have hne : i0 ≠ j0 := fun h => by rw [h, hyj0.1] at hyi0; exact Bool.noConfusion hyi0
            exact lt_of_le_of_ne (not_lt.mp hji) hne
          by_cases hexk : ∃ k : Fin d, i0 < k ∧ x k = true
          · obtain ⟨k, hik, hxk⟩ := hexk
            let v : Fin d → Bool := Function.update x k false
            have hvx : (hypercubeGraph d).Adj v x :=
              ⟨k, by simp [v, hxk], fun j hj => by simp [v, hj]⟩
            have hwt_v : hammingWeight v = hammingWeight u := by
              have hs : (Finset.univ.filter fun j : Fin d => x j = true) =
                  insert k (Finset.univ.filter fun j : Fin d => v j = true) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  v]
                by_cases hj : j = k
                · subst hj; simp [hxk]
                · simp [hj]
              have hnot : k ∉ (Finset.univ.filter fun j : Fin d => v j = true) := by simp [v]
              have : hammingWeight x = hammingWeight v + 1 := by
                simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
              omega
            have hvlt : simplicialLt v u := by
              right
              refine ⟨hwt_v, i0, ?_, ?_, fun j hj => ?_⟩
              · simp [v, ne_of_lt hik, hxi0]
              · rw [hj0_rest i0 (ne_of_lt hij), hyi0]
              · simp [v, ne_of_lt (lt_trans hj hik), hpre j hj,
                  hj0_rest j (ne_of_lt (lt_trans hj hij))]
            exact Or.inr ⟨v, mem_simplicialInit_downward huI hvlt, hvx⟩
          · -- No `k > i0` has `x k = true`! Then `u = Function.update x i0 false`, so `u ~ x`!
            push Not at hexk
            have hx_after : ∀ k : Fin d, i0 < k → x k = false := fun k hk => by
              cases h : x k
              · rfl
              · exact (hexk k hk h).elim
            -- `u` agrees with `x` on `< i0`, has `u i0 = false`, and `wt(u) = wt(x) - 1`,
            -- so `u` MUST be `false` on ALL `k > i0` too!
            let v : Fin d → Bool := Function.update x i0 false
            have hv_sub : (Finset.univ.filter fun j : Fin d => v j = true) ⊆
                (Finset.univ.filter fun j : Fin d => u j = true) := by
              intro j hj
              have hvj : v j = true := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases lt_trichotomy j i0 with hlt | rfl | hgt
              · have hxj : x j = true := by simpa [v, ne_of_lt hlt] using hvj
                rw [hj0_rest j (ne_of_lt (lt_trans hlt hij)), ← hpre j hlt, hxj]
              · simp [v] at hvj
              · have hxj : x j = false := hx_after j hgt
                simp [v, ne_of_gt hgt, hxj] at hvj
            have hwt_v : hammingWeight v = hammingWeight u := by
              have hs : (Finset.univ.filter fun j : Fin d => x j = true) =
                  insert i0 (Finset.univ.filter fun j : Fin d => v j = true) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  v]
                by_cases hj : j = i0
                · subst hj; simp [hxi0]
                · simp [hj]
              have hnot : i0 ∉ (Finset.univ.filter fun j : Fin d => v j = true) := by simp [v]
              have : hammingWeight x = hammingWeight v + 1 := by
                simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
              omega
            have hsets_eq : (Finset.univ.filter fun j : Fin d => v j = true) =
                (Finset.univ.filter fun j : Fin d => u j = true) :=
              Finset.eq_of_subset_of_card_le hv_sub (le_of_eq hwt_v.symm)
            have hvu : v = u := by
              funext j
              have hmem := Finset.ext_iff.mp hsets_eq j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              cases h1 : v j <;> cases h2 : u j <;> simp_all
            refine Or.inr ⟨u, huI, ?_⟩
            rw [← hvu]
            exact ⟨i0, by simp [v, hxi0], fun j hj => by simp [v, hj]⟩

lemma closedNeighborhood_simplicialInit_eq (d m : ℕ) :
    closedNeighborhood (hypercubeGraph d) (simplicialInit d m) =
      simplicialInit d (closedNeighborhood (hypercubeGraph d) (simplicialInit d m)).card :=
  eq_simplicialInit_of_downward _ (closedNeighborhood_simplicialInit_downward d m)

/-- Insert bit `b` at coordinate `i : Fin (d + 1)` into a vector `z : Fin d → Bool`. -/
def insertBit {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.insertNth i b z

/-- Delete coordinate `i : Fin (d + 1)` from a vector `x : Fin (d + 1) → Bool`. -/
def deleteBit {d : ℕ} (i : Fin (d + 1)) (x : Fin (d + 1) → Bool) : Fin d → Bool :=
  Fin.removeNth i x

lemma deleteBit_insertBit {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z : Fin d → Bool) :
    deleteBit i (insertBit i b z) = z := by
  unfold deleteBit insertBit
  exact Fin.removeNth_insertNth (α := fun _ => Bool) i b z

lemma insertBit_deleteBit {d : ℕ} (i : Fin (d + 1)) (x : Fin (d + 1) → Bool) :
    insertBit i (x i) (deleteBit i x) = x := by
  unfold insertBit deleteBit
  exact Fin.insertNth_self_removeNth (α := fun _ => Bool) i x

lemma insertBit_at {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z : Fin d → Bool) :
    insertBit i b z i = b := by
  unfold insertBit
  exact Fin.insertNth_apply_same (α := fun _ => Bool) i b z

lemma insertBit_injective {d : ℕ} (i : Fin (d + 1)) (b : Bool) :
    Function.Injective (insertBit i b) := by
  intro z₁ z₂ h
  have := congrArg (deleteBit i) h
  simpa [deleteBit_insertBit] using this

lemma hammingWeight_insertBit {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z : Fin d → Bool) :
    hammingWeight (insertBit i b z) = (if b = true then 1 else 0) + hammingWeight z := by
  have heq : (Finset.univ.filter fun j : Fin (d + 1) => insertBit i b z j = true) =
      (if b = true then {i} else ∅) ∪
      (Finset.univ.filter fun k : Fin d => z k = true).map
        ⟨i.succAbove, Fin.succAbove_right_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    by_cases hji : j = i
    · subst hji
      cases b <;> simp [insertBit_at, Fin.succAbove_ne]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      cases b <;> simp [insertBit, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  have hdisj : Disjoint (if b = true then ({i} : Finset (Fin (d + 1))) else ∅)
      ((Finset.univ.filter fun k : Fin d => z k = true).map
        ⟨i.succAbove, Fin.succAbove_right_injective⟩) := by
    cases b <;> simp [Fin.succAbove_ne]
  simp only [hammingWeight, heq, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  cases b <;> simp

/-- `insertBit i b` strictly preserves `simplicialLt`! -/
lemma simplicialLt_insertBit_iff {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z₁ z₂ : Fin d → Bool) :
    simplicialLt (insertBit i b z₁) (insertBit i b z₂) ↔ simplicialLt z₁ z₂ := by
  have hwt1 := hammingWeight_insertBit i b z₁
  have hwt2 := hammingWeight_insertBit i b z₂
  constructor
  · rintro (h | ⟨hw, j, hj1, hj2, hpre⟩)
    · exact Or.inl (by omega)
    · right
      have hne : j ≠ i := fun h => by
        subst h; rw [insertBit_at] at hj1 hj2; rw [hj1] at hj2; exact Bool.noConfusion hj2
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      refine ⟨by omega, k, ?_, ?_, fun m hm => ?_⟩
      · simpa [insertBit, Fin.insertNth_apply_succAbove] using hj1
      · simpa [insertBit, Fin.insertNth_apply_succAbove] using hj2
      · have hlt : i.succAbove m < i.succAbove k := Fin.succAbove_lt_succAbove_iff.mpr hm
        simpa [insertBit, Fin.insertNth_apply_succAbove] using hpre (i.succAbove m) hlt
  · rintro (h | ⟨hw, k, hk1, hk2, hpre⟩)
    · exact Or.inl (by omega)
    · right
      refine ⟨by omega, i.succAbove k, ?_, ?_, fun j hj => ?_⟩
      · simp [insertBit, Fin.insertNth_apply_succAbove, hk1]
      · simp [insertBit, Fin.insertNth_apply_succAbove, hk2]
      · by_cases hji : j = i
        · subst hji; simp [insertBit_at]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
          have hmk : m < k := Fin.succAbove_lt_succAbove_iff.mp hj
          simp [insertBit, Fin.insertNth_apply_succAbove, hpre m hmk]

/-- `insertBit i b` preserves adjacency in `Q_d` → `Q_{d+1}`. -/
lemma adj_insertBit_iff {d : ℕ} (i : Fin (d + 1)) (b : Bool) (z₁ z₂ : Fin d → Bool) :
    (hypercubeGraph (d + 1)).Adj (insertBit i b z₁) (insertBit i b z₂) ↔
      (hypercubeGraph d).Adj z₁ z₂ := by
  constructor
  · rintro ⟨j, hjne, hrest⟩
    have hji : j ≠ i := fun h => by subst h; simp [insertBit_at] at hjne
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    refine ⟨k, ?_, fun m hm => ?_⟩
    · simpa [insertBit, Fin.insertNth_apply_succAbove] using hjne
    · have h := hrest (i.succAbove m) (fun h => hm (Fin.succAbove_right_injective h))
      simpa [insertBit, Fin.insertNth_apply_succAbove] using h
  · rintro ⟨k, hkne, hrest⟩
    refine ⟨i.succAbove k, ?_, fun j hj => ?_⟩
    · simp [insertBit, Fin.insertNth_apply_succAbove, hkne]
    · by_cases hji : j = i
      · subst hji; simp [insertBit_at]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        have hmk : m ≠ k := fun h => hj (h ▸ rfl)
        simp [insertBit, Fin.insertNth_apply_succAbove, hrest m hmk]

/-- Codimension-1 section of `A ⊆ Q_{d+1}` at coordinate `i` and bit value `b`. -/
def sliceAt {d : ℕ} (i : Fin (d + 1)) (b : Bool) (A : Finset (Fin (d + 1) → Bool)) :
    Finset (Fin d → Bool) :=
  Finset.univ.filter fun z : Fin d → Bool => insertBit i b z ∈ A

lemma card_eq_sum_sliceAt {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    A.card = (sliceAt i false A).card + (sliceAt i true A).card := by
  let A0 := A.filter fun x => x i = false
  let A1 := A.filter fun x => x i = true
  have hu : A = A0 ∪ A1 := by
    ext x; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    cases x i <;> simp
  have hd : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro x h0 h1
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2
    simp_all
  have h0 : A0.card = (sliceAt i false A).card := by
    refine Finset.card_bij (fun x _ => deleteBit i x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← hxi, insertBit_deleteBit]
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [← insertBit_deleteBit i x₁, ← insertBit_deleteBit i x₂, h1, h2, hEq]
    · intro z hz
      refine ⟨insertBit i false z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,
        insertBit_at i false z⟩, deleteBit_insertBit i false z⟩
  have h1 : A1.card = (sliceAt i true A).card := by
    refine Finset.card_bij (fun x _ => deleteBit i x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← hxi, insertBit_deleteBit]
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [← insertBit_deleteBit i x₁, ← insertBit_deleteBit i x₂, h1, h2, hEq]
    · intro z hz
      refine ⟨insertBit i true z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,
        insertBit_at i true z⟩, deleteBit_insertBit i true z⟩
  rw [← h0, ← h1, hu, Finset.card_union_of_disjoint hd]

lemma sliceAt_closedNeighborhood {d : ℕ} (i : Fin (d + 1)) (b : Bool)
    (A : Finset (Fin (d + 1) → Bool)) :
    sliceAt i b (closedNeighborhood (hypercubeGraph (d + 1)) A) =
      closedNeighborhood (hypercubeGraph d) (sliceAt i b A) ∪ sliceAt i (!b) A := by
  ext z
  simp only [sliceAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    mem_closedNeighborhood_iff]
  constructor
  · rintro (hmem | ⟨u, huA, hadj⟩)
    · exact Or.inl (Or.inl hmem)
    · by_cases hui : u i = b
      · left; right
        refine ⟨deleteBit i u, ?_, ?_⟩
        · rwa [← hui, insertBit_deleteBit]
        · rw [← adj_insertBit_iff i b]
          have hu' : insertBit i b (deleteBit i u) = u := by rw [← hui, insertBit_deleteBit]
          rwa [hu']
      · right
        have hui' : u i = !b := by cases b <;> cases h : u i <;> simp_all
        obtain ⟨j, hjne, hrest⟩ := hadj
        have hji : j = i := by
          by_contra hne
          have := hrest i (Ne.symm hne)
          rw [insertBit_at] at this
          exact hui this
        subst j
        have hu_eq : u = insertBit i (!b) z := by
          funext m
          by_cases hmi : m = i
          · subst m; rw [insertBit_at]; exact hui'
          · rw [hrest m hmi]
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmi
            simp [insertBit, Fin.insertNth_apply_succAbove]
        rwa [← hu_eq]
  · rintro ((hmem | ⟨w, hwA, hadj⟩) | hflip)
    · exact Or.inl hmem
    · exact Or.inr ⟨insertBit i b w, hwA, (adj_insertBit_iff i b w z).mpr hadj⟩
    · refine Or.inr ⟨insertBit i (!b) z, hflip, i, ?_, fun j hj => ?_⟩
      · simp [insertBit_at]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [insertBit, Fin.insertNth_apply_succAbove]

/-- **Codimension-1 simplicial compression** `C_i(A)` along coordinate `i : Fin (d + 1)`. -/
def compressAt {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    Finset (Fin (d + 1) → Bool) :=
  (simplicialInit d (sliceAt i false A).card).image (insertBit i false) ∪
    (simplicialInit d (sliceAt i true A).card).image (insertBit i true)

lemma sliceAt_compressAt_false {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    sliceAt i false (compressAt i A) = simplicialInit d (sliceAt i false A).card := by
  ext z
  simp only [sliceAt, compressAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (⟨w, hw, hEq⟩ | ⟨w, _, hEq⟩)
    · rwa [← insertBit_injective i false hEq]
    · have := congrFun hEq i; simp [insertBit_at] at this
  · intro hz; exact Or.inl ⟨z, hz, rfl⟩

lemma sliceAt_compressAt_true {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    sliceAt i true (compressAt i A) = simplicialInit d (sliceAt i true A).card := by
  ext z
  simp only [sliceAt, compressAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (⟨w, _, hEq⟩ | ⟨w, hw, hEq⟩)
    · have := congrFun hEq i; simp [insertBit_at] at this
    · rwa [← insertBit_injective i true hEq]
  · intro hz; exact Or.inr ⟨z, hz, rfl⟩

lemma card_compressAt {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    (compressAt i A).card = A.card := by
  have hle0 : (sliceAt i false A).card ≤ 2 ^ d := by
    have := Finset.card_le_univ (sliceAt i false A)
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hle1 : (sliceAt i true A).card ≤ 2 ^ d := by
    have := Finset.card_le_univ (sliceAt i true A)
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  rw [card_eq_sum_sliceAt i (compressAt i A), sliceAt_compressAt_false, sliceAt_compressAt_true,
    card_simplicialInit d _ hle0, card_simplicialInit d _ hle1, ← card_eq_sum_sliceAt i A]

/-- Potential function `Φ(A) = ∑_{x ∈ A} simplicialRank x` strictly decreases whenever
`C_i(A) ≠ A`. -/
def simplicialPotential {d : ℕ} (A : Finset (Fin d → Bool)) : ℕ :=
  ∑ x ∈ A, simplicialRank x

private lemma sum_rank_simplicialInit_lt {d : ℕ} (i : Fin (d + 1)) (b : Bool)
    (B : Finset (Fin d → Bool)) (hnot : B ≠ simplicialInit d B.card) :
    ∑ z ∈ simplicialInit d B.card, simplicialRank (insertBit i b z) <
      ∑ z ∈ B, simplicialRank (insertBit i b z) := by
  let I := simplicialInit d B.card
  have hcard : B.card ≤ 2 ^ d := by
    have := Finset.card_le_univ B; simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hIcard : I.card = B.card := card_simplicialInit d B.card hcard
  have hdiff_card : (I \ B).card = (B \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I B
    have h2 := Finset.card_sdiff_add_card_inter B I
    rw [Finset.inter_comm] at h2
    omega
  have hne_diff : (I \ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hnot (Finset.eq_of_subset_of_card_le hempty (le_of_eq hIcard.symm)).symm
  have hstrict : ∀ a ∈ I \ B, ∀ c ∈ B \ I,
      simplicialRank (insertBit i b a) < simplicialRank (insertBit i b c) := by
    intro a ha c hc
    have haI : simplicialRank a < B.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    have hcI : ¬ simplicialRank c < B.card := fun h =>
      (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hac : simplicialLt a c := simplicialRank_lt_iff.mp (by omega)
    exact simplicialRank_lt_iff.mpr ((simplicialLt_insertBit_iff i b a c).mpr hac)
  let e : ↥(I \ B) ≃ ↥(B \ I) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe, Fintype.card_coe, hdiff_card])
  have hsum_lt : ∑ a ∈ I \ B, simplicialRank (insertBit i b a) <
      ∑ c ∈ B \ I, simplicialRank (insertBit i b c) := by
    have h1 : ∑ a ∈ I \ B, simplicialRank (insertBit i b a) =
        ∑ a : ↥(I \ B), simplicialRank (insertBit i b a.1) := (Finset.sum_coe_sort _ _).symm
    have h2 : ∑ c ∈ B \ I, simplicialRank (insertBit i b c) =
        ∑ a : ↥(I \ B), simplicialRank (insertBit i b (e a).1) := by
      rw [← Finset.sum_coe_sort (B \ I), ← Equiv.sum_comp e]
    rw [h1, h2]
    obtain ⟨a0, ha0⟩ := hne_diff
    exact Finset.sum_lt_sum (fun a _ => le_of_lt (hstrict a.1 a.2 (e a).1 (e a).2))
      ⟨⟨a0, ha0⟩, Finset.mem_univ _, hstrict a0 ha0 (e ⟨a0, ha0⟩).1 (e ⟨a0, ha0⟩).2⟩
  have hsplitI : ∑ z ∈ I, simplicialRank (insertBit i b z) =
      ∑ z ∈ I \ B, simplicialRank (insertBit i b z) +
      ∑ z ∈ I ∩ B, simplicialRank (insertBit i b z) := by
    have h := Finset.sum_sdiff (s₁ := I ∩ B) (s₂ := I) Finset.inter_subset_left
      (f := fun z => simplicialRank (insertBit i b z))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hsplitB : ∑ z ∈ B, simplicialRank (insertBit i b z) =
      ∑ z ∈ B \ I, simplicialRank (insertBit i b z) +
      ∑ z ∈ I ∩ B, simplicialRank (insertBit i b z) := by
    have h := Finset.sum_sdiff (s₁ := I ∩ B) (s₂ := B) Finset.inter_subset_right
      (f := fun z => simplicialRank (insertBit i b z))
    rw [Finset.sdiff_inter_self_right] at h
    exact h.symm
  change ∑ z ∈ I, simplicialRank (insertBit i b z) < ∑ z ∈ B, simplicialRank (insertBit i b z)
  omega

private lemma simplicialPotential_compressAt_lt {d : ℕ} (i : Fin (d + 1))
    (A : Finset (Fin (d + 1) → Bool)) (hne : compressAt i A ≠ A) :
    simplicialPotential (compressAt i A) < simplicialPotential A := by
  have hdecomp : ∀ S : Finset (Fin (d + 1) → Bool),
      simplicialPotential S =
        ∑ z ∈ sliceAt i false S, simplicialRank (insertBit i false z) +
        ∑ z ∈ sliceAt i true S, simplicialRank (insertBit i true z) := by
    intro S
    let S0 := S.filter fun x => x i = false
    let S1 := S.filter fun x => x i = true
    have hu : S = S0 ∪ S1 := by
      ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
    have hd : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; simp_all
    have hsum_b : ∀ b : Bool,
        ∑ x ∈ S.filter (fun x => x i = b), simplicialRank x =
          ∑ z ∈ sliceAt i b S, simplicialRank (insertBit i b z) := by
      intro b
      symm
      refine Finset.sum_bij (fun z _ => insertBit i b z) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, insertBit_at i b z⟩
      · intro z₁ _ z₂ _ hEq; exact insertBit_injective i b hEq
      · intro x hx
        obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp hx
        refine ⟨deleteBit i x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rwa [← hxi, insertBit_deleteBit]
        · rw [← hxi, insertBit_deleteBit]
    calc simplicialPotential S
        = ∑ x ∈ S0 ∪ S1, simplicialRank x := by rw [simplicialPotential, ← hu]
      _ = ∑ x ∈ S0, simplicialRank x + ∑ x ∈ S1, simplicialRank x := Finset.sum_union hd
      _ = _ := congrArg₂ (· + ·) (hsum_b false) (hsum_b true)
  rw [hdecomp (compressAt i A), hdecomp A, sliceAt_compressAt_false, sliceAt_compressAt_true]
  by_cases h0 : sliceAt i false A = simplicialInit d (sliceAt i false A).card
  · have h1 : sliceAt i true A ≠ simplicialInit d (sliceAt i true A).card := by
      intro h1; apply hne
      ext x
      have hx : x = insertBit i (x i) (deleteBit i x) := (insertBit_deleteBit i x).symm
      rw [hx]
      cases hb : x i
      · have hmem := Finset.ext_iff.mp h0 (deleteBit i x)
        have hc := Finset.ext_iff.mp (sliceAt_compressAt_false i A) (deleteBit i x)
        simp only [sliceAt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hc
        rw [hc, ← hmem]
      · have hmem := Finset.ext_iff.mp h1 (deleteBit i x)
        have hc := Finset.ext_iff.mp (sliceAt_compressAt_true i A) (deleteBit i x)
        simp only [sliceAt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hc
        rw [hc, ← hmem]
    have hlt1 := sum_rank_simplicialInit_lt i true (sliceAt i true A) h1
    rw [← h0]; omega
  · have hlt0 := sum_rank_simplicialInit_lt i false (sliceAt i false A) h0
    by_cases h1 : sliceAt i true A = simplicialInit d (sliceAt i true A).card
    · rw [← h1]; omega
    · have hlt1 := sum_rank_simplicialInit_lt i true (sliceAt i true A) h1
      omega

/-- **Harper's Vertex Isoperimetric Theorem for `Q_d`**: for every `d : ℕ` and every subset
`A : Finset (Fin d → Bool)`, the simplicial initial segment of size `A.card` minimizes the closed
neighborhood cardinality. -/
theorem harper_closedNeighborhood_card_le (d : ℕ) :
    ∀ A : Finset (Fin d → Bool),
      (closedNeighborhood (hypercubeGraph d) (simplicialInit d A.card)).card ≤
        (closedNeighborhood (hypercubeGraph d) A).card := by
  induction d with
  | zero =>
    intro A
    have hEq : A = simplicialInit 0 A.card := by
      refine eq_simplicialInit_of_downward A fun x y _ hxy => ?_
      have : x = y := Subsingleton.elim x y
      subst this; exact (simplicialLt_irrefl x hxy).elim
    rw [← hEq]
  | succ d ih =>
    have hcomp_le : ∀ (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)),
        (closedNeighborhood (hypercubeGraph (d + 1)) (compressAt i A)).card ≤
          (closedNeighborhood (hypercubeGraph (d + 1)) A).card := by
      intro i A
      rw [card_eq_sum_sliceAt i, card_eq_sum_sliceAt i,
        sliceAt_closedNeighborhood, sliceAt_closedNeighborhood,
        sliceAt_closedNeighborhood, sliceAt_closedNeighborhood]
      simp only [Bool.not_false, Bool.not_true, sliceAt_compressAt_false, sliceAt_compressAt_true]
      have hunion_init : ∀ (X Y : Finset (Fin d → Bool)),
          (closedNeighborhood (hypercubeGraph d) (simplicialInit d X.card) ∪
            simplicialInit d Y.card).card ≤
          (closedNeighborhood (hypercubeGraph d) X ∪ Y).card := by
        intro X Y
        have hYle : Y.card ≤ 2 ^ d := by
          have := Finset.card_le_univ Y; simpa [Fintype.card_fun, Fintype.card_fin] using this
        rw [closedNeighborhood_simplicialInit_eq]
        set a := (closedNeighborhood (hypercubeGraph d) (simplicialInit d X.card)).card
        set b := Y.card
        have hunion_eq : simplicialInit d a ∪ simplicialInit d b = simplicialInit d (max a b) := by
          ext z
          simp only [Finset.mem_union, simplicialInit, Finset.mem_filter, Finset.mem_univ, true_and,
            lt_max_iff]
        rw [hunion_eq]
        have hale : a ≤ 2 ^ d := by
          have := Finset.card_le_univ
            (closedNeighborhood (hypercubeGraph d) (simplicialInit d X.card))
          simpa [Fintype.card_fun, Fintype.card_fin] using this
        rw [card_simplicialInit d (max a b) (max_le hale hYle)]
        refine max_le ?_ ?_
        · exact (ih X).trans (Finset.card_le_card Finset.subset_union_left)
        · exact Finset.card_le_card Finset.subset_union_right
      exact add_le_add (hunion_init _ _) (hunion_init _ _)
    -- Step 2: By strong induction on `simplicialPotential A`, reduce to a compressed set
    -- (`∀ i, compressAt i A = A`)!
    intro A
    -- Inner strong induction on `p = simplicialPotential A`.
    suffices hstrong : ∀ p : ℕ, ∀ B : Finset (Fin (d + 1) → Bool),
        simplicialPotential B = p →
        (closedNeighborhood (hypercubeGraph (d + 1)) (simplicialInit (d + 1) B.card)).card ≤
          (closedNeighborhood (hypercubeGraph (d + 1)) B).card from
      hstrong (simplicialPotential A) A rfl
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ihp =>
      intro B hBp
      by_cases hcomp : ∀ i : Fin (d + 1), compressAt i B = B
      · -- `B` is compressed in ALL `d + 1` coordinates!
        by_cases hinit : B = simplicialInit (d + 1) B.card
        · rw [← hinit]
        · -- `B` is compressed but NOT an initial segment!
          -- By `eq_simplicialInit_of_downward`, there exist `x ∉ B, y ∈ B` with `x <_S y`.
          -- Even better: pick `x` to be the MINIMUM element of `Bᶜ` and `y` the MAXIMUM of `B`!
          have hBcard_le : B.card ≤ 2 ^ (d + 1) := by
            have := Finset.card_le_univ B; simpa [Fintype.card_fun, Fintype.card_fin] using this
          have hex_pair : ∃ x y, x ∉ B ∧ y ∈ B ∧ simplicialLt x y := by
            by_contra hno
            push Not at hno
            apply hinit
            refine eq_simplicialInit_of_downward B fun x y hy hxy => ?_
            by_contra hx; exact hno x y hx hy hxy
          have hBc_ne : Bᶜ.Nonempty := by
            obtain ⟨x, _, hx, _, _⟩ := hex_pair; exact ⟨x, Finset.mem_compl.mpr hx⟩
          have hB_ne : B.Nonempty := by
            obtain ⟨_, y, _, hy, _⟩ := hex_pair; exact ⟨y, hy⟩
          obtain ⟨x, hxBc, hx_min⟩ := Finset.exists_min_image Bᶜ simplicialRank hBc_ne
          obtain ⟨y, hyB, hy_max⟩ := Finset.exists_max_image B simplicialRank hB_ne
          have hxnot : x ∉ B := Finset.mem_compl.mp hxBc
          have hxy : simplicialLt x y := by
            obtain ⟨x0, y0, hx0, hy0, hlt0⟩ := hex_pair
            have h1 : simplicialRank x ≤ simplicialRank x0 := hx_min x0 (Finset.mem_compl.mpr hx0)
            have h2 : simplicialRank x0 < simplicialRank y0 := simplicialRank_lt_iff.mpr hlt0
            have h3 : simplicialRank y0 ≤ simplicialRank y := hy_max y0 hy0
            exact simplicialRank_lt_iff.mp (by omega)
          -- Key property of compressed `B`: if `a ∉ B, b ∈ B, a <_S b`, then `∀ i, a i ≠ b i`!
          have hcomp_diff : ∀ a b, a ∉ B → b ∈ B → simplicialLt a b →
            ∀ i : Fin (d + 1), a i ≠ b i := by
            intro a b ha hb hab i hEq
            have hslice : sliceAt i (a i) B = simplicialInit d (sliceAt i (a i) B).card := by
              have hci := hcomp i
              cases hbi : a i
              · conv_lhs => rw [← hci]
                rw [sliceAt_compressAt_false]
              · conv_lhs => rw [← hci]
                rw [sliceAt_compressAt_true]
            have hbd : deleteBit i b ∈ sliceAt i (a i) B := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hEq, insertBit_deleteBit]; exact hb
            have hlt_del : simplicialLt (deleteBit i a) (deleteBit i b) := by
              rw [← simplicialLt_insertBit_iff i (a i), insertBit_deleteBit, hEq,
                insertBit_deleteBit]
              exact hab
            rw [hslice] at hbd
            have had : deleteBit i a ∈ simplicialInit d (sliceAt i (a i) B).card :=
              mem_simplicialInit_downward hbd hlt_del
            rw [← hslice] at had
            have haB : a ∈ B := by
              have := (Finset.mem_filter.mp had).2
              rwa [insertBit_deleteBit] at this
            exact ha haB
          -- Therefore `y i = !x i` for all `i`!
          have hy_compl : ∀ i : Fin (d + 1), y i = !x i := fun i => by
            have h := hcomp_diff x y hxnot hyB hxy i
            cases hx : x i <;> cases hy : y i <;> simp_all
          -- Moreover, NO element `z` can lie strictly between `x` and `y`!
          have hno_between : ∀ z : Fin (d + 1) → Bool, ¬ (simplicialLt x z ∧ simplicialLt z y) := by
            rintro z ⟨hxz, hzy⟩
            by_cases hzB : z ∈ B
            · -- `x ∉ B, z ∈ B, x <_S z` ⇒ `∀ i, z i = !x i = y i`, so `z = y`, contradiction!
              have hzy_eq : z = y := funext fun i => by
                have h := hcomp_diff x z hxnot hzB hxz i
                have hyi := hy_compl i
                cases hx : x i <;> cases hz : z i <;> simp_all
              subst hzy_eq; exact simplicialLt_irrefl z hzy
            · -- `z ∉ B, y ∈ B, z <_S y` ⇒ `∀ i, z i = !y i = x i`, so `z = x`, contradiction!
              have hzx_eq : z = x := funext fun i => by
                have h := hcomp_diff z y hzB hyB hzy i
                have hyi := hy_compl i
                cases hx : x i <;> cases hz : z i <;> simp_all
              subst hzx_eq; exact simplicialLt_irrefl z hxz
          -- Therefore `B = (I \ {x}) ∪ {y}` where `I = simplicialInit (d + 1) B.card`, and `x ∈ I`!
          let I := simplicialInit (d + 1) B.card
          have hx_rank : ∀ z : Fin (d + 1) → Bool, z ∈ B ↔ (simplicialLt z x ∨ z = y) := by
            intro z
            constructor
            · intro hz
              rcases simplicialLt_trichotomy z x with h | rfl | h
              · exact Or.inl h
              · exact (hxnot hz).elim
              · rcases simplicialLt_trichotomy z y with hzy | rfl | hyz
                · exact (hno_between z ⟨h, hzy⟩).elim
                · exact Or.inr rfl
                · have := hy_max z hz
                  have := simplicialRank_lt_iff.mpr hyz
                  omega
            · rintro (hzx | rfl)
              · by_contra hznot
                have := hx_min z (Finset.mem_compl.mpr hznot)
                have := simplicialRank_lt_iff.mpr hzx
                omega
              · exact hyB
          have hI_mem : ∀ z : Fin (d + 1) → Bool, z ∈ I ↔ (simplicialLt z x ∨ z = x) := by
            -- The set `J = {z | z <_S x ∨ z = x}` is downward closed and has card = `B.card`!
            let J := Finset.univ.filter fun z : Fin (d + 1) → Bool => simplicialLt z x ∨ z = x
            have hJeq : J = insert x (B.erase y) := by
              ext z
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_erase, hx_rank]
              constructor
              · rintro (h | rfl)
                · right; refine ⟨fun hEq => ?_, Or.inl h⟩
                  subst z; exact simplicialLt_irrefl y (simplicialLt_trans h hxy)
                · exact Or.inl rfl
              · rintro (rfl | ⟨hne, h | rfl⟩)
                · exact Or.inr rfl
                · exact Or.inl h
                · exact (hne rfl).elim
            have hJcard : J.card = B.card := by
              have hxnot' : x ∉ B.erase y := fun h => hxnot (Finset.mem_of_mem_erase h)
              rw [hJeq, Finset.card_insert_of_notMem hxnot', Finset.card_erase_add_one hyB]
            have hJdown : ∀ a b, b ∈ J → simplicialLt a b → a ∈ J := by
              intro a b hb hab
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              rcases hb with hbx | rfl
              · exact Or.inl (simplicialLt_trans hab hbx)
              · exact Or.inl hab
            have hJI : J = I := by
              rw [eq_simplicialInit_of_downward J hJdown, hJcard]
            intro z; rw [← hJI]; simp [J]
          -- Compute `wt(x) + wt(y) = d + 1`!
          have hwt_sum : hammingWeight x + hammingWeight y = d + 1 := by
            have hsy : (Finset.univ.filter fun j : Fin (d + 1) => y j = true) =
                (Finset.univ.filter fun j : Fin (d + 1) => x j = true)ᶜ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hy_compl j]
              cases x j <;> simp
            simp only [hammingWeight, hsy]
            have := Finset.card_add_card_compl (Finset.univ.filter fun j : Fin (d + 1) => x j =
              true)
            simpa [Fintype.card_fin] using this
          -- NOW PROVE `N[I] ⊆ N[B]`!! (Which immediately gives `|N[I]| ≤ |N[B]|`!)
          refine Finset.card_le_card fun w hw => ?_
          rw [mem_closedNeighborhood_iff] at hw ⊢
          -- Note `wt(x) ≤ wt(y) ≤ wt(x) + 1` (if `wt(y) ≥ wt(x) + 2`, flipping a `0` of `x` gives
          -- a vertex of weight `wt(x) + 1` strictly between `x` and `y`!).
          have hwt_le : hammingWeight x ≤ hammingWeight y := by
            rcases hxy with h | ⟨h, _⟩ <;> omega
          have hwt_diff : hammingWeight y ≤ hammingWeight x + 1 := by
            by_contra hbig
            -- Since `wt(x) < d + 1`, there is some `i` with `x i = false`; flip it to get `z` with
            -- `wt(z) = wt(x) + 1 < wt(y)`, contradicting `hno_between`!
            have hex0 : ∃ i : Fin (d + 1), x i = false := by
              by_contra hall; push Not at hall
              have hxt : ∀ i, x i = true := fun i => by cases h : x i <;> simp_all
              have : hammingWeight x = d + 1 := by
                simp [hammingWeight, hxt]
              omega
            obtain ⟨i, hxi⟩ := hex0
            let z : Fin (d + 1) → Bool := Function.update x i true
            have hwt_z : hammingWeight z = hammingWeight x + 1 := by
              have hs : (Finset.univ.filter fun j => z j = true) =
                  insert i (Finset.univ.filter fun j => x j = true) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  z]
                by_cases hj : j = i
                · subst hj; simp [hxi]
                · simp [hj]
              have hnot : i ∉ Finset.univ.filter fun j => x j = true := by simp [hxi]
              simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
            exact hno_between z ⟨Or.inl (by omega), Or.inl (by omega)⟩
          -- Now split on `w ∈ I` vs `∃ u ∈ I, u ~ w`!
          -- In fact, the ONLY element of `I \ B` is `x`!
          rcases hw with hwI | ⟨u, huI, huw⟩
          · -- `w ∈ I`: either `w ≠ x` (so `w ∈ B`), or `w = x`!
            by_cases hwx : w = x
            · subst w
              -- If `wt(x) = 0`, then `d + 1 = wt(y) ≤ 1`, so `d = 0`, `x ~ y ∈ B`!
              by_cases hx0 : hammingWeight x = 0
              · refine Or.inr ⟨y, hyB, ?_⟩
                have hd0 : d = 0 := by omega
                refine ⟨⟨0, by omega⟩, by simp [hy_compl], fun j hj => ?_⟩
                exact (hj (Fin.ext (by omega))).elim
              · -- `wt(x) ≥ 1`: flip any `1` of `x` to `0` to get `v ∈ B`.
                obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < hammingWeight x)
                have hxi : x i = true := (Finset.mem_filter.mp hi).2
                let v : Fin (d + 1) → Bool := Function.update x i false
                have hwt_v : hammingWeight v + 1 = hammingWeight x := by
                  have hs : (Finset.univ.filter fun j => x j = true) =
                      insert i (Finset.univ.filter fun j => v j = true) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, v]
                    by_cases hj : j = i
                    · subst hj; simp [hxi]
                    · simp [hj]
                  have hnot : i ∉ Finset.univ.filter fun j => v j = true := by simp [v]
                  simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
                exact Or.inr ⟨v, (hx_rank v).mpr (Or.inl (Or.inl (by omega))),
                  ⟨i, by simp [v, hxi], fun j hj => by simp [v, hj]⟩⟩
            · left
              rcases (hI_mem w).mp hwI with h | rfl
              · exact (hx_rank w).mpr (Or.inl h)
              · exact (hwx rfl).elim
          · -- `u ∈ I, u ~ w`: if `u ≠ x`, then `u ∈ B`, done!
            by_cases hux : u = x
            · subst u
              -- `w` is a neighbor of `x`!
              -- If `w = y`, then `w ∈ B`!
              by_cases hwy : w = y
              · exact Or.inl (hwy ▸ hyB)
              -- If `wt(w) < wt(x)`, then `w <_S x`, so `w ∈ B`!
              rcases hammingWeight_adj_diff huw with hdown | hup
              · exact Or.inl ((hx_rank w).mpr (Or.inl (Or.inl (by omega))))
              · -- `wt(w) = wt(x) + 1`, `w ≠ y`, `x ~ w`.
                -- Split on `wt(y) = wt(x) + 1` vs `wt(y) = wt(x)`!
                rcases lt_or_eq_of_le hwt_le with hodd | heven
                · -- Case 1: `wt(y) = wt(x) + 1` (`d + 1 = 2k + 1`, `wt(x) = k, wt(w) = k + 1`).
                  -- Since `w ≠ y` and `wt(w) = k + 1`:
                  --   If `k = 0`: `d = 0`, `w` has weight `1` in `Fin 1`, so `w = y`,
                  -- contradiction!
                  --   If `k ≥ 1`: `w` has `k + 1 ≥ 2` ones, so pick a `1` of `w` OTHER than the
                  --   coordinate `i` where `x` and `w` differ! Flipping it gives `v ≠ x` with
                  --   `wt(v) = k = wt(x)`! Wait: is `v <_S x`?!
                  --   YES! Because `x` is the LAST element of layer `k` (since `y` in layer `k+1`
                  --   is the immediate successor of `x`!), so EVERY `v ≠ x` in layer `k` has `v <_S
                  -- x`!
                  obtain ⟨i0, hi0_ne, hi0_rest⟩ := huw
                  have hkpos : 1 ≤ hammingWeight x := by
                    by_contra h0
                    have hx0 : hammingWeight x = 0 := by omega
                    have hd0 : d = 0 := by omega
                    apply hwy; funext j
                    have hj0 : j = i0 := Fin.ext (by omega)
                    subst j
                    have hyi := hy_compl i0
                    cases h1 : x i0 <;> cases h2 : w i0 <;> simp_all
                  have hw_ones : (Finset.univ.filter fun j => w j = true).card =
                      hammingWeight x + 1 := hup
                  have hex_j : ∃ j : Fin (d + 1), j ≠ i0 ∧ w j = true := by
                    have hlt : ({i0} : Finset (Fin (d + 1))).card <
                        (Finset.univ.filter fun j => w j = true).card := by
                      rw [Finset.card_singleton, hw_ones]; omega
                    obtain ⟨j, hjw, hjne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                    exact ⟨j, by simpa using hjne, (Finset.mem_filter.mp hjw).2⟩
                  obtain ⟨j, hji0, hwj⟩ := hex_j
                  let v : Fin (d + 1) → Bool := Function.update w j false
                  have hvw : (hypercubeGraph (d + 1)).Adj v w :=
                    ⟨j, by simp [v, hwj], fun m hm => by simp [v, hm]⟩
                  have hwt_v : hammingWeight v = hammingWeight x := by
                    have hs : (Finset.univ.filter fun m => w m = true) =
                        insert j (Finset.univ.filter fun m => v m = true) := by
                      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_insert, v]
                      by_cases hm : m = j
                      · subst hm; simp [hwj]
                      · simp [hm]
                    have hnot : j ∉ Finset.univ.filter fun m => v m = true := by simp [v]
                    have : hammingWeight w = hammingWeight v + 1 := by
                      simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
                    omega
                  have hvx_ne : v ≠ x := by
                    intro hEq
                    have := congrFun hEq i0
                    simp [v, hji0.symm] at this
                    exact hi0_ne this.symm
                  have hvlt : simplicialLt v x := by
                    rcases simplicialLt_trichotomy v x with h | h | h
                    · exact h
                    · exact (hvx_ne h).elim
                    · exact (hno_between v ⟨h, Or.inl (by omega)⟩).elim
                  exact Or.inr ⟨v, (hx_rank v).mpr (Or.inl hvlt), hvw⟩
                · -- Case 2: `wt(y) = wt(x)` (`d + 1 = 2k`, `k ≥ 1`, `x 0 = true, y 0 = false`).
                  have h0pos : 0 < d + 1 := Nat.succ_pos d
                  let z0 : Fin (d + 1) := ⟨0, h0pos⟩
                  have hx0t : x z0 = true := by
                    rcases hxy with h | ⟨_, i, hxi, hyi, hpre⟩
                    · omega
                    · by_cases hi0 : i = z0
                      · rwa [← hi0]
                      · have hlt : z0 < i := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hi0)
                        have hEq := hpre z0 hlt
                        have hne := hy_compl z0
                        cases hx : x z0 <;> simp_all
                  -- If `w z0 = false`, then `x` and `w` differ at `z0`, so `w` has `wt(w) = wt(x) -
                  -- 1`!
                  -- Impossible since `wt(w) = wt(x) + 1`! So `w z0 = true`!
                  obtain ⟨i0, hi0_ne, hi0_rest⟩ := huw
                  have hw0t : w z0 = true := by
                    by_cases h0 : z0 = i0
                    · subst h0; rw [hx0t] at hi0_ne
                      cases hw0 : w z0 <;> simp_all
                      -- Wait: if `x z0 = true` and `w z0 = false`, then `wt(w) + 1 = wt(x)`!
                      have hs : (Finset.univ.filter fun m => x m = true) =
                          insert z0 (Finset.univ.filter fun m => w m = true) := by
                        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_insert]
                        by_cases hm : m = z0
                        · subst hm; simp [hx0t, hw0]
                        · simp [hm, hi0_rest m hm]
                      have hnot : z0 ∉ Finset.univ.filter fun m => w m = true := by simp [hw0]
                      have : hammingWeight x = hammingWeight w + 1 := by
                        simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
                      omega
                    · rw [← hi0_rest z0 h0, hx0t]
                  -- If `wt(x) = 1`, then `d + 1 = 2`, `w` has weight `2` (all true), so `y ~ w`!
                  by_cases hk1 : hammingWeight x = 1
                  · refine Or.inr ⟨y, hyB, ?_⟩
                    have hd1 : d = 1 := by omega
                    have hy0f : y z0 = false := by rw [hy_compl z0, hx0t]; rfl
                    -- `w` has weight `2` in `Fin 2`, so `w = fun _ => true`; `y` has weight `1`
                    -- with
                    -- `y 0 = false`, so `y 1 = true`, hence `y` and `w` differ only at `z0`!
                    have hwall : ∀ m : Fin (d + 1), w m = true := by
                      have hcardw : (Finset.univ.filter fun m => w m = true).card =
                          (Finset.univ : Finset (Fin (d + 1))).card := by
                        rw [Finset.card_univ, Fintype.card_fin]
                        change hammingWeight w = d + 1
                        omega
                      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                        (le_of_eq hcardw.symm)
                      intro m
                      have := Finset.ext_iff.mp heq m
                      simpa using this
                    have hy_rest : ∀ m : Fin (d + 1), m ≠ z0 → y m = true := by
                      intro m hm
                      have hcardy : (Finset.univ.filter fun j => y j = true).card = 1 := by
                        change hammingWeight y = 1; omega
                      obtain ⟨j, hj⟩ :=
                        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j => y j =
                          true).card)
                      have hjy : y j = true := (Finset.mem_filter.mp hj).2
                      have hjne : j ≠ z0 :=
                        fun h => by rw [h, hy0f] at hjy; exact Bool.noConfusion hjy
                      have hjm : m = j := Fin.ext (by
                        have hm' : m.val ≠ 0 := fun h => hm (Fin.ext h)
                        have hj' : j.val ≠ 0 := fun h => hjne (Fin.ext h)
                        omega)
                      rwa [hjm]
                    refine ⟨z0, by rw [hy0f, hwall z0]; exact Bool.noConfusion, fun m hm => by
                      rw [hy_rest m hm, hwall m]⟩
                  · -- `k = wt(x) ≥ 2`: `w` has `k + 1 ≥ 3` ones, so pick `j ∉ {z0, i0}`
                    -- with `w j = true`; flipping `j` gives `v ∈ B` adjacent to `w`.
                    have hk2 : 2 ≤ hammingWeight x := by
                      have : 0 < hammingWeight x := by omega
                      omega
                    have hlt : ({z0, i0} : Finset (Fin (d + 1))).card <
                        (Finset.univ.filter fun m => w m = true).card := by
                      have h1 : ({z0, i0} : Finset (Fin (d + 1))).card ≤ 2 :=
                        Finset.card_le_two
                      have h2 : (Finset.univ.filter fun m => w m = true).card =
                          hammingWeight x + 1 := hup
                      omega
                    obtain ⟨j, hjw, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                    have hwj : w j = true := (Finset.mem_filter.mp hjw).2
                    have hjz0 : j ≠ z0 := fun h => hjnot (by simp [h])
                    have hji0 : j ≠ i0 := fun h => hjnot (by simp [h])
                    let v : Fin (d + 1) → Bool := Function.update w j false
                    have hvw : (hypercubeGraph (d + 1)).Adj v w :=
                      ⟨j, by simp [v, hwj], fun m hm => by simp [v, hm]⟩
                    have hwt_v : hammingWeight v = hammingWeight x := by
                      have hs : (Finset.univ.filter fun m => w m = true) =
                          insert j (Finset.univ.filter fun m => v m = true) := by
                        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_insert, v]
                        by_cases hm : m = j
                        · subst hm; simp [hwj]
                        · simp [hm]
                      have hnot : j ∉ Finset.univ.filter fun m => v m = true := by simp [v]
                      have : hammingWeight w = hammingWeight v + 1 := by
                        simp only [hammingWeight, hs, Finset.card_insert_of_notMem hnot]
                      omega
                    have hvx_ne : v ≠ x := by
                      intro hEq
                      have := congrFun hEq i0
                      simp [v, hji0.symm] at this
                      exact hi0_ne this.symm
                    have hvy_lt : simplicialLt v y := by
                      right
                      refine ⟨by omega, z0, ?_, ?_, fun m hm => (Nat.not_lt_zero m.val hm).elim⟩
                      · simp [v, hjz0.symm, hw0t]
                      · rw [hy_compl z0, hx0t]; rfl
                    have hvx_lt : simplicialLt v x := by
                      rcases simplicialLt_trichotomy v x with h | h | h
                      · exact h
                      · exact (hvx_ne h).elim
                      · exact (hno_between v ⟨h, hvy_lt⟩).elim
                    exact Or.inr ⟨v, (hx_rank v).mpr (Or.inl hvx_lt), hvw⟩
            · refine Or.inr ⟨u, ?_, huw⟩
              rcases (hI_mem u).mp huI with h | rfl
              · exact (hx_rank u).mpr (Or.inl h)
              · exact (hux rfl).elim
      · -- Some `i` has `compressAt i B ≠ B`: strictly lower potential!
        push Not at hcomp
        obtain ⟨i, hi⟩ := hcomp
        have hpot_lt : simplicialPotential (compressAt i B) < p :=
          hBp ▸ simplicialPotential_compressAt_lt i B hi
        have hih := ihp (simplicialPotential (compressAt i B)) hpot_lt (compressAt i B) rfl
        rw [card_compressAt i B] at hih
        exact hih.trans (hcomp_le i B)

end HarperTheorem

end

end CslibFrontier.Combinatorics
