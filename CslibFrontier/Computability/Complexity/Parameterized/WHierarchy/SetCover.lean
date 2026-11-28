module

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.SetCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Pairing

/-!
# `SetCover` is `W[1]`-hard

A polynomial-time fpt-reduction from parameterized `Clique` to parameterized `SetCover`
(`cliqueToSetCover`) preserving the parameter `k`. For a graph `G` and parameter `k` with
`0 < k ≤ G.vertices.length`, the ground universe contains a slot-selection element for each
slot `i < k` and a conflict element for every pair of slots `i < j < k` and every non-adjacent
pair of vertices `(u, v)`. Each candidate set `S_{i, w}` (for slot `i < k` and vertex `w`)
covers slot `i` together with all conflict elements avoided by placing `w` in slot `i`. A set
cover of size at most `k` therefore selects exactly one vertex per slot with no non-edge
conflicts, i.e. a `k`-clique in `G`.

Composing this reduction with `Clique_wHard` establishes that `SetCover` is `W[1]`-hard and
hence outside `FPT` whenever `W[1] ≠ FPT`.

## Main definitions

* `Cslib.Complexity.cliqueGround`: ground elements of the `Clique` to `SetCover` reduction.
* `Cslib.Complexity.cliqueSets`: candidate sets of the `Clique` to `SetCover` reduction.
* `Cslib.Complexity.cliqueToSetCover`: polynomial-time parameter-preserving reduction from
  `Clique` to `SetCover`.

## Main results

* `Cslib.Complexity.cliqueToSetCover_mem_SetCover_iff`: exact correctness of `cliqueToSetCover`.
* `Cslib.Complexity.computableInPolyTime_cliqueToSetCover`: polynomial-time computability of
  `cliqueToSetCover`.
* `Cslib.Complexity.fptReducible_Clique_SetCover`: `Clique` fpt-reduces to `SetCover`.
* `Cslib.Complexity.SetCover_wHard`: `SetCover` is `W[1]`-hard.
* `Cslib.Complexity.SetCover_notMem_FPT_of_W_one_ne_FPT`: `SetCover ∉ FPT` if `W[1] ≠ FPT`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Ground elements of the polynomial-time fpt-reduction from `Clique` to `SetCover`:
for `k = min G.vertices.length m`, includes a slot-selection tag `Nat.pair 0 i` for each `i < k`
and a non-edge conflict tag `Nat.pair 1 (Nat.pair (Nat.pair i j) (Nat.pair u v))` for every
`i < j < k` and non-adjacent pair `(u, v)` of declared vertices. -/
@[expose] def cliqueGround (G : Graph) (k : ℕ) : List ℕ :=
  let K := List.range (min G.vertices.length k)
  let V := G.vertices
  K.map (fun i => Nat.pair 0 i) ++
    K.flatMap fun i => K.flatMap fun j =>
      if decide (i < j) then
        V.flatMap fun u => V.flatMap fun v =>
          if !G.adjBool u v then
            [Nat.pair 1 (Nat.pair (Nat.pair i j) (Nat.pair u v))]
          else []
      else []

/-- Candidate sets of the `Clique` to `SetCover` reduction: for each slot `i < k` and declared
vertex `w ∈ G.vertices`, the set `S_{i, w}` covers `Nat.pair 0 i` and every non-edge conflict
`(i', j', u, v)` avoided by assigning `w` to slot `i`. -/
@[expose] def cliqueSets (G : Graph) (k : ℕ) : List (List ℕ) :=
  let K := List.range (min G.vertices.length k)
  let V := G.vertices
  K.flatMap fun i => V.map fun w =>
    Nat.pair 0 i ::
      K.flatMap fun i' => K.flatMap fun j' =>
        if decide (i' < j') then
          V.flatMap fun u => V.flatMap fun v =>
            if !G.adjBool u v &&
                ((decide (i = i') && decide (w ≠ u)) || (decide (i = j') && decide (w ≠ v))) then
              [Nat.pair 1 (Nat.pair (Nat.pair i' j') (Nat.pair u v))]
            else []
        else []

/-- Polynomial-time fpt-reduction from `Clique` to `SetCover`, preserving the parameter `k`. -/
@[expose] def cliqueToSetCover (x : CliqueInstance) : SetSystem × ℕ :=
  if decide (x.m = 0) then (⟨[], []⟩, 0)
  else if decide (x.graph.vertices.length < x.m) then (⟨[0], []⟩, 0)
  else (⟨cliqueGround x.graph x.m, cliqueSets x.graph x.m⟩, x.m)

private theorem cliqueToSetCover_param_le (x : CliqueInstance) :
    (cliqueToSetCover x).2 ≤ x.m := by
  unfold cliqueToSetCover
  split_ifs <;> omega

private theorem mem_cliqueGround_iff {G : Graph} {k : ℕ} (hk : k ≤ G.vertices.length) {e : ℕ} :
    e ∈ cliqueGround G k ↔
      (∃ i < k, e = Nat.pair 0 i) ∨
      (∃ i < k, ∃ j < k, i < j ∧ ∃ u ∈ G.vertices, ∃ v ∈ G.vertices,
        ¬G.toSimpleGraph.Adj u v ∧
          e = Nat.pair 1 (Nat.pair (Nat.pair i j) (Nat.pair u v))) := by
  simp only [cliqueGround, Nat.min_eq_right hk, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, decide_eq_true_eq,
    Bool.not_eq_true', Graph.adjBool_eq_false_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl⟩

private theorem mem_cliqueSets_iff {G : Graph} {k : ℕ} (hk : k ≤ G.vertices.length)
    {A : List ℕ} :
    A ∈ cliqueSets G k ↔
      ∃ i < k, ∃ w ∈ G.vertices, A =
        Nat.pair 0 i ::
          (List.range k).flatMap fun i' => (List.range k).flatMap fun j' =>
            if decide (i' < j') then
              G.vertices.flatMap fun u => G.vertices.flatMap fun v =>
                if !G.adjBool u v &&
                    ((decide (i = i') && decide (w ≠ u)) ||
                      (decide (i = j') && decide (w ≠ v))) then
                  [Nat.pair 1 (Nat.pair (Nat.pair i' j') (Nat.pair u v))]
                else []
            else [] := by
  simp only [cliqueSets, Nat.min_eq_right hk, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, w, hw, rfl⟩; exact ⟨i, hi, w, hw, rfl⟩
  · rintro ⟨i, hi, w, hw, rfl⟩; exact ⟨i, hi, w, hw, rfl⟩

private theorem pair_zero_ne_pair_one (a b : ℕ) : Nat.pair 0 a ≠ Nat.pair 1 b := by
  intro h
  have := congrArg (fun z => (Nat.unpair z).1) h
  simp at this

/-- Exact correctness of `cliqueToSetCover`: `x ∈ Clique ↔ cliqueToSetCover x ∈ SetCover`. -/
theorem cliqueToSetCover_mem_SetCover_iff (x : CliqueInstance) :
    cliqueToSetCover x ∈ SetCover ↔ x ∈ Clique := by
  unfold cliqueToSetCover
  rcases x with ⟨G, k⟩
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, decide_true, mem_SetCover_iff, mem_Clique_iff]
    constructor
    · intro _
      exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
        by simp [SimpleGraph.isNClique_iff]⟩
    · intro _
      exact ⟨∅, fun u hu => by simp at hu, by simp⟩
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : G.vertices.length < k
    · simp only [hlt, decide_true, ↓reduceIte, mem_SetCover_iff, mem_Clique_iff]
      constructor
      · rintro ⟨C, hC, _⟩
        obtain ⟨i, -, -⟩ := hC 0 (by simp)
        exact absurd i.isLt (by simp)
      · rintro ⟨S, hS, hcl⟩
        have hcard : S.card ≤ G.vertices.toFinset.card :=
          Finset.card_le_card fun v hv => List.mem_toFinset.2 (hS v hv)
        have hlen := G.vertices.toFinset_card_le
        have hSk : S.card = k := hcl.2
        omega
    · have hk_le : k ≤ G.vertices.length := not_lt.1 hlt
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, mem_SetCover_iff,
        mem_Clique_iff]
      let sys : SetSystem := ⟨cliqueGround G k, cliqueSets G k⟩
      let S_of (i w : ℕ) : List ℕ :=
        Nat.pair 0 i ::
          (List.range k).flatMap fun i' => (List.range k).flatMap fun j' =>
            if decide (i' < j') then
              G.vertices.flatMap fun u => G.vertices.flatMap fun v =>
                if !G.adjBool u v &&
                    ((decide (i = i') && decide (w ≠ u)) ||
                      (decide (i = j') && decide (w ≠ v))) then
                  [Nat.pair 1 (Nat.pair (Nat.pair i' j') (Nat.pair u v))]
                else []
            else []
      have hmem_S_of (i w e : ℕ) : e ∈ S_of i w ↔
          e = Nat.pair 0 i ∨
          ∃ i' < k, ∃ j' < k, i' < j' ∧ ∃ u ∈ G.vertices, ∃ v ∈ G.vertices,
            ¬G.toSimpleGraph.Adj u v ∧ ((i = i' ∧ w ≠ u) ∨ (i = j' ∧ w ≠ v)) ∧
            e = Nat.pair 1 (Nat.pair (Nat.pair i' j') (Nat.pair u v)) := by
        simp only [S_of, List.mem_cons, List.mem_flatMap, List.mem_range,
          List.mem_ite_nil_right, List.not_mem_nil, or_false, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Graph.adjBool_eq_false_iff, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨i', hi', j', hj', hij', u, hu, v, hv, ⟨hadj, hcond⟩, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i', hi', j', hj', hij', u, hu, v, hv, hadj, hcond, rfl⟩
        · rintro (rfl | ⟨i', hi', j', hj', hij', u, hu, v, hv, hadj, hcond, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i', hi', j', hj', hij', u, hu, v, hv, ⟨hadj, hcond⟩, rfl⟩
      constructor
      · rintro ⟨C, hC, hCcard⟩
        have hidx_decode : ∀ idx : Fin sys.sets.length,
            ∃ i < k, ∃ w ∈ G.vertices, sys.sets[idx] = S_of i w := fun idx =>
          (mem_cliqueSets_iff hk_le).1 (List.getElem_mem idx.2)
        choose slotOf hslot_lt vertOf hvert_mem hset_eq using hidx_decode
        have hslot_cov : ∀ i : Fin k, ∃ idx ∈ C, slotOf idx = i.1 := by
          intro i
          have hmem : Nat.pair 0 i.1 ∈ sys.ground :=
            (mem_cliqueGround_iff hk_le).2 (Or.inl ⟨i.1, i.2, rfl⟩)
          obtain ⟨idx, hidxC, hcov_i⟩ := hC (Nat.pair 0 i.1) hmem
          change Nat.pair 0 i.1 ∈ sys.sets[idx] at hcov_i
          rw [hset_eq idx, hmem_S_of] at hcov_i
          rcases hcov_i with heq | ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩
          · have : i.1 = slotOf idx := by
              have := congrArg (fun z => (Nat.unpair z).2) heq
              simpa using this
            exact ⟨idx, hidxC, this.symm⟩
          · exact absurd heq (pair_zero_ne_pair_one _ _)
        choose idxOf hidxOf_mem hidxOf_slot using hslot_cov
        have hidxOf_inj : Function.Injective idxOf := fun i j h => by
          apply Fin.ext
          rw [← hidxOf_slot i, ← hidxOf_slot j, h]
        have hC_img : Finset.univ.image idxOf = C :=
          Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.2 fun i _ => hidxOf_mem i)
            (by rw [Finset.card_image_of_injective _ hidxOf_inj, Finset.card_univ,
              Fintype.card_fin]; exact hCcard)
        let w : Fin k → ℕ := fun i => vertOf (idxOf i)
        have hw_adj : ∀ i j : Fin k, i < j → G.toSimpleGraph.Adj (w i) (w j) := by
          intro i j hij
          by_contra hnotadj
          let e := Nat.pair 1 (Nat.pair (Nat.pair i.1 j.1) (Nat.pair (w i) (w j)))
          have he_mem : e ∈ sys.ground :=
            (mem_cliqueGround_iff hk_le).2 (Or.inr ⟨i.1, i.2, j.1, j.2, hij, w i,
              hvert_mem _, w j, hvert_mem _, hnotadj, rfl⟩)
          obtain ⟨idx, hidxC, hcov_e⟩ := hC e he_mem
          rw [← hC_img, Finset.mem_image] at hidxC
          obtain ⟨r, -, rfl⟩ := hidxC
          change e ∈ sys.sets[idxOf r] at hcov_e
          rw [hset_eq (idxOf r), hmem_S_of] at hcov_e
          rcases hcov_e with heq | ⟨i', _, j', _, _, u, _, v, _, _, hcond, heq⟩
          · exact pair_zero_ne_pair_one _ _ heq.symm
          · have hunp1 := congrArg (fun z => (Nat.unpair z).2) heq
            simp only [e, Nat.unpair_pair] at hunp1
            have hunp2 := congrArg (fun z => (Nat.unpair z).1) hunp1
            have hunp3 := congrArg (fun z => (Nat.unpair z).2) hunp1
            simp only [Nat.unpair_pair] at hunp2 hunp3
            have hi' : i.1 = i' := by simpa using congrArg (fun z => (Nat.unpair z).1) hunp2
            have hj' : j.1 = j' := by simpa using congrArg (fun z => (Nat.unpair z).2) hunp2
            have hu' : w i = u := by simpa using congrArg (fun z => (Nat.unpair z).1) hunp3
            have hv' : w j = v := by simpa using congrArg (fun z => (Nat.unpair z).2) hunp3
            rw [hidxOf_slot r, ← hi', ← hj', ← hu', ← hv'] at hcond
            rcases hcond with ⟨hr_i, hne⟩ | ⟨hr_j, hne⟩
            · have : r = i := Fin.ext hr_i
              exact hne (by simp [w, this])
            · have : r = j := Fin.ext hr_j
              exact hne (by simp [w, this])
        have hw_inj : Function.Injective w := fun i j h => by
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact absurd h (hw_adj i j hij).ne
          · rfl
          · exact absurd h.symm (hw_adj j i hji).ne
        refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
        · intro v hv
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact hvert_mem _
        · intro a ha b hb hab
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hw_adj i j hij
          · exact absurd rfl hab
          · exact (hw_adj j i hji).symm
        · rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
      · rintro ⟨S, hS, hcl, hScard⟩
        let eFin : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
        let w (i : Fin k) : ℕ := (eFin i).1
        have hw_mem (i : Fin k) : w i ∈ G.vertices := hS _ (eFin i).2
        have hw_adj : ∀ i j : Fin k, i ≠ j → G.toSimpleGraph.Adj (w i) (w j) := fun i j hij =>
          hcl (eFin i).2 (eFin j).2 (fun h => hij (eFin.injective (Subtype.ext h)))
        have hex_idx : ∀ i : Fin k, ∃ idx : Fin sys.sets.length,
            sys.sets[idx] = S_of i.1 (w i) := fun i => by
          have hmem : S_of i.1 (w i) ∈ sys.sets :=
            (mem_cliqueSets_iff hk_le).2 ⟨i.1, i.2, w i, hw_mem i, rfl⟩
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
          exact ⟨⟨idx, hidx⟩, heq⟩
        choose idxOf hidxOf using hex_idx
        refine ⟨Finset.univ.image idxOf, ?_, Finset.card_image_le.trans (by simp)⟩
        intro e he
        rcases (mem_cliqueGround_iff hk_le).1 he with
          ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl⟩
        · refine ⟨idxOf ⟨i, hi⟩, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          change Nat.pair 0 i ∈ sys.sets[idxOf ⟨i, hi⟩]
          rw [hidxOf ⟨i, hi⟩, hmem_S_of]
          exact Or.inl rfl
        · have hne_uv : w ⟨i, hi⟩ ≠ u ∨ w ⟨j, hj⟩ ≠ v := by
            by_contra hboth
            push Not at hboth
            have h1 := hw_adj ⟨i, hi⟩ ⟨j, hj⟩ (by intro h; simp at h; omega)
            rw [hboth.1, hboth.2] at h1
            exact hadj h1
          rcases hne_uv with hwu | hwv
          · refine ⟨idxOf ⟨i, hi⟩, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩, ?_⟩
            change Nat.pair 1 (Nat.pair (Nat.pair i j) (Nat.pair u v)) ∈ sys.sets[idxOf ⟨i, hi⟩]
            rw [hidxOf ⟨i, hi⟩, hmem_S_of]
            exact Or.inr ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, Or.inl ⟨rfl, hwu⟩, rfl⟩
          · refine ⟨idxOf ⟨j, hj⟩, Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩, ?_⟩
            change Nat.pair 1 (Nat.pair (Nat.pair i j) (Nat.pair u v)) ∈ sys.sets[idxOf ⟨j, hj⟩]
            rw [hidxOf ⟨j, hj⟩, hmem_S_of]
            exact Or.inr ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, Or.inr ⟨rfl, hwv⟩, rfl⟩

private theorem computableInPolyTime_cliqueGround :
    ComputableInPolyTime (fun x : CliqueInstance => cliqueGround x.graph x.m)
      encCliqueInstance (encList encNat) := by
  have hk_unary : ComputableInPolyTime
      (fun x : CliqueInstance => min x.graph.vertices.length x.m)
      encCliqueInstance encUnary := by fun_prop
  unfold cliqueGround
  polytime

private theorem computableInPolyTime_cliqueSets :
    ComputableInPolyTime (fun x : CliqueInstance => cliqueSets x.graph x.m)
      encCliqueInstance encNatSetList := by
  have hk_unary : ComputableInPolyTime
      (fun x : CliqueInstance => min x.graph.vertices.length x.m)
      encCliqueInstance encUnary := by fun_prop
  unfold cliqueSets
  polytime

/-- `cliqueToSetCover` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToSetCover :
    ComputableInPolyTime cliqueToSetCover encCliqueInstance encSetCover := by
  have h1 := computableInPolyTime_cliqueGround
  have h2 := computableInPolyTime_cliqueSets
  have hsys : ComputableInPolyTime
      (fun x : CliqueInstance => SetSystem.mk (cliqueGround x.graph x.m) (cliqueSets x.graph x.m))
      encCliqueInstance encSetSystem :=
    computableInPolyTime_setSystemMk h1 h2
  unfold cliqueToSetCover
  polytime

/-- `Clique` fpt-reduces to `SetCover` via a polynomial-time reduction preserving the parameter. -/
theorem fptReducible_Clique_SetCover :
    FPTReducible encCliqueInstance encSetCover (·.m) Prod.snd Clique SetCover :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToSetCover
    (h := id) cliqueToSetCover_param_le (fun x => (cliqueToSetCover_mem_SetCover_iff x).symm)

/-- Parameterized `SetCover` is `W[1]`-hard. -/
theorem SetCover_wHard : WHard 1 encSetCover Prod.snd SetCover :=
  Clique_wHard.trans fptReducible_Clique_SetCover

/-- If `W[1] ≠ FPT`, then parameterized `SetCover` is not in `FPT`. -/
theorem SetCover_notMem_FPT_of_W_one_ne_FPT
    (hW : ¬(∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 1 enc κ = FPT enc κ)) :
    SetCover ∉ FPT encSetCover Prod.snd := by
  intro hFPT
  exact hW (W_one_eq_FPT_iff.2 (fptReducible_Clique_SetCover.mem_FPT hFPT))

end Cslib.Complexity
