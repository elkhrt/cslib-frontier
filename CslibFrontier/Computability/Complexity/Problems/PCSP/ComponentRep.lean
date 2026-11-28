module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Connected-Component Contraction and Layered Tuple Encodings

Auxiliary polynomial-time combinators and combinatorial encodings used in the reduction from Gap
Label Cover to finite-template PCSPs (`MinionHardness`):

- `componentRep` and `isPolyTime_componentRep`: iterated minimum-label propagation computing
  connected-component representatives on `{0, ..., K - 1}` in polynomial time.
- `tupleCode`, `prefixCode`, `suffixCode`: base-`N` encoding of `m`-tuples over `Fin N` with
  coordinate splitting.
- `LayerLabel`, `getBeta`, `getGamma`, `stepProj`: layered Label Cover alphabet and single-layer
  projection maps.
-/

public section

namespace CslibFrontier.Complexity.PCSP

open Turing.MultiTapeTM Finset

/-! ### Polynomial-Time Connected-Component Representative (`componentRep`) -/

/-- One relaxation pass updating the minimum label reachable from `v` across `eqEdges`. -/
def relaxVertex (eqEdges : List (ℕ × ℕ)) (rep : List ℕ) (v : ℕ) : ℕ :=
  eqEdges.foldl
    (fun acc p ↦
      if p.1 == v then min acc (rep.getD p.2 v)
      else if p.2 == v then min acc (rep.getD p.1 v)
      else acc)
    (rep.getD v v)

/-- Synchronous relaxation pass over all vertices `0, ..., K - 1`. -/
def relaxAll (K : ℕ) (eqEdges : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  (List.range K).map (relaxVertex eqEdges rep)

/-- Connected-component minimum representative table after `K` synchronous relaxation rounds. -/
def componentRep (K : ℕ) (eqEdges : List (ℕ × ℕ)) : List ℕ :=
  (relaxAll K eqEdges)^[K] (List.range K)

private lemma relaxVertex_foldl_le_init (eqEdges : List (ℕ × ℕ)) (rep : List ℕ) (v acc : ℕ) :
    eqEdges.foldl
      (fun a p ↦
        if p.1 == v then min a (rep.getD p.2 v)
        else if p.2 == v then min a (rep.getD p.1 v)
        else a)
      acc ≤ acc := by
  induction eqEdges generalizing acc with
  | nil => exact le_rfl
  | cons p es ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs <;> simp

private lemma relaxVertex_le_init (eqEdges : List (ℕ × ℕ)) (rep : List ℕ) (v : ℕ) :
    relaxVertex eqEdges rep v ≤ rep.getD v v :=
  relaxVertex_foldl_le_init eqEdges rep v (rep.getD v v)

private lemma relaxVertex_foldl_le_of_mem {eqEdges : List (ℕ × ℕ)} {rep : List ℕ} {v u acc : ℕ}
    (hmem : (v, u) ∈ eqEdges ∨ (u, v) ∈ eqEdges) :
    eqEdges.foldl
      (fun a p ↦
        if p.1 == v then min a (rep.getD p.2 v)
        else if p.2 == v then min a (rep.getD p.1 v)
        else a)
      acc ≤ rep.getD u v := by
  induction eqEdges generalizing acc with
  | nil => simp at hmem
  | cons p es ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with (rfl | hmem1) | (rfl | hmem2)
    · refine (relaxVertex_foldl_le_init es rep v _).trans ?_
      simp
    · exact ih (Or.inl hmem1)
    · refine (relaxVertex_foldl_le_init es rep v _).trans ?_
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (u == v) = false := beq_false_of_ne huv
        simp [hne]
    · exact ih (Or.inr hmem2)

private lemma relaxVertex_le_of_mem {eqEdges : List (ℕ × ℕ)} {rep : List ℕ} {v u : ℕ}
    (hmem : (v, u) ∈ eqEdges ∨ (u, v) ∈ eqEdges) :
    relaxVertex eqEdges rep v ≤ rep.getD u v :=
  relaxVertex_foldl_le_of_mem hmem

/-- Undirected adjacency within `{0, ..., K - 1}` induced by `eqEdges`. -/
private def EqAdj (K : ℕ) (eqEdges : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u < K ∧ v < K ∧ ((u, v) ∈ eqEdges ∨ (v, u) ∈ eqEdges)

private lemma eqAdj_symm {K : ℕ} {eqEdges : List (ℕ × ℕ)} {u v : ℕ}
    (h : EqAdj K eqEdges u v) : EqAdj K eqEdges v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Reachability in `EqAdj K eqEdges`. -/
private def EqReach (K : ℕ) (eqEdges : List (ℕ × ℕ)) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (EqAdj K eqEdges)

/-- Reachability in at most `t` steps of `EqAdj K eqEdges`. -/
private inductive EqReachN (K : ℕ) (eqEdges : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | refl {u : ℕ} (hu : u < K) (t : ℕ) : EqReachN K eqEdges t u u
  | step {t u v w : ℕ} (hadj : EqAdj K eqEdges u v) (h : EqReachN K eqEdges t v w) :
      EqReachN K eqEdges (t + 1) u w

private lemma eqReachN_mono {K : ℕ} {eqEdges : List (ℕ × ℕ)} {t₁ t₂ u w : ℕ}
    (h : EqReachN K eqEdges t₁ u w) (hle : t₁ ≤ t₂) : EqReachN K eqEdges t₂ u w := by
  induction h generalizing t₂ with
  | refl hu _ => exact EqReachN.refl hu t₂
  | step hadj _ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' => exact EqReachN.step hadj (ih (by omega))

/-- Every path in `EqReach` starting below `K` simplifies to a path of length at most `K`. -/
private lemma eqReachN_of_eqReach {K : ℕ} {eqEdges : List (ℕ × ℕ)} {u w : ℕ}
    (hu : u < K) (h : EqReach K eqEdges u w) : EqReachN K eqEdges K u w := by
  suffices hex : ∃ L : List ℕ, L.head? = some u ∧ L.getLast? = some w ∧
      (∀ x ∈ L, x < K) ∧ L.IsChain (EqAdj K eqEdges) by
    obtain ⟨n, hn⟩ : ∃ n, ∃ L : List ℕ, L.length = n ∧ L.head? = some u ∧ L.getLast? = some w ∧
        (∀ x ∈ L, x < K) ∧ L.IsChain (EqAdj K eqEdges) :=
      let ⟨L, h1, h2, h3, h4⟩ := hex; ⟨L.length, L, rfl, h1, h2, h3, h4⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨L, hlen, hhead, hlast, hlt, hchain⟩ := hn
      by_cases hnodup : L.Nodup
      · have hleK : L.length ≤ K := by
          classical
          have hsub : L.toFinset ⊆ Finset.range K := fun x hx ↦
            Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
          exact hcard
        suffices hstep : ∀ (M : List ℕ) (a b : ℕ), M.head? = some a → M.getLast? = some b →
            (∀ x ∈ M, x < K) → M.IsChain (EqAdj K eqEdges) →
            EqReachN K eqEdges (M.length - 1) a b by
          exact eqReachN_mono (hstep L u w hhead hlast hlt hchain) (by omega)
        intro M
        induction M with
        | nil => intro _ _ hh; simp at hh
        | cons x xs ihM =>
          intro a b hh hl hMlt hMc
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst b
            exact EqReachN.refl (hMlt x (by simp)) 0
          | cons y ys =>
            simp only [List.isChain_cons_cons] at hMc
            have hl' : (y :: ys).getLast? = some b := by simpa using hl
            have hrec := ihM y b rfl hl'
              (fun z hz ↦ hMlt z (List.mem_cons_of_mem x hz)) hMc.2
            simpa using EqReachN.step hMc.1 hrec
      · rw [List.nodup_iff_injective_getElem] at hnodup
        unfold Function.Injective at hnodup
        push Not at hnodup
        obtain ⟨i, j, hget, hne⟩ := hnodup
        wlog hij : i.1 < j.1 generalizing i j
        · exact this j i hget.symm (Ne.symm hne) (by omega)
        let L' := L.take i.1 ++ L.drop j.1
        have hlen' : L'.length < n := by
          simp only [L', List.length_append, List.length_take, List.length_drop]
          omega
        have hhead' : L'.head? = some u := by
          cases hi0 : i.1 with
          | zero =>
            have hL0 : L[0]'(by omega) = u := by
              cases L with
              | nil => simp at hhead
              | cons a as => simp at hhead; simpa using hhead
            have hLj : L[j.1] = u := hget.symm.trans (by simpa [hi0] using hL0)
            simp only [L', hi0, List.take_zero, List.nil_append]
            rw [List.head?_eq_getElem?]
            simp [hLj, j.2]
          | succ k =>
            have hne_take : (L.take i.1) ≠ [] := by
              intro h
              have hlen0 := congrArg List.length h
              rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.2), List.length_nil] at hlen0
              omega
            rw [List.head?_append_of_ne_nil _ hne_take]
            cases L with
            | nil => simp at hhead
            | cons a as =>
              simp only [hi0, List.take_succ_cons, List.head?_cons] at hhead ⊢
              exact hhead
        have hlast' : L'.getLast? = some w := by
          have hne_drop : L.drop j.1 ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop]
          rw [List.getLast?_eq_getElem?] at hlast ⊢
          have hlen_pos : 0 < L.length := by omega
          have hdrop_pos : 0 < (L.drop j.1).length := by simp
          rw [List.getElem?_eq_getElem (by omega)] at hlast
          rw [List.getElem?_eq_getElem (by omega)]
          simp only [List.getElem_drop, List.length_drop]
          have heq_idx : j.1 + (L.length - j.1 - 1) = L.length - 1 := by omega
          simpa [heq_idx] using hlast
        have hlt' : ∀ x ∈ L', x < K := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hlt x (List.mem_of_mem_take h1)
          · exact hlt x (List.mem_of_mem_drop h2)
        have hchain' : L'.IsChain (EqAdj K eqEdges) := by
          rw [List.isChain_iff_getElem] at hchain ⊢
          intro k hk
          simp only [L', List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (Nat.le_of_lt i.2)] at hk
          by_cases hk1 : k + 1 < i.1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_take, List.getElem_take]
            exact hchain k (by omega)
          · by_cases hk2 : k < i.1
            · have hki : k + 1 = i.1 := by omega
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_take, List.getElem_drop]
              have hlen_take : (L.take i.1).length = i.1 := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.2)]
              have hidx : j.1 + (k + 1 - (L.take i.1).length) = j.1 := by
                rw [hlen_take]; omega
              simp only [hidx]
              have hstep := hchain k (by omega)
              have : L[k + 1]'(by omega) = L[j.1] := by simpa [hki] using hget
              rwa [← this]
            · rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_drop, List.getElem_drop]
              have hlen_take : (L.take i.1).length = i.1 := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.2)]
              simp only [hlen_take]
              have hidx1 : j.1 + (k - i.1) + 1 = j.1 + (k + 1 - i.1) := by omega
              simpa [hidx1] using hchain (j.1 + (k - i.1)) (by omega)
        exact ih L'.length hlen' ⟨L', rfl, hhead', hlast', hlt', hchain'⟩
  · induction h with
    | refl => exact ⟨[u], rfl, rfl, by simpa using hu, List.isChain_singleton _⟩
    | @tail b c _ hstep ih =>
      obtain ⟨L, hhead, hlast, hlt, hchain⟩ := ih
      refine ⟨L ++ [c], ?_, by simp, ?_, ?_⟩
      · have hne : L ≠ [] := by intro h; subst h; simp at hhead
        rw [List.head?_append_of_ne_nil _ hne]; exact hhead
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hlt x h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hstep.2.1
      · rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton _, ?_⟩
        intro x hx y hy
        rw [hlast] at hx; simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact hstep

private lemma relaxVertex_foldl_spec {K : ℕ} {eqEdges : List (ℕ × ℕ)} {rep : List ℕ}
    (hlen : rep.length = K) (hrep : ∀ u < K, rep.getD u u < K ∧ EqReach K eqEdges u (rep.getD u u))
    {v acc : ℕ} (hv : v < K) (hacc : acc < K ∧ EqReach K eqEdges v acc)
    {es : List (ℕ × ℕ)} (hes : ∀ p ∈ es, p ∈ eqEdges) :
    let res := es.foldl
      (fun a p ↦
        if p.1 == v then min a (rep.getD p.2 v)
        else if p.2 == v then min a (rep.getD p.1 v)
        else a) acc
    res < K ∧ EqReach K eqEdges v res := by
  induction es generalizing acc with
  | nil => exact hacc
  | cons p es ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun q hq ↦ hes q (List.mem_cons_of_mem p hq))
    have hp : p ∈ eqEdges := hes p (List.mem_cons_self ..)
    split_ifs with h1 h2
    · have hp1 : p.1 = v := eq_of_beq h1
      have hcand : rep.getD p.2 v < K ∧ EqReach K eqEdges v (rep.getD p.2 v) := by
        by_cases hp2 : p.2 < K
        · have hget : rep.getD p.2 v = rep.getD p.2 p.2 := by
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          rw [hget]
          have hr := hrep p.2 hp2
          refine ⟨hr.1, Relation.ReflTransGen.head ⟨hv, hp2, Or.inl (hp1 ▸ hp)⟩ hr.2⟩
        · rw [List.getD_eq_default _ _ (by omega)]
          exact ⟨hv, Relation.ReflTransGen.refl⟩
      rcases le_total acc (rep.getD p.2 v) with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    · have hp2 : p.2 = v := eq_of_beq h2
      have hcand : rep.getD p.1 v < K ∧ EqReach K eqEdges v (rep.getD p.1 v) := by
        by_cases hp1 : p.1 < K
        · have hget : rep.getD p.1 v = rep.getD p.1 p.1 := by
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          rw [hget]
          have hr := hrep p.1 hp1
          refine ⟨hr.1, Relation.ReflTransGen.head ⟨hv, hp1, Or.inr (hp2 ▸ hp)⟩ hr.2⟩
        · rw [List.getD_eq_default _ _ (by omega)]
          exact ⟨hv, Relation.ReflTransGen.refl⟩
      rcases le_total acc (rep.getD p.1 v) with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    · exact hacc

private lemma iterate_relaxAll_spec (K : ℕ) (eqEdges : List (ℕ × ℕ)) (t : ℕ) :
    let rep := (relaxAll K eqEdges)^[t] (List.range K)
    rep.length = K ∧
    (∀ v < K, rep.getD v v < K ∧ EqReach K eqEdges v (rep.getD v v)) ∧
    (∀ v w, EqReachN K eqEdges t v w → rep.getD v v ≤ w) := by
  induction t with
  | zero =>
    refine ⟨List.length_range, ?_, ?_⟩
    · intro v hv
      simp only [Function.iterate_zero, id_eq]
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_range]
      exact ⟨hv, Relation.ReflTransGen.refl⟩
    · intro v w h
      cases h with
      | refl hv _ =>
        simp only [Function.iterate_zero, id_eq]
        rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_range]
  | succ t ih =>
    obtain ⟨hlen, hreach, hmin⟩ := ih
    set prev := (relaxAll K eqEdges)^[t] (List.range K)
    have hstep : (relaxAll K eqEdges)^[t + 1] (List.range K) = relaxAll K eqEdges prev :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    have hlen' : (relaxAll K eqEdges prev).length = K := by
      simp [relaxAll]
    refine ⟨hlen', ?_, ?_⟩
    · intro v hv
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [relaxAll, List.getElem_map, List.getElem_range]
      exact relaxVertex_foldl_spec hlen hreach hv (hreach v hv) (fun _ h ↦ h)
    · intro v w h
      cases h with
      | refl hv _ =>
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [relaxAll, List.getElem_map, List.getElem_range]
        exact (relaxVertex_le_init eqEdges prev v).trans (hmin v v (EqReachN.refl hv t))
      | @step _ _ u _ hadj hrest =>
        have hv : v < K := hadj.1
        have hu : u < K := hadj.2.1
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [relaxAll, List.getElem_map, List.getElem_range]
        have h1 := relaxVertex_le_of_mem (rep := prev) hadj.2.2
        have h2 : prev.getD u v = prev.getD u u := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact h1.trans (h2 ▸ hmin u w hrest)

/-- Length of `componentRep K eqEdges`. -/
theorem componentRep_length (K : ℕ) (eqEdges : List (ℕ × ℕ)) :
    (componentRep K eqEdges).length = K :=
  (iterate_relaxAll_spec K eqEdges K).1

private lemma componentRep_getD_spec (K : ℕ) (eqEdges : List (ℕ × ℕ)) {v : ℕ} (hv : v < K) :
    (componentRep K eqEdges).getD v 0 < K ∧
    EqReach K eqEdges v ((componentRep K eqEdges).getD v 0) ∧
    (∀ w, EqReach K eqEdges v w → (componentRep K eqEdges).getD v 0 ≤ w) := by
  have hspec := iterate_relaxAll_spec K eqEdges K
  have hget : (componentRep K eqEdges).getD v 0 = (componentRep K eqEdges).getD v v := by
    rw [List.getD_eq_getElem _ _ (by rw [componentRep_length]; exact hv),
      List.getD_eq_getElem _ _ (by rw [componentRep_length]; exact hv)]
  rw [hget]
  exact ⟨(hspec.2.1 v hv).1, (hspec.2.1 v hv).2,
    fun w hw ↦ hspec.2.2 v w (eqReachN_of_eqReach hv hw)⟩

/-- Endpoints of every equality edge below `K` receive the same `componentRep` representative. -/
theorem componentRep_eq_of_mem (K : ℕ) (eqEdges : List (ℕ × ℕ)) {a b : ℕ}
    (ha : a < K) (hb : b < K) (hmem : (a, b) ∈ eqEdges) :
    (componentRep K eqEdges).getD a 0 = (componentRep K eqEdges).getD b 0 := by
  have hsa := componentRep_getD_spec K eqEdges ha
  have hsb := componentRep_getD_spec K eqEdges hb
  have hadj : EqAdj K eqEdges a b := ⟨ha, hb, Or.inl hmem⟩
  apply le_antisymm
  · exact hsa.2.2 _ (Relation.ReflTransGen.head hadj hsb.2.1)
  · exact hsb.2.2 _ (Relation.ReflTransGen.head (eqAdj_symm hadj) hsa.2.1)

/-- Any function `h₀` constant on `eqEdges` below `K` is invariant under `componentRep`. -/
theorem map_componentRep_eq_of_respects {A : Type*} (K : ℕ) (eqEdges : List (ℕ × ℕ))
    (h₀ : ℕ → A) (hresp : ∀ p ∈ eqEdges, p.1 < K → p.2 < K → h₀ p.1 = h₀ p.2)
    {v : ℕ} (hv : v < K) :
    h₀ ((componentRep K eqEdges).getD v 0) = h₀ v := by
  have hreach := (componentRep_getD_spec K eqEdges hv).2.1
  symm
  generalize hu : (componentRep K eqEdges).getD v 0 = u at hreach ⊢
  clear hu
  induction hreach with
  | refl => rfl
  | @tail b c _ hadj ih =>
    rcases hadj.2.2 with h1 | h2
    · exact ih.trans (hresp (b, c) h1 hadj.1 hadj.2.1)
    · exact ih.trans (hresp (c, b) h2 hadj.2.1 hadj.1).symm

/-- Polynomial-time certificate for `relaxVertex`. -/
private theorem isPolyTime_relaxVertex :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ relaxVertex p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encUnary)
      encUnary := by
  let encE := encList (encPair encUnary encUnary)
  let encIn := encPair (encPair encE (encList encUnary)) encUnary
  let encP := encPair (encList encUnary) encUnary
  have hpar : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ (x.1.2, x.2))
      encIn encP :=
    ((ComputableInPolyTime.fst (encPair encE (encList encUnary)) encUnary).snd').prod
      (ComputableInPolyTime.snd _ _)
  have hlist : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.1.1)
      encIn encE :=
    (ComputableInPolyTime.fst (encPair encE (encList encUnary)) encUnary).fst'
  have hrep0 : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.1.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst (encPair encE (encList encUnary)) encUnary).snd'
  have hv0 : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.2)
      encIn encUnary := ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.1.2.getD x.2 x.2)
      encIn encUnary := by
    have h1 : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.1.2.getD x.2 0)
        encIn encUnary := ComputableInPolyTime.listGetDWithInput hrep0 hv0 0
    have hlen : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ x.1.2.length)
        encIn encUnary := (ComputableInPolyTime.length encUnary).comp hrep0
    have hlt := ComputableInPolyTime.unary_lt' hv0 hlen
    refine (hlt.ite h1 hv0).of_enc_eq fun x ↦ ?_
    by_cases hx : x.2 < x.1.2.length
    · simp only [hx, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hx]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
  let stepFn : (List ℕ × ℕ) → ℕ → ℕ × ℕ → ℕ := fun par acc p ↦
    if p.1 == par.2 then min acc (par.1.getD p.2 par.2)
    else if p.2 == par.2 then min acc (par.1.getD p.1 par.2)
    else acc
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encUnary := by
    let encQ := encPair (encPair encP encUnary) (encPair encUnary encUnary)
    have hrep : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.1)
        encQ (encList encUnary) :=
      ((ComputableInPolyTime.fst (encPair encP encUnary) (encPair encUnary encUnary)).fst').fst'
    have hv : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.2)
        encQ encUnary :=
      ((ComputableInPolyTime.fst (encPair encP encUnary) (encPair encUnary encUnary)).fst').snd'
    have hacc : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.2)
        encQ encUnary :=
      (ComputableInPolyTime.fst (encPair encP encUnary) (encPair encUnary encUnary)).snd'
    have hp1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.1)
        encQ encUnary :=
      (ComputableInPolyTime.snd (encPair encP encUnary) (encPair encUnary encUnary)).fst'
    have hp2 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd (encPair encP encUnary) (encPair encUnary encUnary)).snd'
    have hlen : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.1.length)
        encQ encUnary := (ComputableInPolyTime.length encUnary).comp hrep
    have hget2 : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.1.getD q.2.2 q.1.1.2) encQ encUnary := by
      have h0 := ComputableInPolyTime.listGetDWithInput hrep hp2 0
      refine ((ComputableInPolyTime.unary_lt' hp2 hlen).ite h0 hv).of_enc_eq fun q ↦ ?_
      by_cases hx : q.2.2 < q.1.1.1.length
      · simp only [hx, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
    have hget1 : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.1.getD q.2.1 q.1.1.2) encQ encUnary := by
      have h0 := ComputableInPolyTime.listGetDWithInput hrep hp1 0
      refine ((ComputableInPolyTime.unary_lt' hp1 hlen).ite h0 hv).of_enc_eq fun q ↦ ?_
      by_cases hx : q.2.1 < q.1.1.1.length
      · simp only [hx, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
    have hmin2 := ComputableInPolyTime.unary_min.comp (hacc.prod hget2)
    have hmin1 := ComputableInPolyTime.unary_min.comp (hacc.prod hget1)
    exact (ComputableInPolyTime.unary_beq hp1 hv).ite hmin2
      ((ComputableInPolyTime.unary_beq hp2 hv).ite hmin1 hacc)
  have hfold := ComputableInPolyTime.foldlWith_spec hpar hlist hinit hstep
    (fun x _ acc ↦ acc ≤ x.1.2.getD x.2 x.2)
    (fun _ ↦ le_rfl)
    (fun _ _ state _ _ hst ↦ by
      dsimp only [stepFn]
      split_ifs
      · exact min_le_of_left_le hst
      · exact min_le_of_left_le hst
      · exact hst)
    (size := fun x ↦ (encIn x).length) PolyBounded.self (fun x _ state _ hst ↦ by
      simp only [encUnary_apply, List.length_replicate]
      refine hst.trans ?_
      have hpair : (encIn x).length =
          2 * (encPair encE (encList encUnary) x.1).length + 1 + (encUnary x.2).length :=
        length_encPair x
      have hpair1 : (encPair encE (encList encUnary) x.1).length =
          2 * (encE x.1.1).length + 1 + (encList encUnary x.1.2).length :=
        length_encPair x.1
      by_cases hx : x.2 < x.1.2.length
      · rw [List.getD_eq_getElem _ _ hx]
        have hmem : x.1.2[x.2] ∈ x.1.2 := List.getElem_mem hx
        have hle_sum : (encUnary x.1.2[x.2]).length ≤
            (x.1.2.map fun a ↦ (encUnary a).length).sum :=
          List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hmem)
        have hle_list := hle_sum.trans (sum_length_le_length_encList (enc := encUnary) x.1.2)
        simp only [encUnary_apply, List.length_replicate] at hle_list
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
        simp only [encUnary_apply, List.length_replicate] at hpair
        omega)
  exact hfold.1

/-- Polynomial-time certificate for `relaxAll`. -/
private theorem isPolyTime_relaxAll :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ ↦ relaxAll p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
      (encList encUnary) := by
  let encE := encList (encPair encUnary encUnary)
  let encIn := encPair (encPair encUnary encE) (encList encUnary)
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ ↦ List.range p.1.1) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst (encPair encUnary encE) (encList encUnary)).fst')
  have harg : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ ↦ ((q.1.1.2, q.1.2), q.2))
      (encPair encIn encUnary) (encPair (encPair encE (encList encUnary)) encUnary) :=
    (((ComputableInPolyTime.fst encIn encUnary).fst'.snd').prod
      ((ComputableInPolyTime.fst encIn encUnary).snd')).prod
      (ComputableInPolyTime.snd encIn encUnary)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ ↦ relaxVertex q.1.1.2 q.1.2 q.2)
      (encPair encIn encUnary) encUnary :=
    isPolyTime_relaxVertex.comp harg
  exact ComputableInPolyTime.mapWithInput hrange hbody

/-- Polynomial-time certificate for `componentRep`. -/
theorem isPolyTime_componentRep {α : Type} {encIn : α ↪ List Bool}
    {K : α → ℕ} {eqEdges : α → List (ℕ × ℕ)}
    (hK : ComputableInPolyTime K encIn encUnary)
    (hE : ComputableInPolyTime eqEdges encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ componentRep (K x) (eqEdges x)) encIn (encList encUnary) := by
  have hinit : ComputableInPolyTime (fun x ↦ List.range (K x)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hK
  have hKpb := hK.polyBounded
  have hsize : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ K x * (2 * K x + 1)) :=
    hKpb.mul ((PolyBounded.const 2 |>.mul hKpb).add (.const 1))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun par rep ↦ relaxAll par.1 par.2 rep)
    (hK.prod hE) hK hinit isPolyTime_relaxAll
    (fun x _ rep ↦ rep.length = K x ∧ ∀ u ∈ rep, u < K x)
    (fun x ↦ ⟨List.length_range, fun u hu ↦ List.mem_range.mp hu⟩)
    (fun x _ rep _ ⟨hlen, hlt⟩ ↦ by
      refine ⟨by simp [relaxAll], fun u hu ↦ ?_⟩
      simp only [relaxAll, List.mem_map, List.mem_range] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      have hle := relaxVertex_le_init (eqEdges x) rep v
      rw [List.getD_eq_getElem _ _ (by omega)] at hle
      exact lt_of_le_of_lt hle (hlt _ (List.getElem_mem (by omega))))
    hsize
    (fun x _ rep _ ⟨hlen, hlt⟩ ↦ by
      have hlen_le := length_encList_le encUnary rep (b := K x) (fun a ha ↦ by
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt (hlt a ha))
      rwa [hlen] at hlen_le)
  exact hiter.1

/-! ### Base-`N` Encoding of Vertex Tuples -/

/-- Base-`N` encoding of an `m`-tuple of vertices in `Fin N`. -/
def tupleCode (N : ℕ) : ∀ {m : ℕ}, (Fin m → Fin N) → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).1 + N * tupleCode N (fun i ↦ x i.succ)

/-- Every `m`-tuple over `Fin N` encodes below `N ^ m`. -/
theorem tupleCode_lt {N m : ℕ} (x : Fin m → Fin N) :
    tupleCode N x < N ^ m := by
  induction m with
  | zero => simp [tupleCode]
  | succ m ih =>
    simp only [tupleCode, pow_succ']
    have h0 := (x 0).2
    have hrest := ih (fun i ↦ x i.succ)
    nlinarith

/-- Surjectivity of `tupleCode N` onto `{0, ..., N ^ m - 1}`. -/
theorem tupleCode_surj {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {code : ℕ} (hcode : code < N ^ m) :
    ∃ x : Fin m → Fin N, tupleCode N x = code := by
  induction m generalizing code with
  | zero => exact ⟨Fin.elim0, by simp [tupleCode] at hcode ⊢; omega⟩
  | succ m ih =>
    have hdiv : code / N < N ^ m := by
      rw [pow_succ'] at hcode
      exact Nat.div_lt_of_lt_mul hcode
    obtain ⟨x', hx'⟩ := ih hdiv
    refine ⟨Fin.cons ⟨code % N, Nat.mod_lt _ (by omega)⟩ x', ?_⟩
    simp only [tupleCode, Fin.cons_zero, Fin.cons_succ, hx']
    have hdm := Nat.div_add_mod code N
    omega

/-- Injectivity of `tupleCode N` on `Fin m → Fin N`. -/
theorem tupleCode_injective {N m : ℕ} {x₁ x₂ : Fin m → Fin N}
    (h : tupleCode N x₁ = tupleCode N x₂) : x₁ = x₂ := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [tupleCode] at h
    have h0₁ := (x₁ 0).2
    have h0₂ := (x₂ 0).2
    have h0 : (x₁ 0).1 = (x₂ 0).1 := by
      have hm := congrArg (· % N) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0₁, Nat.mod_eq_of_lt h0₂] at hm
      exact hm
    have htail : tupleCode N (fun i ↦ x₁ i.succ) = tupleCode N (fun i ↦ x₂ i.succ) := by
      have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) h0₁
      exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
    have ht := ih htail
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext h0
    | succ j => exact congrFun ht j

/-- Prefix base-`N` code of coordinates `< r`. -/
def prefixCode (N : ℕ) {m : ℕ} (r : Fin m) (x : Fin m → Fin N) : ℕ :=
  tupleCode N (fun i : Fin r.1 ↦ x ⟨i.1, lt_trans i.2 r.2⟩)

/-- Suffix base-`N` code of coordinates `> r`. -/
def suffixCode (N : ℕ) {m : ℕ} (r : Fin m) (x : Fin m → Fin N) : ℕ :=
  tupleCode N (fun i : Fin (m - 1 - r.1) ↦ x ⟨r.1 + 1 + i.1, by omega⟩)

/-- Bound on `prefixCode`. -/
theorem prefixCode_lt {N m : ℕ} (r : Fin m) (x : Fin m → Fin N) :
    prefixCode N r x < N ^ r.1 :=
  tupleCode_lt _

/-- Bound on `suffixCode`. -/
theorem suffixCode_lt {N m : ℕ} (r : Fin m) (x : Fin m → Fin N) :
    suffixCode N r x < N ^ (m - 1 - r.1) :=
  tupleCode_lt _

private lemma tupleCode_cast_eq {N k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : Fin k₁ → Fin N) (g : Fin k₂ → Fin N)
    (hfg : ∀ i : Fin k₁, f i = g ⟨i.1, hk ▸ i.2⟩) :
    tupleCode N f = tupleCode N g := by
  subst hk
  congr 1; funext i; exact hfg i

/-- Splitting a base-`N` tuple code around coordinate `r`. -/
theorem tupleCode_split (N : ℕ) {m : ℕ} (r : Fin m) (x : Fin m → Fin N) :
    tupleCode N x = prefixCode N r x + N ^ r.1 * ((x r).1 + N * suffixCode N r x) := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    cases r using Fin.cases with
    | zero =>
      simp only [tupleCode, prefixCode, suffixCode, Fin.val_zero, pow_zero, one_mul, zero_add]
      congr 2
      exact (tupleCode_cast_eq (by omega : m + 1 - 1 - 0 = m) _ (fun i ↦ x i.succ)
        (fun i ↦ congrArg x (Fin.ext (by simp; omega)))).symm
    | succ r' =>
      have hih := ih r' (fun i ↦ x i.succ)
      simp only [tupleCode, hih, Fin.val_succ, pow_succ']
      have hpre : prefixCode N r'.succ x = (x 0).1 + N * prefixCode N r' (fun i ↦ x i.succ) := by
        simp only [prefixCode, Fin.val_succ, tupleCode]
        rfl
      have hsuf : suffixCode N r'.succ x = suffixCode N r' (fun i ↦ x i.succ) := by
        simp only [suffixCode, Fin.val_succ]
        exact tupleCode_cast_eq (by omega : m + 1 - 1 - (r'.1 + 1) = m - 1 - r'.1) _ _
          (fun i ↦ congrArg x (Fin.ext (by simp; omega)))
      rw [hpre, hsuf]
      ring

/-- Congruence for `tupleCode`. -/
theorem tupleCode_eq_of_eq_on {N m : ℕ} {x y : Fin m → Fin N}
    (h : ∀ j, x j = y j) : tupleCode N x = tupleCode N y := by
  congr 1; funext j; exact h j

/-- `prefixCode` equals `tupleCode` of a matching `r`-tuple. -/
theorem prefixCode_eq_tupleCode {N m : ℕ} {r : Fin m} {x : Fin m → Fin N} {y : Fin r.1 → Fin N}
    (h : ∀ i : Fin r.1, x ⟨i.1, lt_trans i.2 r.2⟩ = y i) :
    prefixCode N r x = tupleCode N y :=
  tupleCode_eq_of_eq_on h

/-- `suffixCode` equals `tupleCode` of a matching `(m - 1 - r)`-tuple. -/
theorem suffixCode_eq_tupleCode {N m : ℕ} {r : Fin m} {x : Fin m → Fin N}
    {y : Fin (m - 1 - r.1) → Fin N}
    (h : ∀ i : Fin (m - 1 - r.1), x ⟨r.1 + 1 + i.1, by omega⟩ = y i) :
    suffixCode N r x = tupleCode N y :=
  tupleCode_eq_of_eq_on h

/-- `prefixCode` depends only on coordinates `< r`. -/
theorem prefixCode_eq_of_eq_lt {N m : ℕ} {r : Fin m} {x y : Fin m → Fin N}
    (h : ∀ j : Fin m, j.1 < r.1 → x j = y j) : prefixCode N r x = prefixCode N r y :=
  tupleCode_eq_of_eq_on fun i ↦ h ⟨i.1, lt_trans i.2 r.2⟩ i.2

/-- `suffixCode` depends only on coordinates `> r`. -/
theorem suffixCode_eq_of_eq_gt {N m : ℕ} {r : Fin m} {x y : Fin m → Fin N}
    (h : ∀ j : Fin m, r.1 < j.1 → x j = y j) : suffixCode N r x = suffixCode N r y :=
  tupleCode_eq_of_eq_on fun i ↦ h ⟨r.1 + 1 + i.1, by omega⟩ (by simp; omega)

/-! ### Layered Label Alphabets and Step Projections -/

/-- Label tuple at layer `r : Fin (m + 1)`: coordinates `< r` lie in `γ` and coordinates `≥ r` lie
in `β`. -/
abbrev LayerLabel (β γ : Type) (m : ℕ) (r : Fin (m + 1)) : Type :=
  ∀ j : Fin m, if j.1 < r.1 then γ else β

/-- Extract the `β`-label at coordinate `j ≥ r`. -/
@[expose]
def getBeta {β γ : Type} {m : ℕ} {r : Fin (m + 1)} (σ : LayerLabel β γ m r)
    (j : Fin m) (hj : r.1 ≤ j.1) : β :=
  have hnot : ¬ j.1 < r.1 := by omega
  cast (by simp [hnot]) (σ j)

/-- Extract the `γ`-label at coordinate `j < r`. -/
@[expose]
def getGamma {β γ : Type} {m : ℕ} {r : Fin (m + 1)} (σ : LayerLabel β γ m r)
    (j : Fin m) (hj : j.1 < r.1) : γ :=
  cast (by simp [hj]) (σ j)

/-- Projection map from layer `r` to layer `r + 1` induced by an edge constraint `π : β → γ`. -/
@[expose]
def stepProj {β γ : Type} {m : ℕ} (r : Fin m) (π : β → γ)
    (σ : LayerLabel β γ m r.castSucc) : LayerLabel β γ m r.succ :=
  fun j ↦
    if hlt : j.1 < r.1 then
      cast (by
        have h0 : j.1 < r.castSucc.1 := hlt
        have h1 : j.1 < r.succ.1 := by simp; omega
        simp only [h0, h1, ↓reduceIte]) (σ j)
    else if heq : j.1 = r.1 then
      cast (by
        have h1 : j.1 < r.succ.1 := by simp [heq]
        simp only [h1, ↓reduceIte]) (π (getBeta σ j (by simp; omega)))
    else
      cast (by
        have h0 : ¬ j.1 < r.castSucc.1 := by simp; omega
        have h1 : ¬ j.1 < r.succ.1 := by simp; omega
        simp only [h0, h1, ↓reduceIte]) (σ j)

/-- At coordinate `r`, `stepProj r π` applies `π` to the `β`-label. -/
theorem getGamma_stepProj_eq {β γ : Type} {m : ℕ} (r : Fin m) (π : β → γ)
    (σ : LayerLabel β γ m r.castSucc) :
    getGamma (stepProj r π σ) r (by simp) = π (getBeta σ r (by simp)) := by
  simp only [getGamma, stepProj, lt_irrefl, ↓reduceDIte, cast_cast, cast_eq]

/-- Below coordinate `r`, `stepProj r π` preserves `getGamma`. -/
theorem getGamma_stepProj_lt {β γ : Type} {m : ℕ} (r : Fin m) (π : β → γ)
    (σ : LayerLabel β γ m r.castSucc) (j : Fin m) (hj : j.1 < r.1) :
    getGamma (stepProj r π σ) j (by simp; omega) = getGamma σ j (by simp; omega) := by
  simp only [getGamma, stepProj, hj, ↓reduceDIte, cast_cast]

/-- Above coordinate `r`, `stepProj r π` preserves `getBeta`. -/
theorem getBeta_stepProj_gt {β γ : Type} {m : ℕ} (r : Fin m) (π : β → γ)
    (σ : LayerLabel β γ m r.castSucc) (j : Fin m) (hj : r.1 < j.1) :
    getBeta (stepProj r π σ) j (by simp; omega) = getBeta σ j (by simp; omega) := by
  have h1 : ¬ j.1 < r.1 := by omega
  have h2 : j.1 ≠ r.1 := by omega
  simp only [getBeta, stepProj, h1, h2, ↓reduceDIte, cast_cast]

/-- Construct a `LayerLabel` from its `γ`-coordinates (`< r`) and `β`-coordinates (`≥ r`). -/
@[expose]
def mkLayerLabel {β γ : Type} {m : ℕ} (r : Fin (m + 1)) (fγ : Fin m → γ) (fβ : Fin m → β) :
    LayerLabel β γ m r :=
  fun j ↦ if h : j.1 < r.1 then cast (by simp [h]) (fγ j) else cast (by simp [h]) (fβ j)

/-- Extracting a `γ`-coordinate from `mkLayerLabel`. -/
@[simp]
theorem getGamma_mkLayerLabel {β γ : Type} {m : ℕ} (r : Fin (m + 1)) (fγ : Fin m → γ)
    (fβ : Fin m → β) (j : Fin m) (hj : j.1 < r.1) :
    getGamma (mkLayerLabel r fγ fβ) j hj = fγ j := by
  simp [getGamma, mkLayerLabel, hj]

/-- Extracting a `β`-coordinate from `mkLayerLabel`. -/
@[simp]
theorem getBeta_mkLayerLabel {β γ : Type} {m : ℕ} (r : Fin (m + 1)) (fγ : Fin m → γ)
    (fβ : Fin m → β) (j : Fin m) (hj : r.1 ≤ j.1) :
    getBeta (mkLayerLabel r fγ fβ) j hj = fβ j := by
  have h : ¬ j.1 < r.1 := by omega
  simp [getBeta, mkLayerLabel, h]

/-- Extensionality for `LayerLabel` in terms of `getGamma` and `getBeta`. -/
theorem layerLabel_ext {β γ : Type} {m : ℕ} {r : Fin (m + 1)}
    {σ τ : LayerLabel β γ m r}
    (hγ : ∀ (j : Fin m) (hj : j.1 < r.1), getGamma σ j hj = getGamma τ j hj)
    (hβ : ∀ (j : Fin m) (hj : r.1 ≤ j.1), getBeta σ j hj = getBeta τ j hj) :
    σ = τ := by
  funext j
  by_cases hj : j.1 < r.1
  · have h := hγ j hj
    simp only [getGamma] at h
    have h1 := congrArg (cast (by simp [hj] : γ = if j.1 < r.1 then γ else β)) h
    simpa only [cast_cast, cast_eq] using h1
  · have h := hβ j (by omega)
    simp only [getBeta] at h
    have h1 := congrArg (cast (by simp [hj] : β = if j.1 < r.1 then γ else β)) h
    simpa only [cast_cast, cast_eq] using h1

end CslibFrontier.Complexity.PCSP
