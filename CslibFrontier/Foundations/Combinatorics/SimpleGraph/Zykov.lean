module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zykov's Clique-Counting Theorem

Proves Zykov's generalization of Turán's theorem bounding the number of `r`-cliques in a finite
`K_{r+1}`-free simple graph. For any finite `K_{r+1}`-free simple graph `G` on vertex type `V`
with `r ≥ 1`, the number of `r`-cliques in `G` is at most `(|V| / r)^r`.

The proof proceeds by Zykov symmetrization: among all `K_{r+1}`-free simple graphs on `V`
maximizing the number of `r`-cliques, choose one minimizing the number of edges. Non-adjacency in
such an extremal graph is transitive, so it is complete multipartite with at most `r` parts, and
the weighted AM-GM inequality yields the bound `(|V| / r)^r`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.card_isNClique_le_div_pow_of_cliqueFree`:
  a finite `K_{r+1}`-free simple graph (`r ≥ 1`) has at most `(|V| / r)^r` cliques of size `r`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open Finset

section GraphOps

variable {V : Type*} [DecidableEq V]

private def zykovClone (G : SimpleGraph V) (src dst : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      if a = dst then G.Adj src b
      else if b = dst then G.Adj a src
      else G.Adj a b
  symm := ⟨fun a b h ↦ by
    refine ⟨h.1.symm, ?_⟩
    by_cases ha : a = dst
    · subst ha
      have hb : b ≠ a := h.1.symm
      simpa [hb] using (by simpa using h.2 : G.Adj src b).symm
    · by_cases hb : b = dst
      · subst hb
        simpa [ha] using (by simpa [ha] using h.2 : G.Adj a src).symm
      · simpa [ha, hb] using (by simpa [ha, hb] using h.2 : G.Adj a b).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem zykovClone_cliqueFree {G : SimpleGraph V} {r : ℕ}
    (hfree : G.CliqueFree (r + 1)) {src dst : V} :
    (zykovClone G src dst).CliqueFree (r + 1) := by
  intro S hS
  by_cases hdst : dst ∈ S
  · rcases eq_or_ne dst src with rfl | hne'
    · refine hfree S ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadj := hS.1 ha hb hab
      by_cases ha' : a = dst
      · subst ha'; simpa [hab.symm] using hadj.2
      · by_cases hb' : b = dst
        · subst hb'; simpa [ha'] using hadj.2
        · simpa [ha', hb'] using hadj.2
    · have hnsrc : src ∉ S := fun hsrc ↦ by
        have hadj := hS.1 hdst hsrc hne'
        exact G.loopless.irrefl src (by simpa [zykovClone, hne'] using hadj.2)
      let S' : Finset V := insert src (S.erase dst)
      have hcard : S'.card = r + 1 := by
        rw [card_insert_of_notMem (fun h ↦ hnsrc (mem_erase.mp h).2), card_erase_of_mem hdst, hS.2]
        omega
      refine hfree S' ⟨?_, hcard⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · have hbdst : b ≠ dst := (mem_erase.mp hb').1
        have hadj := hS.1 hdst (mem_erase.mp hb').2 hbdst.symm
        simpa [zykovClone] using hadj.2
      · have hadst : a ≠ dst := (mem_erase.mp ha').1
        have hadj := hS.1 (mem_erase.mp ha').2 hdst hadst
        simpa [zykovClone, hadst] using hadj.2
      · have hadst : a ≠ dst := (mem_erase.mp ha').1
        have hbdst : b ≠ dst := (mem_erase.mp hb').1
        have hadj := hS.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab
        simpa [zykovClone, hadst, hbdst] using hadj.2
  · refine hfree S ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
    have hadst : a ≠ dst := fun h ↦ hdst (h ▸ ha)
    have hbdst : b ≠ dst := fun h ↦ hdst (h ▸ hb)
    have hadj := hS.1 ha hb hab
    simpa [zykovClone, hadst, hbdst] using hadj.2

private def deleteEdge (G : SimpleGraph V) (u w : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = u ∧ b = w) ∨ (a = w ∧ b = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
    (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a h.1⟩

end GraphOps

section CliqueCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def numCliques (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S}

private noncomputable def degCliques (G : SimpleGraph V) (k : ℕ) (x : V) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S ∧ x ∈ S}

private noncomputable def degCliques2 (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S ∧ x ∈ S ∧ y ∈ S}

private theorem numCliques_zykovClone {G : SimpleGraph V} {k : ℕ} {src dst : V}
    (hne : src ≠ dst) (hnadj : ¬G.Adj src dst) :
    numCliques (zykovClone G src dst) k + degCliques G k dst =
      numCliques G k + degCliques G k src := by
  classical
  set H := zykovClone G src dst
  have hsplitH : numCliques H k =
      #{S : Finset V | H.IsNClique k S ∧ dst ∉ S} + #{S : Finset V | H.IsNClique k S ∧
        dst ∈ S} := by
    rw [numCliques]
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun S : Finset V ↦ H.IsNClique k S)
      (fun S ↦ dst ∈ S)
    simp only [filter_filter] at h1
    omega
  have hsplitG : numCliques G k =
      #{S : Finset V | G.IsNClique k S ∧ dst ∉ S} + degCliques G k dst := by
    rw [numCliques, degCliques]
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun S : Finset V ↦ G.IsNClique k S)
      (fun S ↦ dst ∈ S)
    simp only [filter_filter] at h1
    omega
  have havoid : #{S : Finset V | H.IsNClique k S ∧ dst ∉ S} =
      #{S : Finset V | G.IsNClique k S ∧ dst ∉ S} := by
    congr 1; ext S
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left fun hndst ↦ ?_
    constructor <;> intro hS
    · refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadst : a ≠ dst := fun h ↦ hndst (h ▸ ha)
      have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ hb)
      simpa [H, zykovClone, hadst, hbdst] using (hS.1 ha hb hab).2
    · refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadst : a ≠ dst := fun h ↦ hndst (h ▸ ha)
      have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ hb)
      exact ⟨hab, by simp [hadst, hbdst, hS.1 ha hb hab]⟩
  have hhit : #{S : Finset V | H.IsNClique k S ∧ dst ∈ S} = degCliques G k src := by
    rw [degCliques]
    refine card_nbij (fun S ↦ insert src (S.erase dst)) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hHS, hdst⟩ := (mem_filter.mp hS).2
      have hnsrc : src ∉ S := fun hsrc ↦ by
        have hadj := hHS.1 hdst hsrc hne.symm
        exact G.loopless.irrefl src (by simpa [H, zykovClone] using hadj.2)
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, mem_insert_self _ _⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · have hadj := hHS.1 hdst (mem_erase.mp hb').2 (mem_erase.mp hb').1.symm
          simpa [H, zykovClone] using hadj.2
        · have hadj := hHS.1 (mem_erase.mp ha').2 hdst (mem_erase.mp ha').1
          simpa [H, zykovClone, (mem_erase.mp ha').1] using hadj.2
        · have hadj := hHS.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab
          simpa [H, zykovClone, (mem_erase.mp ha').1, (mem_erase.mp hb').1] using hadj.2
      · rw [card_insert_of_notMem (fun h ↦ hnsrc (mem_erase.mp h).2), card_erase_of_mem hdst,
          hHS.2]
        have h1 : 1 ≤ k := hHS.2 ▸ card_pos.mpr ⟨dst, hdst⟩
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨hHS₁, hdst₁⟩ := (mem_filter.mp hS₁).2
      obtain ⟨hHS₂, hdst₂⟩ := (mem_filter.mp hS₂).2
      have hnsrc₁ : src ∉ S₁ := fun hsrc ↦
        G.loopless.irrefl src (by simpa [H, zykovClone] using (hHS₁.1 hdst₁ hsrc hne.symm).2)
      have hnsrc₂ : src ∉ S₂ := fun hsrc ↦
        G.loopless.irrefl src (by simpa [H, zykovClone] using (hHS₂.1 hdst₂ hsrc hne.symm).2)
      ext x
      by_cases hx : x = dst
      · subst hx; simp [hdst₁, hdst₂]
      · by_cases hxs : x = src
        · subst hxs; simp [hnsrc₁, hnsrc₂]
        · have := congrArg (x ∈ ·) heq
          simpa [hx, hxs] using this
    · intro T hT
      obtain ⟨hGT, hsrc⟩ := (mem_filter.mp hT).2
      have hndst : dst ∉ T := fun hdst ↦ hnadj (hGT.1 hsrc hdst hne)
      let S : Finset V := insert dst (T.erase src)
      refine ⟨S, mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, mem_insert_self _ _⟩, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
        · exact (hab (haEq.trans hbEq.symm)).elim
        · rw [haEq] at hab ⊢
          exact ⟨hab, by simp [hGT.1 hsrc (mem_erase.mp hb').2 (mem_erase.mp hb').1.symm]⟩
        · have hadst : a ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp ha').2)
          rw [hbEq] at hab ⊢
          exact ⟨hab, by simp [hadst, hGT.1 (mem_erase.mp ha').2 hsrc (mem_erase.mp ha').1]⟩
        · have hadst : a ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp ha').2)
          have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp hb').2)
          exact ⟨hab, by simp [hadst, hbdst,
            hGT.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab]⟩
      · rw [card_insert_of_notMem (fun h ↦ hndst (mem_erase.mp h).2), card_erase_of_mem hsrc, hGT.2]
        have h1 : 1 ≤ k := hGT.2 ▸ card_pos.mpr ⟨src, hsrc⟩
        omega
      · ext x
        by_cases hxs : x = src
        · subst hxs; simp [S, hsrc]
        · by_cases hxd : x = dst
          · subst hxd; simp [S, hndst, hne.symm]
          · simp [S, hxs, hxd]
  omega

end CliqueCounts

/-- **Zykov's clique-counting theorem**: any `K_{r+1}`-free simple graph `G` on a finite vertex
set `V` (`r ≥ 1`) contains at most `(|V| / r)^r` cliques of size `r`. -/
theorem card_isNClique_le_div_pow_of_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    [DecidablePred (G.IsNClique r)] (hr : 1 ≤ r) (hfree : G.CliqueFree (r + 1)) :
    (#(univ.filter fun S : Finset V ↦ G.IsNClique r S) : ℝ) ≤
      ((Fintype.card V : ℝ) / (r : ℝ)) ^ r := by
  classical
  let validG : Finset (SimpleGraph V) := univ.filter fun H : SimpleGraph V ↦ H.CliqueFree (r + 1)
  have hGmem : G ∈ validG := mem_filter.mpr ⟨mem_univ _, hfree⟩
  obtain ⟨H₀, hH₀mem, hmaxC⟩ := validG.exists_max_image (fun H ↦ numCliques H r) ⟨G, hGmem⟩
  let maxVal := numCliques H₀ r
  let bestG : Finset (SimpleGraph V) := validG.filter fun H ↦ numCliques H r = maxVal
  have hH₀best : H₀ ∈ bestG := mem_filter.mpr ⟨hH₀mem, rfl⟩
  obtain ⟨H, hHbest, hminE⟩ := bestG.exists_min_image (fun H ↦ #H.edgeFinset) ⟨H₀, hH₀best⟩
  have hHfree : H.CliqueFree (r + 1) := (mem_filter.mp (mem_filter.mp hHbest).1).2
  have hHmax : numCliques H r = maxVal := (mem_filter.mp hHbest).2
  have hGleH : numCliques G r ≤ numCliques H r := hHmax.symm ▸ hmaxC G hGmem
  have htrans : ∀ u v w : V, ¬H.Adj u v → ¬H.Adj v w → ¬H.Adj u w := by
    intro u v w huv hvw huw
    have huvNe : u ≠ v := fun h ↦ by subst h; exact hvw huw
    have hvwNe : v ≠ w := fun h ↦ by subst h; exact huv huw
    have huwNe : u ≠ w := H.ne_of_adj huw
    have hleU : degCliques H r u ≤ degCliques H r v := by
      by_contra hgt
      let H' := zykovClone H u v
      have hH'free : H'.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH'mem : H' ∈ validG := mem_filter.mpr ⟨mem_univ _, hH'free⟩
      have hH'le : numCliques H' r ≤ numCliques H r := hHmax.symm ▸ hmaxC H' hH'mem
      have hEq := numCliques_zykovClone (k := r) huvNe huv
      dsimp only [H'] at hH'le
      omega
    have hleW : degCliques H r w ≤ degCliques H r v := by
      by_contra hgt
      let H' := zykovClone H w v
      have hH'free : H'.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH'mem : H' ∈ validG := mem_filter.mpr ⟨mem_univ _, hH'free⟩
      have hH'le : numCliques H' r ≤ numCliques H r := hHmax.symm ▸ hmaxC H' hH'mem
      have hEq := numCliques_zykovClone (k := r) hvwNe.symm (fun h ↦ hvw h.symm)
      dsimp only [H'] at hH'le
      omega
    by_cases hpair : degCliques2 H r u w = 0
    · let H' := deleteEdge H u w
      have hH'le : H' ≤ H := fun _ _ h ↦ h.1
      have hH'free : H'.CliqueFree (r + 1) := fun S hS ↦
        hHfree S ⟨fun a ha b hb hab ↦ hH'le (hS.1 ha hb hab), hS.2⟩
      have hH'clq : numCliques H' r = numCliques H r := by
        rw [numCliques, numCliques]
        congr 1; ext S
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hS; exact ⟨fun a ha b hb hab ↦ hH'le (hS.1 ha hb hab), hS.2⟩
        · intro hS
          refine ⟨fun a ha b hb hab ↦ ⟨hS.1 ha hb hab, ?_⟩, hS.2⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have hpos : 0 < degCliques2 H r a b :=
              card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, ha, hb⟩⟩
            omega
          · have hpos : 0 < degCliques2 H r b a :=
              card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hb, ha⟩⟩
            omega
      have hH'best : H' ∈ bestG :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hH'free⟩, hH'clq.trans hHmax⟩
      have hEsub : H'.edgeFinset ⊂ H.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hH'le (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
        rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
        exact hmem.2 (Or.inl ⟨rfl, rfl⟩)
      have hlt : #H'.edgeFinset < #H.edgeFinset := card_lt_card hEsub
      have hge := hminE H' hH'best
      omega
    · have hpairPos : 0 < degCliques2 H r u w := Nat.pos_of_ne_zero hpair
      let H₁ := zykovClone H v u
      have hH₁free : H₁.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH₁nadj : ¬H₁.Adj v w := by
        intro hadj
        have : H.Adj v w := by simpa [H₁, zykovClone, huvNe.symm, huwNe.symm] using hadj.2
        exact hvw this
      let H₂ := zykovClone H₁ v w
      have hH₂free : H₂.CliqueFree (r + 1) := zykovClone_cliqueFree hH₁free
      have hH₂mem : H₂ ∈ validG := mem_filter.mpr ⟨mem_univ _, hH₂free⟩
      have hH₂le : numCliques H₂ r ≤ numCliques H r := hHmax.symm ▸ hmaxC H₂ hH₂mem
      have hEq1 : numCliques H₁ r + degCliques H r u = numCliques H r + degCliques H r v :=
        numCliques_zykovClone (k := r) huvNe.symm (fun h ↦ huv h.symm)
      have hEq2 : numCliques H₂ r + degCliques H₁ r w = numCliques H₁ r + degCliques H₁ r v :=
        numCliques_zykovClone (k := r) hvwNe hH₁nadj
      have hdegV : degCliques H₁ r v = degCliques H r v := by
        rw [degCliques, degCliques]
        congr 1; ext S
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_left fun hvS ↦ ?_
        constructor <;> intro hS
        · have huNot : u ∉ S := fun huS ↦
            H.loopless.irrefl v (by simpa [H₁, zykovClone, huvNe] using (hS.1 huS hvS huvNe).2)
          refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
          have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
          have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
          simpa [H₁, zykovClone, hau, hbu] using (hS.1 ha hb hab).2
        · have huNot : u ∉ S := fun huS ↦ huv (hS.1 huS hvS huvNe)
          refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
          have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
          have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
          exact ⟨hab, by simp [hau, hbu, hS.1 ha hb hab]⟩
      have hdegW : degCliques H₁ r w + degCliques2 H r u w = degCliques H r w := by
        have hnoUW : ∀ S : Finset V, H₁.IsNClique r S → w ∈ S → u ∉ S := by
          intro S hS hwS huS
          have hadj := hS.1 huS hwS huwNe
          exact hvw (by simpa [H₁, zykovClone, huwNe] using hadj.2)
        have h1 : degCliques H₁ r w = #{S : Finset V | H.IsNClique r S ∧ w ∈ S ∧ u ∉ S} := by
          rw [degCliques]
          congr 1; ext S
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hS, hwS⟩
            have huNot := hnoUW S hS hwS
            refine ⟨⟨fun a ha b hb hab ↦ ?_, hS.2⟩, hwS, huNot⟩
            have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
            have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
            simpa [H₁, zykovClone, hau, hbu] using (hS.1 ha hb hab).2
          · rintro ⟨hS, hwS, huNot⟩
            refine ⟨⟨fun a ha b hb hab ↦ ?_, hS.2⟩, hwS⟩
            have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
            have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
            exact ⟨hab, by simp [hau, hbu, hS.1 ha hb hab]⟩
        rw [h1, degCliques, degCliques2]
        have hsp := card_filter_add_card_filter_not
          (s := univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ w ∈ S) (fun S ↦ u ∈ S)
        simp only [filter_filter] at hsp
        have hEqA : (univ.filter fun S : Finset V ↦ (H.IsNClique r S ∧ w ∈ S) ∧ u ∈ S) =
            (univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ u ∈ S ∧ w ∈ S) := by
          ext S; simp only [mem_filter, mem_univ, true_and]; tauto
        have hEqB : (univ.filter fun S : Finset V ↦ (H.IsNClique r S ∧ w ∈ S) ∧ u ∉ S) =
            (univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ w ∈ S ∧ u ∉ S) := by
          ext S; simp only [mem_filter, mem_univ, true_and]; tauto
        rw [hEqA, hEqB] at hsp
        omega
      omega
  let cls (v : V) : Finset V := univ.filter fun w ↦ ¬H.Adj v w
  let parts : Finset (Finset V) := univ.image cls
  have hcls_self : ∀ v : V, v ∈ cls v := fun v ↦ mem_filter.mpr ⟨mem_univ _, H.loopless.irrefl v⟩
  have hcls_eq : ∀ u v : V, ¬H.Adj u v → cls u = cls v := fun u v huv ↦ by
    ext w
    simp only [cls, mem_filter, mem_univ, true_and]
    exact ⟨fun huw ↦ htrans v u w (fun h ↦ huv h.symm) huw, fun hvw ↦ htrans u v w huv hvw⟩
  have hcls_disj : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨u, _, rfl⟩ := mem_image.mp h1
    obtain ⟨v, _, rfl⟩ := mem_image.mp h2
    rw [disjoint_left]
    intro w hw1 hw2
    have huv : ¬H.Adj u v :=
      htrans u w v (mem_filter.mp hw1).2 (fun h ↦ (mem_filter.mp hw2).2 h.symm)
    exact hne (hcls_eq u v huv)
  have hparts_le : #parts ≤ r := by
    by_contra hgt
    have hge : r + 1 ≤ #parts := by omega
    obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hge
    have hnonempty : ∀ C ∈ Q, C.Nonempty := fun C hC ↦ by
      obtain ⟨v, _, rfl⟩ := mem_image.mp (hQsub hC)
      exact ⟨v, hcls_self v⟩
    let pick (C : Finset V) : V := if h : C.Nonempty then h.choose else
      (Classical.choice (by
        obtain ⟨C₀, hC₀⟩ := card_pos.mp (by omega : 0 < #Q)
        exact ⟨(hnonempty C₀ hC₀).choose⟩))
    have hpickMem : ∀ C ∈ Q, pick C ∈ C := fun C hC ↦ by
      simp only [pick, hnonempty C hC, ↓reduceDIte]
      exact (hnonempty C hC).choose_spec
    have hpickInj : Set.InjOn pick (Q : Set (Finset V)) := by
      intro C₁ h1 C₂ h2 heq
      by_contra hne
      have hd := hcls_disj C₁ (hQsub h1) C₂ (hQsub h2) hne
      exact disjoint_left.mp hd (hpickMem C₁ h1) (heq ▸ hpickMem C₂ h2)
    let K : Finset V := Q.image pick
    refine hHfree K ⟨?_, by rw [card_image_of_injOn hpickInj, hQcard]⟩
    intro a ha b hb hab
    obtain ⟨C₁, hC₁, rfl⟩ := mem_image.mp ha
    obtain ⟨C₂, hC₂, rfl⟩ := mem_image.mp hb
    have hCne : C₁ ≠ C₂ := fun h ↦ hab (by rw [h])
    by_contra hnadj
    obtain ⟨u, _, hC₁eq⟩ := mem_image.mp (hQsub hC₁)
    obtain ⟨v, _, hC₂eq⟩ := mem_image.mp (hQsub hC₂)
    have hmem1 : pick C₁ ∈ cls u := hC₁eq ▸ hpickMem C₁ hC₁
    have hmem2 : pick C₂ ∈ cls v := hC₂eq ▸ hpickMem C₂ hC₂
    have h1 : ¬H.Adj u (pick C₁) := (mem_filter.mp hmem1).2
    have h2 : ¬H.Adj v (pick C₂) := (mem_filter.mp hmem2).2
    have huv : ¬H.Adj u v := htrans u (pick C₂) v (htrans u (pick C₁) (pick C₂) h1 hnadj)
      (fun h ↦ h2 h.symm)
    exact hCne (hC₁eq.symm.trans ((hcls_eq u v huv).trans hC₂eq))
  have hHbound : (numCliques H r : ℝ) ≤ ((Fintype.card V : ℝ) / (r : ℝ)) ^ r := by
    by_cases hlt : #parts < r
    · have hzero : numCliques H r = 0 := by
        rw [numCliques, card_eq_zero, filter_eq_empty_iff]
        intro S _ hS
        have hltCard : #(S.image cls) < #S := by
          calc #(S.image cls) ≤ #parts := card_le_card (image_subset_image (subset_univ S))
            _ < r := hlt
            _ = #S := hS.2.symm
        obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
          (s := S) (t := S.image cls) (f := cls) hltCard (fun x hx ↦ mem_image_of_mem cls hx)
        have hbIn : b ∈ cls a := heq ▸ hcls_self b
        exact (mem_filter.mp hbIn).2 (hS.1 ha hb hab)
      rw [hzero, Nat.cast_zero]
      positivity
    · have hcardEq : #parts = r := le_antisymm hparts_le (not_lt.mp hlt)
      have hsumCard : ∑ C ∈ parts, #C = Fintype.card V := by
        rw [← card_biUnion (fun C₁ h1 C₂ h2 hne ↦ hcls_disj C₁ h1 C₂ h2 hne)]
        congr 1
        ext v
        simp only [mem_biUnion, mem_univ, iff_true]
        exact ⟨cls v, mem_image_of_mem cls (mem_univ v), hcls_self v⟩
      have hprodBound : numCliques H r ≤ ∏ C ∈ parts, #C := by
        rw [numCliques]
        have hFintype : Fintype.card (∀ C : parts, C.1) = ∏ C ∈ parts, #C := by
          rw [Fintype.card_pi]
          simp only [Fintype.card_coe]
          exact Finset.prod_attach parts (fun C ↦ #C)
        rw [← hFintype]
        have huniq : ∀ S : Finset V, H.IsNClique r S → ∀ C ∈ parts, ∃! v, v ∈ S ∧ v ∈ C := by
          intro S hS C hC
          have hinj : Set.InjOn cls (S : Set V) := by
            intro a ha b hb heq
            by_contra hab
            have hbIn : b ∈ cls a := heq ▸ hcls_self b
            exact (mem_filter.mp hbIn).2 (hS.1 ha hb hab)
          have himg : S.image cls = parts := eq_of_subset_of_card_le
            (image_subset_image (subset_univ S))
            (by rw [card_image_of_injOn hinj, hS.2, hcardEq])
          obtain ⟨v, hvS, hvC⟩ := mem_image.mp (himg.symm ▸ hC)
          refine ⟨v, ⟨hvS, hvC ▸ hcls_self v⟩, fun w ⟨hwS, hwC⟩ ↦ ?_⟩
          by_contra hne
          have hwIn : w ∈ cls v := hvC ▸ hwC
          have h1 : ¬H.Adj v w := (mem_filter.mp hwIn).2
          exact h1 (hS.1 hvS hwS (Ne.symm hne))
        let f : {S : Finset V // H.IsNClique r S} → (∀ C : parts, C.1) := fun S C ↦
          ⟨(huniq S.1 S.2 C.1 C.2).choose, (huniq S.1 S.2 C.1 C.2).choose_spec.1.2⟩
        have hfInj : Function.Injective f := by
          intro S₁ S₂ heq
          apply Subtype.ext
          ext v
          let C : parts := ⟨cls v, mem_image_of_mem cls (mem_univ v)⟩
          have hCeq : (f S₁ C).1 = (f S₂ C).1 := congrArg Subtype.val (congrFun heq C)
          constructor
          · intro hv1
            have h1 : v = (f S₁ C).1 :=
              (huniq S₁.1 S₁.2 C.1 C.2).choose_spec.2 v ⟨hv1, hcls_self v⟩
            have h2 : (f S₂ C).1 ∈ S₂.1 := (huniq S₂.1 S₂.2 C.1 C.2).choose_spec.1.1
            exact (h1.trans hCeq).symm ▸ h2
          · intro hv2
            have h2 : v = (f S₂ C).1 :=
              (huniq S₂.1 S₂.2 C.1 C.2).choose_spec.2 v ⟨hv2, hcls_self v⟩
            have h1 : (f S₁ C).1 ∈ S₁.1 := (huniq S₁.1 S₁.2 C.1 C.2).choose_spec.1.1
            exact (h2.trans hCeq.symm).symm ▸ h1
        have hle := Fintype.card_le_of_injective f hfInj
        simpa [Fintype.card_subtype] using hle
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have hamgm := Real.geom_mean_le_arith_mean_weighted parts
        (fun _ ↦ 1 / (r : ℝ)) (fun C ↦ (#C : ℝ))
        (fun _ _ ↦ by positivity)
        (by rw [sum_const, nsmul_eq_mul, hcardEq]; field_simp)
        (fun _ _ ↦ Nat.cast_nonneg _)
      have hprodR : (∏ C ∈ parts, (#C : ℝ) ^ (1 / (r : ℝ))) ^ r = ∏ C ∈ parts, (#C : ℝ) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun C _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have : (1 / (r : ℝ)) * (r : ℝ) = 1 := by field_simp
        rw [this, Real.rpow_one]
      have hsumR : ∑ C ∈ parts, 1 / (r : ℝ) * (#C : ℝ) = (Fintype.card V : ℝ) / (r : ℝ) := by
        rw [← mul_sum, show ∑ C ∈ parts, (#C : ℝ) =
          (Fintype.card V : ℝ) from by exact_mod_cast hsumCard]
        ring
      rw [hsumR] at hamgm
      have hpow := pow_le_pow_left₀
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hamgm r
      rw [hprodR] at hpow
      have hcast : (numCliques H r : ℝ) ≤ ∏ C ∈ parts, (#C : ℝ) := by exact_mod_cast hprodBound
      exact hcast.trans hpow
  have hGcast : (#(univ.filter fun S : Finset V ↦ G.IsNClique r S) : ℝ) ≤ (numCliques H r : ℝ) := by
    have hEq : #{S : Finset V | G.IsNClique r S} = numCliques G r := by
      rw [numCliques]; congr 1; ext S; simp
    exact_mod_cast hEq.trans_le hGleH
  exact hGcast.trans hHbound

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
