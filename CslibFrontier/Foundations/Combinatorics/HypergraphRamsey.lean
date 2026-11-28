module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Multicolor Hypergraph Ramsey, Sunflowers, and Partial-Function Independent Sets

This module proves finite combinatorial extraction principles over finite sets:

* Multicolor `r`-uniform hypergraph Ramsey theorem (`exists_hypergraph_ramsey`) and its ordered
  `2`- and `4`-tuple specializations (`exists_strictMono_ramsey2`, `exists_strictMono_ramsey4`).
* The uniform sunflower lemma for families of bounded-size finite sets (`exists_sunflower`).
* Independent-set extraction of density at least `1 / 3` for partial-function conflict digraphs
  (`exists_indep_of_partialFun`).

## Main results

* `CslibFrontier.Combinatorics.exists_fiber_card_ge`
* `CslibFrontier.Combinatorics.exists_finset_fiber_card_ge`
* `CslibFrontier.Combinatorics.exists_hypergraph_ramsey`
* `CslibFrontier.Combinatorics.exists_strictMono_ramsey2`
* `CslibFrontier.Combinatorics.exists_strictMono_ramsey4`
* `CslibFrontier.Combinatorics.exists_sunflower`
* `CslibFrontier.Combinatorics.exists_indep_of_partialFun`
-/

public section

namespace CslibFrontier.Combinatorics


/-- Finite pigeonhole principle: if `f : Fin N → Fin C` with `C * (m - 1) + 1 ≤ N`, then some
fiber has cardinality at least `m`. -/
theorem exists_fiber_card_ge {N C m : ℕ} (hN : C * (m - 1) + 1 ≤ N)
    (f : Fin N → Fin C) :
    ∃ c : Fin C, m ≤ (Finset.univ.filter fun i : Fin N ↦ f i = c).card := by
  classical
  by_contra hall
  push Not at hall
  have hsum : ∑ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ f i = c).card ≤ C * (m - 1) := by
    calc ∑ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ f i = c).card
        ≤ ∑ _c : Fin C, (m - 1) := Finset.sum_le_sum fun c _ ↦ Nat.le_sub_one_of_lt (hall c)
      _ = C * (m - 1) := by simp
  have heq : (Finset.univ : Finset (Fin N)).card =
      ∑ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ f i = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.card_univ, Fintype.card_fin] at heq
  omega

/-- Finite pigeonhole on a finset `S` into a `Fintype β`: if
`Fintype.card β * (m - 1) + 1 ≤ S.card`, some fiber in `S` has cardinality at least `m`. -/
theorem exists_finset_fiber_card_ge {α β : Type*} [Fintype β] [DecidableEq β]
    {S : Finset α} {m : ℕ} (hS : Fintype.card β * (m - 1) + 1 ≤ S.card)
    (f : α → β) :
    ∃ b : β, m ≤ (S.filter fun a ↦ f a = b).card := by
  classical
  by_contra hall
  push Not at hall
  have hsum : ∑ b : β, (S.filter fun a ↦ f a = b).card ≤ Fintype.card β * (m - 1) := by
    calc ∑ b : β, (S.filter fun a ↦ f a = b).card
        ≤ ∑ _b : β, (m - 1) := Finset.sum_le_sum fun b _ ↦ Nat.le_sub_one_of_lt (hall b)
      _ = Fintype.card β * (m - 1) := by simp
  have heq : S.card = ∑ b : β, (S.filter fun a ↦ f a = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  omega

/-- Multicolor `r`-uniform hypergraph Ramsey theorem on `Fin N`: for all `r, C, m : ℕ`, there exists
`N : ℕ` such that every `C`-coloring of subsets of `Fin N` admits an `m`-element subset `S`
monochromatic on all `r`-element subsets. -/
theorem exists_hypergraph_ramsey (r C : ℕ) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ (c : Finset (Fin N) → Fin C),
      ∃ (S : Finset (Fin N)) (col : Fin C), S.card = m ∧
        ∀ T ⊆ S, T.card = r → c T = col := by
  induction r generalizing C with
  | zero =>
    intro m
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · exact ⟨0, fun c ↦ Fin.elim0 (c ∅)⟩
    · refine ⟨m, fun c ↦ ⟨Finset.univ, c ∅, by simp, fun T _ hT ↦ ?_⟩⟩
      rw [Finset.card_eq_zero.mp hT]
  | succ r ih =>
    intro m
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · exact ⟨r + 1, fun c ↦ Fin.elim0 (c Finset.univ)⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, fun _ ↦ ⟨∅, ⟨0, hC⟩, rfl, fun T hT hcard ↦ by
          rw [Finset.subset_empty.mp hT, Finset.card_empty] at hcard; omega⟩⟩
      · -- Erdős–Rado stepping-up lemma: extract a monochromatic-forward sequence of length `k`.
        have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ (c : Finset (Fin N) → Fin C),
            ∃ (x : Fin k ↪ Fin N) (γ : Fin k → Fin C),
              ∀ (i : Fin k) (T : Finset (Fin N)),
                T ⊆ Finset.univ.image (fun j : {j : Fin k // i < j} ↦ x j.1) →
                T.card = r → c (insert (x i) T) = γ i := by
          intro k
          induction k with
          | zero =>
            exact ⟨0, fun _ ↦ ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, Fin.elim0, fun i ↦ i.elim0⟩⟩
          | succ k ihk =>
            obtain ⟨Nk, hNk⟩ := ihk
            obtain ⟨N', hN'⟩ := ih C Nk
            refine ⟨N' + 1, fun c ↦ ?_⟩
            -- Color `r`-subsets of `Fin N'` by prepending `0 : Fin (N' + 1)`.
            let liftS (T : Finset (Fin N')) : Finset (Fin (N' + 1)) := T.map (Fin.succEmb N')
            obtain ⟨S₁, col₀, hS₁_card, hS₁_mono⟩ :=
              hN' (fun T ↦ c (insert (0 : Fin (N' + 1)) (liftS T)))
            let e₁ : Fin Nk ↪o Fin N' := S₁.orderEmbOfFin hS₁_card
            let lift1 (T : Finset (Fin Nk)) : Finset (Fin (N' + 1)) :=
              (T.map e₁.toEmbedding).map (Fin.succEmb N')
            obtain ⟨x', γ', hx'⟩ := hNk (fun T ↦ c (lift1 T))
            let x : Fin (k + 1) ↪ Fin (N' + 1) :=
              { toFun := Fin.cons (0 : Fin (N' + 1)) (fun j ↦ (e₁ (x' j)).succ)
                inj' := by
                  intro a b hab
                  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
                    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
                  · rfl
                  · simp only [Fin.cons_zero, Fin.cons_succ] at hab
                    exact absurd hab (Fin.succ_ne_zero _).symm
                  · simp only [Fin.cons_zero, Fin.cons_succ] at hab
                    exact absurd hab (Fin.succ_ne_zero _)
                  · simp only [Fin.cons_succ] at hab
                    exact congrArg Fin.succ (x'.injective (e₁.injective (Fin.succ_injective _ hab)))
              }
            let γ : Fin (k + 1) → Fin C := Fin.cons col₀ γ'
            refine ⟨x, γ, fun i T hT hTcard ↦ ?_⟩
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · -- `i = 0`: every element of `T` lies in `S₁.map (Fin.succEmb N')`.
              have hT_sub : ∃ T₀ ⊆ S₁, T₀.card = r ∧ liftS T₀ = T := by
                classical
                let T₀ : Finset (Fin N') := S₁.filter fun y ↦ y.succ ∈ T
                have hlift : liftS T₀ = T := by
                  ext z
                  simp only [liftS, T₀, Finset.mem_map, Finset.mem_filter, Fin.succEmb,
                    Function.Embedding.coeFn_mk]
                  constructor
                  · rintro ⟨y, ⟨_, hyT⟩, rfl⟩; exact hyT
                  · intro hzT
                    have hz_im := hT hzT
                    rw [Finset.mem_image] at hz_im
                    obtain ⟨⟨j, hj⟩, _, rfl⟩ := hz_im
                    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                    · exact False.elim (lt_irrefl _ hj)
                    · exact ⟨e₁ (x' j'), ⟨S₁.orderEmbOfFin_mem hS₁_card _, hzT⟩, rfl⟩
                exact ⟨T₀, Finset.filter_subset _ _,
                  by rw [← hTcard, ← hlift, Finset.card_map], hlift⟩
              obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_eq⟩ := hT_sub
              simp only [x, γ, Fin.cons_zero]
              rw [← hT₀_eq]
              exact hS₁_mono T₀ hT₀_sub hT₀_card
            · -- `i = i'.succ`: pull `T` back to `Fin Nk` and invoke `hx'`.
              classical
              let T' : Finset (Fin Nk) :=
                Finset.univ.filter fun u : Fin Nk ↦ (e₁ u).succ ∈ T
              have hT'_sub : T' ⊆ Finset.univ.image (fun j : {j : Fin k // i' < j} ↦ x' j.1) := by
                intro u hu
                have huT : (e₁ u).succ ∈ T := (Finset.mem_filter.mp hu).2
                have him := hT huT
                rw [Finset.mem_image] at him
                obtain ⟨⟨j, hj⟩, _, hjeq⟩ := him
                rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                · exact False.elim (Nat.not_lt_zero _ hj)
                · simp only [x] at hjeq
                  have hu_eq : x' j' = u := e₁.injective (Fin.succ_injective _ hjeq)
                  exact Finset.mem_image.mpr ⟨⟨j', Fin.succ_lt_succ_iff.mp hj⟩, Finset.mem_univ _,
                    hu_eq⟩
              have hlift_eq : lift1 T' = T := by
                ext z
                simp only [lift1, T', Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  true_and, Fin.succEmb, Function.Embedding.coeFn_mk,
                  RelEmbedding.coe_toEmbedding]
                constructor
                · rintro ⟨w, ⟨u, huT, rfl⟩, rfl⟩; exact huT
                · intro hzT
                  have him := hT hzT
                  rw [Finset.mem_image] at him
                  obtain ⟨⟨j, hj⟩, _, rfl⟩ := him
                  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                  · exact False.elim (Nat.not_lt_zero _ hj)
                  · exact ⟨e₁ (x' j'), ⟨x' j', hzT, rfl⟩, rfl⟩
              have hT'_card : T'.card = r := by
                rw [← hTcard, ← hlift_eq, Finset.card_map, Finset.card_map]
              have hins : insert (x i'.succ) T = lift1 (insert (x' i') T') := by
                rw [← hlift_eq]
                simp only [lift1, Finset.map_insert, Fin.succEmb, Function.Embedding.coeFn_mk,
                  RelEmbedding.coe_toEmbedding]
                rfl
              rw [hins]
              exact hx' i' T' hT'_sub hT'_card
        obtain ⟨N, hN⟩ := hstep (C * (m - 1) + 1)
        refine ⟨N, fun c ↦ ?_⟩
        obtain ⟨x, γ, hx⟩ := hN c
        obtain ⟨col, hcol⟩ := exists_fiber_card_ge le_rfl γ
        obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hcol
        refine ⟨I.map x, col, by rw [Finset.card_map, hI_card], fun T hT hTcard ↦ ?_⟩
        -- Pull `T` back to `I` and split off its minimum index `i₀`.
        classical
        let J : Finset (Fin (C * (m - 1) + 1)) := I.filter fun j ↦ x j ∈ T
        have hJ_map : J.map x = T := by
          ext z
          simp only [J, Finset.mem_map, Finset.mem_filter]
          constructor
          · rintro ⟨j, ⟨_, hjT⟩, rfl⟩; exact hjT
          · intro hzT
            obtain ⟨j, hjI, rfl⟩ := Finset.mem_map.mp (hT hzT)
            exact ⟨j, ⟨hjI, hzT⟩, rfl⟩
        have hJ_card : J.card = r + 1 := by rw [← hTcard, ← hJ_map, Finset.card_map]
        have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
        let i₀ := J.min' hJ_ne
        have hi₀_J : i₀ ∈ J := Finset.min'_mem J hJ_ne
        have hi₀_I : i₀ ∈ I := (Finset.mem_filter.mp hi₀_J).1
        have hγ_i₀ : γ i₀ = col := (Finset.mem_filter.mp (hI_sub hi₀_I)).2
        let T' := T.erase (x i₀)
        have hx_i₀_T : x i₀ ∈ T := (Finset.mem_filter.mp hi₀_J).2
        have hT'_sub : T' ⊆ Finset.univ.image (fun j : {j // i₀ < j} ↦ x j.1) := by
          intro z hz
          have ⟨hzne, hzT⟩ := Finset.mem_erase.mp hz
          rw [← hJ_map, Finset.mem_map] at hzT
          obtain ⟨j, hjJ, rfl⟩ := hzT
          have hle : i₀ ≤ j := Finset.min'_le J j hjJ
          have hne : i₀ ≠ j := fun h ↦ hzne (congrArg x h.symm)
          exact Finset.mem_image.mpr ⟨⟨j, lt_of_le_of_ne hle hne⟩, Finset.mem_univ _, rfl⟩
        have hT'_card : T'.card = r := by
          rw [Finset.card_erase_of_mem hx_i₀_T, hTcard]; omega
        rw [← Finset.insert_erase hx_i₀_T, ← hγ_i₀]
        exact hx i₀ T' hT'_sub hT'_card

/-- Ordered `2`-tuple multicolor Ramsey theorem on `Fin N`. -/
theorem exists_strictMono_ramsey2 (C m : ℕ) :
    ∃ N : ℕ, ∀ (c : ∀ i j : Fin N, i < j → Fin C),
      ∃ (e : Fin m ↪o Fin N) (col : Fin C),
        ∀ (i j : Fin m) (h : i < j), c (e i) (e j) (e.strictMono h) = col := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · exact ⟨2, fun c ↦ Fin.elim0 (c 0 1 (by decide))⟩
  · obtain ⟨N, hN⟩ := exists_hypergraph_ramsey 2 C m
    refine ⟨N, fun c ↦ ?_⟩
    classical
    let cSet (T : Finset (Fin N)) : Fin C :=
      if h : T.card = 2 then
        let emb := T.orderEmbOfFin h
        c (emb 0) (emb 1) (emb.strictMono (by decide))
      else ⟨0, hC⟩
    obtain ⟨S, col, hS_card, hS_mono⟩ := hN cSet
    let e : Fin m ↪o Fin N := S.orderEmbOfFin hS_card
    refine ⟨e, col, fun i j hij ↦ ?_⟩
    let T : Finset (Fin N) := {e i, e j}
    have hne : e i ≠ e j := ne_of_lt (e.strictMono hij)
    have hT_sub : T ⊆ S := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact S.orderEmbOfFin_mem hS_card i
      · exact S.orderEmbOfFin_mem hS_card j
    have hT_card : T.card = 2 := Finset.card_pair hne
    have hmono := hS_mono T hT_sub hT_card
    simp only [cSet, hT_card, ↓reduceDIte] at hmono
    let emb := T.orderEmbOfFin hT_card
    have h0 : emb 0 = e i := by
      have hm := T.orderEmbOfFin_mem hT_card 0
      have hm1 := T.orderEmbOfFin_mem hT_card 1
      have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm hm1
      rcases hm with h | h
      · exact h
      · rcases hm1 with h1 | h1
        · rw [h, h1] at hlt
          exact False.elim ((not_lt_of_gt (e.strictMono hij)) hlt)
        · exact False.elim (ne_of_lt hlt (h.trans h1.symm))
    have h1 : emb 1 = e j := by
      have hm1 := T.orderEmbOfFin_mem hT_card 1
      have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm1
      rcases hm1 with h | h
      · exact False.elim (ne_of_lt hlt (h0.trans h.symm))
      · exact h
    have hfun : ∀ a b (h : a < b) a' b' (h' : a' < b'),
        a = a' → b = b' → c a b h = c a' b' h' := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    exact (hfun _ _ _ _ _ _ h0.symm h1.symm).trans hmono

/-- Ordered `4`-tuple multicolor Ramsey theorem on `Fin N`. -/
theorem exists_strictMono_ramsey4 (C m : ℕ) :
    ∃ N : ℕ, ∀ (c : ∀ i₁ i₂ i₃ i₄ : Fin N, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → Fin C),
      ∃ (e : Fin m ↪o Fin N) (col : Fin C),
        ∀ (i₁ i₂ i₃ i₄ : Fin m) (h₁ : i₁ < i₂) (h₂ : i₂ < i₃) (h₃ : i₃ < i₄),
          c (e i₁) (e i₂) (e i₃) (e i₄) (e.strictMono h₁) (e.strictMono h₂)
            (e.strictMono h₃) = col := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · exact ⟨4, fun c ↦ Fin.elim0 (c 0 1 2 3 (by decide) (by decide) (by decide))⟩
  · obtain ⟨N, hN⟩ := exists_hypergraph_ramsey 4 C m
    refine ⟨N, fun c ↦ ?_⟩
    classical
    let cSet (T : Finset (Fin N)) : Fin C :=
      if h : T.card = 4 then
        let emb := T.orderEmbOfFin h
        c (emb 0) (emb 1) (emb 2) (emb 3)
          (emb.strictMono (by decide)) (emb.strictMono (by decide)) (emb.strictMono (by decide))
      else ⟨0, hC⟩
    obtain ⟨S, col, hS_card, hS_mono⟩ := hN cSet
    let e : Fin m ↪o Fin N := S.orderEmbOfFin hS_card
    refine ⟨e, col, fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦ ?_⟩
    let g4 : Fin 4 → Fin N := fun
      | 0 => e i₁
      | 1 => e i₂
      | 2 => e i₃
      | 3 => e i₄
    let f : Fin 4 ↪o Fin N :=
      OrderEmbedding.ofStrictMono g4 (by
        intro a b hab
        have h1' : e i₁ < e i₂ := e.strictMono h₁
        have h2' : e i₂ < e i₃ := e.strictMono h₂
        have h3' : e i₃ < e i₄ := e.strictMono h₃
        fin_cases a <;> fin_cases b <;> dsimp [g4]
        all_goals
          first
          | exact False.elim (absurd hab (by decide))
          | exact h1'
          | exact h2'
          | exact h3'
          | exact lt_trans h1' h2'
          | exact lt_trans h2' h3'
          | exact lt_trans (lt_trans h1' h2') h3')
    let T : Finset (Fin N) := Finset.univ.map f.toEmbedding
    have hT_sub : T ⊆ S := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      fin_cases k
      · exact S.orderEmbOfFin_mem hS_card i₁
      · exact S.orderEmbOfFin_mem hS_card i₂
      · exact S.orderEmbOfFin_mem hS_card i₃
      · exact S.orderEmbOfFin_mem hS_card i₄
    have hT_card : T.card = 4 := by simp [T]
    have hmono := hS_mono T hT_sub hT_card
    simp only [cSet, hT_card, ↓reduceDIte] at hmono
    -- Uniqueness of `orderEmbOfFin`: `T.orderEmbOfFin hT_card = f`.
    have hemb_eq : T.orderEmbOfFin hT_card = f := by
      have hrange : Set.range (T.orderEmbOfFin hT_card) = Set.range f := by
        rw [Finset.range_orderEmbOfFin T hT_card]
        ext x; simp [T]
      ext k
      have h1 : ∀ a : Fin 4, T.orderEmbOfFin hT_card a = f a := by
        -- Use `StrictMono` uniqueness on `Fin 4` directly!
        have hlt_imp : ∀ a : Fin 4, T.orderEmbOfFin hT_card a ≤ f a := by
          intro a
          by_contra hgt
          rw [not_le] at hgt
          -- All `b ≥ a` have `f a < emb b`, so `emb b ∈ f '' (Ioi a)` (`4 - a` items in `< 4 - a`)!
          have hsub : (Finset.univ.filter fun b : Fin 4 ↦ a ≤ b).map
                (T.orderEmbOfFin hT_card).toEmbedding ⊆
              (Finset.univ.filter fun c : Fin 4 ↦ a < c).map f.toEmbedding := by
            intro x hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
            have hmem : T.orderEmbOfFin hT_card b ∈ T := T.orderEmbOfFin_mem hT_card b
            obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hmem
            refine Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩
            have hle : a ≤ b := (Finset.mem_filter.mp hb).2
            have hfa : f a < f c := hc ▸ lt_of_lt_of_le hgt ((T.orderEmbOfFin hT_card).monotone hle)
            exact f.lt_iff_lt.mp hfa
          have hcard := Finset.card_le_card hsub
          simp only [Finset.card_map] at hcard
          fin_cases a <;> revert hcard <;> decide
        have hgt_imp : ∀ a : Fin 4, f a ≤ T.orderEmbOfFin hT_card a := by
          intro a
          by_contra hlt
          rw [not_le] at hlt
          have hsub : (Finset.univ.filter fun b : Fin 4 ↦ a ≤ b).map f.toEmbedding ⊆
              (Finset.univ.filter fun c : Fin 4 ↦ a < c).map
                (T.orderEmbOfFin hT_card).toEmbedding := by
            intro x hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
            have hmem : f b ∈ Set.range (T.orderEmbOfFin hT_card) := by
              rw [hrange]; exact ⟨b, rfl⟩
            obtain ⟨c, hc⟩ := hmem
            refine Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩
            have hle : a ≤ b := (Finset.mem_filter.mp hb).2
            have hea : T.orderEmbOfFin hT_card a < T.orderEmbOfFin hT_card c :=
              hc ▸ lt_of_lt_of_le hlt (f.monotone hle)
            exact (T.orderEmbOfFin hT_card).lt_iff_lt.mp hea
          have hcard := Finset.card_le_card hsub
          simp only [Finset.card_map] at hcard
          fin_cases a <;> revert hcard <;> decide
        exact fun a ↦ le_antisymm (hlt_imp a) (hgt_imp a)
      exact congrArg Fin.val (h1 k)
    have h0 : T.orderEmbOfFin hT_card 0 = e i₁ := by rw [hemb_eq]; rfl
    have h1 : T.orderEmbOfFin hT_card 1 = e i₂ := by rw [hemb_eq]; rfl
    have h2 : T.orderEmbOfFin hT_card 2 = e i₃ := by rw [hemb_eq]; rfl
    have h3 : T.orderEmbOfFin hT_card 3 = e i₄ := by rw [hemb_eq]; rfl
    have hfun : ∀ a₁ a₂ a₃ a₄ (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₃) (ha₃ : a₃ < a₄)
        b₁ b₂ b₃ b₄ (hb₁ : b₁ < b₂) (hb₂ : b₂ < b₃) (hb₃ : b₃ < b₄),
        a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ →
        c a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ = c b₁ b₂ b₃ b₄ hb₁ hb₂ hb₃ := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
    exact (hfun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0.symm h1.symm h2.symm h3.symm).trans hmono

/-- Erdős–Rado sunflower lemma: for all `k, m : ℕ`, there exists `N : ℕ` such that every family
`F : Fin N → Finset α` of sets of cardinality at most `k` contains an `m`-element sunflower. -/
theorem exists_sunflower (k : ℕ) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ {α : Type*} [DecidableEq α] (F : Fin N → Finset α), (∀ i, (F i).card ≤ k) →
      ∃ (I : Finset (Fin N)) (core : Finset α), I.card = m ∧
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → F i ∩ F j = core := by
  induction k with
  | zero =>
    intro m
    refine ⟨m, fun {α} _ F hF ↦ ⟨Finset.univ, ∅, by simp, fun i _ j _ _ ↦ ?_⟩⟩
    have hi : F i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hF i))
    simp [hi]
  | succ k ih =>
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, fun {_} _ _ _ ↦ ⟨∅, ∅, rfl, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩⟩
    · obtain ⟨Nk, hNk⟩ := ih m
      rcases Nat.eq_zero_or_pos Nk with hNk0 | hNk_pos
      · refine ⟨m, fun {α} _ F _ ↦ ?_⟩
        obtain ⟨I, _, hI, _⟩ := hNk (α := α) (fun i ↦ Fin.elim0 (hNk0 ▸ i))
          (fun i ↦ Fin.elim0 (hNk0 ▸ i))
        have hle := Finset.card_le_univ I
        rw [hI, Fintype.card_fin] at hle; omega
      · refine ⟨(k + 1) * m * (Nk - 1) + m + 1, fun {α} _ F hF ↦ ?_⟩
        classical
        -- Case A: at least `m` empty sets already form a sunflower with core `∅`.
        let E := Finset.univ.filter fun i ↦ F i = ∅
        by_cases hE : m ≤ E.card
        · obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hE
          refine ⟨I, ∅, hI_card, fun i hi _ _ _ ↦ ?_⟩
          have hi0 : F i = ∅ := (Finset.mem_filter.mp (hI_sub hi)).2
          simp [hi0]
        · -- Choose a maximum-cardinality pairwise-disjoint subfamily `J`.
          let disjs : Finset (Finset (Fin ((k + 1) * m * (Nk - 1) + m + 1))) :=
            Finset.univ.filter fun J ↦
              (∀ i ∈ J, F i ≠ ∅) ∧
              ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)
          have hne_disjs : disjs.Nonempty :=
            ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun _ h ↦ False.elim (Finset.notMem_empty _ h),
              fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
          obtain ⟨J, hJ_mem, hJ_max⟩ := disjs.exists_max_image Finset.card hne_disjs
          obtain ⟨_, hJ_ne, hJ_pw⟩ := Finset.mem_filter.mp hJ_mem
          by_cases hJm : m ≤ J.card
          · obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hJm
            refine ⟨I, ∅, hI_card, fun i hi j hj hne ↦ ?_⟩
            exact Finset.disjoint_iff_inter_eq_empty.mp (hJ_pw i (hI_sub hi) j (hI_sub hj) hne)
          · -- Every nonempty `F i` intersects `U := J.biUnion F`.
            let U : Finset α := J.biUnion F
            have hU_card : U.card ≤ (k + 1) * m := by
              calc U.card ≤ ∑ i ∈ J, (F i).card := Finset.card_biUnion_le
                _ ≤ ∑ _i ∈ J, (k + 1) := Finset.sum_le_sum fun i _ ↦ hF i
                _ = J.card * (k + 1) := by simp
                _ ≤ m * (k + 1) := Nat.mul_le_mul_right _ (by omega)
                _ = (k + 1) * m := Nat.mul_comm _ _
            let NE := Finset.univ.filter fun i ↦ F i ≠ ∅
            have hNE_card : U.card * (Nk - 1) + 1 ≤ NE.card := by
              have hpart : E.card + NE.card = (k + 1) * m * (Nk - 1) + m + 1 := by
                have hdisj : Disjoint E NE :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
                have hunion : E ∪ NE = Finset.univ := by
                  ext i
                  simp only [E, NE, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact iff_true_intro (em (F i = ∅))
                rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
                  Fintype.card_fin]
              have hmul : U.card * (Nk - 1) ≤ (k + 1) * m * (Nk - 1) :=
                Nat.mul_le_mul_right _ hU_card
              omega
            have hhit : ∀ i ∈ NE, ∃ x ∈ U, x ∈ F i := by
              intro i hi
              have hi_ne : F i ≠ ∅ := (Finset.mem_filter.mp hi).2
              by_cases hiJ : i ∈ J
              · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hi_ne
                exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hiJ, hx⟩, hx⟩
              · by_contra hno
                push Not at hno
                have hins_mem : insert i J ∈ disjs := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                  · intro j hj
                    rcases Finset.mem_insert.mp hj with rfl | hjJ
                    · exact hi_ne
                    · exact hJ_ne j hjJ
                  · intro a ha b hb hab
                    rcases Finset.mem_insert.mp ha with rfl | haJ <;>
                      rcases Finset.mem_insert.mp hb with rfl | hbJ
                    · exact False.elim (hab rfl)
                    · exact Finset.disjoint_left.mpr fun x hxi hxb ↦
                        hno x (Finset.mem_biUnion.mpr ⟨b, hbJ, hxb⟩) hxi
                    · exact Finset.disjoint_left.mpr fun x hxa hxi ↦
                        hno x (Finset.mem_biUnion.mpr ⟨a, haJ, hxa⟩) hxi
                    · exact hJ_pw a haJ b hbJ hab
                have hle := hJ_max (insert i J) hins_mem
                rw [Finset.card_insert_of_notMem hiJ] at hle
                omega
            -- Pigeonhole over `x ∈ U`: choose one element of `U ∩ F i` per `i ∈ NE`.
            have hsum : NE.card ≤ ∑ x ∈ U, (NE.filter fun i ↦ x ∈ F i).card := by
              have hsub : NE ⊆ U.biUnion fun x ↦ NE.filter fun i ↦ x ∈ F i := by
                intro i hi
                obtain ⟨x, hxU, hxi⟩ := hhit i hi
                exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
              exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            have hex_x : ∃ x ∈ U, Nk ≤ (NE.filter fun i ↦ x ∈ F i).card := by
              by_contra hall
              push Not at hall
              have hlt : ∑ x ∈ U, (NE.filter fun i ↦ x ∈ F i).card ≤ U.card * (Nk - 1) := by
                calc ∑ x ∈ U, (NE.filter fun i ↦ x ∈ F i).card
                    ≤ ∑ _x ∈ U, (Nk - 1) :=
                      Finset.sum_le_sum fun x hx ↦ Nat.le_sub_one_of_lt (hall x hx)
                  _ = U.card * (Nk - 1) := by simp
              omega
            obtain ⟨x, _, hx_card⟩ := hex_x
            obtain ⟨Sx, hSx_sub, hSx_card⟩ := Finset.exists_subset_card_eq hx_card
            let eSx : Fin Nk ≃ Sx := (Sx.equivFinOfCardEq hSx_card).symm
            obtain ⟨I', core', hI'_card, hI'_sf⟩ :=
              hNk (fun u ↦ (F (eSx u).1).erase x) fun u ↦ by
                have hmem : x ∈ F (eSx u).1 := (Finset.mem_filter.mp (hSx_sub (eSx u).2)).2
                have hle := hF (eSx u).1
                rw [Finset.card_erase_of_mem hmem]; omega
            let I := I'.map ⟨fun u ↦ (eSx u).1, fun _ _ h ↦ eSx.injective (Subtype.ext h)⟩
            refine ⟨I, insert x core', by rw [Finset.card_map, hI'_card], fun i hi j hj hne ↦ ?_⟩
            obtain ⟨u, huI', rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨v, hvI', rfl⟩ := Finset.mem_map.mp hj
            have huv : u ≠ v := fun h ↦ hne (by simp [h])
            have hxu : x ∈ F (eSx u).1 := (Finset.mem_filter.mp (hSx_sub (eSx u).2)).2
            have hxv : x ∈ F (eSx v).1 := (Finset.mem_filter.mp (hSx_sub (eSx v).2)).2
            have hinter := hI'_sf u huI' v hvI' huv
            change F (eSx u).1 ∩ F (eSx v).1 = insert x core'
            ext y
            by_cases hyx : y = x
            · subst hyx; simp [hxu, hxv]
            · simp only [Finset.mem_inter, Finset.mem_insert, hyx, false_or]
              have hy_iff : y ∈ (F (eSx u).1).erase x ∩ (F (eSx v).1).erase x ↔ y ∈ core' := by
                rw [hinter]
              simpa [Finset.mem_erase, hyx] using hy_iff

/-- Independent-set extraction for a partial-function conflict relation: given
`f : Fin N → Option (Fin N)`, there exists `I : Finset (Fin N)` of size `≥ N / 3` (precisely
`3 * I.card ≥ N`) such that for all distinct `i, j ∈ I`, `f i ≠ some j`. -/
theorem exists_indep_of_partialFun {N : ℕ} (f : Fin N → Option (Fin N)) :
    ∃ I : Finset (Fin N), N ≤ 3 * I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ some j := by
  classical
  -- Strong induction on the cardinality of an active set `S : Finset (Fin N)`.
  have hgen : ∀ (n : ℕ) (S : Finset (Fin N)), S.card ≤ n →
      ∃ I ⊆ S, S.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ some j := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      exact ⟨∅, Finset.empty_subset _, by simp [h0], fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | succ n ih =>
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨∅, Finset.empty_subset _, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      · -- Every directed graph of out-degree `≤ 1` has total degree `≤ 2 * |S|`, hence a vertex of
        -- in-degree `≤ 1`.
        have hin_sum : ∑ v ∈ S, (S.filter fun u ↦ f u = some v).card ≤ S.card := by
          have hsub : S.biUnion (fun v ↦ S.filter fun u ↦ f u = some v) ⊆ S := by
            intro u hu
            obtain ⟨_, _, hu'⟩ := Finset.mem_biUnion.mp hu
            exact (Finset.mem_filter.mp hu').1
          have hdisj : (S : Set (Fin N)).PairwiseDisjoint
              (fun v ↦ S.filter fun u ↦ f u = some v) := by
            intro v₁ _ v₂ _ hne
            exact Finset.disjoint_left.mpr fun u h1 h2 ↦
              hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans
                (Finset.mem_filter.mp h2).2))
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hsub
        have hex_v : ∃ v ∈ S, (S.filter fun u ↦ f u = some v).card ≤ 1 := by
          by_contra hall
          push Not at hall
          have hge : 2 * S.card ≤ ∑ v ∈ S, (S.filter fun u ↦ f u = some v).card := by
            calc 2 * S.card = ∑ _v ∈ S, 2 := by simp [mul_comm]
              _ ≤ ∑ v ∈ S, (S.filter fun u ↦ f u = some v).card :=
                Finset.sum_le_sum fun v hv ↦ hall v hv
          have hpos : 0 < S.card := hSne.card_pos
          omega
        obtain ⟨v, hvS, hv_in⟩ := hex_v
        let outS : Finset (Fin N) := match f v with | none => ∅ | some w => {w}
        let inS : Finset (Fin N) := S.filter fun u ↦ f u = some v
        let kill : Finset (Fin N) := insert v (outS ∪ inS)
        have hkill_card : kill.card ≤ 3 := by
          have hout : outS.card ≤ 1 := by dsimp [outS]; cases f v <;> simp
          have hin : inS.card ≤ 1 := hv_in
          calc kill.card ≤ (outS ∪ inS).card + 1 := Finset.card_insert_le _ _
            _ ≤ outS.card + inS.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
            _ ≤ 3 := by omega
        let S' := S \ kill
        have hS'_card : S'.card ≤ n := by
          have hsub : S' ⊆ S.erase v := by
            intro u hu
            obtain ⟨huS, huk⟩ := Finset.mem_sdiff.mp hu
            exact Finset.mem_erase.mpr ⟨fun h ↦ huk (h ▸ Finset.mem_insert_self _ _), huS⟩
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hvS)
          omega
        obtain ⟨I', hI'_sub, hI'_card, hI'_ind⟩ := ih S' hS'_card
        have hv_not_I' : v ∉ I' := fun hvI' ↦
          (Finset.mem_sdiff.mp (hI'_sub hvI')).2 (Finset.mem_insert_self _ _)
        refine ⟨insert v I', ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huI'
          · exact hvS
          · exact (Finset.mem_sdiff.mp (hI'_sub huI')).1
        · have hS_le : S.card ≤ S'.card + kill.card := by
            have := Finset.card_sdiff_add_card_inter S kill
            have hle : (S ∩ kill).card ≤ kill.card := Finset.card_le_card Finset.inter_subset_right
            dsimp [S']; omega
          rw [Finset.card_insert_of_notMem hv_not_I']
          omega
        · intro i hi j hj hne
          rcases Finset.mem_insert.mp hi with rfl | hiI' <;>
            rcases Finset.mem_insert.mp hj with rfl | hjI'
          · exact False.elim (hne rfl)
          · intro hfv
            have hjk : j ∈ kill := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by
              simp [outS, hfv]))
            exact (Finset.mem_sdiff.mp (hI'_sub hjI')).2 hjk
          · intro hfi
            have hiS : i ∈ S := (Finset.mem_sdiff.mp (hI'_sub hiI')).1
            have hik : i ∈ kill := Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hiS, hfi⟩))
            exact (Finset.mem_sdiff.mp (hI'_sub hiI')).2 hik
          · exact hI'_ind i hiI' j hjI' hne
  obtain ⟨I, _, hcard, hind⟩ := hgen N Finset.univ (by simp)
  exact ⟨I, by simpa using hcard, hind⟩

end CslibFrontier.Combinatorics
