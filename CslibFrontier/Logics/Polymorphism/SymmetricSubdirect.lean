module

public import CslibFrontier.Logics.Polymorphism.SymmetricAbsorption
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Structural Decomposition and Helly-2 Lemmas for Symmetric-Operation Algebras

This module proves Helly-number-2 intersection lemmas for ternary absorption and structural
decomposition theorems for subdirect products of finite absorption-free idempotent algebras with
symmetric operations of all positive arities.

## Main results

- `CslibFrontier.Logics.Polymorphism.helly2_ternary_absorbing`, `helly2_ternary_absorbing_finset`:
  Helly number 2 for ternary absorbing subalgebras.
- `CslibFrontier.Logics.Polymorphism.diag_inter_nonempty_of_abs3`: fixed-point intersection lemma
  for ternary absorbing subalgebras.
- `CslibFrontier.Logics.Polymorphism.subdirect_to_simple_eq_univ_or_hom`,
  `subdirect_simple_simple_eq_univ_or_equiv`: dichotomy for subdirect relations into simple
  `IsAbsFree23` algebras.
- `CslibFrontier.Logics.Polymorphism.cong_pi_simple_eq_proj`: absence of skew congruences on
  finite products of simple `IsAbsFree23` algebras.
- `CslibFrontier.Logics.Polymorphism.exists_subdirect_pi_simple_basis`,
  `subdirect_pi_simple_mem_iff`: 2-projection characterization and independent-coordinate basis for
  subdirect products of simple `IsAbsFree23` algebras.
- `CslibFrontier.Logics.Polymorphism.subdirect_alg_pi_simple_decomp`: decomposition of subdirect
  relations into a product of simple `IsAbsFree23` algebras.
- `CslibFrontier.Logics.Polymorphism.chinese_remainder_surj`: surjectivity of the product of all
  maximal-congruence quotients on a finite nonempty `IsAbsFree23` algebra.
-/

public section

namespace CslibFrontier.Logics.Polymorphism

universe u v w

/-! ### Helly Number 2 and Fixed-Point Intersection for Ternary Absorption -/

/-- Helly number 2 for ternary absorption: a finite family of `t`-absorbing subsets of `Q`
whose pairwise intersections are nonempty has nonempty total intersection. -/
theorem helly2_ternary_absorbing {α : Type u} {A : SymAlg α} {t : SymTerm 3} {Q : Set α}
    (n : ℕ) (hn : 0 < n) (F : Fin n → Set α)
    (habs : ∀ i, IsAbsorbingInBy A t (F i) Q)
    (hpair : ∀ i j : Fin n, (F i ∩ F j).Nonempty) :
    (⋂ i : Fin n, F i).Nonempty := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨a, ha, _⟩ := hpair ⟨0, by omega⟩ ⟨0, by omega⟩
      exact ⟨a, Set.mem_iInter.2 fun i ↦ by
        have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rwa [this]⟩
    · by_cases hm1 : m = 1
      · subst hm1
        obtain ⟨a, ha0, ha1⟩ := hpair ⟨0, by omega⟩ ⟨1, by omega⟩
        refine ⟨a, Set.mem_iInter.2 fun i ↦ ?_⟩
        fin_cases i
        · exact ha0
        · exact ha1
      · have hm2 : 2 ≤ m := by omega
        -- Apply IH to the three `(m)`-element subfamilies omitting `0`, `1`, and `2`
        let skip : Fin 3 → Fin m → Fin (m + 1) := fun k i ↦
          if i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
        have hsub : ∀ k : Fin 3, (⋂ i : Fin m, F (skip k i)).Nonempty := fun k ↦
          ih (by omega) (fun i ↦ F (skip k i)) (fun i ↦ habs (skip k i))
            (fun i j ↦ hpair (skip k i) (skip k j))
        obtain ⟨a₀, ha₀⟩ := hsub 0
        obtain ⟨a₁, ha₁⟩ := hsub 1
        obtain ⟨a₂, ha₂⟩ := hsub 2
        have ha₀_mem : ∀ i : Fin (m + 1), i.1 ≠ 0 → a₀ ∈ F i := by
          intro i hi
          have h := Set.mem_iInter.1 ha₀ ⟨i.1 - 1, by omega⟩
          have hidx : skip 0 ⟨i.1 - 1, by omega⟩ = i := by
            ext; simp only [skip, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]; omega
          rwa [hidx] at h
        have ha₁_mem : ∀ i : Fin (m + 1), i.1 ≠ 1 → a₁ ∈ F i := by
          intro i hi
          by_cases h0 : i.1 = 0
          · have h := Set.mem_iInter.1 ha₁ ⟨0, by omega⟩
            have hidx : skip 1 ⟨0, by omega⟩ = i := by
              ext; simp [skip, h0]
            rwa [hidx] at h
          · have h := Set.mem_iInter.1 ha₁ ⟨i.1 - 1, by omega⟩
            have hidx : skip 1 ⟨i.1 - 1, by omega⟩ = i := by
              ext
              have hge : ¬ (i.1 - 1 < 1) := by omega
              simp only [skip, Fin.val_one, hge, ↓reduceIte]; omega
            rwa [hidx] at h
        have ha₂_mem : ∀ i : Fin (m + 1), i.1 ≠ 2 → a₂ ∈ F i := by
          intro i hi
          by_cases hlt2 : i.1 < 2
          · have h := Set.mem_iInter.1 ha₂ ⟨i.1, by omega⟩
            have hidx : skip 2 ⟨i.1, by omega⟩ = i := by
              ext; simp [skip, hlt2]
            rwa [hidx] at h
          · have h := Set.mem_iInter.1 ha₂ ⟨i.1 - 1, by omega⟩
            have hidx : skip 2 ⟨i.1 - 1, by omega⟩ = i := by
              ext
              have hge : ¬ (i.1 - 1 < 2) := by omega
              simp only [skip, Fin.val_two, hge, ↓reduceIte]; omega
            rwa [hidx] at h
        have ha₀Q : a₀ ∈ Q :=
          (habs ⟨1, by omega⟩).2.2.1 (ha₀_mem ⟨1, by omega⟩ (by dsimp; omega))
        have ha₁Q : a₁ ∈ Q :=
          (habs ⟨0, by omega⟩).2.2.1 (ha₁_mem ⟨0, by omega⟩ (by dsimp; omega))
        have ha₂Q : a₂ ∈ Q :=
          (habs ⟨0, by omega⟩).2.2.1 (ha₂_mem ⟨0, by omega⟩ (by dsimp; omega))
        refine ⟨t.eval A ![a₀, a₁, a₂], Set.mem_iInter.2 fun i ↦ ?_⟩
        by_cases h0 : i.1 = 0
        · exact (habs i).2.2.2 ![a₀, a₁, a₂] 0
            (fun l ↦ by fin_cases l <;> assumption)
            (fun l hl ↦ by
              fin_cases l
              · exact (hl rfl).elim
              · exact ha₁_mem i (by omega)
              · exact ha₂_mem i (by omega))
        · by_cases h1 : i.1 = 1
          · exact (habs i).2.2.2 ![a₀, a₁, a₂] 1
              (fun l ↦ by fin_cases l <;> assumption)
              (fun l hl ↦ by
                fin_cases l
                · exact ha₀_mem i h0
                · exact (hl rfl).elim
                · exact ha₂_mem i (by omega))
          · exact (habs i).2.2.2 ![a₀, a₁, a₂] 2
              (fun l ↦ by fin_cases l <;> assumption)
              (fun l hl ↦ by
                fin_cases l
                · exact ha₀_mem i h0
                · exact ha₁_mem i h1
                · exact (hl rfl).elim)

lemma helly2_ternary_absorbing_finset {α ι : Type*} {A : SymAlg α} {t : SymTerm 3} {Q : Set α}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Set α)
    (habs : ∀ i ∈ s, IsAbsorbingInBy A t (F i) Q)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) :
    (⋂ i ∈ s, F i).Nonempty := by
  classical
  have hcard : 0 < s.card := Finset.card_pos.2 hs
  have hEq : Fintype.card {i // i ∈ s} = s.card := Fintype.card_coe s
  let e' : Fin s.card ≃ {i // i ∈ s} :=
    (Fin.castOrderIso hEq.symm).toEquiv.trans (Fintype.equivFin {i // i ∈ s}).symm
  obtain ⟨a, ha⟩ := helly2_ternary_absorbing s.card hcard (fun k ↦ F (e' k).1)
    (fun k ↦ habs (e' k).1 (e' k).2)
    (fun k₁ k₂ ↦ hpair (e' k₁).1 (e' k₁).2 (e' k₂).1 (e' k₂).2)
  refine ⟨a, ?_⟩
  simp only [Set.mem_iInter]
  intro i hi
  have := Set.mem_iInter.1 ha (e'.symm ⟨i, hi⟩)
  simpa using this

/-- Core ternary-absorption fixed-point lemma: if `P ◁_3 Q` (via `t`) with `Δ_A ⊆ Q`, `B ◁_3 A`
(via `t`) is nonempty, all powers `P^k` are nonempty, and `B` meets both projections of every
positive power `P^a`, then `diag(P) ∩ B ≠ ∅`. -/
theorem diag_inter_nonempty_of_abs3 {α : Type u} [Finite α] {A : SymAlg α} {t : SymTerm 3}
    {P Q : Set (α × α)} {B : Set α}
    (hPQ : IsAbsorbingInBy (A.prod A) t P Q)
    (hQrefl : ∀ a : α, (a, a) ∈ Q)
    (hB : IsAbsorbingBy A t B) (hBne : B.Nonempty)
    (hPpow : ∀ k : ℕ, 0 < k → (relPow P k).Nonempty)
    (hP1 : ∀ k : ℕ, 0 < k → ∃ a ∈ B, ∃ b : α, (a, b) ∈ relPow P k)
    (hP2 : ∀ k : ℕ, 0 < k → ∃ a : α, ∃ b ∈ B, (a, b) ∈ relPow P k) :
    ∃ a ∈ B, (a, a) ∈ P := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Show `(P ∩ (B × B))^k ≠ ∅` for `k = Fintype.card α`
  let k : ℕ := Fintype.card α
  have hk_pos : 0 < k := by
    obtain ⟨b₀, _⟩ := hBne
    exact Fintype.card_pos_iff.2 ⟨b₀⟩
  let W_Q : Set (Fin (k + 1) → α) :=
    {f | ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ Q}
  let W_P : Set (Fin (k + 1) → α) :=
    {f | ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P}
  have hWQ_sub : IsSubalg (SymAlg.pi (fun _ : Fin (k + 1) ↦ A)) W_Q :=
    IsSubalg.mk fun hr x hx i ↦ by
      rw [SymAlg.pi_op, SymAlg.pi_op]
      simpa [SymAlg.prod_op, Function.comp_def] using
        hPQ.2.1.op_mem hr (fun l ↦ (x l i.castSucc, x l i.succ)) (fun l ↦ hx l i)
  have hWP_abs : IsAbsorbingInBy (SymAlg.pi (fun _ : Fin (k + 1) ↦ A)) t W_P W_Q := by
    refine ⟨IsSubalg.mk fun hr x hx i ↦ by
        rw [SymAlg.pi_op, SymAlg.pi_op]
        simpa [SymAlg.prod_op, Function.comp_def] using
          hPQ.1.op_mem hr (fun l ↦ (x l i.castSucc, x l i.succ)) (fun l ↦ hx l i),
      hWQ_sub, fun f hf i ↦ hPQ.2.2.1 (hf i), ?_⟩
    intro x j hxQ hxP i
    have h := hPQ.2.2.2 (fun l ↦ (x l i.castSucc, x l i.succ)) j
      (fun l ↦ hxQ l i) (fun l hl ↦ hxP l hl i)
    simpa [SymTerm.eval_prod, SymTerm.eval_pi, Function.comp_def] using h
  -- Absorbing helper for `relPow P n ◁_3 relPow Q n`
  have hpow_abs : ∀ n : ℕ, IsAbsorbingInBy (A.prod A) t (relPow P n) (relPow Q n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨isSubalg_relPow hPQ.1 0, isSubalg_relPow hPQ.2.1 0, Set.Subset.rfl, ?_⟩
      intro x _ hxQ _
      rw [SymTerm.eval_prod]
      change t.eval A (Prod.fst ∘ x) = t.eval A (Prod.snd ∘ x)
      congr 1; funext i; exact hxQ i
    | succ n ih =>
      refine ⟨isSubalg_relPow hPQ.1 (n + 1), isSubalg_relPow hPQ.2.1 (n + 1), ?_, ?_⟩
      · rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
        exact ⟨b, ih.2.2.1 hab, hPQ.2.2.1 hbc⟩
      · intro x j hxQ hxP
        have hex : ∀ i : Fin 3, ∃ b : α,
            ((x i).1, b) ∈ relPow Q n ∧ (b, (x i).2) ∈ Q ∧
            (i ≠ j → ((x i).1, b) ∈ relPow P n ∧ (b, (x i).2) ∈ P) := by
          intro i
          by_cases hi : i = j
          · obtain ⟨b, h1, h2⟩ := hxQ i
            exact ⟨b, h1, h2, fun h ↦ (h hi).elim⟩
          · obtain ⟨b, h1, h2⟩ := hxP i hi
            exact ⟨b, ih.2.2.1 h1, hPQ.2.2.1 h2, fun _ ↦ ⟨h1, h2⟩⟩
        choose b hbQ1 hbQ2 hbP using hex
        rw [SymTerm.eval_prod]
        refine ⟨t.eval A b, ?_, ?_⟩
        · have h := ih.2.2.2 (fun i ↦ ((x i).1, b i)) j (fun i ↦ hbQ1 i)
            (fun i hi ↦ (hbP i hi).1)
          simpa [SymTerm.eval_prod, Function.comp_def] using h
        · have h := hPQ.2.2.2 (fun i ↦ (b i, (x i).2)) j (fun i ↦ hbQ2 i)
            (fun i hi ↦ (hbP i hi).2)
          simpa [SymTerm.eval_prod, Function.comp_def] using h
  have hQpow_refl : ∀ (n : ℕ) (a : α), (a, a) ∈ relPow Q n := fun n a ↦
    relPow_mono_of_refl hQrefl (Nat.zero_le n) rfl
  -- Helper: unpack `(a, b) ∈ relPow P n` into a chain `Fin (n + 1) → α`
  have hchain : ∀ (n : ℕ) {a b : α}, (a, b) ∈ relPow P n →
      ∃ f : Fin (n + 1) → α, f ⟨0, by omega⟩ = a ∧ f ⟨n, by omega⟩ = b ∧
        ∀ i : Fin n, (f i.castSucc, f i.succ) ∈ P := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have h : a = b := hab
      subst h
      exact ⟨fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro a c ⟨b, hab, hbc⟩
      obtain ⟨f, hf0, hfn, hfP⟩ := ih hab
      refine ⟨fun i ↦ if hi : i.1 ≤ n then f ⟨i.1, by omega⟩ else c, ?_, ?_, ?_⟩
      · simp only [Nat.zero_le, ↓reduceDIte]; exact hf0
      · simp
      · intro i
        by_cases hi : i.1 < n
        · have h1 : i.castSucc.1 ≤ n := by dsimp; omega
          have h2 : i.succ.1 ≤ n := by dsimp; omega
          simp only [h1, h2, ↓reduceDIte]
          exact hfP ⟨i.1, hi⟩
        · have hiEq : i.1 = n := by omega
          have h1 : i.castSucc.1 ≤ n := by dsimp; omega
          have h2 : ¬ i.succ.1 ≤ n := by dsimp; omega
          simp only [h1, h2, ↓reduceDIte]
          have hfi : f ⟨i.castSucc.1, by omega⟩ = f ⟨n, by omega⟩ := by
            congr 1; ext; dsimp; exact hiEq
          rw [hfi, hfn]
          exact hbc
  let F : Fin (k + 1) → Set (Fin (k + 1) → α) := fun j ↦ {f ∈ W_P | f j ∈ B}
  have hFabs : ∀ j : Fin (k + 1),
      IsAbsorbingInBy (SymAlg.pi (fun _ : Fin (k + 1) ↦ A)) t (F j) W_Q := by
    intro j
    refine ⟨IsSubalg.mk fun hr x hx ↦ ⟨hWP_abs.1.op_mem hr x (fun i ↦ (hx i).1), by
        rw [SymAlg.pi_op]
        exact hB.1.op_mem hr (fun i ↦ x i j) (fun i ↦ (hx i).2)⟩,
      hWQ_sub, fun f hf ↦ hWP_abs.2.2.1 hf.1, ?_⟩
    intro x l hxQ hxF
    refine ⟨hWP_abs.2.2.2 x l hxQ (fun i hi ↦ (hxF i hi).1), ?_⟩
    rw [SymTerm.eval_pi]
    exact hB.2.2.2 (fun i ↦ x i j) l (fun _ ↦ trivial) (fun i hi ↦ (hxF i hi).2)
  have hFne : ∀ j : Fin (k + 1), (F j).Nonempty := by
    intro j
    by_cases hj0 : j.1 = 0
    · obtain ⟨a, haB, b, hab⟩ := hP1 k hk_pos
      obtain ⟨f, hf0, _, hfP⟩ := hchain k hab
      refine ⟨f, hfP, ?_⟩
      have : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [this, hf0]; exact haB
    · by_cases hjk : j.1 = k
      · obtain ⟨a, b, hbB, hab⟩ := hP2 k hk_pos
        obtain ⟨f, _, hfk, hfP⟩ := hchain k hab
        refine ⟨f, hfP, ?_⟩
        have : j = ⟨k, by omega⟩ := Fin.ext hjk
        rw [this, hfk]; exact hbB
      · -- `0 < j.1 < k`: intersect `π₂(P^{j.1})`, `π₁(P^{k - j.1})`, and `B` via Helly-2!
        let S1 : Set α := {y | ∃ a, (a, y) ∈ relPow P j.1}
        let S2 : Set α := {y | ∃ c, (y, c) ∈ relPow P (k - j.1)}
        have hS1abs : IsAbsorbingBy A t S1 := by
          have h1 := hpow_abs j.1
          refine ⟨IsSubalg.mk fun {r} hr x hx ↦ ?_, isSubalg_univ A, Set.subset_univ _, ?_⟩
          · choose a ha using hx
            refine ⟨A.op r hr a, ?_⟩
            simpa [SymAlg.prod_op, Function.comp_def] using
              h1.1.op_mem hr (fun l ↦ (a l, x l)) ha
          · intro x l _ hx
            have hex : ∀ i : Fin 3, ∃ a : α, (a, x i) ∈ relPow Q j.1 ∧
                (i ≠ l → (a, x i) ∈ relPow P j.1) := by
              intro i
              by_cases hi : i = l
              · exact ⟨x i, hQpow_refl j.1 (x i), fun h ↦ (h hi).elim⟩
              · obtain ⟨a, ha⟩ := hx i hi
                exact ⟨a, h1.2.2.1 ha, fun _ ↦ ha⟩
            choose a haQ haP using hex
            refine ⟨t.eval A a, ?_⟩
            have h := h1.2.2.2 (fun i ↦ (a i, x i)) l haQ haP
            simpa [SymTerm.eval_prod, Function.comp_def] using h
        have hS2abs : IsAbsorbingBy A t S2 := by
          have h2 := hpow_abs (k - j.1)
          refine ⟨IsSubalg.mk fun {r} hr x hx ↦ ?_, isSubalg_univ A, Set.subset_univ _, ?_⟩
          · choose c hc using hx
            refine ⟨A.op r hr c, ?_⟩
            simpa [SymAlg.prod_op, Function.comp_def] using
              h2.1.op_mem hr (fun l ↦ (x l, c l)) hc
          · intro x l _ hx
            have hex : ∀ i : Fin 3, ∃ c : α, (x i, c) ∈ relPow Q (k - j.1) ∧
                (i ≠ l → (x i, c) ∈ relPow P (k - j.1)) := by
              intro i
              by_cases hi : i = l
              · exact ⟨x i, hQpow_refl (k - j.1) (x i), fun h ↦ (h hi).elim⟩
              · obtain ⟨c, hc⟩ := hx i hi
                exact ⟨c, h2.2.2.1 hc, fun _ ↦ hc⟩
            choose c hcQ hcP using hex
            refine ⟨t.eval A c, ?_⟩
            have h := h2.2.2.2 (fun i ↦ (x i, c i)) l hcQ hcP
            simpa [SymTerm.eval_prod, Function.comp_def] using h
        have hS12 : (S1 ∩ S2).Nonempty := by
          obtain ⟨⟨a, c⟩, hac⟩ := hPpow k hk_pos
          have hkEq : j.1 + (k - j.1) = k := by omega
          rw [← hkEq, ← relPow_add] at hac
          obtain ⟨y, hay, hyc⟩ := hac
          exact ⟨y, ⟨a, hay⟩, ⟨c, hyc⟩⟩
        have hS1B : (S1 ∩ B).Nonempty := by
          obtain ⟨a, y, hyB, hay⟩ := hP2 j.1 (by omega)
          exact ⟨y, ⟨a, hay⟩, hyB⟩
        have hS2B : (S2 ∩ B).Nonempty := by
          obtain ⟨y, hyB, c, hyc⟩ := hP1 (k - j.1) (by omega)
          exact ⟨y, ⟨c, hyc⟩, hyB⟩
        let G : Fin 3 → Set α := ![S1, S2, B]
        obtain ⟨y, hy⟩ := helly2_ternary_absorbing 3 (by omega) G
          (fun i ↦ by fin_cases i <;> assumption)
          (fun i₁ i₂ ↦ by
            fin_cases i₁ <;> fin_cases i₂
            · obtain ⟨x, hx, _⟩ := hS1B; exact ⟨x, hx, hx⟩
            · exact hS12
            · exact hS1B
            · obtain ⟨x, hx1, hx2⟩ := hS12; exact ⟨x, hx2, hx1⟩
            · obtain ⟨x, hx, _⟩ := hS2B; exact ⟨x, hx, hx⟩
            · exact hS2B
            · obtain ⟨x, hx1, hx2⟩ := hS1B; exact ⟨x, hx2, hx1⟩
            · obtain ⟨x, hx1, hx2⟩ := hS2B; exact ⟨x, hx2, hx1⟩
            · obtain ⟨x, hx⟩ := hBne; exact ⟨x, hx, hx⟩)
        obtain ⟨a, hay⟩ := Set.mem_iInter.1 hy 0
        obtain ⟨c, hyc⟩ := Set.mem_iInter.1 hy 1
        have hyB : y ∈ B := Set.mem_iInter.1 hy 2
        obtain ⟨f₁, _, hf₁end, hf₁P⟩ := hchain j.1 hay
        obtain ⟨f₂, hf₂0, _, hf₂P⟩ := hchain (k - j.1) hyc
        let f : Fin (k + 1) → α := fun i ↦
          if hi : i.1 ≤ j.1 then f₁ ⟨i.1, by omega⟩ else f₂ ⟨i.1 - j.1, by omega⟩
        refine ⟨f, ?_, ?_⟩
        · intro i
          by_cases hi : i.1 < j.1
          · have h1 : i.castSucc.1 ≤ j.1 := by dsimp; omega
            have h2 : i.succ.1 ≤ j.1 := by dsimp; omega
            simp only [f, h1, h2, ↓reduceDIte]
            exact hf₁P ⟨i.1, hi⟩
          · by_cases hiEq : i.1 = j.1
            · have h1 : i.castSucc.1 ≤ j.1 := by dsimp; omega
              have h2 : ¬ i.succ.1 ≤ j.1 := by dsimp; omega
              simp only [f, h1, h2, ↓reduceDIte]
              have hleft : f₁ ⟨i.castSucc.1, by omega⟩ = f₁ ⟨j.1, by omega⟩ := by
                congr 1; ext; dsimp; exact hiEq
              rw [hleft, hf₁end, ← hf₂0]
              have hright : (⟨i.succ.1 - j.1, by omega⟩ : Fin (k - j.1 + 1)) =
                  (⟨0, by omega⟩ : Fin (k - j.1)).succ := by
                ext; dsimp; omega
              rw [hright]
              exact hf₂P ⟨0, by omega⟩
            · have h1 : ¬ i.castSucc.1 ≤ j.1 := by dsimp; omega
              have h2 : ¬ i.succ.1 ≤ j.1 := by dsimp; omega
              simp only [f, h1, h2, ↓reduceDIte]
              have hr1 : (⟨i.castSucc.1 - j.1, by omega⟩ : Fin (k - j.1 + 1)) =
                  (⟨i.1 - j.1, by omega⟩ : Fin (k - j.1)).castSucc := by
                ext; dsimp
              have hr2 : (⟨i.succ.1 - j.1, by omega⟩ : Fin (k - j.1 + 1)) =
                  (⟨i.1 - j.1, by omega⟩ : Fin (k - j.1)).succ := by
                ext; dsimp; omega
              rw [hr1, hr2]
              exact hf₂P ⟨i.1 - j.1, by omega⟩
        · simp only [f, le_refl, ↓reduceDIte, hf₁end]
          exact hyB
  have hFpair : ∀ j₁ j₂ : Fin (k + 1), (F j₁ ∩ F j₂).Nonempty := by
    intro j₁ j₂
    obtain ⟨u, huP, huB⟩ := hFne j₁
    obtain ⟨v, hvP, hvB⟩ := hFne j₂
    obtain ⟨b₀, hb₀⟩ := hBne
    let w : Fin (k + 1) → α := fun _ ↦ b₀
    have hwQ : w ∈ W_Q := fun _ ↦ hQrefl b₀
    have hWP : t.eval (SymAlg.pi (fun _ : Fin (k + 1) ↦ A)) ![u, v, w] ∈ W_P :=
      hWP_abs.2.2.2 ![u, v, w] 2
        (fun l ↦ match l with | 0 => hWP_abs.2.2.1 huP | 1 => hWP_abs.2.2.1 hvP | 2 => hwQ)
        (fun l hl ↦ match l with | 0 => huP | 1 => hvP | 2 => (hl rfl).elim)
    refine ⟨t.eval (SymAlg.pi (fun _ : Fin (k + 1) ↦ A)) ![u, v, w], ⟨hWP, ?_⟩, ⟨hWP, ?_⟩⟩
    · rw [SymTerm.eval_pi]
      exact hB.2.2.2 (fun l ↦ ![u, v, w] l j₁) 1 (fun _ ↦ trivial)
        (fun l hl ↦ match l with | 0 => huB | 1 => (hl rfl).elim | 2 => hb₀)
    · rw [SymTerm.eval_pi]
      exact hB.2.2.2 (fun l ↦ ![u, v, w] l j₂) 0 (fun _ ↦ trivial)
        (fun l hl ↦ match l with | 0 => (hl rfl).elim | 1 => hvB | 2 => hb₀)
  obtain ⟨f, hf⟩ := helly2_ternary_absorbing (k + 1) (by omega) F hFabs hFpair
  have hfP : ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P := (Set.mem_iInter.1 hf ⟨0, by omega⟩).1
  have hfB : ∀ i : Fin (k + 1), f i ∈ B := fun i ↦ (Set.mem_iInter.1 hf i).2
  have hltCard : Fintype.card α < Fintype.card (Fin (k + 1)) := by simp [k]
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hltCard
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hEq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm)
  let m : ℕ := j.1 - i.1
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let cyc : Fin m → α := fun t ↦ f ⟨i.1 + t.1, by omega⟩
  let shift : Equiv.Perm (Fin m) :=
    { toFun := fun t ↦ ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun t ↦ ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun t ↦ by
        ext; dsimp
        by_cases h1 : t.1 + 1 < m
        · have hm1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt h1
          rw [hm1]
          have : t.1 + 1 + m - 1 = t.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
        · have ht : t.1 + 1 = m := by omega
          rw [ht, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun t ↦ by
        ext; dsimp
        by_cases h0 : t.1 = 0
        · rw [h0, Nat.zero_add]
          have hm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h1 : m - 1 + 1 = m := by omega
          rw [h1, Nat.mod_self]
        · have h1 : t.1 + m - 1 = (t.1 - 1) + m := by omega
          rw [h1, Nat.add_mod_right]
          have hm1 : (t.1 - 1) % m = t.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h2 : t.1 - 1 + 1 = t.1 := by omega
          rw [h2, Nat.mod_eq_of_lt t.2] }
  have hedge : ∀ r : Fin m, (cyc r, cyc (shift r)) ∈ P := by
    intro r
    have hstep := hfP ⟨i.1 + r.1, by omega⟩
    by_cases h1 : r.1 + 1 < m
    · have hs : (shift r).1 = r.1 + 1 := Nat.mod_eq_of_lt h1
      have hidx : (⟨i.1 + (shift r).1, by omega⟩ : Fin (k + 1)) =
          (⟨i.1 + r.1, by omega⟩ : Fin k).succ := by ext; dsimp [hs]; omega
      change (f ⟨i.1 + r.1, by omega⟩, f ⟨i.1 + (shift r).1, by omega⟩) ∈ P
      rw [hidx]
      exact hstep
    · have ht : r.1 + 1 = m := by omega
      have hs : (shift r).1 = 0 := by simp [shift, ht]
      have hsucc : (⟨i.1 + r.1, by omega⟩ : Fin k).succ = j := by ext; dsimp; omega
      have hcyc0 : cyc (shift r) = f i := by simp only [cyc, hs, Nat.add_zero]
      rw [hcyc0, hEq, ← hsucc]
      exact hstep
  refine ⟨A.op m hm cyc, hB.1.op_mem hm cyc (fun r ↦ hfB _), ?_⟩
  have hprod := hPQ.1.op_mem hm (fun r ↦ (cyc r, cyc (shift r))) hedge
  rw [SymAlg.prod_op] at hprod
  change (A.op m hm cyc, A.op m hm (cyc ∘ shift)) ∈ P at hprod
  rwa [A.op_perm] at hprod

/-! ### Subdirect Relations into Simple `IsAbsFree23` Algebras -/

/-- A subdirect subalgebra `R ⊆ α × β` from an `IsAbsFree23` algebra `A` to a simple
`IsAbsFree23` algebra `B` is either `Set.univ` or the graph of a surjective homomorphism. -/
theorem subdirect_to_simple_eq_univ_or_hom {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    (hBsimp : SymCong.IsSimple B) {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) :
    R = Set.univ ∨ ∃ f : SymHom A B, Function.Surjective f.toFun ∧
      ∀ a b, (a, b) ∈ R ↔ f.toFun a = b := by
  classical
  let η := linkedCongR hR hSub
  rcases hBsimp.2 η with hbot | htop
  · right
    have hfun : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := by
      intro a b₁ b₂ h₁ h₂
      have hη : η.r b₁ b₂ :=
        (linkedCongL_iff_linkedCongR hR hSub h₁ h₂).1 ((linkedCongL hR hSub).refl a)
      rw [hbot, SymCong.bot_r] at hη
      exact hη
    let fFun : α → β := fun a ↦ Classical.choose (hSub.1 a)
    have hfR : ∀ a, (a, fFun a) ∈ R := fun a ↦ Classical.choose_spec (hSub.1 a)
    let f : SymHom A B :=
      { toFun := fFun
        map_op := fun {r} hr x ↦ by
          have hmem := hR.op_mem hr (fun i ↦ (x i, fFun (x i))) (fun i ↦ hfR (x i))
          rw [SymAlg.prod_op] at hmem
          exact hfun (A.op r hr x) (fFun (A.op r hr x)) (B.op r hr (fFun ∘ x))
            (hfR _) hmem }
    refine ⟨f, ?_, ?_⟩
    · intro b
      obtain ⟨a, hab⟩ := hSub.2 b
      exact ⟨a, hfun a (fFun a) b (hfR a) hab⟩
    · intro a b
      constructor
      · intro hab; exact hfun a (fFun a) b (hfR a) hab
      · rintro rfl; exact hfR a
  · left
    have hLtop : linkedCongL hR hSub = SymCong.top A := by
      ext a₁ a₂
      rw [SymCong.top_r]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨b₁, hb₁⟩ := hSub.1 a₁
      obtain ⟨b₂, hb₂⟩ := hSub.1 a₂
      have hη : η.r b₁ b₂ := by rw [htop, SymCong.top_r]; trivial
      exact (linkedCongL_iff_linkedCongR hR hSub hb₁ hb₂).2 hη
    exact subdirect_linked_eq_univ hA hB hR hSub
      ((linkedCongL_top_iff_isLinked hR hSub).1 hLtop)

/-- A proper subdirect subalgebra `R ⊆ α × β` of two simple `IsAbsFree23` algebras is the graph
of a bijective homomorphism. -/
theorem subdirect_simple_simple_eq_univ_or_equiv {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hAsimp : SymCong.IsSimple A)
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B) {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) :
    R = Set.univ ∨ ∃ f : SymHom A B, Function.Bijective f.toFun ∧
      ∀ a b, (a, b) ∈ R ↔ f.toFun a = b := by
  rcases subdirect_to_simple_eq_univ_or_hom hA hB hBsimp hR hSub with hU | ⟨f, hsurj, hgraph⟩
  · exact Or.inl hU
  · right
    refine ⟨f, ⟨?_, hsurj⟩, hgraph⟩
    rcases hAsimp.2 (SymCong.ker f) with hbot | htop
    · intro a₁ a₂ hEq
      have hker : (SymCong.ker f).r a₁ a₂ := (SymCong.ker_r f a₁ a₂).2 hEq
      rw [hbot, SymCong.bot_r] at hker
      exact hker
    · exfalso
      obtain ⟨b₁, b₂, hne⟩ := hBsimp.1
      obtain ⟨a₁, rfl⟩ := hsurj b₁
      obtain ⟨a₂, rfl⟩ := hsurj b₂
      have hker : (SymCong.ker f).r a₁ a₂ := by rw [htop, SymCong.top_r]; trivial
      exact hne ((SymCong.ker_r f a₁ a₂).1 hker)

/-! ### No Skew Congruences on Finite Products of Simple `IsAbsFree23` Algebras -/

/-- Every congruence on the product of two simple `IsAbsFree23` algebras is a coordinate
projection congruence (`bot`, `top`, left projection, or right projection). -/
theorem cong_prod_simple_eq_proj {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β}
    (hA : IsAbsFree23 A) (hAsimp : SymCong.IsSimple A)
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B)
    (θ : SymCong (A.prod B)) :
    θ = SymCong.bot (A.prod B) ∨ θ = SymCong.top (A.prod B) ∨
      (∀ p q, θ.r p q ↔ p.1 = q.1) ∨ (∀ p q, θ.r p q ↔ p.2 = q.2) := by
  classical
  obtain ⟨a₀, _, _⟩ := hAsimp.1
  obtain ⟨b₀, _, _⟩ := hBsimp.1
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  -- Left slice congruence at fixed `b`
  let sliceL (b : β) : SymCong A :=
    { r := fun a₁ a₂ ↦ θ.r (a₁, b) (a₂, b)
      refl := fun a ↦ θ.refl (a, b)
      symm := fun h ↦ θ.symm h
      trans := fun h₁ h₂ ↦ θ.trans h₁ h₂
      op_rel := fun {r} hr x y h ↦ by
        have h' := θ.op_rel hr (fun i ↦ (x i, b)) (fun i ↦ (y i, b)) h
        rw [SymAlg.prod_op, SymAlg.prod_op] at h'
        change θ.r (A.op r hr x, B.op r hr (fun _ ↦ b))
          (A.op r hr y, B.op r hr (fun _ ↦ b)) at h'
        rwa [B.op_idem] at h' }
  let sliceR (a : α) : SymCong B :=
    { r := fun b₁ b₂ ↦ θ.r (a, b₁) (a, b₂)
      refl := fun b ↦ θ.refl (a, b)
      symm := fun h ↦ θ.symm h
      trans := fun h₁ h₂ ↦ θ.trans h₁ h₂
      op_rel := fun {r} hr x y h ↦ by
        have h' := θ.op_rel hr (fun i ↦ (a, x i)) (fun i ↦ (a, y i)) h
        rw [SymAlg.prod_op, SymAlg.prod_op] at h'
        change θ.r (A.op r hr (fun _ ↦ a), B.op r hr x)
          (A.op r hr (fun _ ↦ a), B.op r hr y) at h'
        rwa [A.op_idem] at h' }
  let U : Set β := {b | ∀ a₁ a₂ : α, θ.r (a₁, b) (a₂, b)}
  let V : Set α := {a | ∀ b₁ b₂ : β, θ.r (a, b₁) (a, b₂)}
  by_cases hU : U = Set.univ
  · have hAllL : ∀ a₁ a₂ b, θ.r (a₁, b) (a₂, b) := fun a₁ a₂ b ↦ by
      have hb : b ∈ U := by rw [hU]; trivial
      exact hb a₁ a₂
    rcases hBsimp.2 (sliceR a₀) with hbot | htop
    · right; right; right
      intro p q
      constructor
      · intro hpq
        have h0 : (sliceR a₀).r p.2 q.2 :=
          θ.trans (hAllL a₀ p.1 p.2) (θ.trans hpq (hAllL q.1 a₀ q.2))
        rw [hbot, SymCong.bot_r] at h0
        exact h0
      · intro hEq
        have : q = (q.1, p.2) := Prod.ext rfl hEq.symm
        rw [this]
        exact hAllL p.1 q.1 p.2
    · right; left
      ext p q
      rw [SymCong.top_r]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have h0 : (sliceR a₀).r p.2 q.2 := by rw [htop, SymCong.top_r]; trivial
      exact θ.trans (hAllL p.1 a₀ p.2) (θ.trans h0 (hAllL a₀ q.1 q.2))
  · have hUempty : ∀ b : β, ∀ a₁ a₂ : α, θ.r (a₁, b) (a₂, b) → a₁ = a₂ := by
      have hUnotNe : ¬ U.Nonempty := by
        intro hUne
        let L : Set (β × (α × α)) := {p | θ.r (p.2.1, p.1) (p.2.2, p.1)}
        have hLsub : IsSubalg (B.prod (A.prod A)) L := IsSubalg.mk fun {r} hr x hx ↦ by
          rw [SymAlg.prod_op, SymAlg.prod_op]
          have h' := θ.op_rel hr (fun i ↦ ((x i).2.1, (x i).1))
            (fun i ↦ ((x i).2.2, (x i).1)) hx
          rw [SymAlg.prod_op, SymAlg.prod_op] at h'
          exact h'
        have hL1 : ∀ b : β, ∃ p : α × α, (b, p) ∈ L := fun b ↦ ⟨(a₀, a₀), θ.refl (a₀, b)⟩
        have hcenter : {b : β | ∀ p : α × α, (b, p) ∈ L} = U := by
          ext b; simp [L, U]
        have habs : IsAbsorbing B 3 U := by
          rw [← hcenter]
          exact left_center_ternary_absorbing_of_no_binabs (hA.prod hA).isBinAbsFree hLsub hL1
            (by rwa [hcenter]) (by rwa [hcenter])
        exact hB 3 (Or.inr rfl) U hUne hU habs
      intro b a₁ a₂ h
      rcases hAsimp.2 (sliceL b) with hbot | htop
      · rw [← SymCong.bot_r (A := A), ← hbot]; exact h
      · exfalso
        apply hUnotNe
        refine ⟨b, fun x y ↦ ?_⟩
        have : (sliceL b).r x y := by rw [htop, SymCong.top_r]; trivial
        exact this
    by_cases hV : V = Set.univ
    · have hAllR : ∀ a b₁ b₂, θ.r (a, b₁) (a, b₂) := fun a b₁ b₂ ↦ by
        have ha : a ∈ V := by rw [hV]; trivial
        exact ha b₁ b₂
      rcases hAsimp.2 (sliceL b₀) with hbot | htop
      · right; right; left
        intro p q
        constructor
        · intro hpq
          have h0 : (sliceL b₀).r p.1 q.1 :=
            θ.trans (hAllR p.1 b₀ p.2) (θ.trans hpq (hAllR q.1 q.2 b₀))
          rw [hbot, SymCong.bot_r] at h0
          exact h0
        · intro hEq
          have : q = (p.1, q.2) := Prod.ext hEq.symm rfl
          rw [this]
          exact hAllR p.1 p.2 q.2
      · right; left
        ext p q
        rw [SymCong.top_r]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        have h0 : (sliceL b₀).r p.1 q.1 := by rw [htop, SymCong.top_r]; trivial
        exact θ.trans (hAllR p.1 p.2 b₀) (θ.trans h0 (hAllR q.1 b₀ q.2))
    · have hVempty : ∀ a : α, ∀ b₁ b₂ : β, θ.r (a, b₁) (a, b₂) → b₁ = b₂ := by
        have hVnotNe : ¬ V.Nonempty := by
          intro hVne
          let L : Set (α × (β × β)) := {p | θ.r (p.1, p.2.1) (p.1, p.2.2)}
          have hLsub : IsSubalg (A.prod (B.prod B)) L := IsSubalg.mk fun {r} hr x hx ↦ by
            rw [SymAlg.prod_op, SymAlg.prod_op]
            have h' := θ.op_rel hr (fun i ↦ ((x i).1, (x i).2.1))
              (fun i ↦ ((x i).1, (x i).2.2)) hx
            rw [SymAlg.prod_op, SymAlg.prod_op] at h'
            exact h'
          have hL1 : ∀ a : α, ∃ p : β × β, (a, p) ∈ L := fun a ↦ ⟨(b₀, b₀), θ.refl (a, b₀)⟩
          have hcenter : {a : α | ∀ p : β × β, (a, p) ∈ L} = V := by
            ext a; simp [L, V]
          have habs : IsAbsorbing A 3 V := by
            rw [← hcenter]
            exact left_center_ternary_absorbing_of_no_binabs (hB.prod hB).isBinAbsFree hLsub hL1
              (by rwa [hcenter]) (by rwa [hcenter])
          exact hA 3 (Or.inr rfl) V hVne hV habs
        intro a b₁ b₂ h
        rcases hBsimp.2 (sliceR a) with hbot | htop
        · rw [← SymCong.bot_r (A := B), ← hbot]; exact h
        · exfalso
          apply hVnotNe
          refine ⟨a, fun x y ↦ ?_⟩
          have : (sliceR a).r x y := by rw [htop, SymCong.top_r]; trivial
          exact this
      -- Both slices are cancellative: check linkedness of `M ⊆ β × (A×B)/θ` and `M' ⊆ α × (A×B)/θ`
      have : Finite (Quotient θ.toSetoid) := Finite.of_surjective θ.mkHom.toFun θ.mkHom_surjective
      have hC_abs : IsAbsFree23 θ.quotAlg := (hA.prod hB).of_surj θ.mkHom θ.mkHom_surjective
      let M : Set (β × Quotient θ.toSetoid) := {p | ∃ a : α, θ.mkHom.toFun (a, p.1) = p.2}
      have hMsub : IsSubalg (B.prod θ.quotAlg) M := IsSubalg.mk fun {r} hr x hx ↦ by
        choose a ha using hx
        rw [SymAlg.prod_op]
        refine ⟨A.op r hr a, ?_⟩
        have hmap := θ.mkHom.map_op hr (fun i ↦ (a i, (x i).1))
        rw [SymAlg.prod_op] at hmap
        change θ.mkHom.toFun (A.op r hr a, B.op r hr (Prod.fst ∘ x)) =
          θ.quotAlg.op r hr (fun i ↦ θ.mkHom.toFun (a i, (x i).1)) at hmap
        rw [hmap]
        congr 1; funext i; exact ha i
      have hMdir : IsSubdirect M :=
        ⟨fun b ↦ ⟨θ.mkHom.toFun (a₀, b), a₀, rfl⟩,
         fun c ↦ let ⟨⟨a, b⟩, hab⟩ := θ.mkHom_surjective c; ⟨b, a, hab⟩⟩
      let M' : Set (α × Quotient θ.toSetoid) := {p | ∃ b : β, θ.mkHom.toFun (p.1, b) = p.2}
      have hM'sub : IsSubalg (A.prod θ.quotAlg) M' := IsSubalg.mk fun {r} hr x hx ↦ by
        choose b hb using hx
        rw [SymAlg.prod_op]
        refine ⟨B.op r hr b, ?_⟩
        have hmap := θ.mkHom.map_op hr (fun i ↦ ((x i).1, b i))
        rw [SymAlg.prod_op] at hmap
        change θ.mkHom.toFun (A.op r hr (Prod.fst ∘ x), B.op r hr b) =
          θ.quotAlg.op r hr (fun i ↦ θ.mkHom.toFun ((x i).1, b i)) at hmap
        rw [hmap]
        congr 1; funext i; exact hb i
      have hM'dir : IsSubdirect M' :=
        ⟨fun a ↦ ⟨θ.mkHom.toFun (a, b₀), b₀, rfl⟩,
         fun c ↦ let ⟨⟨a, b⟩, hab⟩ := θ.mkHom_surjective c; ⟨a, b, hab⟩⟩
      rcases hBsimp.2 (linkedCongL hMsub hMdir) with hMbot | hMtop
      · left
        ext p q
        rw [SymCong.bot_r]
        refine ⟨fun hpq ↦ ?_, fun h ↦ h ▸ θ.refl p⟩
        have hq : θ.mkHom.toFun p = θ.mkHom.toFun q := (θ.mkHom_eq_iff).2 hpq
        have hrel : (linkedCongL hMsub hMdir).r p.2 q.2 := (linkedCongL_r hMsub hMdir p.2 q.2).2
          ⟨1, ⟨p.2, rfl, ⟨θ.mkHom.toFun p, ⟨p.1, rfl⟩, ⟨q.1, hq.symm⟩⟩⟩⟩
        rw [hMbot, SymCong.bot_r] at hrel
        have hpq' : θ.r (p.1, p.2) (q.1, p.2) := by
          change θ.r p (q.1, p.2); rwa [hrel]
        exact Prod.ext (hUempty p.2 p.1 q.1 hpq') hrel
      · rcases hAsimp.2 (linkedCongL hM'sub hM'dir) with hM'bot | hM'top
        · left
          ext p q
          rw [SymCong.bot_r]
          refine ⟨fun hpq ↦ ?_, fun h ↦ h ▸ θ.refl p⟩
          have hq : θ.mkHom.toFun p = θ.mkHom.toFun q := (θ.mkHom_eq_iff).2 hpq
          have hrel : (linkedCongL hM'sub hM'dir).r p.1 q.1 :=
            (linkedCongL_r hM'sub hM'dir p.1 q.1).2
              ⟨1, ⟨p.1, rfl, ⟨θ.mkHom.toFun p, ⟨p.2, rfl⟩, ⟨q.2, hq.symm⟩⟩⟩⟩
          rw [hM'bot, SymCong.bot_r] at hrel
          have hpq' : θ.r (p.1, p.2) (p.1, q.2) := by
            change θ.r p (p.1, q.2); rwa [hrel]
          exact Prod.ext hrel (hVempty p.1 p.2 q.2 hpq')
        · have hMuniv : M = Set.univ := subdirect_linked_eq_univ hB hC_abs hMsub hMdir
            ((linkedCongL_top_iff_isLinked hMsub hMdir).1 hMtop)
          have hM'univ : M' = Set.univ := subdirect_linked_eq_univ hA hC_abs hM'sub hM'dir
            ((linkedCongL_top_iff_isLinked hM'sub hM'dir).1 hM'top)
          have hleft : ∀ a : α, Function.Bijective (fun b ↦ θ.mkHom.toFun (a, b)) := by
            intro a
            refine ⟨fun b₁ b₂ hEq ↦ hVempty a b₁ b₂ ((θ.mkHom_eq_iff).1 hEq), fun c ↦ ?_⟩
            have hc : (a, c) ∈ M' := by rw [hM'univ]; trivial
            exact hc
          have hright : ∀ b : β, Function.Bijective (fun a ↦ θ.mkHom.toFun (a, b)) := by
            intro b
            refine ⟨fun a₁ a₂ hEq ↦ hUempty b a₁ a₂ ((θ.mkHom_eq_iff).1 hEq), fun c ↦ ?_⟩
            have hc : (b, c) ∈ M := by rw [hMuniv]; trivial
            exact hc
          have hsub : Subsingleton (Quotient θ.toSetoid) :=
            subsingleton_of_quasigroup θ.mkHom hleft hright
          right; left
          ext p q
          rw [SymCong.top_r]
          exact ⟨fun _ ↦ trivial, fun _ ↦ (θ.mkHom_eq_iff).1 (Subsingleton.elim _ _)⟩

private lemma cong_pi_simple_fin_eq_proj : ∀ (m : ℕ) {β : Fin m → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)},
    (∀ i, IsAbsFree23 (F i)) → (∀ i, SymCong.IsSimple (F i)) →
    ∀ (θ : SymCong (SymAlg.pi F)),
      ∃ K : Set (Fin m), ∀ u v : ∀ i, β i, θ.r u v ↔ ∀ i ∈ K, u i = v i
  | 0, _, _, _, _, _, θ => ⟨∅, fun u v ↦ by
      have : u = v := funext fun i ↦ Fin.elim0 i
      subst this
      exact ⟨fun _ _ h ↦ h.elim, fun _ ↦ θ.refl _⟩⟩
  | n + 1, β, _, F, hF, hFsimp, θ => by
    classical
    have hNonempty : ∀ i : Fin (n + 1), Nonempty (β i) := fun i ↦
      let ⟨a, _, _⟩ := (hFsimp i).1; ⟨a⟩
    let pick : ∀ i : Fin (n + 1), β i := fun i ↦ Classical.arbitrary (β i)
    -- Check if some coordinate `i₀` has a nontrivial fiber in `θ`
    by_cases hign : ∃ (i₀ : Fin (n + 1)) (u v : ∀ i, β i),
        (∀ i ≠ i₀, u i = v i) ∧ u i₀ ≠ v i₀ ∧ θ.r u v
    · obtain ⟨i₀, u₀, v₀, hagree, hne, hθuv⟩ := hign
      let β' : Fin n → Type v := fun j ↦ β (i₀.succAbove j)
      let F' : ∀ j : Fin n, SymAlg (β' j) := fun j ↦ F (i₀.succAbove j)
      let Q := SymAlg.pi F'
      have hQ : IsAbsFree23 Q := IsAbsFree23.pi (fun j ↦ hF (i₀.succAbove j))
      have hins_op : ∀ {r : ℕ} (hr : 0 < r) (a : Fin r → β i₀) (q : Fin r → ∀ j, β' j),
          i₀.insertNth ((F i₀).op r hr a) (Q.op r hr q) =
            (SymAlg.pi F).op r hr (fun l ↦ i₀.insertNth (a l) (q l)) := by
        intro r hr a q
        funext i
        refine i₀.succAboveCases ?_ ?_ i
        · simp [Fin.insertNth_apply_same, SymAlg.pi_op]
        · intro j; simp [Q, F', Fin.insertNth_apply_succAbove, SymAlg.pi_op]
      let slice (q : ∀ j, β' j) : SymCong (F i₀) :=
        { r := fun a₁ a₂ ↦ θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q)
          refl := fun a ↦ θ.refl _
          symm := fun h ↦ θ.symm h
          trans := fun h₁ h₂ ↦ θ.trans h₁ h₂
          op_rel := fun {r} hr x y h ↦ by
            have h' := θ.op_rel hr (fun l ↦ i₀.insertNth (x l) q)
              (fun l ↦ i₀.insertNth (y l) q) h
            rw [← hins_op hr x (fun _ ↦ q), ← hins_op hr y (fun _ ↦ q), Q.op_idem] at h'
            exact h' }
      let U : Set (∀ j, β' j) := {q | ∀ a₁ a₂ : β i₀, θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q)}
      have hUne : U.Nonempty := by
        let q₀ : ∀ j, β' j := i₀.removeNth u₀
        have hu₀ : i₀.insertNth (u₀ i₀) q₀ = u₀ := i₀.insertNth_self_removeNth u₀
        have hv₀ : i₀.insertNth (v₀ i₀) q₀ = v₀ := by
          have hrem : i₀.removeNth v₀ = q₀ := by
            funext j
            exact (hagree (i₀.succAbove j) (i₀.succAbove_ne j)).symm
          rw [← hrem, i₀.insertNth_self_removeNth]
        have hneBot : slice q₀ ≠ SymCong.bot (F i₀) := by
          intro hbot
          have : (slice q₀).r (u₀ i₀) (v₀ i₀) := by
            change θ.r (i₀.insertNth (u₀ i₀) q₀) (i₀.insertNth (v₀ i₀) q₀)
            rwa [hu₀, hv₀]
          rw [hbot, SymCong.bot_r] at this
          exact hne this
        have htop : slice q₀ = SymCong.top (F i₀) :=
          ((hFsimp i₀).2 (slice q₀)).resolve_left hneBot
        refine ⟨q₀, fun a₁ a₂ ↦ ?_⟩
        have : (slice q₀).r a₁ a₂ := by rw [htop, SymCong.top_r]; trivial
        exact this
      have hUuniv : U = Set.univ := by
        by_contra hUneU
        let L : Set ((∀ j, β' j) × (β i₀ × β i₀)) :=
          {p | θ.r (i₀.insertNth p.2.1 p.1) (i₀.insertNth p.2.2 p.1)}
        have hLsub : IsSubalg (Q.prod ((F i₀).prod (F i₀))) L := IsSubalg.mk fun {r} hr x hx ↦ by
          rw [SymAlg.prod_op, SymAlg.prod_op]
          change θ.r (i₀.insertNth ((F i₀).op r hr (fun l ↦ (x l).2.1)) (Q.op r hr (Prod.fst ∘ x)))
            (i₀.insertNth ((F i₀).op r hr (fun l ↦ (x l).2.2)) (Q.op r hr (Prod.fst ∘ x)))
          rw [hins_op, hins_op]
          exact θ.op_rel hr (fun l ↦ i₀.insertNth (x l).2.1 (x l).1)
            (fun l ↦ i₀.insertNth (x l).2.2 (x l).1) hx
        have hL1 : ∀ q : ∀ j, β' j, ∃ p : β i₀ × β i₀, (q, p) ∈ L :=
          fun q ↦ ⟨(pick i₀, pick i₀), θ.refl _⟩
        have hcenter : {q : ∀ j, β' j | ∀ p : β i₀ × β i₀, (q, p) ∈ L} = U := by
          ext q; simp [L, U]
        have habs : IsAbsorbing Q 3 U := by
          rw [← hcenter]
          exact left_center_ternary_absorbing_of_no_binabs ((hF i₀).prod (hF i₀)).isBinAbsFree
            hLsub hL1 (by rwa [hcenter]) (by rwa [hcenter])
        exact hQ 3 (Or.inr rfl) U hUne hUneU habs
      -- Coordinate `i₀` is completely ignored by `θ`: pull back to `Q` and apply IH
      let insHom : SymHom Q (SymAlg.pi F) :=
        { toFun := fun q ↦ i₀.insertNth (pick i₀) q
          map_op := fun {r} hr x ↦ by
            have h := hins_op hr (fun _ ↦ pick i₀) x
            rwa [(F i₀).op_idem] at h }
      let θ' : SymCong Q := SymCong.comap insHom θ
      obtain ⟨K', hK'⟩ := cong_pi_simple_fin_eq_proj n (fun j ↦ hF (i₀.succAbove j))
        (fun j ↦ hFsimp (i₀.succAbove j)) θ'
      refine ⟨i₀.succAbove '' K', fun u v ↦ ?_⟩
      have hignAll : ∀ (a₁ a₂ : β i₀) (q : ∀ j, β' j),
          θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q) := fun a₁ a₂ q ↦ by
        have hq : q ∈ U := by rw [hUuniv]; trivial
        exact hq a₁ a₂
      have hu : θ.r u (insHom.toFun (i₀.removeNth u)) := by
        conv_lhs => rw [← i₀.insertNth_self_removeNth u]
        exact hignAll (u i₀) (pick i₀) (i₀.removeNth u)
      have hv : θ.r v (insHom.toFun (i₀.removeNth v)) := by
        conv_lhs => rw [← i₀.insertNth_self_removeNth v]
        exact hignAll (v i₀) (pick i₀) (i₀.removeNth v)
      have hiff : θ.r u v ↔ θ'.r (i₀.removeNth u) (i₀.removeNth v) := by
        rw [SymCong.comap_r]
        exact ⟨fun h ↦ θ.trans (θ.symm hu) (θ.trans h hv),
          fun h ↦ θ.trans hu (θ.trans h (θ.symm hv))⟩
      rw [hiff, hK']
      constructor
      · rintro h _ ⟨j, hj, rfl⟩; exact h j hj
      · intro h j hj; exact h (i₀.succAbove j) ⟨j, hj, rfl⟩
    · -- Cancellative in every coordinate: prove `θ = bot` (`K = Set.univ`)
      push Not at hign
      have hcanc : ∀ (i₀ : Fin (n + 1)) (u v : ∀ i, β i),
          (∀ i ≠ i₀, u i = v i) → θ.r u v → u i₀ = v i₀ := by
        intro i₀ u v hagree huv
        by_contra hne
        exact hign i₀ u v hagree hne huv
      cases n with
      | zero =>
        refine ⟨Set.univ, fun u v ↦ ⟨fun huv i _ ↦ ?_, fun h ↦ by
          have : u = v := funext fun i ↦ h i trivial
          subst this; exact θ.refl _⟩⟩
        exact hcanc i u v (fun j hj ↦ (hj (Fin.ext (by omega))).elim) huv
      | succ m =>
        -- Split `Fin (m + 2)` into coord `0` (`A := F 0`) and coords `Fin (m + 1)` (`Q`)
        let βQ : Fin (m + 1) → Type v := fun j ↦ β j.succ
        let FQ : ∀ j : Fin (m + 1), SymAlg (βQ j) := fun j ↦ F j.succ
        let Q := SymAlg.pi FQ
        have hQ : IsAbsFree23 Q := IsAbsFree23.pi (fun j ↦ hF j.succ)
        have : Finite (Quotient θ.toSetoid) :=
          Finite.of_surjective θ.mkHom.toFun θ.mkHom_surjective
        have hC_abs : IsAbsFree23 θ.quotAlg :=
          (IsAbsFree23.pi hF).of_surj θ.mkHom θ.mkHom_surjective
        have hcons_op : ∀ {r : ℕ} (hr : 0 < r) (a : Fin r → β 0) (q : Fin r → ∀ j, βQ j),
            Fin.cons ((F 0).op r hr a) (Q.op r hr q) =
              (SymAlg.pi F).op r hr (fun l ↦ Fin.cons (a l) (q l)) := by
          intro r hr a q
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [SymAlg.pi_op]
          · intro j; simp [Q, FQ, SymAlg.pi_op]
        let M : Set ((∀ j, βQ j) × Quotient θ.toSetoid) :=
          {p | ∃ a : β 0, θ.mkHom.toFun (Fin.cons a p.1) = p.2}
        have hMsub : IsSubalg (Q.prod θ.quotAlg) M := IsSubalg.mk fun {r} hr x hx ↦ by
          choose a ha using hx
          rw [SymAlg.prod_op]
          refine ⟨(F 0).op r hr a, ?_⟩
          dsimp only
          rw [hcons_op hr a (Prod.fst ∘ x), θ.mkHom.map_op hr]
          congr 1; funext l; exact ha l
        have hMdir : IsSubdirect M :=
          ⟨fun q ↦ ⟨θ.mkHom.toFun (Fin.cons (pick 0) q), pick 0, rfl⟩,
           fun c ↦ let ⟨u, hu⟩ := θ.mkHom_surjective c
             ⟨Fin.tail u, u 0, by rw [Fin.cons_self_tail]; exact hu⟩⟩
        let γ : SymCong Q := linkedCongL hMsub hMdir
        obtain ⟨K, hK⟩ := cong_pi_simple_fin_eq_proj (m + 1) (fun j ↦ hF j.succ)
          (fun j ↦ hFsimp j.succ) γ
        by_cases hKuniv : K = Set.univ
        · refine ⟨Set.univ, fun u v ↦ ⟨fun huv i _ ↦ ?_, fun h ↦ by
            have : u = v := funext fun i ↦ h i trivial
            subst this; exact θ.refl _⟩⟩
          have hq : θ.mkHom.toFun u = θ.mkHom.toFun v := (θ.mkHom_eq_iff).2 huv
          have hγ : γ.r (Fin.tail u) (Fin.tail v) :=
            (linkedCongL_r hMsub hMdir _ _).2
              ⟨1, ⟨Fin.tail u, rfl, ⟨θ.mkHom.toFun u,
                ⟨u 0, by rw [Fin.cons_self_tail]⟩,
                ⟨v 0, by rw [Fin.cons_self_tail, hq]⟩⟩⟩⟩
          have htail : ∀ j : Fin (m + 1), u j.succ = v j.succ := fun j ↦
            (hK (Fin.tail u) (Fin.tail v)).1 hγ j (by rw [hKuniv]; trivial)
          have h0 : u 0 = v 0 := hcanc 0 u v (fun j hj ↦ by
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
            exact htail k) huv
          refine Fin.cases h0 htail i
        · -- Pick `j₀ ∉ K`, restrict `M` to a `γ`-class `Q₀` and `δ`-class `C₀`
          exfalso
          have hexj : ∃ j₀ : Fin (m + 1), j₀ ∉ K := by
            by_contra hall
            push Not at hall
            exact hKuniv (Set.eq_univ_iff_forall.2 hall)
          obtain ⟨j₀, hj₀⟩ := hexj
          let q₀ : ∀ j : Fin (m + 1), βQ j := fun j ↦ pick j.succ
          let Q₀ : Set (∀ j, βQ j) := {q | γ.r q q₀}
          have hQ₀sub : IsSubalg Q Q₀ := IsSubalg.mk fun {r} hr x hx ↦ by
            have h := γ.op_rel hr x (fun _ ↦ q₀) hx
            rwa [Q.op_idem] at h
          let C₀ : Set (Quotient θ.toSetoid) := {c | ∃ q ∈ Q₀, (q, c) ∈ M}
          have hC₀sub : IsSubalg θ.quotAlg C₀ := IsSubalg.mk fun {r} hr x hx ↦ by
            choose q hq hM using hx
            refine ⟨Q.op r hr q, hQ₀sub.op_mem hr q hq, ?_⟩
            simpa [SymAlg.prod_op, Function.comp_def] using
              hMsub.op_mem hr (fun l ↦ (q l, x l)) hM
          -- `Q₀` is `IsAbsFree23` (isomorphic to product over `{j // j ∉ K}`)
          let φQ : SymHom (SymAlg.pi (fun j : {j : Fin (m + 1) // j ∉ K} ↦ FQ j.1))
              hQ₀sub.subtypeAlg :=
            { toFun := fun y ↦
                ⟨fun j ↦ if h : j ∈ K then q₀ j else y ⟨j, h⟩,
                 (hK _ _).2 (fun j hj ↦ by simp [hj])⟩
              map_op := fun {r} hr x ↦ by
                apply Subtype.ext
                funext j
                rw [IsSubalg.subtypeAlg_op_val, SymAlg.pi_op]
                by_cases hj : j ∈ K
                · simp [hj, (FQ j).op_idem]
                · simp [hj, SymAlg.pi_op] }
          have hφQ_surj : Function.Surjective φQ.toFun := by
            rintro ⟨q, hq⟩
            refine ⟨fun j ↦ q j.1, Subtype.ext ?_⟩
            funext j
            by_cases hj : j ∈ K
            · simp only [φQ, hj, ↓reduceDIte]
              exact ((hK q q₀).1 hq j hj).symm
            · simp [φQ, hj]
          have hQ₀_abs : IsAbsFree23 hQ₀sub.subtypeAlg :=
            (IsAbsFree23.pi (fun j : {j : Fin (m + 1) // j ∉ K} ↦ hF j.1.succ)).of_surj
              φQ hφQ_surj
          have : Finite ↑Q₀ := Finite.of_injective Subtype.val Subtype.val_injective
          have : Finite ↑C₀ := Finite.of_injective Subtype.val Subtype.val_injective
          -- `C₀` is `IsAbsFree23` (surjective image of `F 0 × Q₀`)
          let φC : SymHom ((F 0).prod hQ₀sub.subtypeAlg) hC₀sub.subtypeAlg :=
            { toFun := fun p ↦ ⟨θ.mkHom.toFun (Fin.cons p.1 p.2.1), ⟨p.2.1, p.2.2, p.1, rfl⟩⟩
              map_op := fun {r} hr x ↦ by
                apply Subtype.ext
                rw [SymAlg.prod_op]
                change θ.mkHom.toFun (Fin.cons ((F 0).op r hr (Prod.fst ∘ x))
                    (hQ₀sub.subtypeAlg.op r hr (Prod.snd ∘ x)).1) =
                  (hC₀sub.subtypeAlg.op r hr _).1
                rw [IsSubalg.subtypeAlg_op_val, IsSubalg.subtypeAlg_op_val]
                have hQval : (Subtype.val ∘ Prod.snd ∘ x) = fun l ↦ (x l).2.1 := rfl
                rw [hQval, hcons_op hr (Prod.fst ∘ x) (fun l ↦ (x l).2.1)]
                exact θ.mkHom.map_op hr (fun l ↦ Fin.cons (x l).1 (x l).2.1) }
          have hφC_surj : Function.Surjective φC.toFun := by
            rintro ⟨c, q, hq, a, ha⟩
            exact ⟨(a, ⟨q, hq⟩), Subtype.ext ha⟩
          have hC₀_abs : IsAbsFree23 hC₀sub.subtypeAlg :=
            ((hF 0).prod hQ₀_abs).of_surj φC hφC_surj
          -- Restrict `M` to `M₀ ⊆ Q₀ × C₀`
          let M₀ : Set (Q₀ × C₀) := {p | (p.1.1, p.2.1) ∈ M}
          have hM₀sub : IsSubalg (hQ₀sub.subtypeAlg.prod hC₀sub.subtypeAlg) M₀ :=
            IsSubalg.mk fun {r} hr x hx ↦ by
              rw [SymAlg.prod_op]
              change ((hQ₀sub.subtypeAlg.op r hr (Prod.fst ∘ x)).1,
                (hC₀sub.subtypeAlg.op r hr (Prod.snd ∘ x)).1) ∈ M
              rw [IsSubalg.subtypeAlg_op_val, IsSubalg.subtypeAlg_op_val]
              simpa [SymAlg.prod_op, Function.comp_def] using
                hMsub.op_mem hr (fun l ↦ ((x l).1.1, (x l).2.1)) hx
          have hM₀dir : IsSubdirect M₀ :=
            ⟨fun q ↦ ⟨⟨θ.mkHom.toFun (Fin.cons (pick 0) q.1), q.1, q.2, pick 0, rfl⟩,
                pick 0, rfl⟩,
             fun c ↦ let ⟨q, hq, hMq⟩ := c.2; ⟨⟨q, hq⟩, hMq⟩⟩
          -- `M₀` is linked: every `M ∘ M⁻¹`-zigzag starting in `Q₀` stays inside `Q₀` and `C₀`
          have hM₀link : IsLinked M₀ := by
            rw [← linkedCongL_top_iff_isLinked hM₀sub hM₀dir]
            ext q₁ q₂
            rw [SymCong.top_r, linkedCongL_r]
            refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
            have hγ12 : γ.r q₁.1 q₂.1 := γ.trans q₁.2 (γ.symm q₂.2)
            obtain ⟨d, hd⟩ := (linkedCongL_r hMsub hMdir q₁.1 q₂.1).1 hγ12
            refine ⟨d, ?_⟩
            have hstay : ∀ (k : ℕ) (a b : Q₀),
                (a.1, b.1) ∈ relPow (relComp M (relRev M)) k →
                (a, b) ∈ relPow (relComp M₀ (relRev M₀)) k := by
              intro k
              induction k with
              | zero =>
                intro a b hab
                exact Subtype.ext hab
              | succ k ih =>
                rintro a b ⟨mid, hmid, ⟨c, hc1, hc2⟩⟩
                have hγa : γ.r a.1 mid := (linkedCongL_r hMsub hMdir a.1 mid).2 ⟨k, hmid⟩
                have hmidQ₀ : mid ∈ Q₀ := γ.trans (γ.symm hγa) a.2
                have hcC₀ : c ∈ C₀ := ⟨mid, hmidQ₀, hc1⟩
                exact ⟨⟨mid, hmidQ₀⟩, ih a ⟨mid, hmidQ₀⟩ hmid, ⟨⟨c, hcC₀⟩, hc1, hc2⟩⟩
            exact hstay d q₁ q₂ hd
          have hM₀univ : M₀ = Set.univ :=
            subdirect_linked_eq_univ hQ₀_abs hC₀_abs hM₀sub hM₀dir hM₀link
          -- Extract a non-trivial pair differing only at coordinates `0` and `j₀.succ`
          obtain ⟨b₁, b₂, hbne⟩ := (hFsimp j₀.succ).1
          let q₁ : ∀ j : Fin (m + 1), βQ j := Function.update q₀ j₀ b₁
          let q₂ : ∀ j : Fin (m + 1), βQ j := Function.update q₀ j₀ b₂
          have hq₁Q₀ : q₁ ∈ Q₀ := (hK q₁ q₀).2 fun j hj ↦ by
            have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
            simp [q₁, hne]
          have hq₂Q₀ : q₂ ∈ Q₀ := (hK q₂ q₀).2 fun j hj ↦ by
            have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
            simp [q₂, hne]
          let c₁ : C₀ := ⟨θ.mkHom.toFun (Fin.cons (pick 0) q₁), q₁, hq₁Q₀, pick 0, rfl⟩
          have hmem : (⟨q₂, hq₂Q₀⟩, c₁) ∈ M₀ := by rw [hM₀univ]; trivial
          obtain ⟨a₂, ha₂⟩ := hmem
          have hθpair : θ.r (Fin.cons a₂ q₂) (Fin.cons (pick 0) q₁) :=
            (θ.mkHom_eq_iff).1 ha₂
          -- Pull `θ` back to the 2-coordinate slice `(F 0).prod (F j₀.succ)`
          let ψ : SymHom ((F 0).prod (F j₀.succ)) (SymAlg.pi F) :=
            { toFun := fun p ↦ Fin.cons p.1 (Function.update q₀ j₀ p.2)
              map_op := fun {r} hr x ↦ by
                rw [SymAlg.prod_op]
                funext i
                refine Fin.cases ?_ ?_ i
                · rw [SymAlg.pi_op]; simp only [Fin.cons_zero, Function.comp_apply]; rfl
                · intro j
                  rw [SymAlg.pi_op]
                  by_cases hj : j = j₀
                  · subst hj; simp [Function.comp_def]
                  · simp only [Fin.cons_succ, Function.update_of_ne hj, Function.comp_apply]
                    exact ((F j.succ).op_idem hr (q₀ j)).symm }
          let θ₂ : SymCong ((F 0).prod (F j₀.succ)) := SymCong.comap ψ θ
          have hθ₂_pair : θ₂.r (a₂, b₂) (pick 0, b₁) := (SymCong.comap_r ψ θ _ _).2 hθpair
          have hno_j₀ : ¬ θ₂.r (pick 0, b₁) (pick 0, b₂) := by
            intro h
            have heq := hcanc j₀.succ (ψ.toFun (pick 0, b₁)) (ψ.toFun (pick 0, b₂)) (fun i ↦ by
              refine Fin.cases (fun _ ↦ by simp [ψ]) (fun j hi ↦ ?_) i
              have hj : j ≠ j₀ := fun h' ↦ hi (congrArg Fin.succ h')
              simp [ψ, hj]) ((SymCong.comap_r ψ θ _ _).1 h)
            simp only [ψ, Fin.cons_succ, Function.update_self] at heq
            exact hbne heq
          obtain ⟨a₁', a₂', hane⟩ := (hFsimp 0).1
          have hno_0 : ¬ θ₂.r (a₁', b₁) (a₂', b₁) := by
            intro h
            have heq := hcanc 0 (ψ.toFun (a₁', b₁)) (ψ.toFun (a₂', b₁)) (fun i hi ↦ by
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
              simp [ψ]) ((SymCong.comap_r ψ θ _ _).1 h)
            simp only [ψ, Fin.cons_zero] at heq
            exact hane heq
          rcases cong_prod_simple_eq_proj (hF 0) (hFsimp 0) (hF j₀.succ) (hFsimp j₀.succ) θ₂ with
            hbot | htop | hproj1 | hproj2
          · rw [hbot, SymCong.bot_r] at hθ₂_pair
            exact hbne (congrArg Prod.snd hθ₂_pair).symm
          · apply hno_j₀; rw [htop, SymCong.top_r]; trivial
          · exact hno_j₀ ((hproj1 _ _).2 rfl)
          · exact hno_0 ((hproj2 _ _).2 rfl)

/-- No skew congruences on finite products of simple `IsAbsFree23` algebras: every congruence is a
coordinate projection onto a subset `K : Set ι`. -/
theorem cong_pi_simple_eq_proj {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    (θ : SymCong (SymAlg.pi F)) :
    ∃ K : Set ι, ∀ u v : ∀ i, β i, θ.r u v ↔ ∀ i ∈ K, u i = v i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let F' : ∀ k : Fin (Fintype.card ι), SymAlg (β (e k)) := fun k ↦ F (e k)
  let φ : SymHom (SymAlg.pi F') (SymAlg.pi F) :=
    { toFun := Equiv.piCongrLeft β e
      map_op := fun {r} hr x ↦ by
        funext i
        obtain ⟨k, rfl⟩ := e.surjective i
        simp only [Equiv.piCongrLeft_apply_apply, SymAlg.pi_op]
        change (F (e k)).op r hr (fun j ↦ x j k) = _
        congr 1; funext j; exact (Equiv.piCongrLeft_apply_apply β e (x j) k).symm }
  let θ' : SymCong (SymAlg.pi F') := SymCong.comap φ θ
  obtain ⟨K', hK'⟩ := cong_pi_simple_fin_eq_proj (Fintype.card ι) (fun k ↦ hF (e k))
    (fun k ↦ hFsimp (e k)) θ'
  refine ⟨e '' K', fun u v ↦ ?_⟩
  let u' : ∀ k, β (e k) := fun k ↦ u (e k)
  let v' : ∀ k, β (e k) := fun k ↦ v (e k)
  have hu : φ.toFun u' = u := by
    funext i; obtain ⟨k, rfl⟩ := e.surjective i; exact Equiv.piCongrLeft_apply_apply β e u' k
  have hv : φ.toFun v' = v := by
    funext i; obtain ⟨k, rfl⟩ := e.surjective i; exact Equiv.piCongrLeft_apply_apply β e v' k
  have hiff : θ.r u v ↔ θ'.r u' v' := by
    rw [SymCong.comap_r, hu, hv]
  rw [hiff, hK']
  constructor
  · rintro h _ ⟨k, hk, rfl⟩; exact h k hk
  · intro h k hk; exact h (e k) ⟨k, hk, rfl⟩

/-! ### Subdirect Products of Simple `IsAbsFree23` Algebras and Relation Decomposition -/

/-- Decomposition of a subdirect subalgebra `R ⊆ α × ∏ Fᵢ` where `A` is `IsAbsFree23` and each
`Fᵢ` is simple `IsAbsFree23`: `R` is determined by surjective homomorphisms `A → Fᵢ` for `i ∈ K`,
with all other coordinates completely unconstrained. -/
theorem subdirect_alg_pi_simple_decomp {α : Type u} {ι : Type v} {β : ι → Type w}
    [Finite α] [Finite ι] [∀ i, Finite (β i)]
    {A : SymAlg α} {F : ∀ i, SymAlg (β i)}
    (hA : IsAbsFree23 A) (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {R : Set (α × ∀ i, β i)} (hR : IsSubalg (A.prod (SymAlg.pi F)) R)
    (hSub : IsSubdirect R) :
    ∃ (K : Set ι) (ψ : ∀ i, i ∈ K → SymHom A (F i)),
      (∀ i (hi : i ∈ K), Function.Surjective (ψ i hi).toFun) ∧
      ∀ (a : α) (z : ∀ i, β i), (a, z) ∈ R ↔ ∀ i (hi : i ∈ K), z i = (ψ i hi).toFun a := by
  classical
  have : ∀ i, Nonempty (β i) := fun i ↦ let ⟨b, _, _⟩ := (hFsimp i).1; ⟨b⟩
  let z₀ : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  let θ := linkedCongR hR hSub
  obtain ⟨K, hK⟩ := cong_pi_simple_eq_proj hF hFsimp θ
  have hfun : ∀ i ∈ K, ∀ a z₁ z₂, (a, z₁) ∈ R → (a, z₂) ∈ R → z₁ i = z₂ i := by
    intro i hi a z₁ z₂ h₁ h₂
    have hθ : θ.r z₁ z₂ :=
      (linkedCongL_iff_linkedCongR hR hSub h₁ h₂).1 ((linkedCongL hR hSub).refl a)
    exact (hK z₁ z₂).1 hθ i hi
  let pickZ : α → ∀ i, β i := fun a ↦ Classical.choose (hSub.1 a)
  have hpickR : ∀ a, (a, pickZ a) ∈ R := fun a ↦ Classical.choose_spec (hSub.1 a)
  let ψ : ∀ i, i ∈ K → SymHom A (F i) := fun i hi ↦
    { toFun := fun a ↦ pickZ a i
      map_op := fun {r} hr x ↦ by
        have hmem := hR.op_mem hr (fun l ↦ (x l, pickZ (x l))) (fun l ↦ hpickR (x l))
        rw [SymAlg.prod_op] at hmem
        have heq := hfun i hi (A.op r hr x) (pickZ (A.op r hr x))
          ((SymAlg.pi F).op r hr (pickZ ∘ x)) (hpickR _) hmem
        rw [SymAlg.pi_op] at heq
        exact heq }
  have hψ_surj : ∀ i (hi : i ∈ K), Function.Surjective (ψ i hi).toFun := by
    intro i hi b
    let z : ∀ j, β j := Function.update z₀ i b
    obtain ⟨a, ha⟩ := hSub.2 z
    refine ⟨a, ?_⟩
    have heq := hfun i hi a (pickZ a) z (hpickR a) ha
    simpa [ψ, z] using heq
  -- Project `R` onto `α × ∏_{i ∉ K} Fᵢ` and prove linkedness ⇒ `R' = Set.univ`
  let ι' := {i : ι // i ∉ K}
  let F' : ∀ j : ι', SymAlg (β j.1) := fun j ↦ F j.1
  let proj : (∀ i, β i) → (∀ j : ι', β j.1) := fun z j ↦ z j.1
  let R' : Set (α × ∀ j : ι', β j.1) := {p | ∃ z : ∀ i, β i, (p.1, z) ∈ R ∧ proj z = p.2}
  have hR'sub : IsSubalg (A.prod (SymAlg.pi F')) R' := IsSubalg.mk fun {r} hr x hx ↦ by
    choose z hz hproj using hx
    rw [SymAlg.prod_op]
    refine ⟨(SymAlg.pi F).op r hr z, ?_, ?_⟩
    · simpa [SymAlg.prod_op, Function.comp_def] using
        hR.op_mem hr (fun l ↦ ((x l).1, z l)) hz
    · funext j
      simp only [proj, SymAlg.pi_op]
      congr 1; funext l; exact congrFun (hproj l) j
  have hR'dir : IsSubdirect R' :=
    ⟨fun a ↦ let ⟨z, hz⟩ := hSub.1 a; ⟨proj z, z, hz, rfl⟩,
     fun y ↦
      let z : ∀ i, β i := fun i ↦ if h : i ∈ K then z₀ i else y ⟨i, h⟩
      let ⟨a, ha⟩ := hSub.2 z
      ⟨a, z, ha, by funext j; simp only [proj, z, j.2, ↓reduceDIte]; rfl⟩⟩
  have hR'univ : R' = Set.univ := by
    have hR'link : IsLinked R' := by
      rw [← linkedCongL_top_iff_isLinked hR'sub hR'dir]
      -- First show `linkedCongR hR'sub hR'dir = top`, then transfer to `linkedCongL`
      have hRtop : linkedCongR hR'sub hR'dir = SymCong.top (SymAlg.pi F') := by
        ext y₁ y₂
        rw [SymCong.top_r, linkedCongR_r]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        let z₁ : ∀ i, β i := fun i ↦ if h : i ∈ K then z₀ i else y₁ ⟨i, h⟩
        let z₂ : ∀ i, β i := fun i ↦ if h : i ∈ K then z₀ i else y₂ ⟨i, h⟩
        have hθ12 : θ.r z₁ z₂ := (hK z₁ z₂).2 fun i hi ↦ by simp [z₁, z₂, hi]
        obtain ⟨d, hd⟩ := (linkedCongR_r hR hSub z₁ z₂).1 hθ12
        refine ⟨d, ?_⟩
        have hprojPow : ∀ (k : ℕ) (w₁ w₂ : ∀ i, β i),
            (w₁, w₂) ∈ relPow (relComp (relRev R) R) k →
            (proj w₁, proj w₂) ∈ relPow (relComp (relRev R') R') k := by
          intro k
          induction k with
          | zero => intro w₁ w₂ h; exact congrArg proj h
          | succ k ih =>
            rintro w₁ w₂ ⟨mid, hmid, ⟨a, ha1, ha2⟩⟩
            exact ⟨proj mid, ih w₁ mid hmid, ⟨a, ⟨mid, ha1, rfl⟩, ⟨w₂, ha2, rfl⟩⟩⟩
        have hy₁ : proj z₁ = y₁ := by
          funext j; simp only [proj, z₁, j.2, ↓reduceDIte]; rfl
        have hy₂ : proj z₂ = y₂ := by
          funext j; simp only [proj, z₂, j.2, ↓reduceDIte]; rfl
        rw [← hy₁, ← hy₂]
        exact hprojPow d z₁ z₂ hd
      ext a₁ a₂
      rw [SymCong.top_r]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨y₁, hy₁⟩ := hR'dir.1 a₁
      obtain ⟨y₂, hy₂⟩ := hR'dir.1 a₂
      have hr : (linkedCongR hR'sub hR'dir).r y₁ y₂ := by rw [hRtop, SymCong.top_r]; trivial
      exact (linkedCongL_iff_linkedCongR hR'sub hR'dir hy₁ hy₂).2 hr
    exact subdirect_linked_eq_univ hA (IsAbsFree23.pi (fun j ↦ hF j.1)) hR'sub hR'dir hR'link
  refine ⟨K, ψ, hψ_surj, fun a z ↦ ⟨fun haz i hi ↦ hfun i hi a z (pickZ a) haz (hpickR a), ?_⟩⟩
  intro hmatch
  have hmem : (a, proj z) ∈ R' := by rw [hR'univ]; trivial
  obtain ⟨z', hz'R, hz'proj⟩ := hmem
  have hzEq : z' = z := by
    funext i
    by_cases hi : i ∈ K
    · rw [hfun i hi a z' (pickZ a) hz'R (hpickR a), hmatch i hi]
    · exact congrFun hz'proj ⟨i, hi⟩
  rwa [← hzEq]

/-- Every nonempty subdirect subalgebra `Z ⊆ ∏ Fᵢ` of simple `IsAbsFree23` algebras admits a subset
`S : Finset ι` of coordinates onto which projection `Z → ∏_{i ∈ S} Fᵢ` is bijective, and every
other coordinate is uniquely determined by some `j ∈ S` via a non-universal binary projection. -/
theorem exists_subdirect_pi_simple_basis {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (hZne : Z.Nonempty)
    (hSub : ∀ i : ι, ∀ b : β i, ∃ z ∈ Z, z i = b) :
    ∃ S : Finset ι,
      Function.Bijective (fun w : Z ↦ (fun i : ↥S ↦ w.1 i.1)) ∧
      ∀ i : ι, ∃ j ∈ S, {p : β i × β j | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2} ≠ Set.univ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let proj2 (i j : ι) : Set (β i × β j) := {p | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2}
  have hproj2_sub : ∀ i j, IsSubalg ((F i).prod (F j)) (proj2 i j) := fun i j ↦
    IsSubalg.mk fun {r} hr x hx ↦ by
      choose w hw hwi hwj using hx
      rw [SymAlg.prod_op]
      refine ⟨(SymAlg.pi F).op r hr w, hZ.op_mem hr w hw, ?_, ?_⟩
      · rw [SymAlg.pi_op]; congr 1; funext l; exact hwi l
      · rw [SymAlg.pi_op]; congr 1; funext l; exact hwj l
  have hproj2_dir : ∀ i j, IsSubdirect (proj2 i j) := fun i j ↦
    ⟨fun b ↦ let ⟨w, hw, hwi⟩ := hSub i b; ⟨w j, w, hw, hwi, rfl⟩,
     fun b ↦ let ⟨w, hw, hwj⟩ := hSub j b; ⟨w i, w, hw, rfl, hwj⟩⟩
  -- Every pairwise independent finset `T` projects surjectively onto `∏_{i ∈ T} β i`
  have hindep_surj : ∀ (T : Finset ι),
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → proj2 i j = Set.univ) →
      ∀ y : ∀ i : ↥T, β i.1, ∃ w ∈ Z, ∀ i : ↥T, w i.1 = y i := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ y
      obtain ⟨w, hw⟩ := hZne
      exact ⟨w, hw, fun i ↦ (Finset.notMem_empty i.1 i.2).elim⟩
    | @insert a T' haT' ih =>
      intro hind y
      have hind' : ∀ i ∈ T', ∀ j ∈ T', i ≠ j → proj2 i j = Set.univ :=
        fun i hi j hj hij ↦ hind i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      let R : Set (β a × ∀ i : ↥T', β i.1) :=
        {p | ∃ w ∈ Z, w a = p.1 ∧ ∀ i : ↥T', w i.1 = p.2 i}
      have hRsub : IsSubalg ((F a).prod (SymAlg.pi (fun i : ↥T' ↦ F i.1))) R :=
        IsSubalg.mk fun {r} hr x hx ↦ by
          choose w hw hwa hwT using hx
          rw [SymAlg.prod_op]
          refine ⟨(SymAlg.pi F).op r hr w, hZ.op_mem hr w hw, ?_, ?_⟩
          · rw [SymAlg.pi_op]; congr 1; funext l; exact hwa l
          · intro i; dsimp only; rw [SymAlg.pi_op, SymAlg.pi_op]
            congr 1; funext l; exact hwT l i
      have hRdir : IsSubdirect R :=
        ⟨fun b ↦ let ⟨w, hw, hwa⟩ := hSub a b; ⟨fun i ↦ w i.1, w, hw, hwa, fun _ ↦ rfl⟩,
         fun y' ↦ let ⟨w, hw, hwy⟩ := ih hind' y'; ⟨w a, w, hw, rfl, hwy⟩⟩
      obtain ⟨K, ψ, _, hRiff⟩ := subdirect_alg_pi_simple_decomp (hF a)
        (fun i : ↥T' ↦ hF i.1) (fun i : ↥T' ↦ hFsimp i.1) hRsub hRdir
      have hKempty : K = ∅ := by
        ext j
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hjK
        have hne : a ≠ j.1 := fun hEq ↦ haT' (hEq ▸ j.2)
        have hU : proj2 a j.1 = Set.univ :=
          hind a (Finset.mem_insert_self a T') j.1 (Finset.mem_insert_of_mem j.2) hne
        obtain ⟨b₀, _, _⟩ := (hFsimp a).1
        obtain ⟨c₁, c₂, hcne⟩ := (hFsimp j.1).1
        have h1 : (b₀, c₁) ∈ proj2 a j.1 := by rw [hU]; trivial
        have h2 : (b₀, c₂) ∈ proj2 a j.1 := by rw [hU]; trivial
        obtain ⟨w₁, hw₁, hw₁a, hw₁j⟩ := h1
        obtain ⟨w₂, hw₂, hw₂a, hw₂j⟩ := h2
        have hm1 : (b₀, fun i : ↥T' ↦ w₁ i.1) ∈ R := ⟨w₁, hw₁, hw₁a, fun _ ↦ rfl⟩
        have hm2 : (b₀, fun i : ↥T' ↦ w₂ i.1) ∈ R := ⟨w₂, hw₂, hw₂a, fun _ ↦ rfl⟩
        have hc1 : c₁ = (ψ j hjK).toFun b₀ :=
          hw₁j.symm.trans ((hRiff b₀ _).1 hm1 j hjK)
        have hc2 : c₂ = (ψ j hjK).toFun b₀ :=
          hw₂j.symm.trans ((hRiff b₀ _).1 hm2 j hjK)
        exact hcne (hc1.trans hc2.symm)
      have hmem : (y ⟨a, Finset.mem_insert_self a T'⟩,
          fun i : ↥T' ↦ y ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ∈ R :=
        (hRiff _ _).2 fun j hj ↦ by rw [hKempty] at hj; exact hj.elim
      obtain ⟨w, hw, hwa, hwT'⟩ := hmem
      refine ⟨w, hw, fun i ↦ ?_⟩
      by_cases hi : i.1 = a
      · cases i with | mk iv hi' => dsimp at hi; subst hi; exact hwa
      · exact hwT' ⟨i.1, (Finset.mem_insert.1 i.2).resolve_left hi⟩
  -- Pick a maximal pairwise independent finset `S ⊆ Finset.univ`
  let Indep : Finset (Finset ι) :=
    Finset.univ.filter (fun T ↦ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → proj2 i j = Set.univ)
  have hIndepNe : Indep.Nonempty := ⟨∅, by simp [Indep]⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image Indep Finset.card hIndepNe
  have hSind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → proj2 i j = Set.univ := (Finset.mem_filter.1 hSmem).2
  have hScov : ∀ i : ι, ∃ j ∈ S, proj2 i j ≠ Set.univ := by
    intro i
    by_cases hiS : i ∈ S
    · refine ⟨i, hiS, fun hU ↦ ?_⟩
      obtain ⟨b₁, b₂, hne⟩ := (hFsimp i).1
      have hmem : (b₁, b₂) ∈ proj2 i i := by rw [hU]; trivial
      obtain ⟨w, _, h1, h2⟩ := hmem
      exact hne (h1.symm.trans h2)
    · by_contra hno
      push Not at hno
      have hIns : insert i S ∈ Indep := by
        simp only [Indep, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hxS <;>
          rcases Finset.mem_insert.1 hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hno y hyS
        · have h := hno x hxS
          ext ⟨bx, bi⟩
          simp only [Set.mem_univ, iff_true]
          have hmem : (bi, bx) ∈ proj2 y x := by rw [h]; trivial
          obtain ⟨w, hw, h1, h2⟩ := hmem
          exact ⟨w, hw, h2, h1⟩
        · exact hSind x hxS y hyS hxy
      have hcard := hSmax (insert i S) hIns
      rw [Finset.card_insert_of_notMem hiS] at hcard
      omega
  refine ⟨S, ⟨?_, ?_⟩, hScov⟩
  · intro w₁ w₂ hEq
    apply Subtype.ext
    funext i
    obtain ⟨j, hjS, hneU⟩ := hScov i
    rcases subdirect_simple_simple_eq_univ_or_equiv (hF i) (hFsimp i) (hF j) (hFsimp j)
        (hproj2_sub i j) (hproj2_dir i j) with hU | ⟨f, hfBij, hgraph⟩
    · exact (hneU hU).elim
    · have h1 : f.toFun (w₁.1 i) = w₁.1 j := (hgraph _ _).1 ⟨w₁.1, w₁.2, rfl, rfl⟩
      have h2 : f.toFun (w₂.1 i) = w₂.1 j := (hgraph _ _).1 ⟨w₂.1, w₂.2, rfl, rfl⟩
      have hjEq : w₁.1 j = w₂.1 j := congrFun hEq ⟨j, hjS⟩
      exact hfBij.1 (h1.trans (hjEq.trans h2.symm))
  · intro y
    obtain ⟨w, hw, hwy⟩ := hindep_surj S hSind y
    exact ⟨⟨w, hw⟩, funext hwy⟩

/-- 2-projection characterization of nonempty subdirect subalgebras of finite products of simple
`IsAbsFree23` algebras: a tuple belongs to `Z` iff all its binary projections belong to those of
`Z`. -/
theorem subdirect_pi_simple_mem_iff {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (hZne : Z.Nonempty)
    (hSub : ∀ i : ι, ∀ b : β i, ∃ z ∈ Z, z i = b) :
    ∀ z : ∀ i, β i, z ∈ Z ↔ ∀ i j : ι, ∃ w ∈ Z, w i = z i ∧ w j = z j := by
  intro z
  refine ⟨fun hz i j ↦ ⟨z, hz, rfl, rfl⟩, fun hpair ↦ ?_⟩
  obtain ⟨S, hBij, hScov⟩ := exists_subdirect_pi_simple_basis hF hFsimp hZ hZne hSub
  obtain ⟨⟨w, hw⟩, hwEq⟩ := hBij.2 (fun i : ↥S ↦ z i.1)
  have hEq : z = w := by
    funext i
    obtain ⟨j, hjS, hneU⟩ := hScov i
    let proj2 : Set (β i × β j) := {p | ∃ u ∈ Z, u i = p.1 ∧ u j = p.2}
    have hsub : IsSubalg ((F i).prod (F j)) proj2 := IsSubalg.mk fun {r} hr x hx ↦ by
      choose u hu hui huj using hx
      rw [SymAlg.prod_op]
      refine ⟨(SymAlg.pi F).op r hr u, hZ.op_mem hr u hu, ?_, ?_⟩
      · rw [SymAlg.pi_op]; congr 1; funext l; exact hui l
      · rw [SymAlg.pi_op]; congr 1; funext l; exact huj l
    have hdir : IsSubdirect proj2 :=
      ⟨fun b ↦ let ⟨u, hu, hui⟩ := hSub i b; ⟨u j, u, hu, hui, rfl⟩,
       fun b ↦ let ⟨u, hu, huj⟩ := hSub j b; ⟨u i, u, hu, rfl, huj⟩⟩
    rcases subdirect_simple_simple_eq_univ_or_equiv (hF i) (hFsimp i) (hF j) (hFsimp j)
        hsub hdir with hU | ⟨f, hfBij, hgraph⟩
    · exact (hneU hU).elim
    · have hz1 : f.toFun (z i) = z j := (hgraph _ _).1 (hpair i j)
      have hw1 : f.toFun (w i) = w j := (hgraph _ _).1 ⟨w, hw, rfl, rfl⟩
      have hjEq : w j = z j := congrFun hwEq ⟨j, hjS⟩
      exact hfBij.1 (hz1.trans (hjEq.symm.trans hw1.symm))
  rwa [hEq]

/-! ### Chinese Remainder Surjectivity for Maximal Congruences -/

/-- On a finite nonempty `IsAbsFree23` algebra `A`, the joint quotient map to the product of all
maximal-congruence quotients is surjective. -/
theorem chinese_remainder_surj {α : Type u} [Finite α] [Nonempty α]
    {A : SymAlg α} (hA : IsAbsFree23 A) :
    Function.Surjective (fun a : α ↦ fun θ : {θ : SymCong A // SymCong.IsMaxCong θ} ↦
      θ.1.mkHom.toFun a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let M := {θ : SymCong A // SymCong.IsMaxCong θ}
  have hMfin : Finite M := by
    refine Finite.of_injective (f := fun θ : M ↦ ({p : α × α | θ.1.r p.1 p.2} : Set (α × α))) ?_
    intro θ₁ θ₂ hEq
    apply Subtype.ext
    ext x y
    exact Set.ext_iff.1 hEq (x, y)
  have : Fintype M := Fintype.ofFinite M
  have hfin : ∀ (s : Finset M) (y : ∀ θ : ↥s, Quotient θ.1.1.toSetoid),
      ∃ a : α, ∀ θ : ↥s, θ.1.1.mkHom.toFun a = y θ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro y
      exact ⟨Classical.arbitrary α, fun θ ↦ (Finset.notMem_empty θ.1 θ.2).elim⟩
    | @insert θ₀ s' hθ₀s' ih =>
      intro y
      let F' : ∀ θ : ↥s', SymAlg (Quotient θ.1.1.toSetoid) := fun θ ↦ θ.1.1.quotAlg
      let R : Set (Quotient θ₀.1.toSetoid × ∀ θ : ↥s', Quotient θ.1.1.toSetoid) :=
        {p | ∃ a : α, θ₀.1.mkHom.toFun a = p.1 ∧ ∀ θ : ↥s', θ.1.1.mkHom.toFun a = p.2 θ}
      have hRsub : IsSubalg (θ₀.1.quotAlg.prod (SymAlg.pi F')) R :=
        IsSubalg.mk fun {r} hr x hx ↦ by
          choose a ha0 ha' using hx
          rw [SymAlg.prod_op]
          refine ⟨A.op r hr a, ?_, ?_⟩
          · rw [θ₀.1.mkHom.map_op hr a]; congr 1; funext l; exact ha0 l
          · intro θ
            dsimp only
            rw [SymAlg.pi_op, θ.1.1.mkHom.map_op hr a]
            congr 1; funext l; exact ha' l θ
      have hRdir : IsSubdirect R :=
        ⟨fun q ↦ let ⟨a, ha⟩ := θ₀.1.mkHom_surjective q
            ⟨fun θ ↦ θ.1.1.mkHom.toFun a, a, ha, fun _ ↦ rfl⟩,
         fun y' ↦ let ⟨a, ha⟩ := ih y'
            ⟨θ₀.1.mkHom.toFun a, a, rfl, ha⟩⟩
      have h0_abs : IsAbsFree23 θ₀.1.quotAlg := hA.of_surj θ₀.1.mkHom θ₀.1.mkHom_surjective
      have hF'_abs : ∀ θ : ↥s', IsAbsFree23 (F' θ) :=
        fun θ ↦ hA.of_surj θ.1.1.mkHom θ.1.1.mkHom_surjective
      have hF'_simp : ∀ θ : ↥s', SymCong.IsSimple (F' θ) :=
        fun θ ↦ (SymCong.isSimple_quotAlg_iff_isMaxCong θ.1.1).2 θ.1.2
      obtain ⟨K, ψ, _, hRiff⟩ :=
        subdirect_alg_pi_simple_decomp h0_abs hF'_abs hF'_simp hRsub hRdir
      have hKempty : K = ∅ := by
        ext θ₁
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hθ₁K
        have hle : ∀ x z : α, θ₀.1.r x z → θ₁.1.1.r x z := by
          intro x z hxz
          have hxR : (θ₀.1.mkHom.toFun x, fun θ : ↥s' ↦ θ.1.1.mkHom.toFun x) ∈ R :=
            ⟨x, rfl, fun _ ↦ rfl⟩
          have hzR : (θ₀.1.mkHom.toFun z, fun θ : ↥s' ↦ θ.1.1.mkHom.toFun z) ∈ R :=
            ⟨z, rfl, fun _ ↦ rfl⟩
          have hx1 := (hRiff _ _).1 hxR θ₁ hθ₁K
          have hz1 := (hRiff _ _).1 hzR θ₁ hθ₁K
          have hqEq : θ₀.1.mkHom.toFun x = θ₀.1.mkHom.toFun z := (θ₀.1.mkHom_eq_iff).2 hxz
          exact (θ₁.1.1.mkHom_eq_iff).1
            (hx1.trans ((congrArg (ψ θ₁ hθ₁K).toFun hqEq).trans hz1.symm))
        rcases θ₀.2.2 θ₁.1.1 hle with hEq | hTop
        · exact hθ₀s' ((Subtype.ext hEq) ▸ θ₁.2)
        · exact θ₁.1.2.1 hTop
      have hmem : (y ⟨θ₀, Finset.mem_insert_self θ₀ s'⟩,
          fun θ : ↥s' ↦ y ⟨θ.1, Finset.mem_insert_of_mem θ.2⟩) ∈ R :=
        (hRiff _ _).2 fun θ hθ ↦ by rw [hKempty] at hθ; exact hθ.elim
      obtain ⟨a, ha0, ha'⟩ := hmem
      refine ⟨a, fun θ ↦ ?_⟩
      by_cases h : θ.1 = θ₀
      · cases θ with | mk θv hθv => dsimp at h; subst h; exact ha0
      · exact ha' ⟨θ.1, (Finset.mem_insert.1 θ.2).resolve_left h⟩
  intro y
  obtain ⟨a, ha⟩ := hfin Finset.univ (fun θ ↦ y θ.1)
  exact ⟨a, funext fun θ ↦ ha ⟨θ, Finset.mem_univ θ⟩⟩

end CslibFrontier.Logics.Polymorphism
