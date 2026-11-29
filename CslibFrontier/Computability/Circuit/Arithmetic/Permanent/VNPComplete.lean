module

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.GridSum
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.ParseTreeClauses

/-!
# Valiant's VNP-Completeness of the Permanent

Proves Valiant's theorem unconditionally under standard Lean axioms: over any field `K` with
`2 ≠ 0`, the permanent polynomial family `permFamily K` is `VNP`-complete under `p`-projections
(`permFamily_isVNPComplete`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

section ValiantCompleteness

private theorem sum_subtree_eq_homogeneousComponent {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (hα₁ : ∀ w, homogeneousComponent 1 (prog.trace (arithInterpretationWith K C) X w) =
      ∑ i : Fin (k + m), C (α₁ w i) * X i)
    (hnonmul : ∀ w r g r₁, (prog.lines g).op ≠ .mul → α w r g r₁ = 0)
    (hα : ∀ w r, 2 ≤ r →
      homogeneousComponent r (prog.trace (arithInterpretationWith K C) X w) =
        ∑ g : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
          C (α w r g r₁) * mulGateProd prog g r r₁)
    (e : Fin m → Bool) :
    ∀ (len : ℕ) (I : IntIdx d), I.len = len → ∀ (w : Wire (k + m) s),
      (∑ N : { N : IntIdx d → Option (PTLabel k m s d) //
          ∀ J, N J ≠ none → IsReachableFrom N (d + 1) I J },
        (match N.1 I with
         | none => C 0
         | some lbl => C (edgeWeight α₁ α w I.len lbl)) *
        ∏ J ∈ subIntervals I, intervalWeight prog α₁ α e N.1 J) =
      projection (booleanAssignment e)
        (homogeneousComponent I.len (prog.trace (arithInterpretationWith K C) X w)) := by
  classical
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro I hlen w
    have hIpos : 1 ≤ I.len := I.one_le_len
    by_cases hlen1 : I.len = 1
    · -- Base case: length-1 interval `[a, a + 1)`.
      have hsub1 : subIntervals I = {I} := by
        ext J
        rw [mem_subIntervals, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          have hJ := J.2
          rw [IntIdx.len_eq] at hlen1
          ext <;> omega
        · rintro rfl
          exact ⟨le_rfl, le_rfl⟩
      have hreach1 : ∀ (N : IntIdx d → Option (PTLabel k m s d)) (J : IntIdx d),
          IsReachableFrom N (d + 1) I J → J = I := by
        intro N J hJ
        rcases hJ with rfl | ⟨_, r₁, hlt, _, _⟩
        · rfl
        · omega
      -- Every `N` in the subtype is uniquely determined by `N I : Option (PTLabel k m s d)`.
      let mkN : Option (PTLabel k m s d) →
          { N : IntIdx d → Option (PTLabel k m s d) //
            ∀ J, N J ≠ none → IsReachableFrom N (d + 1) I J } :=
        fun opt ↦ ⟨fun J ↦ if J = I then opt else none, fun J hne ↦ by
          by_cases hJI : J = I
          · subst hJI; exact Or.inl rfl
          · simp [hJI] at hne⟩
      have hbij : Function.Bijective mkN := by
        constructor
        · intro o₁ o₂ h
          have := congrArg (fun x ↦ x.1 I) h
          simpa [mkN] using this
        · rintro ⟨N, hN⟩
          refine ⟨N I, Subtype.ext (funext fun J ↦ ?_)⟩
          by_cases hJI : J = I
          · simp [mkN, hJI]
          · simp only [mkN, ite_eq_right hJI]
            by_contra hne
            exact hJI (hreach1 N J (hN J (Ne.symm hne)))
      rw [← (Equiv.ofBijective mkN hbij).sum_comp]
      simp only [Equiv.ofBijective_apply, mkN, ↓reduceIte, hsub1, Finset.prod_singleton,
        Fintype.sum_option, map_zero, zero_mul, zero_add, Fintype.sum_sum_type]
      have hright0 : ∑ gr : Fin s × Fin d,
          C (edgeWeight α₁ α w I.len (.inr gr)) *
            intervalWeight prog α₁ α e (fun J ↦ if J = I then some (.inr gr) else none) I = 0 := by
        refine Finset.sum_eq_zero fun ⟨g, r₁⟩ _ ↦ ?_
        rw [edgeWeight_inr]
        simp [hlen1]
      rw [hright0, add_zero, hlen1, hα₁ w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edgeWeight_inl, intervalWeight_inl prog α₁ α e _ (i := i) (by simp)]
      simp
    · -- Inductive case: `I.len ≥ 2`.
      have hlen2 : 2 ≤ I.len := by omega
      -- Split the sum by the value `N I : Option (PTLabel k m s d)`.
      -- Only `N I = some (.inr (g, r₁))` with `r₁.1 + 1 < I.len` and
      -- `(prog.lines g).op = .mul` survives.
      let ValidHead : Type :=
        { p : Fin s × Fin d // p.2.1 + 1 < I.len ∧ (prog.lines p.1).op = .mul }
      let SubType (J : IntIdx d) : Type :=
        { N : IntIdx d → Option (PTLabel k m s d) //
          ∀ X, N X ≠ none → IsReachableFrom N (d + 1) J X }
      let combine (p : ValidHead) (N₁ : SubType (I.leftChild p.1.2 p.2.1))
          (N₂ : SubType (I.rightChild p.1.2 p.2.1)) : SubType I :=
        ⟨fun J ↦
          if J = I then some (.inr p.1)
          else if J ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 J
          else if J ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 J
          else none,
        by
          intro J hne
          have hdisj := children_subIntervals_disjoint I p.1.2 p.2.1
          by_cases hJI : J = I
          · subst hJI; exact Or.inl rfl
          · simp only [ite_eq_right hJI] at hne
            by_cases hL : J ∈ subIntervals (I.leftChild p.1.2 p.2.1)
            · simp only [ite_eq_left hL] at hne
              have hreachL := isReachableFrom_of_len (N₁.2 J hne)
              -- Transport reachability from `N₁.1` to the combined assignment.
              have htr : ∀ {f : ℕ} {A B : IntIdx d},
                  A ∈ subIntervals (I.leftChild p.1.2 p.2.1) →
                  IsReachableFrom N₁.1 f A B →
                  IsReachableFrom (fun X ↦
                    if X = I then some (.inr p.1)
                    else if X ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 X
                    else if X ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 X
                    else none) f A B := by
                intro f
                induction f with
                | zero => intro _ _ _ h; exact h.elim
                | succ f ihf =>
                  intro A B hA hAB
                  rcases hAB with rfl | ⟨g', r₁', hlt', hNA, hL' | hR'⟩
                  · exact Or.inl rfl
                  · have hAneI : A ≠ I := fun h ↦ hdisj.2.1 (h ▸ hA)
                    have hAeq : (if A = I then some (.inr p.1)
                      else if A ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 A
                      else if A ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 A
                      else none) = some (.inr (g', r₁')) := by
                      simp [hAneI, hA, hNA]
                    exact Or.inr ⟨g', r₁', hlt', hAeq,
                      Or.inl (ihf (leftChild_mem_subIntervals hA r₁' hlt') hL')⟩
                  · have hAneI : A ≠ I := fun h ↦ hdisj.2.1 (h ▸ hA)
                    have hAeq : (if A = I then some (.inr p.1)
                      else if A ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 A
                      else if A ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 A
                      else none) = some (.inr (g', r₁')) := by
                      simp [hAneI, hA, hNA]
                    exact Or.inr ⟨g', r₁', hlt', hAeq,
                      Or.inr (ihf (rightChild_mem_subIntervals hA r₁' hlt') hR')⟩
              have hlenL : (I.leftChild p.1.2 p.2.1).len ≤ d := (I.leftChild p.1.2 p.2.1).len_le
              exact Or.inr ⟨p.1.1, p.1.2, p.2.1, by simp,
                Or.inl (isReachableFrom_mono hlenL (htr (self_mem_subIntervals _) hreachL))⟩
            · simp only [ite_eq_right hL] at hne
              by_cases hR : J ∈ subIntervals (I.rightChild p.1.2 p.2.1)
              · simp only [ite_eq_left hR] at hne
                have hreachR := isReachableFrom_of_len (N₂.2 J hne)
                have htr : ∀ {f : ℕ} {A B : IntIdx d},
                    A ∈ subIntervals (I.rightChild p.1.2 p.2.1) →
                    IsReachableFrom N₂.1 f A B →
                    IsReachableFrom (fun X ↦
                      if X = I then some (.inr p.1)
                      else if X ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 X
                      else if X ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 X
                      else none) f A B := by
                  intro f
                  induction f with
                  | zero => intro _ _ _ h; exact h.elim
                  | succ f ihf =>
                    intro A B hA hAB
                    rcases hAB with rfl | ⟨g', r₁', hlt', hNA, hL' | hR'⟩
                    · exact Or.inl rfl
                    · have hAneI : A ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hA)
                      have hAnL : A ∉ subIntervals (I.leftChild p.1.2 p.2.1) :=
                        Finset.disjoint_right.mp hdisj.1 hA
                      have hAeq : (if A = I then some (.inr p.1)
                        else if A ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 A
                        else if A ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 A
                        else none) = some (.inr (g', r₁')) := by
                        simp [hAneI, hAnL, hA, hNA]
                      exact Or.inr ⟨g', r₁', hlt', hAeq,
                        Or.inl (ihf (leftChild_mem_subIntervals hA r₁' hlt') hL')⟩
                    · have hAneI : A ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hA)
                      have hAnL : A ∉ subIntervals (I.leftChild p.1.2 p.2.1) :=
                        Finset.disjoint_right.mp hdisj.1 hA
                      have hAeq : (if A = I then some (.inr p.1)
                        else if A ∈ subIntervals (I.leftChild p.1.2 p.2.1) then N₁.1 A
                        else if A ∈ subIntervals (I.rightChild p.1.2 p.2.1) then N₂.1 A
                        else none) = some (.inr (g', r₁')) := by
                        simp [hAneI, hAnL, hA, hNA]
                      exact Or.inr ⟨g', r₁', hlt', hAeq,
                        Or.inr (ihf (rightChild_mem_subIntervals hA r₁' hlt') hR')⟩
                have hlenR : (I.rightChild p.1.2 p.2.1).len ≤ d := (I.rightChild p.1.2 p.2.1).len_le
                exact Or.inr ⟨p.1.1, p.1.2, p.2.1, by simp,
                  Or.inr (isReachableFrom_mono hlenR (htr (self_mem_subIntervals _) hreachR))⟩
              · simp [hR] at hne⟩
      -- Every surviving term of the LHS sum lies in the image of `combine`.
      let termFn (N : SubType I) : MvPolynomial (Fin k) K :=
        (match N.1 I with
         | none => C 0
         | some lbl => C (edgeWeight α₁ α w I.len lbl)) *
        ∏ J ∈ subIntervals I, intervalWeight prog α₁ α e N.1 J
      let S_img : Finset (SubType I) :=
        Finset.univ.image fun q : Σ p : ValidHead,
          SubType (I.leftChild p.1.2 p.2.1) × SubType (I.rightChild p.1.2 p.2.1) ↦
          combine q.1 q.2.1 q.2.2
      have hcomb_inj : Function.Injective (fun q : Σ p : ValidHead,
          SubType (I.leftChild p.1.2 p.2.1) × SubType (I.rightChild p.1.2 p.2.1) ↦
          combine q.1 q.2.1 q.2.2) := by
        rintro ⟨p₁, N₁L, N₁R⟩ ⟨p₂, N₂L, N₂R⟩ hEq
        have hpEq : p₁ = p₂ := by
          have hI := congrArg (fun x : SubType I ↦ x.1 I) hEq
          simp only [combine, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hI
          exact Subtype.ext hI
        subst hpEq
        have hdisj := children_subIntervals_disjoint I p₁.1.2 p₁.2.1
        have hL : N₁L = N₂L := by
          apply Subtype.ext; funext J
          by_cases hJ : J ∈ subIntervals (I.leftChild p₁.1.2 p₁.2.1)
          · have hJI : J ≠ I := fun h ↦ hdisj.2.1 (h ▸ hJ)
            have h := congrArg (fun x : SubType I ↦ x.1 J) hEq
            simpa [combine, hJI, hJ] using h
          · have h1 : N₁L.1 J = none := by
              by_contra hne
              exact hJ (mem_subIntervals.mpr (isReachableFrom_sub (N₁L.2 J hne)))
            have h2 : N₂L.1 J = none := by
              by_contra hne
              exact hJ (mem_subIntervals.mpr (isReachableFrom_sub (N₂L.2 J hne)))
            rw [h1, h2]
        have hR : N₁R = N₂R := by
          apply Subtype.ext; funext J
          by_cases hJ : J ∈ subIntervals (I.rightChild p₁.1.2 p₁.2.1)
          · have hJI : J ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hJ)
            have hJnL : J ∉ subIntervals (I.leftChild p₁.1.2 p₁.2.1) :=
              Finset.disjoint_right.mp hdisj.1 hJ
            have h := congrArg (fun x : SubType I ↦ x.1 J) hEq
            simpa [combine, hJI, hJnL, hJ] using h
          · have h1 : N₁R.1 J = none := by
              by_contra hne
              exact hJ (mem_subIntervals.mpr (isReachableFrom_sub (N₁R.2 J hne)))
            have h2 : N₂R.1 J = none := by
              by_contra hne
              exact hJ (mem_subIntervals.mpr (isReachableFrom_sub (N₂R.2 J hne)))
            rw [h1, h2]
        subst hL; subst hR; rfl
      have hzero_out : ∀ N ∈ (Finset.univ : Finset (SubType I)), N ∉ S_img → termFn N = 0 := by
        intro N _ hnot
        cases hNI : N.1 I with
        | none => simp [termFn, hNI]
        | some lbl =>
          cases lbl with
          | inl i =>
            simp [termFn, hNI, edgeWeight_inl, show I.len ≠ 1 by omega]
          | inr gr =>
            rcases gr with ⟨g, r₁⟩
            by_cases hlt : r₁.1 + 1 < I.len
            · by_cases hmul : (prog.lines g).op = .mul
              · -- Show `N` actually IS in `S_img`, contradiction!
                exfalso
                apply hnot
                let p : ValidHead := ⟨(g, r₁), hlt, hmul⟩
                have hdisj := children_subIntervals_disjoint I r₁ hlt
                let N_L : IntIdx d → Option (PTLabel k m s d) :=
                  fun J ↦ if J ∈ subIntervals (I.leftChild r₁ hlt) then N.1 J else none
                let N_R : IntIdx d → Option (PTLabel k m s d) :=
                  fun J ↦ if J ∈ subIntervals (I.rightChild r₁ hlt) then N.1 J else none
                have hreach_restrict : ∀ {C : IntIdx d} (hCI : I ∉ subIntervals C)
                    {f : ℕ} {A B : IntIdx d},
                    A ∈ subIntervals C → IsReachableFrom N.1 f A B →
                    IsReachableFrom (fun X ↦ if X ∈ subIntervals C then N.1 X else none) f A B := by
                  intro C hCI f
                  induction f with
                  | zero => intro _ _ _ h; exact h.elim
                  | succ f ihf =>
                    intro A B hA hAB
                    rcases hAB with rfl | ⟨g', r₁', hlt', hNA, hL' | hR'⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨g', r₁', hlt', by simp [hA, hNA],
                        Or.inl (ihf (leftChild_mem_subIntervals hA r₁' hlt') hL')⟩
                    · exact Or.inr ⟨g', r₁', hlt', by simp [hA, hNA],
                        Or.inr (ihf (rightChild_mem_subIntervals hA r₁' hlt') hR')⟩
                have hN_L_ok : ∀ J, N_L J ≠ none →
                    IsReachableFrom N_L (d + 1) (I.leftChild r₁ hlt) J := by
                  intro J hne
                  by_cases hJ : J ∈ subIntervals (I.leftChild r₁ hlt)
                  · simp only [N_L, ite_eq_left hJ] at hne
                    have hJI : J ≠ I := fun h ↦ hdisj.2.1 (h ▸ hJ)
                    rcases N.2 J hne with rfl | ⟨g', r₁', hlt', hNI', hL' | hR'⟩
                    · exact absurd rfl hJI
                    · rw [hNI] at hNI'
                      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                      rcases hL' with hL'
                      · exact isReachableFrom_mono (Nat.le_succ d)
                          (hreach_restrict hdisj.2.1 (self_mem_subIntervals _) hL')
                    · rw [hNI] at hNI'
                      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                      have hJR : J ∈ subIntervals (I.rightChild r₁ hlt) :=
                        mem_subIntervals.mpr (isReachableFrom_sub hR')
                      exact absurd hJR (Finset.disjoint_left.mp hdisj.1 hJ)
                  · simp [N_L, hJ] at hne
                have hN_R_ok : ∀ J, N_R J ≠ none →
                    IsReachableFrom N_R (d + 1) (I.rightChild r₁ hlt) J := by
                  intro J hne
                  by_cases hJ : J ∈ subIntervals (I.rightChild r₁ hlt)
                  · simp only [N_R, ite_eq_left hJ] at hne
                    have hJI : J ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hJ)
                    rcases N.2 J hne with rfl | ⟨g', r₁', hlt', hNI', hL' | hR'⟩
                    · exact absurd rfl hJI
                    · rw [hNI] at hNI'
                      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                      have hJL : J ∈ subIntervals (I.leftChild r₁ hlt) :=
                        mem_subIntervals.mpr (isReachableFrom_sub hL')
                      exact absurd hJ (Finset.disjoint_left.mp hdisj.1 hJL)
                    · rw [hNI] at hNI'
                      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                      exact isReachableFrom_mono (Nat.le_succ d)
                        (hreach_restrict hdisj.2.2.1 (self_mem_subIntervals _) hR')
                  · simp [N_R, hJ] at hne
                refine Finset.mem_image.mpr ⟨⟨p, ⟨N_L, hN_L_ok⟩, ⟨N_R, hN_R_ok⟩⟩,
                  Finset.mem_univ _, Subtype.ext (funext fun J ↦ ?_)⟩
                dsimp only [combine, p, N_L, N_R]
                by_cases hJI : J = I
                · simp [hJI, hNI]
                · simp only [ite_eq_right hJI]
                  by_cases hJL : J ∈ subIntervals (I.leftChild r₁ hlt)
                  · simp [hJL]
                  · simp only [ite_eq_right hJL]
                    by_cases hJR : J ∈ subIntervals (I.rightChild r₁ hlt)
                    · simp [hJR]
                    · simp only [ite_eq_right hJR]
                      symm
                      by_contra hne
                      rcases N.2 J hne with rfl | ⟨g', r₁', hlt', hNI', hL' | hR'⟩
                      · exact hJI rfl
                      · rw [hNI] at hNI'
                        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                        exact hJL (mem_subIntervals.mpr (isReachableFrom_sub hL'))
                      · rw [hNI] at hNI'
                        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj (Option.some.inj hNI'))
                        exact hJR (mem_subIntervals.mpr (isReachableFrom_sub hR'))
              · -- Non-`.mul` gate: `edgeWeight = 0`!
                have h0 : edgeWeight α₁ α w I.len (.inr (g, r₁)) = 0 := by
                  rw [edgeWeight_inr]
                  simp [hlen2, hlt, hnonmul w I.len g (r₁.1 + 1) hmul]
                simp [termFn, hNI, h0]
            · simp [termFn, hNI, edgeWeight_inr, hlt]
      -- Rewrite LHS as sum over `ValidHead`, `SubType leftChild`, `SubType rightChild`!
      change ∑ N : SubType I, termFn N = _
      rw [← Finset.sum_subset (Finset.subset_univ S_img) hzero_out,
        Finset.sum_image (fun _ _ _ _ h ↦ hcomb_inj h), Fintype.sum_sigma]
      have hfactor : ∀ p : ValidHead,
          (∑ q : SubType (I.leftChild p.1.2 p.2.1) × SubType (I.rightChild p.1.2 p.2.1),
            termFn (combine p q.1 q.2)) =
          C (α w I.len p.1.1 (p.1.2.1 + 1)) *
            projection (booleanAssignment e) (mulGateProd prog p.1.1 I.len (p.1.2.1 + 1)) := by
        intro p
        rcases p with ⟨⟨g, r₁⟩, hlt, hmul⟩
        have hdisj := children_subIntervals_disjoint I r₁ hlt
        obtain ⟨op, ws, hLg⟩ : ∃ op ws, prog.lines g = ⟨op, ws⟩ :=
          ⟨(prog.lines g).op, (prog.lines g).wires, rfl⟩
        have hop : op = .mul := by simpa [hLg] using hmul
        subst hop
        rw [Fintype.sum_prod_type]
        refine ?_
        · have hterm_split : ∀ (N₁ : SubType (I.leftChild r₁ hlt))
              (N₂ : SubType (I.rightChild r₁ hlt)),
              termFn (combine ⟨(g, r₁), hlt, hmul⟩ N₁ N₂) =
                C (α w I.len g (r₁.1 + 1)) *
                  (((match N₁.1 (I.leftChild r₁ hlt) with
                     | none => C 0
                     | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ hlt).len lbl)) *
                    ∏ J ∈ subIntervals (I.leftChild r₁ hlt), intervalWeight prog α₁ α e N₁.1 J) *
                   ((match N₂.1 (I.rightChild r₁ hlt) with
                     | none => C 0
                     | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ hlt).len lbl)) *
                    ∏ J ∈ subIntervals (I.rightChild r₁ hlt),
                      intervalWeight prog α₁ α e N₂.1 J)) := by
            intro N₁ N₂
            let N := (combine ⟨(g, r₁), hlt, hmul⟩ N₁ N₂).1
            have hNI : N I = some (.inr (g, r₁)) := by simp [N, combine]
            have hNL : N (I.leftChild r₁ hlt) = N₁.1 (I.leftChild r₁ hlt) := by
              have hne : I.leftChild r₁ hlt ≠ I :=
                (Finset.mem_erase.mp (hdisj.2.2.2.1 (self_mem_subIntervals _))).1
              simp [N, combine, hne, self_mem_subIntervals]
            have hNR : N (I.rightChild r₁ hlt) = N₂.1 (I.rightChild r₁ hlt) := by
              have hne : I.rightChild r₁ hlt ≠ I :=
                (Finset.mem_erase.mp (hdisj.2.2.2.2 (self_mem_subIntervals _))).1
              have hnL : I.rightChild r₁ hlt ∉ subIntervals (I.leftChild r₁ hlt) :=
                Finset.disjoint_right.mp hdisj.1 (self_mem_subIntervals _)
              simp [N, combine, hne, hnL, self_mem_subIntervals]
            have hprod_split :
                ∏ J ∈ subIntervals I, intervalWeight prog α₁ α e N J =
                  intervalWeight prog α₁ α e N I *
                  (∏ J ∈ subIntervals (I.leftChild r₁ hlt), intervalWeight prog α₁ α e N₁.1 J) *
                  (∏ J ∈ subIntervals (I.rightChild r₁ hlt),
                    intervalWeight prog α₁ α e N₂.1 J) := by
              rw [← Finset.mul_prod_erase (subIntervals I) _ (self_mem_subIntervals I)]
              have hsubU : subIntervals (I.leftChild r₁ hlt) ∪ subIntervals (I.rightChild r₁ hlt) ⊆
                  (subIntervals I).erase I :=
                Finset.union_subset hdisj.2.2.2.1 hdisj.2.2.2.2
              rw [← Finset.prod_subset hsubU, Finset.prod_union hdisj.1, mul_assoc]
              · congr 2
                · refine Finset.prod_congr rfl fun J hJ ↦ ?_
                  have hJneI : J ≠ I := fun h ↦ hdisj.2.1 (h ▸ hJ)
                  refine intervalWeight_congr prog α₁ α e (by simp [N, combine, hJneI, hJ])
                    (fun r₁' hlt' ↦ ?_) (fun r₁' hlt' ↦ ?_)
                  · have hJL := leftChild_mem_subIntervals hJ r₁' hlt'
                    have hJLneI : J.leftChild r₁' hlt' ≠ I := fun h ↦ hdisj.2.1 (h ▸ hJL)
                    simp [N, combine, hJL, hJLneI]
                  · have hJR := rightChild_mem_subIntervals hJ r₁' hlt'
                    have hJRneI : J.rightChild r₁' hlt' ≠ I := fun h ↦ hdisj.2.1 (h ▸ hJR)
                    simp [N, combine, hJR, hJRneI]
                · refine Finset.prod_congr rfl fun J hJ ↦ ?_
                  have hJneI : J ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hJ)
                  have hJnL : J ∉ subIntervals (I.leftChild r₁ hlt) :=
                    Finset.disjoint_right.mp hdisj.1 hJ
                  refine intervalWeight_congr prog α₁ α e (by simp [N, combine, hJneI, hJnL, hJ])
                    (fun r₁' hlt' ↦ ?_) (fun r₁' hlt' ↦ ?_)
                  · have hJL := leftChild_mem_subIntervals hJ r₁' hlt'
                    have hJLneI : J.leftChild r₁' hlt' ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hJL)
                    have hJLnL : J.leftChild r₁' hlt' ∉ subIntervals (I.leftChild r₁ hlt) :=
                      Finset.disjoint_right.mp hdisj.1 hJL
                    simp [N, combine, hJL, hJLneI, hJLnL]
                  · have hJR := rightChild_mem_subIntervals hJ r₁' hlt'
                    have hJRneI : J.rightChild r₁' hlt' ≠ I := fun h ↦ hdisj.2.2.1 (h ▸ hJR)
                    have hJRnL : J.rightChild r₁' hlt' ∉ subIntervals (I.leftChild r₁ hlt) :=
                      Finset.disjoint_right.mp hdisj.1 hJR
                    simp [N, combine, hJR, hJRneI, hJRnL]
              · intro J hJ hnotU
                have hJneI : J ≠ I := (Finset.mem_erase.mp hJ).1
                have hJnL : J ∉ subIntervals (I.leftChild r₁ hlt) :=
                  fun h ↦ hnotU (Finset.mem_union_left _ h)
                have hJnR : J ∉ subIntervals (I.rightChild r₁ hlt) :=
                  fun h ↦ hnotU (Finset.mem_union_right _ h)
                exact intervalWeight_none prog α₁ α e N (by simp [N, combine, hJneI, hJnL, hJnR])
            have hIw : intervalWeight prog α₁ α e N I =
                (match N₁.1 (I.leftChild r₁ hlt) with
                 | none => C 0
                 | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ hlt).len lbl)) *
                (match N₂.1 (I.rightChild r₁ hlt) with
                 | none => C 0
                 | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ hlt).len lbl)) := by
              rw [intervalWeight_inr_mul prog α₁ α e N hNI hlt hLg, hNL, hNR]
              cases N₁.1 (I.leftChild r₁ hlt) <;> cases N₂.1 (I.rightChild r₁ hlt) <;> rfl
            change (match N I with
              | none => C 0
              | some lbl => C (edgeWeight α₁ α w I.len lbl)) *
              (∏ J ∈ subIntervals I, intervalWeight prog α₁ α e N J) = _
            rw [hprod_split, hNI, hIw]
            dsimp only
            rw [edgeWeight_inr]
            simp only [hlen2, hlt, and_self, ↓reduceIte]
            ring
          simp_rw [hterm_split, ← Finset.mul_sum, ← Finset.sum_mul]
          have hLlen : (I.leftChild r₁ hlt).len = r₁.1 + 1 := I.len_leftChild r₁ hlt
          have hRlen : (I.rightChild r₁ hlt).len = I.len - (r₁.1 + 1) := I.len_rightChild r₁ hlt
          have hlt' : r₁.1 + 1 < I.len := hlt
          have hlenL_lt : (I.leftChild r₁ hlt).len < len := by omega
          have hlenR_lt : (I.rightChild r₁ hlt).len < len := by omega
          rw [ih (I.leftChild r₁ hlt).len hlenL_lt (I.leftChild r₁ hlt) rfl (ws 0),
            ih (I.rightChild r₁ hlt).len hlenR_lt (I.rightChild r₁ hlt) rfl (ws 1),
            hLlen, hRlen, ← map_mul, mulGateProd_eq_of_line hLg]
      simp_rw [hfactor]
      -- Match the sum over `ValidHead` with `hα w I.len hlen2`!
      rw [hα w I.len hlen2, map_sum]
      simp_rw [map_sum, map_mul, projection_C]
      have hIlen_le : I.len ≤ d := I.len_le
      have hrhs_fin :
          (∑ g : Fin s, ∑ r₁ ∈ Finset.Ico 1 I.len,
            C (α w I.len g r₁) * projection (booleanAssignment e) (mulGateProd prog g I.len r₁)) =
          ∑ p : Fin s × Fin d,
            if p.2.1 + 1 < I.len ∧ (prog.lines p.1).op = .mul then
              C (α w I.len p.1 (p.2.1 + 1)) *
                projection (booleanAssignment e) (mulGateProd prog p.1 I.len (p.2.1 + 1))
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hmul : (prog.lines g).op = .mul
        · have hIco : ∑ r₁ ∈ Finset.Ico 1 I.len,
              C (α w I.len g r₁) * projection (booleanAssignment e) (mulGateProd prog g I.len r₁) =
              ∑ r₁ ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 + 1 < I.len),
                C (α w I.len g (r₁.1 + 1)) *
                  projection (booleanAssignment e) (mulGateProd prog g I.len (r₁.1 + 1)) := by
            symm
            refine Finset.sum_nbij (fun j : Fin d ↦ j.1 + 1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
              (fun r₁ hr₁ ↦ by
                have hr₁' := Finset.mem_Ico.mp hr₁
                exact ⟨⟨r₁ - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change r₁ - 1 + 1 < I.len; omega⟩,
                  by change r₁ - 1 + 1 = r₁; omega⟩)
              (fun _ _ ↦ rfl)
          rw [hIco, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [hmul]
        · have hL0 : ∑ r₁ ∈ Finset.Ico 1 I.len,
              C (α w I.len g r₁) * projection (booleanAssignment e) (mulGateProd prog g I.len r₁) =
              0 :=
            Finset.sum_eq_zero fun r₁ _ ↦ by simp [hnonmul w I.len g r₁ hmul]
          have hR0 : ∑ j : Fin d,
              (if j.1 + 1 < I.len ∧ (prog.lines g).op = .mul then
                C (α w I.len g (j.1 + 1)) *
                  projection (booleanAssignment e) (mulGateProd prog g I.len (j.1 + 1))
              else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hmul]
          rw [hL0, hR0]
      rw [hrhs_fin, ← Finset.sum_filter]
      symm
      exact Finset.sum_subtype
        (Finset.univ.filter fun p : Fin s × Fin d ↦
          p.2.1 + 1 < I.len ∧ (prog.lines p.1).op = .mul)
        (fun p ↦ by simp)
        (fun p ↦ C (α w I.len p.1 (p.2.1 + 1)) *
          projection (booleanAssignment e) (mulGateProd prog p.1 I.len (p.2.1 + 1)))


private theorem domainClauseSum_pt_eq_booleanSum {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (c : Circuit (arithSignature K) (k + m) 1) (hdeg : (c.polynomial 0).totalDegree ≤ d)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (hsize : c.size = s) :
    let prog : Program (arithSignature K) (k + m) s := hsize ▸ c.program
    let out : Wire (k + m) s := hsize ▸ c.outputs 0
    (∀ w, homogeneousComponent 0 (prog.trace (arithInterpretationWith K C) X w) = C (c0 w)) →
    (∀ w, homogeneousComponent 1 (prog.trace (arithInterpretationWith K C) X w) =
      ∑ i : Fin (k + m), C (α₁ w i) * X i) →
    (∀ w r g r₁, (prog.lines g).op ≠ .mul → α w r g r₁ = 0) →
    (∀ w r, 2 ≤ r →
      homogeneousComponent r (prog.trace (arithInterpretationWith K C) X w) =
        ∑ g : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
          C (α w r g r₁) * mulGateProd prog g r r₁) →
    domainClauseSum (ptLits (k := k) (m := m) (s := s) (d := d))
      (ptWeight prog out c0 α₁ α) Empty.elim = booleanSum m (c.polynomial 0) := by
  subst hsize
  let s := c.size
  intro prog out hc0 hα₁ hnonmul hα
  -- Equiv splitting `∀ x : PTDom m d, PTFib k m s d x` into `(e, r, N)`.
  let domEquiv : (∀ x : PTDom m d, PTFib k m s d x) ≃
      (Fin m → Bool) × Fin (d + 1) × (IntIdx d → Option (PTLabel k m s d)) :=
    { toFun := fun τ ↦ (fun q ↦ τ (.inr (.inl q)), τ (.inl ()), fun I ↦ τ (.inr (.inr I)))
      invFun := fun ⟨e, r, N⟩ x ↦ match x with
        | .inl () => r
        | .inr (.inl q) => e q
        | .inr (.inr I) => N I
      left_inv := fun τ ↦ funext fun x ↦ by rcases x with ⟨⟩ | q | I <;> rfl
      right_inv := fun ⟨e, r, N⟩ ↦ rfl }
  unfold domainClauseSum
  rw [← domEquiv.symm.sum_comp, Fintype.sum_prod_type, booleanSum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hpoly_sum : c.polynomial 0 =
      ∑ r : Fin (d + 1), homogeneousComponent r.1 (c.polynomial 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ homogeneousComponent r (c.polynomial 0)) (d + 1)]
    have hsup : ∀ r ∈ (c.polynomial 0).support, r.degree < d + 1 :=
      fun r hr ↦ Nat.lt_succ_of_le ((le_totalDegree hr).trans hdeg)
    ext ev
    rw [coeff_sum]
    by_cases hev : ev.degree < d + 1
    · rw [Finset.sum_eq_single ev.degree]
      · simp [coeff_homogeneousComponent]
      · intro r _ hr; simp [coeff_homogeneousComponent, Ne.symm hr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hev) hnot
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hev (hsup ev (mem_support_iff.mpr hne))
      · intro r hr
        have := Finset.mem_range.mp hr
        simp only [coeff_homogeneousComponent]
        exact ite_eq_right (by omega)
  conv_rhs => rw [hpoly_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm_eq : ∀ N : IntIdx d → Option (PTLabel k m s d),
      (∏ κ : PTClause k m s d, ptTerm prog out c0 α₁ α (domEquiv.symm (e, r, N)) κ) =
        (if h : 0 < r.1 then
          match N ⟨(0, r), h⟩ with
          | none => C 0
          | some lbl => C (edgeWeight α₁ α out r.1 lbl)
         else C (c0 out)) *
        (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
        (if AllSpawned r N then 1 else 0) := by
    intro N
    set τ := domEquiv.symm (e, r, N)
    rw [prod_ptClause_eq, prod_root_clauses, Finset.prod_mul_distrib, prod_unspawned_eq,
      ← mul_assoc]
    have hprod :
        (∏ I : IntIdx d,
          ((∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p)) *
           (∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q))) *
          (∏ g : Fin s, ∏ r₁ : Fin d,
            ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) *
            (∏ opt : Option (PTLabel k m s d),
              ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt)) *
            (∏ opt : Option (PTLabel k m s d),
              ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt)))) =
        ∏ I : IntIdx d, intervalWeight prog α₁ α e N I := by
      refine Finset.prod_congr rfl fun I _ ↦ ?_
      rw [prod_leaf_mul_node_eq_intervalWeight]
      rfl
    rw [hprod]
    congr 1
    congr 1
    by_cases hr' : 0 < r.1
    · refine Eq.trans (dite_eq_left_of_eq_true (eq_true hr')) ?_
      symm
      refine Eq.trans (dite_eq_left_of_eq_true (eq_true hr')) ?_
      symm
      cases hN : N ⟨(0, r), hr'⟩ <;> simp only [τ, domEquiv, Equiv.coe_fn_symm_mk, hN]
    · refine Eq.trans (dite_eq_right hr') ?_
      symm
      exact dite_eq_right hr'
  change ∑ N : IntIdx d → Option (PTLabel k m s d),
    ∏ κ : PTClause k m s d, ptTerm prog out c0 α₁ α (domEquiv.symm (e, r, N)) κ = _
  simp_rw [hterm_eq]
  by_cases hr : 0 < r.1
  · let I_r : IntIdx d := ⟨(0, r), hr⟩
    have hI_len : I_r.len = r.1 := by rw [IntIdx.len_eq]; simp [I_r]
    let ReachSet : Finset (IntIdx d → Option (PTLabel k m s d)) :=
      Finset.univ.filter fun N ↦ ∀ J, N J ≠ none → IsReachableFrom N (d + 1) I_r J
    have hzero_N : ∀ N ∈ (Finset.univ : Finset (IntIdx d → Option (PTLabel k m s d))),
        N ∉ ReachSet →
        (if h : 0 < r.1 then
          match N ⟨(0, r), h⟩ with
          | none => C 0
          | some lbl => C (edgeWeight α₁ α out r.1 lbl)
         else C (c0 out)) *
        (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
        (if AllSpawned r N then 1 else 0) = 0 := by
      intro N _ hnot
      have hnotsp : ¬ AllSpawned r N := fun hsp ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, allSpawned_reachable hr hsp⟩)
      simp [hnotsp]
    rw [← Finset.sum_subset (Finset.subset_univ ReachSet) hzero_N]
    have hsum_dite :
        ∑ N ∈ ReachSet,
          (if h : 0 < r.1 then
            match N ⟨(0, r), h⟩ with
            | none => C 0
            | some lbl => C (edgeWeight α₁ α out r.1 lbl)
           else C (c0 out)) *
          (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
          (if AllSpawned r N then 1 else 0) =
        ∑ N ∈ ReachSet,
          (match N I_r with
           | none => C 0
           | some lbl => C (edgeWeight α₁ α out r.1 lbl)) *
          (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
          (if AllSpawned r N then 1 else 0) :=
      Finset.sum_congr rfl fun N _ ↦
        congrArg (fun x ↦ x * (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
          (if AllSpawned r N then 1 else 0)) (dite_eq_left_of_eq_true (eq_true hr))
    rw [hsum_dite]
    have hmem_reach : ∀ N, N ∈ ReachSet ↔ ∀ J, N J ≠ none → IsReachableFrom N (d + 1) I_r J :=
      fun N ↦ by simp only [ReachSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub_rw := Finset.sum_subtype (F := inferInstance) ReachSet hmem_reach
      (fun N ↦ (match N I_r with
        | none => C 0
        | some lbl => C (edgeWeight α₁ α out r.1 lbl)) *
        (∏ I : IntIdx d, intervalWeight prog α₁ α e N I) *
        (if AllSpawned r N then 1 else 0))
    rw [hsub_rw]
    have hcongr : ∀ N : { N : IntIdx d → Option (PTLabel k m s d) //
        ∀ J, N J ≠ none → IsReachableFrom N (d + 1) I_r J },
        (match N.1 I_r with
         | none => C 0
         | some lbl => C (edgeWeight α₁ α out r.1 lbl)) *
        (∏ I : IntIdx d, intervalWeight prog α₁ α e N.1 I) *
        (if AllSpawned r N.1 then 1 else 0) =
        (match N.1 I_r with
         | none => C 0
         | some lbl => C (edgeWeight α₁ α out I_r.len lbl)) *
        ∏ J ∈ subIntervals I_r, intervalWeight prog α₁ α e N.1 J := by
      intro N
      have hsp : AllSpawned r N.1 := allSpawned_of_reachable hr N.2
      rw [ite_eq_left hsp, mul_one, hI_len]
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ (subIntervals I_r))]
      intro J _ hJnot
      have hJnone : N.1 J = none := by
        by_contra hne
        exact hJnot (mem_subIntervals.mpr (isReachableFrom_sub (N.2 J hne)))
      exact intervalWeight_none prog α₁ α e N.1 hJnone
    simp_rw [hcongr]
    have hsub :=
      sum_subtree_eq_homogeneousComponent prog α₁ α hα₁ hnonmul hα e I_r.len I_r rfl out
    refine Eq.trans ?_ (hsub.trans (by rw [hI_len]; rfl))
    exact Finset.sum_congr (by ext x; simp) fun x _ ↦ by cases x.1 I_r <;> rfl
  · have hr0 : r = (0 : Fin (d + 1)) := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hr0
    rw [Finset.sum_eq_single (fun _ : IntIdx d ↦ (none : Option (PTLabel k m s d)))]
    · let noneN : IntIdx d → Option (PTLabel k m s d) := fun _ ↦ none
      have hsp : AllSpawned (0 : Fin (d + 1)) noneN := fun _ h ↦ absurd rfl h
      have hprod : ∏ I : IntIdx d, intervalWeight prog α₁ α e noneN I = 1 :=
        Finset.prod_eq_one fun I _ ↦ intervalWeight_none prog α₁ α e noneN rfl
      refine Eq.trans (b := C (c0 out)) ?_ ?_
      · refine Eq.trans (b := (C (c0 out) * 1) * 1) ?_ (by rw [mul_one, mul_one])
        congr 1
        · congr 1
        · exact ite_eq_left hsp
      · change C (c0 out) = projection (booleanAssignment e) (homogeneousComponent 0
          (prog.trace (arithInterpretationWith K C) X out))
        rw [hc0 out, projection_C]
    · intro N _ hNne
      have hnotsp : ¬ AllSpawned (0 : Fin (d + 1)) N := fun hsp ↦
        hNne (funext fun I ↦ allSpawned_zero hsp I)
      simp [hnotsp]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Polynomial variable-count bound for the parse-tree permanent reduction. -/
@[expose] def ptNumVars (k m s d : ℕ) : ℕ :=
  (d + 1) + 2 * m + (d + 1) ^ 2 * (k + m + s * d + 1)

/-- Polynomial literal-count bound for the parse-tree clauses. -/
@[expose] def ptNumLits (k m s d : ℕ) : ℕ :=
  1 + 2 * (d + 1) * (k + m + s * d + 1) +
    (d + 1) ^ 2 * (k + 2 * m) +
    (d + 1) ^ 2 * s * d * (1 + 4 * (k + m + s * d + 1)) +
    (d + 1) ^ 2 * (2 + (d + 1) ^ 2 * s * d)

/-- Polynomial affine-permanent grid dimension bound for the parse-tree reduction. -/
@[expose] def ptGridSize (k m s d : ℕ) : ℕ :=
  3 * (ptNumLits k m s d + ptNumVars k m s d + 2 * (ptNumVars k m s d) ^ 2)

/-- Explicit polynomial dimension bound for the parse-tree permanent reduction. -/
@[expose] def ptPermSize (k m s d : ℕ) : ℕ :=
  ptGridSize k m s d + 2 * (ptGridSize k m s d * ptGridSize k m s d)

/-- Strip the vacuous `Empty` left summand from `oneHotLits`. -/
private def stripEmpty {V : Type*} (l : List ((Empty ⊕ V) × Bool)) : List (V × Bool) :=
  l.filterMap fun ⟨x, b⟩ ↦ match x with | .inl e => e.elim | .inr v => some (v, b)

private theorem stripEmpty_length {V : Type*} (l : List ((Empty ⊕ V) × Bool)) :
    (stripEmpty l).length = l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e | v, b⟩
    · exact e.elim
    · rw [stripEmpty, List.filterMap_cons, List.length_cons]
      exact congrArg (· + 1) ih

private theorem mem_stripEmpty {V : Type*} {l : List ((Empty ⊕ V) × Bool)} {p : V × Bool} :
    p ∈ stripEmpty l ↔ (.inr p.1, p.2) ∈ l := by
  induction l with
  | nil => simp [stripEmpty]
  | cons hd tl ih =>
    rcases hd with ⟨e | v, b⟩
    · exact e.elim
    · rw [stripEmpty, List.filterMap_cons, List.mem_cons, List.mem_cons]
      change p = (v, b) ∨ p ∈ stripEmpty tl ↔
        (Sum.inr p.1, p.2) = (Sum.inr v, b) ∨ (Sum.inr p.1, p.2) ∈ tl
      rw [ih]
      simp [Prod.ext_iff]

private theorem clauseSum_stripEmpty {R V Θ : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    [Fintype Θ] (rawLits : Θ → List ((Empty ⊕ V) × Bool)) (wt : Θ → R) :
    clauseSum (fun κ ↦ stripEmpty (rawLits κ)) wt = clauseSumWith rawLits wt Empty.elim := by
  unfold clauseSum clauseSumWith
  refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun κ _ ↦ ?_
  have hiff : (∀ l ∈ stripEmpty (rawLits κ), a l.1 = l.2) ↔
      (∀ l ∈ rawLits κ, Sum.elim Empty.elim a l.1 = l.2) := by
    constructor
    · intro h l hl
      rcases l with ⟨e | v, b⟩
      · exact e.elim
      · exact h (v, b) (mem_stripEmpty.mpr hl)
    · intro h l hl
      exact h (.inr l.1, l.2) (mem_stripEmpty.mp hl)
  by_cases h : ∀ l ∈ rawLits κ, Sum.elim Empty.elim a l.1 = l.2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private theorem permFamily_poly_eq {K : Type} [CommSemiring K] (n : ℕ) :
    (permFamily K).poly n = (genericMatrix K n).permanent := rfl

/-- Every `booleanSum m (c.polynomial 0)` of an arithmetic circuit over a field `K` (`2 ≠ 0`) is
a projection of `(permFamily K).poly (ptPermSize k m c.size d)`. -/
theorem isProjection_booleanSum_permanent {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {k m d : ℕ} (c : Circuit (arithSignature K) (k + m) 1)
    (hdeg : (c.polynomial 0).totalDegree ≤ d) :
    IsProjection (booleanSum m (c.polynomial 0))
      ((permFamily K).poly (ptPermSize k m c.size d)) := by
  classical
  set s := c.size
  obtain ⟨c0, α₁, α, hc0, hα₁, hnonmul, hα⟩ := exists_program_hom_decomp c.program
  let V := Σ x : PTDom m d, PTFib k m s d x
  let Θ₀ := PTClause k m s d
  let Θ := Θ₀ ⊕ PTDom m d ⊕ (V × V)
  let rawLits := oneHotLits (E := PTFib k m s d) (ptLits (k := k) (m := m) (s := s) (d := d))
  let lits : Θ → List (V × Bool) := fun κ ↦ stripEmpty (rawLits κ)
  let wt : Θ → MvPolynomial (Fin k) K := oneHotWeights (ptWeight c.program (c.outputs 0) c0 α₁ α)
  have hclause_eq : clauseSum lits wt = booleanSum m (c.polynomial 0) := by
    have h1 : domainClauseSum (ptLits (k := k) (m := m) (s := s) (d := d))
        (ptWeight c.program (c.outputs 0) c0 α₁ α) Empty.elim = booleanSum m (c.polynomial 0) :=
      domainClauseSum_pt_eq_booleanSum c hdeg c0 α₁ α rfl hc0 hα₁ hnonmul hα
    rw [← h1, domainClauseSum_eq_clauseSumWith]
    exact clauseSum_stripEmpty rawLits wt
  have hne : ∀ κ : Θ, lits κ ≠ [] := by
    intro κ
    rw [← List.length_pos_iff, stripEmpty_length, List.length_pos_iff]
    rcases κ with κ₀ | x | ⟨p, q⟩
    · exact ptLits_ne_nil κ₀
    · simp only [rawLits, oneHotLits, ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
      exact Finset.univ_nonempty.ne_empty
    · simp [rawLits, oneHotLits]
  have hocc : ∀ v : V, ∃ κ : Θ, ∃ l ∈ lits κ, l.1 = v := by
    intro v
    refine ⟨.inr (.inl v.1), (v, false), ?_, rfl⟩
    rw [mem_stripEmpty]
    simp only [rawLits, oneHotLits, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.mk.injEq, Sum.inr.injEq, and_true]
    exact ⟨v.2, rfl⟩
  have hwt : ∀ κ : Θ, (∃ p : Fin k, wt κ = X p) ∨ ∃ a : K, wt κ = C a := by
    rintro (κ₀ | x | ⟨p, q⟩)
    · exact ptWeight_isVarOrConst c.program (c.outputs 0) c0 α₁ α κ₀
    · exact Or.inr ⟨0, by simp [wt, oneHotWeights]⟩
    · simp only [wt, oneHotWeights]
      split_ifs
      · exact Or.inr ⟨0, by simp⟩
      · exact Or.inr ⟨1, by simp⟩
  -- Bound the total literal count `∑ κ : Θ, (lits κ).length`.
  have hcardV : Fintype.card V ≤ (d + 1) + 2 * m + (d + 1) ^ 2 * (k + m + s * d + 1) :=
    card_ptDomSigma_le k m s d
  have hraw_len : ∑ κ : Θ₀, (ptLits (k := k) (m := m) (s := s) (d := d) κ).length ≤
      1 + 2 * (d + 1) * (k + m + s * d + 1) +
      (d + 1) ^ 2 * (k + 2 * m) +
      (d + 1) ^ 2 * s * d * (1 + 4 * (k + m + s * d + 1)) +
      (d + 1) ^ 2 * (2 + (d + 1) ^ 2 * s * d) :=
    sum_card_ptLits_le k m s d
  have hsum_len : 3 * ∑ κ : Θ, (lits κ).length ≤ ptGridSize k m s d := by
    have hsplit : ∑ κ : Θ, (lits κ).length =
        (∑ κ₀ : Θ₀, (ptLits (k := k) (m := m) (s := s) (d := d) κ₀).length) +
        Fintype.card V + 2 * (Fintype.card V) ^ 2 := by
      simp_rw [lits, stripEmpty_length]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
      congr 1
      · congr 1
        simp only [rawLits, oneHotLits, List.length_map, Finset.length_toList, Finset.card_univ]
        exact Fintype.card_sigma.symm
      · simp only [rawLits, oneHotLits, List.length_cons, List.length_nil, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, smul_eq_mul, sq]
        ring
    rw [hsplit]
    have hV2 : Fintype.card V ^ 2 ≤ (ptNumVars k m s d) ^ 2 := Nat.pow_le_pow_left hcardV 2
    exact Nat.mul_le_mul_left 3
      (Nat.add_le_add (Nat.add_le_add hraw_len hcardV) (Nat.mul_le_mul_left 2 hV2))
  have haff : IsAffineProjection (clauseSum lits wt) ((permFamily K).poly (ptGridSize k m s d)) :=
    GridComplete.isAffineProjection_clauseSum (gridComplete_permFamily h2)
      lits hne hocc wt hwt hsum_len
  rw [hclause_eq, permFamily_poly_eq] at haff
  have hproj := isProjection_permanent_of_isAffineProjection haff
  have hsz : ptGridSize k m s d + 2 * (ptGridSize k m s d * ptGridSize k m s d) =
      ptPermSize k m c.size d := rfl
  rw [hsz, ← permFamily_poly_eq] at hproj
  exact hproj

private theorem polynomiallyBounded_ptPermSize {k m s d : ℕ → ℕ}
    (hk : PolynomiallyBounded k) (hm : PolynomiallyBounded m)
    (hs : PolynomiallyBounded s) (hd : PolynomiallyBounded d) :
    PolynomiallyBounded fun n ↦ ptPermSize (k n) (m n) (s n) (d n) := by
  have hd1 : PolynomiallyBounded fun n ↦ d n + 1 := hd.add (PolynomiallyBounded.const 1)
  have hd1sq : PolynomiallyBounded fun n ↦ (d n + 1) ^ 2 := hd1.pow 2
  have hsd : PolynomiallyBounded fun n ↦ s n * d n := hs.mul hd
  have hlab : PolynomiallyBounded fun n ↦ k n + m n + s n * d n + 1 :=
    ((hk.add hm).add hsd).add (PolynomiallyBounded.const 1)
  have hM : PolynomiallyBounded fun n ↦ ptNumVars (k n) (m n) (s n) (d n) :=
    (hd1.add ((PolynomiallyBounded.const 2).mul hm)).add (hd1sq.mul hlab)
  have hL : PolynomiallyBounded fun n ↦ ptNumLits (k n) (m n) (s n) (d n) :=
    ((((PolynomiallyBounded.const 1).add
        (((PolynomiallyBounded.const 2).mul hd1).mul hlab)).add
      (hd1sq.mul (hk.add ((PolynomiallyBounded.const 2).mul hm)))).add
      (((hd1sq.mul hs).mul hd).mul
        ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 4).mul hlab)))).add
      (hd1sq.mul ((PolynomiallyBounded.const 2).add ((hd1sq.mul hs).mul hd)))
  have hS0 : PolynomiallyBounded fun n ↦ ptGridSize (k n) (m n) (s n) (d n) :=
    (PolynomiallyBounded.const 3).mul
      ((hL.add hM).add ((PolynomiallyBounded.const 2).mul (hM.pow 2)))
  exact hS0.add ((PolynomiallyBounded.const 2).mul (hS0.mul hS0))

/-- Valiant's theorem: over any field `K` with `2 ≠ 0`, the
permanent family `permFamily K` is `VNP`-complete under p-projections. -/
theorem permFamily_isVNPComplete {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    IsVNPComplete (permFamily K) := by
  refine ⟨permFamily_mem_VNP, fun f hf ↦ ?_⟩
  obtain ⟨m, g, ⟨⟨hvars, hdeg⟩, c, hsize, hcg⟩, hfg⟩ := hf
  have hfv : PolynomiallyBounded f.vars := hvars.mono_of_le fun _ ↦ Nat.le_add_right _ _
  have hm : PolynomiallyBounded m := hvars.mono_of_le fun _ ↦ Nat.le_add_left _ _
  refine ⟨fun n ↦ ptPermSize (f.vars n) (m n) (c n).size (g n).totalDegree,
    polynomiallyBounded_ptPermSize hfv hm hsize hdeg, fun n ↦ ?_⟩
  have hcg' : (c n).polynomial 0 = g n := hcg n
  rw [hfg n, ← hcg']
  exact isProjection_booleanSum_permanent h2 (c n) (by rw [hcg'])

end ValiantCompleteness

end CslibFrontier.Computability.Circuit.Arithmetic
