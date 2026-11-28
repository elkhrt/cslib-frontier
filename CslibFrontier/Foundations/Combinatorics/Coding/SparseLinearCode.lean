module

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Computability.Circuit.Boolean.DepthThree.SatisfiabilityCoding

/-!
# Regular Low-Density Parity-Check Codes as Single $k$-CNFs

This module formalizes Gallager's probabilistic construction of $(3, 6)$-regular binary linear
low-density parity-check (LDPC) codes of rate at least $1 / 2$ and linear minimum Hamming distance
$\Omega(n)$ whose characteristic functions are computed by single $6$-CNF formulas of linear size
$16 n$, strictly under standard Lean axioms.

## Main results

- `CslibFrontier.Coding.exists_sixCNF_linear_code`: for every $m \ge 1$ and $n = 6 m$, there exists
  a
  $6$-CNF $\varphi$ on $n$ variables of length $96 m = 16 n$ whose satisfying set has size at least
  $2^{3 m} = 2^{n / 2}$ and pairwise Hamming distance at least $2 \lfloor m / 200000 \rfloor + 1$.

-/

public section

namespace CslibFrontier.Coding

open Finset Cslib Cslib.Logic.PL CslibFrontier.BooleanFunction

/-- Lower bound `(n / r)^r ≤ n.choose r` for `r ≤ n`. -/
private lemma div_pow_le_choose {n r : ℕ} (hr : r ≤ n) :
    ((n : ℝ) / (r : ℝ)) ^ r ≤ (n.choose r : ℝ) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hrle : r ≤ n := Nat.le_of_succ_le_succ hr
      have hstep : ((n + 1 : ℕ) : ℝ) * ((n.choose r : ℝ)) =
          ((r + 1 : ℕ) : ℝ) * (((n + 1).choose (r + 1) : ℕ) : ℝ) := by
        have h := Nat.add_one_mul_choose_eq n r
        have h' : (n + 1) * n.choose r = (r + 1) * (n + 1).choose (r + 1) := by
          linarith [mul_comm ((n + 1).choose (r + 1)) (r + 1)]
        exact_mod_cast h'
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hchoose_eq : (((n + 1).choose (r + 1) : ℕ) : ℝ) =
          (((n + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (n.choose r : ℝ) := by
        field_simp [ne_of_gt hr1_pos]
        linarith
      rw [hchoose_eq, pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp
      · have hratio : ((n + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
          rw [div_le_div_iff₀ hr1_pos hr_pos]
          have hnr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrle
          push_cast; nlinarith
        exact le_trans (pow_le_pow_left₀ (by positivity) hratio r) (ih hrle)

/-- Upper bound `m.choose t * t! ≤ m ^ t`. -/
private lemma choose_mul_fact_le_pow (m t : ℕ) :
    (m.choose t : ℝ) * (t.factorial : ℝ) ≤ (m : ℝ) ^ t := by
  have h : m.choose t * t.factorial ≤ m ^ t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m t
  exact_mod_cast h

/-- Given a block of `k` coordinates `g : Fin k → Fin n`, build the `2 ^ (k - 1)`-clause `k`-CNF
checking that the XOR of those `k` bits is `false`. -/
private noncomputable def blockParityCNF {n k : ℕ} (g : Fin k → Fin n) : CNF (Fin n) :=
  ((Finset.univ.filter fun a : Fin k → Bool ↦ parity k a = true).toList).map fun a ↦
    (List.finRange k).map fun j ↦ (g j, !a j)

private lemma blockParityCNF_width {n k : ℕ} (g : Fin k → Fin n) :
    ∀ c ∈ blockParityCNF g, c.length ≤ k := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
  simp

private lemma blockParityCNF_length {n k : ℕ} (hk : 1 ≤ k) (g : Fin k → Fin n) :
    (blockParityCNF g).length = 2 ^ (k - 1) := by
  simp [blockParityCNF, card_parity_true hk]

private lemma blockParityCNF_eval_eq_true_iff {n k : ℕ} (g : Fin k → Fin n) (x : Fin n → Bool) :
    (blockParityCNF g).eval x = true ↔ parity k (fun j ↦ x (g j)) = false := by
  rw [CNF.eval_eq_true_iff]
  simp only [blockParityCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hall
    by_contra hne
    have htrue : parity k (fun j ↦ x (g j)) = true := by
      cases h : parity k (fun j ↦ x (g j)) <;> simp_all
    have hcl := hall (fun j ↦ x (g j)) htrue
    rw [Clause.eval_eq_true_iff] at hcl
    rcases hcl with ⟨l, hl, hle⟩
    rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
    simp at hle
  · intro hfalse a ha
    rw [Clause.eval_eq_true_iff]
    have hne : (fun j ↦ x (g j)) ≠ a := by
      intro heq; rw [heq, ha] at hfalse; cases hfalse
    have ⟨j, hj⟩ : ∃ j : Fin k, x (g j) ≠ a j := Function.ne_iff.mp hne
    refine ⟨(g j, !a j), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    cases hxj : x (g j) <;> cases haj : a j <;> simp_all

/-- Number of permutations `π : Equiv.Perm (Fin n)` mapping a `w`-subset `W` to a `w`-subset
satisfying predicate `P` equals `w! * (n - w)! * #{U | #U = w ∧ P U}`. -/
private lemma card_perm_preimage_eq {n w : ℕ} (W : Finset (Fin n)) (hW : W.card = w)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ P (W.map π.symm.toEmbedding)) =
      w.factorial * (n - w).factorial *
        #((Finset.univ : Finset (Fin n)).powersetCard w |>.filter P) := by
  classical
  have hfiber : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ W.map π.symm.toEmbedding = U) =
        w.factorial * (n - w).factorial := by
    intro U hU
    have hUcard : U.card = w := (Finset.mem_powersetCard.mp hU).2
    have hUc : Uᶜ.card = n - w := by
      rw [Finset.card_compl, Fintype.card_fin, hUcard]
    have hWc : Wᶜ.card = n - w := by
      rw [Finset.card_compl, Fintype.card_fin, hW]
    have e1 : ↥W ≃ ↥U :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hW, hUcard])
    have e2 : ↥Wᶜ ≃ ↥Uᶜ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hWc, hUc])
    let toPair :
        {π : Equiv.Perm (Fin n) // W.map π.symm.toEmbedding = U} →
          (↥W ≃ ↥U) × (↥Wᶜ ≃ ↥Uᶜ) := fun ⟨π, hπ⟩ ↦
      ( { toFun := fun x ↦ ⟨π.symm x.1, by rw [← hπ]; exact Finset.mem_map_of_mem _ x.2⟩
          invFun := fun y ↦ ⟨π y.1, by
            have hy : y.1 ∈ W.map π.symm.toEmbedding := by rw [hπ]; exact y.2
            rcases Finset.mem_map.mp hy with ⟨x, hx, hxy⟩
            simpa [← hxy] using hx⟩
          left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) },
        { toFun := fun x ↦ ⟨π.symm x.1, by
            rw [Finset.mem_compl, ← hπ]
            intro hmem
            rcases Finset.mem_map.mp hmem with ⟨z, hz, hzx⟩
            have : z = x.1 := π.symm.injective hzx
            exact (Finset.mem_compl.mp x.2) (this ▸ hz)⟩
          invFun := fun y ↦ ⟨π y.1, by
            rw [Finset.mem_compl]
            intro hmem
            have hy' : y.1 ∈ W.map π.symm.toEmbedding :=
              Finset.mem_map.mpr ⟨π y.1, hmem, π.symm_apply_apply y.1⟩
            rw [hπ] at hy'
            exact (Finset.mem_compl.mp y.2) hy'⟩
          left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) } )
    let fromPair :
        (↥W ≃ ↥U) × (↥Wᶜ ≃ ↥Uᶜ) →
          {π : Equiv.Perm (Fin n) // W.map π.symm.toEmbedding = U} := fun ⟨f, g⟩ ↦
      let e : Fin n ≃ Fin n :=
        { toFun := fun y ↦ if hy : y ∈ U then (f.symm ⟨y, hy⟩).1
            else (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
          invFun := fun x ↦ if hx : x ∈ W then (f ⟨x, hx⟩).1
            else (g ⟨x, Finset.mem_compl.mpr hx⟩).1
          left_inv := fun y ↦ by
            by_cases hy : y ∈ U
            · simp [hy, (f.symm ⟨y, hy⟩).2]
            · have hnot : (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ W :=
                Finset.mem_compl.mp (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              simp [hy, hnot]
          right_inv := fun x ↦ by
            by_cases hx : x ∈ W
            · simp [hx, (f ⟨x, hx⟩).2]
            · have hnot : (g ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ U :=
                Finset.mem_compl.mp (g ⟨x, Finset.mem_compl.mpr hx⟩).2
              simp [hx, hnot] }
      ⟨e, by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change (if hx' : x ∈ W then (f ⟨x, hx'⟩).1 else _) ∈ U
          rw [dite_eq_left hx]
          exact (f ⟨x, hx⟩).2
        · intro hy
          refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
          change (if hx' : (f.symm ⟨y, hy⟩).1 ∈ W then (f ⟨_, hx'⟩).1 else _) = y
          rw [dite_eq_left (f.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
    have hbij : Function.Bijective toPair := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fromPair, ?_, ?_⟩
      · rintro ⟨π, hπ⟩
        apply Subtype.ext
        ext y
        by_cases hy : y ∈ U <;> simp [toPair, fromPair]
      · rintro ⟨f, g⟩
        apply Prod.ext
        · ext x; simp [toPair, fromPair]
        · ext x
          have hx : x.1 ∉ W := Finset.mem_compl.mp x.2
          simp [toPair, fromPair, hx]
    have hcard_eq :
        Fintype.card {π : Equiv.Perm (Fin n) // W.map π.symm.toEmbedding = U} =
          Fintype.card ((↥W ≃ ↥U) × (↥Wᶜ ≃ ↥Uᶜ)) :=
      Fintype.card_of_bijective hbij
    rw [Fintype.card_subtype] at hcard_eq
    rw [hcard_eq, Fintype.card_prod, Fintype.card_equiv e1, Fintype.card_equiv e2,
      Fintype.card_coe, Fintype.card_coe, hW, hWc]
  have hpart :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ P (W.map π.symm.toEmbedding)) =
        (((Finset.univ : Finset (Fin n)).powersetCard w).filter P).biUnion fun U ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ W.map π.symm.toEmbedding = U := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hP
      exact ⟨W.map π.symm.toEmbedding, ⟨by simp [hW], hP⟩, rfl⟩
    · rintro ⟨U, ⟨_, hP⟩, rfl⟩
      exact hP
  rw [hpart, Finset.card_biUnion]
  · calc
      ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard w).filter P,
          #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ W.map π.symm.toEmbedding = U)
          = ∑ _U ∈ ((Finset.univ : Finset (Fin n)).powersetCard w).filter P,
              (w.factorial * (n - w).factorial) :=
            Finset.sum_congr rfl fun U hU ↦ hfiber U (Finset.mem_filter.mp hU).1
      _ = w.factorial * (n - w).factorial *
            #(((Finset.univ : Finset (Fin n)).powersetCard w).filter P) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro U₁ _ U₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro π _ h1 h2; exact hne (h1.symm.trans h2)

/-- Number of even-block `(2 * t)`-subsets of `Fin (6 * m)` is at most
`m.choose t * (6 * t).choose (2 * t)`. -/
private lemma card_evenBlock_subsets_le (m t : ℕ) (ht : t ≤ m) :
    let e : Fin m × Fin 6 ≃ Fin (6 * m) :=
      (Equiv.prodComm (Fin m) (Fin 6)).trans finProdFinEquiv
    let block : Fin m → Finset (Fin (6 * m)) := fun b ↦
      Finset.univ.image fun j : Fin 6 ↦ e (b, j)
    #(((Finset.univ : Finset (Fin (6 * m))).powersetCard (2 * t)).filter
        fun U ↦ ∀ b : Fin m, Even #(U ∩ block b)) ≤
      m.choose t * (6 * t).choose (2 * t) := by
  classical
  intro e block
  set E := ((Finset.univ : Finset (Fin (6 * m))).powersetCard (2 * t)).filter
    fun U ↦ ∀ b : Fin m, Even #(U ∩ block b)
  have hblock_card : ∀ b : Fin m, (block b).card = 6 := by
    intro b
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h; exact (Prod.mk.inj (e.injective h)).2
  have hblock_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin m)) block := by
    intro b₁ _ b₂ _ hne
    change Disjoint (block b₁) (block b₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
    exact hne (Prod.mk.inj (e.injective heq)).1.symm
  have hcov : E ⊆ ((Finset.univ : Finset (Fin m)).powersetCard t).biUnion fun T ↦
      (T.biUnion block).powersetCard (2 * t) := by
    intro U hU
    have hUcard : U.card = 2 * t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
    have hUeven : ∀ b, Even #(U ∩ block b) := (Finset.mem_filter.mp hU).2
    set A : Finset (Fin m) := Finset.univ.filter fun b ↦ (U ∩ block b).Nonempty
    have hA_le : A.card ≤ t := by
      have hge2 : ∀ b ∈ A, 2 ≤ #(U ∩ block b) := by
        intro b hb
        have hne : 0 < #(U ∩ block b) :=
          Finset.card_pos.mpr (Finset.mem_filter.mp hb).2
        rcases hUeven b with ⟨c, hc⟩
        omega
      have hsum_ge : 2 * A.card ≤ ∑ b ∈ A, #(U ∩ block b) := by
        calc
          2 * A.card = ∑ _b ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ A, #(U ∩ block b) := Finset.sum_le_sum hge2
      have hU_eq : U = A.biUnion fun b ↦ U ∩ block b := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, A]
        constructor
        · intro hx
          refine ⟨(e.symm x).1, ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩, hx, ?_⟩ <;>
            exact Finset.mem_image.mpr ⟨(e.symm x).2, Finset.mem_univ _, by simp⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      have hsum_eq : ∑ b ∈ A, #(U ∩ block b) = U.card := by
        conv_rhs => rw [hU_eq]
        rw [Finset.card_biUnion]
        intro b₁ _ b₂ _ hne
        exact (hblock_disj trivial trivial hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      omega
    obtain ⟨T, hAT, hTcard⟩ : ∃ T : Finset (Fin m), A ⊆ T ∧ T.card = t := by
      have hle : t - A.card ≤ (Finset.univ \ A).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hle with ⟨B, hBsub, hBcard⟩
      refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint A B := Finset.disjoint_sdiff.mono_right hBsub
      rw [Finset.card_union_of_disjoint hdisj, hBcard]
      omega
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      Finset.mem_powersetCard.mpr ⟨?_, hUcard⟩⟩
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨(e.symm x).1, hAT ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩⟩
      exact Finset.mem_image.mpr ⟨(e.symm x).2, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_image.mpr ⟨(e.symm x).2, Finset.mem_univ _, by simp⟩
  calc
    #E ≤ ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
        #((T.biUnion block).powersetCard (2 * t)) :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    _ = ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard t, (6 * t).choose (2 * t) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.card_powersetCard, Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦
        hblock_disj trivial trivial hne)]
      have hsum : ∑ b ∈ T, (block b).card = 6 * t := by
        simp [hblock_card, hTcard, mul_comm]
      rw [hsum]
    _ = m.choose t * (6 * t).choose (2 * t) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]

/-- **Existence of linear-distance, rate-$\ge 1/2$ $(3, 6)$-LDPC codes accepted by a single
$6$-CNF**: for every $m \ge 1$ and $n = 6 m$, there exists a $6$-CNF $\varphi$ on $n$ variables of
length $96 m = 16 n$ whose satisfying set has cardinality at least $2^{3 m} = 2^{n / 2}$ and
pairwise Hamming distance at least $2 \lfloor m / 200000 \rfloor + 1$. -/
theorem exists_sixCNF_linear_code (m : ℕ) (hm : 1 ≤ m) :
    ∃ φ : CNF (Fin (6 * m)),
      (∀ c ∈ φ, c.length ≤ 6) ∧
      φ.length = 96 * m ∧
      2 ^ (3 * m) ≤ #(Finset.univ.filter fun x : Fin (6 * m) → Bool ↦ φ.eval x = true) ∧
      ∀ x y : Fin (6 * m) → Bool, φ.eval x = true → φ.eval y = true → x ≠ y →
        2 * (m / 200000) + 1 ≤ hammingDist x y := by
  classical
  set n := 6 * m
  let e : Fin m × Fin 6 ≃ Fin n :=
    (Equiv.prodComm (Fin m) (Fin 6)).trans finProdFinEquiv
  let block : Fin m → Finset (Fin n) := fun b ↦
    Finset.univ.image fun j : Fin 6 ↦ e (b, j)
  let cnfOfPerm (π : Equiv.Perm (Fin n)) : CNF (Fin n) :=
    (List.finRange m).flatMap fun b ↦ blockParityCNF fun j : Fin 6 ↦ π (e (b, j))
  have hcnf_eval : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Bool),
      (cnfOfPerm π).eval x = true ↔
        ∀ b : Fin m, Even #((Finset.univ.filter fun i ↦ x i = true).map π.symm.toEmbedding ∩
          block b) := by
    intro π x
    rw [CNF.eval_flatMap_eq_true_iff]
    simp only [List.mem_finRange, true_implies, blockParityCNF_eval_eq_true_iff]
    refine forall_congr' fun b ↦ ?_
    have hpar_even : ∀ (f : Fin 6 → Bool),
        parity 6 f = false ↔ Even #(Finset.univ.filter fun j : Fin 6 ↦ f j = true) := by
      intro f
      have hgen : ∀ (s : Finset (Fin 6)),
          parityOn s f = false ↔ Even #(s.filter fun j ↦ f j = true) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [parityOn_insert ha, Finset.filter_insert]
          cases hfa : f a
          · simp [ih]
          · simp only [ite_true]
            rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.even_add_one]
            cases hp : parityOn s f <;> simp_all
      exact hgen Finset.univ
    rw [hpar_even]
    have hcard_eq :
        #(Finset.univ.filter fun j : Fin 6 ↦ x (π (e (b, j))) = true) =
          #((Finset.univ.filter fun i ↦ x i = true).map π.symm.toEmbedding ∩ block b) := by
      refine Finset.card_bij (fun j _ ↦ e (b, j)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨π (e (b, j)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, π.symm_apply_apply _⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      · intro j₁ _ j₂ _ h; exact (Prod.mk.inj (e.injective h)).2
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp hu1 with ⟨i, hi, hiu⟩
        have hi_eq : i = π (e (b, j)) := by
          have := congrArg π hiu
          simpa using this
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hi_eq]
        exact (Finset.mem_filter.mp hi).2
    rw [hcard_eq]
  set T := m / 200000
  let goodTriple (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : Prop :=
    ∀ x : Fin n → Bool,
      (cnfOfPerm p.1).eval x = true →
      (cnfOfPerm p.2.1).eval x = true →
      (cnfOfPerm p.2.2).eval x = true →
      x ≠ (fun _ ↦ false) →
      2 * T + 1 ≤ #(Finset.univ.filter fun i ↦ x i = true)
  have hexists : ∃ p, goodTriple p := by
    by_contra hnone
    push Not at hnone
    let badFor (x : Fin n → Bool) :
        Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun p ↦
        (cnfOfPerm p.1).eval x = true ∧
        (cnfOfPerm p.2.1).eval x = true ∧
        (cnfOfPerm p.2.2).eval x = true
    let badXs : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x ↦
        x ≠ (fun _ ↦ false) ∧ #(Finset.univ.filter fun i ↦ x i = true) ≤ 2 * T
    have hcov : (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ×
        Equiv.Perm (Fin n))) ⊆ badXs.biUnion badFor := by
      intro p _
      have hp := hnone p
      dsimp [goodTriple] at hp
      push Not at hp
      rcases hp with ⟨x, h1, h2, h3, hne, hlt⟩
      refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
    have htot_le : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 3 ≤
        ∑ x ∈ badXs, (#(badFor x) : ℝ) := by
      have h1 : (Fintype.card (Equiv.Perm (Fin n))) ^ 3 ≤ ∑ x ∈ badXs, #(badFor x) := by
        have hcard_univ : #(Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ×
            Equiv.Perm (Fin n))) = (Fintype.card (Equiv.Perm (Fin n))) ^ 3 := by
          simp [Fintype.card_prod]; ring
        rw [← hcard_univ]
        exact le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      exact_mod_cast h1
    have hbad_single : ∀ x : Fin n → Bool,
        (#(badFor x) : ℝ) =
          (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (cnfOfPerm π).eval x = true) : ℝ) ^ 3 := by
      intro x
      set S := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (cnfOfPerm π).eval x = true
      have heq : badFor x = S ×ˢ (S ×ˢ S) := by
        ext ⟨p1, p2, p3⟩; simp [badFor, S]
      rw [heq, Finset.card_product, Finset.card_product]
      push_cast; ring
    have hodd_zero : ∀ x : Fin n → Bool,
        Odd #(Finset.univ.filter fun i ↦ x i = true) → #(badFor x) = 0 := by
      intro x hodd
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 : (cnfOfPerm p.1).eval x = true := (Finset.mem_filter.mp hp).2.1
      have heven := (hcnf_eval p.1 x).mp h1
      set U := (Finset.univ.filter fun i ↦ x i = true).map p.1.symm.toEmbedding
      have hU_eq : U = Finset.univ.biUnion fun b ↦ U ∩ block b := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hu
          exact ⟨(e.symm u).1, hu,
            Finset.mem_image.mpr ⟨(e.symm u).2, Finset.mem_univ _, by simp⟩⟩
        · rintro ⟨_, hu, _⟩; exact hu
      have hUcard : U.card = ∑ b : Fin m, #(U ∩ block b) := by
        conv_lhs => rw [hU_eq]
        rw [Finset.card_biUnion]
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hu1).2 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hu2).2 with ⟨j₂, _, heq⟩
        exact hne (Prod.mk.inj (e.injective heq)).1.symm
      have hUeven : Even U.card := by
        rw [hUcard]
        exact Finset.even_sum _ fun b _ ↦ heven b
      have hcard_same : U.card = #(Finset.univ.filter fun i ↦ x i = true) := Finset.card_map _
      rw [hcard_same] at hUeven
      exact (Nat.not_even_iff_odd.mpr hodd) hUeven
    have hN_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hsum_div :
        (1 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T,
          (n.choose (2 * t) : ℝ) *
            (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) / (n.choose (2 * t) : ℝ)) ^ 3 := by
      have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [hcard_perm] at htot_le
      have hsplit : ∑ x ∈ badXs, (#(badFor x) : ℝ) =
          ∑ t ∈ Finset.Icc 1 T,
            ∑ x ∈ badXs.filter (fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t),
              (#(badFor x) : ℝ) := by
        have hsub : badXs.filter (fun x ↦ Even #(Finset.univ.filter fun i ↦ x i = true)) =
            (Finset.Icc 1 T).biUnion fun t ↦
              badXs.filter fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
          constructor
          · rintro ⟨hx, ⟨t, ht⟩⟩
            have hx_ne : x ≠ fun _ ↦ false := (Finset.mem_filter.mp hx).2.1
            have hx_le : #(Finset.univ.filter fun i ↦ x i = true) ≤ 2 * T :=
              (Finset.mem_filter.mp hx).2.2
            have hx_pos : 0 < #(Finset.univ.filter fun i ↦ x i = true) := by
              rw [Finset.card_pos]
              have ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
              refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              cases hxi : x i <;> simp_all
            exact ⟨t, ⟨by omega, by omega⟩, hx, by omega⟩
          · rintro ⟨t, ⟨_, _⟩, hx, hcard⟩
            exact ⟨hx, ⟨t, by omega⟩⟩
        have hzero : ∑ x ∈ badXs, (#(badFor x) : ℝ) =
            ∑ x ∈ badXs.filter (fun x ↦ Even #(Finset.univ.filter fun i ↦ x i = true)),
              (#(badFor x) : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot ↦ ?_
          have hodd : Odd #(Finset.univ.filter fun i ↦ x i = true) := by
            rw [← Nat.not_even_iff_odd]
            intro hev; exact hxnot (Finset.mem_filter.mpr ⟨hx, hev⟩)
          simp [hodd_zero x hodd]
        rw [hzero, hsub, Finset.sum_biUnion]
        intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; omega
      rw [hsplit] at htot_le
      have hterm_le : ∀ t ∈ Finset.Icc 1 T,
          (∑ x ∈ badXs.filter (fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t),
              (#(badFor x) : ℝ)) / (n.factorial : ℝ) ^ 3 ≤
            (n.choose (2 * t) : ℝ) *
              (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) / (n.choose (2 * t) : ℝ)) ^ 3 := by
        intro t ht
        have ht_le_T : t ≤ T := (Finset.mem_Icc.mp ht).2
        have ht_le_m : t ≤ m := le_trans ht_le_T (Nat.div_le_self m 200000)
        have h2t_le_n : 2 * t ≤ n := by omega
        have hchoose_pos : (0 : ℝ) < (n.choose (2 * t) : ℝ) := by
          exact_mod_cast Nat.choose_pos h2t_le_n
        have hfact_eq :
            (n.choose (2 * t) : ℝ) * ((2 * t).factorial : ℝ) * ((n - 2 * t).factorial : ℝ) =
              (n.factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial h2t_le_n
          exact_mod_cast h
        have hper_x : ∀ x ∈ badXs.filter
            (fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t),
            (#(badFor x) : ℝ) / (n.factorial : ℝ) ^ 3 ≤
              (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) / (n.choose (2 * t) : ℝ)) ^ 3 := by
          intro x hx
          have hxcard : #(Finset.univ.filter fun i ↦ x i = true) = 2 * t :=
            (Finset.mem_filter.mp hx).2
          rw [hbad_single x, ← div_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ 3
          have hcnt : #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              (cnfOfPerm π).eval x = true) ≤
              (2 * t).factorial * (n -
                2 * t).factorial * (m.choose t * (6 * t).choose (2 * t)) := by
            have hconv : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (cnfOfPerm π).eval x = true) =
                Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                  ∀ b : Fin m, Even #((Finset.univ.filter fun i ↦ x i = true).map
                    π.symm.toEmbedding ∩ block b) := by
              ext π; simp [hcnf_eval]
            rw [hconv, card_perm_preimage_eq (P :=
              fun U ↦ ∀ b : Fin m, Even #(U ∩ block b)) _ hxcard]
            exact Nat.mul_le_mul_left _ (card_evenBlock_subsets_le m t ht_le_m)
          have hcntR : (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              (cnfOfPerm π).eval x = true) : ℝ) ≤
              ((2 * t).factorial : ℝ) * ((n - 2 * t).factorial : ℝ) *
                ((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) := by
            exact_mod_cast hcnt
          rw [div_le_div_iff₀ hN_pos hchoose_pos]
          calc
            (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (cnfOfPerm π).eval x = true) : ℝ) * (n.choose (2 * t) : ℝ)
                ≤ ((2 * t).factorial : ℝ) * ((n - 2 * t).factorial : ℝ) *
                    ((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) * (n.choose (2 * t) : ℝ) :=
                  mul_le_mul_of_nonneg_right hcntR (le_of_lt hchoose_pos)
            _ = (n.choose (2 * t) : ℝ) * ((2 * t).factorial : ℝ) * ((n - 2 * t).factorial : ℝ) *
                  ((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) := by ring
            _ = (n.factorial : ℝ) * ((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) := by
                  rw [hfact_eq]
            _ = (m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ) * (n.factorial : ℝ) := by ring
        have hcount_x :
            #(badXs.filter fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t) ≤
              n.choose (2 * t) := by
          have hinj : #(Finset.univ.filter fun x : Fin n → Bool ↦
              #(Finset.univ.filter fun i ↦ x i = true) = 2 * t) = n.choose (2 * t) := by
            have hch : n.choose (2 * t) =
              #((Finset.univ : Finset (Fin n)).powersetCard (2 * t)) := by
              simp [Finset.card_powersetCard]
            rw [hch]
            refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i ↦ x i = true) ?_ ?_ ?_
            · intro x hx
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ heq
              funext i
              have hi : i ∈ Finset.univ.filter (fun j ↦ x₁ j = true) ↔
                  i ∈ Finset.univ.filter (fun j ↦ x₂ j = true) := by rw [heq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Bool.eq_iff_iff.mpr hi
            · intro S hS
              refine ⟨fun i ↦ decide (i ∈ S), ?_, ?_⟩
              · have heqS : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, heqS]
                exact (Finset.mem_powersetCard.mp hS).2
              · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rw [← hinj]
          exact Finset.card_le_card fun x hx ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        rw [Finset.sum_div]
        calc
          ∑ x ∈ badXs.filter (fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t),
              (#(badFor x) : ℝ) / (n.factorial : ℝ) ^ 3
              ≤ ∑ _x ∈ badXs.filter (fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t),
                  (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) /
                    (n.choose (2 * t) : ℝ)) ^ 3 := Finset.sum_le_sum hper_x
          _ = (#(badXs.filter fun x ↦ #(Finset.univ.filter fun i ↦ x i = true) = 2 * t) : ℝ) *
                (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) /
                  (n.choose (2 * t) : ℝ)) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.choose (2 * t) : ℝ) *
                (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) /
                  (n.choose (2 * t) : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_x) (by positivity)
      have hdiv := div_le_div_of_nonneg_right htot_le (by positivity : (0 : ℝ) ≤
        (n.factorial : ℝ) ^ 3)
      rw [div_self (by positivity), Finset.sum_div] at hdiv
      exact le_trans hdiv (Finset.sum_le_sum hterm_le)
    have hterm_half : ∀ t ∈ Finset.Icc 1 T,
        (n.choose (2 * t) : ℝ) *
          (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) / (n.choose (2 * t) : ℝ)) ^ 3 ≤
          (1 / 2 : ℝ) ^ t := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have ht_bound : 200000 * t ≤ m := by
        have := Nat.div_mul_le_self m 200000
        omega
      have h2t_le_n : 2 * t ≤ n := by omega
      have hchoose_pos : (0 : ℝ) < (n.choose (2 * t) : ℝ) := by
        exact_mod_cast Nat.choose_pos h2t_le_n
      have hsimp :
          (n.choose (2 * t) : ℝ) *
            (((m.choose t : ℝ) * ((6 * t).choose (2 * t) : ℝ)) / (n.choose (2 * t) : ℝ)) ^ 3 =
          ((m.choose t : ℝ) ^ 3 * ((6 * t).choose (2 * t) : ℝ) ^ 3) /
            (n.choose (2 * t) : ℝ) ^ 2 := by
        field_simp [ne_of_gt hchoose_pos]
      rw [hsimp]
      have h1 : (m.choose t : ℝ) ≤ (m : ℝ) ^ t / (t.factorial : ℝ) :=
        (le_div_iff₀ (by positivity)).mpr (choose_mul_fact_le_pow m t)
      have h2 : ((6 * t).choose (2 * t) : ℝ) ≤ (2 : ℝ) ^ (6 * t) := by
        have hnat : (6 * t).choose (2 * t) ≤ 2 ^ (6 * t) := Nat.choose_le_two_pow (6 * t) (2 * t)
        exact_mod_cast hnat
      have h3 : ((n : ℝ) / ((2 * t : ℕ) : ℝ)) ^ (2 * t) ≤ (n.choose (2 * t) : ℝ) :=
        div_pow_le_choose h2t_le_n
      have h3_pos : (0 : ℝ) < ((n : ℝ) / ((2 * t : ℕ) : ℝ)) ^ (2 * t) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        positivity
      have hfac_exp : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) :=
        Real.pow_div_factorial_le_exp (x := (t : ℝ)) (Nat.cast_nonneg t) t
      have hexp3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      have hexpt : Real.exp (t : ℝ) ≤ (3 : ℝ) ^ t := by
        have h : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp3 t
      have hfac_3 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ (3 : ℝ) ^ t := le_trans hfac_exp hexpt
      have hnum : (m.choose t : ℝ) ^ 3 * ((6 * t).choose (2 * t) : ℝ) ^ 3 ≤
          ((m : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 * ((2 : ℝ) ^ (6 * t)) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 3)
          (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (by positivity)
      have hden : (((n : ℝ) / ((2 * t : ℕ) : ℝ)) ^ (2 * t)) ^ 2 ≤ (n.choose (2 * t) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h3_pos) h3 2
      have hstep :
          ((m.choose t : ℝ) ^ 3 * ((6 * t).choose (2 * t) : ℝ) ^ 3) /
            (n.choose (2 * t) : ℝ) ^ 2 ≤
          (((m : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 * ((2 : ℝ) ^ (6 * t)) ^ 3) /
            (((n : ℝ) / ((2 * t : ℕ) : ℝ)) ^ (2 * t)) ^ 2 :=
        div_le_div₀ (by positivity) hnum (pow_pos h3_pos 2) hden
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hrew :
          (((m : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 * ((2 : ℝ) ^ (6 * t)) ^ 3) /
            (((n : ℝ) / ((2 * t : ℕ) : ℝ)) ^ (2 * t)) ^ 2 =
          ((2 : ℝ) ^ 18 / (3 : ℝ) ^ 4) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 *
            ((t : ℝ) / (m : ℝ)) ^ t := by
        have hn_eq : (n : ℝ) = 6 * (m : ℝ) := by dsimp [n]; push_cast; ring
        have h2t_eq : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
        rw [hn_eq, h2t_eq]
        have hsimp_div : 6 * (m : ℝ) / (2 * (t : ℝ)) = 3 * (m : ℝ) / (t : ℝ) := by
          field_simp [ne_of_gt ht_pos]; ring
        rw [hsimp_div, div_pow, div_pow, mul_pow, div_pow, mul_pow, div_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have h4t : 2 * t * 2 = 4 * t := by ring
        have h18t : 6 * t * 3 = 18 * t := by ring
        have h3t : t * 3 = 3 * t := by ring
        rw [h4t, h18t, h3t]
        have hpow18 : (2 : ℝ) ^ (18 * t) = ((2 : ℝ) ^ 18) ^ t := by rw [pow_mul]
        have hpow3 : (3 : ℝ) ^ (4 * t) = ((3 : ℝ) ^ 4) ^ t := by rw [pow_mul]
        have hpowm : (m : ℝ) ^ (4 * t) = (m : ℝ) ^ (3 * t) * (m : ℝ) ^ t := by
          rw [← pow_add]; congr 1; ring
        have hpowt : (t : ℝ) ^ (4 * t) = (t : ℝ) ^ (3 * t) * (t : ℝ) ^ t := by
          rw [← pow_add]; congr 1; ring
        rw [hpow18, hpow3, hpowm, hpowt, div_pow, div_pow, ← pow_mul (t : ℝ) t 3, mul_comm t 3]
        field_simp [ne_of_gt hm_pos, ne_of_gt ht_pos]
      have hfinal :
          ((2 : ℝ) ^ 18 / (3 : ℝ) ^ 4) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 *
            ((t : ℝ) / (m : ℝ)) ^ t ≤ (1 / 2 : ℝ) ^ t := by
        have hfac_cube : ((t : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 ≤ ((3 : ℝ) ^ 3) ^ t := by
          calc
            ((t : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 ≤ ((3 : ℝ) ^ t) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hfac_3 3
            _ = ((3 : ℝ) ^ 3) ^ t := by rw [← pow_mul, mul_comm t 3, pow_mul]
        calc
          ((2 : ℝ) ^ 18 / (3 : ℝ) ^ 4) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) ^ 3 *
              ((t : ℝ) / (m : ℝ)) ^ t
              ≤ ((2 : ℝ) ^ 18 / (3 : ℝ) ^ 4) ^ t * ((3 : ℝ) ^ 3) ^ t *
                  ((t : ℝ) / (m : ℝ)) ^ t := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hfac_cube (by positivity)
          _ = (((2 : ℝ) ^ 18 / (3 : ℝ) ^ 4) * (3 : ℝ) ^ 3 * ((t : ℝ) / (m : ℝ))) ^ t := by
                rw [mul_pow, mul_pow]
          _ ≤ (1 / 2 : ℝ) ^ t := by
                refine pow_le_pow_left₀ (by positivity) ?_ t
                have htm : (t : ℝ) / (m : ℝ) ≤ 1 / 200000 := by
                  rw [div_le_div_iff₀ hm_pos (by norm_num)]
                  have : (200000 : ℝ) * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht_bound
                  linarith
                nlinarith
      exact le_trans hstep (by rw [hrew]; exact hfinal)
    have hsum_lt : ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) ^ t < 1 := by
      have hgeom : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ t = 1 - (1 / 2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
          ring
      rw [hgeom T]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ T := by positivity
      linarith
    have h1lt : (1 : ℝ) < 1 := lt_of_le_of_lt (le_trans hsum_div (Finset.sum_le_sum hterm_half))
      hsum_lt
    exact lt_irrefl _ h1lt
  rcases hexists with ⟨⟨π₁, π₂, π₃⟩, hgood⟩
  set φ : CNF (Fin n) := cnfOfPerm π₁ ++ cnfOfPerm π₂ ++ cnfOfPerm π₃
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hmem : c ∈ cnfOfPerm π₁ ∨ c ∈ cnfOfPerm π₂ ∨ c ∈ cnfOfPerm π₃ := by
      simpa [φ, List.mem_append, or_assoc] using hc
    rcases hmem with h1 | h2 | h3
    · rcases List.mem_flatMap.mp h1 with ⟨b, _, hcb⟩
      exact blockParityCNF_width _ c hcb
    · rcases List.mem_flatMap.mp h2 with ⟨b, _, hcb⟩
      exact blockParityCNF_width _ c hcb
    · rcases List.mem_flatMap.mp h3 with ⟨b, _, hcb⟩
      exact blockParityCNF_width _ c hcb
  · have hlen_one : ∀ π : Equiv.Perm (Fin n), (cnfOfPerm π).length = 32 * m := by
      intro π
      simp only [cnfOfPerm, List.length_flatMap, blockParityCNF_length (by omega : 1 ≤ 6)]
      simp [List.map_const', List.sum_replicate, mul_comm]
    simp only [φ, List.length_append, hlen_one]
    ring
  · let b2z : Bool → ZMod 2 := fun b ↦ if b then 1 else 0
    let z2b : ZMod 2 → Bool := fun z ↦ decide (z = 1)
    have hzb_inv : ∀ z : ZMod 2, b2z (z2b z) = z := by
      intro z
      fin_cases z
      · change (if decide ((0 : ZMod 2) = 1) then (1 : ZMod 2) else 0) = 0; decide
      · change (if decide ((1 : ZMod 2) = 1) then (1 : ZMod 2) else 0) = 1; decide
    have hb2z_xor : ∀ a b : Bool, b2z (a ^^ b) = b2z a + b2z b := by
      intro a b; cases a <;> cases b <;> decide
    let checkPerm (π : Equiv.Perm (Fin n)) :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun v b ↦ ∑ j : Fin 6, v (π (e (b, j)))
        map_add' := fun u v ↦ by ext b; simp [Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by ext b; simp [Finset.mul_sum] }
    let H : (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin m → ZMod 2) ×
        (Fin m → ZMod 2)) :=
      (checkPerm π₁).prod ((checkPerm π₂).prod (checkPerm π₃))
    have hker_card : 2 ^ (3 * m) ≤ Fintype.card (LinearMap.ker H) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker H
      have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = 6 * m := by simp [n]
      have hcod : Module.finrank (ZMod 2)
          ((Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2)) = 3 * m := by
        simp [Module.finrank_prod]; ring
      have hrng : Module.finrank (ZMod 2) (LinearMap.range H) ≤ 3 * m := by
        rw [← hcod]
        exact Submodule.finrank_le (LinearMap.range H)
      have hker_dim : 3 * m ≤ Module.finrank (ZMod 2) (LinearMap.ker H) := by omega
      have hcard_eq : Fintype.card (LinearMap.ker H) =
          (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (LinearMap.ker H) :=
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker H)
      rw [hcard_eq, ZMod.card 2]
      exact Nat.pow_le_pow_right (by omega) hker_dim
    have hpar_zmod : ∀ (f : Fin 6 → Bool),
        b2z (parity 6 f) = ∑ j : Fin 6, b2z (f j) := by
      intro f
      have hgen : ∀ (s : Finset (Fin 6)),
          b2z (parityOn s f) = ∑ j ∈ s, b2z (f j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [b2z]
        | @insert a s ha ih =>
          rw [parityOn_insert ha, hb2z_xor, Finset.sum_insert ha, ih]
      exact hgen Finset.univ
    have hker_eval : ∀ v : LinearMap.ker H, φ.eval (fun i ↦ z2b (v.1 i)) = true := by
      intro ⟨v, hv⟩
      rw [LinearMap.mem_ker] at hv
      have h1 : checkPerm π₁ v = 0 := congrArg Prod.fst hv
      have h2 : checkPerm π₂ v = 0 := congrArg (Prod.fst ∘ Prod.snd) hv
      have h3 : checkPerm π₃ v = 0 := congrArg (Prod.snd ∘ Prod.snd) hv
      have hsat_one : ∀ π : Equiv.Perm (Fin n), checkPerm π v = 0 →
          (cnfOfPerm π).eval (fun i ↦ z2b (v i)) = true := by
        intro π hπ
        rw [CNF.eval_flatMap_eq_true_iff]
        intro b _
        rw [blockParityCNF_eval_eq_true_iff]
        have hsum0 : ∑ j : Fin 6, v (π (e (b, j))) = 0 := congrFun hπ b
        have hpar0 : b2z (parity 6 fun j ↦ z2b (v (π (e (b, j))))) = 0 := by
          rw [hpar_zmod]
          simpa [hzb_inv] using hsum0
        cases hp : parity 6 (fun j ↦ z2b (v (π (e (b, j)))))
        · rfl
        · rw [hp] at hpar0; exact absurd hpar0 (by decide)
      simp [φ, CNF.eval_append, hsat_one π₁ h1, hsat_one π₂ h2, hsat_one π₃ h3]
    refine le_trans hker_card ?_
    have hinj : Function.Injective (fun v : LinearMap.ker H ↦ fun i ↦ z2b (v.1 i)) := by
      intro v₁ v₂ h
      apply Subtype.ext
      funext i
      have hi := congrFun h i
      have := congrArg b2z hi
      simpa [hzb_inv] using this
    calc
      Fintype.card (LinearMap.ker H)
          = #(Finset.univ.image fun v : LinearMap.ker H ↦ fun i ↦ z2b (v.1 i)) := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ #(Finset.univ.filter fun x : Fin n → Bool ↦ φ.eval x = true) := by
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_eval v⟩
  · intro x y hx hy hne
    have hx1 : (cnfOfPerm π₁).eval x = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hx; exact hx.1.1
    have hx2 : (cnfOfPerm π₂).eval x = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hx; exact hx.1.2
    have hx3 : (cnfOfPerm π₃).eval x = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hx; exact hx.2
    have hy1 : (cnfOfPerm π₁).eval y = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hy; exact hy.1.1
    have hy2 : (cnfOfPerm π₂).eval y = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hy; exact hy.1.2
    have hy3 : (cnfOfPerm π₃).eval y = true := by
      simp only [φ, CNF.eval_append, Bool.and_eq_true] at hy; exact hy.2
    let z : Fin n → Bool := fun i ↦ x i ^^ y i
    have hz_one : ∀ π : Equiv.Perm (Fin n),
        (cnfOfPerm π).eval x = true → (cnfOfPerm π).eval y = true →
        (cnfOfPerm π).eval z = true := by
      intro π hπx hπy
      rw [CNF.eval_flatMap_eq_true_iff] at hπx hπy ⊢
      intro b hb
      have hbx := (blockParityCNF_eval_eq_true_iff _ _).mp (hπx b hb)
      have hby := (blockParityCNF_eval_eq_true_iff _ _).mp (hπy b hb)
      rw [blockParityCNF_eval_eq_true_iff]
      have hadd : (fun j : Fin 6 ↦ z (π (e (b, j)))) =
          (fun j : Fin 6 ↦ x (π (e (b, j)))) + (fun j : Fin 6 ↦ y (π (e (b, j)))) := by
        funext j; rfl
      rw [hadd]
      change parityOn Finset.univ _ = false at hbx hby
      change parityOn Finset.univ (_ + _) = false
      rw [parityOn_add, hbx, hby]; rfl
    have hz_ne : z ≠ (fun _ ↦ false) := by
      intro hz0
      apply hne
      funext i
      have hi : z i = false := congrFun hz0 i
      dsimp [z] at hi
      cases hxi : x i <;> cases hyi : y i <;>
        first | rfl | (rw [hxi, hyi] at hi; exact absurd hi (by decide))
    have hgoodz := hgood z (hz_one π₁ hx1 hy1) (hz_one π₂ hx2 hy2) (hz_one π₃ hx3 hy3) hz_ne
    have hhd : hammingDist x y = #(Finset.univ.filter fun i ↦ z i = true) := by
      rw [hammingDist]
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
      cases x i <;> cases y i <;> decide
    rw [hhd]
    exact hgoodz

end CslibFrontier.Coding

end
