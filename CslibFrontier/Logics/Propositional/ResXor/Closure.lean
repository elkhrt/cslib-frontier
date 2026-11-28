module

public import CslibFrontier.Logics.Propositional.ResXor.Gadgets

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Block Closure for Subspaces of `ZMod 2` Linear Forms

Canonical closure operator for subspaces of linear forms over block-partitioned `ZMod 2` variables:

- Safe block sets and safe subspaces (`IsSafeBlockSet`, `IsSafeSubspace`), with a Hall-type
  characterization via block-removed quotients.
- Canonical minimal-maximizer closure (`closureSubspace`, `closure`) enjoying uniqueness,
  monotonicity, and span invariance.
- Cardinality-rank bound showing `|closure V| + dim(V_removed) ≤ dim(V)` and `|closure V| ≤ dim(V)`.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

local instance instFactPrimeTwoClosure : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section SafeAndClosure

variable {m ℓ : ℕ}

/-- Linear form `f[\S]` obtained from `f` by zeroing all variables whose block lies in `S`. -/
@[expose] def removeBlocks (S : Finset (Fin m)) (f : LinForm (Fin m × Fin ℓ)) :
    LinForm (Fin m × Fin ℓ) :=
  fun p => if p.1 ∈ S then 0 else f p

@[simp] theorem removeBlocks_apply_of_mem {S : Finset (Fin m)} {f : LinForm (Fin m × Fin ℓ)}
    {p : Fin m × Fin ℓ} (hp : p.1 ∈ S) : removeBlocks S f p = 0 := by
  simp [removeBlocks, hp]

@[simp] theorem removeBlocks_apply_of_notMem {S : Finset (Fin m)} {f : LinForm (Fin m × Fin ℓ)}
    {p : Fin m × Fin ℓ} (hp : p.1 ∉ S) : removeBlocks S f p = f p := by
  simp [removeBlocks, hp]

/-- `removeBlocks S` as a `ZMod 2`-linear map. -/
def removeBlocksLM (S : Finset (Fin m)) :
    LinForm (Fin m × Fin ℓ) →ₗ[ZMod 2] LinForm (Fin m × Fin ℓ) where
  toFun := removeBlocks S
  map_add' f g := by
    ext p
    by_cases hp : p.1 ∈ S <;> simp [removeBlocks, hp]
  map_smul' c f := by
    ext p
    by_cases hp : p.1 ∈ S <;> simp [removeBlocks, hp]

@[simp] theorem removeBlocksLM_apply (S : Finset (Fin m)) (f : LinForm (Fin m × Fin ℓ)) :
    removeBlocksLM S f = removeBlocks S f := by
  unfold removeBlocksLM; rfl

/-- Image `F[\S] = {f[\S] | f ∈ F}` of a set of linear forms. -/
@[expose] def removeBlocksSet (S : Finset (Fin m)) (F : Set (LinForm (Fin m × Fin ℓ))) :
    Set (LinForm (Fin m × Fin ℓ)) :=
  removeBlocks S '' F

/-- `removeBlocks` is idempotent and composes by union. -/
theorem removeBlocks_removeBlocks (S T : Finset (Fin m)) (f : LinForm (Fin m × Fin ℓ)) :
    removeBlocks T (removeBlocks S f) = removeBlocks (S ∪ T) f := by
  ext p
  by_cases hS : p.1 ∈ S <;> by_cases hT : p.1 ∈ T <;> simp [removeBlocks, hS, hT]

/-- `removeBlocks ∅` is the identity. -/
@[simp] theorem removeBlocks_empty (f : LinForm (Fin m × Fin ℓ)) :
    removeBlocks (∅ : Finset (Fin m)) f = f := by
  ext p; simp [removeBlocks]

/-- `removeBlocksLM` composes by union. -/
theorem removeBlocksLM_comp (S T : Finset (Fin m)) :
    (removeBlocksLM (ℓ := ℓ) T).comp (removeBlocksLM S) = removeBlocksLM (S ∪ T) :=
  LinearMap.ext fun f => removeBlocks_removeBlocks S T f

/-- The span of `F[\S]` equals the image of `⟨F⟩` under `removeBlocksLM S`. -/
theorem span_removeBlocksSet (S : Finset (Fin m)) (F : Set (LinForm (Fin m × Fin ℓ))) :
    Submodule.span (ZMod 2) (removeBlocksSet S F) =
      (Submodule.span (ZMod 2) F).map (removeBlocksLM S) := by
  rw [Submodule.map_span]
  rfl

/-- The subspace of `V` consisting of forms supported strictly inside blocks `S`. -/
def blockSupported (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) (S : Finset (Fin m)) :
    Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)) :=
  V ⊓ LinearMap.ker (removeBlocksLM S)

/-- Membership characterization for `blockSupported V S`. -/
theorem mem_blockSupported {V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))}
    {S : Finset (Fin m)} {f : LinForm (Fin m × Fin ℓ)} :
    f ∈ blockSupported V S ↔ f ∈ V ∧ ∀ p : Fin m × Fin ℓ, p.1 ∉ S → f p = 0 := by
  simp only [blockSupported, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp
    have := congrFun h p
    simpa [removeBlocksLM, removeBlocks, hp] using this
  · intro h
    ext p
    by_cases hp : p.1 ∈ S
    · simp [removeBlocksLM, removeBlocks, hp]
    · simp [removeBlocksLM, removeBlocks, hp, h p hp]

/-- Rank-nullity for `removeBlocksLM S` restricted to `V`. -/
theorem finrank_map_removeBlocks_add_blockSupported
    (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) (S : Finset (Fin m)) :
    Module.finrank (ZMod 2) (V.map (removeBlocksLM S)) +
      Module.finrank (ZMod 2) (blockSupported V S) = Module.finrank (ZMod 2) V := by
  let g : V →ₗ[ZMod 2] LinForm (Fin m × Fin ℓ) := (removeBlocksLM S).domRestrict V
  have hrange : LinearMap.range g = V.map (removeBlocksLM S) := by
    ext x
    simp [g, Submodule.mem_map]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker g) =
      Module.finrank (ZMod 2) (blockSupported V S) := by
    let e : LinearMap.ker g ≃ₗ[ZMod 2] blockSupported V S :=
      { toFun := fun ⟨⟨f, hf⟩, hker⟩ => ⟨f, hf, hker⟩
        invFun := fun ⟨f, hf, hker⟩ => ⟨⟨f, hf⟩, hker⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rwa [hrange, hker] at hrn

/-- `blockSupported` preserves intersections. -/
theorem blockSupported_inter (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)))
    (S T : Finset (Fin m)) :
    blockSupported V (S ∩ T) = blockSupported V S ⊓ blockSupported V T := by
  ext f
  simp only [mem_blockSupported, Submodule.mem_inf, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun p hp => h p (Or.inl hp)⟩, ⟨hf, fun p hp => h p (Or.inr hp)⟩⟩
  · rintro ⟨⟨hf, hS⟩, ⟨_, hT⟩⟩
    exact ⟨hf, fun p hp => hp.elim (hS p) (hT p)⟩

/-- `blockSupported V S ⊔ blockSupported V T ≤ blockSupported V (S ∪ T)`. -/
theorem blockSupported_sup_le_union (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)))
    (S T : Finset (Fin m)) :
    blockSupported V S ⊔ blockSupported V T ≤ blockSupported V (S ∪ T) := by
  refine sup_le ?_ ?_
  · intro f hf
    rw [mem_blockSupported] at hf ⊢
    exact ⟨hf.1, fun p hp => hf.2 p fun hS => hp (Finset.mem_union_left _ hS)⟩
  · intro f hf
    rw [mem_blockSupported] at hf ⊢
    exact ⟨hf.1, fun p hp => hf.2 p fun hT => hp (Finset.mem_union_right _ hT)⟩

/-- `blockSupported` of a projected subspace `V.map (removeBlocksLM S)` on `T`. -/
theorem finrank_blockSupported_map_removeBlocks
    (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) (S T : Finset (Fin m)) :
    Module.finrank (ZMod 2) (blockSupported (V.map (removeBlocksLM S)) T) +
      Module.finrank (ZMod 2) (blockSupported V S) =
      Module.finrank (ZMod 2) (blockSupported V (S ∪ T)) := by
  have hmap : blockSupported (V.map (removeBlocksLM S)) T =
      (blockSupported V (S ∪ T)).map (removeBlocksLM S) := by
    ext y
    simp only [mem_blockSupported, Submodule.mem_map]
    constructor
    · rintro ⟨⟨f, hfV, rfl⟩, hyT⟩
      refine ⟨f, ⟨hfV, fun p hp => ?_⟩, rfl⟩
      have hpS : p.1 ∉ S := fun h => hp (Finset.mem_union_left _ h)
      have hpT : p.1 ∉ T := fun h => hp (Finset.mem_union_right _ h)
      have := hyT p hpT
      simpa [removeBlocksLM, removeBlocks, hpS] using this
    · rintro ⟨f, ⟨hfV, hfST⟩, rfl⟩
      refine ⟨⟨f, hfV, rfl⟩, fun p hpT => ?_⟩
      by_cases hpS : p.1 ∈ S
      · simp [removeBlocksLM, removeBlocks, hpS]
      · have hpST : p.1 ∉ S ∪ T := by simp [hpS, hpT]
        simp [removeBlocksLM, removeBlocks, hpS, hfST p hpST]
  rw [hmap]
  have h1 := finrank_map_removeBlocks_add_blockSupported (blockSupported V (S ∪ T)) S
  have h2 : blockSupported (blockSupported V (S ∪ T)) S = blockSupported V S := by
    ext f
    simp only [mem_blockSupported]
    exact ⟨fun ⟨⟨hfV, _⟩, hfS⟩ => ⟨hfV, hfS⟩,
      fun ⟨hfV, hfS⟩ => ⟨⟨hfV, fun p hp => hfS p fun h => hp (Finset.mem_union_left _ h)⟩, hfS⟩⟩
  rwa [h2] at h1

/-- A subspace `V` of linear forms over `Fin m × Fin ℓ` is **safe** if it has a basis with
isolated pivot variables in pairwise distinct blocks. -/
@[expose] def IsSafeSubspace (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank (ZMod 2) V)) (ZMod 2) V)
    (piv : Fin (Module.finrank (ZMod 2) V) → Fin m × Fin ℓ),
    Function.Injective (fun t => (piv t).1) ∧
    ∀ t s, (b t : LinForm (Fin m × Fin ℓ)) (piv s) = if t = s then 1 else 0

/-- A set `F` of linear forms is **safe** if its linear span `⟨F⟩` is safe. -/
def IsSafe (F : Set (LinForm (Fin m × Fin ℓ))) : Prop :=
  IsSafeSubspace (Submodule.span (ZMod 2) F)

/-- Forward direction of the Hall characterization: every safe subspace satisfies
`finrank (blockSupported V S) ≤ #S` for every set of blocks `S`. -/
theorem finrank_blockSupported_le_of_isSafeSubspace
    {V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))} (hV : IsSafeSubspace V)
    (S : Finset (Fin m)) :
    Module.finrank (ZMod 2) (blockSupported V S) ≤ S.card := by
  obtain ⟨b, piv, hinj, hpiv⟩ := hV
  let I : Finset (Fin (Module.finrank (ZMod 2) V)) :=
    Finset.univ.filter fun t => (piv t).1 ∈ S
  have hI_le : I.card ≤ S.card := by
    have h1 : I.card = (I.image fun t => (piv t).1).card :=
      (Finset.card_image_of_injective I hinj).symm
    rw [h1]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    exact (Finset.mem_filter.1 ht).2
  let W : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)) :=
    Submodule.span (ZMod 2) ((fun t => (b t : LinForm (Fin m × Fin ℓ))) '' (I : Set _))
  have hsub : blockSupported V S ≤ W := by
    intro f hf
    rw [mem_blockSupported] at hf
    let fv : V := ⟨f, hf.1⟩
    have hrep := b.sum_repr fv
    have hf_eq : f = ∑ t, (b.repr fv t) • (b t : LinForm (Fin m × Fin ℓ)) := by
      have h : ((∑ t, (b.repr fv t) • b t : V) : LinForm (Fin m × Fin ℓ)) = f :=
        congrArg Subtype.val hrep
      rw [← h, Submodule.coe_sum]
      simp only [Submodule.coe_smul_of_tower]
    rw [hf_eq]
    refine Submodule.sum_mem W fun t _ => ?_
    by_cases ht : t ∈ I
    · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    · have hpt : (piv t).1 ∉ S := by
        simpa [I] using ht
      have hfp : f (piv t) = 0 := hf.2 (piv t) hpt
      have heval : f (piv t) = b.repr fv t := by
        have h1 := congrFun hf_eq (piv t)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpiv, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
        exact h1
      have hzero : b.repr fv t = 0 := heval.symm.trans hfp
      simp [hzero]
  have hW_le : Module.finrank (ZMod 2) W ≤ I.card := by
    have hWeq : W = Submodule.span (ZMod 2)
        ((I.image fun t => (b t : LinForm (Fin m × Fin ℓ)) : Finset _) : Set _) := by
      dsimp only [W]
      congr 1
      ext x; simp
    calc
      Module.finrank (ZMod 2) W ≤
          (I.image fun t => (b t : LinForm (Fin m × Fin ℓ))).card := by
        rw [hWeq]
        exact finrank_span_finset_le_card _
      _ ≤ I.card := Finset.card_image_le
  exact (Submodule.finrank_mono hsub).trans (hW_le.trans hI_le)

/-- Helper: constructing a basis of `V` from `k = finrank V` vectors in `V` and `k` isolated
pivots in distinct blocks. -/
private theorem isSafeSubspace_of_isolated_pivots
    {V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))}
    {k : ℕ} (hk : Module.finrank (ZMod 2) V = k)
    (vecs : Fin k → V) (piv : Fin k → Fin m × Fin ℓ)
    (hinj : Function.Injective (fun t => (piv t).1))
    (hpiv : ∀ t s, (vecs t : LinForm (Fin m × Fin ℓ)) (piv s) = if t = s then 1 else 0) :
    IsSafeSubspace V := by
  subst hk
  have hli : LinearIndependent (ZMod 2) vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h1 := congrFun (congrArg Subtype.val hg) (piv s)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpiv, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  let b := basisOfLinearIndependentOfCardEqFinrank' vecs hli (Fintype.card_fin _)
  refine ⟨b, piv, hinj, fun t s => ?_⟩
  simpa [b] using hpiv t s

/-- Auxiliary inductive proof of the converse Hall characterization on subspaces supported inside
a set of blocks `U`. -/
private theorem isSafeSubspace_of_forall_finrank_le_aux :
    ∀ (n : ℕ) (U : Finset (Fin m)), U.card = n →
      ∀ (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))),
        (∀ f ∈ V, ∀ p : Fin m × Fin ℓ, p.1 ∉ U → f p = 0) →
        (∀ S : Finset (Fin m), Module.finrank (ZMod 2) (blockSupported V S) ≤ S.card) →
        IsSafeSubspace V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU V hVsupp hHall
    set k := Module.finrank (ZMod 2) V with hk_def
    by_cases hk0 : k = 0
    · exact isSafeSubspace_of_isolated_pivots (hk_def.symm.trans hk0) Fin.elim0 Fin.elim0
        (fun t => t.elim0) (fun t => t.elim0)
    by_cases hk1 : k = 1
    · have hne : V ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hk_def
        omega
      obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hex : ∃ p : Fin m × Fin ℓ, f p = 1 := by
        by_contra hall
        push Not at hall
        apply hf0
        ext p
        rcases zmod2_eq_zero_or_one (f p) with h | h
        · exact h
        · exact absurd h (hall p)
      obtain ⟨p₀, hp₀⟩ := hex
      exact isSafeSubspace_of_isolated_pivots (hk_def.symm.trans hk1) (fun _ => ⟨f, hfV⟩)
        (fun _ => p₀)
        (fun a b _ => Subsingleton.elim a b) (fun a b => by
          have : a = b := Subsingleton.elim a b
          simp [this, hp₀])
 -- Now `k ≥ 2`. First check if `V` is supported in a proper subset `S ⊂ U`.
    have hk2 : 2 ≤ k := by omega
    by_cases hpropV : ∃ S : Finset (Fin m), S ⊂ U ∧ blockSupported V S = V
    · obtain ⟨S, hSU, hVS⟩ := hpropV
      refine ih S.card (hU ▸ Finset.card_lt_card hSU) S rfl V (fun f hf p hp => ?_) hHall
      rw [← hVS, mem_blockSupported] at hf
      exact hf.2 p hp
 -- Next check if there is a nonempty proper tight subset `S ⊂ U` with `finrank V_S = #S`.
    by_cases htight : ∃ S : Finset (Fin m), S ⊂ U ∧ S.Nonempty ∧
        Module.finrank (ZMod 2) (blockSupported V S) = S.card
    · obtain ⟨S, hSU, hSne, hStight⟩ := htight
      let V₁ := blockSupported V S
      let V₂ := V.map (removeBlocksLM S)
      have hSlt : S.card < n := hU ▸ Finset.card_lt_card hSU
      have hUSlt : (U \ S).card < n := by
        have hss : S ⊆ U := hSU.1
        have := Finset.card_sdiff_add_card_eq_card hss
        have := hSne.card_pos
        omega
      have hV₁_safe : IsSafeSubspace V₁ :=
        ih S.card hSlt S rfl V₁ (fun f hf p hp => (mem_blockSupported.1 hf).2 p hp) fun T => by
          have hle : blockSupported V₁ T ≤ blockSupported V T := by
            intro f hf
            rw [mem_blockSupported] at hf ⊢
            exact ⟨(mem_blockSupported.1 hf.1).1, hf.2⟩
          exact (Submodule.finrank_mono hle).trans (hHall T)
      have hV₂_supp : ∀ g ∈ V₂, ∀ p : Fin m × Fin ℓ, p.1 ∉ U \ S → g p = 0 := by
        rintro _ ⟨f, hfV, rfl⟩ p hp
        by_cases hpS : p.1 ∈ S
        · simp [removeBlocksLM, removeBlocks, hpS]
        · have hpU : p.1 ∉ U := fun hU => hp (Finset.mem_sdiff.2 ⟨hU, hpS⟩)
          simp [removeBlocksLM, removeBlocks, hpS, hVsupp f hfV p hpU]
      have hV₂_Hall : ∀ T : Finset (Fin m),
          Module.finrank (ZMod 2) (blockSupported V₂ T) ≤ T.card := by
        intro T
        have h1 := finrank_blockSupported_map_removeBlocks V S T
        rw [hStight] at h1
        have h2 := hHall (S ∪ T)
        have h3 : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
        change Module.finrank (ZMod 2) (blockSupported V₂ T) + S.card =
          Module.finrank (ZMod 2) (blockSupported V (S ∪ T)) at h1
        omega
      have hV₂_safe : IsSafeSubspace V₂ := ih (U \ S).card hUSlt (U \ S) rfl V₂ hV₂_supp hV₂_Hall
      set r₁ := Module.finrank (ZMod 2) V₁
      set r₂ := Module.finrank (ZMod 2) V₂
      obtain ⟨b₁, piv₁, hinj₁, hpiv₁⟩ := hV₁_safe
      obtain ⟨b₂, piv₂, hinj₂, hpiv₂⟩ := hV₂_safe
      have hrsum : r₁ + r₂ = k := by
        have h := finrank_map_removeBlocks_add_blockSupported V S
        change r₂ + r₁ = k at h
        omega
 -- Every pivot of `V₁` lies in `S`, and every pivot of `V₂` lies in `U \ S`.
      have hpiv₁_mem : ∀ a : Fin r₁, (piv₁ a).1 ∈ S := fun a => by
        by_contra hnot
        have h0 := (mem_blockSupported.1 (b₁ a).2).2 (piv₁ a) hnot
        have h1 := hpiv₁ a a
        simp only [↓reduceIte] at h1
        exact one_ne_zero (h1.symm.trans h0)
      have hpiv₂_mem : ∀ t : Fin r₂, (piv₂ t).1 ∈ U \ S := fun t => by
        by_contra hnot
        have h0 := hV₂_supp (b₂ t).1 (b₂ t).2 (piv₂ t) hnot
        have h1 := hpiv₂ t t
        simp only [↓reduceIte] at h1
        exact one_ne_zero (h1.symm.trans h0)
 -- Lift each basis element of `V₂` to `V` and eliminate its coordinates on `piv₁`.
      have hlift : ∀ t : Fin r₂, ∃ g : V, removeBlocks S g.1 = (b₂ t).1 := fun t => by
        obtain ⟨f, hfV, hfeq⟩ := (b₂ t).2
        exact ⟨⟨f, hfV⟩, hfeq⟩
      choose gLift hgLift using hlift
      let gAdj : Fin r₂ → V := fun t =>
        gLift t + ∑ a : Fin r₁, ((gLift t).1 (piv₁ a)) • ⟨(b₁ a).1,
          (mem_blockSupported.1 (b₁ a).2).1⟩
      let vecs : Fin (r₁ + r₂) → V :=
        Fin.addCases (fun a => ⟨(b₁ a).1, (mem_blockSupported.1 (b₁ a).2).1⟩) gAdj
      let piv : Fin (r₁ + r₂) → Fin m × Fin ℓ := Fin.addCases piv₁ piv₂
      refine isSafeSubspace_of_isolated_pivots (hk_def.symm.trans hrsum.symm) vecs piv ?_ ?_
      · intro x y
        refine Fin.addCases (fun a => ?_) (fun t => ?_) x
        · refine Fin.addCases (fun a' => ?_) (fun t' => ?_) y
          · intro hxy
            simp only [piv, Fin.addCases_left] at hxy
            exact congrArg (Fin.castAdd r₂) (hinj₁ hxy)
          · intro hxy
            simp only [piv, Fin.addCases_left, Fin.addCases_right] at hxy
            have h1 := hpiv₁_mem a
            have h2 := (Finset.mem_sdiff.1 (hpiv₂_mem t')).2
            exact absurd (hxy ▸ h1) h2
        · refine Fin.addCases (fun a' => ?_) (fun t' => ?_) y
          · intro hxy
            simp only [piv, Fin.addCases_left, Fin.addCases_right] at hxy
            have h1 := hpiv₁_mem a'
            have h2 := (Finset.mem_sdiff.1 (hpiv₂_mem t)).2
            exact absurd (hxy.symm ▸ h1) h2
          · intro hxy
            simp only [piv, Fin.addCases_right] at hxy
            exact congrArg (Fin.natAdd r₁) (hinj₂ hxy)
      · intro x y
        refine Fin.addCases (fun a => ?_) (fun t => ?_) x
        · refine Fin.addCases (fun a' => ?_) (fun t' => ?_) y
          · simp [vecs, piv, hpiv₁]
          · simp only [vecs, piv, Fin.addCases_left, Fin.addCases_right]
            have hne : Fin.castAdd r₂ a ≠ Fin.natAdd r₁ t' := by
              intro h
              have := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            simp only [hne, ↓reduceIte]
            exact (mem_blockSupported.1 (b₁ a).2).2 (piv₂ t')
              (Finset.mem_sdiff.1 (hpiv₂_mem t')).2
        · refine Fin.addCases (fun a' => ?_) (fun t' => ?_) y
          · simp only [vecs, piv, Fin.addCases_left, Fin.addCases_right, gAdj]
            have hne : Fin.natAdd r₁ t ≠ Fin.castAdd r₂ a' := by
              intro h
              have := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            simp only [hne, ↓reduceIte, Submodule.coe_add, Submodule.coe_sum,
              Submodule.coe_smul_of_tower, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, hpiv₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              zmod2_add_self]
          · simp only [vecs, piv, Fin.addCases_right, gAdj]
            have hiff : (Fin.natAdd r₁ t = Fin.natAdd r₁ t') ↔ t = t' :=
              ⟨fun h => Fin.ext (by
                have := congrArg Fin.val h
                simp only [Fin.val_natAdd] at this; omega), fun h => h ▸ rfl⟩
            simp only [hiff, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
              Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hsum0 : ∑ a : Fin r₁, (gLift t).1 (piv₁ a) * (b₁ a).1 (piv₂ t') = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have h0 := (mem_blockSupported.1 (b₁ a).2).2 (piv₂ t')
                (Finset.mem_sdiff.1 (hpiv₂_mem t')).2
              simp [h0]
            rw [hsum0, add_zero]
            have hnotS : (piv₂ t').1 ∉ S := (Finset.mem_sdiff.1 (hpiv₂_mem t')).2
            have hrem := congrFun (hgLift t) (piv₂ t')
            simp only [removeBlocks, hnotS, ↓reduceIte] at hrem
            rw [hrem, hpiv₂]
 -- Otherwise every nonempty proper subset `S ⊂ U` has `finrank (blockSupported V S) < #S`.
    push Not at hpropV htight
    have hstrict : ∀ S : Finset (Fin m), S ⊂ U → S.Nonempty →
        Module.finrank (ZMod 2) (blockSupported V S) + 1 ≤ S.card := fun S hSU hSne => by
      have h1 := hHall S
      have h2 := htight S hSU hSne
      omega
    have hVne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hk_def
      omega
    obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    have hex : ∃ p : Fin m × Fin ℓ, f p = 1 := by
      by_contra hall
      push Not at hall
      apply hf0
      ext p
      rcases zmod2_eq_zero_or_one (f p) with h | h
      · exact h
      · exact absurd h (hall p)
    obtain ⟨p₀, hp₀⟩ := hex
    set i₀ := p₀.1
    have hi₀U : i₀ ∈ U := by
      by_contra hnot
      have := hVsupp f hfV p₀ hnot
      exact absurd (hp₀.symm.trans this) (by decide)
    have hUcard_ge : k ≤ U.card := by
      have hVU : blockSupported V U = V := by
        ext g
        simp only [mem_blockSupported]
        exact ⟨fun h => h.1, fun hg => ⟨hg, hVsupp g hg⟩⟩
      have h := hHall U
      rw [hVU, ← hk_def] at h
      exact h
    have hsing_ss : ({i₀} : Finset (Fin m)) ⊂ U := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi₀U, fun heq => ?_⟩
      have h1 : U.card = 1 := by rw [← heq]; simp
      omega
    have hsing_zero : Module.finrank (ZMod 2) (blockSupported V {i₀}) = 0 := by
      have := hstrict {i₀} hsing_ss (Finset.singleton_nonempty i₀)
      simp only [Finset.card_singleton] at this
      omega
    have hsing_bot : blockSupported V {i₀} = ⊥ :=
      Submodule.finrank_eq_zero.1 hsing_zero
 -- Define `V' = {h ∈ V | h p₀ = 0}` of dimension `k - 1`.
    let evp₀ : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj p₀).domRestrict V
    let V' : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)) :=
      V ⊓ LinearMap.ker (LinearMap.proj (R := ZMod 2) p₀)
    have hrange_ev : LinearMap.range evp₀ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • ⟨f, hfV⟩, ?_⟩
      simp [evp₀, hp₀]
    have hfinrank_V' : Module.finrank (ZMod 2) V' + 1 = k := by
      have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker evp₀) =
          Module.finrank (ZMod 2) V' := by
        let e : LinearMap.ker evp₀ ≃ₗ[ZMod 2] V' :=
          { toFun := fun ⟨⟨h, hh⟩, hk⟩ => ⟨h, hh, hk⟩
            invFun := fun ⟨h, hh, hk⟩ => ⟨⟨h, hh⟩, hk⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker evp₀
      rw [hrange_ev, finrank_top, Module.finrank_self, hker_eq] at hrn
      omega
 -- Project `V'` off block `{i₀}` onto `U' = U.erase i₀`.
    let W := V'.map (removeBlocksLM {i₀})
    let U' := U.erase i₀
    have hU'card : U'.card < n := by
      have h := Finset.card_erase_lt_of_mem hi₀U
      change U'.card < U.card at h
      omega
    have hV'ker : blockSupported V' {i₀} = ⊥ := by
      rw [eq_bot_iff, ← hsing_bot]
      intro g hg
      rw [mem_blockSupported] at hg ⊢
      exact ⟨hg.1.1, hg.2⟩
    have hfinrank_W : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) V' := by
      have h1 := finrank_map_removeBlocks_add_blockSupported V' {i₀}
      rw [hV'ker, finrank_bot, add_zero] at h1
      exact h1
    have hW_supp : ∀ g ∈ W, ∀ p : Fin m × Fin ℓ, p.1 ∉ U' → g p = 0 := by
      rintro _ ⟨h, hhV', rfl⟩ p hp
      by_cases hpi : p.1 = i₀
      · simp [removeBlocksLM, removeBlocks, hpi]
      · have hpU : p.1 ∉ U := fun hU => hp (Finset.mem_erase.2 ⟨hpi, hU⟩)
        simp [removeBlocksLM, removeBlocks, hpi, hVsupp h hhV'.1 p hpU]
    have hW_Hall : ∀ T : Finset (Fin m),
        Module.finrank (ZMod 2) (blockSupported W T) ≤ T.card := by
      intro T
      have h1 := finrank_blockSupported_map_removeBlocks V' {i₀} T
      rw [hV'ker, finrank_bot, add_zero] at h1
      rw [h1]
      by_cases hT0 : (T ∩ U') = ∅
      · -- Every form in `blockSupported V' ({i₀} ∪ T)` is supported in `({i₀} ∪ T) ∩ U ⊆ {i₀}`.
        have hsub : blockSupported V' ({i₀} ∪ T) ≤ blockSupported V' {i₀} := by
          intro g hg
          rw [mem_blockSupported] at hg ⊢
          refine ⟨hg.1, fun p hp => ?_⟩
          by_cases hpU : p.1 ∈ U
          · have hpU' : p.1 ∈ U' := Finset.mem_erase.2 ⟨by simpa using hp, hpU⟩
            have hpT : p.1 ∉ T := fun hT =>
              Finset.notMem_empty p.1 (hT0 ▸ Finset.mem_inter.2 ⟨hT, hpU'⟩)
            exact hg.2 p fun h => (Finset.mem_union.1 h).elim hp hpT
          · exact hVsupp g hg.1.1 p hpU
        have h0 : Module.finrank (ZMod 2) (blockSupported V' ({i₀} ∪ T)) = 0 := by
          have := Submodule.finrank_mono hsub
          rw [hV'ker, finrank_bot] at this
          omega
        omega
      · let T' := T ∩ U'
        have hT'sub : T' ⊆ T := Finset.inter_subset_left
        have hT'U' : T' ⊆ U' := Finset.inter_subset_right
        have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.2 hT0
        have hi₀_not_T' : i₀ ∉ T' := fun h => (Finset.mem_erase.1 (hT'U' h)).1 rfl
        have hsubV' : blockSupported V' ({i₀} ∪ T) ≤ blockSupported V' (insert i₀ T') := by
          intro g hg
          rw [mem_blockSupported] at hg ⊢
          refine ⟨hg.1, fun p hp => ?_⟩
          by_cases hpU : p.1 ∈ U
          · have hne : p.1 ≠ i₀ := fun h => hp (Finset.mem_insert.2 (Or.inl h))
            have hpT : p.1 ∉ T := fun hT =>
              hp (Finset.mem_insert.2 (Or.inr (Finset.mem_inter.2 ⟨hT, Finset.mem_erase.2 ⟨hne,
                hpU⟩⟩)))
            exact hg.2 p (by simp [hne, hpT])
          · exact hVsupp g hg.1.1 p hpU
        have hle1 := Submodule.finrank_mono hsubV'
        by_cases hfull : insert i₀ T' = U
        · have hcard : T'.card = U.card - 1 := by
            have h1 := Finset.card_insert_of_notMem hi₀_not_T'
            rw [hfull] at h1
            omega
          have hle2 : Module.finrank (ZMod 2) (blockSupported V' (insert i₀ T')) ≤
              Module.finrank (ZMod 2) V' :=
            Submodule.finrank_mono (fun g hg => (mem_blockSupported.1 hg).1)
          have hle3 : T'.card ≤ T.card := Finset.card_le_card hT'sub
          omega
        · have hss : insert i₀ T' ⊂ U := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨?_, hfull⟩
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hi₀U
            · exact Finset.erase_subset i₀ U (hT'U' hx)
          have hleV : blockSupported V' (insert i₀ T') ≤ blockSupported V (insert i₀ T') :=
            fun g hg => mem_blockSupported.2 ⟨(mem_blockSupported.1 hg).1.1,
              (mem_blockSupported.1 hg).2⟩
          have hst := hstrict (insert i₀ T') hss (Finset.insert_nonempty i₀ T')
          rw [Finset.card_insert_of_notMem hi₀_not_T'] at hst
          have hle2 := Submodule.finrank_mono hleV
          have hle3 : T'.card ≤ T.card := Finset.card_le_card hT'sub
          omega
    have hW_safe : IsSafeSubspace W := ih U'.card hU'card U' rfl W hW_supp hW_Hall
    set r := Module.finrank (ZMod 2) W
    obtain ⟨b₂, piv₂, hinj₂, hpiv₂⟩ := hW_safe
    have hrk : r + 1 = k := by omega
    have hpiv₂_ne : ∀ t : Fin r, (piv₂ t).1 ≠ i₀ := fun t heq => by
      have hnot : (piv₂ t).1 ∉ U' := by simp [U', heq]
      have h0 := hW_supp (b₂ t).1 (b₂ t).2 (piv₂ t) hnot
      have h1 := hpiv₂ t t
      simp only [↓reduceIte] at h1
      exact one_ne_zero (h1.symm.trans h0)
 -- Lift each basis element of `W` back to `V'` (so it vanishes at `p₀`).
    have hlift : ∀ t : Fin r, ∃ g : V', removeBlocks {i₀} g.1 = (b₂ t).1 := fun t => by
      obtain ⟨h, hhV', hheq⟩ := (b₂ t).2
      exact ⟨⟨h, hhV'⟩, hheq⟩
    choose gLift hgLift using hlift
    let fAdj : V := ⟨f, hfV⟩ + ∑ t : Fin r, (f (piv₂ t)) • ⟨(gLift t).1, (gLift t).2.1⟩
    let vecs : Fin (r + 1) → V := Fin.cons fAdj fun t => ⟨(gLift t).1, (gLift t).2.1⟩
    let piv : Fin (r + 1) → Fin m × Fin ℓ := Fin.cons p₀ piv₂
    refine isSafeSubspace_of_isolated_pivots (hk_def.symm.trans hrk.symm) vecs piv ?_ ?_
    · intro x y
      refine Fin.cases ?_ (fun t => ?_) x
      · refine Fin.cases (fun _ => rfl) (fun t' => ?_) y
        intro hxy
        simp only [piv, Fin.cons_zero, Fin.cons_succ] at hxy
        exact absurd hxy.symm (hpiv₂_ne t')
      · refine Fin.cases ?_ (fun t' => ?_) y
        · intro hxy
          simp only [piv, Fin.cons_zero, Fin.cons_succ] at hxy
          exact absurd hxy (hpiv₂_ne t)
        · intro hxy
          simp only [piv, Fin.cons_succ] at hxy
          exact congrArg Fin.succ (hinj₂ hxy)
    · intro x y
      refine Fin.cases ?_ (fun t => ?_) x
      · refine Fin.cases ?_ (fun t' => ?_) y
        · simp only [vecs, piv, Fin.cons_zero, ↓reduceIte, fAdj, Submodule.coe_add,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, hp₀]
          have hsum0 : ∑ t : Fin r, f (piv₂ t) * (gLift t).1 p₀ = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have h0 : (gLift t).1 p₀ = 0 := (gLift t).2.2
            simp [h0]
          rw [hsum0, add_zero]
        · have hne0 : (0 : Fin (r + 1)) ≠ t'.succ := Ne.symm (Fin.succ_ne_zero t')
          simp only [vecs, piv, Fin.cons_zero, Fin.cons_succ, hne0, ↓reduceIte,
            fAdj, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hterm : ∀ t : Fin r, (gLift t).1 (piv₂ t') = if t = t' then 1 else 0 := fun t => by
            have hrem := congrFun (hgLift t) (piv₂ t')
            have hne := hpiv₂_ne t'
            simp only [removeBlocks, Finset.mem_singleton, hne, ↓reduceIte] at hrem
            rw [hrem, hpiv₂]
          simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, zmod2_add_self]
      · refine Fin.cases ?_ (fun t' => ?_) y
        · simp only [vecs, piv, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          exact (gLift t).2.2
        · simp only [vecs, piv, Fin.cons_succ, Fin.succ_inj]
          have hrem := congrFun (hgLift t) (piv₂ t')
          have hne := hpiv₂_ne t'
          simp only [removeBlocks, Finset.mem_singleton, hne, ↓reduceIte] at hrem
          rw [hrem, hpiv₂]

/-- **Hall-type characterization of safe subspaces**: a subspace `V` of linear forms over
`Fin m × Fin ℓ` is safe if and only if `finrank (blockSupported V S) ≤ #S` for every set of
blocks `S ⊆ Fin m`. -/
theorem isSafeSubspace_iff (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    IsSafeSubspace V ↔
      ∀ S : Finset (Fin m), Module.finrank (ZMod 2) (blockSupported V S) ≤ S.card :=
  ⟨finrank_blockSupported_le_of_isSafeSubspace, fun h =>
    isSafeSubspace_of_forall_finrank_le_aux (Finset.univ : Finset (Fin m)).card Finset.univ rfl V
      (fun _ _ p hp => absurd (Finset.mem_univ p.1) hp) h⟩

/-- Integer excess function `φ_V(S) = finrank (blockSupported V S) - #S`. -/
noncomputable def blockExcess (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)))
    (S : Finset (Fin m)) : ℤ :=
  (Module.finrank (ZMod 2) (blockSupported V S) : ℤ) - (S.card : ℤ)

/-- `blockExcess V ∅ = 0`. -/
@[simp] theorem blockExcess_empty (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    blockExcess V ∅ = 0 := by
  have hbot : blockSupported V ∅ = ⊥ := by
    ext f
    simp only [mem_blockSupported, Finset.notMem_empty, not_false_eq_true, forall_const,
      Submodule.mem_bot]
    exact ⟨fun ⟨_, h⟩ => funext h, fun h => ⟨h ▸ V.zero_mem, fun p => by simp [h]⟩⟩
  simp [blockExcess, hbot]

/-- Supermodularity of `blockExcess V`. -/
theorem blockExcess_supermodular (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)))
    (S T : Finset (Fin m)) :
    blockExcess V S + blockExcess V T ≤ blockExcess V (S ∪ T) + blockExcess V (S ∩ T) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (blockSupported V S) (blockSupported V T)
  have h2 := Submodule.finrank_mono (blockSupported_sup_le_union V S T)
  have h3 := blockSupported_inter V S T
  rw [← h3] at h1
  have h4 := Finset.card_union_add_card_inter S T
  simp only [blockExcess]
  omega

/-- `V.map (removeBlocksLM S)` is safe iff `blockExcess V U ≤ blockExcess V S` for all `U ⊇ S`. -/
theorem isSafeSubspace_map_removeBlocks_iff
    (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) (S : Finset (Fin m)) :
    IsSafeSubspace (V.map (removeBlocksLM S)) ↔
      ∀ U : Finset (Fin m), S ⊆ U → blockExcess V U ≤ blockExcess V S := by
  rw [isSafeSubspace_iff]
  constructor
  · intro h U hSU
    have hT := h (U \ S)
    have h1 := finrank_blockSupported_map_removeBlocks V S (U \ S)
    rw [Finset.union_sdiff_of_subset hSU] at h1
    have hcard := Finset.card_sdiff_add_card_eq_card hSU
    simp only [blockExcess]
    omega
  · intro h T
    have h1 := finrank_blockSupported_map_removeBlocks V S T
    have h2 := h (S ∪ T) Finset.subset_union_left
    have h3 : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
    simp only [blockExcess] at h2
    omega

/-- A set of blocks `S` is a **closure** of `F` if `S` is inclusion-minimal such that `F[\S]`
is safe. -/
def IsClosure (F : Set (LinForm (Fin m × Fin ℓ))) (S : Finset (Fin m)) : Prop :=
  IsSafe (removeBlocksSet S F) ∧ ∀ S' : Finset (Fin m), S' ⊂ S → ¬ IsSafe (removeBlocksSet S' F)

/-- Maximum value of `blockExcess V` over all subsets of `Fin m`. -/
private noncomputable def maxBlockExcess (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) : ℤ :=
  (Finset.univ.image (blockExcess V)).max' (Finset.image_nonempty.2 Finset.univ_nonempty)

private theorem blockExcess_le_max (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ)))
    (S : Finset (Fin m)) : blockExcess V S ≤ maxBlockExcess V :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ S))

private theorem exists_eq_maxBlockExcess (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    ∃ S : Finset (Fin m), blockExcess V S = maxBlockExcess V := by
  obtain ⟨S, _, hS⟩ := Finset.mem_image.1
    (Finset.max'_mem (Finset.univ.image (blockExcess V))
      (Finset.image_nonempty.2 Finset.univ_nonempty))
  exact ⟨S, hS⟩

/-- Canonical closure `Cl(V)` of a subspace `V`: the intersection of all maximizers of
`blockExcess V`. -/
noncomputable def closureSubspace (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    Finset (Fin m) :=
  (Finset.univ.filter fun S : Finset (Fin m) => blockExcess V S = maxBlockExcess V).inf'
    (by
      obtain ⟨S, hS⟩ := exists_eq_maxBlockExcess V
      exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩⟩)
    id

/-- Canonical closure `Cl(F)` of a set of linear forms `F`. -/
noncomputable def closure (F : Set (LinForm (Fin m × Fin ℓ))) : Finset (Fin m) :=
  closureSubspace (Submodule.span (ZMod 2) F)

theorem closure_eq_closureSubspace (F : Set (LinForm (Fin m × Fin ℓ))) :
    closure F = closureSubspace (Submodule.span (ZMod 2) F) := by
  unfold closure; rfl

/-- `closureSubspace V` itself attains `maxBlockExcess V`. -/
private theorem blockExcess_closureSubspace (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    blockExcess V (closureSubspace V) = maxBlockExcess V := by
  have hstep : ∀ (C : Finset (Finset (Fin m))) (hC : C.Nonempty),
      (∀ S ∈ C, blockExcess V S = maxBlockExcess V) →
      blockExcess V (C.inf' hC id) = maxBlockExcess V := by
    intro C
    induction C using Finset.induction_on with
    | empty => intro hC; exact absurd hC Finset.not_nonempty_empty
    | @insert S C hSC ih =>
      intro hne hall
      by_cases hC : C.Nonempty
      · rw [Finset.inf'_insert hC]
        have hS := hall S (Finset.mem_insert_self S C)
        have hCi := ih hC fun T hT => hall T (Finset.mem_insert_of_mem hT)
        have hsup := blockExcess_supermodular V S (C.inf' hC id)
        have hmax1 := blockExcess_le_max V (S ∪ C.inf' hC id)
        have hmax2 := blockExcess_le_max V (S ∩ C.inf' hC id)
        change blockExcess V (S ∩ C.inf' hC id) = maxBlockExcess V
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hC
        subst hC
        simpa using hall S (Finset.mem_singleton_self S)
  exact hstep _ _ fun S hS => (Finset.mem_filter.1 hS).2

/-- `closureSubspace V` is contained in every set `S` for which `V[\S]` is safe. -/
theorem closureSubspace_subset_of_isSafe
    {V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))} {S : Finset (Fin m)}
    (hS : IsSafeSubspace (V.map (removeBlocksLM S))) :
    closureSubspace V ⊆ S := by
  have hU := (isSafeSubspace_map_removeBlocks_iff V S).1 hS
  set C := closureSubspace V
  have hCmax : blockExcess V C = maxBlockExcess V := blockExcess_closureSubspace V
  have h1 := hU (S ∪ C) Finset.subset_union_left
  have hsup := blockExcess_supermodular V S C
  have hle := blockExcess_le_max V (S ∩ C)
  have hSCmax : blockExcess V (S ∩ C) = maxBlockExcess V := by omega
  have hmem : S ∩ C ∈ Finset.univ.filter fun T : Finset (Fin m) =>
      blockExcess V T = maxBlockExcess V :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hSCmax⟩
  have hsub : C ⊆ S ∩ C := Finset.inf'_le id hmem
  exact hsub.trans Finset.inter_subset_left

/-- `V[\Cl(V)]` is safe. -/
theorem isSafeSubspace_map_closureSubspace
    (V : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))) :
    IsSafeSubspace (V.map (removeBlocksLM (closureSubspace V))) := by
  rw [isSafeSubspace_map_removeBlocks_iff]
  intro U _
  rw [blockExcess_closureSubspace]
  exact blockExcess_le_max V U

/-- `closure F` satisfies `IsClosure F (closure F)`. -/
theorem isClosure_closure (F : Set (LinForm (Fin m × Fin ℓ))) :
    IsClosure F (closure F) := by
  refine ⟨?_, ?_⟩
  · rw [IsSafe, span_removeBlocksSet]
    exact isSafeSubspace_map_closureSubspace (Submodule.span (ZMod 2) F)
  · intro S' hss hsafe
    rw [IsSafe, span_removeBlocksSet] at hsafe
    have hsub := closureSubspace_subset_of_isSafe hsafe
    exact hss.2 hsub

/-- for any set of linear forms `F`, its closure is unique. -/
theorem closure_unique (F : Set (LinForm (Fin m × Fin ℓ))) :
    ∃! S : Finset (Fin m), IsClosure F S := by
  refine ⟨closure F, isClosure_closure F, fun S hS => ?_⟩
  have h1 : closure F ⊆ S := by
    have hsafe := hS.1
    rw [IsSafe, span_removeBlocksSet] at hsafe
    exact closureSubspace_subset_of_isSafe hsafe
  by_contra hne
  have hss : closure F ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨h1, Ne.symm hne⟩
  exact hS.2 (closure F) hss (isClosure_closure F).1

/-- Characterization: `IsClosure F S ↔ S = closure F`. -/
theorem isClosure_iff_eq_closure (F : Set (LinForm (Fin m × Fin ℓ))) (S : Finset (Fin m)) :
    IsClosure F S ↔ S = closure F :=
  ⟨fun h => (closure_unique F).unique h (isClosure_closure F), fun h => h ▸ isClosure_closure F⟩

/-- **the result(2) ([20], span invariance)**: if `⟨F⟩ = ⟨G⟩`, then `Cl(F) = Cl(G)`. -/
theorem closure_span_eq {F G : Set (LinForm (Fin m × Fin ℓ))}
    (h : Submodule.span (ZMod 2) F = Submodule.span (ZMod 2) G) :
    closure F = closure G := by
  simp [closure, h]

/-- Subspace monotonicity of `closureSubspace`: if `V ≤ W`, then `Cl(V) ⊆ Cl(W)`. -/
theorem closureSubspace_mono {V W : Submodule (ZMod 2) (LinForm (Fin m × Fin ℓ))}
    (hVW : V ≤ W) : closureSubspace V ⊆ closureSubspace W := by
  set S := closureSubspace V
  set T := closureSubspace W
  have hTmax := blockExcess_closureSubspace W
  have hTW : blockExcess W (S ∪ T) ≤ blockExcess W T := by
    rw [hTmax]; exact blockExcess_le_max W (S ∪ T)
 -- `blockSupported V S ⊓ blockSupported W T = blockSupported V (S ∩ T)`.
  have hinf : blockSupported V S ⊓ blockSupported W T = blockSupported V (S ∩ T) := by
    ext f
    simp only [Submodule.mem_inf, mem_blockSupported, Finset.mem_inter, not_and_or]
    constructor
    · rintro ⟨⟨hfV, hfS⟩, ⟨_, hfT⟩⟩
      exact ⟨hfV, fun p hp => hp.elim (hfS p) (hfT p)⟩
    · rintro ⟨hfV, hfST⟩
      exact ⟨⟨hfV, fun p hp => hfST p (Or.inl hp)⟩,
        ⟨hVW hfV, fun p hp => hfST p (Or.inr hp)⟩⟩
  have hsup_le : blockSupported V S ⊔ blockSupported W T ≤ blockSupported W (S ∪ T) := by
    refine sup_le ?_ ?_
    · intro f hf
      rw [mem_blockSupported] at hf ⊢
      exact ⟨hVW hf.1, fun p hp => hf.2 p fun h => hp (Finset.mem_union_left _ h)⟩
    · intro f hf
      rw [mem_blockSupported] at hf ⊢
      exact ⟨hf.1, fun p hp => hf.2 p fun h => hp (Finset.mem_union_right _ h)⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (blockSupported V S) (blockSupported W T)
  have h2 := Submodule.finrank_mono hsup_le
  rw [hinf] at h1
  have hcard := Finset.card_union_add_card_inter S T
  simp only [blockExcess] at hTW
  have hVge : blockExcess V S ≤ blockExcess V (S ∩ T) := by
    simp only [blockExcess]
    omega
  have hSmax : blockExcess V S = maxBlockExcess V := blockExcess_closureSubspace V
  have hSTmax : blockExcess V (S ∩ T) = maxBlockExcess V := by
    have := blockExcess_le_max V (S ∩ T)
    omega
  have hmem : S ∩ T ∈ Finset.univ.filter fun U : Finset (Fin m) =>
      blockExcess V U = maxBlockExcess V :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hSTmax⟩
  exact (Finset.inf'_le id hmem).trans Finset.inter_subset_right

/-- **the result(1) ([20], monotonicity)**: if `F ⊆ G`, then `Cl(F) ⊆ Cl(G)`. -/
theorem closure_mono {F G : Set (LinForm (Fin m × Fin ℓ))} (hFG : F ⊆ G) :
    closure F ⊆ closure G :=
  closureSubspace_mono (Submodule.span_mono hFG)

/-- **the result(3) ([20], size bound)**:
`|Cl(F)| + dim ⟨F[\Cl(F)]⟩ ≤ dim ⟨F⟩`. -/
theorem closure_card_add_finrank_le (F : Set (LinForm (Fin m × Fin ℓ))) :
    (closure F).card +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (removeBlocksSet (closure F) F)) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) := by
  set V := Submodule.span (ZMod 2) F
  rw [span_removeBlocksSet]
  have hrn := finrank_map_removeBlocks_add_blockSupported V (closureSubspace V)
  have h0 : (0 : ℤ) ≤ blockExcess V (closureSubspace V) := by
    rw [blockExcess_closureSubspace, ← blockExcess_empty V]
    exact blockExcess_le_max V ∅
  simp only [blockExcess] at h0
  change (closureSubspace V).card +
    Module.finrank (ZMod 2) (V.map (removeBlocksLM (closureSubspace V))) ≤
    Module.finrank (ZMod 2) V
  omega

/-- Corollary of the result(3): `|Cl(F)| ≤ dim ⟨F⟩`. -/
theorem closure_card_le_finrank (F : Set (LinForm (Fin m × Fin ℓ))) :
    (closure F).card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F) :=
  le_trans (Nat.le_add_right _ _) (closure_card_add_finrank_le F)

end SafeAndClosure

end CslibFrontier.Logics.Propositional.ResXor

end
