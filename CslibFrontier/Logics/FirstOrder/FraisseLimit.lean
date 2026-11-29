module

public import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Hintikka
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Satisfiability

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Range

/-!
# Fraïssé's existence theorem and Ryll-Nardzewski criteria for `ω`-categoricity

This module proves Fraïssé's existence theorem for countable Fraïssé limits together with
sufficient Ryll-Nardzewski criteria for `ω`-categoricity of countable first-order structures:

* `HasFiniteDefinableRelations`, `IsOmegaCategorical`: finiteness of definable `k`-ary relations
  and `ω`-categoricity of countable first-order structures.
* `hasFiniteDefinableRelations_of_finite`, `isOmegaCategorical_of_finite`: every finite structure
  is `ω`-categorical.
* `exists_isFraisseLimit`: every Fraïssé class `K` over a language with countably many function
  symbols has a countable Fraïssé limit `M` (`FirstOrder.Language.IsFraisseLimit K M`).
* `isOmegaCategorical_of_hasFiniteDefinableRelations`: sufficient direction of the
  Engeler–Ryll-Nardzewski–Svenonius theorem — every countable structure with finitely many
  first-order definable `k`-ary relations for every `k` is `ω`-categorical.
* `exists_aut_of_partialIso`, `hasFiniteDefinableRelations_of_ultrahomogeneous`,
  `hasFiniteDefinableRelations_of_ultrahomogeneous_injBounded`: ultrahomogeneous relational
  structures whose `k`-tuples fall into finitely many partial-isomorphism classes have finitely
  many definable `k`-ary relations.
* `hasFiniteDefinableRelations_reduct`: reducts along language morphisms preserve
  `HasFiniteDefinableRelations`.
-/

public section

namespace CslibFrontier.Logics.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open _root_.FirstOrder.Language.Substructure CategoryTheory

universe u v w

/-! ### `ω`-categoricity and finite definable relations -/

section OmegaCategorical

/-- A structure `D` has finitely many first-order definable `k`-ary relations for every `k`
(the Engeler–Ryll-Nardzewski–Svenonius finiteness condition). -/
@[expose] def HasFiniteDefinableRelations (L : Language.{u, v}) (D : Type w) [L.Structure D] :
    Prop :=
  ∀ k : ℕ, {S : Set (Fin k → D) | ∃ φ : L.Formula (Fin k), S = {a | φ.Realize a}}.Finite

/-- A countable structure `D` is `ω`-categorical: its complete first-order theory is
`ℵ₀`-categorical and it has finitely many first-order definable `k`-ary relations for every `k`. -/
@[expose] def IsOmegaCategorical (L : Language.{u, v}) (D : Type w) [L.Structure D] : Prop :=
  Countable D ∧ Cardinal.Categorical Cardinal.aleph0.{max u v} (L.completeTheory D) ∧
    HasFiniteDefinableRelations L D

/-- Every finite structure has finitely many first-order definable `k`-ary relations for every
`k`. -/
theorem hasFiniteDefinableRelations_of_finite (L : Language.{u, v}) (D : Type w)
    [L.Structure D] [Finite D] : HasFiniteDefinableRelations L D := fun _ ↦ Set.toFinite _

/-- Helper: disjunction over a list of `BoundedFormula`s. -/
private def bigSupFO {L : Language.{u, v}} {k : ℕ} :
    List (L.BoundedFormula Empty k) → L.BoundedFormula Empty k
  | [] => ⊥
  | φ :: φs => φ ⊔ bigSupFO φs

private theorem realize_bigSupFO {L : Language.{u, v}} {k : ℕ} {M : Type w} [L.Structure M]
    (φs : List (L.BoundedFormula Empty k)) (xs : Fin k → M) :
    (bigSupFO φs).Realize default xs ↔ ∃ φ ∈ φs, φ.Realize default xs := by
  induction φs with
  | nil => simp [bigSupFO]
  | cons φ φs ih => simp [bigSupFO, ih]

/-- Every finite `L`-structure is `ω`-categorical. -/
theorem isOmegaCategorical_of_finite (L : Language.{u, v}) (D : Type w)
    [L.Structure D] [Finite D] : IsOmegaCategorical L D := by
  refine ⟨inferInstance, ?_, hasFiniteDefinableRelations_of_finite L D⟩
  intro M N hM _
  have hM_inf : Infinite M := Cardinal.infinite_iff.mpr (le_of_eq hM.symm)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
  let disjs : L.BoundedFormula Empty (n + 1) :=
    bigSupFO ((List.finRange n).map fun i : Fin n ↦
      BoundedFormula.equal (Term.var (.inr (Fin.last n)))
        (Term.var (.inr i.castSucc)))
  let φ : L.Sentence := disjs.all.exs
  have hD : D ⊨ φ := by
    have hsat : ∀ (m : ℕ) (f : Fin m → D) (ψ : L.BoundedFormula Empty m),
        ψ.Realize default f → D ⊨ ψ.exs := by
      intro m
      induction m with
      | zero =>
        intro f ψ hψ
        have hf : f = default := funext fun i ↦ Fin.elim0 i
        simpa [Sentence.Realize, BoundedFormula.exs, Formula.Realize, hf] using hψ
      | succ m ih =>
        intro f ψ hψ
        have h1 : ψ.ex.Realize default (Fin.init f) := by
          rw [BoundedFormula.realize_ex]
          exact ⟨f (Fin.last m), by simpa [Fin.snoc_init_self] using hψ⟩
        exact ih (Fin.init f) ψ.ex h1
    apply hsat n e.symm disjs.all
    rw [BoundedFormula.realize_all]
    intro x
    rw [realize_bigSupFO]
    refine ⟨_, List.mem_map.mpr ⟨e x, List.mem_finRange _, rfl⟩, ?_⟩
    simp [BoundedFormula.Realize, Fin.snoc_last, Fin.snoc_castSucc]
  have hM_mod : M ⊨ φ := Theory.realize_sentence_of_mem (L.completeTheory D) hD
  have hbound : ∃ f : Fin n → M, ∀ x : M, ∃ i : Fin n, x = f i := by
    have extract : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m),
        M ⊨ ψ.exs → ∃ f : Fin m → M, ψ.Realize default f := by
      intro m
      induction m with
      | zero => intro ψ hψ; exact ⟨Fin.elim0, hψ⟩
      | succ m ih =>
        intro ψ hψ
        obtain ⟨g, hg⟩ := ih ψ.ex hψ
        rw [BoundedFormula.realize_ex] at hg
        obtain ⟨a, ha⟩ := hg
        exact ⟨Fin.snoc g a, ha⟩
    obtain ⟨f, hf⟩ := extract n disjs.all hM_mod
    refine ⟨f, fun x ↦ ?_⟩
    rw [BoundedFormula.realize_all] at hf
    have hfx := hf x
    rw [realize_bigSupFO] at hfx
    obtain ⟨_, hmem, hEq⟩ := hfx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    exact ⟨i, by simpa [BoundedFormula.Realize, Fin.snoc_last, Fin.snoc_castSucc] using hEq⟩
  obtain ⟨f, hf⟩ := hbound
  have hM_fin : Finite M := Finite.of_surjective f fun x ↦ by
    obtain ⟨i, rfl⟩ := hf x
    exact ⟨i, rfl⟩
  exact False.elim (not_finite M)


end OmegaCategorical

/-! ### Fraïssé's existence theorem -/

section FraisseExistence

/-- An embedding from a finitely generated structure into a countable structure is uniquely
determined by its restriction to a finite generating set, hence the space of embeddings is
countable. -/
private theorem countable_embedding_of_fg {L : Language.{u, v}} {A : Type w} {B : Type w}
    [L.Structure A] [L.Structure B] [Structure.FG L A] [Countable B] :
    Countable (A ↪[L] B) := by
  classical
  obtain ⟨s, hs⟩ := ‹Structure.FG L A›
  let res : (A ↪[L] B) → (s → B) := fun f x ↦ f x.1
  refine Function.Embedding.countable ⟨res, fun f g h ↦ ?_⟩
  ext x
  have hx : x ∈ (⊤ : L.Substructure A) := mem_top x
  rw [← hs] at hx
  refine closure_induction (p := fun a ↦ f a = g a) hx ?_ ?_
  · intro y hy; exact congrFun h ⟨y, hy⟩
  · intro n fn xs ih
    change f (funMap fn xs) = g (funMap fn xs)
    rw [f.map_fun, g.map_fun]
    exact congrArg (funMap fn) (funext fun i ↦ ih i)

/-- Transport an embedding across equalities of bundled structures. -/
private def bundledCastEmb {L : Language.{u, v}} {A B A' B' : Bundled.{w} L.Structure}
    (hA : A' = A) (hB : B = B') (e : A ↪[L] B) : A' ↪[L] B' := by
  subst hA; subst hB; exact e

private theorem bundledCastEmb_heq {L : Language.{u, v}} {A B A' B' : Bundled.{w} L.Structure}
    (hA : A' = A) (hB : B = B') (e : A ↪[L] B) :
    HEq (bundledCastEmb hA hB e) e := by
  subst hA; subst hB; exact HEq.rfl

private theorem heq_comp_heq {L : Language.{u, v}}
    {A₁ A₂ B₁ B₂ C₁ C₂ : Bundled.{w} L.Structure}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
    {e₁ : A₁ ↪[L] B₁} {e₂ : A₂ ↪[L] B₂}
    {g₁ : B₁ ↪[L] C₁} {g₂ : B₂ ↪[L] C₂}
    (he : HEq e₁ e₂) (hg : HEq g₁ g₂) :
    HEq (g₁.comp e₁) (g₂.comp e₂) := by
  subst hA; subst hB; subst hC
  cases he; cases hg; exact HEq.rfl

private theorem heq_refl_emb {L : Language.{u, v}} {A B : Bundled.{w} L.Structure}
    (h : A = B) : HEq (Embedding.refl L A) (Embedding.refl L B) := by
  subst h; exact HEq.rfl

private theorem comp_heq_eq {L : Language.{u, v}} {C A₁ A₂ B : Bundled.{w} L.Structure}
    (hA : A₁ = A₂) {e₁ : A₁ ↪[L] B} {e₂ : A₂ ↪[L] B}
    {α₁ : C ↪[L] A₁} {α₂ : C ↪[L] A₂}
    (he : HEq e₁ e₂) (hα : HEq α₁ α₂) :
    e₁.comp α₁ = e₂.comp α₂ := by
  subst hA; cases he; cases hα; rfl

/-- A finite prefix of a chain of structures in `K` indexed by `Fin (k + 1)` together with all
prefix transition embeddings `i ≤ j ≤ k`. -/
private structure ChainPrefix {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) (k : ℕ)
    where
  obj : Fin (k + 1) → K
  emb : ∀ (i j : ℕ) (_hij : i ≤ j) (_hjk : j ≤ k),
    (obj ⟨i, by omega⟩).1 ↪[L] (obj ⟨j, by omega⟩).1

/-- Extend a `ChainPrefix` of length `k` by one object `Q ∈ K` and one step embedding
`e : (c.obj ⟨k, _⟩).1 ↪[L] Q`. -/
private def ChainPrefix.extend {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {k : ℕ}
    (c : ChainPrefix K k) (Q : Bundled.{w} L.Structure) (hQ : Q ∈ K)
    (e : (c.obj ⟨k, Nat.lt_succ_self k⟩).1 ↪[L] Q) :
    ChainPrefix K (k + 1) where
  obj i :=
    if hi : i.1 ≤ k then c.obj ⟨i.1, Nat.lt_succ_of_le hi⟩
    else ⟨Q, hQ⟩
  emb i j hij hj :=
    if hjk : j ≤ k then
      have hik : i ≤ k := Nat.le_trans hij hjk
      bundledCastEmb (by simp [hik]) (by simp [hjk]) (c.emb i j hij hjk)
    else if hik : i ≤ k then
      bundledCastEmb (by simp [hik]) (by simp [hjk]) (e.comp (c.emb i k hik le_rfl))
    else
      bundledCastEmb (by simp [hik]) (by simp [hjk]) (Embedding.refl L Q)

private theorem left_le_pair (a b : ℕ) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · exact (Nat.le_of_lt h).trans (Nat.le_trans (Nat.le_mul_self b) (Nat.le_add_right _ _))
  · exact (Nat.le_mul_self a).trans (by omega)

/-- Chosen joint-embedding step from `A ∈ K` and `B ∈ K`. -/
private structure JepChoice {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (A B : Bundled.{w} L.Structure) where
  Q : Bundled.{w} L.Structure
  hQ : Q ∈ K
  e₁ : A ↪[L] Q
  e₂ : B ↪[L] Q

private noncomputable def chooseJep {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    (jep : JointEmbedding K) (A : Bundled.{w} L.Structure) (hA : A ∈ K)
    (B : Bundled.{w} L.Structure) (hB : B ∈ K) : JepChoice K A B :=
  let h := jep A hA B hB
  let Q := Classical.choose h
  let hSpec := Classical.choose_spec h
  ⟨Q, hSpec.1, Classical.choice hSpec.2.1, Classical.choice hSpec.2.2⟩

/-- Chosen amalgamation witness for a span in `K`. -/
private structure AmalgChoice {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (A B C : Bundled.{w} L.Structure) (AB : A ↪[L] B) (AC : A ↪[L] C) where
  Q : Bundled.{w} L.Structure
  hQ : Q ∈ K
  e₁ : B ↪[L] Q
  e₂ : C ↪[L] Q
  comm : e₁.comp AB = e₂.comp AC

private noncomputable def chooseAmalg {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    (amalg : Amalgamation K) (A B C : Bundled.{w} L.Structure)
    (AB : A ↪[L] B) (AC : A ↪[L] C) (hA : A ∈ K) (hB : B ∈ K) (hC : C ∈ K) :
    AmalgChoice K A B C AB AC :=
  let h := amalg A B C AB AC hA hB hC
  let Q := Classical.choose h
  let h1 := Classical.choose_spec h
  let e₁ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let e₂ := Classical.choose h2
  let h3 := Classical.choose_spec h2
  ⟨Q, h3.1, e₁, e₂, h3.2⟩

/-- Transport a homomorphism-embedding task across a definitional equality of bundled targets. -/
private theorem bundled_heq_comp {L : Language.{u, v}}
    {A B B' C : Bundled.{w} L.Structure} (hB : B = B')
    {α : A ↪[L] B} {e : B ↪[L] C} {α' : A ↪[L] B'} {e' : B' ↪[L] C}
    (hα : HEq α α') (he : HEq e e') :
    e.comp α = e'.comp α' := by
  subst hB; cases hα; cases he; rfl

/-- **Fraïssé's Existence Theorem**: Every Fraïssé class `K` over a language with countably many
function symbols has a countable Fraïssé limit `M` (`IsFraisseLimit K M`). -/
theorem exists_isFraisseLimit {L : Language.{u, v}} [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{w} L.Structure)) [hK : IsFraisse K] :
    ∃ (M : Bundled.{w} L.Structure), ∃ (_ : Countable M), IsFraisseLimit K M := by
  classical
  have hn : K.Nonempty := hK.is_nonempty
  have hc : (Quotient.mk' '' K).Countable := hK.is_essentially_countable
  have fg : ∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M := hK.FG
  have hp : Hereditary K := hK.hereditary
  have jep : JointEmbedding K := hK.jointEmbedding
  have amalg : Amalgamation K := hK.amalgamation
  -- Enumerate isomorphism classes in `K` by representatives `rep : ℕ → Bundled.{w} L.Structure`.
  obtain ⟨F, hF⟩ := hc.exists_eq_range (hn.image _)
  simp only [Set.ext_iff, Quotient.forall, Set.mem_image, Set.mem_range] at hF
  simp_rw [Quotient.eq_mk_iff_out] at hF
  let rep : ℕ → Bundled.{w} L.Structure := fun n ↦ (F n).out
  have hrepK : ∀ n : ℕ, rep n ∈ K := by
    intro n
    obtain ⟨P, hP1, hP2⟩ := (hF (F n).out).2 ⟨n, Setoid.refl _⟩
    replace hP2 := Setoid.trans (Setoid.symm (Quotient.mk_out P)) hP2
    exact (hp.is_equiv_invariant_of_fg fg _ _ hP2).1 hP1
  have hrep_cov : ∀ N ∈ K, ∃ n : ℕ, Nonempty (N ≃[L] rep n) := by
    intro N hNK
    have hq : Quotient.out (Quotient.mk' N) ≈ N := Quotient.eq_mk_iff_out.mp rfl
    obtain ⟨n, ⟨e⟩⟩ := (hF N).1 ⟨N, hNK, hq⟩
    exact ⟨n, ⟨e.symm⟩⟩
  -- For any `A ∈ K`, enumerate amalgamation tasks `(i, j, α : rep i ↪ A, β : rep i ↪ rep j)`.
  let Task (A : Bundled.{w} L.Structure) :=
    Σ (i j : ℕ), (rep i ↪[L] A) × (rep i ↪[L] rep j)
  have hTaskCount : ∀ A : Bundled.{w} L.Structure, A ∈ K → Countable (Task A) := by
    intro A hAK
    have hA_cg : Structure.CG L A := (fg A hAK).cg
    have : Countable A := Structure.cg_iff_countable.1 hA_cg
    have : ∀ i j, Countable ((rep i ↪[L] A) × (rep i ↪[L] rep j)) := fun i j ↦ by
      have : Structure.FG L (rep i) := fg _ (hrepK i)
      have : Countable (rep j) := Structure.cg_iff_countable.1 (fg _ (hrepK j)).cg
      have : Countable (rep i ↪[L] A) := countable_embedding_of_fg
      have : Countable (rep i ↪[L] rep j) := countable_embedding_of_fg
      exact inferInstance
    exact inferInstance
  let enumTask (A : Bundled.{w} L.Structure) (hAK : A ∈ K) : ℕ → Option (Task A) :=
    have : Countable (Task A) := hTaskCount A hAK
    Classical.choose (exists_surjective_nat (Option (Task A)))
  have hEnumSurj : ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (t : Task A),
      ∃ r : ℕ, enumTask A hAK r = some t := by
    intro A hAK t
    have : Countable (Task A) := hTaskCount A hAK
    exact Classical.choose_spec (exists_surjective_nat (Option (Task A))) (some t)
  -- Simple chain prefix returning only the next object and step embedding; step properties are
  -- proved afterwards by unfolding `nextStep` at `k`.
  let nextStep (k : ℕ) (c : ChainPrefix K k) :
      Σ' (Q : Bundled.{w} L.Structure) (_ : Q ∈ K),
        ((c.obj ⟨k, Nat.lt_succ_self k⟩).1 ↪[L] Q) :=
    if heven : k % 2 = 0 then
      let s := k / 2
      let w := chooseJep jep (c.obj ⟨k, Nat.lt_succ_self k⟩).1
        (c.obj ⟨k, Nat.lt_succ_self k⟩).2 (rep s) (hrepK s)
      ⟨w.Q, w.hQ, w.e₁⟩
    else
      let tr := Nat.unpair (k / 2)
      if htk : tr.1 ≤ k then
        match enumTask (c.obj ⟨tr.1, Nat.lt_succ_of_le htk⟩).1
            (c.obj ⟨tr.1, Nat.lt_succ_of_le htk⟩).2 tr.2 with
        | none =>
          ⟨(c.obj ⟨k, Nat.lt_succ_self k⟩).1,
            (c.obj ⟨k, Nat.lt_succ_self k⟩).2, Embedding.refl L _⟩
        | some ⟨i₀, j₀, α₀, β₀⟩ =>
          let αk : rep i₀ ↪[L] (c.obj ⟨k, Nat.lt_succ_self k⟩).1 :=
            (c.emb tr.1 k htk le_rfl).comp α₀
          let w := chooseAmalg amalg (rep i₀) (c.obj ⟨k, Nat.lt_succ_self k⟩).1 (rep j₀)
            αk β₀ (hrepK i₀) (c.obj ⟨k, Nat.lt_succ_self k⟩).2 (hrepK j₀)
          ⟨w.Q, w.hQ, w.e₁⟩
      else
        ⟨(c.obj ⟨k, Nat.lt_succ_self k⟩).1,
          (c.obj ⟨k, Nat.lt_succ_self k⟩).2, Embedding.refl L _⟩
  let chain : ∀ k : ℕ, ChainPrefix K k :=
    Nat.rec ⟨fun _ ↦ ⟨rep 0, hrepK 0⟩, fun _ _ _ _ ↦ Embedding.refl L _⟩
      fun k c ↦ let nxt := nextStep k c; c.extend nxt.1 nxt.2.1 nxt.2.2
  have hchain_obj : ∀ {m k : ℕ} (hm : m ≤ k),
      ((chain k).obj ⟨m, Nat.lt_succ_of_le hm⟩).1 =
        ((chain m).obj ⟨m, Nat.lt_succ_self m⟩).1 := by
    intro m k hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => rfl
    | succ d ih =>
      have hi : m ≤ m + d := Nat.le_add_right m d
      change (((chain (m + d)).extend (nextStep (m + d) (chain (m + d))).1
        (nextStep (m + d) (chain (m + d))).2.1
        (nextStep (m + d) (chain (m + d))).2.2).obj ⟨m, by omega⟩).1 = _
      simp only [ChainPrefix.extend, hi, ↓reduceDIte]
      exact ih hi
  let G : ℕ → K := fun k ↦ (chain k).obj ⟨k, Nat.lt_succ_self k⟩
  have hG_succ : ∀ k : ℕ, (G (k + 1)).1 = (nextStep k (chain k)).1 := by
    intro k
    let nxt := nextStep k (chain k)
    change (((chain k).extend nxt.1 nxt.2.1 nxt.2.2).obj ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1 =
      nxt.1
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp only [ChainPrefix.extend, hnot, ↓reduceDIte]
  let step : ∀ k : ℕ, (G k).1 ↪[L] (G (k + 1)).1 :=
    fun k ↦ bundledCastEmb rfl (hG_succ k).symm (nextStep k (chain k)).2.2
  let f : ∀ i j, i ≤ j → (G i).1 ↪[L] (G j).1 := DirectedSystem.natLERec step
  have hchain_emb_eq_f : ∀ (k i j : ℕ) (hij : i ≤ j) (hjk : j ≤ k),
      HEq ((chain k).emb i j hij hjk) (f i j hij) := by
    intro k
    induction k with
    | zero =>
      intro i j hij hjk
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      have hf0 : f 0 0 le_rfl = Embedding.refl L (G 0).1 := by
        ext x; exact DirectedSystem.map_self (f := fun a b h ↦ f a b h) x
      rw [hf0]; exact HEq.rfl
    | succ k ih =>
      intro i j hij hjk
      change HEq (((chain k).extend _ _ _).emb i j hij hjk) (f i j hij)
      dsimp only [ChainPrefix.extend]
      by_cases hjk' : j ≤ k
      · simp only [hjk', ↓reduceDIte]
        exact (bundledCastEmb_heq _ _ _).trans (ih i j hij hjk')
      · by_cases hik' : i ≤ k
        · simp only [hjk', hik', ↓reduceDIte]
          have hjEq : j = k + 1 := by omega
          subst hjEq
          have hf_succ : f i (k + 1) hij = (step k).comp (f i k hik') := by
            ext x
            change (DirectedSystem.natLERec step i (k + 1) hij : (G i).1 → (G (k + 1)).1) x = _
            rw [DirectedSystem.coe_natLERec]
            dsimp only
            rw [Nat.leRecOn_succ hik']
            simp [f, DirectedSystem.coe_natLERec]
          rw [hf_succ]
          refine (bundledCastEmb_heq _ _ _).trans ?_
          exact heq_comp_heq (hchain_obj hik') rfl (hG_succ k).symm
            (ih i k hik' le_rfl) (bundledCastEmb_heq _ _ _).symm
        · simp only [hjk', hik', ↓reduceDIte]
          have hiEq : i = k + 1 := by omega
          have hjEq : j = k + 1 := by omega
          subst hiEq; subst hjEq
          have hf_refl : f (k + 1) (k + 1) le_rfl = Embedding.refl L (G (k + 1)).1 := by
            ext x; exact DirectedSystem.map_self (f := fun a b h ↦ f a b h) x
          rw [hf_refl]
          exact (bundledCastEmb_heq _ _ _).trans (heq_refl_emb (hG_succ k).symm)
  -- Even steps give embeddings `rep s ↪ G (2 * s + 1)`.
  have hEvenStep : ∀ s : ℕ, Nonempty (rep s ↪[L] (G (2 * s + 1)).1) := by
    intro s
    let k := 2 * s
    have heven : k % 2 = 0 := by omega
    let s' := k / 2
    have hs' : s' = s := by omega
    let w := chooseJep jep ((chain k).obj ⟨k, Nat.lt_succ_self k⟩).1
      ((chain k).obj ⟨k, Nat.lt_succ_self k⟩).2 (rep s') (hrepK s')
    have hQeq : (G (k + 1)).1 = w.Q := by
      rw [hG_succ k]
      dsimp only [nextStep]
      rw [dite_eq_left_of_eq_true (eq_true heven)]
    exact ⟨bundledCastEmb (by rw [hs']) hQeq.symm w.e₂⟩
  -- Odd steps resolve amalgamation tasks at `k = 2 * Nat.pair t r + 1`.
  have hOddStep : ∀ (t r : ℕ) (i j : ℕ)
      (α : rep i ↪[L] (G t).1) (β : rep i ↪[L] rep j),
      enumTask (G t).1 (G t).2 r = some ⟨i, j, α, β⟩ →
      ∃ e₂ : rep j ↪[L] (G ((2 * Nat.pair t r + 1) + 1)).1,
        (step (2 * Nat.pair t r + 1)).comp ((f t (2 * Nat.pair t r + 1)
          ((left_le_pair t r).trans (by omega))).comp α) = e₂.comp β := by
    intro t r i j α β hr
    let k := 2 * Nat.pair t r + 1
    have hodd : ¬ (k % 2 = 0) := by omega
    have hunpair : Nat.unpair (k / 2) = (t, r) := by
      rw [show k / 2 = Nat.pair t r by omega]
      exact Nat.unpair_pair t r
    have htk : t ≤ k := (left_le_pair t r).trans (by omega)
    have hobj_t : (chain k).obj ⟨t, Nat.lt_succ_of_le htk⟩ = G t := Subtype.ext (hchain_obj htk)
    let tr₀ := Nat.unpair (k / 2)
    have htr₀_1 : tr₀.1 = t := congrArg Prod.fst hunpair
    have htr₀_2 : tr₀.2 = r := congrArg Prod.snd hunpair
    have htk₀ : tr₀.1 ≤ k := by rw [htr₀_1]; exact htk
    have hobj_tr : (chain k).obj ⟨tr₀.1, Nat.lt_succ_of_le htk₀⟩ = G t := by
      have aux : ∀ (t' : ℕ) (ht' : t' ≤ k), t' = t →
          (chain k).obj ⟨t', Nat.lt_succ_of_le ht'⟩ = G t := by
        intro t' ht' hteq; subst hteq; exact hobj_t
      exact aux tr₀.1 htk₀ htr₀_1
    let α₀ : rep i ↪[L] ((chain k).obj ⟨tr₀.1, Nat.lt_succ_of_le htk₀⟩).1 :=
      bundledCastEmb rfl (congrArg Subtype.val hobj_tr).symm α
    have hmatch : enumTask ((chain k).obj ⟨tr₀.1, Nat.lt_succ_of_le htk₀⟩).1
        ((chain k).obj ⟨tr₀.1, Nat.lt_succ_of_le htk₀⟩).2 tr₀.2 = some ⟨i, j, α₀, β⟩ := by
      have aux : ∀ (r' : ℕ) (hr' : r' = r) (A : K) (hA : A = G t)
          (α' : rep i ↪[L] A.1) (hα' : HEq α' α),
          enumTask A.1 A.2 r' = some ⟨i, j, α', β⟩ := by
        intro r' hr' A hA α' hα'
        subst hr'; subst hA; cases hα'; exact hr
      refine aux tr₀.2 htr₀_2 _ hobj_tr α₀ ?_
      exact bundledCastEmb_heq rfl (congrArg Subtype.val hobj_tr).symm α
    let αk : rep i ↪[L] (G k).1 := ((chain k).emb tr₀.1 k htk₀ le_rfl).comp α₀
    let w := chooseAmalg amalg (rep i) (G k).1 (rep j) αk β (hrepK i) (G k).2 (hrepK j)
    have hnxt_eq : nextStep k (chain k) = ⟨w.Q, w.hQ, w.e₁⟩ := by
      dsimp only [nextStep]
      rw [dite_eq_right_of_eq_false (eq_false hodd)]
      rw [dite_eq_left_of_eq_true (eq_true htk₀)]
      have hmatch' : enumTask ((chain k).obj ⟨(Nat.unpair (k / 2)).1,
            Nat.lt_succ_of_le htk₀⟩).1
          ((chain k).obj ⟨(Nat.unpair (k / 2)).1, Nat.lt_succ_of_le htk₀⟩).2
          (Nat.unpair (k / 2)).2 = some ⟨i, j, α₀, β⟩ := hmatch
      rw [hmatch']
    have hQeq : (G (k + 1)).1 = w.Q := (hG_succ k).trans (congrArg PSigma.fst hnxt_eq)
    have hnxt2 : HEq (nextStep k (chain k)).2.2 w.e₁ := by rw [hnxt_eq]
    have h1 : HEq (step k) w.e₁ := (bundledCastEmb_heq _ _ _).trans hnxt2
    have h2 : HEq α₀ α := bundledCastEmb_heq rfl (congrArg Subtype.val hobj_tr).symm α
    have hemb_heq : HEq ((chain k).emb tr₀.1 k htk₀ le_rfl) (f t k htk) := by
      have aux : ∀ (t' : ℕ) (ht' : t' ≤ k) (hteq : t' = t),
          HEq ((chain k).emb t' k ht' le_rfl) (f t k htk) := by
        intro t' ht' hteq; subst hteq; exact hchain_emb_eq_f k _ k _ le_rfl
      exact aux tr₀.1 htk₀ htr₀_1
    have hαk : αk = (f t k htk).comp α :=
      bundled_heq_comp (congrArg Subtype.val hobj_tr) h2 hemb_heq
    refine ⟨bundledCastEmb rfl hQeq.symm w.e₂, ?_⟩
    have hL : (step k).comp ((f t k htk).comp α) =
        (bundledCastEmb rfl hQeq.symm w.e₁).comp αk := by
      have hcast_eq : step k = bundledCastEmb rfl hQeq.symm w.e₁ :=
        eq_of_heq (h1.trans (bundledCastEmb_heq _ _ _).symm)
      rw [hcast_eq]
      congr 1
      exact hαk.symm
    have hR : (bundledCastEmb rfl hQeq.symm w.e₁).comp αk =
        (bundledCastEmb rfl hQeq.symm w.e₂).comp β := by
      have comp_cast : ∀ {Q₁ Q₂ : Bundled.{w} L.Structure} (h : Q₁ = Q₂)
          (e₁ : (G k).1 ↪[L] Q₁) (e₂ : rep j ↪[L] Q₁),
          e₁.comp αk = e₂.comp β →
          (bundledCastEmb rfl h e₁).comp αk = (bundledCastEmb rfl h e₂).comp β := by
        intro Q₁ Q₂ h e₁ e₂ hcomm; subst h; exact hcomm
      exact comp_cast hQeq.symm w.e₁ w.e₂ w.comm
    exact hL.trans hR
  -- Build the direct limit `M` and establish countability, `age M = K`, and ultrahomogeneity.
  let M : Bundled.{w} L.Structure :=
    Bundled.of (@DirectLimit L _ _ (fun k ↦ (G k).1) _ f _ _)
  have hM_cg : Structure.CG L M := DirectLimit.cg _ fun n ↦ (fg _ (G n).2).cg
  have hM_cnt : Countable M := Structure.cg_iff_countable.1 hM_cg
  have hM_age : L.age M = K := by
    refine (age_directLimit (fun k ↦ (G k).1) f).trans ?_
    refine Set.Subset.antisymm (Set.iUnion_subset fun n N hN ↦ hp (G n).1 (G n).2 hN) ?_
    intro N hNK
    obtain ⟨s, ⟨eN⟩⟩ := hrep_cov N hNK
    obtain ⟨eRep⟩ := hEvenStep s
    exact Set.mem_iUnion_of_mem (2 * s + 1) ⟨fg N hNK, ⟨eRep.comp eN.toEmbedding⟩⟩
  have hM_ultra : L.IsUltrahomogeneous M := by
    rw [isUltrahomogeneous_iff_IsExtensionPair hM_cg,
      isExtensionPair_iff_exists_embedding_closure_singleton_sup]
    intro S hS g m
    let S' : L.Substructure M := closure L {m} ⊔ S
    have hS'_fg : S'.FG := (fg_closure_singleton m).sup hS
    have hRange_fg : g.toHom.range.FG := ((fg_iff_structure_fg S).1 hS).range g.toHom
    -- Lift both `S'` and `g.toHom.range` into a common finite stage `(G t).1`.
    obtain ⟨t₁, T₁, hT₁⟩ := DirectLimit.exists_fg_substructure_in_Sigma S' hS'_fg
    obtain ⟨t₂, T₂, hT₂⟩ := DirectLimit.exists_fg_substructure_in_Sigma g.toHom.range hRange_fg
    let t : ℕ := max t₁ t₂
    have ht₁ : t₁ ≤ t := le_max_left t₁ t₂
    have ht₂ : t₂ ≤ t := le_max_right t₁ t₂
    let of_t : (G t).1 ↪[L] M := DirectLimit.of L ℕ (fun n ↦ (G n).1) f t
    have hS'_le : S' ≤ of_t.toHom.range := by
      rw [← hT₁]
      rintro x ⟨y, _, rfl⟩
      exact ⟨f t₁ t ht₁ y, DirectLimit.of_f⟩
    have hRange_le : g.toHom.range ≤ of_t.toHom.range := by
      rw [← hT₂]
      rintro x ⟨y, _, rfl⟩
      exact ⟨f t₂ t ht₂ y, DirectLimit.of_f⟩
    -- Factor `g : S ↪ M` through `of_t : (G t).1 ↪ M`.
    let g_t : S ↪[L] (G t).1 :=
      of_t.equivRange.symm.toEmbedding.comp
        ((Substructure.inclusion hRange_le).comp g.equivRange.toEmbedding)
    have hof_gt : ∀ x : S, of_t (g_t x) = g x := by
      intro x
      change of_t (of_t.equivRange.symm ⟨g x, hRange_le ⟨x, rfl⟩⟩) = g x
      have h := congrArg Subtype.val
        (of_t.equivRange.apply_symm_apply ⟨g x, hRange_le ⟨x, rfl⟩⟩)
      exact h
    -- `S` and `S'` lie in `L.age M = K`, so pick representatives `rep i ≃ S` and `rep j ≃ S'`.
    have hSK : Bundled.mk S ∈ K := by
      rw [← hM_age]; exact ⟨(fg_iff_structure_fg S).1 hS, ⟨S.subtype⟩⟩
    have hS'K : Bundled.mk S' ∈ K := by
      rw [← hM_age]; exact ⟨(fg_iff_structure_fg S').1 hS'_fg, ⟨S'.subtype⟩⟩
    obtain ⟨i, ⟨eS⟩⟩ := hrep_cov (Bundled.mk S) hSK
    obtain ⟨j, ⟨eS'⟩⟩ := hrep_cov (Bundled.mk S') hS'K
    let α : rep i ↪[L] (G t).1 := g_t.comp eS.symm.toEmbedding
    let β : rep i ↪[L] rep j :=
      eS'.toEmbedding.comp ((Substructure.inclusion le_sup_right).comp eS.symm.toEmbedding)
    obtain ⟨r, hr⟩ := hEnumSurj (G t).1 (G t).2 ⟨i, j, α, β⟩
    obtain ⟨e₂', hcomm'⟩ := hOddStep t r i j α β hr
    let k : ℕ := 2 * Nat.pair t r + 1
    have htk : t ≤ k := (left_le_pair t r).trans (by omega)
    let of_k1 : (G (k + 1)).1 ↪[L] M := DirectLimit.of L ℕ (fun n ↦ (G n).1) f (k + 1)
    refine ⟨of_k1.comp (e₂'.comp eS'.toEmbedding), ?_⟩
    ext x
    have hstep_f : step k (f t k htk (g_t x)) =
        f t (k + 1) (htk.trans (Nat.le_succ k)) (g_t x) := by
      change (step k) ((DirectedSystem.natLERec step t k htk : (G t).1 → (G k).1) (g_t x)) =
        (DirectedSystem.natLERec step t (k + 1) (htk.trans (Nat.le_succ k)) :
          (G t).1 → (G (k + 1)).1) (g_t x)
      rw [DirectedSystem.coe_natLERec, DirectedSystem.coe_natLERec]
      exact (Nat.leRecOn_succ (motive := fun n ↦ (G n).1)
        (next := fun {k} g ↦ step k g) htk (g_t x)).symm
    have hpt := congrArg (fun h : rep i ↪[L] (G (k + 1)).1 ↦ h (eS x)) hcomm'
    have heS_eq : eS.symm.toEmbedding (eS x) = x := eS.symm_apply_apply x
    simp only [Embedding.comp_apply, α, β, heS_eq] at hpt
    simp only [Embedding.comp_apply]
    rw [← hpt, hstep_f]
    exact ((DirectLimit.of_f (L := L) (ι := ℕ) (G := fun n ↦ (G n).1) (f := f)
      (i := t) (j := k + 1) (hij := htk.trans (Nat.le_succ k)) (x := g_t x)).trans
      (hof_gt x)).symm
  exact ⟨M, hM_cnt, ⟨hM_ultra, hM_age⟩⟩

end FraisseExistence

/-! ### Ryll-Nardzewski (`HasFiniteDefinableRelations → IsOmegaCategorical`) -/

section RyllNardzewski

/-- Universally close a formula `φ : L.Formula (Fin k)` into an `L.Sentence`. -/
private noncomputable def closeAll {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin k)) :
    L.Sentence :=
  Formula.iAlls (Fin k) (Formula.relabel Sum.inr φ)

private theorem realize_closeAll {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.Formula (Fin k)) :
    M ⊨ closeAll φ ↔ ∀ a : Fin k → M, φ.Realize a := by
  simp only [Sentence.Realize, closeAll, Formula.realize_iAlls, Formula.realize_relabel]
  refine forall_congr' fun a ↦ ?_
  have hcomp : Sum.elim (default : Empty → M) a ∘ Sum.inr = a := by ext i; rfl
  rw [hcomp]

/-- Existentially quantify the last coordinate of `φ : L.Formula (Fin (k + 1))` to obtain a formula
in `k` free variables. -/
private noncomputable def existsLast {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin (k + 1))) :
    L.Formula (Fin k) :=
  Formula.iExs Unit (Formula.relabel (Fin.lastCases (Sum.inr ()) Sum.inl) φ)

private theorem realize_existsLast {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.Formula (Fin (k + 1))) (a : Fin k → M) :
    (existsLast φ).Realize a ↔ ∃ c : M, φ.Realize (Fin.snoc a c) := by
  simp only [existsLast, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (), ?_⟩
    convert hf using 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  · rintro ⟨c, hc⟩
    refine ⟨fun _ ↦ c, ?_⟩
    convert hc using 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- **Ryll-Nardzewski Theorem** (sufficient direction): every countable `L`-structure with finitely
many first-order definable `k`-ary relations for every `k` is `ω`-categorical. -/
theorem isOmegaCategorical_of_hasFiniteDefinableRelations {L : Language.{u, v}}
    (D : Type w) [L.Structure D] [Countable D]
    (hfin : HasFiniteDefinableRelations L D) :
    IsOmegaCategorical L D := by
  classical
  refine ⟨inferInstance, ?_, hfin⟩
  intro M N hMcard hNcard
  -- Extract countability of `M` and `N` from `#M = ℵ₀`, `#N = ℵ₀`.
  have : Countable M := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hMcard)
  have : Countable N := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hNcard)
  -- Both `M` and `N` are elementarily equivalent to `D`, hence to each other.
  have hMD : ∀ σ : L.Sentence, M ⊨ σ ↔ D ⊨ σ :=
    fun σ ↦ realize_iff_of_model_completeTheory D M σ
  have hND : ∀ σ : L.Sentence, N ⊨ σ ↔ D ⊨ σ :=
    fun σ ↦ realize_iff_of_model_completeTheory D N σ
  have hMN : ∀ σ : L.Sentence, M ⊨ σ ↔ N ⊨ σ :=
    fun σ ↦ (hMD σ).trans (hND σ).symm
  -- Two `k`-tuples in `M` and `N` have the same complete first-order `k`-type.
  let SameType : ∀ {k : ℕ}, (Fin k → M) → (Fin k → N) → Prop :=
    fun {k} a b ↦ ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b
  have hSame0 : SameType (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
    intro φ
    have h1 : M ⊨ closeAll φ ↔ φ.Realize (Fin.elim0 : Fin 0 → M) := by
      rw [realize_closeAll]
      exact ⟨fun h ↦ h Fin.elim0, fun h a ↦ by rwa [Subsingleton.elim a Fin.elim0]⟩
    have h2 : N ⊨ closeAll φ ↔ φ.Realize (Fin.elim0 : Fin 0 → N) := by
      rw [realize_closeAll]
      exact ⟨fun h ↦ h Fin.elim0, fun h a ↦ by rwa [Subsingleton.elim a Fin.elim0]⟩
    exact h1.symm.trans ((hMN (closeAll φ)).trans h2)
  -- For every `k`, choose one representative formula per definable `k`-ary set in `D`.
  let DefSet (k : ℕ) := {S : Set (Fin k → D) // ∃ φ : L.Formula (Fin k), S = {a | φ.Realize a}}
  have : ∀ k, Finite (DefSet k) := fun k ↦ Set.finite_coe_iff.mpr (hfin k)
  let repF (k : ℕ) (S : DefSet k) : L.Formula (Fin k) := Classical.choose S.2
  have hrepF_eq : ∀ {k : ℕ} (S : DefSet k) (x : Fin k → D),
      (repF k S).Realize x ↔ x ∈ S.1 := by
    intro k S x
    have h := Classical.choose_spec S.2
    rw [h]; rfl
  -- Every formula `φ : L.Formula (Fin k)` is equivalent in `M` and `N` to its representative.
  have hrep_equiv : ∀ {k : ℕ} (φ : L.Formula (Fin k)),
      ∃ S : DefSet k,
        (∀ x : Fin k → M, φ.Realize x ↔ (repF k S).Realize x) ∧
        (∀ y : Fin k → N, φ.Realize y ↔ (repF k S).Realize y) := by
    intro k φ
    let S : DefSet k := ⟨{x : Fin k → D | φ.Realize x}, ⟨φ, rfl⟩⟩
    have hD : D ⊨ closeAll (φ.iff (repF k S)) := by
      rw [realize_closeAll]
      intro x
      simp only [Formula.iff, BoundedFormula.realize_iff, Formula.Realize]
      exact (hrepF_eq S x).symm
    have hM' := (hMD _).mpr hD
    have hN' := (hND _).mpr hD
    rw [realize_closeAll] at hM' hN'
    refine ⟨S, fun x ↦ ?_, fun y ↦ ?_⟩
    · simpa [Formula.iff, BoundedFormula.realize_iff, Formula.Realize] using hM' x
    · simpa [Formula.iff, BoundedFormula.realize_iff, Formula.Realize] using hN' y
  -- Back-and-forth extension lemmas.
  have hForth : ∀ {k : ℕ} (a : Fin k → M) (b : Fin k → N), SameType a b →
      ∀ c : M, ∃ d : N, SameType (Fin.snoc a c) (Fin.snoc b d) := by
    intro k a b hab c
    let θ : L.Formula (Fin (k + 1)) :=
      Formula.iInf fun S : DefSet (k + 1) ↦
        if (repF (k + 1) S).Realize (Fin.snoc a c) then repF (k + 1) S else (repF (k + 1) S).not
    have hθ_M : (existsLast θ).Realize a := by
      rw [realize_existsLast]
      refine ⟨c, ?_⟩
      rw [Formula.realize_iInf]
      intro S
      split_ifs with hS
      · exact hS
      · simpa [Formula.Realize] using hS
    have hθ_N : (existsLast θ).Realize b := (hab (existsLast θ)).mp hθ_M
    rw [realize_existsLast] at hθ_N
    obtain ⟨d, hd⟩ := hθ_N
    refine ⟨d, fun φ ↦ ?_⟩
    obtain ⟨S, hSM, hSN⟩ := hrep_equiv φ
    rw [hSM, hSN]
    rw [Formula.realize_iInf] at hd
    have hS := hd S
    split_ifs at hS with hpos
    · exact ⟨fun _ ↦ hS, fun _ ↦ hpos⟩
    · have hS' : ¬ (repF (k + 1) S).Realize (Fin.snoc b d) := by
        simpa [Formula.Realize] using hS
      exact ⟨fun h ↦ absurd h hpos, fun h ↦ absurd h hS'⟩
  have hBack : ∀ {k : ℕ} (a : Fin k → M) (b : Fin k → N), SameType a b →
      ∀ d : N, ∃ c : M, SameType (Fin.snoc a c) (Fin.snoc b d) := by
    intro k a b hab d
    let θ : L.Formula (Fin (k + 1)) :=
      Formula.iInf fun S : DefSet (k + 1) ↦
        if (repF (k + 1) S).Realize (Fin.snoc b d) then repF (k + 1) S else (repF (k + 1) S).not
    have hθ_N : (existsLast θ).Realize b := by
      rw [realize_existsLast]
      refine ⟨d, ?_⟩
      rw [Formula.realize_iInf]
      intro S
      split_ifs with hS
      · exact hS
      · simpa [Formula.Realize] using hS
    have hθ_M : (existsLast θ).Realize a := (hab (existsLast θ)).mpr hθ_N
    rw [realize_existsLast] at hθ_M
    obtain ⟨c, hc⟩ := hθ_M
    refine ⟨c, fun φ ↦ ?_⟩
    obtain ⟨S, hSM, hSN⟩ := hrep_equiv φ
    rw [hSM, hSN]
    rw [Formula.realize_iInf] at hc
    have hS := hc S
    split_ifs at hS with hpos
    · exact ⟨fun _ ↦ hpos, fun _ ↦ hS⟩
    · have hS' : ¬ (repF (k + 1) S).Realize (Fin.snoc a c) := by
        simpa [Formula.Realize] using hS
      exact ⟨fun h ↦ absurd h hS', fun h ↦ absurd h hpos⟩
  -- Enumerate `M` and `N` and run the back-and-forth construction.
  obtain ⟨enumM, hEnumM⟩ := exists_surjective_nat M
  obtain ⟨enumN, hEnumN⟩ := exists_surjective_nat N
  let State (n : ℕ) :=
    { p : (Fin n → M) × (Fin n → N) // SameType p.1 p.2 }
  let nextState : ∀ n : ℕ, State n → State (n + 1) := fun n st ↦
    if n % 2 = 0 then
      let c := enumM (n / 2)
      let h := hForth st.1.1 st.1.2 st.2 c
      ⟨(Fin.snoc st.1.1 c, Fin.snoc st.1.2 (Classical.choose h)), Classical.choose_spec h⟩
    else
      let d := enumN (n / 2)
      let h := hBack st.1.1 st.1.2 st.2 d
      ⟨(Fin.snoc st.1.1 (Classical.choose h), Fin.snoc st.1.2 d), Classical.choose_spec h⟩
  let seq : ∀ n : ℕ, State n :=
    Nat.rec ⟨(Fin.elim0, Fin.elim0), hSame0⟩ nextState
  -- Extract sequences `aSeq : ℕ → M` and `bSeq : ℕ → N` agreeing with all prefixes `seq n`.
  have hprefix : ∀ {m n : ℕ} (i : Fin m) (hmn : m ≤ n),
      (seq n).1.1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (seq m).1.1 i ∧
      (seq n).1.2 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (seq m).1.2 i := by
    intro m n i hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hle : m ≤ m + d := Nat.le_add_right m d
      have hstep : ∀ (k : ℕ) (st : State k) (j : Fin k),
          (nextState k st).1.1 j.castSucc = st.1.1 j ∧
          (nextState k st).1.2 j.castSucc = st.1.2 j := by
        intro k st j
        by_cases hk : k % 2 = 0 <;> simp only [nextState, hk, ↓reduceIte] <;>
          exact ⟨Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _⟩
      have h1 := hstep (m + d) (seq (m + d)) ⟨i.1, lt_of_lt_of_le i.2 hle⟩
      exact ⟨h1.1.trans (ih hle).1, h1.2.trans (ih hle).2⟩
  let aSeq : ℕ → M := fun n ↦ (seq (n + 1)).1.1 (Fin.last n)
  let bSeq : ℕ → N := fun n ↦ (seq (n + 1)).1.2 (Fin.last n)
  have haSeq_eq : ∀ {n : ℕ} (i : Fin n), (seq n).1.1 i = aSeq i.1 := by
    intro n i; exact (hprefix (m := i.1 + 1) (n := n) (Fin.last i.1) i.2).1
  have hbSeq_eq : ∀ {n : ℕ} (i : Fin n), (seq n).1.2 i = bSeq i.1 := by
    intro n i; exact (hprefix (m := i.1 + 1) (n := n) (Fin.last i.1) i.2).2
  have haSeq_surj : Function.Surjective aSeq := by
    intro x
    obtain ⟨m, rfl⟩ := hEnumM x
    refine ⟨2 * m, ?_⟩
    have hev : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    change (nextState (2 * m) (seq (2 * m))).1.1 (Fin.last (2 * m)) = enumM m
    simp only [nextState, hev, hdiv, ↓reduceIte, Fin.snoc_last]
  have hbSeq_surj : Function.Surjective bSeq := by
    intro y
    obtain ⟨m, rfl⟩ := hEnumN y
    refine ⟨2 * m + 1, ?_⟩
    have hodd : ¬ ((2 * m + 1) % 2 = 0) := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    change (nextState (2 * m + 1) (seq (2 * m + 1))).1.2 (Fin.last (2 * m + 1)) = enumN m
    simp only [nextState, hodd, hdiv, ↓reduceIte, Fin.snoc_last]
  have heq_iff : ∀ i j : ℕ, aSeq i = aSeq j ↔ bSeq i = bSeq j := by
    intro i j
    let n := max i j + 1
    let i' : Fin n := ⟨i, by omega⟩
    let j' : Fin n := ⟨j, by omega⟩
    rw [← haSeq_eq i', ← haSeq_eq j', ← hbSeq_eq i', ← hbSeq_eq j']
    exact (seq n).2 (Term.equal (Term.var i') (Term.var j'))
  -- Build the bijection `M ≃ N` from `aSeq` and `bSeq`.
  let toFun : M → N := fun x ↦ bSeq (Classical.choose (haSeq_surj x))
  let invFun : N → M := fun y ↦ aSeq (Classical.choose (hbSeq_surj y))
  have htoFun_aSeq : ∀ i : ℕ, toFun (aSeq i) = bSeq i := fun i ↦
    (heq_iff _ i).mp (Classical.choose_spec (haSeq_surj (aSeq i)))
  have hinvFun_bSeq : ∀ i : ℕ, invFun (bSeq i) = aSeq i := fun i ↦
    (heq_iff _ i).mpr (Classical.choose_spec (hbSeq_surj (bSeq i)))
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      obtain ⟨i, rfl⟩ := haSeq_surj x
      rw [htoFun_aSeq, hinvFun_bSeq]
    right_inv := fun y ↦ by
      obtain ⟨i, rfl⟩ := hbSeq_surj y
      rw [hinvFun_bSeq, htoFun_aSeq]
    map_fun' := by
      intro k fn x
      let idx : Fin k → ℕ := fun i ↦ Classical.choose (haSeq_surj (x i))
      have hidx : ∀ i, aSeq (idx i) = x i := fun i ↦ Classical.choose_spec (haSeq_surj (x i))
      let i0 : ℕ := Classical.choose (haSeq_surj (funMap fn x))
      have hi0 : aSeq i0 = funMap fn x := Classical.choose_spec (haSeq_surj (funMap fn x))
      let m : ℕ := (Finset.univ.sup idx) ⊔ i0 + 1
      have hidx_lt : ∀ i : Fin k, idx i < m := fun i ↦ by
        have hle : idx i ≤ Finset.univ.sup idx := Finset.le_sup (f := idx) (Finset.mem_univ i)
        omega
      have hi0_lt : i0 < m := by omega
      let φ : L.Formula (Fin m) :=
        Term.equal (Term.var ⟨i0, hi0_lt⟩)
          (Term.func fn fun i ↦ Term.var ⟨idx i, hidx_lt i⟩)
      have hM_φ : φ.Realize (seq m).1.1 := by
        change (seq m).1.1 ⟨i0, hi0_lt⟩ = funMap fn (fun i ↦ (seq m).1.1 ⟨idx i, hidx_lt i⟩)
        simp only [haSeq_eq, hi0, hidx]
      have hN_φ : φ.Realize (seq m).1.2 := ((seq m).2 φ).mp hM_φ
      change toFun (funMap fn x) = funMap fn (fun i ↦ toFun (x i))
      rw [← hi0, htoFun_aSeq]
      have hN_eq : bSeq i0 = funMap fn (fun i ↦ bSeq (idx i)) := by
        change (seq m).1.2 ⟨i0, hi0_lt⟩ = funMap fn (fun i ↦ (seq m).1.2 ⟨idx i, hidx_lt i⟩) at hN_φ
        simpa only [hbSeq_eq] using hN_φ
      exact hN_eq.trans (congrArg (funMap fn) (funext fun i ↦ by rw [← hidx i, htoFun_aSeq]))
    map_rel' := by
      intro k R x
      let idx : Fin k → ℕ := fun i ↦ Classical.choose (haSeq_surj (x i))
      have hidx : ∀ i, aSeq (idx i) = x i := fun i ↦ Classical.choose_spec (haSeq_surj (x i))
      let m : ℕ := Finset.univ.sup idx + 1
      have hidx_lt : ∀ i : Fin k, idx i < m := fun i ↦ by
        have hle : idx i ≤ Finset.univ.sup idx := Finset.le_sup (f := idx) (Finset.mem_univ i)
        omega
      let φ : L.Formula (Fin m) := R.formula (fun i ↦ Term.var ⟨idx i, hidx_lt i⟩)
      have hM_φ : φ.Realize (seq m).1.1 ↔ RelMap R x := by
        change RelMap R (fun i ↦ (seq m).1.1 ⟨idx i, hidx_lt i⟩) ↔ RelMap R x
        simp only [haSeq_eq, hidx]
      have hN_φ : φ.Realize (seq m).1.2 ↔ RelMap R (fun i ↦ toFun (x i)) := by
        change RelMap R (fun i ↦ (seq m).1.2 ⟨idx i, hidx_lt i⟩) ↔ _
        simp only [hbSeq_eq]
        have hFunArg : (fun i ↦ bSeq (idx i)) = fun i ↦ toFun (x i) :=
          funext fun i ↦ by rw [← hidx i, htoFun_aSeq]
        rw [hFunArg]
      exact hN_φ.symm.trans (((seq m).2 φ).symm.trans hM_φ)
  }⟩

end RyllNardzewski

/-! ### Ultrahomogeneous relational structures and reducts -/

section UltrahomogeneousFiniteTypes

/-- In an ultrahomogeneous relational structure, any two `k`-tuples defining a partial isomorphism
are related by an automorphism of the structure. -/
theorem exists_aut_of_partialIso {L : Language.{u, v}} [L.IsRelational]
    {D : Type w} [L.Structure D] (hUltra : L.IsUltrahomogeneous D)
    {k : ℕ} {a b : Fin k → D} (hiso : Cslib.Logic.FO.PartialIso L a b) :
    ∃ g : D ≃[L] D, ∀ i : Fin k, g (a i) = b i := by
  classical
  let S : L.Substructure D := closure L (Set.range a)
  have hS_fg : S.FG := fg_closure (Set.finite_range a)
  have hS_mem : ∀ x : D, x ∈ S ↔ ∃ i : Fin k, a i = x := by
    intro x
    rw [← SetLike.mem_coe, closure_eq_of_isRelational]
    rfl
  let f : S ↪[L] D := {
    toFun := fun x ↦ b (Classical.choose ((hS_mem x.1).mp x.2))
    inj' := by
      intro x y hxy
      have hx := Classical.choose_spec ((hS_mem x.1).mp x.2)
      have hy := Classical.choose_spec ((hS_mem y.1).mp y.2)
      apply Subtype.ext
      rw [← hx, ← hy]
      exact (hiso.eq_iff _ _).mpr hxy
    map_fun' := fun fn _ ↦ isEmptyElim fn
    map_rel' := by
      intro l R xs
      let idx : Fin l → Fin k := fun j ↦ Classical.choose ((hS_mem (xs j).1).mp (xs j).2)
      have hidx : ∀ j, a (idx j) = (xs j).1 := fun j ↦
        Classical.choose_spec ((hS_mem (xs j).1).mp (xs j).2)
      change RelMap R (b ∘ idx) ↔ RelMap R (fun j ↦ (xs j).1)
      rw [← hiso.relMap_iff R idx]
      have hEq : a ∘ idx = fun j ↦ (xs j).1 := funext hidx
      rw [hEq]
  }
  obtain ⟨g, hg⟩ := hUltra S hS_fg f
  refine ⟨g, fun i ↦ ?_⟩
  have hmem : a i ∈ S := (hS_mem (a i)).mpr ⟨i, rfl⟩
  have hpt := congrArg (fun h : S ↪[L] D ↦ h ⟨a i, hmem⟩) hg
  simp only [Embedding.comp_apply, Substructure.coe_subtype] at hpt
  have hch := Classical.choose_spec ((hS_mem (a i)).mp hmem)
  have hbi : b (Classical.choose ((hS_mem (a i)).mp hmem)) = b i :=
    (hiso.eq_iff _ i).mp hch
  exact hpt.symm.trans hbi

/-- Every ultrahomogeneous relational structure whose `k`-tuples have a finite invariant refining
`PartialIso L` for every `k` has finitely many first-order definable `k`-ary relations for every
`k`. -/
theorem hasFiniteDefinableRelations_of_ultrahomogeneous {L : Language.{u, v}} [L.IsRelational]
    {D : Type w} [L.Structure D] (hUltra : L.IsUltrahomogeneous D)
    (hFinAtom : ∀ k : ℕ, ∃ (Q : Type max u v) (_ : Finite Q) (q : (Fin k → D) → Q),
      ∀ a b : Fin k → D, q a = q b → Cslib.Logic.FO.PartialIso L a b) :
    HasFiniteDefinableRelations L D := by
  intro k
  obtain ⟨Q, hQfin, q, hq⟩ := hFinAtom k
  have hSub : {S : Set (Fin k → D) | ∃ φ : L.Formula (Fin k), S = {a | φ.Realize a}} ⊆
      Set.range (fun T : Set Q ↦ q ⁻¹' T) := by
    rintro S ⟨φ, rfl⟩
    refine ⟨q '' {a | φ.Realize a}, ?_⟩
    ext b
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hab⟩
      obtain ⟨g, hg⟩ := exists_aut_of_partialIso hUltra (hq a b hab)
      have hga : g ∘ a = b := funext hg
      rw [← hga]
      exact (StrongHomClass.realize_formula g φ).mpr ha
    · intro hb; exact ⟨b, hb, rfl⟩
  have : Finite (Set Q) := inferInstance
  exact (Set.finite_range _).subset hSub

/-- Specialization to relational languages with finitely many relation symbols of each arity such
that every relation symbol of arity strictly above `N₀` holds only on injective tuples. -/
theorem hasFiniteDefinableRelations_of_ultrahomogeneous_injBounded {L : Language.{u, v}}
    [L.IsRelational] {D : Type w} [L.Structure D] (hUltra : L.IsUltrahomogeneous D)
    (hFinRel : ∀ m : ℕ, Finite (L.Relations m))
    (N₀ : ℕ)
    (hInj : ∀ {m : ℕ} (R : L.Relations m) (x : Fin m → D),
      N₀ < m → RelMap R x → Function.Injective x) :
    HasFiniteDefinableRelations L D := by
  refine hasFiniteDefinableRelations_of_ultrahomogeneous hUltra fun k ↦ ?_
  let M : ℕ := max N₀ k
  let Q : Type max u v :=
    ULift.{max u v} (Set (Fin k × Fin k)) ×
      ULift.{u} (Set (Σ m : Fin (M + 1), L.Relations m.1 × (Fin m.1 → Fin k)))
  have : ∀ m : Fin (M + 1), Finite (L.Relations m.1) := fun m ↦ hFinRel m.1
  have : Finite (Σ m : Fin (M + 1), L.Relations m.1 × (Fin m.1 → Fin k)) := inferInstance
  have : Finite Q := inferInstance
  let q : (Fin k → D) → Q := fun a ↦
    (⟨{p : Fin k × Fin k | a p.1 = a p.2}⟩,
      ⟨{r | RelMap r.2.1 (a ∘ r.2.2)}⟩)
  refine ⟨Q, inferInstance, q, fun a b hab ↦ ?_⟩
  have heqSet : {p : Fin k × Fin k | a p.1 = a p.2} = {p : Fin k × Fin k | b p.1 = b p.2} :=
    congrArg (fun x : Q ↦ x.1.down) hab
  have hrelSet : {r : Σ m : Fin (M + 1), L.Relations m.1 × (Fin m.1 → Fin k) |
      RelMap r.2.1 (a ∘ r.2.2)} =
      {r | RelMap r.2.1 (b ∘ r.2.2)} :=
    congrArg (fun x : Q ↦ x.2.down) hab
  refine ⟨fun i j ↦ ?_, fun {l} R f ↦ ?_⟩
  · have h := Set.ext_iff.mp heqSet (i, j)
    simpa only [Set.mem_ofPred_eq] using h
  · by_cases hl : l ≤ M
    · have h := Set.ext_iff.mp hrelSet ⟨⟨l, Nat.lt_succ_of_le hl⟩, R, f⟩
      simpa only [Set.mem_ofPred_eq] using h
    · have hlN₀ : N₀ < l := by omega
      have hlk : k < l := by omega
      have hnotinj : ∀ x : Fin k → D, ¬ Function.Injective (x ∘ f) := by
        intro x hxf
        have hle := Fintype.card_le_of_injective f (Function.Injective.of_comp hxf)
        simp only [Fintype.card_fin] at hle
        omega
      exact ⟨fun h ↦ absurd (hInj R (a ∘ f) hlN₀ h) (hnotinj a),
        fun h ↦ absurd (hInj R (b ∘ f) hlN₀ h) (hnotinj b)⟩

/-- Reducts along language morphisms preserve `HasFiniteDefinableRelations`. -/
theorem hasFiniteDefinableRelations_reduct {L : Language.{u, v}} {L' : Language.{u, v}}
    (φ : L →ᴸ L') (D : Type w) [L'.Structure D]
    (hfin : HasFiniteDefinableRelations L' D) :
    @HasFiniteDefinableRelations L D (φ.reduct D) := by
  let _ : L.Structure D := φ.reduct D
  have : φ.IsExpansionOn D := LHom.isExpansionOn_reduct φ D
  intro k
  refine (hfin k).subset ?_
  rintro S ⟨ψ, rfl⟩
  refine ⟨φ.onFormula ψ, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, LHom.realize_onFormula]

end UltrahomogeneousFiniteTypes

end CslibFrontier.Logics.FirstOrder
