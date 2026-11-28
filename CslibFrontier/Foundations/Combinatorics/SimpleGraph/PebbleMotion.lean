module

public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Pebble Motion Configurations, Move Sequences, and Claw Transpositions

This module develops the foundational configuration space, explicit move-sequence algebra,
induced-subgraph lifting, reachability and minimum move distance, sliding-puzzle bridge, and
six-move claw transposition primitives for the pebble motion problem on arbitrary simple graphs
`G : SimpleGraph V`.

A configuration of distinguishable pebbles `P` on `V` is modeled canonically by
`SimpleGraph.PebbleConfig V P`, equipping assignments `V → Option P` with unique vertex occupancy
for every pebble `p : P`. This representation supports infinite and finite vertex sets without
decidable-equality hypotheses on the core move relation, while providing canonical equivalences to
embeddings `P ↪ V` and to the `{0, 1, …, n}` vertex-labeling convention `V → Fin (n + 1)`.

## Main definitions

- `CslibFrontier.SimpleGraph.PebbleConfig`: configuration of pebbles `P` on vertex set `V`
  (`V → Option P` with unique occupancy for each `p : P`), with position injection
  `PebbleConfig.pos`, embedding equivalence `PebbleConfig.equivEmbedding`, `{0, …, n}` equivalence
  `PebbleConfig.equivFinSucc`, occupied/blank sets and finsets (`support`, `blankSet`,
  `supportFinset`, `blankFinset`), relabeling `mapPebbles`, swap `swapPebbles`, and transport
  `comapEquiv`.
- `CslibFrontier.SimpleGraph.IsPebbleStep`, `CslibFrontier.SimpleGraph.PebbleConfig.moveStep`,
  `CslibFrontier.SimpleGraph.IsPebbleMoveSeq`, `CslibFrontier.SimpleGraph.reverseMoveSeq`:
  elementary pebble moves along graph edges, constructive swap steps, and ordered move sequences
  `List (V × V)`.
- `CslibFrontier.SimpleGraph.PebbleConfig.ActivePebble`,
  `CslibFrontier.SimpleGraph.PebbleConfig.restrictSubgraph`,
  `CslibFrontier.SimpleGraph.PebbleConfig.liftSubgraph`: induced-subgraph restriction and lifting.
- `CslibFrontier.SimpleGraph.PebbleReachable`, `CslibFrontier.SimpleGraph.IsPebbleTransitive`,
  `CslibFrontier.SimpleGraph.IsPebbleFeasible`, `CslibFrontier.SimpleGraph.minMoveDist`: multi-step
  reachability, transitivity, feasibility, and shortest move-sequence distance.
- `CslibFrontier.SimpleGraph.clawArmSwapMoves`, `CslibFrontier.SimpleGraph.clawCenterSwapMoves`:
  explicit six-move transposition sequences on a degree-three claw vertex.

## Main results

- `CslibFrontier.SimpleGraph.IsPebbleMoveSeq.append`,
  `CslibFrontier.SimpleGraph.IsPebbleMoveSeq.reverse`,
  `CslibFrontier.SimpleGraph.IsPebbleMoveSeq.mono`,
  `CslibFrontier.SimpleGraph.IsPebbleMoveSeq.conjugate_mapPebbles`,
  `CslibFrontier.SimpleGraph.IsPebbleMoveSeq.liftSubgraph`: move-sequence algebra and lifting.
- `CslibFrontier.SimpleGraph.equivalence_pebbleReachable`,
  `CslibFrontier.SimpleGraph.minMoveDist_comm`,
  `CslibFrontier.SimpleGraph.PebbleReachable.minMoveDist_triangle`: equivalence and metric laws.
- `CslibFrontier.SimpleGraph.isPebbleMoveSeq_clawArmSwapMoves`,
  `CslibFrontier.SimpleGraph.isPebbleMoveSeq_clawCenterSwapMoves`: correctness of the six-move claw
  transpositions.
-/

public section

namespace CslibFrontier.SimpleGraph

open _root_.SimpleGraph

/-! ### Pebble Configurations -/

/-- A configuration of distinguishable pebbles `P` on a vertex type `V`: an assignment
`toFun : V → Option P` such that every pebble `p : P` occupies a unique vertex `v : V`
(`toFun v = some p`), while unoccupied (blank) vertices evaluate to `none`. -/
structure PebbleConfig (V P : Type*) where
  /-- Assignment of an optional pebble to each vertex (`none` denotes an unoccupied vertex). -/
  toFun : V → Option P
  /-- Every pebble `p : P` occupies a unique vertex in `V`. -/
  existsUnique_eq_some : ∀ p : P, ∃! v : V, toFun v = some p

namespace PebbleConfig

section Basic

variable {V V' V'' P P' P'' : Type*}

/-- Coercion of a pebble configuration `PebbleConfig V P` to a vertex-labeling function
`V → Option P`. -/
instance instFunLike : FunLike (PebbleConfig V P) V (Option P) where
  coe := PebbleConfig.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma toFun_eq_coe (f : PebbleConfig V P) : f.toFun = f := by rfl

@[simp, grind =]
lemma coe_mk (toFun : V → Option P) (h : ∀ p : P, ∃! v : V, toFun v = some p) :
    ⇑(⟨toFun, h⟩ : PebbleConfig V P) = toFun := by rfl

@[simp, grind =]
lemma mk_apply (toFun : V → Option P) (h : ∀ p : P, ∃! v : V, toFun v = some p) (v : V) :
    (⟨toFun, h⟩ : PebbleConfig V P) v = toFun v := by rfl

/-- Every pebble `p : P` occupies a unique vertex in `V`, expressed via function coercion. -/
theorem existsUnique_apply_eq_some (f : PebbleConfig V P) (p : P) :
    ∃! v : V, f v = some p :=
  f.existsUnique_eq_some p

/-- Two pebble configurations are equal if and only if they assign the same optional pebble to
every vertex. -/
@[ext]
theorem ext {f g : PebbleConfig V P} (h : ∀ v : V, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- Computable equality decision procedure for pebble configurations on a finite vertex type. -/
instance instDecidableEq [Fintype V] [DecidableEq P] : DecidableEq (PebbleConfig V P) :=
  fun f g ↦ decidable_of_iff (⇑f = ⇑g) DFunLike.coe_fn_eq

/-- Position embedding `P ↪ V` sending each pebble `p : P` to the unique vertex `v : V` satisfying
`f v = some p`. -/
noncomputable def pos (f : PebbleConfig V P) : P ↪ V where
  toFun p := (existsUnique_apply_eq_some f p).choose
  inj' p₁ p₂ h := by
    dsimp only at h
    have h₁ : f ((existsUnique_apply_eq_some f p₁).choose) = some p₁ :=
      (existsUnique_apply_eq_some f p₁).choose_spec.1
    have h₂ : f ((existsUnique_apply_eq_some f p₂).choose) = some p₂ :=
      (existsUnique_apply_eq_some f p₂).choose_spec.1
    rw [h] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)

lemma pos_def (f : PebbleConfig V P) (p : P) :
    f.pos p = (existsUnique_apply_eq_some f p).choose := by rfl

/-- Evaluating a configuration `f` at the position `f.pos p` of pebble `p` recovers `some p`. -/
@[simp, grind =]
lemma apply_pos (f : PebbleConfig V P) (p : P) : f (f.pos p) = some p :=
  (existsUnique_apply_eq_some f p).choose_spec.1

/-- Vertex `v` holds pebble `p` in configuration `f` if and only if `f.pos p = v`. -/
theorem eq_some_iff_pos_eq {f : PebbleConfig V P} {v : V} {p : P} :
    f v = some p ↔ f.pos p = v :=
  ⟨fun h ↦ ((existsUnique_apply_eq_some f p).choose_spec.2 v h).symm, fun h ↦ h ▸ f.apply_pos p⟩

/-- Vertex `v` is unoccupied in `f` if and only if no pebble has position `v`. -/
theorem eq_none_iff_forall_pos_ne {f : PebbleConfig V P} {v : V} :
    f v = none ↔ ∀ p : P, f.pos p ≠ v := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun p ↦ eq_some_iff_pos_eq.not

/-- Vertex `v` is occupied in `f` if and only if `v` is in the range of `f.pos`. -/
theorem isSome_iff_exists_pos_eq {f : PebbleConfig V P} {v : V} :
    (f v).isSome ↔ ∃ p : P, f.pos p = v := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ eq_some_iff_pos_eq

/-- Two pebble configurations are equal if they place every pebble at the same vertex. -/
theorem ext_pos {f g : PebbleConfig V P} (h : ∀ p : P, f.pos p = g.pos p) : f = g := by
  ext1 v
  cases hfv : f v with
  | some p =>
    exact (eq_some_iff_pos_eq.mpr ((h p).symm.trans (eq_some_iff_pos_eq.mp hfv))).symm
  | none =>
    symm
    rw [eq_none_iff_forall_pos_ne]
    exact fun p hgp ↦ eq_none_iff_forall_pos_ne.mp hfv p ((h p).trans hgp)

/-- Injectivity of the position-embedding map `PebbleConfig.pos`. -/
theorem pos_injective : Function.Injective (pos (V := V) (P := P)) :=
  fun _ _ h ↦ ext_pos (DFunLike.congr_fun h)

/-- Constructs a pebble configuration from an injective placement `e : P ↪ V`. -/
noncomputable def ofEmbedding (e : P ↪ V) : PebbleConfig V P where
  toFun v :=
    @dite _ (∃ p : P, e p = v) (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  existsUnique_eq_some p := by
    refine ⟨e p, ?_, fun v hv ↦ ?_⟩
    · dsimp only
      have hex : ∃ q : P, e q = e p := ⟨p, rfl⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      exact e.injective hex.choose_spec
    · dsimp only at hv
      split_ifs at hv with hex
      · rw [Option.some.injEq] at hv
        rw [← hv, hex.choose_spec]

@[simp, grind =]
lemma ofEmbedding_apply_self (e : P ↪ V) (p : P) :
    ofEmbedding e (e p) = some p := by
  change @dite _ (∃ q : P, e q = e p) (Classical.propDecidable _)
    (fun h ↦ some h.choose) (fun _ ↦ none) = some p
  have hex : ∃ q : P, e q = e p := ⟨p, rfl⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact e.injective hex.choose_spec

/-- Canonical equivalence between pebble configurations `PebbleConfig V P` and injective pebble
placements `P ↪ V`, sending `f` to `f.pos`. -/
noncomputable def equivEmbedding : PebbleConfig V P ≃ (P ↪ V) where
  toFun := pos
  invFun := ofEmbedding
  left_inv f := ext_pos fun p ↦ eq_some_iff_pos_eq.mp (ofEmbedding_apply_self f.pos p)
  right_inv e := by
    ext p
    exact eq_some_iff_pos_eq.mp (ofEmbedding_apply_self e p)

lemma equivEmbedding_def : (equivEmbedding : PebbleConfig V P → (P ↪ V)) = pos := by rfl

@[simp, grind =]
lemma equivEmbedding_apply (f : PebbleConfig V P) : equivEmbedding f = f.pos := by rfl

@[simp, grind =]
lemma pos_equivEmbedding_symm (e : P ↪ V) : (equivEmbedding.symm e).pos = e :=
  equivEmbedding.apply_symm_apply e

@[simp, grind =]
lemma equivEmbedding_symm_apply (e : P ↪ V) (p : P) : equivEmbedding.symm e (e p) = some p := by
  have h := apply_pos (equivEmbedding.symm e) p
  rwa [pos_equivEmbedding_symm] at h

/-- Characterization of `equivEmbedding.symm e v = some p` via `e p = v`. -/
theorem equivEmbedding_symm_apply_eq_some_iff {e : P ↪ V} {v : V} {p : P} :
    equivEmbedding.symm e v = some p ↔ e p = v := by
  rw [eq_some_iff_pos_eq, pos_equivEmbedding_symm]

/-- Characterization of `equivEmbedding.symm e v = none` as `v` lying outside the range of `e`. -/
theorem equivEmbedding_symm_apply_eq_none_iff {e : P ↪ V} {v : V} :
    equivEmbedding.symm e v = none ↔ ∀ p : P, e p ≠ v := by
  rw [eq_none_iff_forall_pos_ne, pos_equivEmbedding_symm]

/-- Finite-type instance on `PebbleConfig V P` transported along `equivEmbedding`. -/
noncomputable instance instFintype [Fintype V] [Fintype P] : Fintype (PebbleConfig V P) :=
  Fintype.ofEquiv (P ↪ V) equivEmbedding.symm

/-- Any pebble configuration witnesses that the number of pebbles cannot exceed the number of
vertices. -/
theorem card_pebble_le [Fintype V] [Fintype P] (f : PebbleConfig V P) :
    Fintype.card P ≤ Fintype.card V :=
  Fintype.card_le_of_embedding f.pos

/-- Canonical equivalence between `PebbleConfig V (Fin n)` and the `{0, 1, …, n}` paper convention
`{g : V → Fin (n + 1) // ∀ i : Fin n, ∃! v : V, g v = i.succ}`, mapping `none ↦ 0` and
`some i ↦ i.succ`. -/
def equivFinSucc (V : Type*) (n : ℕ) :
    PebbleConfig V (Fin n) ≃ {g : V → Fin (n + 1) // ∀ i : Fin n, ∃! v : V, g v = i.succ} where
  toFun f := ⟨fun v ↦ (f v).elim 0 Fin.succ, fun i ↦ by
    obtain ⟨v, hv, huniq⟩ := f.existsUnique_apply_eq_some i
    refine ⟨v, by simp [hv], fun w hw ↦ huniq w ?_⟩
    dsimp only at hw
    cases hfw : f w with
    | none =>
      rw [hfw] at hw
      exact (Fin.succ_ne_zero i hw.symm).elim
    | some j =>
      rw [hfw, Option.elim_some, Fin.succ_inj] at hw
      exact hfw.trans (congrArg some hw)⟩
  invFun g := ⟨fun v ↦ Fin.cases none some (g.1 v), fun i ↦ by
    obtain ⟨v, hv, huniq⟩ := g.2 i
    refine ⟨v, by simp [hv], fun w hw ↦ huniq w ?_⟩
    dsimp only at hw
    rcases Fin.eq_zero_or_eq_succ (g.1 w) with hw0 | ⟨j, hj⟩
    · rw [hw0, Fin.cases_zero] at hw
      cases hw
    · rw [hj, Fin.cases_succ, Option.some.injEq] at hw
      rw [hj, hw]⟩
  left_inv f := by ext1 v; cases hfv : f v <;> simp [hfv]
  right_inv g := by
    ext v
    rcases Fin.eq_zero_or_eq_succ (g.1 v) with hv0 | ⟨j, hj⟩
    · simp [hv0]
    · simp [hj]

lemma equivFinSucc_def (V : Type*) (n : ℕ) (f : PebbleConfig V (Fin n)) :
    (equivFinSucc V n f).1 = fun v ↦ (f v).elim 0 Fin.succ := by rfl

@[simp, grind =]
lemma equivFinSucc_apply (V : Type*) (n : ℕ) (f : PebbleConfig V (Fin n)) (v : V) :
    (equivFinSucc V n f).1 v = (f v).elim 0 Fin.succ := by rfl

@[simp, grind =]
lemma equivFinSucc_symm_apply (V : Type*) (n : ℕ)
    (g : {g : V → Fin (n + 1) // ∀ i : Fin n, ∃! v : V, g v = i.succ}) (v : V) :
    (equivFinSucc V n).symm g v = Fin.cases none some (g.1 v) := by rfl

/-- Evaluating `equivFinSucc V n f` at the position `f.pos i` yields `i.succ`. -/
theorem equivFinSucc_apply_pos {n : ℕ} (f : PebbleConfig V (Fin n)) (i : Fin n) :
    (equivFinSucc V n f).1 (f.pos i) = i.succ := by simp

/-- `(equivFinSucc V n f).1 v = 0` if and only if vertex `v` is unoccupied (`f v = none`). -/
theorem equivFinSucc_apply_eq_zero_iff {n : ℕ} {f : PebbleConfig V (Fin n)} {v : V} :
    (equivFinSucc V n f).1 v = 0 ↔ f v = none := by
  cases hfv : f v with
  | none => simp [hfv]
  | some j => simp [hfv, Fin.succ_ne_zero]

/-- `(equivFinSucc V n f).1 v = i.succ` if and only if vertex `v` holds pebble `i`. -/
theorem equivFinSucc_apply_eq_succ_iff {n : ℕ} {f : PebbleConfig V (Fin n)} {v : V} {i : Fin n} :
    (equivFinSucc V n f).1 v = i.succ ↔ f v = some i := by
  cases hfv : f v with
  | none => simp [hfv, (Fin.succ_ne_zero i).symm]
  | some j => simp [hfv, Fin.succ_inj]

/-! ### Occupied Support and Blank Vertex Sets -/

/-- The set of vertices currently occupied by some pebble in configuration `f`. -/
def support (f : PebbleConfig V P) : Set V := {v | (f v).isSome}

lemma support_def (f : PebbleConfig V P) : f.support = {v | (f v).isSome} := by rfl

@[simp, grind =]
lemma mem_support {f : PebbleConfig V P} {v : V} : v ∈ f.support ↔ (f v).isSome := by rfl

/-- The support of `f` equals the range of its position injection `f.pos`. -/
theorem support_eq_range_pos (f : PebbleConfig V P) : f.support = Set.range f.pos := by
  ext v; exact isSome_iff_exists_pos_eq

/-- The set of unoccupied (blank) vertices in configuration `f`. -/
def blankSet (f : PebbleConfig V P) : Set V := {v | f v = none}

lemma blankSet_def (f : PebbleConfig V P) : f.blankSet = {v | f v = none} := by rfl

@[simp, grind =]
lemma mem_blankSet {f : PebbleConfig V P} {v : V} : v ∈ f.blankSet ↔ f v = none := by rfl

@[simp]
lemma compl_support (f : PebbleConfig V P) : f.supportᶜ = f.blankSet := by
  ext v; simp

@[simp]
lemma compl_blankSet (f : PebbleConfig V P) : f.blankSetᶜ = f.support := by
  rw [← compl_support, compl_compl]

/-- Finite set of occupied vertices for a configuration of finitely many pebbles `P`. -/
noncomputable def supportFinset (f : PebbleConfig V P) [Fintype P] [DecidableEq V] : Finset V :=
  Finset.univ.image f.pos

lemma supportFinset_def (f : PebbleConfig V P) [Fintype P] [DecidableEq V] :
    f.supportFinset = Finset.univ.image f.pos := by rfl

/-- Membership in `f.supportFinset` holds if and only if `(f v).isSome`. -/
@[simp, grind =]
theorem mem_supportFinset (f : PebbleConfig V P) [Fintype P] [DecidableEq V] {v : V} :
    v ∈ f.supportFinset ↔ (f v).isSome := by
  rw [supportFinset_def, Finset.mem_image, isSome_iff_exists_pos_eq]
  simp

@[simp]
theorem coe_supportFinset (f : PebbleConfig V P) [Fintype P] [DecidableEq V] :
    (f.supportFinset : Set V) = f.support := by ext v; simp

/-- The occupied finset `f.supportFinset` has cardinality equal to `Fintype.card P`. -/
@[simp, grind =]
theorem card_supportFinset (f : PebbleConfig V P) [Fintype P] [DecidableEq V] :
    f.supportFinset.card = Fintype.card P := by
  rw [supportFinset_def, Finset.card_image_of_injective _ f.pos.injective, Finset.card_univ]

/-- Finite set of unoccupied (blank) vertices when both `V` and `P` are finite. -/
noncomputable def blankFinset (f : PebbleConfig V P) [Fintype V] [Fintype P] [DecidableEq V] :
    Finset V :=
  Finset.univ \ f.supportFinset

lemma blankFinset_def (f : PebbleConfig V P) [Fintype V] [Fintype P] [DecidableEq V] :
    f.blankFinset = Finset.univ \ f.supportFinset := by rfl

/-- Membership in `f.blankFinset` holds if and only if `f v = none`. -/
@[simp, grind =]
theorem mem_blankFinset (f : PebbleConfig V P) [Fintype V] [Fintype P] [DecidableEq V] {v : V} :
    v ∈ f.blankFinset ↔ f v = none := by
  rw [blankFinset_def, Finset.mem_sdiff, mem_supportFinset, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  simp

@[simp]
theorem coe_blankFinset (f : PebbleConfig V P) [Fintype V] [Fintype P] [DecidableEq V] :
    (f.blankFinset : Set V) = f.blankSet := by ext v; simp

/-- The blank finset `f.blankFinset` has cardinality `Fintype.card V - Fintype.card P`. -/
@[simp, grind =]
theorem card_blankFinset (f : PebbleConfig V P) [Fintype V] [Fintype P] [DecidableEq V] :
    f.blankFinset.card = Fintype.card V - Fintype.card P := by
  rw [blankFinset_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_supportFinset]

/-! ### Pebble Relabeling, Two-Pebble Swaps, and Vertex Transport -/

/-- Relabels pebbles in configuration `f` along an equivalence `e : P ≃ P'` via
`Option.map e ∘ f`. -/
def mapPebbles (e : P ≃ P') (f : PebbleConfig V P) : PebbleConfig V P' where
  toFun v := (f v).map e
  existsUnique_eq_some p' := by
    obtain ⟨v, hv, huniq⟩ := existsUnique_apply_eq_some f (e.symm p')
    refine ⟨v, by simp [hv], fun w hw ↦ huniq w ?_⟩
    dsimp only at hw
    rw [Option.map_eq_some_iff] at hw
    obtain ⟨p, hfp, hep⟩ := hw
    rw [hfp, Option.some.injEq, e.eq_symm_apply]
    exact hep

lemma mapPebbles_def (e : P ≃ P') (f : PebbleConfig V P) :
    ⇑(f.mapPebbles e) = fun v ↦ (f v).map e := by rfl

@[simp, grind =]
lemma mapPebbles_apply (e : P ≃ P') (f : PebbleConfig V P) (v : V) :
    f.mapPebbles e v = (f v).map e := by rfl

@[simp, grind =]
lemma pos_mapPebbles (e : P ≃ P') (f : PebbleConfig V P) (p' : P') :
    (f.mapPebbles e).pos p' = f.pos (e.symm p') := by
  rw [← eq_some_iff_pos_eq, mapPebbles_apply, apply_pos, Option.map_some, e.apply_symm_apply]

@[simp]
lemma mapPebbles_refl (f : PebbleConfig V P) : f.mapPebbles (Equiv.refl P) = f := by
  ext1 v; simp

@[simp]
lemma mapPebbles_trans (e₁ : P ≃ P') (e₂ : P' ≃ P'') (f : PebbleConfig V P) :
    (f.mapPebbles e₁).mapPebbles e₂ = f.mapPebbles (e₁.trans e₂) := by
  ext1 v; simp [Option.map_map]

/-- Applying `mapPebbles e` followed by `mapPebbles e.symm` recovers the original configuration. -/
theorem mapPebbles_symm_mapPebbles (e : P ≃ P') (f : PebbleConfig V P) :
    (f.mapPebbles e).mapPebbles e.symm = f := by
  rw [mapPebbles_trans, Equiv.self_trans_symm, mapPebbles_refl]

@[simp]
lemma support_mapPebbles (e : P ≃ P') (f : PebbleConfig V P) :
    (f.mapPebbles e).support = f.support := by ext v; simp

@[simp]
lemma blankSet_mapPebbles (e : P ≃ P') (f : PebbleConfig V P) :
    (f.mapPebbles e).blankSet = f.blankSet := by ext v; simp

/-- Exchanges the positions of pebbles `p` and `q` in configuration `f` while leaving all other
pebbles and blank vertices unchanged. -/
def swapPebbles [DecidableEq P] (f : PebbleConfig V P) (p q : P) : PebbleConfig V P :=
  f.mapPebbles (Equiv.swap p q)

lemma swapPebbles_def [DecidableEq P] (f : PebbleConfig V P) (p q : P) :
    f.swapPebbles p q = f.mapPebbles (Equiv.swap p q) := by rfl

@[simp, grind =]
lemma swapPebbles_apply [DecidableEq P] (f : PebbleConfig V P) (p q : P) (v : V) :
    f.swapPebbles p q v = (f v).map (Equiv.swap p q) := by rfl

/-- At `f.pos p`, the two-pebble swap `f.swapPebbles p q` places pebble `q`. -/
theorem swapPebbles_pos_left [DecidableEq P] (f : PebbleConfig V P) (p q : P) :
    f.swapPebbles p q (f.pos p) = some q := by simp

/-- At `f.pos q`, the two-pebble swap `f.swapPebbles p q` places pebble `p`. -/
theorem swapPebbles_pos_right [DecidableEq P] (f : PebbleConfig V P) (p q : P) :
    f.swapPebbles p q (f.pos q) = some p := by simp

/-- Every pebble `r` distinct from `p` and `q` remains at `f.pos r` in `f.swapPebbles p q`. -/
theorem swapPebbles_pos_of_ne [DecidableEq P] (f : PebbleConfig V P) {p q r : P}
    (hrp : r ≠ p) (hrq : r ≠ q) :
    f.swapPebbles p q (f.pos r) = some r := by
  simp [Equiv.swap_apply_of_ne_of_ne hrp hrq]

/-- Every vertex distinct from `f.pos p` and `f.pos q` retains its assignment in
`f.swapPebbles p q`. -/
theorem swapPebbles_apply_of_ne_pos [DecidableEq P] (f : PebbleConfig V P) {p q : P} {v : V}
    (hvp : v ≠ f.pos p) (hvq : v ≠ f.pos q) :
    f.swapPebbles p q v = f v := by
  cases hfv : f v with
  | none => simp [hfv]
  | some r =>
    have hrp : r ≠ p := fun h ↦ hvp (eq_some_iff_pos_eq.mp (h ▸ hfv)).symm
    have hrq : r ≠ q := fun h ↦ hvq (eq_some_iff_pos_eq.mp (h ▸ hfv)).symm
    simp [hfv, Equiv.swap_apply_of_ne_of_ne hrp hrq]

@[simp]
theorem swapPebbles_self [DecidableEq P] (f : PebbleConfig V P) (p : P) :
    f.swapPebbles p p = f := by simp [swapPebbles_def]

/-- Symmetry of `PebbleConfig.swapPebbles` in the two swapped pebble labels. -/
theorem swapPebbles_comm [DecidableEq P] (f : PebbleConfig V P) (p q : P) :
    f.swapPebbles p q = f.swapPebbles q p := by
  rw [swapPebbles_def, swapPebbles_def, Equiv.swap_comm]

@[simp]
theorem swapPebbles_swapPebbles [DecidableEq P] (f : PebbleConfig V P) (p q : P) :
    (f.swapPebbles p q).swapPebbles p q = f := by
  ext1 v; cases hfv : f v <;> simp [hfv]

/-- Transports configuration `f : PebbleConfig V P` along a vertex equivalence `φ : V' ≃ V` by
precomposition `f ∘ φ`. -/
def comapEquiv (φ : V' ≃ V) (f : PebbleConfig V P) : PebbleConfig V' P where
  toFun v' := f (φ v')
  existsUnique_eq_some p := by
    obtain ⟨v, hv, huniq⟩ := existsUnique_apply_eq_some f p
    exact ⟨φ.symm v, by simp [hv], fun w' hw' ↦ φ.eq_symm_apply.mpr (huniq (φ w') hw')⟩

lemma comapEquiv_def (φ : V' ≃ V) (f : PebbleConfig V P) :
    ⇑(f.comapEquiv φ) = fun v' ↦ f (φ v') := by rfl

@[simp, grind =]
lemma comapEquiv_apply (φ : V' ≃ V) (f : PebbleConfig V P) (v' : V') :
    f.comapEquiv φ v' = f (φ v') := by rfl

@[simp, grind =]
lemma pos_comapEquiv (φ : V' ≃ V) (f : PebbleConfig V P) (p : P) :
    (f.comapEquiv φ).pos p = φ.symm (f.pos p) := by
  rw [← eq_some_iff_pos_eq, comapEquiv_apply, φ.apply_symm_apply, apply_pos]

@[simp]
lemma comapEquiv_refl (f : PebbleConfig V P) : f.comapEquiv (Equiv.refl V) = f := by
  ext1 v; rfl

@[simp]
lemma comapEquiv_trans (ψ : V'' ≃ V') (φ : V' ≃ V) (f : PebbleConfig V P) :
    (f.comapEquiv φ).comapEquiv ψ = f.comapEquiv (ψ.trans φ) := by
  ext1 v''; rfl

/-- Precomposing with `φ` and then `φ.symm` recovers the original configuration. -/
theorem comapEquiv_symm_comapEquiv (φ : V' ≃ V) (f : PebbleConfig V P) :
    (f.comapEquiv φ).comapEquiv φ.symm = f := by
  ext1 v; simp

/-- Pebble relabeling and vertex precomposition commute. -/
theorem mapPebbles_comapEquiv (e : P ≃ P') (φ : V' ≃ V) (f : PebbleConfig V P) :
    (f.comapEquiv φ).mapPebbles e = (f.mapPebbles e).comapEquiv φ := by
  ext1 v'; rfl

/-- Constructive vertex-swap update moving a pebble between `u` and `v` by precomposing `f` with
`Equiv.swap u v`. -/
def moveStep [DecidableEq V] (f : PebbleConfig V P) (u v : V) : PebbleConfig V P :=
  f.comapEquiv (Equiv.swap u v)

lemma moveStep_def [DecidableEq V] (f : PebbleConfig V P) (u v : V) :
    f.moveStep u v = f.comapEquiv (Equiv.swap u v) := by rfl

@[simp, grind =]
lemma moveStep_apply [DecidableEq V] (f : PebbleConfig V P) (u v w : V) :
    f.moveStep u v w = f (Equiv.swap u v w) := by rfl

/-- Symmetry of `PebbleConfig.moveStep` in the two swapped vertices. -/
theorem moveStep_comm [DecidableEq V] (f : PebbleConfig V P) (u v : V) :
    f.moveStep u v = f.moveStep v u := by
  rw [moveStep_def, moveStep_def, Equiv.swap_comm]

@[simp]
theorem moveStep_self [DecidableEq V] (f : PebbleConfig V P) (u : V) :
    f.moveStep u u = f := by simp [moveStep_def]

@[simp]
theorem moveStep_moveStep [DecidableEq V] (f : PebbleConfig V P) (u v : V) :
    (f.moveStep u v).moveStep u v = f := by ext1 w; simp

/-- Pebble relabeling commutes with `PebbleConfig.moveStep`. -/
theorem mapPebbles_moveStep [DecidableEq V] (e : P ≃ P') (f : PebbleConfig V P) (u v : V) :
    (f.moveStep u v).mapPebbles e = (f.mapPebbles e).moveStep u v :=
  mapPebbles_comapEquiv e (Equiv.swap u v) f

end Basic

/-! ### Induced-Subgraph Restriction and Lifting -/

section Subgraph

variable {V P : Type*}

/-- The subtype of pebbles whose position in configuration `f` belongs to `S : Set V`. -/
abbrev ActivePebble (f : PebbleConfig V P) (S : Set V) : Type _ :=
  {p : P // f.pos p ∈ S}

/-- Restricts configuration `f : PebbleConfig V P` to the induced vertex subset `S : Set V`,
retaining the active pebbles `f.ActivePebble S` currently occupying `S`. -/
def restrictSubgraph (f : PebbleConfig V P) (S : Set V) :
    PebbleConfig S (f.ActivePebble S) where
  toFun x := (f x.1).pmap (fun p hp ↦ ⟨p, hp⟩) fun p hp ↦ by
    rw [eq_some_iff_pos_eq.mp hp]
    exact x.2
  existsUnique_eq_some := fun ⟨p, hp⟩ ↦ by
    refine ⟨⟨f.pos p, hp⟩, ?_, fun ⟨v, hv⟩ h ↦ ?_⟩
    · dsimp only
      simp
    · dsimp only at h
      cases hfv : f v with
      | none => simp [hfv] at h
      | some q =>
        simp only [hfv, Option.pmap_some, Option.some.injEq, Subtype.mk.injEq] at h
        subst h
        exact Subtype.ext (eq_some_iff_pos_eq.mp hfv).symm

/-- Mapping `Subtype.val` over `f.restrictSubgraph S x` recovers `f x.1`. -/
theorem map_val_restrictSubgraph_apply (f : PebbleConfig V P) (S : Set V) (x : S) :
    (f.restrictSubgraph S x).map Subtype.val = f x.1 := by
  cases hfx : f x.1 <;> simp [restrictSubgraph, hfx]

@[simp, grind =]
lemma unattach_restrictSubgraph_apply (f : PebbleConfig V P) (S : Set V) (x : S) :
    (f.restrictSubgraph S x).unattach = f x.1 := by
  cases hfx : f x.1 <;> simp [restrictSubgraph, hfx]

@[simp, grind =]
lemma restrictSubgraph_eq_none_iff {f : PebbleConfig V P} {S : Set V} {x : S} :
    f.restrictSubgraph S x = none ↔ f x.1 = none := by
  rw [← Option.map_eq_none_iff (f := Subtype.val), map_val_restrictSubgraph_apply]

@[simp, grind =]
lemma restrictSubgraph_eq_some_iff {f : PebbleConfig V P} {S : Set V} {x : S}
    {p : f.ActivePebble S} :
    f.restrictSubgraph S x = some p ↔ f x.1 = some p.1 := by
  rw [← map_val_restrictSubgraph_apply]
  cases f.restrictSubgraph S x <;> simp [Subtype.ext_iff]

@[simp, grind =]
lemma pos_restrictSubgraph (f : PebbleConfig V P) (S : Set V) (p : f.ActivePebble S) :
    (f.restrictSubgraph S).pos p = ⟨f.pos p.1, p.2⟩ := by
  rw [← eq_some_iff_pos_eq, restrictSubgraph_eq_some_iff, apply_pos]

/-- Lifts a configuration `g_S : PebbleConfig S (f.ActivePebble S)` on `S : Set V` back to `V`,
agreeing with `g_S` on `S` and leaving every vertex outside `S` unchanged from `f`. -/
noncomputable def liftSubgraph (f : PebbleConfig V P) (S : Set V)
    (g_S : PebbleConfig S (f.ActivePebble S)) : PebbleConfig V P := by
  classical
  refine ⟨fun v ↦ if hv : v ∈ S then (g_S ⟨v, hv⟩).map Subtype.val else f v, fun p ↦ ?_⟩
  by_cases hp : f.pos p ∈ S
  · let p_S : f.ActivePebble S := ⟨p, hp⟩
    refine ⟨(g_S.pos p_S).1, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      simp [(g_S.pos p_S).2, p_S]
    · dsimp only at hw
      split_ifs at hw with hws
      · rw [Option.map_eq_some_iff] at hw
        obtain ⟨q_S, hq, hqval⟩ := hw
        have hqp : q_S = p_S := Subtype.ext hqval
        rw [hqp, eq_some_iff_pos_eq] at hq
        exact congrArg Subtype.val hq.symm
      · exact (hws ((eq_some_iff_pos_eq.mp hw) ▸ hp)).elim
  · refine ⟨f.pos p, by dsimp only; simp [hp], fun w hw ↦ ?_⟩
    dsimp only at hw
    split_ifs at hw with hws
    · rw [Option.map_eq_some_iff] at hw
      obtain ⟨q_S, _, hqval⟩ := hw
      exact (hp (hqval ▸ q_S.2)).elim
    · exact (eq_some_iff_pos_eq.mp hw).symm

@[simp, grind =]
lemma liftSubgraph_apply_mem (f : PebbleConfig V P) (S : Set V)
    (g_S : PebbleConfig S (f.ActivePebble S)) {v : V} (hv : v ∈ S) :
    f.liftSubgraph S g_S v = (g_S ⟨v, hv⟩).map Subtype.val := by
  simp [liftSubgraph, hv]

@[simp, grind =]
lemma liftSubgraph_apply_notMem (f : PebbleConfig V P) (S : Set V)
    (g_S : PebbleConfig S (f.ActivePebble S)) {v : V} (hv : v ∉ S) :
    f.liftSubgraph S g_S v = f v := by
  simp [liftSubgraph, hv]

/-- Lifting the initial restricted configuration `f.restrictSubgraph S` recovers `f` identically. -/
@[simp, grind =]
theorem liftSubgraph_restrictSubgraph (f : PebbleConfig V P) (S : Set V) :
    f.liftSubgraph S (f.restrictSubgraph S) = f := by
  ext1 v
  by_cases hv : v ∈ S <;> simp [hv]

end Subgraph

end PebbleConfig

/-! ### Elementary Pebble Moves -/

section PebbleStep

variable {V P P' : Type*}

/-- A single legal pebble move on `G : SimpleGraph V` from `f₁` to `f₂` shifting the pebble at `u`
into an unoccupied neighbor `v`. -/
def IsPebbleStep (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) (u v : V) : Prop :=
  G.Adj u v ∧ (f₁ u).isSome ∧ f₁ v = none ∧ f₂ v = f₁ u ∧ f₂ u = none ∧
    ∀ w : V, w ≠ u → w ≠ v → f₂ w = f₁ w

lemma isPebbleStep_def (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) (u v : V) :
    IsPebbleStep G f₁ f₂ u v =
      (G.Adj u v ∧ (f₁ u).isSome ∧ f₁ v = none ∧ f₂ v = f₁ u ∧ f₂ u = none ∧
        ∀ w : V, w ≠ u → w ≠ v → f₂ w = f₁ w) := by rfl

lemma isPebbleStep_iff {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V} :
    IsPebbleStep G f₁ f₂ u v ↔
      G.Adj u v ∧ (f₁ u).isSome ∧ f₁ v = none ∧ f₂ v = f₁ u ∧ f₂ u = none ∧
        ∀ w : V, w ≠ u → w ≠ v → f₂ w = f₁ w := by rfl

/-- Reversibility of an elementary pebble move: shifting the moved pebble from `v` back into `u`
inverts `IsPebbleStep G f₁ f₂ u v`. -/
theorem IsPebbleStep.symm {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V}
    (h : IsPebbleStep G f₁ f₂ u v) :
    IsPebbleStep G f₂ f₁ v u := by
  obtain ⟨hadj, hu, hv, hfv, hfu, hrest⟩ := h
  exact ⟨hadj.symm, hfv.symm ▸ hu, hfu, hfv.symm, hv, fun w hwv hwu ↦ (hrest w hwu hwv).symm⟩

/-- Symmetry equivalence for `SimpleGraph.IsPebbleStep`. -/
theorem isPebbleStep_comm {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V} :
    IsPebbleStep G f₁ f₂ u v ↔ IsPebbleStep G f₂ f₁ v u :=
  ⟨IsPebbleStep.symm, IsPebbleStep.symm⟩

/-- Any legal pebble step changes the configuration (`f₁ ≠ f₂`). -/
theorem IsPebbleStep.ne_config {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V}
    (h : IsPebbleStep G f₁ f₂ u v) : f₁ ≠ f₂ := by
  intro hEq
  subst hEq
  obtain ⟨_, hu, _, _, hfu, _⟩ := h
  rw [hfu] at hu
  cases hu

/-- Uniqueness of the target configuration `f₂` given `(f₁, u, v)` in `IsPebbleStep G f₁ f₂ u v`. -/
theorem IsPebbleStep.eq_of_isPebbleStep {G : SimpleGraph V} {f₁ f₂ f₂' : PebbleConfig V P}
    {u v : V} (h : IsPebbleStep G f₁ f₂ u v) (h' : IsPebbleStep G f₁ f₂' u v) :
    f₂ = f₂' := by
  classical
  obtain ⟨_, _, _, hfv, hfu, hrest⟩ := h
  obtain ⟨_, _, _, hfv', hfu', hrest'⟩ := h'
  ext1 w
  by_cases hwu : w = u
  · rw [hwu, hfu, hfu']
  · by_cases hwv : w = v
    · rw [hwv, hfv, hfv']
    · rw [hrest w hwu hwv, hrest' w hwu hwv]

/-- The edgeless graph `⊥` admits no legal pebble steps. -/
@[simp high, grind .]
theorem not_bot_isPebbleStep {f₁ f₂ : PebbleConfig V P} {u v : V} :
    ¬ IsPebbleStep (⊥ : SimpleGraph V) f₁ f₂ u v := by simp [isPebbleStep_iff]

/-- Monotonicity of `SimpleGraph.IsPebbleStep` with respect to subgraph inclusion `G ≤ H`. -/
theorem IsPebbleStep.mono {G H : SimpleGraph V} (hGH : G ≤ H) {f₁ f₂ : PebbleConfig V P}
    {u v : V} (h : IsPebbleStep G f₁ f₂ u v) :
    IsPebbleStep H f₁ f₂ u v := ⟨hGH h.1, h.2⟩

/-- Pebble-relabeling equivariance of `SimpleGraph.IsPebbleStep` along `e : P ≃ P'`. -/
theorem IsPebbleStep.mapPebbles (e : P ≃ P') {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {u v : V} (h : IsPebbleStep G f₁ f₂ u v) :
    IsPebbleStep G (f₁.mapPebbles e) (f₂.mapPebbles e) u v := by
  obtain ⟨hadj, hu, hv, hfv, hfu, hrest⟩ := h
  refine ⟨hadj, by simpa using hu, by simp [hv], congrArg (Option.map e) hfv, by simp [hfu], ?_⟩
  intro w hwu hwv
  exact congrArg (Option.map e) (hrest w hwu hwv)

/-- Constructive step validity: when `G.Adj u v`, `(f u).isSome`, and `f v = none`,
`f.moveStep u v` is a valid pebble step from `f` along `(u, v)`. -/
theorem isPebbleStep_moveStep [DecidableEq V] {G : SimpleGraph V} {f : PebbleConfig V P}
    {u v : V} (hadj : G.Adj u v) (hu : (f u).isSome) (hv : f v = none) :
    IsPebbleStep G f (f.moveStep u v) u v := by
  refine ⟨hadj, hu, hv, by simp, by simp [hv], fun w hwu hwv ↦ ?_⟩
  simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- Any valid pebble step `IsPebbleStep G f₁ f₂ u v` satisfies `f₂ = f₁.moveStep u v`. -/
theorem IsPebbleStep.eq_moveStep [DecidableEq V] {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} {u v : V} (h : IsPebbleStep G f₁ f₂ u v) :
    f₂ = f₁.moveStep u v :=
  h.eq_of_isPebbleStep (isPebbleStep_moveStep h.1 h.2.1 h.2.2.1)

/-- Characterization of `IsPebbleStep G f₁ f₂ u v` in terms of `PebbleConfig.moveStep`. -/
theorem isPebbleStep_iff_eq_moveStep [DecidableEq V] {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} {u v : V} :
    IsPebbleStep G f₁ f₂ u v ↔
      G.Adj u v ∧ (f₁ u).isSome ∧ f₁ v = none ∧ f₂ = f₁.moveStep u v :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.eq_moveStep⟩,
    fun ⟨hadj, hu, hv, hEq⟩ ↦ hEq ▸ isPebbleStep_moveStep hadj hu hv⟩

end PebbleStep

/-! ### Explicit Move Sequences, Reversal, Conjugation, and Subgraph Lifting -/

section MoveSeq

variable {V P P' : Type*}

/-- `IsPebbleMoveSeq G f₁ f₂ ms` asserts that the explicit ordered list of directed vertex pairs
`ms : List (V × V)` validly transforms configuration `f₁` into `f₂` step by step on `G`. -/
def IsPebbleMoveSeq (G : SimpleGraph V) :
    PebbleConfig V P → PebbleConfig V P → List (V × V) → Prop
  | f₁, f₂, [] => f₁ = f₂
  | f₁, f₂, m :: ms => ∃ f_mid, IsPebbleStep G f₁ f_mid m.1 m.2 ∧ IsPebbleMoveSeq G f_mid f₂ ms

@[simp, grind =]
lemma isPebbleMoveSeq_nil {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} :
    IsPebbleMoveSeq G f₁ f₂ [] ↔ f₁ = f₂ := by rfl

@[simp, grind =]
lemma isPebbleMoveSeq_cons {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {m : V × V}
    {ms : List (V × V)} :
    IsPebbleMoveSeq G f₁ f₂ (m :: ms) ↔
      ∃ f_mid, IsPebbleStep G f₁ f_mid m.1 m.2 ∧ IsPebbleMoveSeq G f_mid f₂ ms := by rfl

/-- A singleton move list `[m]` is valid from `f₁` to `f₂` if and only if `m` is a single legal
pebble step from `f₁` to `f₂`. -/
@[grind =]
theorem isPebbleMoveSeq_singleton {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {m : V × V} :
    IsPebbleMoveSeq G f₁ f₂ [m] ↔ IsPebbleStep G f₁ f₂ m.1 m.2 := by simp

/-- Wraps a single legal pebble step `IsPebbleStep G f₁ f₂ u v` as a one-element move sequence
`[(u, v)]`. -/
theorem IsPebbleMoveSeq.single {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V}
    (h : IsPebbleStep G f₁ f₂ u v) : IsPebbleMoveSeq G f₁ f₂ [(u, v)] := ⟨f₂, h, rfl⟩

/-- Concatenation of valid pebble move sequences on `G`. -/
theorem IsPebbleMoveSeq.append {G : SimpleGraph V} {f₁ f₂ f₃ : PebbleConfig V P}
    {ms₁ ms₂ : List (V × V)} (h₁ : IsPebbleMoveSeq G f₁ f₂ ms₁)
    (h₂ : IsPebbleMoveSeq G f₂ f₃ ms₂) :
    IsPebbleMoveSeq G f₁ f₃ (ms₁ ++ ms₂) := by
  induction ms₁ generalizing f₁ with
  | nil => rw [isPebbleMoveSeq_nil] at h₁; subst h₁; simpa using h₂
  | cons m ms₁ ih => obtain ⟨f_mid, hstep, hrest⟩ := h₁; exact ⟨f_mid, hstep, ih hrest⟩

/-- Splitting equivalence for `IsPebbleMoveSeq G` over `ms₁ ++ ms₂`. -/
theorem isPebbleMoveSeq_append {G : SimpleGraph V} {f₁ f₃ : PebbleConfig V P}
    {ms₁ ms₂ : List (V × V)} :
    IsPebbleMoveSeq G f₁ f₃ (ms₁ ++ ms₂) ↔
      ∃ f₂, IsPebbleMoveSeq G f₁ f₂ ms₁ ∧ IsPebbleMoveSeq G f₂ f₃ ms₂ := by
  induction ms₁ generalizing f₁ with
  | nil => simp
  | cons m ms₁ ih =>
    simp only [List.cons_append, isPebbleMoveSeq_cons, ih]
    exact ⟨fun ⟨f_mid, hstep, f₂, h₁, h₂⟩ ↦ ⟨f₂, ⟨f_mid, hstep, h₁⟩, h₂⟩,
      fun ⟨f₂, ⟨f_mid, hstep, h₁⟩, h₂⟩ ↦ ⟨f_mid, hstep, f₂, h₁, h₂⟩⟩

/-- Determinism of valid move sequences: `f₁` and `ms` uniquely determine `f₂`. -/
theorem IsPebbleMoveSeq.eq_of_isPebbleMoveSeq {G : SimpleGraph V}
    {f₁ f₂ f₂' : PebbleConfig V P} {ms : List (V × V)}
    (h : IsPebbleMoveSeq G f₁ f₂ ms) (h' : IsPebbleMoveSeq G f₁ f₂' ms) :
    f₂ = f₂' := by
  induction ms generalizing f₁ with
  | nil => exact h.symm.trans h'
  | cons m ms ih =>
    obtain ⟨f_mid, hstep, hrest⟩ := h
    obtain ⟨f_mid', hstep', hrest'⟩ := h'
    exact ih (hstep.eq_of_isPebbleStep hstep' ▸ hrest) hrest'

/-- On the edgeless graph `⊥`, only the empty move sequence is valid. -/
@[simp]
theorem bot_isPebbleMoveSeq_iff {f₁ f₂ : PebbleConfig V P} {ms : List (V × V)} :
    IsPebbleMoveSeq (⊥ : SimpleGraph V) f₁ f₂ ms ↔ ms = [] ∧ f₁ = f₂ := by
  cases ms <;> simp

/-- The edgeless graph `⊥` admits no non-empty valid pebble move sequence. -/
theorem not_bot_isPebbleMoveSeq_of_ne_nil {f₁ f₂ : PebbleConfig V P} {ms : List (V × V)}
    (hms : ms ≠ []) :
    ¬ IsPebbleMoveSeq (⊥ : SimpleGraph V) f₁ f₂ ms := by
  rw [bot_isPebbleMoveSeq_iff]
  exact fun h ↦ hms h.1

/-- Reverses an explicit pebble move sequence by swapping every directed vertex pair and reversing
the list order. -/
def reverseMoveSeq (ms : List (V × V)) : List (V × V) := (ms.map Prod.swap).reverse

lemma reverseMoveSeq_def (ms : List (V × V)) :
    reverseMoveSeq ms = (ms.map Prod.swap).reverse := by rfl

@[simp, grind =]
lemma reverseMoveSeq_nil : reverseMoveSeq ([] : List (V × V)) = [] := by rfl

@[grind =]
lemma reverseMoveSeq_singleton (m : V × V) : reverseMoveSeq [m] = [m.swap] := by rfl

@[simp, grind =]
lemma reverseMoveSeq_cons (m : V × V) (ms : List (V × V)) :
    reverseMoveSeq (m :: ms) = reverseMoveSeq ms ++ [m.swap] := by simp [reverseMoveSeq]

@[simp, grind =]
lemma reverseMoveSeq_append (ms₁ ms₂ : List (V × V)) :
    reverseMoveSeq (ms₁ ++ ms₂) = reverseMoveSeq ms₂ ++ reverseMoveSeq ms₁ := by
  simp [reverseMoveSeq]

/-- Reversing a move sequence preserves its length. -/
@[simp, grind =]
theorem length_reverseMoveSeq (ms : List (V × V)) :
    (reverseMoveSeq ms).length = ms.length := by simp [reverseMoveSeq]

/-- Reversing a move sequence twice recovers the original sequence. -/
@[simp, grind =]
theorem reverseMoveSeq_reverseMoveSeq (ms : List (V × V)) :
    reverseMoveSeq (reverseMoveSeq ms) = ms := by
  simp [reverseMoveSeq, List.map_reverse, Function.comp_def]

/-- Reversal of valid pebble move sequences: if `ms` transforms `f₁` into `f₂`, then
`reverseMoveSeq ms` transforms `f₂` back into `f₁`. -/
theorem IsPebbleMoveSeq.reverse {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} (h : IsPebbleMoveSeq G f₁ f₂ ms) :
    IsPebbleMoveSeq G f₂ f₁ (reverseMoveSeq ms) := by
  induction ms generalizing f₁ with
  | nil => rw [isPebbleMoveSeq_nil] at h; subst h; simp
  | cons m ms ih =>
    obtain ⟨f_mid, hstep, hrest⟩ := h
    rw [reverseMoveSeq_cons]
    exact (ih hrest).append (.single hstep.symm)

@[simp]
theorem isPebbleMoveSeq_reverseMoveSeq_iff {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} :
    IsPebbleMoveSeq G f₂ f₁ (reverseMoveSeq ms) ↔ IsPebbleMoveSeq G f₁ f₂ ms :=
  ⟨fun h ↦ by simpa using h.reverse, IsPebbleMoveSeq.reverse⟩

/-- Monotonicity of valid move sequences with respect to subgraph inclusion `G ≤ H`. -/
theorem IsPebbleMoveSeq.mono {G H : SimpleGraph V} (hGH : G ≤ H) {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} (h : IsPebbleMoveSeq G f₁ f₂ ms) :
    IsPebbleMoveSeq H f₁ f₂ ms := by
  induction ms generalizing f₁ with
  | nil => exact h
  | cons m ms ih =>
    obtain ⟨f_mid, hstep, hrest⟩ := h
    exact ⟨f_mid, hstep.mono hGH, ih hrest⟩

/-- Pebble-relabeling equivariance: relabeling pebbles via `e : P ≃ P'` preserves the validity of
the exact same vertex move list `ms`. -/
theorem IsPebbleMoveSeq.mapPebbles (e : P ≃ P') {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} (h : IsPebbleMoveSeq G f₁ f₂ ms) :
    IsPebbleMoveSeq G (f₁.mapPebbles e) (f₂.mapPebbles e) ms := by
  induction ms generalizing f₁ with
  | nil => rw [isPebbleMoveSeq_nil] at h; subst h; rfl
  | cons m ms ih =>
    obtain ⟨f_mid, hstep, hrest⟩ := h
    exact ⟨f_mid.mapPebbles e, hstep.mapPebbles e, ih hrest⟩

@[simp]
theorem isPebbleMoveSeq_mapPebbles_iff (e : P ≃ P') {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} {ms : List (V × V)} :
    IsPebbleMoveSeq G (f₁.mapPebbles e) (f₂.mapPebbles e) ms ↔ IsPebbleMoveSeq G f₁ f₂ ms :=
  ⟨fun h ↦ by simpa using h.mapPebbles e.symm, IsPebbleMoveSeq.mapPebbles e⟩

/-- Move-sequence conjugation for permuting pebbles: if `ms` transforms `f` into `f'` and `ms_mid`
realizes a pebble permutation `σ : Equiv.Perm P` at `f'`, then `ms ++ ms_mid ++ reverseMoveSeq ms`
realizes the same pebble permutation `σ` at `f`. -/
theorem IsPebbleMoveSeq.conjugate_mapPebbles {G : SimpleGraph V} {f f' : PebbleConfig V P}
    {σ : Equiv.Perm P} {ms ms_mid : List (V × V)} (h : IsPebbleMoveSeq G f f' ms)
    (h_mid : IsPebbleMoveSeq G f' (f'.mapPebbles σ) ms_mid) :
    IsPebbleMoveSeq G f (f.mapPebbles σ) (ms ++ ms_mid ++ reverseMoveSeq ms) :=
  (h.append h_mid).append (h.reverse.mapPebbles σ)

/-- Exact length formula `2 * ms.length + ms_mid.length` for a conjugated move sequence
`ms ++ ms_mid ++ reverseMoveSeq ms`. -/
@[grind =]
theorem length_conjugate_moveSeq (ms ms_mid : List (V × V)) :
    (ms ++ ms_mid ++ reverseMoveSeq ms).length = 2 * ms.length + ms_mid.length := by
  simp only [List.length_append, length_reverseMoveSeq]; omega

/-- Two-pebble swap specialization of move-sequence conjugation: if `ms` transforms `f` into `f'`
and `ms_mid` swaps pebbles `p` and `q` in `f'`, then `ms ++ ms_mid ++ reverseMoveSeq ms` swaps `p`
and `q` in `f` in `2 * ms.length + ms_mid.length` moves. -/
theorem IsPebbleMoveSeq.conjugate_swapPebbles [DecidableEq P] {G : SimpleGraph V}
    {f f' : PebbleConfig V P} {p q : P} {ms ms_mid : List (V × V)}
    (h : IsPebbleMoveSeq G f f' ms)
    (h_mid : IsPebbleMoveSeq G f' (f'.swapPebbles p q) ms_mid) :
    IsPebbleMoveSeq G f (f.swapPebbles p q) (ms ++ ms_mid ++ reverseMoveSeq ms) :=
  h.conjugate_mapPebbles h_mid

private lemma isPebbleStep_liftSubgraph {G : SimpleGraph V} (f : PebbleConfig V P) (S : Set V)
    {g₁ g₂ : PebbleConfig S (f.ActivePebble S)} {u v : S}
    (h : IsPebbleStep (G.induce S) g₁ g₂ u v) :
    IsPebbleStep G (f.liftSubgraph S g₁) (f.liftSubgraph S g₂) u.1 v.1 := by
  obtain ⟨hadj, hu, hv, hgv, hgu, hrest⟩ := h
  refine ⟨hadj, ?_, ?_, ?_, ?_, fun w hwu hwv ↦ ?_⟩
  · rw [f.liftSubgraph_apply_mem S g₁ u.2, Option.isSome_map]; exact hu
  · rw [f.liftSubgraph_apply_mem S g₁ v.2, hv, Option.map_none]
  · rw [f.liftSubgraph_apply_mem S g₂ v.2, f.liftSubgraph_apply_mem S g₁ u.2, hgv]
  · rw [f.liftSubgraph_apply_mem S g₂ u.2, hgu, Option.map_none]
  · by_cases hws : w ∈ S
    · rw [f.liftSubgraph_apply_mem S g₂ hws, f.liftSubgraph_apply_mem S g₁ hws,
        hrest ⟨w, hws⟩ (fun hEq ↦ hwu (congrArg Subtype.val hEq))
          (fun hEq ↦ hwv (congrArg Subtype.val hEq))]
    · rw [f.liftSubgraph_apply_notMem S g₂ hws, f.liftSubgraph_apply_notMem S g₁ hws]

private lemma isPebbleMoveSeq_liftSubgraph_aux {G : SimpleGraph V} (f : PebbleConfig V P)
    (S : Set V) {g₁ g₂ : PebbleConfig S (f.ActivePebble S)} {ms_S : List (S × S)}
    (h : IsPebbleMoveSeq (G.induce S) g₁ g₂ ms_S) :
    IsPebbleMoveSeq G (f.liftSubgraph S g₁) (f.liftSubgraph S g₂)
      (ms_S.map (Prod.map Subtype.val Subtype.val)) := by
  induction ms_S generalizing g₁ with
  | nil => rw [isPebbleMoveSeq_nil] at h; subst h; rfl
  | cons m ms_S ih =>
    obtain ⟨g_mid, hstep, hrest⟩ := h
    exact ⟨f.liftSubgraph S g_mid, isPebbleStep_liftSubgraph f S hstep, ih hrest⟩

/-- Induced-subgraph zoom: any valid move sequence `ms_S` on `G.induce S` starting at
`f.restrictSubgraph S` and ending at `g_S` lifts to `G` via
`ms_S.map (Prod.map Subtype.val Subtype.val)` of the exact same length `ms_S.length`, ending at
`f.liftSubgraph S g_S` (agreeing with `g_S` on `S` and leaving all vertices outside `S` unchanged).
-/
theorem IsPebbleMoveSeq.liftSubgraph {G : SimpleGraph V} {f : PebbleConfig V P} {S : Set V}
    {g_S : PebbleConfig S (f.ActivePebble S)} {ms_S : List (S × S)}
    (h : IsPebbleMoveSeq (G.induce S) (f.restrictSubgraph S) g_S ms_S) :
    IsPebbleMoveSeq G f (f.liftSubgraph S g_S)
      (ms_S.map (Prod.map Subtype.val Subtype.val)) := by
  simpa using isPebbleMoveSeq_liftSubgraph_aux f S h

end MoveSeq

/-! ### Reachability, Transitivity, Feasibility, and Minimum Move Distance -/

section ReachabilityAndDist

variable {V P P' : Type*}

/-- Configuration `f₂` is reachable from `f₁` on `G` if some valid move sequence on `G` transforms
`f₁` into `f₂`. -/
def PebbleReachable (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) : Prop :=
  ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms

lemma pebbleReachable_def (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) :
    PebbleReachable G f₁ f₂ = ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms := by rfl

lemma pebbleReachable_iff {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} :
    PebbleReachable G f₁ f₂ ↔ ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms := by rfl

/-- Every pebble configuration is reachable from itself in zero moves. -/
@[refl, simp]
theorem PebbleReachable.refl {G : SimpleGraph V} (f : PebbleConfig V P) :
    PebbleReachable G f f := ⟨[], rfl⟩

/-- A single legal pebble step implies pebble reachability. -/
theorem IsPebbleStep.pebbleReachable {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} {u v : V}
    (h : IsPebbleStep G f₁ f₂ u v) : PebbleReachable G f₁ f₂ := ⟨[(u, v)], .single h⟩

/-- A valid move sequence witnesses pebble reachability. -/
theorem IsPebbleMoveSeq.pebbleReachable {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} (h : IsPebbleMoveSeq G f₁ f₂ ms) : PebbleReachable G f₁ f₂ := ⟨ms, h⟩

/-- Symmetry of pebble reachability via move-sequence reversal. -/
@[symm]
theorem PebbleReachable.symm {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    (h : PebbleReachable G f₁ f₂) : PebbleReachable G f₂ f₁ :=
  let ⟨ms, hms⟩ := h; ⟨reverseMoveSeq ms, hms.reverse⟩

/-- Symmetry equivalence for `SimpleGraph.PebbleReachable`. -/
theorem pebbleReachable_comm {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P} :
    PebbleReachable G f₁ f₂ ↔ PebbleReachable G f₂ f₁ :=
  ⟨PebbleReachable.symm, PebbleReachable.symm⟩

/-- Transitivity of pebble reachability via move-sequence concatenation. -/
@[trans]
theorem PebbleReachable.trans {G : SimpleGraph V} {f₁ f₂ f₃ : PebbleConfig V P}
    (h₁₂ : PebbleReachable G f₁ f₂) (h₂₃ : PebbleReachable G f₂ f₃) :
    PebbleReachable G f₁ f₃ :=
  let ⟨ms₁, hms₁⟩ := h₁₂; let ⟨ms₂, hms₂⟩ := h₂₃; ⟨ms₁ ++ ms₂, hms₁.append hms₂⟩

/-- `PebbleReachable G` is an equivalence relation on `PebbleConfig V P`. -/
theorem equivalence_pebbleReachable (G : SimpleGraph V) :
    Equivalence (PebbleReachable G (P := P)) :=
  ⟨PebbleReachable.refl, PebbleReachable.symm, PebbleReachable.trans⟩

/-- On the edgeless graph `⊥`, pebble reachability reduces to configuration equality. -/
@[simp]
theorem bot_pebbleReachable_iff {f₁ f₂ : PebbleConfig V P} :
    PebbleReachable (⊥ : SimpleGraph V) f₁ f₂ ↔ f₁ = f₂ :=
  ⟨fun ⟨_, hms⟩ ↦ (bot_isPebbleMoveSeq_iff.mp hms).2, fun h ↦ h ▸ .refl f₁⟩

/-- Monotonicity of pebble reachability with respect to subgraph inclusion `G ≤ H`. -/
theorem PebbleReachable.mono {G H : SimpleGraph V} (hGH : G ≤ H)
    {f₁ f₂ : PebbleConfig V P} (h : PebbleReachable G f₁ f₂) : PebbleReachable H f₁ f₂ :=
  let ⟨ms, hms⟩ := h; ⟨ms, hms.mono hGH⟩

/-- Pebble-relabeling equivariance of `SimpleGraph.PebbleReachable`. -/
theorem PebbleReachable.mapPebbles (e : P ≃ P') {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} (h : PebbleReachable G f₁ f₂) :
    PebbleReachable G (f₁.mapPebbles e) (f₂.mapPebbles e) :=
  let ⟨ms, hms⟩ := h; ⟨ms, hms.mapPebbles e⟩

@[simp]
theorem pebbleReachable_mapPebbles_iff (e : P ≃ P') {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} :
    PebbleReachable G (f₁.mapPebbles e) (f₂.mapPebbles e) ↔ PebbleReachable G f₁ f₂ :=
  ⟨fun h ↦ by simpa using h.mapPebbles e.symm, PebbleReachable.mapPebbles e⟩

/-- Reachability of induced-subgraph lifted configurations. -/
theorem PebbleReachable.liftSubgraph {G : SimpleGraph V} {f : PebbleConfig V P} {S : Set V}
    {g_S : PebbleConfig S (f.ActivePebble S)}
    (h : PebbleReachable (G.induce S) (f.restrictSubgraph S) g_S) :
    PebbleReachable G f (f.liftSubgraph S g_S) :=
  let ⟨_, hms⟩ := h; hms.liftSubgraph.pebbleReachable

/-- `IsPebbleTransitive G P` asserts that from every configuration `f : PebbleConfig V P`, any
chosen pebble `p : P` can be moved to any target vertex `v : V` by a valid move sequence on `G`. -/
def IsPebbleTransitive (G : SimpleGraph V) (P : Type*) : Prop :=
  ∀ (f : PebbleConfig V P) (p : P) (v : V),
    ∃ g : PebbleConfig V P, PebbleReachable G f g ∧ g v = some p

lemma isPebbleTransitive_def (G : SimpleGraph V) (P : Type*) :
    IsPebbleTransitive G P =
      (∀ (f : PebbleConfig V P) (p : P) (v : V),
        ∃ g : PebbleConfig V P, PebbleReachable G f g ∧ g v = some p) := by rfl

lemma isPebbleTransitive_iff {G : SimpleGraph V} {P : Type*} :
    IsPebbleTransitive G P ↔
      ∀ (f : PebbleConfig V P) (p : P) (v : V),
        ∃ g : PebbleConfig V P, PebbleReachable G f g ∧ g v = some p := by rfl

/-- Monotonicity of pebble transitivity under subgraph inclusion `G ≤ H`. -/
theorem IsPebbleTransitive.mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : IsPebbleTransitive G P) : IsPebbleTransitive H P :=
  fun f p v ↦ let ⟨g, hfg, hgv⟩ := h f p v; ⟨g, hfg.mono hGH, hgv⟩

/-- `IsPebbleFeasible G P` asserts that all configurations in `PebbleConfig V P` are mutually
reachable on `G`. -/
def IsPebbleFeasible (G : SimpleGraph V) (P : Type*) : Prop :=
  ∀ f₁ f₂ : PebbleConfig V P, PebbleReachable G f₁ f₂

lemma isPebbleFeasible_def (G : SimpleGraph V) (P : Type*) :
    IsPebbleFeasible G P = ∀ f₁ f₂ : PebbleConfig V P, PebbleReachable G f₁ f₂ := by rfl

lemma isPebbleFeasible_iff {G : SimpleGraph V} {P : Type*} :
    IsPebbleFeasible G P ↔ ∀ f₁ f₂ : PebbleConfig V P, PebbleReachable G f₁ f₂ := by rfl

/-- Monotonicity of pebble feasibility under subgraph inclusion `G ≤ H`. -/
theorem IsPebbleFeasible.mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : IsPebbleFeasible G P) : IsPebbleFeasible H P :=
  fun f₁ f₂ ↦ (h f₁ f₂).mono hGH

/-- Any feasible pebble puzzle `(G, P)` is automatically pebble-transitive. -/
theorem IsPebbleFeasible.isPebbleTransitive {G : SimpleGraph V} (h : IsPebbleFeasible G P) :
    IsPebbleTransitive G P := by
  classical
  exact fun f p v ↦ ⟨f.moveStep v (f.pos p), h f _, by simp⟩

/-- Minimum length of a valid pebble move sequence transforming `f₁` into `f₂` on `G` (defaulting
to `0` when `f₂` is unreachable from `f₁`; guarded on reachable pairs by
`PebbleReachable.exists_isPebbleMoveSeq_length_eq_minMoveDist`). -/
noncomputable def minMoveDist (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) : ℕ :=
  sInf {m : ℕ | ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms ∧ ms.length = m}

lemma minMoveDist_def (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) :
    minMoveDist G f₁ f₂ =
      sInf {m : ℕ | ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms ∧ ms.length = m} := by rfl

/-- Every valid move sequence from `f₁` to `f₂` has length at least `minMoveDist G f₁ f₂`. -/
theorem IsPebbleMoveSeq.minMoveDist_le {G : SimpleGraph V} {f₁ f₂ : PebbleConfig V P}
    {ms : List (V × V)} (h : IsPebbleMoveSeq G f₁ f₂ ms) :
    minMoveDist G f₁ f₂ ≤ ms.length :=
  Nat.sInf_le ⟨ms, h, rfl⟩

/-- When `f₂` is reachable from `f₁`, the minimum move distance is attained by an explicit valid
move sequence of length `minMoveDist G f₁ f₂`. -/
theorem PebbleReachable.exists_isPebbleMoveSeq_length_eq_minMoveDist {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} (h : PebbleReachable G f₁ f₂) :
    ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms ∧ ms.length = minMoveDist G f₁ f₂ := by
  obtain ⟨ms, hms⟩ := h
  have hne : {m : ℕ | ∃ ms : List (V × V), IsPebbleMoveSeq G f₁ f₂ ms ∧ ms.length = m}.Nonempty :=
    ⟨ms.length, ms, hms, rfl⟩
  exact Nat.sInf_mem hne

/-- The minimum move distance from any configuration to itself is `0`. -/
@[simp, grind =]
theorem minMoveDist_self (G : SimpleGraph V) (f : PebbleConfig V P) :
    minMoveDist G f f = 0 :=
  Nat.eq_zero_of_le_zero ((isPebbleMoveSeq_nil.mpr rfl).minMoveDist_le)

/-- For reachable configurations, `minMoveDist G f₁ f₂ = 0` holds if and only if `f₁ = f₂`. -/
theorem PebbleReachable.minMoveDist_eq_zero_iff {G : SimpleGraph V}
    {f₁ f₂ : PebbleConfig V P} (h : PebbleReachable G f₁ f₂) :
    minMoveDist G f₁ f₂ = 0 ↔ f₁ = f₂ := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ minMoveDist_self G f₁⟩
  obtain ⟨ms, hms, hlen⟩ := h.exists_isPebbleMoveSeq_length_eq_minMoveDist
  rw [h0, List.length_eq_zero_iff] at hlen
  subst hlen
  exact hms

/-- Symmetry of minimum move distance on `G`. -/
theorem minMoveDist_comm (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) :
    minMoveDist G f₁ f₂ = minMoveDist G f₂ f₁ := by
  rw [minMoveDist_def, minMoveDist_def]
  congr 1
  ext m
  exact ⟨fun ⟨ms, hms, hlen⟩ ↦
      ⟨reverseMoveSeq ms, hms.reverse, (length_reverseMoveSeq ms).trans hlen⟩,
    fun ⟨ms, hms, hlen⟩ ↦
      ⟨reverseMoveSeq ms, hms.reverse, (length_reverseMoveSeq ms).trans hlen⟩⟩

/-- Triangle inequality for minimum move distance along reachable configurations on `G`. -/
theorem PebbleReachable.minMoveDist_triangle {G : SimpleGraph V}
    {f₁ f₂ f₃ : PebbleConfig V P} (h₁₂ : PebbleReachable G f₁ f₂)
    (h₂₃ : PebbleReachable G f₂ f₃) :
    minMoveDist G f₁ f₃ ≤ minMoveDist G f₁ f₂ + minMoveDist G f₂ f₃ := by
  obtain ⟨ms₁, hms₁, hlen₁⟩ := h₁₂.exists_isPebbleMoveSeq_length_eq_minMoveDist
  obtain ⟨ms₂, hms₂, hlen₂⟩ := h₂₃.exists_isPebbleMoveSeq_length_eq_minMoveDist
  calc
    minMoveDist G f₁ f₃ ≤ (ms₁ ++ ms₂).length := (hms₁.append hms₂).minMoveDist_le
    _ = minMoveDist G f₁ f₂ + minMoveDist G f₂ f₃ := by
      rw [List.length_append, hlen₁, hlen₂]

/-- Pebble relabeling preserves minimum move distance. -/
@[simp]
theorem minMoveDist_mapPebbles (e : P ≃ P') (G : SimpleGraph V) (f₁ f₂ : PebbleConfig V P) :
    minMoveDist G (f₁.mapPebbles e) (f₂.mapPebbles e) = minMoveDist G f₁ f₂ := by
  simp only [minMoveDist_def, isPebbleMoveSeq_mapPebbles_iff]

end ReachabilityAndDist

/-! ### Bridge from Sliding-Puzzle Configurations -/

section SlidingBridge

variable {V P : Type*}

/-- Converts a bijection `C : V ≃ P ⊕ Fin (q + 1)` (identifying `P` with pebbles and `Fin (q + 1)`
with blank labels) into a pebble configuration `PebbleConfig V P` by projecting onto `Sum.inl`. -/
def pebbleConfigOfSumEquiv {q : ℕ} (C : V ≃ P ⊕ Fin (q + 1)) : PebbleConfig V P where
  toFun v := (C v).getLeft?
  existsUnique_eq_some p := by
    refine ⟨C.symm (Sum.inl p), by simp, fun w hw ↦ C.eq_symm_apply.mpr ?_⟩
    dsimp only at hw
    cases hCw : C w with
    | inl p' =>
      rw [hCw, Sum.getLeft?_inl, Option.some.injEq] at hw
      exact congrArg Sum.inl hw
    | inr k =>
      rw [hCw, Sum.getLeft?_inr] at hw
      cases hw

lemma pebbleConfigOfSumEquiv_def {q : ℕ} (C : V ≃ P ⊕ Fin (q + 1)) (v : V) :
    pebbleConfigOfSumEquiv C v = (C v).getLeft? := by rfl

@[simp, grind =]
lemma pebbleConfigOfSumEquiv_apply {q : ℕ} (C : V ≃ P ⊕ Fin (q + 1)) (v : V) :
    pebbleConfigOfSumEquiv C v = (C v).getLeft? := by rfl

@[simp, grind =]
lemma pos_pebbleConfigOfSumEquiv {q : ℕ} (C : V ≃ P ⊕ Fin (q + 1)) (p : P) :
    (pebbleConfigOfSumEquiv C).pos p = C.symm (Sum.inl p) := by
  rw [← PebbleConfig.eq_some_iff_pos_eq, pebbleConfigOfSumEquiv_apply, C.apply_symm_apply,
    Sum.getLeft?_inl]

end SlidingBridge

/-! ### Six-Move Claw Transposition Primitives and Concrete Witnesses -/

section ClawSwap

variable {V P : Type*}

/-- Explicit 6-move sequence transposing two pebbles located at arms `a₁` and `a₂` of a claw
centered at `c` with unoccupied vertices `c` and `a₃`. -/
def clawArmSwapMoves (c a₁ a₂ a₃ : V) : List (V × V) :=
  [(a₁, c), (c, a₃), (a₂, c), (c, a₁), (a₃, c), (c, a₂)]

lemma clawArmSwapMoves_def (c a₁ a₂ a₃ : V) :
    clawArmSwapMoves c a₁ a₂ a₃ = [(a₁, c), (c, a₃), (a₂, c), (c, a₁), (a₃, c), (c, a₂)] := by rfl

@[simp, grind =]
lemma length_clawArmSwapMoves (c a₁ a₂ a₃ : V) :
    (clawArmSwapMoves c a₁ a₂ a₃).length = 6 := by rfl

/-- Explicit 6-move sequence transposing two pebbles located at arm `a₁` and center `c` of a claw
centered at `c` with unoccupied arms `a₂` and `a₃`. -/
def clawCenterSwapMoves (c a₁ a₂ a₃ : V) : List (V × V) :=
  [(c, a₂), (a₁, c), (c, a₃), (a₂, c), (c, a₁), (a₃, c)]

lemma clawCenterSwapMoves_def (c a₁ a₂ a₃ : V) :
    clawCenterSwapMoves c a₁ a₂ a₃ = [(c, a₂), (a₁, c), (c, a₃), (a₂, c), (c, a₁), (a₃, c)] := by
      rfl

@[simp, grind =]
lemma length_clawCenterSwapMoves (c a₁ a₂ a₃ : V) :
    (clawCenterSwapMoves c a₁ a₂ a₃).length = 6 := by rfl

private lemma isPebbleMoveSeq_cons_moveStep [DecidableEq V] {G : SimpleGraph V}
    {f f_end : PebbleConfig V P} {u v : V} {ms : List (V × V)}
    (hadj : G.Adj u v) (hu : (f u).isSome) (hv : f v = none)
    (hms : IsPebbleMoveSeq G (f.moveStep u v) f_end ms) :
    IsPebbleMoveSeq G f f_end ((u, v) :: ms) :=
  ⟨f.moveStep u v, isPebbleStep_moveStep hadj hu hv, hms⟩

private lemma isPebbleMoveSeq_clawFiveMoves [DecidableEq V] [DecidableEq P] {G : SimpleGraph V}
    {f : PebbleConfig V P} {c a₁ a₂ a₃ : V} {p₁ p₂ : P}
    (hc₁ : G.Adj c a₁) (hc₂ : G.Adj c a₂) (hc₃ : G.Adj c a₃)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : f a₁ = some p₁) (ha₂ : f a₂ = some p₂) (hc : f c = none) (ha₃ : f a₃ = none) :
    IsPebbleMoveSeq G f ((f.swapPebbles p₁ p₂).moveStep a₂ c)
      [(a₁, c), (c, a₃), (a₂, c), (c, a₁), (a₃, c)] := by
  have hca₁ : c ≠ a₁ := hc₁.ne
  have hca₂ : c ≠ a₂ := hc₂.ne
  have hca₃ : c ≠ a₃ := hc₃.ne
  refine isPebbleMoveSeq_cons_moveStep hc₁.symm (by simp [ha₁]) hc ?_
  refine isPebbleMoveSeq_cons_moveStep hc₃ (by simp [ha₁])
    (by simp [Equiv.swap_apply_of_ne_of_ne h₁₃.symm hca₃.symm, ha₃]) ?_
  refine isPebbleMoveSeq_cons_moveStep hc₂.symm
    (by simp [Equiv.swap_apply_of_ne_of_ne hca₂.symm h₂₃,
      Equiv.swap_apply_of_ne_of_ne h₁₂.symm hca₂.symm, ha₂])
    (by simp [Equiv.swap_apply_of_ne_of_ne h₁₃.symm hca₃.symm, ha₃]) ?_
  refine isPebbleMoveSeq_cons_moveStep hc₁
    (by simp [Equiv.swap_apply_of_ne_of_ne hca₂.symm h₂₃,
      Equiv.swap_apply_of_ne_of_ne h₁₂.symm hca₂.symm, ha₂])
    (by simp [Equiv.swap_apply_of_ne_of_ne h₁₂ hca₁.symm,
      Equiv.swap_apply_of_ne_of_ne hca₁.symm h₁₃, hc]) ?_
  refine isPebbleMoveSeq_cons_moveStep hc₃.symm
    (by simp [Equiv.swap_apply_of_ne_of_ne hca₃.symm h₁₃.symm,
      Equiv.swap_apply_of_ne_of_ne h₂₃.symm hca₃.symm, ha₁])
    (by simp [Equiv.swap_apply_of_ne_of_ne h₁₂ hca₁.symm,
      Equiv.swap_apply_of_ne_of_ne hca₁.symm h₁₃, hc]) ?_
  rw [isPebbleMoveSeq_nil]
  ext1 w
  by_cases hwc : w = c
  · subst hwc
    simp only [PebbleConfig.moveStep_apply, PebbleConfig.swapPebbles_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca₃.symm h₁₃.symm,
      Equiv.swap_apply_of_ne_of_ne h₂₃.symm hca₃.symm, ha₁, ha₂, Option.map_some]
  · by_cases hw₁ : w = a₁
    · subst hw₁
      simp only [PebbleConfig.moveStep_apply, PebbleConfig.swapPebbles_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h₁₃ hca₁.symm,
        Equiv.swap_apply_of_ne_of_ne hca₂.symm h₂₃,
        Equiv.swap_apply_of_ne_of_ne h₁₂.symm hca₂.symm,
        Equiv.swap_apply_of_ne_of_ne h₁₂ hca₁.symm, ha₁, ha₂, Option.map_some]
    · by_cases hw₂ : w = a₂
      · subst hw₂
        simp only [PebbleConfig.moveStep_apply, PebbleConfig.swapPebbles_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h₂₃ hca₂.symm,
          Equiv.swap_apply_of_ne_of_ne hca₂.symm h₁₂.symm,
          Equiv.swap_apply_of_ne_of_ne h₁₃.symm hca₃.symm, ha₃, hc, Option.map_none]
      · by_cases hw₃ : w = a₃
        · subst hw₃
          simp only [PebbleConfig.moveStep_apply, PebbleConfig.swapPebbles_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h₁₂ hca₁.symm,
            Equiv.swap_apply_of_ne_of_ne hca₁.symm h₁₃,
            Equiv.swap_apply_of_ne_of_ne h₂₃.symm hca₃.symm, hc, ha₃, Option.map_none]
        · have hpos₁ : w ≠ f.pos p₁ := fun h ↦
            hw₁ (h.trans (PebbleConfig.eq_some_iff_pos_eq.mp ha₁))
          have hpos₂ : w ≠ f.pos p₂ := fun h ↦
            hw₂ (h.trans (PebbleConfig.eq_some_iff_pos_eq.mp ha₂))
          simp only [PebbleConfig.moveStep_apply, Equiv.swap_apply_of_ne_of_ne hw₃ hwc,
            Equiv.swap_apply_of_ne_of_ne hwc hw₁, Equiv.swap_apply_of_ne_of_ne hw₂ hwc,
            Equiv.swap_apply_of_ne_of_ne hwc hw₃, Equiv.swap_apply_of_ne_of_ne hw₁ hwc,
            f.swapPebbles_apply_of_ne_pos hpos₁ hpos₂]

/-- Claw arm-swap primitive: on a claw centered at `c` with pairwise distinct neighbors
`a₁, a₂, a₃`, if `f a₁ = some p₁`, `f a₂ = some p₂`, `f c = none`, and `f a₃ = none`, then
`clawArmSwapMoves c a₁ a₂ a₃` validly transforms `f` into `f.swapPebbles p₁ p₂` in 6 moves. -/
theorem isPebbleMoveSeq_clawArmSwapMoves [DecidableEq P] {G : SimpleGraph V}
    {f : PebbleConfig V P} {c a₁ a₂ a₃ : V} {p₁ p₂ : P}
    (hc₁ : G.Adj c a₁) (hc₂ : G.Adj c a₂) (hc₃ : G.Adj c a₃)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : f a₁ = some p₁) (ha₂ : f a₂ = some p₂) (hc : f c = none) (ha₃ : f a₃ = none) :
    IsPebbleMoveSeq G f (f.swapPebbles p₁ p₂) (clawArmSwapMoves c a₁ a₂ a₃) := by
  classical
  have h5 := isPebbleMoveSeq_clawFiveMoves hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ ha₁ ha₂ hc ha₃
  have h6 : IsPebbleStep G ((f.swapPebbles p₁ p₂).moveStep a₂ c) (f.swapPebbles p₁ p₂) c a₂ := by
    have hstep := isPebbleStep_moveStep (f := (f.swapPebbles p₁ p₂).moveStep a₂ c) hc₂
      (by simp [ha₂]) (by simp [hc])
    rwa [PebbleConfig.moveStep_comm _ c a₂, PebbleConfig.moveStep_moveStep] at hstep
  exact h5.append (.single h6)

/-- Claw center-swap primitive: on a claw centered at `c` with pairwise distinct neighbors
`a₁, a₂, a₃`, if `f a₁ = some p₁`, `f c = some p₂`, `f a₂ = none`, and `f a₃ = none`, then
`clawCenterSwapMoves c a₁ a₂ a₃` validly transforms `f` into `f.swapPebbles p₁ p₂` in 6 moves. -/
theorem isPebbleMoveSeq_clawCenterSwapMoves [DecidableEq P] {G : SimpleGraph V}
    {f : PebbleConfig V P} {c a₁ a₂ a₃ : V} {p₁ p₂ : P}
    (hc₁ : G.Adj c a₁) (hc₂ : G.Adj c a₂) (hc₃ : G.Adj c a₃)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : f a₁ = some p₁) (hc : f c = some p₂) (ha₂ : f a₂ = none) (ha₃ : f a₃ = none) :
    IsPebbleMoveSeq G f (f.swapPebbles p₁ p₂) (clawCenterSwapMoves c a₁ a₂ a₃) := by
  classical
  refine isPebbleMoveSeq_cons_moveStep hc₂ (by simp [hc]) ha₂ ?_
  have h5 := isPebbleMoveSeq_clawFiveMoves (f := f.moveStep c a₂) (p₁ := p₁) (p₂ := p₂)
    hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃
    (by simp [Equiv.swap_apply_of_ne_of_ne hc₁.ne.symm h₁₂, ha₁])
    (by simp [hc])
    (by simp [ha₂])
    (by simp [Equiv.swap_apply_of_ne_of_ne hc₃.ne.symm h₂₃.symm, ha₃])
  have hcancel : ((f.moveStep c a₂).swapPebbles p₁ p₂).moveStep a₂ c = f.swapPebbles p₁ p₂ := by
    rw [PebbleConfig.swapPebbles_def, PebbleConfig.mapPebbles_moveStep,
      ← PebbleConfig.swapPebbles_def, PebbleConfig.moveStep_comm _ a₂ c,
      PebbleConfig.moveStep_moveStep]
  rwa [hcancel] at h5

/-- Concrete initial 2-pebble configuration on `Fin 4` placing pebble `0` at leaf `0` and pebble
`1` at leaf `1`, leaving leaf `2` and center `3` unoccupied. -/
private def starClawInitConfig : PebbleConfig (Fin 4) (Fin 2) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
    | 3 => none
  existsUnique_eq_some p := by
    unfold ExistsUnique
    revert p
    decide

/-- Non-vacuity and sharpness witness on `starGraph (3 : Fin 4)` with `P = Fin 2`:
`clawArmSwapMoves 3 0 1 2` validly transforms `starClawInitConfig` into the distinct swapped
configuration `starClawInitConfig.swapPebbles 0 1` in 6 moves, whereas the edgeless graph `⊥`
admits no non-empty valid move sequence. -/
private theorem exists_starGraph_clawArmSwapMoves_witness :
    IsPebbleMoveSeq (starGraph (3 : Fin 4)) starClawInitConfig
      (starClawInitConfig.swapPebbles 0 1) (clawArmSwapMoves 3 0 1 2) ∧
    (clawArmSwapMoves (3 : Fin 4) 0 1 2).length = 6 ∧
    starClawInitConfig ≠ starClawInitConfig.swapPebbles 0 1 ∧
    ∀ (ms : List (Fin 4 × Fin 4)), ms ≠ [] →
      ∀ f₁ f₂ : PebbleConfig (Fin 4) (Fin 2),
        ¬ IsPebbleMoveSeq (⊥ : SimpleGraph (Fin 4)) f₁ f₂ ms := by
  refine ⟨?_, rfl, ?_, fun ms hms _ _ ↦ not_bot_isPebbleMoveSeq_of_ne_nil hms⟩
  · exact isPebbleMoveSeq_clawArmSwapMoves
      (starGraph_adj.mpr (by decide))
      (starGraph_adj.mpr (by decide))
      (starGraph_adj.mpr (by decide))
      (by decide) (by decide) (by decide) rfl rfl rfl rfl
  · intro hEq
    have h0 := DFunLike.congr_fun hEq 0
    revert h0
    decide

end ClawSwap

end CslibFrontier.SimpleGraph
