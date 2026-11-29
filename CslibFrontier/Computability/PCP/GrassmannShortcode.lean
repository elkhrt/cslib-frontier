module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grassmann and Degree-2 Shortcode Graphs over `𝔽₂`

This module develops the foundational graph-theoretic and algebraic-testing machinery relating
the binary Grassmann graph `𝒢(ℓ, n)` and the degree-2 Shortcode (rank-1 matrix) graph `𝒮_{ℓ, m}`
over `𝔽₂`:

- **Graphs**: `grassmannGraph ℓ n` on `ℓ`-dimensional subspaces of `𝔽₂ⁿ` (adjacent when their
  intersection has dimension `ℓ - 1`) and `shortcodeGraph ℓ m` on `ℓ × m` matrices over `𝔽₂`
  (adjacent when their difference has rank `1`).
- **Rank-1 structure and degree**: `rank_eq_one_iff_vecMulVec`, `vecMulVec_inj_of_ne_zero`,
  `shortcodeGraph_adj_iff_vecMulVec`, and the exact degree formula
  `card_neighbors_shortcodeGraph` (`(2^ℓ - 1) · (2^m - 1)`).
- **Basis-chart isomorphism**: for every ordered basis `B : BasisEquiv n`, the map
  `shortcodeToGrassmann` embeds `Mat_{ℓ, n - ℓ}(𝔽₂)` bijectively onto the full-projection subset
  `fullProjSet hℓn B ⊆ GrassmannVertex ℓ n`, satisfying the intersection-rank identity
  `finrank_inf_shortcodeToGrassmann_add_rank` and the induced graph isomorphism
  `shortcodeToGrassmann_adj_iff`.
- **Consistency tests**: completeness of the Grassmann linear-agreement test
  (`grassmann_completeness`) and the degree-2 Shortcode 2-to-2 test (`shortcode_completeness`),
  together with the linear-shift averaging reduction from 2-to-2 consistency to unique consistency
  (`exists_shift_shortcodeUniqueTestProb_ge_half`).
-/

namespace CslibFrontier.Computability.PCP.GrassmannShortcode

open scoped Matrix

private lemma zmod_two_neg_eq_self (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

/-! ### 1. Core Definitions -/

/-- A vertex of the binary Grassmann graph `𝒢(ℓ, n)`: an `ℓ`-dimensional `𝔽₂`-subspace of `𝔽₂ⁿ`. -/
public abbrev GrassmannVertex (ℓ n : ℕ) : Type :=
  {V : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) V = ℓ}

/-- A directed edge of a simple graph `G`, represented as an ordered pair of adjacent vertices. -/
public abbrev DirectedEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

/-- The binary Grassmann graph `𝒢(ℓ, n)`: two `ℓ`-dimensional subspaces of `𝔽₂ⁿ` are adjacent iff
their intersection has dimension `ℓ - 1` (requiring `1 ≤ ℓ`, hence `V ≠ W`). -/
public def grassmannGraph (ℓ n : ℕ) : SimpleGraph (GrassmannVertex ℓ n) where
  Adj V W :=
    1 ≤ ℓ ∧ Module.finrank (ZMod 2) (V.1 ⊓ W.1 : Submodule (ZMod 2) (Fin n → ZMod 2)) + 1 = ℓ
  symm := ⟨fun _ _ h ↦ ⟨h.1, by rw [inf_comm]; exact h.2⟩⟩
  loopless := ⟨fun V h ↦ by
    have hinf : (V.1 ⊓ V.1 : Submodule (ZMod 2) (Fin n → ZMod 2)) = V.1 := inf_idem V.1
    have hdim : Module.finrank (ZMod 2) (V.1 ⊓ V.1 : Submodule (ZMod 2) (Fin n → ZMod 2)) = ℓ := by
      rw [hinf, V.2]
    omega⟩

/-- Adjacency characterization for `grassmannGraph`. -/
public theorem grassmannGraph_adj_iff {ℓ n : ℕ} (V W : GrassmannVertex ℓ n) :
    (grassmannGraph ℓ n).Adj V W ↔
      1 ≤ ℓ ∧
      Module.finrank (ZMod 2) (V.1 ⊓ W.1 : Submodule (ZMod 2) (Fin n → ZMod 2)) + 1 = ℓ := by
  rfl

/-- The degree-2 Shortcode (rank-1 matrix) graph `𝒮_{ℓ, m}` on `Mat_{ℓ, m}(𝔽₂)`: two matrices are
adjacent iff their difference has rank `1`. -/
public def shortcodeGraph (ℓ m : ℕ) : SimpleGraph (Matrix (Fin ℓ) (Fin m) (ZMod 2)) where
  Adj M N := (M - N).rank = 1
  symm := ⟨fun M N h ↦ by
    have hneg : N - M = -(M - N) := by abel
    have hchar : -(M - N) = M - N := by
      ext i j
      exact zmod_two_neg_eq_self _
    rwa [hneg, hchar]⟩
  loopless := ⟨fun M h ↦ by
    rw [sub_self, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h⟩

/-- Adjacency characterization for `shortcodeGraph`. -/
public theorem shortcodeGraph_adj_iff {ℓ m : ℕ} (M N : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    (shortcodeGraph ℓ m).Adj M N ↔ (M - N).rank = 1 := by
  rfl

/-- An ordered basis of `𝔽₂ⁿ`, represented as a linear automorphism `𝔽₂ⁿ ≃ₗ[𝔽₂] 𝔽₂ⁿ`. -/
public abbrev BasisEquiv (n : ℕ) : Type :=
  (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)

/-- Projection of `𝔽₂ⁿ` onto its first `ℓ` coordinates (`ℓ ≤ n`). -/
public def firstProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) where
  toFun v i := v (Fin.castLE hℓn i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `firstProj`. -/
public theorem firstProj_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) (i : Fin ℓ) :
    firstProj hℓn v i = v (Fin.castLE hℓn i) := by
  rfl

/-- Projection of `𝔽₂ⁿ` onto its last `n - ℓ` coordinates (`ℓ ≤ n`). -/
public def lastProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2) where
  toFun v j := v ⟨ℓ + j.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `lastProj`. -/
public theorem lastProj_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) (j : Fin (n - ℓ)) :
    lastProj hℓn v j = v ⟨ℓ + j.1, by omega⟩ := by
  rfl

/-- Concatenation of `x : 𝔽₂^ℓ` and `y : 𝔽₂^{n - ℓ}` into a vector in `𝔽₂ⁿ`. -/
public def concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) : Fin n → ZMod 2 :=
  fun k ↦ if h : k.1 < ℓ then x ⟨k.1, h⟩ else y ⟨k.1 - ℓ, by omega⟩

/-- First-`ℓ` projection of `concatVec` recovers `x`. -/
public theorem firstProj_concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    firstProj hℓn (concatVec hℓn x y) = x := by
  ext i
  simp [firstProj_apply, concatVec, i.2]

/-- Last-`(n - ℓ)` projection of `concatVec` recovers `y`. -/
public theorem lastProj_concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    lastProj hℓn (concatVec hℓn x y) = y := by
  ext j
  have hlt : ¬(ℓ + j.1 < ℓ) := by omega
  simp [lastProj_apply, concatVec, hlt]

/-- Reconstructing a vector from its first-`ℓ` and last-`(n - ℓ)` projections. -/
public theorem concatVec_firstProj_lastProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) :
    concatVec hℓn (firstProj hℓn v) (lastProj hℓn v) = v := by
  ext k
  by_cases h : k.1 < ℓ
  · simp [concatVec, firstProj_apply, h]
  · simp only [concatVec, h, ↓reduceDIte, lastProj_apply]
    congr 1
    ext
    dsimp only
    omega

/-- `concatVec` is additive in both arguments. -/
public theorem concatVec_add {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x₁ x₂ : Fin ℓ → ZMod 2) (y₁ y₂ : Fin (n - ℓ) → ZMod 2) :
    concatVec hℓn (x₁ + x₂) (y₁ + y₂) = concatVec hℓn x₁ y₁ + concatVec hℓn x₂ y₂ := by
  ext k
  by_cases h : k.1 < ℓ <;> simp [concatVec, h]

/-- `concatVec` is scalar-linear in both arguments. -/
public theorem concatVec_smul {ℓ n : ℕ} (hℓn : ℓ ≤ n) (c : ZMod 2)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    concatVec hℓn (c • x) (c • y) = c • concatVec hℓn x y := by
  ext k
  by_cases h : k.1 < ℓ <;> simp [concatVec, h]

/-- The set of `ℓ`-dimensional subspaces whose first-`ℓ` projection in basis `B` is `𝔽₂^ℓ`. -/
public def fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) : Set (GrassmannVertex ℓ n) :=
  {V | (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤}

/-- Membership characterization for `fullProjSet`. -/
public theorem mem_fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) :
    V ∈ fullProjSet hℓn B ↔ (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤ := by
  rfl

/-- The linear graph embedding `x ↦ (x, x ᵥ* M)` from `𝔽₂^ℓ` into `𝔽₂ⁿ`. -/
public def graphEmbed {ℓ n : ℕ} (hℓn : ℓ ≤ n) (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := concatVec hℓn x (x ᵥ* M)
  map_add' x y := by rw [Matrix.add_vecMul, concatVec_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, Matrix.smul_vecMul, concatVec_smul]

/-- Evaluation of `graphEmbed`. -/
public theorem graphEmbed_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) (x : Fin ℓ → ZMod 2) :
    graphEmbed hℓn M x = concatVec hℓn x (x ᵥ* M) := by
  rfl

/-- `graphEmbed hℓn M` is injective. -/
public theorem graphEmbed_injective {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    Function.Injective (graphEmbed hℓn M) := by
  intro x y h
  have := congrArg (firstProj hℓn) h
  simpa [graphEmbed_apply, firstProj_concatVec] using this

/-- Basis-chart embedding `Mat_{ℓ, n - ℓ}(𝔽₂) → GrassmannVertex ℓ n` sending `M` to
`B({(x, x ᵥ* M) | x ∈ 𝔽₂^ℓ})`. -/
public def shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) : GrassmannVertex ℓ n :=
  ⟨(LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj (graphEmbed_injective hℓn M),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩

/-- Underlying submodule of `shortcodeToGrassmann`. -/
public theorem shortcodeToGrassmann_val {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (shortcodeToGrassmann hℓn B M).1 = (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap := by
  rfl

/-- For `V ∈ fullProjSet hℓn B`, the first-`ℓ` coordinate projection in basis `B` restricts to a
linear equivalence `V ≃ₗ[𝔽₂] 𝔽₂^ℓ`. -/
public noncomputable def fullProjEquiv {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) :
    V.1 ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2) := by
  let L : V.1 →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    (firstProj hℓn).comp (B.symm.toLinearMap.comp V.1.subtype)
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y ∈ (V.1.map B.symm.toLinearMap).map (firstProj hℓn) := by
      have htop : (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤ := hV
      rw [htop]
      trivial
    rcases Submodule.mem_map.mp hy with ⟨w, hw, hwy⟩
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, hwy⟩
  have hfin : Module.finrank (ZMod 2) V.1 = Module.finrank (ZMod 2) (Fin ℓ → ZMod 2) := by
    rw [V.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

/-- Forward application of `fullProjEquiv`. -/
public theorem fullProjEquiv_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (v : V.1) :
    fullProjEquiv hℓn B V hV v = firstProj hℓn (B.symm v.1) := by
  rfl

/-- The `i`-th canonical basis vector of `V ∈ fullProjSet hℓn B`. -/
public noncomputable def canonicalBasisVec {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (i : Fin ℓ) : V.1 :=
  (fullProjEquiv hℓn B V hV).symm (Pi.single i 1)

/-- Inverse basis-chart map from `fullProjSet hℓn B` to `Mat_{ℓ, n - ℓ}(𝔽₂)`. -/
public noncomputable def grassmannToShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) :
    Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) :=
  Matrix.of fun i j ↦ lastProj hℓn (B.symm (canonicalBasisVec hℓn B V hV i).1) j

/-- Entry formula for `grassmannToShortcode`. -/
public theorem grassmannToShortcode_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (i : Fin ℓ) (j : Fin (n - ℓ)) :
    grassmannToShortcode hℓn B V hV i j =
      lastProj hℓn (B.symm (canonicalBasisVec hℓn B V hV i).1) j := by
  rfl

/-! ### 2. Rank-1 Matrices over `𝔽₂` and Exact Shortcode Graph Degree -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

/-- Over `𝔽₂`, a nonzero outer product `a bᵀ` uniquely determines both nonzero factors `a` and
`b`. -/
public theorem vecMulVec_inj_of_ne_zero {ℓ m : ℕ}
    {a a' : Fin ℓ → ZMod 2} {b b' : Fin m → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Matrix.vecMulVec a b = Matrix.vecMulVec a' b') :
    a = a' ∧ b = b' := by
  have hex_a : ∃ i, a i = 1 := by
    by_contra hnot
    push Not at hnot
    apply ha
    ext i
    rcases zmod_two_eq_zero_or_one (a i) with hi | hi
    · exact hi
    · exact absurd hi (hnot i)
  have hex_b : ∃ j, b j = 1 := by
    by_contra hnot
    push Not at hnot
    apply hb
    ext j
    rcases zmod_two_eq_zero_or_one (b j) with hj | hj
    · exact hj
    · exact absurd hj (hnot j)
  obtain ⟨i₀, hi₀⟩ := hex_a
  obtain ⟨j₀, hj₀⟩ := hex_b
  have h00 : a' i₀ * b' j₀ = 1 := by
    have := congrFun (congrFun h i₀) j₀
    simp only [Matrix.vecMulVec_apply, hi₀, hj₀, mul_one] at this
    exact this.symm
  have ha'0 : a' i₀ = 1 := by
    rcases zmod_two_eq_zero_or_one (a' i₀) with h0 | h1
    · rw [h0, zero_mul] at h00; exact absurd h00 (by decide)
    · exact h1
  have hb'0 : b' j₀ = 1 := by
    rcases zmod_two_eq_zero_or_one (b' j₀) with h0 | h1
    · rw [h0, mul_zero] at h00; exact absurd h00 (by decide)
    · exact h1
  constructor
  · ext i
    have := congrFun (congrFun h i) j₀
    simpa [Matrix.vecMulVec_apply, hj₀, hb'0] using this
  · ext j
    have := congrFun (congrFun h i₀) j
    simpa [Matrix.vecMulVec_apply, hi₀, ha'0] using this

/-- Over `𝔽₂`, a matrix `M` has rank `1` iff `M = a bᵀ` for nonzero `a ∈ 𝔽₂^ℓ` and `b ∈ 𝔽₂^m`. -/
public theorem rank_eq_one_iff_vecMulVec {ℓ m : ℕ} (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    M.rank = 1 ↔ ∃ (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
      a ≠ 0 ∧ b ≠ 0 ∧ M = Matrix.vecMulVec a b := by
  classical
  constructor
  · intro hrk
    rw [Matrix.rank] at hrk
    have hne_bot : LinearMap.range M.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrk
      exact Nat.zero_ne_one hrk
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan : Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) =
        LinearMap.range M.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact ha_mem
      · rw [finrank_span_singleton ha_ne, hrk]
    have hcol : ∀ j : Fin m, ∃ c : ZMod 2, (fun i ↦ M i j) = c • a := by
      intro j
      have hmem : (fun i ↦ M i j) ∈ LinearMap.range M.mulVecLin := by
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hspan, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose b hb using hcol
    have hM_eq : M = Matrix.vecMulVec a b := by
      ext i j
      have hij := congrFun (hb j) i
      simpa [Matrix.vecMulVec_apply, smul_eq_mul, mul_comm] using hij
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, Matrix.vecMulVec_zero] at hM_eq
      rw [hM_eq] at hrk
      have hzero : (0 : Matrix (Fin ℓ) (Fin m) (ZMod 2)).mulVecLin = 0 := by
        ext x i; simp
      rw [hzero, LinearMap.range_zero, finrank_bot] at hrk
      exact Nat.zero_ne_one hrk
    exact ⟨a, b, ha_ne, hb_ne, hM_eq⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [Matrix.rank]
    have hrange : LinearMap.range (Matrix.vecMulVec a b).mulVecLin =
        Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨b ⬝ᵥ x, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Submodule.span_singleton_le_iff_mem]
        have hex_b : ∃ j, b j = 1 := by
          by_contra hnot
          push Not at hnot
          apply hb
          ext j
          rcases zmod_two_eq_zero_or_one (b j) with hj | hj
          · exact hj
          · exact absurd hj (hnot j)
        obtain ⟨j₀, hj₀⟩ := hex_b
        refine ⟨Pi.single j₀ 1, ?_⟩
        ext i
        simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.single_apply, hj₀]
    rw [hrange, finrank_span_singleton ha]

/-- Adjacency in `shortcodeGraph ℓ m` iff `N = M + a bᵀ` for nonzero `a ∈ 𝔽₂^ℓ`, `b ∈ 𝔽₂^m`. -/
public theorem shortcodeGraph_adj_iff_vecMulVec {ℓ m : ℕ}
    (M N : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    (shortcodeGraph ℓ m).Adj M N ↔
      ∃ (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
        a ≠ 0 ∧ b ≠ 0 ∧ N = M + Matrix.vecMulVec a b := by
  rw [shortcodeGraph_adj_iff, rank_eq_one_iff_vecMulVec]
  have hsub_eq_add : ∀ A B : Matrix (Fin ℓ) (Fin m) (ZMod 2), A - B = A + B := by
    intro A B; ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg, zmod_two_neg_eq_self]
  constructor
  · rintro ⟨a, b, ha, hb, hEq⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hsub_eq_add] at hEq
    ext i j
    have hij := congrFun (congrFun hEq i) j
    rw [Matrix.add_apply] at hij
    have hsum : M i j + (M i j + N i j) = M i j + Matrix.vecMulVec a b i j :=
      congrArg (fun x ↦ M i j + x) hij
    have h2 : M i j + M i j = 0 := (zmod_two_add_eq_zero_iff _ _).mpr rfl
    rw [← add_assoc, h2, zero_add] at hsum
    exact hsum
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hsub_eq_add]
    ext i j
    simp only [Matrix.add_apply]
    have h2 : M i j + M i j = 0 := (zmod_two_add_eq_zero_iff _ _).mpr rfl
    rw [← add_assoc, h2, zero_add]

/-- Every vertex of `shortcodeGraph ℓ m` has exact degree `(2^ℓ - 1) · (2^m - 1)`. -/
public theorem card_neighbors_shortcodeGraph {ℓ m : ℕ} (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    Nat.card {N : Matrix (Fin ℓ) (Fin m) (ZMod 2) // (shortcodeGraph ℓ m).Adj M N} =
      (2 ^ ℓ - 1) * (2 ^ m - 1) := by
  classical
  let f : {a : Fin ℓ → ZMod 2 // a ≠ 0} × {b : Fin m → ZMod 2 // b ≠ 0} →
      {N : Matrix (Fin ℓ) (Fin m) (ZMod 2) // (shortcodeGraph ℓ m).Adj M N} :=
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
      ⟨M + Matrix.vecMulVec a b, (shortcodeGraph_adj_iff_vecMulVec M _).mpr ⟨a, b, ha, hb, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
      have hvec : Matrix.vecMulVec a₁ b₁ = Matrix.vecMulVec a₂ b₂ :=
        add_left_cancel (congrArg Subtype.val h)
      obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ hvec
      subst ha_eq; subst hb_eq; rfl
    · rintro ⟨N, hN⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := (shortcodeGraph_adj_iff_vecMulVec M N).mp hN
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod]
  have hcard : ∀ k : ℕ, Nat.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
    intro k
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [ZMod.card]
  rw [hcard ℓ, hcard m]

/-! ### 3. Basis-Chart Isomorphism Between `𝒮_{ℓ, n - ℓ}` and `𝒢(ℓ, n)|_{𝒱_ℓ(B)}` -/

/-- The image of `shortcodeToGrassmann` lies in `fullProjSet hℓn B`. -/
public theorem shortcodeToGrassmann_mem_fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    shortcodeToGrassmann hℓn B M ∈ fullProjSet hℓn B := by
  rw [mem_fullProjSet, eq_top_iff]
  intro x _
  refine Submodule.mem_map.mpr ⟨graphEmbed hℓn M x, ?_, firstProj_concatVec hℓn x (x ᵥ* M)⟩
  rw [shortcodeToGrassmann_val]
  refine Submodule.mem_map.mpr ⟨B (graphEmbed hℓn M x), ?_, B.symm_apply_apply _⟩
  exact Submodule.mem_map.mpr ⟨graphEmbed hℓn M x, ⟨x, rfl⟩, rfl⟩

/-- The `i`-th canonical basis vector of `shortcodeToGrassmann hℓn B M` is
`B (graphEmbed hℓn M (Pi.single i 1))`. -/
public theorem canonicalBasisVec_shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) (i : Fin ℓ) :
    (canonicalBasisVec hℓn B (shortcodeToGrassmann hℓn B M)
      (shortcodeToGrassmann_mem_fullProjSet hℓn B M) i).1 =
      B (graphEmbed hℓn M (Pi.single i 1)) := by
  let V := shortcodeToGrassmann hℓn B M
  have hV := shortcodeToGrassmann_mem_fullProjSet hℓn B M
  have hmem : B (graphEmbed hℓn M (Pi.single i 1)) ∈ V.1 := by
    rw [shortcodeToGrassmann_val]
    exact Submodule.mem_map.mpr ⟨graphEmbed hℓn M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩, rfl⟩
  have hImg : fullProjEquiv hℓn B V hV ⟨B (graphEmbed hℓn M (Pi.single i 1)), hmem⟩ =
      Pi.single i 1 := by
    rw [fullProjEquiv_apply, B.symm_apply_apply, graphEmbed_apply, firstProj_concatVec]
  have hEq : canonicalBasisVec hℓn B V hV i = ⟨B (graphEmbed hℓn M (Pi.single i 1)), hmem⟩ :=
    (fullProjEquiv hℓn B V hV).injective (by
      rw [canonicalBasisVec, LinearEquiv.apply_symm_apply, hImg])
  exact congrArg Subtype.val hEq

/-- Left inverse: `grassmannToShortcode` recovers `M` from `shortcodeToGrassmann hℓn B M`. -/
public theorem grassmannToShortcode_shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    grassmannToShortcode hℓn B (shortcodeToGrassmann hℓn B M)
      (shortcodeToGrassmann_mem_fullProjSet hℓn B M) = M := by
  ext i j
  rw [grassmannToShortcode_apply, canonicalBasisVec_shortcodeToGrassmann,
    B.symm_apply_apply, graphEmbed_apply, lastProj_concatVec]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Right inverse: `shortcodeToGrassmann` recovers `V` from `grassmannToShortcode hℓn B V hV`. -/
public theorem shortcodeToGrassmann_grassmannToShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {V : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B) :
    shortcodeToGrassmann hℓn B (grassmannToShortcode hℓn B V hV) = V := by
  let M := grassmannToShortcode hℓn B V hV
  have hlast : ∀ v : V.1, lastProj hℓn (B.symm v.1) = firstProj hℓn (B.symm v.1) ᵥ* M := by
    intro v
    let x := fullProjEquiv hℓn B V hV v
    have hv_decomp : v = ∑ i : Fin ℓ, x i • canonicalBasisVec hℓn B V hV i := by
      apply (fullProjEquiv hℓn B V hV).injective
      rw [map_sum]
      ext k
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, canonicalBasisVec,
        LinearEquiv.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, x]
      simp
    have hval : v.1 = ∑ i : Fin ℓ, x i • (canonicalBasisVec hℓn B V hV i).1 := by
      conv_lhs => rw [hv_decomp]
      simp only [Submodule.coe_sum, SetLike.val_smul]
    ext j
    conv_lhs => rw [hval, map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      M, grassmannToShortcode_apply, x, fullProjEquiv_apply]
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [shortcodeToGrassmann_val]
    rintro w ⟨_, ⟨x, rfl⟩, rfl⟩
    let v : V.1 := (fullProjEquiv hℓn B V hV).symm x
    have hfirst : firstProj hℓn (B.symm v.1) = x :=
      (fullProjEquiv hℓn B V hV).apply_symm_apply x
    have hv_eq : B.symm v.1 = graphEmbed hℓn M x := by
      rw [← concatVec_firstProj_lastProj hℓn (B.symm v.1), hlast v, hfirst, graphEmbed_apply]
    have hw_eq : B (graphEmbed hℓn M x) = v.1 := by
      rw [← hv_eq, B.apply_symm_apply]
    change B (graphEmbed hℓn M x) ∈ V.1
    rw [hw_eq]
    exact v.2
  · rw [(shortcodeToGrassmann hℓn B M).2, V.2]

/-- `shortcodeToGrassmann hℓn B` is injective. -/
public theorem shortcodeToGrassmann_injective {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) :
    Function.Injective (shortcodeToGrassmann hℓn B) := by
  intro M₁ M₂ h
  have h1 := grassmannToShortcode_shortcodeToGrassmann hℓn B M₁
  have h2 := grassmannToShortcode_shortcodeToGrassmann hℓn B M₂
  rw [← h1, ← h2]
  congr 1

/-- Intersection-rank identity:
`dim (φ_B⁻¹(M) ∩ φ_B⁻¹(N)) + rank (M + N) = ℓ`. -/
public theorem finrank_inf_shortcodeToGrassmann_add_rank {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M N : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    Module.finrank (ZMod 2)
      ((shortcodeToGrassmann hℓn B M).1 ⊓ (shortcodeToGrassmann hℓn B N).1 :
        Submodule (ZMod 2) (Fin n → ZMod 2)) + (M + N).rank = ℓ := by
  let L : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2) := (M + N).transpose.mulVecLin
  have hL_apply : ∀ x : Fin ℓ → ZMod 2, L x = x ᵥ* (M + N) := by
    intro x
    ext j
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hinf_eq :
      ((shortcodeToGrassmann hℓn B M).1 ⊓ (shortcodeToGrassmann hℓn B N).1 :
        Submodule (ZMod 2) (Fin n → ZMod 2)) =
      (LinearMap.ker L).map (B.toLinearMap.comp (graphEmbed hℓn M)) := by
    ext v
    simp only [Submodule.mem_inf, shortcodeToGrassmann_val, Submodule.mem_map, LinearMap.mem_ker,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩, rfl⟩, ⟨_, ⟨y, rfl⟩, hy⟩⟩
      have hxy_emb : graphEmbed hℓn M x = graphEmbed hℓn N y := B.injective hy.symm
      have hxy : x = y := by
        have := congrArg (firstProj hℓn) hxy_emb
        simpa [graphEmbed_apply, firstProj_concatVec] using this
      subst hxy
      have hlast : x ᵥ* M = x ᵥ* N := by
        have := congrArg (lastProj hℓn) hxy_emb
        simpa [graphEmbed_apply, lastProj_concatVec] using this
      refine ⟨x, ?_, rfl⟩
      rw [hL_apply, Matrix.vecMul_add, hlast]
      ext j
      exact (zmod_two_add_eq_zero_iff _ _).mpr rfl
    · rintro ⟨x, hx, rfl⟩
      have hzero : x ᵥ* (M + N) = 0 := by rwa [← hL_apply]
      have hlast : x ᵥ* M = x ᵥ* N := by
        ext j
        have hj := congrFun hzero j
        rw [Matrix.vecMul_add, Pi.add_apply, Pi.zero_apply] at hj
        exact (zmod_two_add_eq_zero_iff _ _).mp hj
      refine ⟨⟨graphEmbed hℓn M x, ⟨x, rfl⟩, rfl⟩, ⟨graphEmbed hℓn N x, ⟨x, rfl⟩, ?_⟩⟩
      congr 1
      simp only [graphEmbed_apply, hlast]
  have hcomp_inj : Function.Injective (B.toLinearMap.comp (graphEmbed hℓn M)) :=
    B.injective.comp (graphEmbed_injective hℓn M)
  have hdim_inf :
      Module.finrank (ZMod 2)
        ((shortcodeToGrassmann hℓn B M).1 ⊓ (shortcodeToGrassmann hℓn B N).1 :
          Submodule (ZMod 2) (Fin n → ZMod 2)) =
      Module.finrank (ZMod 2) (LinearMap.ker L) := by
    rw [hinf_eq]
    exact ((LinearMap.ker L).equivMapOfInjective _ hcomp_inj).finrank_eq.symm
  have hrk : (M + N).rank = Module.finrank (ZMod 2) (LinearMap.range L) := by
    rw [← Matrix.rank_transpose, Matrix.rank]
  rw [hdim_inf, hrk, add_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker L
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull

/-- Induced graph isomorphism: `shortcodeToGrassmann hℓn B` preserves and reflects adjacency
between `𝒮_{ℓ, n - ℓ}` and `𝒢(ℓ, n)` whenever `1 ≤ ℓ`. -/
public theorem shortcodeToGrassmann_adj_iff {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M N : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (grassmannGraph ℓ n).Adj (shortcodeToGrassmann hℓn B M) (shortcodeToGrassmann hℓn B N) ↔
      (shortcodeGraph ℓ (n - ℓ)).Adj M N := by
  rw [grassmannGraph_adj_iff, shortcodeGraph_adj_iff]
  have hsub : M - N = M + N := by
    ext i j; rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg, zmod_two_neg_eq_self]
  rw [hsub]
  have hsum := finrank_inf_shortcodeToGrassmann_add_rank hℓn B M N
  omega

/-! ### 4. Grassmann & Shortcode Consistency Tests -/

/-- A labeling of `𝒢(ℓ, n)` assigns a linear functional `V →ₗ[𝔽₂] 𝔽₂` to every `ℓ`-subspace. -/
public abbrev GrassmannLabeling (ℓ n : ℕ) : Type :=
  ∀ V : GrassmannVertex ℓ n, V.1 →ₗ[ZMod 2] ZMod 2

/-- The global linear labeling induced by `f : 𝔽₂ⁿ →ₗ[𝔽₂] 𝔽₂`. -/
public def grassmannLinearLabeling (ℓ : ℕ) {n : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    GrassmannLabeling ℓ n :=
  fun V ↦ f.comp V.1.subtype

/-- Two labels `F V` and `F W` agree if they coincide on `V ∩ W`. -/
public def grassmannAgree {ℓ n : ℕ} (F : GrassmannLabeling ℓ n) (V W : GrassmannVertex ℓ n) :
    Prop :=
  ∀ u : Fin n → ZMod 2, ∀ (hV : u ∈ V.1) (hW : u ∈ W.1), F V ⟨u, hV⟩ = F W ⟨u, hW⟩

/-- Acceptance probability of the Grassmann consistency test over uniform directed edges. -/
public noncomputable def grassmannTestProb {ℓ n : ℕ} (F : GrassmannLabeling ℓ n) : ℝ :=
  (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // grassmannAgree F e.1.1 e.1.2} : ℝ) /
    (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ)

/-- Every global linear labeling passes the Grassmann consistency test with probability `1`
(for `1 ≤ ℓ < n`). -/
public theorem grassmann_completeness {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    grassmannTestProb (grassmannLinearLabeling ℓ f) = 1 := by
  classical
  have hagree : ∀ V W : GrassmannVertex ℓ n, grassmannAgree (grassmannLinearLabeling ℓ f) V W :=
    fun _ _ _ _ _ ↦ rfl
  have hcard :
      Nat.card {e : DirectedEdge (grassmannGraph ℓ n) //
          grassmannAgree (grassmannLinearLabeling ℓ f) e.1.1 e.1.2} =
      Nat.card (DirectedEdge (grassmannGraph ℓ n)) := by
    exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun e ↦ ⟨e, hagree e.1.1 e.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hne : Nonempty (DirectedEdge (grassmannGraph ℓ n)) := by
    let B : BasisEquiv n := LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2)
    let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ⟩ 1
    let b₀ : Fin (n - ℓ) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    have ha₀ : a₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ⟩)
    have hb₀ : b₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, by omega⟩)
    have hAdjS : (shortcodeGraph ℓ (n - ℓ)).Adj 0 (0 + Matrix.vecMulVec a₀ b₀) :=
      (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩
    exact ⟨⟨(shortcodeToGrassmann hℓn.le B 0,
        shortcodeToGrassmann hℓn.le B (0 + Matrix.vecMulVec a₀ b₀)),
      (shortcodeToGrassmann_adj_iff hℓ hℓn.le B _ _).mpr hAdjS⟩⟩
  have hpos : (0 : ℝ) < (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := DirectedEdge (grassmannGraph ℓ n))
  rw [grassmannTestProb, hcard, div_self (ne_of_gt hpos)]

/-- The row-evaluation labeling `M ↦ M *ᵥ z + c · 1` on `Mat_{ℓ, m}(𝔽₂)`. -/
public def shortcodeRowEval (ℓ : ℕ) {m : ℕ} (z : Fin m → ZMod 2) (c : ZMod 2) :
    Matrix (Fin ℓ) (Fin m) (ZMod 2) → (Fin ℓ → ZMod 2) :=
  fun M i ↦ (M *ᵥ z) i + c

/-- Acceptance predicate of the 2-to-2 degree-2 Shortcode consistency test. -/
public def shortcode2to2Accepts {ℓ m : ℕ}
    (F : Matrix (Fin ℓ) (Fin m) (ZMod 2) → (Fin ℓ → ZMod 2))
    (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2) : Prop :=
  F (M + Matrix.vecMulVec a b) = F M ∨ F (M + Matrix.vecMulVec a b) = F M + a

/-- Acceptance probability of the 2-to-2 degree-2 Shortcode consistency test. -/
public noncomputable def shortcode2to2TestProb {ℓ m : ℕ}
    (F : Matrix (Fin ℓ) (Fin m) (ZMod 2) → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) //
      shortcode2to2Accepts F t.1 t.2.1 t.2.2} : ℝ) /
    (Nat.card (Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)) : ℝ)

/-- Acceptance probability of the unique degree-2 Shortcode consistency test. -/
public noncomputable def shortcodeUniqueTestProb {ℓ m : ℕ}
    (F : Matrix (Fin ℓ) (Fin m) (ZMod 2) → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) //
      F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1} : ℝ) /
    (Nat.card (Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)) : ℝ)

/-- Completeness of the 2-to-2 Shortcode test: every affine row-evaluation labeling passes with
probability `1`. -/
public theorem shortcode_completeness (ℓ : ℕ) {m : ℕ} (z : Fin m → ZMod 2) (c : ZMod 2) :
    shortcode2to2TestProb (shortcodeRowEval ℓ z c) = 1 := by
  classical
  have hacc : ∀ (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
      shortcode2to2Accepts (shortcodeRowEval ℓ z c) M a b := by
    intro M a b
    have hshift : shortcodeRowEval ℓ z c (M + Matrix.vecMulVec a b) =
        shortcodeRowEval ℓ z c M + (b ⬝ᵥ z) • a := by
      ext i
      simp only [shortcodeRowEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec]
      have hmul : (Matrix.vecMulVec a b *ᵥ z) i = (b ⬝ᵥ z) * a i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
      ring
    rw [shortcode2to2Accepts, hshift]
    rcases zmod_two_eq_zero_or_one (b ⬝ᵥ z) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hcard :
      Nat.card {t : Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) //
          shortcode2to2Accepts (shortcodeRowEval ℓ z c) t.1 t.2.1 t.2.2} =
      Nat.card (Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)) :=
    Nat.card_congr
      { toFun := Subtype.val
        invFun := fun t ↦ ⟨t, hacc t.1 t.2.1 t.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpos : (0 : ℝ) <
      (Nat.card (Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)) : ℝ) := by
    exact_mod_cast
      Nat.card_pos (α := Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2))
  rw [shortcode2to2TestProb, hcard, div_self (ne_of_gt hpos)]

/-- Linear-shift averaging reduction from 2-to-2 Shortcode consistency to unique Shortcode
consistency: for any `F : Mat_{ℓ, m}(𝔽₂) → 𝔽₂^ℓ`, there exists `z : 𝔽₂^m` such that the shifted
labeling `M ↦ F M + M *ᵥ z` satisfies
`shortcodeUniqueTestProb (fun M ↦ F M + M *ᵥ z) ≥ shortcode2to2TestProb F / 2`. -/
public theorem exists_shift_shortcodeUniqueTestProb_ge_half {ℓ m : ℕ}
    (F : Matrix (Fin ℓ) (Fin m) (ZMod 2) → (Fin ℓ → ZMod 2)) :
    ∃ z : Fin m → ZMod 2,
      shortcodeUniqueTestProb (fun M ↦ F M + M *ᵥ z) ≥ shortcode2to2TestProb F / 2 := by
  classical
  let Triple := Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)
  have hshift_eq : ∀ (z : Fin m → ZMod 2) (M : Matrix (Fin ℓ) (Fin m) (ZMod 2))
      (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
      (M + Matrix.vecMulVec a b) *ᵥ z = M *ᵥ z + (b ⬝ᵥ z) • a := by
    intro z M a b
    ext i
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : (Matrix.vecMulVec a b *ᵥ z) i = (b ⬝ᵥ z) * a i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
  have hfiber : ∀ t : Triple, shortcode2to2Accepts F t.1 t.2.1 t.2.2 →
      2 * (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
        F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) + (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z =
          F t.1 + t.1 *ᵥ z)).card ≥ Fintype.card (Fin m → ZMod 2) := by
    intro ⟨M, a, b⟩ hacc
    dsimp only at hacc ⊢
    have hcond : ∀ z : Fin m → ZMod 2,
        (F (M + Matrix.vecMulVec a b) + (M + Matrix.vecMulVec a b) *ᵥ z = F M + M *ᵥ z) ↔
          F (M + Matrix.vecMulVec a b) + (b ⬝ᵥ z) • a = F M := by
      intro z
      rw [hshift_eq z M a b, add_left_comm (F (M + Matrix.vecMulVec a b)) (M *ᵥ z)]
      constructor
      · intro h
        have := congrArg (fun v ↦ v + M *ᵥ z) h
        have h2 : ∀ v : Fin ℓ → ZMod 2, v + M *ᵥ z + M *ᵥ z = v := fun v ↦ by
          ext i; simp only [Pi.add_apply]
          have : (M *ᵥ z) i + (M *ᵥ z) i = 0 := (zmod_two_add_eq_zero_iff _ _).mpr rfl
          rw [add_assoc, this, add_zero]
        simpa only [add_comm (M *ᵥ z), h2] using this
      · intro h
        rw [add_comm (M *ᵥ z), h, add_comm]
    by_cases hb : b = 0
    · have hzero : Matrix.vecMulVec a b = 0 := by rw [hb, Matrix.vecMulVec_zero]
      have hall : Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
          F (M + Matrix.vecMulVec a b) + (M + Matrix.vecMulVec a b) *ᵥ z = F M + M *ᵥ z) =
          Finset.univ := by
        ext z; simp [hzero]
      rw [hall, Finset.card_univ]
      omega
    · have hhalf : ∀ c : ZMod 2,
          2 * (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z = c)).card =
            Fintype.card (Fin m → ZMod 2) := by
        intro c
        have hex_b : ∃ j₀ : Fin m, b j₀ = 1 := by
          by_contra hnot
          push Not at hnot
          apply hb
          ext j
          rcases zmod_two_eq_zero_or_one (b j) with hj | hj
          · exact hj
          · exact absurd hj (hnot j)
        obtain ⟨j₀, hj₀⟩ := hex_b
        let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun z ↦ z + Pi.single j₀ 1
        have hflip_dot : ∀ z : Fin m → ZMod 2, b ⬝ᵥ flip z = b ⬝ᵥ z + 1 := by
          intro z
          simp only [flip, dotProduct_add, dotProduct_single, hj₀, mul_one]
        have hflip_inv : ∀ z, flip (flip z) = z := fun z ↦ by
          ext j; simp only [flip, Pi.add_apply]
          have : (Pi.single j₀ (1 : ZMod 2) : Fin m → ZMod 2) j +
              (Pi.single j₀ (1 : ZMod 2) : Fin m → ZMod 2) j = 0 :=
            (zmod_two_add_eq_zero_iff _ _).mpr rfl
          rw [add_assoc, this, add_zero]
        have hcompl : (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z = c)).card =
            (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z ≠ c)).card := by
          refine Finset.card_bij (fun z _ ↦ flip z) ?_ ?_ ?_
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            rw [hflip_dot, hz]
            rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> decide
          · intro z₁ _ z₂ _ h
            have := congrArg flip h
            rwa [hflip_inv, hflip_inv] at this
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv w⟩
            rw [hflip_dot]
            rcases zmod_two_eq_zero_or_one (b ⬝ᵥ w) with h1 | h1 <;>
              rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
              rw [h1] at hw ⊢
            · exact absurd rfl hw
            · decide
            · decide
            · exact absurd rfl hw
        have htot :
            (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z = c)).card +
            (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z ≠ c)).card =
            Fintype.card (Fin m → ZMod 2) := by
          rw [← Finset.card_union_of_disjoint]
          · convert Finset.card_univ
            ext z; simp [em]
          · rw [Finset.disjoint_filter]
            intro z _ h1 h2; exact h2 h1
        omega
      rcases hacc with hEq | hShift
      · have hsub : Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z = 0) ⊆
            Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
              F (M + Matrix.vecMulVec a b) + (M + Matrix.vecMulVec a b) *ᵥ z = F M + M *ᵥ z) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hcond, hz, zero_smul, add_zero, hEq]
        have hle := Finset.card_le_card hsub
        have := hhalf 0
        omega
      · have hsub : Finset.univ.filter (fun z : Fin m → ZMod 2 ↦ b ⬝ᵥ z = 1) ⊆
            Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
              F (M + Matrix.vecMulVec a b) + (M + Matrix.vecMulVec a b) *ᵥ z = F M + M *ᵥ z) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hcond, hz, one_smul, hShift]
          ext i
          simp only [Pi.add_apply]
          have : a i + a i = 0 := (zmod_two_add_eq_zero_iff _ _).mpr rfl
          rw [add_assoc, this, add_zero]
        have hle := Finset.card_le_card hsub
        have := hhalf 1
        omega
  -- Double count over `(z, t)`.
  let countZ : (Fin m → ZMod 2) → ℕ := fun z ↦
    (Finset.univ.filter (fun t : Triple ↦
      F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) + (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z =
        F t.1 + t.1 *ᵥ z)).card
  have hdouble :
      2 * ∑ z : Fin m → ZMod 2, countZ z ≥
        Fintype.card (Fin m → ZMod 2) *
          (Finset.univ.filter (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card := by
    have hswap : ∑ z : Fin m → ZMod 2, countZ z =
        ∑ t : Triple, (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
          F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) + (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z =
            F t.1 + t.1 *ᵥ z)).card := by
      simp_rw [countZ, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      ∑ t : Triple, 2 * (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
          F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) + (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z =
            F t.1 + t.1 *ᵥ z)).card
          ≥ ∑ t ∈ Finset.univ.filter (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2),
              2 * (Finset.univ.filter (fun z : Fin m → ZMod 2 ↦
                F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) +
                  (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z = F t.1 + t.1 *ᵥ z)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≥ ∑ _t ∈ Finset.univ.filter (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2),
              Fintype.card (Fin m → ZMod 2) :=
            Finset.sum_le_sum fun t ht ↦ hfiber t (Finset.mem_filter.mp ht).2
      _ = Fintype.card (Fin m → ZMod 2) *
            (Finset.univ.filter
              (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Averaging: pick `z` maximizing `countZ z`.
  have hmax : ∃ z : Fin m → ZMod 2,
      2 * countZ z ≥
        (Finset.univ.filter (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card := by
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        ∑ z : Fin m → ZMod 2, (2 * countZ z) <
          ∑ _z : Fin m → ZMod 2,
            (Finset.univ.filter
              (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hlt z
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨z, hz⟩ := hmax
  refine ⟨z, ?_⟩
  rw [shortcodeUniqueTestProb, shortcode2to2TestProb]
  have hnum_eq :
      Nat.card {t : Triple //
        F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) + (t.1 + Matrix.vecMulVec t.2.1 t.2.2) *ᵥ z =
          F t.1 + t.1 *ᵥ z} = countZ z := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2_eq :
      Nat.card {t : Triple // shortcode2to2Accepts F t.1 t.2.1 t.2.2} =
        (Finset.univ.filter (fun t : Triple ↦ shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hnum_eq, h2_eq]
  have hden_pos : (0 : ℝ) < (Nat.card Triple : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Triple)
  have hzR : ((Finset.univ.filter (fun t : Triple ↦
      shortcode2to2Accepts F t.1 t.2.1 t.2.2)).card : ℝ) ≤ 2 * (countZ z : ℝ) := by
    exact_mod_cast hz
  rw [ge_iff_le, div_div, div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith

end CslibFrontier.Computability.PCP.GrassmannShortcode
