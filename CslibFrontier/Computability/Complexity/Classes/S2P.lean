module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Tactic.Linarith

/-!
# Symmetric Alternation, Exponential Alternation, and Zero-Error Oracle Classes

Defines symmetric alternation time classes (`S_2TIME`, `S_2P`, `S_2E` and their relativizations
`S_2P^A`, `S_2E^A`), two-quantifier alternating exponential time (`Σ_2E`, `Π_2E` and their
relativizations), relativized zero-error probabilistic classes (`ZPP^O`, `ZPP^{NP}`, `ZPE^O`,
`ZPE^{NP}` and their relativizations), and single-valued search classes (`FΣ_2P`, `FS_2P`,
`FZPP^O`, `FZPP^{NP}` and their relativizations) on top of the multi-tape Turing machine and
oracle complexity framework of `Cslib` and `CslibFrontier`.

## Main definitions

* `IsS2Verifier`, `S2TIME`, `S2P`, `S2E`, `S2POracle`, `S2EOracle`: symmetric alternation time
  classes with irrefutable YES/NO witnesses.
* `Sigma2E`, `Sigma2EOracle`, `Pi2E`, `Pi2EOracle`: two-quantifier alternating exponential time
  classes and their complements.
* `DecidesWithZeroErrorAt`, `ZPPWithOracle`, `ZPPNP`, `ZPPNPOracle`, `ZPEWithOracle`, `ZPENP`,
  `ZPENPOracle`: zero-error probabilistic polynomial-time and exponential-time classes with
  oracles.
* `FSigma2POutputs`, `SingleValuedFSigma2P`, `SingleValuedFSigma2POracle`, `FS2POutputs`,
  `SingleValuedFS2P`, `SingleValuedFS2POracle`, `FZPPOutputs`, `SingleValuedFZPPWithOracle`,
  `SingleValuedFZPPNP`, `SingleValuedFZPPNPOracle`: single-valued search problem classes.

## Main results

* `S2POracle_empty_eq_S2P`, `S2EOracle_empty_eq_S2E`, `Sigma2EOracle_empty_eq_Sigma2E`,
  `Pi2EOracle_empty_eq_Pi2E`, `ZPPWithOracle_empty_eq_ZPP`, `ZPPNPOracle_empty_eq_ZPPNP`,
  `ZPENPOracle_empty_eq_ZPENP`: exact equivalence with unrelativized classes relative to the
  empty oracle.
* `compl_mem_S2POracle`, `compl_mem_S2P`, `compl_mem_S2EOracle`, `compl_mem_S2E`: closure of
  symmetric alternation classes under complement.
* `S2EOracle_subset_Sigma2EOracle`, `S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle`,
  `S2E_subset_Sigma2E_inter_Pi2E`: inclusion of symmetric exponential time in `Σ_2E ∩ Π_2E`.
* `FSigma2POutputs.unique`, `FS2POutputs.unique`, `FZPPOutputs.unique`: canonical output
  uniqueness for single-valued search algorithms.
* `SingleValuedFS2POracle.toFSigma2POracle`, `singleValuedFSigma2POracle_empty_iff`,
  `singleValuedFS2POracle_empty_iff`: structural inclusions and empty-oracle equivalences for
  single-valued search classes.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Turing.MultiTapeTM

variable {α : Type}

/-! ### Symmetric Alternation (`S_2TIME`, `S_2P`, `S_2E`) and Exponential Alternation -/

/-- Symmetric-alternation verifier condition: on every instance `a`, membership is witnessed by an
irrefutable YES certificate `π₁` of length `T (enc a).length`, and non-membership is witnessed by
an irrefutable NO certificate `π₂` of the same length. -/
@[expose] def IsS2Verifier (enc : α ↪ List Bool) (T : ℕ → ℕ)
    (V : α × (List Bool × List Bool) → Bool) (L : Set α) : Prop :=
  ∀ a,
    (a ∈ L → ∃ π₁ : List Bool, π₁.length = T (enc a).length ∧
      ∀ π₂ : List Bool, π₂.length = T (enc a).length → V (a, (π₁, π₂)) = true) ∧
    (a ∉ L → ∃ π₂ : List Bool, π₂.length = T (enc a).length ∧
      ∀ π₁ : List Bool, π₁.length = T (enc a).length → V (a, (π₁, π₂)) = false)

/-- Symmetric alternation time class `S_2TIME[T(n)]`: languages with a symmetric verifier running
in time `O(T(n))` on witnesses of length `T(n)`. -/
@[expose] def S2TIME (enc : α ↪ List Bool) (T : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ (V : α × (List Bool × List Bool) → Bool) (S : α × (List Bool × List Bool) → ℕ),
    ComputableInO V (encPair enc (encPair encBits encBits)) encBool
      (fun x => (encPair enc (encPair encBits encBits) x).length + T (enc x.1).length) S ∧
      IsS2Verifier enc T V L}

/-- Relativized symmetric polynomial time `S_2P^A`. -/
@[expose] def S2POracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => p.eval n) V L}

/-- Symmetric polynomial time `S_2P`. -/
@[expose] def S2P (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => p.eval n) V L}

/-- Relativized symmetric exponential time `S_2E^A`: witnesses of length `2 ^ (k * n)` verified
in time polynomial in `|(a, (π₁, π₂))|` (hence `2 ^ O(n)` on valid witnesses) with oracle `A`. -/
@[expose] def S2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => 2 ^ (k * n)) V L}

/-- Symmetric exponential time `S_2E`. -/
@[expose] def S2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => 2 ^ (k * n)) V L}

/-- Relativized two-quantifier alternating exponential time `Σ_2E^A`. -/
@[expose] def Sigma2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      ∀ a, a ∈ L ↔
        ∃ u : List Bool, u.length = 2 ^ (k * (enc a).length) ∧
          ∀ v : List Bool, v.length = 2 ^ (k * (enc a).length) → V (a, (u, v)) = true}

/-- Two-quantifier alternating exponential time `Σ_2E`. -/
@[expose] def Sigma2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      ∀ a, a ∈ L ↔
        ∃ u : List Bool, u.length = 2 ^ (k * (enc a).length) ∧
          ∀ v : List Bool, v.length = 2 ^ (k * (enc a).length) → V (a, (u, v)) = true}

/-- Relativized co-two-quantifier alternating exponential time `Π_2E^A`. -/
@[expose] def Pi2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ Sigma2EOracle A enc}

/-- Co-two-quantifier alternating exponential time `Π_2E`. -/
@[expose] def Pi2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ Sigma2E enc}

/-! ### Relativized Zero-Error Probabilistic Classes (`ZPP^O`, `ZPP^{NP}`, `ZPE^O`, `ZPE^{NP}`) -/

/-- Zero-error probabilistic decision condition with random-tape length `T (enc a).length`: every
non-`none` output is exact, and at least half of all random tapes produce an output. -/
@[expose] def DecidesWithZeroErrorAt (enc : α ↪ List Bool) (T : ℕ → ℕ)
    (V : α × List Bool → Option Bool) (L : Set α) : Prop :=
  ∀ a,
    (∀ r : Fin (T (enc a).length) → Bool, ∀ b, V (a, List.ofFn r) = some b →
      (b = true ↔ a ∈ L)) ∧
    2 ^ T (enc a).length ≤
      2 * acceptCount (fun x => (V x).isSome) a (T (enc a).length)

/-- Relativized `ZPP^O`: zero-error probabilistic polynomial time with oracle `O`. -/
@[expose] def ZPPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroError enc p V L}

/-- Zero-error probabilistic polynomial time with an `NP` oracle (`ZPP^{NP}`). -/
@[expose] def ZPPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPPWithOracle O enc

/-- Relativized `ZPP^{NP^A}`: zero-error probabilistic polynomial time with an `NP^A` oracle. -/
@[expose] def ZPPNPOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NPWithOracle A encBits, ZPPWithOracle O enc

/-- Relativized `ZPE^O`: zero-error probabilistic exponential time with oracle `O`. -/
@[expose] def ZPEWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroErrorAt enc (fun n => 2 ^ (k * n)) V L}

/-- Zero-error probabilistic exponential time with an `NP` oracle (`ZPE^{NP}`). -/
@[expose] def ZPENP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPEWithOracle O enc

/-- Relativized `ZPE^{NP^A}`: zero-error probabilistic exponential time with an `NP^A` oracle. -/
@[expose] def ZPENPOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NPWithOracle A encBits, ZPEWithOracle O enc

/-! ### Empty-Oracle Equivalences and Structural Inclusions -/

/-- Relative to the empty oracle, `S2POracle ∅` coincides with `S2P`. -/
theorem S2POracle_empty_eq_S2P (enc : α ↪ List Bool) :
    S2POracle ∅ enc = S2P enc := by
  ext L
  refine ⟨fun ⟨p, V, hV, hS⟩ => ⟨p, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨p, V, hV, hS⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `S2EOracle ∅` coincides with `S2E`. -/
theorem S2EOracle_empty_eq_S2E (enc : α ↪ List Bool) :
    S2EOracle ∅ enc = S2E enc := by
  ext L
  refine ⟨fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `Sigma2EOracle ∅` coincides with `Sigma2E`. -/
theorem Sigma2EOracle_empty_eq_Sigma2E (enc : α ↪ List Bool) :
    Sigma2EOracle ∅ enc = Sigma2E enc := by
  ext L
  refine ⟨fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `Pi2EOracle ∅` coincides with `Pi2E`. -/
theorem Pi2EOracle_empty_eq_Pi2E (enc : α ↪ List Bool) :
    Pi2EOracle ∅ enc = Pi2E enc := by
  ext L
  simp only [Pi2EOracle, Pi2E, Set.mem_ofPred_eq, Sigma2EOracle_empty_eq_Sigma2E]

/-- Relative to the empty oracle, `ZPPWithOracle ∅` coincides with `Cslib.Complexity.ZPP`. -/
theorem ZPPWithOracle_empty_eq_ZPP (enc : α ↪ List Bool) :
    ZPPWithOracle ∅ enc = ZPP enc := by
  ext L
  refine ⟨fun ⟨p, V, hV, hZ⟩ => ⟨p, V, hV.computableInPolyTime empty_mem_P, hZ⟩,
    fun ⟨p, V, hV, hZ⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle ∅, hZ⟩⟩

/-- Relative to the empty oracle, `ZPPNPOracle ∅` coincides with `ZPPNP`. -/
theorem ZPPNPOracle_empty_eq_ZPPNP (enc : α ↪ List Bool) :
    ZPPNPOracle ∅ enc = ZPPNP enc := by
  simp only [ZPPNPOracle, ZPPNP, NPWithOracle_eq_NP empty_mem_P]

/-- Relative to the empty oracle, `ZPENPOracle ∅` coincides with `ZPENP`. -/
theorem ZPENPOracle_empty_eq_ZPENP (enc : α ↪ List Bool) :
    ZPENPOracle ∅ enc = ZPENP enc := by
  simp only [ZPENPOracle, ZPENP, NPWithOracle_eq_NP empty_mem_P]

/-- `S_2P^A` is closed under complement (swap `π₁` and `π₂` and negate `V`). -/
theorem compl_mem_S2POracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ S2POracle A enc) : Lᶜ ∈ S2POracle A enc := by
  obtain ⟨p, V, hV, hS⟩ := hL
  have hswap : ComputableInPolyTime
      (fun x : α × (List Bool × List Bool) => (x.1, (x.2.2, x.2.1)))
      (encPair enc (encPair encBits encBits)) (encPair enc (encPair encBits encBits)) := by
    fun_prop
  refine ⟨p, fun x => !V (x.1, (x.2.2, x.2.1)),
    (hV.preprocess hswap).map ComputableInPolyTime.bool_not, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨π₂, hlen, hπ₂⟩ := (hS a).2 ha
    exact ⟨π₂, hlen, fun π₁ hπ₁ => by simp [hπ₂ π₁ hπ₁]⟩
  · intro ha
    have ha' : a ∈ L := not_not.mp ha
    obtain ⟨π₁, hlen, hπ₁⟩ := (hS a).1 ha'
    exact ⟨π₁, hlen, fun π₂ hπ₂ => by simp [hπ₁ π₂ hπ₂]⟩

/-- `S_2P` is closed under complement. -/
theorem compl_mem_S2P {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ S2P enc) :
    Lᶜ ∈ S2P enc := by
  rw [← S2POracle_empty_eq_S2P] at hL ⊢
  exact compl_mem_S2POracle hL

/-- `S_2E^A` is closed under complement (swap `π₁` and `π₂` and negate `V`). -/
theorem compl_mem_S2EOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ S2EOracle A enc) : Lᶜ ∈ S2EOracle A enc := by
  obtain ⟨k, V, hV, hS⟩ := hL
  have hswap : ComputableInPolyTime
      (fun x : α × (List Bool × List Bool) => (x.1, (x.2.2, x.2.1)))
      (encPair enc (encPair encBits encBits)) (encPair enc (encPair encBits encBits)) := by
    fun_prop
  refine ⟨k, fun x => !V (x.1, (x.2.2, x.2.1)),
    (hV.preprocess hswap).map ComputableInPolyTime.bool_not, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨π₂, hlen, hπ₂⟩ := (hS a).2 ha
    exact ⟨π₂, hlen, fun π₁ hπ₁ => by simp [hπ₂ π₁ hπ₁]⟩
  · intro ha
    have ha' : a ∈ L := not_not.mp ha
    obtain ⟨π₁, hlen, hπ₁⟩ := (hS a).1 ha'
    exact ⟨π₁, hlen, fun π₂ hπ₂ => by simp [hπ₁ π₂ hπ₂]⟩

/-- `S_2E` is closed under complement. -/
theorem compl_mem_S2E {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ S2E enc) :
    Lᶜ ∈ S2E enc := by
  rw [← S2EOracle_empty_eq_S2E] at hL ⊢
  exact compl_mem_S2EOracle hL

/-- Every language in `S_2E^A` lies in `Σ_2E^A`. -/
theorem S2EOracle_subset_Sigma2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    S2EOracle A enc ⊆ Sigma2EOracle A enc := by
  rintro L ⟨k, V, hV, hS⟩
  refine ⟨k, V, hV, fun a => ⟨fun ha => (hS a).1 ha, fun ⟨u, hu, hvu⟩ => ?_⟩⟩
  by_contra ha
  obtain ⟨v, hv, huv⟩ := (hS a).2 ha
  have h1 := hvu v hv
  have h2 := huv u hu
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Every language in `S_2E^A` lies in `Σ_2E^A ∩ Π_2E^A`. -/
theorem S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    S2EOracle A enc ⊆ Sigma2EOracle A enc ∩ Pi2EOracle A enc :=
  fun _ hL =>
    ⟨S2EOracle_subset_Sigma2EOracle A enc hL,
      S2EOracle_subset_Sigma2EOracle A enc (compl_mem_S2EOracle hL)⟩

/-- Every language in `S_2E` lies in `Σ_2E ∩ Π_2E`. -/
theorem S2E_subset_Sigma2E_inter_Pi2E (enc : α ↪ List Bool) :
    S2E enc ⊆ Sigma2E enc ∩ Pi2E enc := by
  rw [← S2EOracle_empty_eq_S2E, ← Sigma2EOracle_empty_eq_Sigma2E, ← Pi2EOracle_empty_eq_Pi2E]
  exact S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle ∅ enc

/-! ### Single-Valued Search Algorithms (`FΣ_2P`, `FS_2P`, `FZPP^{NP}`) -/

/-- Output predicate of a single-valued `FΣ_2P` search algorithm. -/
@[expose] def FSigma2POutputs (enc : α ↪ List Bool) (ℓ : Polynomial ℕ)
    (V : α × (List Bool × List Bool) → Option (List Bool)) (a : α) (y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length ∧
    ∀ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = some y) ∧
  (∀ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length →
    ∃ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length ∧
      (V (a, (π₁, π₂)) = some y ∨ V (a, (π₁, π₂)) = none))

/-- Single-valuedness of `FSigma2POutputs`: at most one output string `y` satisfies the condition
on any input `a`. -/
theorem FSigma2POutputs.unique {enc : α ↪ List Bool} {ℓ : Polynomial ℕ}
    {V : α × (List Bool × List Bool) → Option (List Bool)} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FSigma2POutputs enc ℓ V a y₁) (h₂ : FSigma2POutputs enc ℓ V a y₂) :
    y₁ = y₂ := by
  obtain ⟨π₁, hπ₁, hall⟩ := h₁.1
  obtain ⟨π₂, hπ₂, hor⟩ := h₂.2 π₁ hπ₁
  have hv := hall π₂ hπ₂
  rw [hv] at hor
  rcases hor with heq | hnone
  · exact Option.some.inj heq
  · exact nomatch hnone

/-- A relativized single-valued `FΣ_2P^A` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFSigma2POracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → Option (List Bool)),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) (encOption encBits) ∧
      ∀ a, ∃ y, FSigma2POutputs enc ℓ V a y ∧ R a y

/-- A single-valued `FΣ_2P` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFSigma2P (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → Option (List Bool)),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) (encOption encBits) ∧
      ∀ a, ∃ y, FSigma2POutputs enc ℓ V a y ∧ R a y

/-- Output predicate of a single-valued symmetric `FS_2P` search algorithm. -/
@[expose] def FS2POutputs (enc : α ↪ List Bool) (ℓ : Polynomial ℕ)
    (V : α × (List Bool × List Bool) → List Bool) (a : α) (y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length ∧
    ∀ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = y) ∧
  (∃ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length ∧
    ∀ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = y)

/-- Single-valuedness of `FS2POutputs`: at most one output string `y` satisfies the symmetric
witness condition on any input `a`. -/
theorem FS2POutputs.unique {enc : α ↪ List Bool} {ℓ : Polynomial ℕ}
    {V : α × (List Bool × List Bool) → List Bool} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FS2POutputs enc ℓ V a y₁) (h₂ : FS2POutputs enc ℓ V a y₂) :
    y₁ = y₂ := by
  obtain ⟨π₁, hπ₁, hall₁⟩ := h₁.1
  obtain ⟨π₂, hπ₂, hall₂⟩ := h₂.2
  exact (hall₁ π₂ hπ₂).symm.trans (hall₂ π₁ hπ₁)

/-- A relativized single-valued `FS_2P^A` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFS2POracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBits ∧
      ∀ a, ∃ y, FS2POutputs enc ℓ V a y ∧ R a y

/-- A single-valued `FS_2P` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFS2P (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBits ∧
      ∀ a, ∃ y, FS2POutputs enc ℓ V a y ∧ R a y

/-- Every single-valued `FS_2P^A` algorithm yields a single-valued `FΣ_2P^A` algorithm. -/
theorem SingleValuedFS2POracle.toFSigma2POracle {A : Set (List Bool)} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (h : SingleValuedFS2POracle A enc R) :
    SingleValuedFSigma2POracle A enc R := by
  obtain ⟨ℓ, V, hV, hspec⟩ := h
  refine ⟨ℓ, fun x => some (V x), hV.map (ComputableInPolyTime.optionSome encBits), fun a => ?_⟩
  obtain ⟨y, ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩, hR⟩ := hspec a
  exact ⟨y, ⟨⟨π₁, hπ₁, fun q hq => by simp [hall₁ q hq]⟩,
    fun p hp => ⟨π₂, hπ₂, Or.inl (by simp [hall₂ p hp])⟩⟩, hR⟩

/-- Relative to the empty oracle, `SingleValuedFSigma2POracle ∅` coincides with
`SingleValuedFSigma2P`. -/
theorem singleValuedFSigma2POracle_empty_iff {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} :
    SingleValuedFSigma2POracle ∅ enc R ↔ SingleValuedFSigma2P enc R :=
  ⟨fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTime empty_mem_P, h⟩,
    fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTimeWithOracle ∅, h⟩⟩

/-- Relative to the empty oracle, `SingleValuedFS2POracle ∅` coincides with
`SingleValuedFS2P`. -/
theorem singleValuedFS2POracle_empty_iff {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    SingleValuedFS2POracle ∅ enc R ↔ SingleValuedFS2P enc R :=
  ⟨fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTime empty_mem_P, h⟩,
    fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTimeWithOracle ∅, h⟩⟩

/-- Output predicate of a single-valued (zero-error pseudodeterministic) `FZPP` search algorithm:
every non-`none` output equals the canonical string `y`, and at least a `2 / 3` fraction of all
random tapes succeed. -/
@[expose] def FZPPOutputs (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Option (List Bool)) (a : α) (y : List Bool) : Prop :=
  (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ z, V (a, List.ofFn r) = some z → z = y) ∧
  2 * 2 ^ p.eval (enc a).length ≤
    3 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length)

/-- Single-valuedness of `FZPPOutputs`: at most one string `y` can be output with probability at
least `2 / 3`. -/
theorem FZPPOutputs.unique {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Option (List Bool)} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FZPPOutputs enc p V a y₁) (h₂ : FZPPOutputs enc p V a y₂) :
    y₁ = y₂ := by
  have hpos : 0 < acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) := by
    have hpow : 0 < 2 ^ p.eval (enc a).length := Nat.two_pow_pos _
    linarith [h₁.2]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hr
  obtain ⟨z, hz⟩ := hr
  exact (h₁.1 r z hz).symm.trans (h₂.1 r z hz)

/-- A single-valued `FZPP^O` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Option (List Bool)),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBits) ∧
      ∀ a, ∃ y, FZPPOutputs enc p V a y ∧ R a y

/-- A single-valued `FZPP^{NP}` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPNP (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ O ∈ NP encBits, SingleValuedFZPPWithOracle O enc R

/-- A relativized single-valued `FZPP^{NP^A}` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPNPOracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ O ∈ NPWithOracle A encBits, SingleValuedFZPPWithOracle O enc R

end CslibFrontier.Computability.Complexity
