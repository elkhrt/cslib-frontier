module

public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import Mathlib.Topology.Baire.Lemmas

import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Topology.Constructions

/-!
# Resource-Bounded Baire Category and Banach–Mazur Games

Resource-bounded Baire category on Cantor space, formulated through constructors and Banach–Mazur
games over binary strings ordered by the standard enumeration `stdWord`. Every proof in this module
uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CslibFrontier.Computability.Complexity.IsConstructor`: a total function `δ : {0,1}* → {0,1}*`
  strictly extending every input word as a proper prefix.
* `CslibFrontier.Computability.Complexity.constructorResult`: the unique language whose
  characteristic sequence extends all iterates `δ^[n] []`.
* `CslibFrontier.Computability.Complexity.playResult`,
  `CslibFrontier.Computability.Complexity.IsWinningStrategy`,
  `CslibFrontier.Computability.Complexity.PlayerIIWins`: plays and Player II winning strategies in
  the Banach–Mazur game `G[X; Γ₁, Γ₂]`.
* `CslibFrontier.Computability.Complexity.resultClass`: the result class `R(Δ)` of constructors in
  `Δ`.
* `CslibFrontier.Computability.Complexity.IsMeager`,
  `CslibFrontier.Computability.Complexity.IsComeager`,
  `CslibFrontier.Computability.Complexity.IsMeagerIn`,
  `CslibFrontier.Computability.Complexity.IsComeagerIn`: resource-bounded meagerness and
  comeagerness.
* `CslibFrontier.Computability.Complexity.FP`: polynomial-time computable functions
  `{0,1}* → {0,1}*`.
* `CslibFrontier.Computability.Complexity.charSeq`,
  `CslibFrontier.Computability.Complexity.langOfSeq`: characteristic sequences identifying languages
  with points of Cantor space `ℕ → Bool`.

## Main results

* `CslibFrontier.Computability.Complexity.charPrefix_constructorResult`,
  `CslibFrontier.Computability.Complexity.constructorResult_unique`: existence and uniqueness of
  the result of a constructor.
* `CslibFrontier.Computability.Complexity.not_isMeager_resultClass`,
  `CslibFrontier.Computability.Complexity.not_isMeagerIn_resultClass`: the resource-bounded Baire
  category theorem (`R(Δ)` is not `Δ`-meager).
* `CslibFrontier.Computability.Complexity.resultClass_univ`: `R(all) = Set.univ`.
* `CslibFrontier.Computability.Complexity.resultClass_FP`: `R(p) = E`.
* `CslibFrontier.Computability.Complexity.isMeagre_image_charSeq_iff_playerIIWins`: the classical
  Banach–Mazur theorem characterizing topological meagerness on Cantor space `ℕ → Bool` by winning
  strategies for Player II in `G[X; all, all]`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Cslib.Complexity.Measure Turing.MultiTapeTM Filter Topology Set

/-! ### Constructors and their results -/

/-- A *constructor* is a total function `δ : {0,1}* → {0,1}*` that strictly extends every binary
word as a proper prefix. -/
def IsConstructor (δ : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, x <+: δ x ∧ x.length < (δ x).length

theorem isConstructor_iff {δ : List Bool → List Bool} :
    IsConstructor δ ↔ ∀ x : List Bool, x <+: δ x ∧ x.length < (δ x).length :=
  Iff.rfl

/-- Proper-prefix characterization of a constructor: `x <+: δ x` and `x ≠ δ x`. -/
theorem isConstructor_iff_prefix_ne {δ : List Bool → List Bool} :
    IsConstructor δ ↔ ∀ x : List Bool, x <+: δ x ∧ x ≠ δ x := by
  refine forall_congr' fun x => and_congr_right fun hpref => ⟨fun hlt heq => ?_, fun hne => ?_⟩
  · rw [← heq] at hlt; exact lt_irrefl _ hlt
  · exact lt_of_le_of_ne hpref.length_le fun hlen =>
      hne (hpref.eq_of_length hlen)

namespace IsConstructor

variable {γ δ : List Bool → List Bool}

/-- A constructor maps each word to a prefix of its image. -/
theorem prefix_apply (h : IsConstructor δ) (x : List Bool) : x <+: δ x :=
  (h x).1

/-- A constructor strictly increases word length. -/
theorem length_lt_apply (h : IsConstructor δ) (x : List Bool) : x.length < (δ x).length :=
  (h x).2

/-- The composition of two constructors is a constructor. -/
theorem comp (hδ : IsConstructor δ) (hγ : IsConstructor γ) : IsConstructor (δ ∘ γ) := fun x =>
  ⟨(hγ x).1.trans (hδ (γ x)).1, (hγ x).2.trans (hδ (γ x)).2⟩

/-- Iterating a constructor `n` times from `z` produces a word of length at least `|z| + n`. -/
theorem le_length_iterate (h : IsConstructor δ) (z : List Bool) (n : ℕ) :
    z.length + n ≤ (δ^[n] z).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hlt := h.length_lt_apply (δ^[n] z)
    omega

/-- Iterating a constructor `n` times from `[]` has length at least `n`. -/
theorem le_length_iterate_nil (h : IsConstructor δ) (n : ℕ) :
    n ≤ (δ^[n] []).length := by
  simpa using h.le_length_iterate [] n

/-- Earlier iterates of a constructor are prefixes of later iterates. -/
theorem iterate_prefix (h : IsConstructor δ) (z : List Bool) {m n : ℕ} (hmn : m ≤ n) :
    δ^[m] z <+: δ^[n] z := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h.prefix_apply _)

/-- Bits of constructor iterates stabilize once the iterate length exceeds the bit position. -/
theorem getD_iterate_eq (h : IsConstructor δ) (z : List Bool) {m n j : ℕ}
    (hm : j < (δ^[m] z).length) (hn : j < (δ^[n] z).length) :
    (δ^[m] z).getD j false = (δ^[n] z).getD j false := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (by omega)).symm
  rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hn]
  exact (h.iterate_prefix z hmn).getElem hm

end IsConstructor

/-- The *result* `R(δ)` of a constructor `δ`: the language whose characteristic sequence along
`stdWord` extends `δ^[n] []` for every `n`. -/
def constructorResult (δ : List Bool → List Bool) : Set (List Bool) :=
  {w | (δ^[stdIndex w + 1] []).getD (stdIndex w) false = true}

/-- A word `w` belongs to `constructorResult δ` iff bit `stdIndex w` of `δ^[n] []` is `true` for
any iterate whose length exceeds `stdIndex w`. -/
theorem mem_constructorResult_iff_of_lt {δ : List Bool → List Bool} (hδ : IsConstructor δ)
    {w : List Bool} {n : ℕ} (hn : stdIndex w < (δ^[n] []).length) :
    w ∈ constructorResult δ ↔ (δ^[n] []).getD (stdIndex w) false = true := by
  have hm : stdIndex w < (δ^[stdIndex w + 1] []).length :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (hδ.le_length_iterate_nil _)
  simp only [constructorResult, Set.mem_ofPred_eq]
  rw [hδ.getD_iterate_eq [] hm hn]

/-- The characteristic prefix of `constructorResult δ` of length `|δ^[n] []|` equals `δ^[n] []`. -/
theorem charPrefix_constructorResult {δ : List Bool → List Bool} (hδ : IsConstructor δ) (n : ℕ) :
    charPrefix (constructorResult δ) (δ^[n] []).length = δ^[n] [] := by
  refine charPrefix_eq_iff.mpr fun j hj => ?_
  rw [mem_constructorResult_iff_of_lt hδ (by rwa [stdIndex_stdWord]), stdIndex_stdWord,
    List.getD_eq_getElem _ _ hj]

/-- `constructorResult δ` lies in the cylinder of every iterate `δ^[n] []`. -/
theorem constructorResult_mem_cylinder {δ : List Bool → List Bool} (hδ : IsConstructor δ) (n : ℕ) :
    constructorResult δ ∈ cylinder (δ^[n] []) :=
  mem_cylinder_iff.mpr (charPrefix_constructorResult hδ n)

/-- Uniqueness of the result of a constructor: any language whose characteristic sequence extends
`δ^[n] []` for every `n` equals `constructorResult δ`. -/
theorem constructorResult_unique {δ : List Bool → List Bool} (hδ : IsConstructor δ)
    {L : Set (List Bool)} (hL : ∀ n, L ∈ cylinder (δ^[n] [])) :
    L = constructorResult δ := by
  ext w
  set n := stdIndex w + 1
  have hlen : stdIndex w < (δ^[n] []).length :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (hδ.le_length_iterate_nil n)
  have hLw := charPrefix_eq_iff.mp (mem_cylinder_iff.mp (hL n)) (stdIndex w) hlen
  have hRw := charPrefix_eq_iff.mp (charPrefix_constructorResult hδ n) (stdIndex w) hlen
  rw [stdWord_stdIndex] at hLw hRw
  exact hLw.symm.trans hRw

/-- Composing a constructor with itself produces the same result language: `R(δ ∘ δ) = R(δ)`. -/
theorem constructorResult_comp_self {δ : List Bool → List Bool} (hδ : IsConstructor δ) :
    constructorResult (δ ∘ δ) = constructorResult δ := by
  refine (constructorResult_unique (hδ.comp hδ) fun n => ?_).symm
  have hiter : (δ ∘ δ)^[n] [] = δ^[2 * n] [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply,
        show 2 * (n + 1) = 2 * n + 2 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  rw [hiter]
  exact constructorResult_mem_cylinder hδ (2 * n)

/-! ### Banach–Mazur games and resource-bounded category -/

/-- The result `R(γ, δ) = R(δ ∘ γ)` of a play of the Banach–Mazur game between strategies `γ`
and `δ`. -/
def playResult (γ δ : List Bool → List Bool) : Set (List Bool) :=
  constructorResult (δ ∘ γ)

/-- Unfolding `playResult` to `constructorResult` of the composite constructor. -/
theorem playResult_eq (γ δ : List Bool → List Bool) :
    playResult γ δ = constructorResult (δ ∘ γ) := by
  unfold playResult
  rfl

/-- `δ` is a winning strategy for Player II in the Banach–Mazur game `G[X; Γ₁, Γ₂]`. -/
def IsWinningStrategy (X : Set (Set (List Bool))) (Γ₁ Γ₂ : Set (List Bool → List Bool))
    (δ : List Bool → List Bool) : Prop :=
  IsConstructor δ ∧ δ ∈ Γ₂ ∧ ∀ γ, IsConstructor γ → γ ∈ Γ₁ → playResult γ δ ∉ X

/-- Player II has a winning strategy in the Banach–Mazur game `G[X; Γ₁, Γ₂]`. -/
def PlayerIIWins (X : Set (Set (List Bool))) (Γ₁ Γ₂ : Set (List Bool → List Bool)) : Prop :=
  ∃ δ, IsWinningStrategy X Γ₁ Γ₂ δ

/-- The *result class* `R(Δ)` of a resource bound `Δ`: all languages constructed by constructors
in `Δ`. -/
def resultClass (Δ : Set (List Bool → List Bool)) : Set (Set (List Bool)) :=
  {L | ∃ δ ∈ Δ, IsConstructor δ ∧ constructorResult δ = L}

theorem mem_resultClass_iff {Δ : Set (List Bool → List Bool)} {L : Set (List Bool)} :
    L ∈ resultClass Δ ↔ ∃ δ ∈ Δ, IsConstructor δ ∧ constructorResult δ = L :=
  Iff.rfl

/-- `X` is *`Δ`-meager* if Player II has a winning strategy in `G[X; all, Δ]`. -/
def IsMeager (Δ : Set (List Bool → List Bool)) (X : Set (Set (List Bool))) : Prop :=
  PlayerIIWins X Set.univ Δ

/-- Characterization of `Δ`-meagerness. -/
theorem isMeager_iff {Δ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))} :
    IsMeager Δ X ↔
      ∃ δ, IsConstructor δ ∧ δ ∈ Δ ∧ ∀ γ, IsConstructor γ → playResult γ δ ∉ X := by
  simp only [IsMeager, PlayerIIWins, IsWinningStrategy, Set.mem_univ, forall_true_left]

/-- `X` is *`Δ`-comeager* if its complement is `Δ`-meager. -/
def IsComeager (Δ : Set (List Bool → List Bool)) (X : Set (Set (List Bool))) : Prop :=
  IsMeager Δ Xᶜ

/-- `X` is *meager in `R(Δ)`* if `X ∩ R(Δ)` is `Δ`-meager. -/
def IsMeagerIn (Δ : Set (List Bool → List Bool)) (X : Set (Set (List Bool))) : Prop :=
  IsMeager Δ (X ∩ resultClass Δ)

/-- Characterization of meagerness in `R(Δ)`. -/
theorem isMeagerIn_iff {Δ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))} :
    IsMeagerIn Δ X ↔ IsMeager Δ (X ∩ resultClass Δ) :=
  Iff.rfl

/-- `X` is *comeager in `R(Δ)`* if its complement is meager in `R(Δ)`. -/
def IsComeagerIn (Δ : Set (List Bool → List Bool)) (X : Set (Set (List Bool))) : Prop :=
  IsMeagerIn Δ Xᶜ

/-- Characterization of comeagerness in `R(Δ)`. -/
theorem isComeagerIn_iff {Δ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))} :
    IsComeagerIn Δ X ↔ IsMeagerIn Δ Xᶜ :=
  Iff.rfl

/-- Subsets of `Δ`-meager classes are `Δ`-meager. -/
theorem IsMeager.mono {Δ : Set (List Bool → List Bool)} {X Y : Set (Set (List Bool))}
    (hY : IsMeager Δ Y) (hXY : X ⊆ Y) : IsMeager Δ X :=
  let ⟨δ, hδ, hΔ, hwin⟩ := hY
  ⟨δ, hδ, hΔ, fun γ hγ hγ₁ hmem => hwin γ hγ hγ₁ (hXY hmem)⟩

/-- Enlarging the resource bound preserves meagerness. -/
theorem IsMeager.mono_bound {Δ₁ Δ₂ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))}
    (hX : IsMeager Δ₁ X) (hΔ : Δ₁ ⊆ Δ₂) : IsMeager Δ₂ X :=
  let ⟨δ, hδ, hmem, hwin⟩ := hX
  ⟨δ, hδ, hΔ hmem, hwin⟩

/-- `Δ`-meagerness implies meagerness in `R(Δ)`. -/
theorem IsMeager.isMeagerIn {Δ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))}
    (hX : IsMeager Δ X) : IsMeagerIn Δ X :=
  hX.mono Set.inter_subset_left

/-- Subsets of classes meager in `R(Δ)` are meager in `R(Δ)`. -/
theorem IsMeagerIn.mono {Δ : Set (List Bool → List Bool)} {X Y : Set (Set (List Bool))}
    (hY : IsMeagerIn Δ Y) (hXY : X ⊆ Y) : IsMeagerIn Δ X :=
  IsMeager.mono hY (Set.inter_subset_inter_left _ hXY)

/-- Supersets of classes comeager in `R(Δ)` are comeager in `R(Δ)`. -/
theorem IsComeagerIn.mono {Δ : Set (List Bool → List Bool)} {X Y : Set (Set (List Bool))}
    (hX : IsComeagerIn Δ X) (hXY : X ⊆ Y) : IsComeagerIn Δ Y :=
  IsMeagerIn.mono hX (Set.compl_subset_compl.mpr hXY)

/-- `X` is meager in `R(Δ)` iff `Xᶜ` is comeager in `R(Δ)`. -/
theorem isComeagerIn_compl_iff {Δ : Set (List Bool → List Bool)} {X : Set (Set (List Bool))} :
    IsComeagerIn Δ Xᶜ ↔ IsMeagerIn Δ X := by
  simp only [IsComeagerIn, compl_compl]

/-- **The Resource-Bounded Baire Category Theorem**: for any resource bound `Δ`, the
result class `R(Δ)` is not `Δ`-meager. -/
theorem not_isMeager_resultClass (Δ : Set (List Bool → List Bool)) :
    ¬ IsMeager Δ (resultClass Δ) := by
  rintro ⟨δ, hδ, hΔ, hwin⟩
  have hself : playResult δ δ ∈ resultClass Δ := by
    refine ⟨δ, hΔ, hδ, ?_⟩
    exact (constructorResult_comp_self hδ).symm
  exact hwin δ hδ trivial hself

/-- `R(Δ)` is not meager in `R(Δ)`. -/
theorem not_isMeagerIn_resultClass (Δ : Set (List Bool → List Bool)) :
    ¬ IsMeagerIn Δ (resultClass Δ) := by
  simpa only [IsMeagerIn, Set.inter_self] using not_isMeager_resultClass Δ

/-- Every class meager in `R(Δ)` omits at least one language in `R(Δ)`. -/
theorem IsMeagerIn.exists_mem_resultClass_notMem {Δ : Set (List Bool → List Bool)}
    {X : Set (Set (List Bool))} (hX : IsMeagerIn Δ X) :
    ∃ L ∈ resultClass Δ, L ∉ X := by
  by_contra! h
  have hsub : resultClass Δ ⊆ X ∩ resultClass Δ := fun L hL => ⟨h L hL, hL⟩
  exact not_isMeager_resultClass Δ (IsMeager.mono hX hsub)

/-- Every class comeager in `R(Δ)` contains at least one language in `R(Δ)`. -/
theorem IsComeagerIn.exists_mem_resultClass_mem {Δ : Set (List Bool → List Bool)}
    {X : Set (Set (List Bool))} (hX : IsComeagerIn Δ X) :
    ∃ L ∈ resultClass Δ, L ∈ X := by
  obtain ⟨L, hL, hnot⟩ := hX.exists_mem_resultClass_notMem
  exact ⟨L, hL, not_not.mp hnot⟩

/-! ### Result classes for `all` and `p` (`FP`) -/

/-- The class `FP` of polynomial-time computable functions `{0,1}* → {0,1}*`. -/
def FP : Set (List Bool → List Bool) :=
  {f | ComputableInPolyTime f encBits encBits}

theorem mem_FP_iff {f : List Bool → List Bool} :
    f ∈ FP ↔ ComputableInPolyTime f encBits encBits :=
  Iff.rfl

/-- Extending a prefix by one bit according to a language `L` constructs `L`. -/
private noncomputable def oneBitConstructor (L : Set (List Bool)) (z : List Bool) : List Bool := by
  classical
  exact z ++ [decide (stdWord z.length ∈ L)]

private theorem isConstructor_oneBitConstructor (L : Set (List Bool)) :
    IsConstructor (oneBitConstructor L) := fun z => by
  simp only [oneBitConstructor, List.prefix_append, List.length_append, List.length_singleton,
    lt_add_iff_pos_right, Nat.zero_lt_one, and_self]

private theorem iterate_oneBitConstructor (L : Set (List Bool)) (n : ℕ) :
    (oneBitConstructor L)^[n] [] = charPrefix L n := by
  classical
  have hlen (k : ℕ) : ((oneBitConstructor L)^[k] []).length = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp [oneBitConstructor, ih]
  have hbits (k : ℕ) : ∀ j (hj : j < ((oneBitConstructor L)^[k] []).length),
      stdWord j ∈ L ↔ ((oneBitConstructor L)^[k] [])[j] = true := by
    induction k with
    | zero => intro j hj; simp at hj
    | succ k ih =>
      intro j hj
      have hlenk := hlen k
      have hstep : (oneBitConstructor L)^[k + 1] [] =
          (oneBitConstructor L)^[k] [] ++ [decide (stdWord k ∈ L)] := by
        rw [Function.iterate_succ_apply']
        simp [oneBitConstructor, hlenk]
      simp only [hstep] at hj ⊢
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by omega)]
        exact ih j (by omega)
      · have hjeq : j = k := by simp [hlenk] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simp [hlenk]
  have heq := charPrefix_eq_iff.mpr fun j hj => (hbits n j hj).symm
  rw [hlen n] at heq
  exact heq.symm

private theorem constructorResult_oneBitConstructor (L : Set (List Bool)) :
    constructorResult (oneBitConstructor L) = L := by
  refine (constructorResult_unique (isConstructor_oneBitConstructor L) fun n => ?_).symm
  rw [mem_cylinder_iff, iterate_oneBitConstructor, length_charPrefix]

/-- `R(all) = C`: every language is constructed by some constructor. -/
theorem resultClass_univ : resultClass Set.univ = Set.univ := by
  ext L
  simp only [mem_resultClass_iff, Set.mem_univ, true_and, iff_true]
  exact ⟨oneBitConstructor L, isConstructor_oneBitConstructor L,
    constructorResult_oneBitConstructor L⟩

/-- One capped step of simulating a constructor `δ` up to target length `n + 1`. -/
private def cappedConstructorStep (δ : List Bool → List Bool) (n : ℕ) (z : List Bool) :
    List Bool :=
  if n < z.length then z else (δ z).take (n + 1)

private theorem cappedConstructorStep_of_lt {δ : List Bool → List Bool} {n : ℕ} {z : List Bool}
    (h : n < z.length) : cappedConstructorStep δ n z = z := by
  unfold cappedConstructorStep
  simp only [h, ↓reduceIte]

private theorem length_cappedConstructorStep_le (δ : List Bool → List Bool) (n : ℕ)
    {z : List Bool} (hz : z.length ≤ n + 1) :
    (cappedConstructorStep δ n z).length ≤ n + 1 := by
  unfold cappedConstructorStep
  split_ifs
  · exact hz
  · exact List.length_take_le _ _

private theorem length_iterate_cappedConstructorStep_le (δ : List Bool → List Bool) (n k : ℕ) :
    ((cappedConstructorStep δ n)^[k] []).length ≤ n + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact length_cappedConstructorStep_le δ n ih

/-- Stronger invariant for `cappedConstructorStep`: either the iterate agrees identically with
`δ^[k] []`, or it already has length `n + 1` and equals `(δ^[m] []).take (n + 1)` for some `m`. -/
private theorem iterate_cappedConstructorStep_inv (δ : List Bool → List Bool) (n k : ℕ) :
    (cappedConstructorStep δ n)^[k] [] = δ^[k] [] ∨
      (((cappedConstructorStep δ n)^[k] []).length = n + 1 ∧
        ∃ m, (cappedConstructorStep δ n)^[k] [] = (δ^[m] []).take (n + 1) ∧
          n + 1 ≤ (δ^[m] []).length) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with heq | ⟨hlen, m, htake, hm⟩
    · rw [heq]
      unfold cappedConstructorStep
      split_ifs with hgt
      · refine Or.inr ⟨?_, k, ?_, by omega⟩
        · have hle := length_iterate_cappedConstructorStep_le δ n k
          rw [heq] at hle
          omega
        · have hle := length_iterate_cappedConstructorStep_le δ n k
          rw [heq] at hle
          have heqlen : (δ^[k] []).length = n + 1 := by omega
          rw [← heqlen, List.take_length]
      · by_cases hnext : n + 1 ≤ (δ (δ^[k] [])).length
        · refine Or.inr ⟨?_, k + 1, ?_, ?_⟩
          · rw [List.length_take, min_eq_left hnext]
          · rw [Function.iterate_succ_apply']
          · rw [Function.iterate_succ_apply']; exact hnext
        · refine Or.inl ?_
          rw [Function.iterate_succ_apply', List.take_of_length_le (by omega)]
    · rw [cappedConstructorStep_of_lt (by omega)]
      exact Or.inr ⟨hlen, m, htake, hm⟩

private theorem getD_iterate_cappedConstructorStep {δ : List Bool → List Bool}
    (hδ : IsConstructor δ) (n : ℕ) :
    ((cappedConstructorStep δ n)^[n + 1] []).getD n false =
      (δ^[n + 1] []).getD n false := by
  rcases iterate_cappedConstructorStep_inv δ n (n + 1) with heq | ⟨_, m, htake, hm⟩
  · rw [heq]
  · rw [htake, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
      ← List.getD_eq_getElem _ _ (by omega)]
    exact hδ.getD_iterate_eq [] (by omega)
      (lt_of_lt_of_le (Nat.lt_succ_self n) (hδ.le_length_iterate_nil (n + 1)))

private theorem computableInPolyTime_cappedIterate {δ : List Bool → List Bool}
    (hδ : ComputableInPolyTime δ encBits encBits) :
    ComputableInPolyTime (fun n : ℕ => (cappedConstructorStep δ n)^[n + 1] [])
      encUnary encBits := by
  have hstep : ComputableInPolyTime (fun p : ℕ × List Bool => cappedConstructorStep δ p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold cappedConstructorStep
    fun_prop
  exact ComputableInPolyTime.iterateWith (encIn := encUnary) (encState := encBits)
    (encPar := encUnary) (par := id) (count := fun n => n + 1) (init := fun _ => [])
    (step := cappedConstructorStep δ) (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (bound := fun n => n + 1)
    (PolyBounded.of_forall_le 1 1 fun n => by simp [encUnary_apply]) fun n i _ => by
      simpa only [encBits_apply, id_eq] using length_iterate_cappedConstructorStep_le δ n i

private theorem constructorResult_mem_E_of_mem_FP {δ : List Bool → List Bool}
    (hδP : δ ∈ FP) (hδ : IsConstructor δ) :
    constructorResult δ ∈ E encBits := by
  let iter (n : ℕ) : List Bool := (cappedConstructorStep δ n)^[n + 1] []
  have hiter : ComputableInPolyTime iter encUnary encBits :=
    computableInPolyTime_cappedIterate hδP
  let dec (p : List Bool × ℕ) : Bool :=
    ((List.range (2 * p.2)).find? fun j => decide (stdWord j = p.1)).elim false
      fun j => (iter j).getD j false
  have hdec : ComputableInPolyTime dec (encPair encBits encUnary) encBool := by
    unfold dec
    fun_prop
  have hE := setOf_mem_E_of_computableInPolyTime_pad hdec
  convert hE using 1
  ext y
  simp only [Set.mem_ofPred_eq]
  have hy : stdIndex y < 2 * 2 ^ y.length := by
    have := stdIndex_add_two_le y
    rw [pow_succ'] at this
    omega
  have hfind : (List.range (2 * 2 ^ y.length)).find? (fun j => decide (stdWord j = y)) =
      some (stdIndex y) := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.mpr hy, fun j hj => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro rfl
    rw [stdIndex_stdWord] at hj
    exact lt_irrefl _ hj
  simp only [dec, hfind, Option.elim_some, iter, getD_iterate_cappedConstructorStep hδ,
    constructorResult, Set.mem_ofPred_eq]

private theorem mem_resultClass_FP_of_mem_E {L : Set (List Bool)} (hL : L ∈ E encBits) :
    L ∈ resultClass FP := by
  obtain ⟨k, hDT⟩ := mem_E_iff.mp hL
  have hO := computableInO_indicator_of_mem_DTIME hDT
  -- Time and space on `stdWord z.length` are `O(2 ^ (k * |stdWord z.length|))` (`≤ (|z| + 1) ^ k`).
  have hind : ComputableInPolyTime (fun z : List Bool => indicator L (stdWord z.length))
      encBits encBool := by
    obtain ⟨Tsw, Ssw, hTsw, hSsw, hswO⟩ :=
      (show ComputableInPolyTime (fun z : List Bool => stdWord z.length) encBits encBits by
        fun_prop).exists_computableInO
    have hcompO := hO.comp hswO
    refine hcompO.computableInPolyTime ?_ ?_
    · refine hTsw.add ?_
      refine PolyBounded.of_forall_le 1 k fun z => ?_
      rw [one_mul, encBits_apply, mul_comm k, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_length_stdWord_le z.length) k
    · refine hSsw.add ?_
      refine PolyBounded.of_forall_le 1 k fun z => ?_
      rw [one_mul, encBits_apply, mul_comm k, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_length_stdWord_le z.length) k
  have hδP : oneBitConstructor L ∈ FP := by
    have heq : oneBitConstructor L = fun z => z ++ [indicator L (stdWord z.length)] := by
      funext z
      classical
      simp only [oneBitConstructor, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, indicator_eq_true_iff]
    rw [mem_FP_iff, heq]
    fun_prop
  exact ⟨oneBitConstructor L, hδP, isConstructor_oneBitConstructor L,
    constructorResult_oneBitConstructor L⟩

/-- **`R(p) = E`**: the result class of polynomial-time constructors is linear
exponential time `E`. -/
theorem resultClass_FP : resultClass FP = E encBits := by
  ext L
  refine ⟨?_, mem_resultClass_FP_of_mem_E⟩
  rintro ⟨δ, hδP, hδ, rfl⟩
  exact constructorResult_mem_E_of_mem_FP hδP hδ

/-! ### Classical Banach–Mazur theorem on Cantor space `ℕ → Bool` -/

/-- Characteristic sequence of a language in Cantor space `ℕ → Bool` along `stdWord`. -/
noncomputable def charSeq (L : Set (List Bool)) : ℕ → Bool := by
  classical
  exact fun n => decide (stdWord n ∈ L)

/-- Language associated with a point of Cantor space `ℕ → Bool` along `stdIndex`. -/
def langOfSeq (f : ℕ → Bool) : Set (List Bool) :=
  {w | f (stdIndex w) = true}

@[simp]
theorem charSeq_langOfSeq (f : ℕ → Bool) : charSeq (langOfSeq f) = f := by
  funext n
  classical
  simp [charSeq, langOfSeq]

@[simp]
theorem langOfSeq_charSeq (L : Set (List Bool)) : langOfSeq (charSeq L) = L := by
  ext w
  classical
  simp [charSeq, langOfSeq]

theorem charSeq_injective : Function.Injective charSeq := fun L₁ L₂ h => by
  rw [← langOfSeq_charSeq L₁, h, langOfSeq_charSeq L₂]

/-- The basic clopen cylinder in Cantor space `ℕ → Bool` determined by a finite binary prefix. -/
private def cantorCyl (w : List Bool) : Set (ℕ → Bool) :=
  {f | ∀ i (hi : i < w.length), f i = w[i]}

private theorem mem_cantorCyl_iff {w : List Bool} {f : ℕ → Bool} :
    f ∈ cantorCyl w ↔ ∀ i (hi : i < w.length), f i = w[i] :=
  Iff.rfl

private theorem cantorCyl_nil : cantorCyl [] = Set.univ := by
  ext f; simp [cantorCyl]

private theorem cantorCyl_anti {u v : List Bool} (h : u <+: v) :
    cantorCyl v ⊆ cantorCyl u := fun f hf i hi => by
  rw [hf i (lt_of_lt_of_le hi h.length_le), h.getElem hi]

private theorem isOpen_cantorCyl (w : List Bool) : IsOpen (cantorCyl w) := by
  have heq : cantorCyl w = ⋂ i : Fin w.length, {f : ℕ → Bool | f i.1 = w[i.1]} := by
    ext f
    simp only [cantorCyl, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_discrete ({w[i.1]} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ => Bool) i.1)

private theorem cantorCyl_nonempty (w : List Bool) : (cantorCyl w).Nonempty :=
  ⟨fun i => w.getD i false, fun _ hi => List.getD_eq_getElem _ _ hi⟩

private theorem charSeq_mem_cantorCyl_iff {L : Set (List Bool)} {w : List Bool} :
    charSeq L ∈ cantorCyl w ↔ L ∈ cylinder w := by
  rw [mem_cantorCyl_iff, mem_cylinder_iff, charPrefix_eq_iff]
  classical
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp only [charSeq]
  cases w[i] <;> simp

private theorem exists_cantorCyl_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {f : ℕ → Bool} (hf : f ∈ U) :
    ∃ n : ℕ, cantorCyl (List.ofFn fun i : Fin n => f i) ⊆ U := by
  have hnhds : U ∈ 𝓝 f := hU.mem_nhds hf
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  refine ⟨I.sup id + 1, fun g hg => hsub fun i hi => ?_⟩
  have hilt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hge := hg i (by simpa using hilt)
  simp only [List.getElem_ofFn] at hge
  rw [hge]
  exact mem_of_mem_nhds (ht i)

private theorem cantorCyl_disjoint_iff {u v : List Bool} :
    Disjoint (cantorCyl u) (cantorCyl v) ↔ ¬ (u <+: v) ∧ ¬ (v <+: u) := by
  constructor
  · intro hdisj
    refine ⟨fun huv => ?_, fun hvu => ?_⟩
    · obtain ⟨f, hf⟩ := cantorCyl_nonempty v
      exact Set.disjoint_left.mp hdisj (cantorCyl_anti huv hf) hf
    · obtain ⟨f, hf⟩ := cantorCyl_nonempty u
      exact Set.disjoint_left.mp hdisj hf (cantorCyl_anti hvu hf)
  · rintro ⟨huv, hvu⟩
    rw [Set.disjoint_left]
    intro f hfu hfv
    rcases le_total u.length v.length with hlen | hlen
    · apply huv
      refine List.prefix_iff_eq_take.mpr ?_
      refine List.ext_getElem (by rw [List.length_take, min_eq_left hlen]) fun i hi _ => ?_
      rw [List.getElem_take, ← hfu i hi, hfv i (lt_of_lt_of_le hi hlen)]
    · apply hvu
      refine List.prefix_iff_eq_take.mpr ?_
      refine List.ext_getElem (by rw [List.length_take, min_eq_left hlen]) fun i hi _ => ?_
      rw [List.getElem_take, ← hfv i hi, hfu i (lt_of_lt_of_le hi hlen)]

/-- Forward direction of the Banach–Mazur theorem: if `charSeq '' X` is meagre in Cantor space,
then Player II has a winning strategy in `G[X; all, all]`. -/
private theorem playerIIWins_of_isMeagre {X : Set (Set (List Bool))}
    (hX : IsMeagre (charSeq '' X)) :
    PlayerIIWins X Set.univ Set.univ := by
  classical
  have hres : (charSeq '' X)ᶜ ∈ residual (ℕ → Bool) := hX
  rw [mem_residual_iff] at hres
  obtain ⟨S, hSo, hSd, hSc, hSsub⟩ := hres
  have hexU : ∃ U : ℕ → Set (ℕ → Bool),
      (∀ k, IsOpen (U k)) ∧ (∀ k, Dense (U k)) ∧ (⋂ k, U k) ⊆ (charSeq '' X)ᶜ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => dense_univ, ?_⟩
      simpa using hSsub
    · obtain ⟨U, rfl⟩ := hSc.exists_eq_range hne
      exact ⟨U, fun k => hSo _ ⟨k, rfl⟩, fun k => hSd _ ⟨k, rfl⟩, by simpa using hSsub⟩
  obtain ⟨U, hUo, hUd, hUsub⟩ := hexU
  have hstep (x : List Bool) :
      ∃ y : List Bool, (x <+: y ∧ x.length < y.length) ∧
        cantorCyl y ⊆ ⋂ j ∈ Finset.range (x.length + 1), U j := by
    let V : Set (ℕ → Bool) := ⋂ j ∈ Finset.range (x.length + 1), U j
    have hVo : IsOpen V := isOpen_biInter_finset fun j _ => hUo j
    have hVd : Dense V := by
      have hVeq : V = ⋂₀ (U '' ↑(Finset.range (x.length + 1))) := by
        ext f; simp [V]
      rw [hVeq]
      exact ((Finset.finite_toSet _).image U).dense_sInter
        (by rintro _ ⟨j, -, rfl⟩; exact hUo j)
        (by rintro _ ⟨j, -, rfl⟩; exact hUd j)
    let x' := x ++ [false]
    have hne : (cantorCyl x' ∩ V).Nonempty :=
      hVd.inter_open_nonempty (cantorCyl x') (isOpen_cantorCyl x') (cantorCyl_nonempty x')
    obtain ⟨f, hfx', hfV⟩ := hne
    have hopen : IsOpen (V ∩ cantorCyl x') := hVo.inter (isOpen_cantorCyl x')
    obtain ⟨m, hm⟩ := exists_cantorCyl_subset_of_isOpen hopen ⟨hfV, hfx'⟩
    let M := max m x'.length
    let y : List Bool := List.ofFn fun i : Fin M => f i
    have hyx' : x' <+: y := by
      refine List.prefix_iff_eq_take.mpr ?_
      refine List.ext_getElem (by simp [y, M]) fun i hi _ => ?_
      simp only [y, List.getElem_take, List.getElem_ofFn]
      exact (hfx' i hi).symm
    have hxy : x <+: y ∧ x.length < y.length :=
      ⟨(List.prefix_append x [false]).trans hyx', by
        have := hyx'.length_le; simp only [x', List.length_append, List.length_singleton] at this
        omega⟩
    have hyV : cantorCyl y ⊆ V := by
      have hmy : (List.ofFn fun i : Fin m => f i) <+: y := by
        refine List.prefix_iff_eq_take.mpr ?_
        refine List.ext_getElem (by simp [y, M]) fun i hi _ => ?_
        simp [y]
      exact (cantorCyl_anti hmy).trans (hm.trans Set.inter_subset_left)
    exact ⟨y, hxy, hyV⟩
  choose δ hδc hδU using hstep
  have hδ : IsConstructor δ := hδc
  refine ⟨δ, hδ, trivial, fun γ hγ _ hmem => ?_⟩
  have hchar : charSeq (playResult γ δ) ∈ ⋂ k, U k := by
    rw [Set.mem_iInter]
    intro k
    set xk := γ ((δ ∘ γ)^[k] [])
    have hxklen : k ≤ xk.length := by
      have h1 := (hδ.comp hγ).le_length_iterate_nil k
      have h2 := hγ.length_lt_apply ((δ ∘ γ)^[k] [])
      dsimp only [xk]
      omega
    have hcyl : charSeq (playResult γ δ) ∈ cantorCyl (δ xk) := by
      rw [charSeq_mem_cantorCyl_iff]
      have : δ xk = (δ ∘ γ)^[k + 1] [] := by
        rw [Function.iterate_succ_apply']; rfl
      rw [this]
      exact constructorResult_mem_cylinder (hδ.comp hγ) (k + 1)
    have hmemV := hδU xk hcyl
    simp only [Set.mem_iInter, Finset.mem_range] at hmemV
    exact hmemV k (by omega)
  exact hUsub hchar ⟨playResult γ δ, hmem, rfl⟩

/-- Greedy maximal pairwise-disjoint list of strict extensions of `w` whose `δ`-cylinders are
pairwise disjoint, scanning the first `m` words of `stdWord`. -/
private noncomputable def greedyExtensions (δ : List Bool → List Bool) (w : List Bool) :
    ℕ → List (List Bool)
  | 0 => []
  | m + 1 => by
    classical
    let prev := greedyExtensions δ w m
    let u := stdWord m
    exact if (w <+: u ∧ w.length < u.length) ∧
        (∀ v ∈ prev, ¬ (u <+: δ v) ∧ ¬ (δ v <+: u)) then
      prev ++ [u]
    else
      prev

private theorem greedyExtensions_subset_succ (δ : List Bool → List Bool) (w : List Bool) (m : ℕ)
    {v : List Bool} (hv : v ∈ greedyExtensions δ w m) :
    v ∈ greedyExtensions δ w (m + 1) := by
  simp only [greedyExtensions]
  split_ifs
  · exact List.mem_append_left _ hv
  · exact hv

private theorem greedyExtensions_mono (δ : List Bool → List Bool) (w : List Bool) {m n : ℕ}
    (hmn : m ≤ n) {v : List Bool} (hv : v ∈ greedyExtensions δ w m) :
    v ∈ greedyExtensions δ w n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hv
  | succ n _ ih => exact greedyExtensions_subset_succ δ w n ih

/-- Set of chosen strict extensions of `w` produced by the greedy scan. -/
private def chosenExt (δ : List Bool → List Bool) (w : List Bool) : Set (List Bool) :=
  {v | ∃ m, v ∈ greedyExtensions δ w m}

private theorem chosenExt_strict_prefix (δ : List Bool → List Bool) (w : List Bool)
    {v : List Bool} (hv : v ∈ chosenExt δ w) :
    w <+: v ∧ w.length < v.length := by
  obtain ⟨m, hm⟩ := hv
  induction m with
  | zero => simp [greedyExtensions] at hm
  | succ m ih =>
    simp only [greedyExtensions] at hm
    split_ifs at hm with hc
    · rcases List.mem_append.mp hm with hm' | hm'
      · exact ih hm'
      · rw [List.mem_singleton.mp hm']; exact hc.1
    · exact ih hm

private theorem chosenExt_disjoint {δ : List Bool → List Bool} (hδ : IsConstructor δ)
    (w : List Bool) {v₁ v₂ : List Bool} (hv₁ : v₁ ∈ chosenExt δ w) (hv₂ : v₂ ∈ chosenExt δ w)
    (hne : v₁ ≠ v₂) :
    Disjoint (cantorCyl (δ v₁)) (cantorCyl (δ v₂)) := by
  have haux : ∀ m, ∀ a ∈ greedyExtensions δ w m, ∀ b ∈ greedyExtensions δ w m, a ≠ b →
      Disjoint (cantorCyl (δ a)) (cantorCyl (δ b)) := by
    intro m
    induction m with
    | zero => simp [greedyExtensions]
    | succ m ih =>
      intro a ha b hb hab
      simp only [greedyExtensions] at ha hb
      split_ifs at ha hb with hc
      · rcases List.mem_append.mp ha with ha' | ha' <;>
          rcases List.mem_append.mp hb with hb' | hb'
        · exact ih a ha' b hb' hab
        · rw [List.mem_singleton.mp hb']
          have hdisj := cantorCyl_disjoint_iff.mpr (hc.2 a ha')
          exact (hdisj.mono_left (cantorCyl_anti (hδ.prefix_apply _))).symm
        · rw [List.mem_singleton.mp ha']
          have hdisj := cantorCyl_disjoint_iff.mpr (hc.2 b hb')
          exact hdisj.mono_left (cantorCyl_anti (hδ.prefix_apply _))
        · rw [List.mem_singleton.mp ha', List.mem_singleton.mp hb'] at hab
          exact absurd rfl hab
      · exact ih a ha b hb hab
  obtain ⟨m₁, hm₁⟩ := hv₁
  obtain ⟨m₂, hm₂⟩ := hv₂
  exact haux (max m₁ m₂) v₁ (greedyExtensions_mono δ w (le_max_left _ _) hm₁)
    v₂ (greedyExtensions_mono δ w (le_max_right _ _) hm₂) hne

private theorem chosenExt_dense_in_cyl {δ : List Bool → List Bool} (hδ : IsConstructor δ)
    (w : List Bool) {V : Set (ℕ → Bool)} (hVo : IsOpen V)
    (hne : (V ∩ cantorCyl w).Nonempty) :
    (V ∩ ⋃ v ∈ chosenExt δ w, cantorCyl (δ v)).Nonempty := by
  obtain ⟨f, hfV, hfw⟩ := hne
  obtain ⟨k, hk⟩ := exists_cantorCyl_subset_of_isOpen (hVo.inter (isOpen_cantorCyl w)) ⟨hfV, hfw⟩
  let M := max k (w.length + 1)
  let u : List Bool := List.ofFn fun i : Fin M => f i
  have hwu : w <+: u ∧ w.length < u.length := by
    refine ⟨List.prefix_iff_eq_take.mpr ?_, by simp [u, M]⟩
    refine List.ext_getElem (by simp [u, M]) fun i hi _ => ?_
    simp only [u, List.getElem_take, List.getElem_ofFn]
    exact (hfw i hi).symm
  have huV : cantorCyl u ⊆ V := by
    have hku : (List.ofFn fun i : Fin k => f i) <+: u := by
      refine List.prefix_iff_eq_take.mpr ?_
      refine List.ext_getElem (by simp [u, M]) fun i hi _ => ?_
      simp [u]
    exact (cantorCyl_anti hku).trans (hk.trans Set.inter_subset_left)
  let m := stdIndex u
  by_cases hcond : ∀ v ∈ greedyExtensions δ w m, ¬ (u <+: δ v) ∧ ¬ (δ v <+: u)
  · have hu_mem : u ∈ chosenExt δ w := by
      refine ⟨m + 1, ?_⟩
      simp only [greedyExtensions, m, stdWord_stdIndex]
      split_ifs with h
      · exact List.mem_append_right _ (List.mem_singleton_self u)
      · exact absurd ⟨hwu, hcond⟩ h
    obtain ⟨g, hg⟩ := cantorCyl_nonempty (δ u)
    exact ⟨g, huV (cantorCyl_anti (hδ.prefix_apply u) hg),
      Set.mem_biUnion hu_mem hg⟩
  · push Not at hcond
    obtain ⟨v, hv, hcomp⟩ := hcond
    have hv_mem : v ∈ chosenExt δ w := ⟨m, hv⟩
    by_cases huv : u <+: δ v
    · obtain ⟨g, hg⟩ := cantorCyl_nonempty (δ v)
      exact ⟨g, huV (cantorCyl_anti huv hg), Set.mem_biUnion hv_mem hg⟩
    · have hvu : δ v <+: u := hcomp huv
      obtain ⟨g, hg⟩ := cantorCyl_nonempty u
      exact ⟨g, huV hg, Set.mem_biUnion hv_mem (cantorCyl_anti hvu hg)⟩

/-- Stage-`n` family of pairwise-disjoint cylinders built from a winning constructor `δ`. -/
private def bmStage (δ : List Bool → List Bool) : ℕ → Set (List Bool)
  | 0 => {[]}
  | n + 1 => ⋃ w ∈ bmStage δ n, δ '' chosenExt δ w

private theorem bmStage_pairwiseDisjoint {δ : List Bool → List Bool} (hδ : IsConstructor δ)
    (n : ℕ) :
    (bmStage δ n).PairwiseDisjoint cantorCyl := by
  induction n with
  | zero =>
    intro a ha b hb hab
    rw [bmStage, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | succ n ih =>
    intro a ha b hb hab
    simp only [bmStage, Set.mem_iUnion, Set.mem_image] at ha hb
    obtain ⟨w₁, hw₁, v₁, hv₁, rfl⟩ := ha
    obtain ⟨w₂, hw₂, v₂, hv₂, rfl⟩ := hb
    by_cases hw : w₁ = w₂
    · subst hw
      have hvne : v₁ ≠ v₂ := fun h => hab (congrArg δ h)
      exact chosenExt_disjoint hδ w₁ hv₁ hv₂ hvne
    · have hdw := ih hw₁ hw₂ hw
      have hp₁ : w₁ <+: δ v₁ := (chosenExt_strict_prefix δ w₁ hv₁).1.trans (hδ.prefix_apply v₁)
      have hp₂ : w₂ <+: δ v₂ := (chosenExt_strict_prefix δ w₂ hv₂).1.trans (hδ.prefix_apply v₂)
      exact hdw.mono (cantorCyl_anti hp₁) (cantorCyl_anti hp₂)

private theorem bmStage_dense {δ : List Bool → List Bool} (hδ : IsConstructor δ) (n : ℕ) :
    Dense (⋃ w ∈ bmStage δ n, cantorCyl w) := by
  induction n with
  | zero =>
    simp only [bmStage, Set.biUnion_singleton, cantorCyl_nil]
    exact dense_univ
  | succ n ih =>
    rw [dense_iff_inter_open]
    intro V hVo hVne
    obtain ⟨f, hfV, hfU⟩ := dense_iff_inter_open.mp ih V hVo hVne
    obtain ⟨w, hw, hfw⟩ := Set.mem_iUnion₂.mp hfU
    obtain ⟨g, hgV, hgC⟩ := chosenExt_dense_in_cyl hδ w hVo ⟨f, hfV, hfw⟩
    obtain ⟨v, hv, hgv⟩ := Set.mem_iUnion₂.mp hgC
    refine ⟨g, hgV, Set.mem_iUnion₂.mpr ⟨δ v, ?_, hgv⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hw, ⟨v, hv, rfl⟩⟩

/-- Converse direction of the Banach–Mazur theorem: if Player II has a winning strategy in
`G[X; all, all]`, then `charSeq '' X` is meagre in Cantor space. -/
private theorem isMeagre_of_playerIIWins {X : Set (Set (List Bool))}
    (hwin : PlayerIIWins X Set.univ Set.univ) :
    IsMeagre (charSeq '' X) := by
  classical
  obtain ⟨δ, hδ, -, hδwin⟩ := hwin
  let U : ℕ → Set (ℕ → Bool) := fun n => ⋃ w ∈ bmStage δ n, cantorCyl w
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    isOpen_biUnion fun w _ => isOpen_cantorCyl w
  have hUd : ∀ n, Dense (U n) := bmStage_dense hδ
  have hres : (⋂ n, U n) ∈ residual (ℕ → Bool) :=
    residual_of_dense_Gδ (IsGδ.iInter_of_isOpen hUo) (dense_iInter_of_isOpen_nat hUo hUd)
  refine Filter.mem_of_superset hres ?_
  intro f hf hmem
  obtain ⟨L, hLX, hLf⟩ := hmem
  have hex (n : ℕ) : ∃ w ∈ bmStage δ n, f ∈ cantorCyl w := by
    obtain ⟨w, hw, hfw⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hf n)
    exact ⟨w, hw, hfw⟩
  choose w hwStage hfw using hex
  have hw0 : w 0 = [] := Set.mem_singleton_iff.mp (hwStage 0)
  have hstep (n : ℕ) : ∃ v ∈ chosenExt δ (w n), δ v = w (n + 1) := by
    have hnext := hwStage (n + 1)
    simp only [bmStage, Set.mem_iUnion, Set.mem_image] at hnext
    obtain ⟨w', hw', v, hv, hdv⟩ := hnext
    have hfw' : f ∈ cantorCyl w' :=
      cantorCyl_anti ((chosenExt_strict_prefix δ w' hv).1.trans (hδ.prefix_apply v))
        (hdv ▸ hfw (n + 1))
    have hweq : w' = w n := by
      by_contra hne
      exact Set.disjoint_left.mp (bmStage_pairwiseDisjoint hδ n hw' (hwStage n) hne)
        hfw' (hfw n)
    subst hweq
    exact ⟨v, hv, hdv⟩
  choose v hvExt hdv using hstep
  have hw_len_strict : StrictMono (fun n => (w n).length) :=
    strictMono_nat_of_lt_succ fun n => by
      rw [← hdv n]
      exact (chosenExt_strict_prefix δ (w n) (hvExt n)).2.trans (hδ.length_lt_apply (v n))
  have hw_inj : Function.Injective w := fun m n h =>
    hw_len_strict.injective (congrArg List.length h)
  let γ : List Bool → List Bool := fun x =>
    if h : ∃ n, w n = x then v (Classical.choose h) else x ++ [false]
  have hγ_apply (n : ℕ) : γ (w n) = v n := by
    have hexn : ∃ m, w m = w n := ⟨n, rfl⟩
    have hch : Classical.choose hexn = n := hw_inj (Classical.choose_spec hexn)
    simp only [γ, hexn, ↓reduceDIte, hch]
  have hγ : IsConstructor γ := fun x => by
    simp only [γ]
    split_ifs with h
    · have hspec : w (Classical.choose h) = x := Classical.choose_spec h
      simpa only [hspec] using chosenExt_strict_prefix δ (w (Classical.choose h)) (hvExt _)
    · exact ⟨List.prefix_append x [false], by simp⟩
  have hiter (n : ℕ) : (δ ∘ γ)^[n] [] = w n := by
    induction n with
    | zero => exact hw0.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, hγ_apply n, hdv n]
  have hLeq : L = playResult γ δ := by
    refine constructorResult_unique (hδ.comp hγ) fun n => ?_
    rw [hiter n, ← charSeq_mem_cantorCyl_iff, hLf]
    exact hfw n
  exact hδwin γ hγ trivial (hLeq ▸ hLX)

/-- **Banach–Mazur Theorem** on Cantor space `ℕ → Bool`: a class `X` of binary languages is meagre
in Cantor space if and only if Player II has a winning strategy in the Banach–Mazur game
`G[X; all, all]`. -/
theorem isMeagre_image_charSeq_iff_playerIIWins (X : Set (Set (List Bool))) :
    IsMeagre (charSeq '' X) ↔ PlayerIIWins X Set.univ Set.univ :=
  ⟨playerIIWins_of_isMeagre, isMeagre_of_playerIIWins⟩

end CslibFrontier.Computability.Complexity
