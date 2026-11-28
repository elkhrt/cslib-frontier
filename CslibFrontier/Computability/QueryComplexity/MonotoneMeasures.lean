module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.QueryComplexity.Relations

/-!
# Monotone Query Complexity Measures, Symmetric Equality, and Low Block Sensitivity

This module introduces support restrictions of Boolean functions and the associated monotone
complexity measures — monotone sensitivity (`ms`), monotone block sensitivity (`mbs`), and
monotone certificate (hitting-set) complexity (`MCC`) — built on the canonical query-complexity
measures evaluated at the all-zero input of each upward support restriction.

## Main definitions

* `restrictOnSupport`: support restriction `f_x : {0, 1}^{n - |x|} → {0, 1}` fixing all
  `1`-coordinates of `x` to `1`.
* `monotoneSensitivityAt`, `monotoneSensitivity`, `monotoneSensitivityFor`:
  monotone sensitivity `ms(f, x) := s(f_x, 0^{n - |x|})`, `ms(f)`, and one-sided `ms^z(f)`.
* `monotoneBlockSensitivityAt`, `monotoneBlockSensitivity`, `monotoneBlockSensitivityFor`:
  monotone block sensitivity `mbs(f, x) := bs(f_x, 0^{n - |x|})`, `mbs(f)`, and `mbs^z(f)`.
* `monotoneCertificateAt`, `monotoneCertificate`, `monotoneCertificateFor`:
  monotone certificate complexity `MCC(f, x) := C(f_x, 0^{n - |x|})`, `MCC(f)`, and `MCC^z(f)`.
* `oddMaxBit`: alternating monomial decision function `ODD-MAX-BIT` on a list of coordinate sets.

## Main results

* `monotoneSensitivity_le_monotoneBlockSensitivity`,
  `monotoneBlockSensitivity_le_monotoneCertificate`:
  the fundamental chain `ms(f) ≤ mbs(f) ≤ MCC(f)`.
* `monotoneSensitivity_le_sensitivity`, `monotoneBlockSensitivity_le_blockSensitivity`,
  `monotoneCertificate_le_certificateComplexity`:
  each monotone measure is bounded above by its classical analogue.
* `monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool`,
  `monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric`:
  collapse `ms(f) = mbs(f) = MCC(f)` for every monotone (increasing or decreasing) and every
  symmetric Boolean function.
* `bitVal_oddMaxBit`, `exists_oddMaxBit_of_monotoneBlockSensitivity_le_one`,
  `monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one`:
  characterization of Boolean functions with `mbs(f) ≤ 1` as `ODD-MAX-BIT` (up to output negation)
  and equality `MCC(f) = mbs(f)` whenever `mbs(f) ≤ 1`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Support coordinates and support restriction -/

/-- The coordinates where `x` takes the value `false` (`0`). -/
def zeroCoords {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = false

/-- The coordinates where `x` takes the value `true` (`1`). -/
def suppCoords {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

/-- Membership characterization for `zeroCoords`. -/
@[simp]
theorem mem_zeroCoords {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ zeroCoords x ↔ x i = false := by
  simp [zeroCoords]

/-- Membership characterization for `suppCoords`. -/
@[simp]
theorem mem_suppCoords {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ suppCoords x ↔ x i = true := by
  simp [suppCoords]

/-- The number of `0`-coordinates of `x` equals `n - weight x`. -/
theorem card_zeroCoords {n : ℕ} (x : BitString n) : (zeroCoords x).card = n - weight x := by
  simpa [zeroCoords] using card_filter_eq_false_eq_card_sub_weight x

/-- The number of `1`-coordinates of `x` equals `weight x`. -/
theorem card_suppCoords {n : ℕ} (x : BitString n) : (suppCoords x).card = weight x := by
  have h1 := card_zeroCoords x
  have h2 : (suppCoords x).card + (zeroCoords x).card = n := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_fin n
      ext i
      cases hx : x i <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [mem_suppCoords, mem_zeroCoords] at hi1 hi2
      rw [hi1] at hi2
      exact Bool.false_ne_true hi2.symm
  have hw := weight_le_length x
  omega

/-- Canonical order isomorphism from `Fin (n - weight x)` to the `0`-coordinates of `x`. -/
def zeroOrderIso {n : ℕ} (x : BitString n) : Fin (n - weight x) ≃o zeroCoords x :=
  (zeroCoords x).orderIsoOfFin (card_zeroCoords x)

/-- Embedding enumerating the `0`-coordinates of `x`. -/
def zeroEmb {n : ℕ} (x : BitString n) : Fin (n - weight x) ↪ Fin n :=
  ⟨fun k ↦ (zeroOrderIso x k).1, fun _ _ h ↦ (zeroOrderIso x).injective (Subtype.ext h)⟩

/-- Evaluation of `zeroEmb`. -/
@[simp]
theorem zeroEmb_apply {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    zeroEmb x k = (zeroOrderIso x k).1 := by
  rfl

/-- Every coordinate in the image of `zeroEmb x` is `false` in `x`. -/
theorem zeroEmb_apply_false {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    x (zeroEmb x k) = false :=
  mem_zeroCoords.mp (zeroOrderIso x k).2

/-- Every `0`-coordinate of `x` lies in the image of `zeroEmb x`. -/
theorem exists_zeroEmb_eq {n : ℕ} {x : BitString n} {i : Fin n} (hi : x i = false) :
    ∃ k : Fin (n - weight x), zeroEmb x k = i := by
  refine ⟨(zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩, ?_⟩
  simp

/-- Lift a bitstring on the `0`-coordinates of `x` to `BitString n` by fixing `suppCoords x` to
`true`. -/
def embedZero {n : ℕ} (x : BitString n) (u : BitString (n - weight x)) : BitString n :=
  fun i ↦ if h : x i = false then u ((zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr h⟩) else true

/-- Evaluation of `embedZero` at a `0`-coordinate of `x`. -/
theorem embedZero_apply_of_false {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    {i : Fin n} (hi : x i = false) :
    embedZero x u i = u ((zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩) := by
  simp [embedZero, hi]

/-- Evaluation of `embedZero` at a `1`-coordinate of `x`. -/
theorem embedZero_apply_of_true {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    {i : Fin n} (hi : x i = true) : embedZero x u i = true := by
  simp [embedZero, hi]

/-- `embedZero x u` recovers `u k` on the `k`-th zero coordinate of `x`. -/
theorem embedZero_apply_zeroEmb {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    (k : Fin (n - weight x)) : embedZero x u (zeroEmb x k) = u k := by
  rw [embedZero_apply_of_false x u (zeroEmb_apply_false x k)]
  congr 1
  exact (zeroOrderIso x).symm_apply_apply k

/-- `embedZero x u` lies in the upward cone `{y | x ≤ y}`. -/
theorem le_embedZero {n : ℕ} (x : BitString n) (u : BitString (n - weight x)) :
    x ≤ embedZero x u := by
  intro i
  cases hi : x i
  · exact Bool.false_le _
  · rw [embedZero_apply_of_true x u hi]

/-- Embedding the all-zero bitstring recovers `x`. -/
theorem embedZero_false {n : ℕ} (x : BitString n) :
    embedZero x (fun _ ↦ false) = x := by
  funext i
  cases hi : x i <;> simp [embedZero, hi]

private theorem embedZero_flipBlock_false {n : ℕ} (x : BitString n) (B : Block (n - weight x)) :
    embedZero x (flipBlock B (fun _ ↦ false)) = flipBlock (B.map (zeroEmb x)) x := by
  funext i
  cases hi : x i
  · rw [embedZero_apply_of_false x _ hi]
    set k := (zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩
    have hk : zeroEmb x k = i := by simp [k]
    by_cases hmem : k ∈ B
    · have hmem' : i ∈ B.map (zeroEmb x) := Finset.mem_map.mpr ⟨k, hmem, hk⟩
      rw [flipBlock_apply_of_mem hmem, flipBlock_apply_of_mem hmem', hi]
    · have hmem' : i ∉ B.map (zeroEmb x) := by
        rw [Finset.mem_map]
        rintro ⟨k', hk', heq⟩
        exact hmem (((zeroEmb x).injective (heq.trans hk.symm)) ▸ hk')
      rw [flipBlock_apply_of_notMem hmem, flipBlock_apply_of_notMem hmem', hi]
  · rw [embedZero_apply_of_true x _ hi]
    have hnot : i ∉ B.map (zeroEmb x) := by
      rw [Finset.mem_map]
      rintro ⟨k, -, rfl⟩
      exact Bool.false_ne_true ((zeroEmb_apply_false x k).symm.trans hi)
    rw [flipBlock_apply_of_notMem hnot, hi]

private theorem embedZero_update_false {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    embedZero x (Function.update (fun _ ↦ false) k true) =
      Function.update x (zeroEmb x k) true := by
  have h1 : Function.update (fun _ ↦ false) k true = flipBlock {k} (fun _ ↦ false) := by
    rw [flipBlock_singleton]; rfl
  have h2 : Function.update x (zeroEmb x k) true = flipBlock {zeroEmb x k} x := by
    rw [flipBlock_singleton, zeroEmb_apply_false x k]; rfl
  rw [h1, h2, embedZero_flipBlock_false, Finset.map_singleton]

/-- Every `y ≥ x` is in the image of `embedZero x`. -/
theorem exists_embedZero_eq_of_le {n : ℕ} {x y : BitString n} (hxy : x ≤ y) :
    ∃ u : BitString (n - weight x), embedZero x u = y := by
  refine ⟨fun k ↦ y (zeroEmb x k), ?_⟩
  funext i
  cases hi : x i
  · rw [embedZero_apply_of_false x _ hi]
    simp
  · rw [embedZero_apply_of_true x _ hi]
    cases hyi : y i
    · have h := hxy i
      rw [hi, hyi] at h
      exact absurd h (show ¬(true ≤ false) by decide)
    · rfl

/-- The support restriction `f_x : {0, 1}^{n - |x|} → {0, 1}` fixing every `1`-coordinate of `x`
to `1`. -/
def restrictOnSupport {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    BooleanFunction (n - weight x) :=
  fun u ↦ f (embedZero x u)

/-- Pointwise evaluation of `restrictOnSupport`. -/
theorem restrictOnSupport_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (u : BitString (n - weight x)) : restrictOnSupport f x u = f (embedZero x u) := by
  rfl

/-- Evaluating `restrictOnSupport f x` at the all-zero input recovers `f x`. -/
theorem restrictOnSupport_false {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    restrictOnSupport f x (fun _ ↦ false) = f x := by
  simp [restrictOnSupport, embedZero_false]

/-- A Boolean function is monotone if it is either monotonically increasing or monotonically
decreasing. -/
@[expose] def IsMonotoneBool {n : ℕ} (f : BooleanFunction n) : Prop :=
  Monotone f ∨ Antitone f

/-! ### Monotone complexity measures (`ms`, `mbs`, `MCC`) -/

/-- Monotone sensitivity of `f` at `x`: `ms(f, x) := s(f_x, 0^{n - |x|})`. -/
def monotoneSensitivityAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  sensitivityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone sensitivity `ms(f) := max_x ms(f, x)`. -/
def monotoneSensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneSensitivityAt f)

/-- One-sided monotone sensitivity `ms^z(f) := max_{x ∈ f⁻¹(z)} ms(f, x)`. -/
def monotoneSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneSensitivityAt f)

/-- Monotone block sensitivity of `f` at `x`: `mbs(f, x) := bs(f_x, 0^{n - |x|})`. -/
def monotoneBlockSensitivityAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  blockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone block sensitivity `mbs(f) := max_x mbs(f, x)`. -/
def monotoneBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneBlockSensitivityAt f)

/-- One-sided monotone block sensitivity `mbs^z(f) := max_{x ∈ f⁻¹(z)} mbs(f, x)`. -/
def monotoneBlockSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneBlockSensitivityAt f)

/-- Monotone certificate (hitting-set) complexity at `x`: `MCC(f, x) := C(f_x, 0^{n - |x|})`. -/
def monotoneCertificateAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  certificateComplexityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone certificate complexity `MCC(f) := max_x MCC(f, x)`. -/
def monotoneCertificate {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneCertificateAt f)

/-- One-sided monotone certificate complexity `MCC^z(f) := max_{x ∈ f⁻¹(z)} MCC(f, x)`. -/
def monotoneCertificateFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneCertificateAt f)

/-- Coordinate `i` is monotone-sensitive for `f` at `x` if `x_i = 0` and flipping bit `i` to `1`
flips `f`. -/
@[expose] def IsMonotoneSensitiveCoord {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (i : Fin n) : Prop :=
  x i = false ∧ IsSensitiveCoord f x i

/-- Block `B` is monotone-sensitive for `f` at `x` if every coordinate of `B` is `0` in `x` and
flipping `B` flips `f`. -/
@[expose] def IsMonotoneSensitiveBlock {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (B : Block n) : Prop :=
  (∀ i ∈ B, x i = false) ∧ IsSensitiveBlock f x B

/-- A family `F` of pairwise disjoint monotone-sensitive blocks for `f` at `x`. -/
@[expose] def IsMonotoneSensitiveFamily {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsMonotoneSensitiveBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

/-- A subset `S ⊆ {i | x_i = 0}` certifying `f` on the upward cone `{y | x ≤ y}`. -/
@[expose] def IsMonotoneCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, x i = false) ∧ ∀ y : BitString n, x ≤ y → (∀ i ∈ S, y i = false) → f y = f x

/-- Pull back a subset of `Fin n` along `zeroEmb x`. -/
def pullbackZero {n : ℕ} (x : BitString n) (S : Finset (Fin n)) : Finset (Fin (n - weight x)) :=
  Finset.univ.filter fun k ↦ zeroEmb x k ∈ S

private theorem map_pullbackZero {n : ℕ} {x : BitString n} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, x i = false) :
    (pullbackZero x S).map (zeroEmb x) = S := by
  ext i
  simp only [Finset.mem_map, pullbackZero, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hi
    obtain ⟨k, rfl⟩ := exists_zeroEmb_eq (hS i hi)
    exact ⟨k, hi, rfl⟩

private theorem card_pullbackZero {n : ℕ} {x : BitString n} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, x i = false) : (pullbackZero x S).card = S.card := by
  have h := congr_arg Finset.card (map_pullbackZero hS)
  simpa using h

private theorem isSensitiveCoord_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (k : Fin (n - weight x)) :
    IsSensitiveCoord (restrictOnSupport f x) (fun _ ↦ false) k ↔
      IsMonotoneSensitiveCoord f x (zeroEmb x k) := by
  simp only [IsSensitiveCoord, IsMonotoneSensitiveCoord, restrictOnSupport, Bool.not_false,
    embedZero_update_false, embedZero_false, zeroEmb_apply_false, true_and]

private theorem isSensitiveBlock_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (B : Block (n - weight x)) :
    IsSensitiveBlock (restrictOnSupport f x) (fun _ ↦ false) B ↔
      IsMonotoneSensitiveBlock f x (B.map (zeroEmb x)) := by
  simp only [IsSensitiveBlock, IsMonotoneSensitiveBlock, restrictOnSupport,
    embedZero_flipBlock_false, embedZero_false]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, h⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact zeroEmb_apply_false x k
  · exact And.right

private theorem isCertificate_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (C : Finset (Fin (n - weight x))) :
    IsCertificate (restrictOnSupport f x) (fun _ ↦ false) C ↔
      IsMonotoneCertificate f x (C.map (zeroEmb x)) := by
  simp only [IsCertificate, IsMonotoneCertificate, restrictOnSupport, embedZero_false]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun y hxy hy ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
      exact zeroEmb_apply_false x k
    · obtain ⟨u, rfl⟩ := exists_embedZero_eq_of_le hxy
      apply h u
      intro k hk
      rw [← embedZero_apply_zeroEmb x u k]
      exact hy (zeroEmb x k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
  · rintro ⟨-, h⟩ u hu
    apply h (embedZero x u) (le_embedZero x u)
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    rw [embedZero_apply_zeroEmb]
    exact hu k hk

/-- Direct `Fin n` characterization of `ms(f, x)`. -/
theorem monotoneSensitivityAt_eq_card {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt f x =
      (Finset.univ.filter fun i : Fin n ↦
        x i = false ∧ f (Function.update x i true) ≠ f x).card := by
  unfold monotoneSensitivityAt sensitivityAt sensitiveCoords
  rw [← Finset.card_map (zeroEmb x)]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := (isSensitiveCoord_restrictOnSupport_iff f x k).mp hk
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [IsSensitiveCoord, h.1, Bool.not_false] at h2
    exact h2
  · rintro ⟨hi, hne⟩
    obtain ⟨k, rfl⟩ := exists_zeroEmb_eq hi
    refine ⟨k, (isSensitiveCoord_restrictOnSupport_iff f x k).mpr ⟨hi, ?_⟩, rfl⟩
    rw [IsSensitiveCoord, hi, Bool.not_false]
    exact hne

/-- Any set of monotone-sensitive coordinates at `x` lower-bounds `ms(f, x)`. -/
theorem card_le_monotoneSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, IsMonotoneSensitiveCoord f x i) :
    S.card ≤ monotoneSensitivityAt f x := by
  rw [monotoneSensitivityAt_eq_card]
  apply Finset.card_le_card
  intro i hi
  have h := hS i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h.1, by simpa [IsSensitiveCoord, h.1] using h.2⟩

/-- Any pairwise disjoint family of monotone-sensitive blocks at `x` lower-bounds `mbs(f, x)`. -/
theorem card_le_monotoneBlockSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} (hF : IsMonotoneSensitiveFamily f x F) :
    F.card ≤ monotoneBlockSensitivityAt f x := by
  classical
  let F' : Finset (Block (n - weight x)) := F.image (pullbackZero x)
  have hF'_card : F'.card = F.card := by
    refine Finset.card_image_of_injOn fun A hA B hB hab ↦ ?_
    rw [← map_pullbackZero (hF.1 A hA).1, ← map_pullbackZero (hF.1 B hB).1, hab]
  have hF'_sens : IsSensitiveFamily (restrictOnSupport f x) (fun _ ↦ false) F' := by
    constructor
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      rw [isSensitiveBlock_restrictOnSupport_iff, map_pullbackZero (hF.1 B hB).1]
      exact hF.1 B hB
    · intro A' hA' B' hB' hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hneAB : A ≠ B := fun h ↦ hne (congrArg _ h)
      change Disjoint (pullbackZero x A) (pullbackZero x B)
      rw [Finset.disjoint_left]
      intro k hkA hkB
      simp only [pullbackZero, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB
      exact Finset.disjoint_left.mp (hF.2 hA hB hneAB) hkA hkB
  rw [← hF'_card]
  exact card_le_blockSensitivityAt hF'_sens

/-- Attainment of `mbs(f, x)` by a pairwise disjoint family of monotone-sensitive blocks. -/
theorem exists_isMonotoneSensitiveFamily_card_eq {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∃ F : Finset (Block n), IsMonotoneSensitiveFamily f x F ∧
      F.card = monotoneBlockSensitivityAt f x := by
  classical
  have hne : (sensitiveFamilies (restrictOnSupport f x) (fun _ ↦ false)).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F', hF'mem, hF'card⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hF' := mem_sensitiveFamilies.mp hF'mem
  let mapEmb : Block (n - weight x) ↪ Block n :=
    ⟨fun B ↦ B.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective (zeroEmb x) h⟩
  refine ⟨F'.map mapEmb, ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
    exact (isSensitiveBlock_restrictOnSupport_iff f x B').mp (hF'.1 B' hB')
  · intro A hA B hB hneAB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
    have hne' : A' ≠ B' := fun h ↦ hneAB (congrArg mapEmb h)
    change Disjoint (mapEmb A') (mapEmb B')
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_map.mp hiA
    obtain ⟨k2, hk2, heq⟩ := Finset.mem_map.mp hiB
    have hk : k2 = k1 := (zeroEmb x).injective heq
    exact Finset.disjoint_left.mp (hF'.2 hA' hB' hne') hk1 (hk ▸ hk2)
  · rw [Finset.card_map]
    exact hF'card.symm

/-- Any monotone certificate at `x` upper-bounds `MCC(f, x)`. -/
theorem monotoneCertificateAt_le {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {S : Finset (Fin n)} (hS : IsMonotoneCertificate f x S) :
    monotoneCertificateAt f x ≤ S.card := by
  have hC : IsCertificate (restrictOnSupport f x) (fun _ ↦ false) (pullbackZero x S) := by
    rw [isCertificate_restrictOnSupport_iff, map_pullbackZero hS.1]
    exact hS
  exact (certificateComplexityAt_le hC).trans_eq (card_pullbackZero hS.1)

/-- Attainment of `MCC(f, x)` by a monotone certificate. -/
theorem exists_isMonotoneCertificate_card_eq {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ S : Finset (Fin n), IsMonotoneCertificate f x S ∧
      S.card = monotoneCertificateAt f x := by
  obtain ⟨C, hC, hCcard⟩ :=
    exists_isCertificate_card_eq (restrictOnSupport f x) (fun _ ↦ false)
  refine ⟨C.map (zeroEmb x), (isCertificate_restrictOnSupport_iff f x C).mp hC, ?_⟩
  rw [Finset.card_map]
  exact hCcard

/-! ### Fundamental inequalities and comparisons with classical measures -/

/-- `ms(f) ≤ mbs(f)`. -/
theorem monotoneSensitivity_le_monotoneBlockSensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity f ≤ monotoneBlockSensitivity f :=
  Finset.sup_le fun x _ ↦
    (sensitivityAt_le_blockSensitivityAt _ _).trans
      (Finset.le_sup (f := monotoneBlockSensitivityAt f) (Finset.mem_univ x))

/-- `mbs(f) ≤ MCC(f)`. -/
theorem monotoneBlockSensitivity_le_monotoneCertificate {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ monotoneCertificate f :=
  Finset.sup_le fun x _ ↦
    (blockSensitivityAt_le_certificateComplexityAt _ _).trans
      (Finset.le_sup (f := monotoneCertificateAt f) (Finset.mem_univ x))

/-- `ms(f) ≤ s(f)`. -/
theorem monotoneSensitivity_le_sensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity f ≤ sensitivity f :=
  Finset.sup_le fun x _ ↦ by
    refine (?_ : monotoneSensitivityAt f x ≤ sensitivityAt f x).trans
      (sensitivityAt_le_sensitivity f x)
    rw [monotoneSensitivityAt_eq_card]
    apply card_le_sensitivityAt
    intro i hi
    rw [Finset.mem_filter] at hi
    simpa [IsSensitiveCoord, hi.2.1] using hi.2.2

/-- `mbs(f) ≤ bs(f)`. -/
theorem monotoneBlockSensitivity_le_blockSensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ blockSensitivity f :=
  Finset.sup_le fun x _ ↦ by
    obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq f x
    rw [← hFcard]
    exact (card_le_blockSensitivityAt ⟨fun B hB ↦ (hF.1 B hB).2, hF.2⟩).trans
      (blockSensitivityAt_le_blockSensitivity f x)

/-- `MCC(f) ≤ C(f)`. -/
theorem monotoneCertificate_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    monotoneCertificate f ≤ certificateComplexity f :=
  Finset.sup_le fun x _ ↦ by
    obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
    let S' := S.filter fun i ↦ x i = false
    have hS' : IsMonotoneCertificate f x S' := by
      refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2, fun y hxy hy ↦ hS y fun i hi ↦ ?_⟩
      cases hxi : x i
      · exact hy i (Finset.mem_filter.mpr ⟨hi, hxi⟩)
      · cases hyi : y i
        · have h := hxy i; rw [hxi, hyi] at h; exact absurd h (show ¬(true ≤ false) by decide)
        · rfl
    exact ((monotoneCertificateAt_le hS').trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hScard)).trans
      (certificateComplexityAt_le_certificateComplexity f x)

/-- Output negation preserves `ms(f)`. -/
theorem monotoneSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity (fun y ↦ !f y) = monotoneSensitivity f := by
  have hpt : ∀ x, monotoneSensitivityAt (fun y ↦ !f y) x = monotoneSensitivityAt f x := fun x ↦ by
    change sensitivityAt (fun u ↦ !restrictOnSupport f x u) (fun _ ↦ false) =
      sensitivityAt (restrictOnSupport f x) (fun _ ↦ false)
    exact sensitivityAt_not _ _
  exact Finset.sup_congr rfl fun x _ ↦ hpt x

/-- Output negation preserves `mbs(f)`. -/
theorem monotoneBlockSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity (fun y ↦ !f y) = monotoneBlockSensitivity f := by
  have hpt : ∀ x, monotoneBlockSensitivityAt (fun y ↦ !f y) x =
      monotoneBlockSensitivityAt f x := fun x ↦ by
    change blockSensitivityAt (fun u ↦ !restrictOnSupport f x u) (fun _ ↦ false) =
      blockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false)
    exact blockSensitivityAt_not _ _
  exact Finset.sup_congr rfl fun x _ ↦ hpt x

/-- Output negation preserves `MCC(f)`. -/
theorem monotoneCertificate_not {n : ℕ} (f : BooleanFunction n) :
    monotoneCertificate (fun y ↦ !f y) = monotoneCertificate f := by
  have hpt : ∀ x, monotoneCertificateAt (fun y ↦ !f y) x = monotoneCertificateAt f x := fun x ↦ by
    change certificateComplexityAt (fun u ↦ !restrictOnSupport f x u) (fun _ ↦ false) =
      certificateComplexityAt (restrictOnSupport f x) (fun _ ↦ false)
    exact certificateComplexityAt_not _ _
  exact Finset.sup_congr rfl fun x _ ↦ hpt x

/-- `mbs(f) = 0` if and only if `f` is constant. -/
theorem monotoneBlockSensitivity_eq_zero_iff {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0 x y
    have hall : ∀ z : BitString n, f z = f (fun _ ↦ false) := fun z ↦ by
      by_contra hne
      have hB : IsMonotoneSensitiveBlock f (fun _ ↦ false) (suppCoords z) := by
        refine ⟨fun _ _ ↦ rfl, ?_⟩
        have hflip : flipBlock (suppCoords z) (fun _ ↦ false) = z := by
          funext i
          cases hz : z i
          · rw [flipBlock_apply_of_notMem (by simp [hz])]
          · rw [flipBlock_apply_of_mem (by simp [hz])]; rfl
        rw [IsSensitiveBlock, hflip]
        exact hne
      have h1 : 1 ≤ monotoneBlockSensitivity f :=
        (card_le_monotoneBlockSensitivityAt (F := {suppCoords z})
          ⟨fun B hB ↦ by rwa [Finset.mem_singleton.mp hB], by simp⟩).trans
          (Finset.le_sup (f := monotoneBlockSensitivityAt f) (Finset.mem_univ _))
      omega
    rw [hall x, hall y]
  · intro hconst
    apply Nat.eq_zero_of_le_zero
    refine (monotoneBlockSensitivity_le_monotoneCertificate f).trans ?_
    refine Finset.sup_le fun x _ ↦ ?_
    have h0 : IsMonotoneCertificate f x ∅ :=
      ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y _ _ ↦ hconst y x⟩
    exact (monotoneCertificateAt_le h0).trans_eq Finset.card_empty

/-- Support restriction never increases `mbs`. -/
theorem monotoneBlockSensitivity_restrictOnSupport_le {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    monotoneBlockSensitivity (restrictOnSupport f x) ≤ monotoneBlockSensitivity f := by
  refine Finset.sup_le fun u _ ↦ ?_
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq (restrictOnSupport f x) u
  let mapEmb : Block (n - weight x) ↪ Block n :=
    ⟨fun B ↦ B.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩
  have hF' : IsMonotoneSensitiveFamily f (embedZero x u) (F.map mapEmb) := by
    constructor
    · intro B hB
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      have hB'mon := hF.1 B' hB'
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
        rw [embedZero_apply_zeroEmb]
        exact hB'mon.1 k hk
      · have hflip : flipBlock (B'.map (zeroEmb x)) (embedZero x u) =
            embedZero x (flipBlock B' u) := by
          funext i
          cases hi : x i
          · rw [embedZero_apply_of_false x _ hi]
            set k := (zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩
            have hk : zeroEmb x k = i := by simp [k]
            by_cases hmem : k ∈ B'
            · have hmem' : i ∈ B'.map (zeroEmb x) := Finset.mem_map.mpr ⟨k, hmem, hk⟩
              rw [flipBlock_apply_of_mem hmem, flipBlock_apply_of_mem hmem',
                embedZero_apply_of_false x u hi]
            · have hmem' : i ∉ B'.map (zeroEmb x) := by
                rw [Finset.mem_map]
                rintro ⟨k', hk', heq⟩
                exact hmem (((zeroEmb x).injective (heq.trans hk.symm)) ▸ hk')
              rw [flipBlock_apply_of_notMem hmem, flipBlock_apply_of_notMem hmem',
                embedZero_apply_of_false x u hi]
          · have hnot : i ∉ B'.map (zeroEmb x) := by
              rw [Finset.mem_map]
              rintro ⟨k, -, rfl⟩
              exact Bool.false_ne_true ((zeroEmb_apply_false x k).symm.trans hi)
            rw [flipBlock_apply_of_notMem hnot, embedZero_apply_of_true x _ hi,
              embedZero_apply_of_true x _ hi]
        change f (flipBlock (B'.map (zeroEmb x)) (embedZero x u)) ≠ f (embedZero x u)
        rw [hflip]
        simpa [IsSensitiveBlock, restrictOnSupport_apply] using hB'mon.2
    · intro A hA B hB hneAB
      obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      have hne' : A' ≠ B' := fun h ↦ hneAB (congrArg mapEmb h)
      change Disjoint (mapEmb A') (mapEmb B')
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_map.mp hiA
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_map.mp hiB
      exact Finset.disjoint_left.mp (hF.2 hA' hB' hne') hk1 ((zeroEmb x).injective heq ▸ hk2)
  rw [← hFcard, ← Finset.card_map mapEmb]
  exact (card_le_monotoneBlockSensitivityAt hF').trans
    (Finset.le_sup (f := monotoneBlockSensitivityAt f) (Finset.mem_univ _))

/-! ### Equality of monotone measures for monotone and symmetric Boolean functions -/

private theorem monotoneCertificate_le_monotoneSensitivity_of_monotone {n : ℕ}
    {f : BooleanFunction n} (hf : Monotone f) :
    monotoneCertificate f ≤ monotoneSensitivity f := by
  classical
  refine Finset.sup_le fun x _ ↦ ?_
  cases hfx : f x
  · obtain ⟨S, hS, hScard⟩ := exists_isMonotoneCertificate_card_eq f x
    let y : BitString n := fun i ↦ if i ∈ S then false else true
    have hxy : x ≤ y := fun i ↦ by
      cases hxi : x i
      · exact Bool.false_le _
      · have hiS : i ∉ S := fun hi ↦ Bool.false_ne_true ((hS.1 i hi).symm.trans hxi)
        simp [y, hiS]
    have hfy : f y = false := (hS.2 y hxy fun i hi ↦ by simp [y, hi]).trans hfx
    have hsens : ∀ i ∈ S, IsMonotoneSensitiveCoord f y i := by
      intro i hi
      have hyi : y i = false := by simp [y, hi]
      refine ⟨hyi, ?_⟩
      rw [IsSensitiveCoord, hyi, Bool.not_false, hfy]
      have hnotcert : ¬IsMonotoneCertificate f x (S.erase i) := by
        intro hc
        have hle := monotoneCertificateAt_le hc
        rw [Finset.card_erase_of_mem hi, hScard] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have hex : ∃ z : BitString n, x ≤ z ∧ (∀ j ∈ S.erase i, z j = false) ∧ f z ≠ f x := by
        by_contra hall
        push Not at hall
        exact hnotcert ⟨fun j hj ↦ hS.1 j (Finset.mem_of_mem_erase hj), hall⟩
      obtain ⟨z, _, hz0, hfz_ne⟩ := hex
      have hfz : f z = true := by
        rw [hfx] at hfz_ne
        cases hv : f z <;> simp_all
      have hzy : z ≤ Function.update y i true := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · by_cases hjS : j ∈ S
          · rw [hz0 j (Finset.mem_erase.mpr ⟨hj, hjS⟩)]; exact Bool.false_le _
          · simp [y, hj, hjS]
      have hfy' : f (Function.update y i true) = true := by
        have hle := hf hzy
        rw [hfz] at hle
        cases hv : f (Function.update y i true)
        · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
        · rfl
      rw [hfy']; decide
    rw [← hScard]
    exact (card_le_monotoneSensitivityAt hsens).trans
      (Finset.le_sup (f := monotoneSensitivityAt f) (Finset.mem_univ y))
  · have hcert0 : IsMonotoneCertificate f x ∅ := by
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hxy _ ↦ ?_⟩
      have hle := hf hxy
      rw [hfx] at hle
      cases hv : f y
      · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
      · exact hfx.symm
    exact ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty).trans (Nat.zero_le _)

/-- For any monotone (increasing or decreasing) Boolean function `f`, `ms(f) = MCC(f)`. -/
theorem monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool {n : ℕ}
    {f : BooleanFunction n} (hf : IsMonotoneBool f) :
    monotoneSensitivity f = monotoneCertificate f := by
  refine le_antisymm
    ((monotoneSensitivity_le_monotoneBlockSensitivity f).trans
      (monotoneBlockSensitivity_le_monotoneCertificate f)) ?_
  rcases hf with hmono | hanti
  · exact monotoneCertificate_le_monotoneSensitivity_of_monotone hmono
  · have hmono : Monotone (fun x ↦ !f x) := fun x y hxy ↦ by
      have h := hanti hxy
      cases hx : f x <;> cases hy : f y <;> simp_all
    rw [← monotoneCertificate_not f, ← monotoneSensitivity_not f]
    exact monotoneCertificate_le_monotoneSensitivity_of_monotone hmono

/-- For any symmetric Boolean function `f`, `ms(f) = MCC(f)`. -/
theorem monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric {n : ℕ}
    {f : BooleanFunction n} (hf : f.IsSymmetric) :
    monotoneSensitivity f = monotoneCertificate f := by
  classical
  obtain ⟨a, ha⟩ := hf.exists_eq_comp_weight
  refine le_antisymm
    ((monotoneSensitivity_le_monotoneBlockSensitivity f).trans
      (monotoneBlockSensitivity_le_monotoneCertificate f)) ?_
  refine Finset.sup_le fun x _ ↦ ?_
  let flips : Finset ℕ := (Finset.Ioc (weight x) n).filter fun k ↦ a k ≠ a (weight x)
  by_cases hflips : flips.Nonempty
  · obtain ⟨k₁, hk₁_mem, hk₁_min⟩ := Finset.exists_min_image flips id hflips
    dsimp only [id] at hk₁_min
    have hk₁_prop := Finset.mem_filter.mp hk₁_mem
    have hk₁_ioc := Finset.mem_Ioc.mp hk₁_prop.1
    have hwx_lt : weight x < k₁ := hk₁_ioc.1
    have hk₁_le : k₁ ≤ n := hk₁_ioc.2
    have hak₁_ne : a k₁ ≠ a (weight x) := hk₁_prop.2
    have hpred_eq : a (k₁ - 1) = a (weight x) := by
      by_cases hbase : weight x = k₁ - 1
      · rw [hbase]
      · by_contra hne
        have hmem : k₁ - 1 ∈ flips := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hne⟩
        have hle := hk₁_min (k₁ - 1) hmem
        omega
    obtain ⟨y, hy_mem⟩ := weightLayer_nonempty (n := n) (k := k₁ - 1) (by omega)
    have hwy : weight y = k₁ - 1 := mem_weightLayer.mp hy_mem
    have hsens_y : ∀ i ∈ zeroCoords y, IsMonotoneSensitiveCoord f y i := by
      intro i hi
      have hyi : y i = false := mem_zeroCoords.mp hi
      refine ⟨hyi, ?_⟩
      rw [IsSensitiveCoord, hyi, Bool.not_false, ← ha, ← ha, weight_update_true hyi, hwy]
      rw [show k₁ - 1 + 1 = k₁ by omega, hpred_eq]
      exact hak₁_ne
    have hms_ge : n - (k₁ - 1) ≤ monotoneSensitivity f := by
      have hcard : (zeroCoords y).card = n - (k₁ - 1) := by rw [card_zeroCoords, hwy]
      rw [← hcard]
      exact (card_le_monotoneSensitivityAt hsens_y).trans
        (Finset.le_sup (f := monotoneSensitivityAt f) (Finset.mem_univ y))
    have hsub_le : n - (k₁ - 1) ≤ (zeroCoords x).card := by
      rw [card_zeroCoords]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsub_le
    have hcert : IsMonotoneCertificate f x S := by
      refine ⟨fun i hi ↦ mem_zeroCoords.mp (hSsub hi), fun z hxz hz0 ↦ ?_⟩
      have hSsub_z : S ⊆ zeroCoords z := fun i hi ↦ mem_zeroCoords.mpr (hz0 i hi)
      have hcard_le : n - (k₁ - 1) ≤ n - weight z := by
        rw [← card_zeroCoords, ← hScard]; exact Finset.card_le_card hSsub_z
      have hwz_le : weight z ≤ k₁ - 1 := by
        have := weight_le_length z; omega
      have hwx_le : weight x ≤ weight z := monotone_weight hxz
      rw [← ha, ← ha]
      by_cases heq : weight z = weight x
      · rw [heq]
      · by_contra hne
        have hmem : weight z ∈ flips := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, weight_le_length z⟩, hne⟩
        have hmin := hk₁_min (weight z) hmem
        omega
    exact ((monotoneCertificateAt_le hcert).trans_eq hScard).trans hms_ge
  · have hcert0 : IsMonotoneCertificate f x ∅ := by
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun z hxz _ ↦ ?_⟩
      rw [← ha, ← ha]
      have hwx_le : weight x ≤ weight z := monotone_weight hxz
      by_cases heq : weight z = weight x
      · rw [heq]
      · by_contra hne
        exact hflips ⟨weight z, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, weight_le_length z⟩, hne⟩⟩
    exact ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty).trans (Nat.zero_le _)

/-- Collapse `ms(f) = mbs(f) = MCC(f)` for every monotone or symmetric Boolean function. -/
theorem monotone_measures_eq_of_isMonotoneBool_or_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : IsMonotoneBool f ∨ f.IsSymmetric) :
    monotoneSensitivity f = monotoneBlockSensitivity f ∧
      monotoneBlockSensitivity f = monotoneCertificate f := by
  have heq : monotoneSensitivity f = monotoneCertificate f := by
    rcases hf with hm | hs
    · exact monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool hm
    · exact monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric hs
  have h1 := monotoneSensitivity_le_monotoneBlockSensitivity f
  have h2 := monotoneBlockSensitivity_le_monotoneCertificate f
  have hmb : monotoneBlockSensitivity f = monotoneCertificate f := le_antisymm h2 (heq ▸ h1)
  exact ⟨heq.trans hmb.symm, hmb⟩

/-! ### `ODD-MAX-BIT` characterization of `mbs(f) ≤ 1` -/

/-- Alternating monomial decision function `ODD-MAX-BIT` evaluated on a list of coordinate sets:
`oddMaxBit (S :: rest) x = X_S(x) * (1 - oddMaxBit rest x)`. -/
def oddMaxBit {n : ℕ} : List (Finset (Fin n)) → BooleanFunction n
  | [] => fun _ ↦ false
  | S :: rest => fun x ↦ if ∀ i ∈ S, x i = true then !(oddMaxBit rest x) else false

/-- Real multilinear polynomial expansion of `oddMaxBit`. -/
theorem bitVal_oddMaxBit {n : ℕ} (L : List (Finset (Fin n))) (x : BitString n) :
    bitVal ℝ (oddMaxBit L x) =
      ∑ j : Fin L.length, (-1 : ℝ) ^ (j : ℕ) *
        ∏ r : Fin L.length with r ≤ j, monomial ℝ (L.get r) x := by
  induction L with
  | nil => simp [oddMaxBit]
  | cons S rest ih =>
    simp only [oddMaxBit, List.length_cons]
    have hsplit : (∑ j : Fin (rest.length + 1), (-1 : ℝ) ^ (j : ℕ) *
        ∏ r : Fin (rest.length + 1) with r ≤ j, monomial ℝ ((S :: rest).get r) x) =
        monomial ℝ S x - monomial ℝ S x *
          ∑ j : Fin rest.length, (-1 : ℝ) ^ (j : ℕ) *
            ∏ r : Fin rest.length with r ≤ j, monomial ℝ (rest.get r) x := by
      rw [Fin.sum_univ_succ]
      have h0 : (-1 : ℝ) ^ ((0 : Fin (rest.length + 1)) : ℕ) *
          ∏ r : Fin (rest.length + 1) with r ≤ 0, monomial ℝ ((S :: rest).get r) x =
          monomial ℝ S x := by
        have hf0 : (Finset.univ.filter fun r : Fin (rest.length + 1) ↦ r ≤ 0) = {0} := by
          ext r; simp
        rw [hf0, Finset.prod_singleton]
        simp
      rw [h0, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : (∏ r : Fin (rest.length + 1) with r ≤ j.succ,
          monomial ℝ ((S :: rest).get r) x) =
          monomial ℝ S x * ∏ r : Fin rest.length with r ≤ j, monomial ℝ (rest.get r) x := by
        have h0mem : (0 : Fin (rest.length + 1)) ∈
            Finset.univ.filter (fun r : Fin (rest.length + 1) ↦ r ≤ j.succ) := by
          simp
        rw [← Finset.mul_prod_erase _ _ h0mem]
        congr 1
        refine Finset.prod_bij (fun r hr ↦ r.pred (Finset.mem_erase.mp hr).1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_erase, Finset.mem_filter] at hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hle := hr.2.2
          cases r using Fin.cases with
          | zero => exact absurd rfl hr.1
          | succ r' => simpa using hle
        · intro r₁ hr₁ r₂ hr₂ hpred
          have h1 := (Finset.mem_erase.mp hr₁).1
          have h2 := (Finset.mem_erase.mp hr₂).1
          rw [← Fin.succ_pred r₁ h1, ← Fin.succ_pred r₂ h2, hpred]
        · intro r' hr'
          rw [Finset.mem_filter] at hr'
          refine ⟨r'.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mpr hr'.2⟩⟩, by simp⟩
        · intro r hr
          have h1 := (Finset.mem_erase.mp hr).1
          cases r using Fin.cases with
          | zero => exact absurd rfl h1
          | succ r' => simp
      rw [hprod, Fin.val_succ, pow_succ]
      ring
    rw [hsplit, ← ih, monomial_apply]
    split_ifs with hS
    · rw [bitVal_not]; ring
    · simp

/-- Any Boolean function with `mbs(f) = 1` and `f(0^n) = 0` has a unique minimum `1`-input `x`
below every other `1`-input. -/
theorem exists_min_true_of_monotoneBlockSensitivity_eq_one {n : ℕ} {f : BooleanFunction n}
    (hmbs : monotoneBlockSensitivity f = 1) (hf0 : f (fun _ ↦ false) = false) :
    ∃ x : BitString n, 0 < weight x ∧ f x = true ∧ ∀ y : BitString n, ¬(x ≤ y) → f y = false := by
  classical
  have hnc : ∃ u, f u = true := by
    by_contra hall
    push Not at hall
    have hconst : ∀ u v, f u = f v := fun u v ↦ by
      rw [Bool.eq_false_iff.mpr (hall u), Bool.eq_false_iff.mpr (hall v)]
    have h0 := (monotoneBlockSensitivity_eq_zero_iff f).mpr hconst
    omega
  obtain ⟨u0, hu0⟩ := hnc
  have hne : (Finset.univ.filter fun u : BitString n ↦ f u = true).Nonempty :=
    ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
  obtain ⟨x, hxmem, hxmin⟩ := Finset.exists_min_image _ weight hne
  have hfx : f x = true := (Finset.mem_filter.mp hxmem).2
  have hx_pos : 0 < weight x := by
    by_contra h0w
    have hw0 : weight x = 0 := Nat.eq_zero_of_not_pos h0w
    have hx0 : x = fun _ ↦ false := funext fun i ↦ by
      cases hi : x i
      · rfl
      · have hcard : 0 < (suppCoords x).card := Finset.card_pos.mpr ⟨i, mem_suppCoords.mpr hi⟩
        rw [card_suppCoords, hw0] at hcard
        omega
    rw [hx0, hf0] at hfx
    exact Bool.false_ne_true hfx
  refine ⟨x, hx_pos, hfx, fun y hnotle ↦ ?_⟩
  by_contra hfy_ne
  have hfy : f y = true := by cases h : f y <;> simp_all
  let w : BitString n := fun i ↦ x i && y i
  have hwx : w ≤ x := fun i ↦ by cases hx : x i <;> cases hy : y i <;> simp [w, hx, hy]
  have hw_lt : weight w < weight x := by
    have hstrict : ∃ i, w i = false ∧ x i = true := by
      have hex : ∃ i, ¬(x i ≤ y i) := by
        by_contra hall; push Not at hall; exact hnotle hall
      obtain ⟨i, hi⟩ := hex
      have hxi : x i = true := by
        cases hx : x i
        · exact absurd (by rw [hx]; exact Bool.false_le _) hi
        · rfl
      have hyi : y i = false := by
        cases hy : y i
        · rfl
        · exact absurd (by rw [hy]; exact Bool.le_true _) hi
      exact ⟨i, by simp [w, hxi, hyi], hxi⟩
    obtain ⟨i, hwi, hxi⟩ := hstrict
    have hsub : suppCoords w ⊂ suppCoords x := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, mem_suppCoords.mpr hxi, by simp [hwi]⟩
      · intro j hj
        rw [mem_suppCoords] at hj ⊢
        cases hxj : x j
        · have h := hwx j; rw [hj, hxj] at h; exact absurd h (show ¬(true ≤ false) by decide)
        · rfl
    simpa [card_suppCoords] using Finset.card_lt_card hsub
  have hfw : f w = false := by
    by_contra hfw1
    have hfwt : f w = true := by cases h : f w <;> simp_all
    have hle := hxmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwt⟩)
    omega
  let B₁ : Block n := Finset.univ.filter fun i ↦ x i = true ∧ w i = false
  let B₂ : Block n := Finset.univ.filter fun i ↦ y i = true ∧ w i = false
  have hB1 : IsMonotoneSensitiveBlock f w B₁ := by
    refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_⟩
    have hflip : flipBlock B₁ w = x := by
      funext i; cases hxi : x i <;> cases hyi : y i <;> simp [B₁, w, hxi, hyi]
    rw [IsSensitiveBlock, hflip, hfx, hfw]; decide
  have hB2 : IsMonotoneSensitiveBlock f w B₂ := by
    refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_⟩
    have hflip : flipBlock B₂ w = y := by
      funext i; cases hxi : x i <;> cases hyi : y i <;> simp [B₂, w, hxi, hyi]
    rw [IsSensitiveBlock, hflip, hfy, hfw]; decide
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hw1 : w i = true := by simp [w, h1.1, h2.1]
    exact Bool.false_ne_true (h1.2.symm.trans hw1)
  have hne12 : B₁ ≠ B₂ := fun h ↦ by
    rw [h, disjoint_self, Finset.bot_eq_empty] at hdisj
    have h2 := hB2.2
    rw [IsSensitiveBlock, hdisj, flipBlock_empty] at h2
    exact h2 rfl
  have hfam : IsMonotoneSensitiveFamily f w {B₁, B₂} := by
    refine ⟨fun C hC ↦ ?_, fun P hP Q hQ hPQ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hB1
      · rw [Finset.mem_singleton.mp hC]; exact hB2
    · rcases Finset.mem_insert.mp hP with rfl | hP <;>
        rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact absurd rfl hPQ
      · rw [Finset.mem_singleton.mp hQ]; exact hdisj
      · rw [Finset.mem_singleton.mp hP]; exact hdisj.symm
      · rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hQ] at hPQ
        exact absurd rfl hPQ
  have h2 : 2 ≤ monotoneBlockSensitivity f := by
    have hcard : ({B₁, B₂} : Finset (Block n)).card = 2 := Finset.card_pair hne12
    rw [← hcard]
    exact (card_le_monotoneBlockSensitivityAt hfam).trans
      (Finset.le_sup (f := monotoneBlockSensitivityAt f) (Finset.mem_univ w))
  omega

/-- Every Boolean function with `mbs(f) ≤ 1` equals `oddMaxBit L` or its output negation for some
nonempty list `L` of coordinate sets. -/
theorem exists_oddMaxBit_of_monotoneBlockSensitivity_le_one :
    ∀ {n : ℕ} (f : BooleanFunction n), monotoneBlockSensitivity f ≤ 1 →
      ∃ L : List (Finset (Fin n)), L ≠ [] ∧
        (f = oddMaxBit L ∨ f = fun x ↦ !oddMaxBit L x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hmbs
    by_cases h0 : monotoneBlockSensitivity f = 0
    · have hconst := (monotoneBlockSensitivity_eq_zero_iff f).mp h0
      cases hval : f (fun _ ↦ false)
      · refine ⟨[∅], by simp, Or.inr ?_⟩
        funext x
        rw [hconst x (fun _ ↦ false), hval]
        simp [oddMaxBit]
      · refine ⟨[∅], by simp, Or.inl ?_⟩
        funext x
        rw [hconst x (fun _ ↦ false), hval]
        simp [oddMaxBit]
    · have hmbs1 : monotoneBlockSensitivity f = 1 := by omega
      suffices hfalse : ∀ g : BooleanFunction n, monotoneBlockSensitivity g = 1 →
          g (fun _ ↦ false) = false →
          ∃ L : List (Finset (Fin n)), L ≠ [] ∧ g = oddMaxBit L by
        cases hf0 : f (fun _ ↦ false)
        · obtain ⟨L, hLne, hL⟩ := hfalse f hmbs1 hf0
          exact ⟨L, hLne, Or.inl hL⟩
        · have hmbs_not : monotoneBlockSensitivity (fun x ↦ !f x) = 1 := by
            rw [monotoneBlockSensitivity_not]; exact hmbs1
          obtain ⟨L, hLne, hL⟩ := hfalse (fun x ↦ !f x) hmbs_not (by simp [hf0])
          refine ⟨L, hLne, Or.inr ?_⟩
          funext x
          have hx := congrFun hL x
          rw [← hx, Bool.not_not]
      intro g hgmbs hg0
      obtain ⟨x, hx_pos, hgx, hzero⟩ := exists_min_true_of_monotoneBlockSensitivity_eq_one hgmbs hg0
      have hsub_lt : n - weight x < n := by
        have := weight_le_length x; omega
      let r : BooleanFunction (n - weight x) := fun u ↦ !restrictOnSupport g x u
      have hrmbs : monotoneBlockSensitivity r ≤ 1 := by
        rw [show r = fun u ↦ !restrictOnSupport g x u from rfl, monotoneBlockSensitivity_not]
        exact (monotoneBlockSensitivity_restrictOnSupport_le g x).trans (le_of_eq hgmbs)
      obtain ⟨L', hL'ne, hL'⟩ := ih (n - weight x) hsub_lt r hrmbs
      let liftL (M : List (Finset (Fin (n - weight x)))) : List (Finset (Fin n)) :=
        M.map fun T ↦ T.map (zeroEmb x)
      have hlift_eval : ∀ (M : List (Finset (Fin (n - weight x)))) (u : BitString (n - weight x)),
          oddMaxBit (liftL M) (embedZero x u) = oddMaxBit M u := by
        intro M u
        induction M with
        | nil => simp [liftL, oddMaxBit]
        | cons T rest ihM =>
          simp only [liftL, List.map_cons, oddMaxBit]
          have hcond : (∀ i ∈ T.map (zeroEmb x), embedZero x u i = true) ↔
              (∀ k ∈ T, u k = true) := by
            constructor
            · intro h k hk
              rw [← embedZero_apply_zeroEmb x u k]
              exact h (zeroEmb x k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
            · intro h i hi
              obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
              rw [embedZero_apply_zeroEmb]
              exact h k hk
          by_cases hT : ∀ k ∈ T, u k = true
          · have hT' := hcond.mpr hT
            split_ifs
            exact congrArg Bool.not ihM
          · have hT' : ¬∀ i ∈ T.map (zeroEmb x), embedZero x u i = true :=
              fun h ↦ hT (hcond.mp h)
            split_ifs
            rfl
      have hr0 : r (fun _ ↦ false) = false := by
        simp [r, restrictOnSupport_false, hgx]
      have hr_omb : ∃ M : List (Finset (Fin (n - weight x))), r = oddMaxBit M := by
        rcases hL' with hEq | hEq
        · exact ⟨L', hEq⟩
        · cases L' with
          | nil => exact absurd rfl hL'ne
          | cons T rest =>
            have hT0 : oddMaxBit (T :: rest) (fun _ ↦ false) = true := by
              have h0 := congrFun hEq (fun _ ↦ false)
              rw [hr0] at h0
              cases hval : oddMaxBit (T :: rest) (fun _ ↦ false)
              · rw [hval] at h0; exact absurd h0 (by decide)
              · rfl
            have hTe : T = ∅ := by
              by_contra hTne
              obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
              have hnot : ¬(∀ j ∈ T, (fun _ : Fin (n - weight x) ↦ false) j = true) :=
                fun h ↦ Bool.false_ne_true (h k hk)
              dsimp only [oddMaxBit] at hT0
              simp only [hnot, ↓reduceIte] at hT0
              exact Bool.false_ne_true hT0
            subst hTe
            refine ⟨rest, ?_⟩
            funext u
            rw [hEq]
            simp [oddMaxBit]
      obtain ⟨M, hM⟩ := hr_omb
      refine ⟨suppCoords x :: liftL M, by simp, ?_⟩
      funext y
      by_cases hxy : x ≤ y
      · have hcond : ∀ i ∈ suppCoords x, y i = true := fun i hi ↦ by
          have hxi := mem_suppCoords.mp hi
          cases hyi : y i
          · have h := hxy i; rw [hxi, hyi] at h; exact absurd h (show ¬(true ≤ false) by decide)
          · rfl
        obtain ⟨u, rfl⟩ := exists_embedZero_eq_of_le hxy
        dsimp only [oddMaxBit]
        split_ifs
        rw [hlift_eval]
        have hu := congrFun hM u
        simp only [r, restrictOnSupport_apply] at hu
        rw [← hu, Bool.not_not]
      · have hnot : ¬∀ i ∈ suppCoords x, y i = true := by
          intro h
          apply hxy
          intro i
          cases hxi : x i
          · exact Bool.false_le _
          · rw [h i (mem_suppCoords.mpr hxi)]
        simp only [oddMaxBit, hnot, ↓reduceIte]
        exact hzero y hxy

/-- Whenever `mbs(f) ≤ 1`, monotone certificate complexity coincides with monotone block
sensitivity (`MCC(f) = mbs(f)`). -/
theorem monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one {n : ℕ}
    {f : BooleanFunction n} (hmbs : monotoneBlockSensitivity f ≤ 1) :
    monotoneCertificate f = monotoneBlockSensitivity f := by
  refine le_antisymm ?_ (monotoneBlockSensitivity_le_monotoneCertificate f)
  refine Finset.sup_le fun x _ ↦ ?_
  change certificateComplexityAt (restrictOnSupport f x) (fun _ ↦ false) ≤
    monotoneBlockSensitivity f
  let h : BooleanFunction (n - weight x) := restrictOnSupport f x
  have hhmbs : monotoneBlockSensitivity h ≤ 1 :=
    (monotoneBlockSensitivity_restrictOnSupport_le f x).trans hmbs
  by_cases hh0 : monotoneBlockSensitivity h = 0
  · have hconst := (monotoneBlockSensitivity_eq_zero_iff h).mp hh0
    have hcert0 : IsCertificate h (fun _ ↦ false) ∅ := fun y _ ↦ hconst y _
    have hle : certificateComplexityAt h (fun _ ↦ false) ≤ 0 :=
      (certificateComplexityAt_le hcert0).trans_eq Finset.card_empty
    exact hle.trans (Nat.zero_le _)
  · have hh1 : monotoneBlockSensitivity h = 1 := by omega
    have hf1 : 1 ≤ monotoneBlockSensitivity f :=
      hh1 ▸ monotoneBlockSensitivity_restrictOnSupport_le f x
    suffices h1 : ∀ g : BooleanFunction (n - weight x),
        monotoneBlockSensitivity g = 1 → g (fun _ ↦ false) = false →
        certificateComplexityAt g (fun _ ↦ false) ≤ 1 by
      cases hval : h (fun _ ↦ false)
      · exact (h1 h hh1 hval).trans hf1
      · have hnot : certificateComplexityAt h (fun _ ↦ false) =
            certificateComplexityAt (fun u ↦ !h u) (fun _ ↦ false) :=
          (certificateComplexityAt_not h (fun _ ↦ false)).symm
        rw [hnot]
        exact (h1 (fun u ↦ !h u) (by rw [monotoneBlockSensitivity_not]; exact hh1)
          (by simp [hval])).trans hf1
    intro g hgmbs hg0
    obtain ⟨u, -, hgu, hu_zero⟩ := exists_min_true_of_monotoneBlockSensitivity_eq_one hgmbs hg0
    have hu_ne : ∃ k, u k = true := by
      by_contra hall
      push Not at hall
      have hu0 : u = fun _ ↦ false := funext fun k ↦ Bool.eq_false_iff.mpr (hall k)
      rw [hu0, hg0] at hgu
      exact Bool.false_ne_true hgu
    obtain ⟨k, hk⟩ := hu_ne
    have hcert : IsCertificate g (fun _ ↦ false) {k} := by
      intro y hy
      rw [hg0]
      apply hu_zero y
      intro hle
      have hyk := hy k (Finset.mem_singleton_self k)
      have h := hle k
      rw [hk, hyk] at h
      exact absurd h (show ¬(true ≤ false) by decide)
    exact (certificateComplexityAt_le hcert).trans_eq (Finset.card_singleton k)

end CslibFrontier.Computability.QueryComplexity
