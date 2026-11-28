module

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.FewP
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import Mathlib.Probability.ProductMeasure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Random-Oracle Probability Measure and Kolmogorov 0-1 Law

This module constructs the uniform fair-coin product probability measure over binary oracle
languages along the standard word enumeration, proves exact cylinder and finite-query counting
probabilities, establishes the Kolmogorov 0-1 law for finite-flip-invariant oracle events and a
cylinder density lemma for positive-measure events, and defines the complement classes `coAM`,
`coFewP`, and `coNPWithOracle`.

## Main definitions

* `CslibFrontier.Computability.Complexity.Classes.RandomOracle.OracleSeq`,
  `CslibFrontier.Computability.Complexity.Classes.RandomOracle.oracleSeqMeasure`,
  `CslibFrontier.Computability.Complexity.Classes.RandomOracle.oracleMeasure`,
  `CslibFrontier.Computability.Complexity.Classes.RandomOracle.IsOracleMeasurable`:
  uniform fair-coin product probability space on binary oracle languages.
* `CslibFrontier.Computability.Complexity.Classes.RandomOracle.coAM`,
  `CslibFrontier.Computability.Complexity.Classes.RandomOracle.coFewP`,
  `CslibFrontier.Computability.Complexity.Classes.RandomOracle.coNPWithOracle`:
  complement complexity classes.

## Main results

* `CslibFrontier.Computability.Complexity.Classes.RandomOracle.oracleMeasure_cylinder`:
  exact measure `(2⁻¹) ^ |z|` of a prefix cylinder.
* `CslibFrontier.Computability.Complexity.Classes.RandomOracle.oracleMeasure_finset_pred`:
  finite-query measurability and counting probability formula.
* `oracleMeasure_eq_zero_or_one_of_finiteFlip`:
  Kolmogorov 0-1 law for measurable oracle events invariant under finitely many coordinate flips.
* `CslibFrontier.Computability.Complexity.Classes.RandomOracle.exists_cylinder_density_ge`:
  cylinder density lemma for positive-measure oracle events.
-/

public section

namespace CslibFrontier.Computability.Complexity.Classes.RandomOracle

open Cslib.Complexity Cslib.Complexity.Measure
open Turing.MultiTapeTM MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

/-! ### Uniform random oracle probability measure -/

/-- An infinite sequence of oracle bits indexed along `stdWord : ℕ → List Bool`. -/
abbrev OracleSeq := ℕ → Bool

/-- The fair coin probability measure on `Bool`. -/
noncomputable def boolUniform : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure boolUniform := by
  refine ⟨?_⟩
  simp only [boolUniform, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ENNReal.inv_two_add_inv_two]

theorem boolUniform_singleton (b : Bool) : boolUniform {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [boolUniform, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- The uniform product probability measure on `OracleSeq = ℕ → Bool`. -/
noncomputable def oracleSeqMeasure : Measure OracleSeq :=
  Measure.infinitePi fun _ => boolUniform

instance : IsProbabilityMeasure oracleSeqMeasure := by
  unfold oracleSeqMeasure
  infer_instance

/-- Language corresponding to a characteristic sequence along `stdWord`. -/
def langOfSeq (ω : OracleSeq) : Set (List Bool) :=
  {w | ω (stdIndex w) = true}

open Classical in
/-- Characteristic sequence along `stdWord` of a language `A`. -/
noncomputable def seqOfLang (A : Set (List Bool)) : OracleSeq :=
  fun i => decide (stdWord i ∈ A)

@[simp]
theorem mem_langOfSeq_iff {ω : OracleSeq} {w : List Bool} :
    w ∈ langOfSeq ω ↔ ω (stdIndex w) = true := Iff.rfl

@[simp]
theorem langOfSeq_seqOfLang (A : Set (List Bool)) : langOfSeq (seqOfLang A) = A := by
  ext w
  simp [langOfSeq, seqOfLang]

@[simp]
theorem seqOfLang_langOfSeq (ω : OracleSeq) : seqOfLang (langOfSeq ω) = ω := by
  funext i
  simp [langOfSeq, seqOfLang]

/-- Probability measure of a class of oracle languages under the uniform fair-coin oracle
distribution. -/
noncomputable def oracleMeasure (E : Set (Set (List Bool))) : ℝ≥0∞ :=
  oracleSeqMeasure (langOfSeq ⁻¹' E)

/-- Measurability of a class of oracle languages under the product `σ`-algebra on `OracleSeq`. -/
def IsOracleMeasurable (E : Set (Set (List Bool))) : Prop :=
  MeasurableSet (langOfSeq ⁻¹' E)

theorem oracleMeasure_def (E : Set (Set (List Bool))) :
    oracleMeasure E = oracleSeqMeasure (langOfSeq ⁻¹' E) := by rfl

theorem isOracleMeasurable_iff (E : Set (Set (List Bool))) :
    IsOracleMeasurable E ↔ MeasurableSet (langOfSeq ⁻¹' E) := by rfl

@[simp]
theorem oracleMeasure_empty : oracleMeasure ∅ = 0 := by
  simp [oracleMeasure]

@[simp]
theorem oracleMeasure_univ : oracleMeasure Set.univ = 1 := by
  simp [oracleMeasure]

theorem oracleMeasure_mono {E F : Set (Set (List Bool))} (h : E ⊆ F) :
    oracleMeasure E ≤ oracleMeasure F :=
  measure_mono fun _ hω => h hω

theorem oracleMeasure_le_one (E : Set (Set (List Bool))) : oracleMeasure E ≤ 1 :=
  (oracleMeasure_mono (Set.subset_univ E)).trans_eq oracleMeasure_univ

theorem oracleMeasure_compl {E : Set (Set (List Bool))} (hE : IsOracleMeasurable E) :
    oracleMeasure Eᶜ = 1 - oracleMeasure E := by
  rw [oracleMeasure, Set.preimage_compl, prob_compl_eq_one_sub hE, oracleMeasure]

theorem oracleMeasure_iUnion_le {ι : Type*} [Countable ι] (E : ι → Set (Set (List Bool))) :
    oracleMeasure (⋃ i, E i) ≤ ∑' i, oracleMeasure (E i) := by
  simpa only [oracleMeasure, Set.preimage_iUnion] using
    measure_iUnion_le fun i => langOfSeq ⁻¹' E i

theorem oracleMeasure_union {E F : Set (Set (List Bool))} (hdisj : Disjoint E F)
    (hF : IsOracleMeasurable F) :
    oracleMeasure (E ∪ F) = oracleMeasure E + oracleMeasure F := by
  rw [oracleMeasure, Set.preimage_union, measure_union (hdisj.preimage langOfSeq) hF]
  rfl

theorem oracleMeasure_union_le (E F : Set (Set (List Bool))) :
    oracleMeasure (E ∪ F) ≤ oracleMeasure E + oracleMeasure F := by
  rw [oracleMeasure, Set.preimage_union]
  exact measure_union_le _ _

theorem isOracleMeasurable_compl {E : Set (Set (List Bool))} (hE : IsOracleMeasurable E) :
    IsOracleMeasurable Eᶜ :=
  hE.compl

theorem isOracleMeasurable_inter {E F : Set (Set (List Bool))}
    (hE : IsOracleMeasurable E) (hF : IsOracleMeasurable F) :
    IsOracleMeasurable (E ∩ F) :=
  hE.inter hF

theorem isOracleMeasurable_union {E F : Set (Set (List Bool))}
    (hE : IsOracleMeasurable E) (hF : IsOracleMeasurable F) :
    IsOracleMeasurable (E ∪ F) :=
  hE.union hF

theorem isOracleMeasurable_iUnion {ι : Type*} [Countable ι] {E : ι → Set (Set (List Bool))}
    (hE : ∀ i, IsOracleMeasurable (E i)) : IsOracleMeasurable (⋃ i, E i) := by
  simpa only [IsOracleMeasurable, Set.preimage_iUnion] using MeasurableSet.iUnion hE

theorem isOracleMeasurable_iInter {ι : Type*} [Countable ι] {E : ι → Set (Set (List Bool))}
    (hE : ∀ i, IsOracleMeasurable (E i)) : IsOracleMeasurable (⋂ i, E i) := by
  simpa only [IsOracleMeasurable, Set.preimage_iInter] using MeasurableSet.iInter hE

/-- The preimage of a prefix cylinder `cylinder z` in `OracleSeq` is a finite-coordinate
product cylinder on `Finset.range z.length`. -/
theorem preimage_cylinder_eq (z : List Bool) :
    langOfSeq ⁻¹' cylinder z =
      MeasureTheory.cylinder (Finset.range z.length)
        ({f : (i : Finset.range z.length) → Bool |
          ∀ i, f i = z[i.1]'(Finset.mem_range.mp i.2)}) := by
  ext ω
  simp only [Set.mem_preimage, mem_cylinder_iff, charPrefix_eq_iff, mem_langOfSeq_iff,
    stdIndex_stdWord, MeasureTheory.mem_cylinder, Set.mem_ofPred_eq]
  constructor
  · intro h ⟨i, hi⟩
    have hi' : i < z.length := Finset.mem_range.mp hi
    exact (Bool.eq_iff_iff.mpr (h i hi')).symm
  · intro h i hi
    have hi' : ω i = z[i]'hi := h ⟨i, Finset.mem_range.mpr hi⟩
    rw [hi']

theorem isOracleMeasurable_cylinder (z : List Bool) : IsOracleMeasurable (cylinder z) := by
  rw [isOracleMeasurable_iff, preimage_cylinder_eq, MeasureTheory.cylinder]
  exact (Finset.measurable_restrict (Finset.range z.length)) MeasurableSet.of_discrete

/-- Every prefix cylinder `cylinder z` has uniform oracle measure `2⁻¹ ^ |z|`. -/
theorem oracleMeasure_cylinder (z : List Bool) :
    oracleMeasure (cylinder z) = (2 : ℝ≥0∞)⁻¹ ^ z.length := by
  let S : Set ((i : Finset.range z.length) → Bool) :=
    Set.univ.pi fun i => ({z[i.1]'(Finset.mem_range.mp i.2)} : Set Bool)
  have hSeq : ({f : (i : Finset.range z.length) → Bool |
      ∀ i, f i = z[i.1]'(Finset.mem_range.mp i.2)}) = S := by
    ext f
    simp [S]
  rw [oracleMeasure, preimage_cylinder_eq, hSeq, oracleSeqMeasure,
    Measure.infinitePi_cylinder (μ := fun _ => boolUniform) (s := Finset.range z.length)
      (S := S) MeasurableSet.of_discrete, Measure.pi_pi]
  simp only [boolUniform_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_range]

/-- Measure of fixing a finite set of oracle queries `I : Finset ℕ` to prescribed Boolean values. -/
theorem oracleMeasure_finset_eq (I : Finset ℕ) (vals : ℕ → Bool) :
    oracleMeasure {R | ∀ i ∈ I, (stdWord i ∈ R ↔ vals i = true)} = (2 : ℝ≥0∞)⁻¹ ^ I.card := by
  let S : Set ((i : I) → Bool) := Set.univ.pi fun i => ({vals i.1} : Set Bool)
  have hpre : langOfSeq ⁻¹' {R | ∀ i ∈ I, (stdWord i ∈ R ↔ vals i = true)} =
      MeasureTheory.cylinder I S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_langOfSeq_iff, stdIndex_stdWord,
      MeasureTheory.mem_cylinder, S, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro h i
      exact Bool.eq_iff_iff.mpr (h i.1 i.2)
    · intro h i hi
      have := h ⟨i, hi⟩
      change ω i = vals i at this
      rw [this]
  rw [oracleMeasure, hpre, oracleSeqMeasure,
    Measure.infinitePi_cylinder (μ := fun _ => boolUniform) (s := I) (S := S)
      MeasurableSet.of_discrete, Measure.pi_pi]
  simp only [boolUniform_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

open Classical in
/-- Any set of languages determined by finitely many queries `I : Finset ℕ` is oracle-measurable
and its measure equals the fraction of assignments `I → Bool` satisfying the predicate. -/
theorem oracleMeasure_finset_pred (I : Finset ℕ) (P : (I → Bool) → Prop) [DecidablePred P] :
    IsOracleMeasurable {R | P fun i => decide (stdWord i.1 ∈ R)} ∧
    oracleMeasure {R | P fun i => decide (stdWord i.1 ∈ R)} =
      ((Finset.univ.filter P).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ I.card := by
  let S : Set ((i : I) → Bool) := {f : I → Bool | P f}
  have hpre : langOfSeq ⁻¹' {R | P fun i => decide (stdWord i.1 ∈ R)} =
      MeasureTheory.cylinder I S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_langOfSeq_iff, stdIndex_stdWord,
      Bool.decide_eq_true, MeasureTheory.mem_cylinder, S]
    rfl
  refine ⟨?_, ?_⟩
  · rw [isOracleMeasurable_iff, hpre, MeasureTheory.cylinder]
    exact (Finset.measurable_restrict I) MeasurableSet.of_discrete
  · rw [oracleMeasure, hpre, oracleSeqMeasure,
      Measure.infinitePi_cylinder (μ := fun _ => boolUniform) (s := I) (S := S)
        MeasurableSet.of_discrete]
    have hset : S = ⋃ f ∈ Finset.univ.filter P, ({f} : Set (I → Bool)) := by
      ext f
      simp [S]
    rw [hset, measure_biUnion_finset (fun f _ g _ hfg => Set.disjoint_singleton.mpr hfg)
      (fun _ _ => measurableSet_singleton _)]
    have hsing (f : I → Bool) :
        Measure.pi (fun _ : I => boolUniform) ({f} : Set (I → Bool)) = (2 : ℝ≥0∞)⁻¹ ^ I.card := by
      have hf : ({f} : Set (I → Bool)) = Set.univ.pi fun i => ({f i} : Set Bool) := by
        ext g
        simp [funext_iff]
      rw [hf, Measure.pi_pi]
      simp only [boolUniform_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    simp only [hsing, Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- Any oracle event determined solely by membership on a finite set of words `S` is
oracle-measurable. -/
theorem isOracleMeasurable_of_finset_dep (S : Finset (List Bool)) {E : Set (Set (List Bool))}
    (hdep : ∀ A B : Set (List Bool), (∀ w ∈ S, w ∈ A ↔ w ∈ B) → (A ∈ E ↔ B ∈ E)) :
    IsOracleMeasurable E := by
  let I : Finset ℕ := S.image stdIndex
  let P : (I → Bool) → Prop := fun f =>
    {w : List Bool | ∃ (h : stdIndex w ∈ I), f ⟨stdIndex w, h⟩ = true} ∈ E
  have hEq : E = {R | P fun i => decide (stdWord i.1 ∈ R)} := by
    ext R
    simp only [Set.mem_ofPred_eq, P]
    refine hdep R _ fun w hw => ?_
    have hI : stdIndex w ∈ I := Finset.mem_image_of_mem stdIndex hw
    simp [hI, stdWord_stdIndex]
  rw [hEq]
  exact (oracleMeasure_finset_pred I P).1

open Classical in
/-- Indexed `Fin m` form of `oracleMeasure_finset_pred` for injective word families. -/
theorem oracleMeasure_finset_pred_fin {m : ℕ} (f : Fin m → List Bool)
    (hf : Function.Injective f) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    IsOracleMeasurable {R | P fun i => decide (f i ∈ R)} ∧
    oracleMeasure {R | P fun i => decide (f i ∈ R)} =
      ((Finset.univ.filter P).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m := by
  let g : Fin m → ℕ := fun i => stdIndex (f i)
  have hg : Function.Injective g := fun i j h =>
    hf (by simpa [g, stdWord_stdIndex] using congrArg stdWord h)
  let I : Finset ℕ := Finset.univ.image g
  have hIcard : I.card = m := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  let e : Fin m ≃ I := Equiv.ofBijective
    (fun i => ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
    ⟨fun i j h => hg (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩⟩
  let Q : (I → Bool) → Prop := fun v => P (v ∘ e)
  have hEq : {R : Set (List Bool) | P fun i => decide (f i ∈ R)} =
      {R : Set (List Bool) | Q fun i => decide (stdWord i.1 ∈ R)} := by
    ext R
    simp only [Set.mem_ofPred_eq, Q, Function.comp_def]
    have heval (i : Fin m) : stdWord (e i).1 = f i := by
      change stdWord (g i) = f i
      exact stdWord_stdIndex (f i)
    simp_rw [heval]
  rw [hEq]
  obtain ⟨hm, hμ⟩ := oracleMeasure_finset_pred I Q
  refine ⟨hm, ?_⟩
  rw [hμ, hIcard]
  congr 1
  have hcard : (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun v _ => v ∘ e) (fun v hv => ?_) (fun v₁ _ v₂ _ h => ?_)
      (fun u hu => ⟨u ∘ e.symm, ?_, by funext i; simp⟩)
    · simpa [Q] using hv
    · funext y
      have := congrFun h (e.symm y)
      simpa using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, Function.comp_def] at hu ⊢
      convert hu using 1
      funext i; simp
  exact_mod_cast hcard

open Classical in
/-- Indexed `Fin m` form of `oracleMeasure_finset_eq` for injective word families. -/
theorem oracleMeasure_finset_eq_fin {m : ℕ} (f : Fin m → List Bool)
    (hf : Function.Injective f) (v : Fin m → Bool) :
    oracleMeasure {R | ∀ i : Fin m, decide (f i ∈ R) = v i} = (2 : ℝ≥0∞)⁻¹ ^ m := by
  have h := (oracleMeasure_finset_pred_fin f hf (fun r => r = v)).2
  have hset : {R : Set (List Bool) | ∀ i : Fin m, decide (f i ∈ R) = v i} =
      {R : Set (List Bool) | (fun i => decide (f i ∈ R)) = v} := by
    ext R; simp [funext_iff]
  rw [hset, h]
  have hfilt : (Finset.univ.filter fun r : Fin m → Bool => r = v) = {v} := by
    ext r; simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul]

/-- **Kolmogorov's 0-1 law for random oracles**: any measurable oracle event invariant under
changing finitely many oracle answers has measure `0` or `1`. -/
theorem oracleMeasure_eq_zero_or_one_of_finiteFlip {E : Set (Set (List Bool))}
    (hE : IsOracleMeasurable E)
    (hinv : ∀ A B : Set (List Bool),
      (∀ᶠ i in atTop, stdWord i ∈ A ↔ stdWord i ∈ B) → (A ∈ E ↔ B ∈ E)) :
    oracleMeasure E = 0 ∨ oracleMeasure E = 1 := by
  let s : ℕ → MeasurableSpace OracleSeq :=
    fun n => MeasurableSpace.comap (fun ω : OracleSeq => ω n) inferInstance
  have hs_le : ∀ n, s n ≤ (inferInstance : MeasurableSpace OracleSeq) := fun n =>
    (measurable_pi_apply n).comap_le
  have hindep_fun : iIndepFun (fun n (ω : OracleSeq) => ω n) oracleSeqMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_pi_apply n)]
    have hmap_id : oracleSeqMeasure.map (fun ω n => ω n) = oracleSeqMeasure := Measure.map_id
    have hcoord (n : ℕ) : oracleSeqMeasure.map (fun ω : OracleSeq => ω n) = boolUniform := by
      simpa only [oracleSeqMeasure] using Measure.infinitePi_map_eval
        (μ := fun _ : ℕ => boolUniform) (i := n)
    simp only [hmap_id, hcoord]
    rfl
  have hindep : iIndep s oracleSeqMeasure := hindep_fun
  have htail : MeasurableSet[limsup s atTop] (langOfSeq ⁻¹' E) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    let shiftN : OracleSeq → OracleSeq := fun ω i => if i < N then false else ω i
    have hshift_meas :
        @Measurable OracleSeq OracleSeq (⨆ i ≥ N, s i) inferInstance shiftN := by
      have hle : MeasurableSpace.comap shiftN (inferInstance : MeasurableSpace OracleSeq) ≤
          ⨆ i ≥ N, s i := by
        change MeasurableSpace.comap shiftN
          (⨆ i : ℕ, MeasurableSpace.comap (fun ω : OracleSeq => ω i) inferInstance) ≤ _
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun i => ?_
        rw [MeasurableSpace.comap_comp]
        by_cases hi : i < N
        · have hconst : (fun ω : OracleSeq => shiftN ω i) = fun _ => false := by
            funext ω; simp [shiftN, hi]
          change MeasurableSpace.comap (fun ω : OracleSeq => shiftN ω i) inferInstance ≤ _
          rw [hconst, MeasurableSpace.comap_const]
          exact bot_le
        · have hge : N ≤ i := Nat.le_of_not_lt hi
          have hproj : (fun ω : OracleSeq => shiftN ω i) = fun ω => ω i := by
            funext ω; simp [shiftN, hi]
          change MeasurableSpace.comap (fun ω : OracleSeq => shiftN ω i) inferInstance ≤ _
          rw [hproj]
          exact le_iSup₂_of_le i hge le_rfl
      exact fun t ht => hle _ ⟨t, ht, rfl⟩
    have heq : langOfSeq ⁻¹' E = shiftN ⁻¹' (langOfSeq ⁻¹' E) := by
      ext ω
      simp only [Set.mem_preimage]
      refine hinv (langOfSeq ω) (langOfSeq (shiftN ω)) ?_
      filter_upwards [eventually_ge_atTop N] with i hi
      simp [shiftN, Nat.not_lt.mpr hi]
    rw [heq]
    exact hshift_meas hE
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hindep htail

/-! ### Cylinder density lemma -/

/-- A prefix cylinder in `OracleSeq`. -/
private def seqCyl (z : List Bool) : Set OracleSeq := langOfSeq ⁻¹' cylinder z

private theorem mem_seqCyl_iff {z : List Bool} {ω : OracleSeq} :
    ω ∈ seqCyl z ↔ ∀ j (hj : j < z.length), z[j] = ω j := by
  rw [seqCyl, Set.mem_preimage, mem_cylinder_iff, charPrefix_eq_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [mem_langOfSeq_iff, stdIndex_stdWord]
  cases z[j] <;> cases ω j <;> simp

private theorem seqCyl_disjoint_of_same_len {z₁ z₂ : List Bool} (hlen : z₁.length = z₂.length)
    (hne : z₁ ≠ z₂) : Disjoint (seqCyl z₁) (seqCyl z₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  simp only [seqCyl, Set.mem_preimage, mem_cylinder_iff] at h₁ h₂
  rw [hlen] at h₁
  exact hne (h₁.symm.trans h₂)

/-- Expand a prefix `z` to all length-`L` extensions when `z.length ≤ L`. -/
private def expandCyl (L : ℕ) (z : List Bool) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin (L - z.length) → Bool)).image fun v => z ++ List.ofFn v

private theorem seqCyl_eq_biUnion_expandCyl {L : ℕ} {z : List Bool} :
    seqCyl z = ⋃ u ∈ expandCyl L z, seqCyl u := by
  ext ω
  simp only [Set.mem_iUnion, expandCyl, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
    mem_seqCyl_iff]
  constructor
  · intro h
    refine ⟨z ++ List.ofFn (fun i : Fin (L - z.length) => ω (z.length + i.1)),
      ⟨fun i => ω (z.length + i.1), rfl⟩, fun j hj => ?_⟩
    by_cases hlt : j < z.length
    · rw [List.getElem_append_left hlt]; exact h j hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_ofFn]
      have : z.length + (j - z.length) = j := Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)
      simp [this]
  · rintro ⟨u, ⟨v, rfl⟩, hu⟩ j hj
    have h1 := hu j (by simp; omega)
    rwa [List.getElem_append_left hj] at h1

private theorem length_mem_expandCyl {L : ℕ} {z u : List Bool} (hz : z.length ≤ L)
    (hu : u ∈ expandCyl L z) : u.length = L := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
  simp only [List.length_append, List.length_ofFn]
  omega

/-- Every finite union of prefix cylinders equals a finite disjoint union of equal-length prefix
cylinders. -/
private theorem exists_equalLen_union (U : Finset (List Bool)) :
    ∃ (L : ℕ) (V : Finset (List Bool)),
      (∀ u ∈ V, u.length = L) ∧
      (⋃ z ∈ U, seqCyl z) = ⋃ u ∈ V, seqCyl u := by
  let L : ℕ := U.sup List.length
  let V : Finset (List Bool) := U.biUnion (expandCyl L)
  refine ⟨L, V, fun u hu => ?_, ?_⟩
  · obtain ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu
    exact length_mem_expandCyl (Finset.le_sup (f := List.length) hz) huz
  · ext ω
    simp only [Set.mem_iUnion, V, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨z, hz, hω⟩
      rw [seqCyl_eq_biUnion_expandCyl (L := L)] at hω
      obtain ⟨u, hu, hωu⟩ := Set.mem_iUnion₂.mp hω
      exact ⟨u, ⟨z, hz, hu⟩, hωu⟩
    · rintro ⟨u, ⟨z, hz, hu⟩, hωu⟩
      refine ⟨z, hz, ?_⟩
      rw [seqCyl_eq_biUnion_expandCyl (L := L)]
      exact Set.mem_iUnion₂.mpr ⟨u, hu, hωu⟩

/-- Every measurable subset of `OracleSeq` is arbitrarily well approximated in symmetric difference
by a finite union of prefix cylinders. -/
private theorem exists_finset_symmDiff_lt {S : Set OracleSeq} (hS : MeasurableSet S)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ U : Finset (List Bool),
      oracleSeqMeasure (symmDiff S (⋃ z ∈ U, seqCyl z)) < δ := by
  classical
  let C : Set (Set OracleSeq) := Set.range seqCyl ∪ {∅}
  have hpi : IsPiSystem C := by
    intro A hA B hB hne
    rcases hA with ⟨z₁, rfl⟩ | rfl
    · rcases hB with ⟨z₂, rfl⟩ | rfl
      · obtain ⟨ω, h₁, h₂⟩ := hne
        rw [mem_seqCyl_iff] at h₁ h₂
        by_cases hlen : z₁.length ≤ z₂.length
        · have hsub : seqCyl z₂ ⊆ seqCyl z₁ := fun ω' hω' => by
            rw [mem_seqCyl_iff] at hω' ⊢
            intro j hj
            exact (h₁ j hj).trans ((h₂ j (hj.trans_le hlen)).symm.trans
              (hω' j (hj.trans_le hlen)))
          rw [Set.inter_eq_right.mpr hsub]
          exact Or.inl ⟨z₂, rfl⟩
        · have hsub : seqCyl z₁ ⊆ seqCyl z₂ := fun ω' hω' => by
            rw [mem_seqCyl_iff] at hω' ⊢
            intro j hj
            exact (h₂ j hj).trans ((h₁ j (hj.trans_le (Nat.le_of_not_le hlen))).symm.trans
              (hω' j (hj.trans_le (Nat.le_of_not_le hlen))))
          rw [Set.inter_eq_left.mpr hsub]
          exact Or.inl ⟨z₁, rfl⟩
      · simp at hne
    · simp at hne
  have hgen : (inferInstance : MeasurableSpace OracleSeq) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨n, t, -, rfl⟩
      let Sfin : Finset (Fin (n + 1) → Bool) :=
        Finset.univ.filter fun v : Fin (n + 1) → Bool => v ⟨n, Nat.lt_succ_self n⟩ ∈ t
      have hfin : (fun ω : OracleSeq => ω n) ⁻¹' t =
          ⋃ v ∈ Sfin, seqCyl (List.ofFn v) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Sfin, Finset.mem_filter, Finset.mem_univ,
          true_and, exists_prop, mem_seqCyl_iff, List.length_ofFn, List.getElem_ofFn]
        constructor
        · intro hω
          exact ⟨fun i => ω i.1, hω, fun _ _ => rfl⟩
        · rintro ⟨v, hv, hmatch⟩
          have heq : v ⟨n, Nat.lt_succ_self n⟩ = ω n := hmatch n (Nat.lt_succ_self n)
          rwa [← heq]
      rw [hfin]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
        MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨List.ofFn v, rfl⟩)
    · rintro A (⟨z, rfl⟩ | rfl)
      · exact isOracleMeasurable_cylinder z
      · exact MeasurableSet.empty
  let P : Set OracleSeq → Prop := fun A =>
    ∀ δ > 0, ∃ U : Finset (List Bool),
      oracleSeqMeasure (symmDiff A (⋃ z ∈ U, seqCyl z)) < δ
  suffices hP : P S from hP δ hδ
  refine MeasurableSpace.induction_on_inter (C := fun A _ => P A) hgen hpi ?_ ?_ ?_ ?_ S hS
  · intro d hd
    exact ⟨∅, by simpa using hd⟩
  · rintro A (⟨z, rfl⟩ | rfl) d hd
    · exact ⟨{z}, by simpa using hd⟩
    · exact ⟨∅, by simpa using hd⟩
  · intro A _ ih d hd
    obtain ⟨U, hU⟩ := ih d hd
    obtain ⟨L, V, hVlen, hVeq⟩ := exists_equalLen_union U
    let allL : Finset (List Bool) :=
      (Finset.univ : Finset (Fin L → Bool)).image List.ofFn
    let W : Finset (List Bool) := allL \ V
    have hWcomp : (⋃ u ∈ W, seqCyl u) = (⋃ u ∈ V, seqCyl u)ᶜ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_compl_iff, W, Finset.mem_sdiff, allL, Finset.mem_image,
        Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨u, ⟨⟨v, rfl⟩, huV⟩, hωu⟩ ⟨w, hwV, hωw⟩
        have hlen : w.length = (List.ofFn v).length := (hVlen w hwV).trans List.length_ofFn.symm
        have heq : w = List.ofFn v := by
          by_contra hne
          exact Set.disjoint_left.mp (seqCyl_disjoint_of_same_len hlen hne) hωw hωu
        exact huV (heq ▸ hwV)
      · intro hnot
        let u := charPrefix (langOfSeq ω) L
        have hulen : u.length = L := length_charPrefix _ L
        have huω : ω ∈ seqCyl u := by
          simp [seqCyl, u, mem_cylinder_iff, hulen]
        have huAll : ∃ v : Fin L → Bool, List.ofFn v = u :=
          ⟨fun i => u[i.1]'(hulen.symm ▸ i.2), List.ext_getElem (by simp [hulen]) fun i _ _ =>
            by simp⟩
        exact ⟨u, ⟨huAll, fun huV => hnot ⟨u, huV, huω⟩⟩, huω⟩
    have hsymm_compl (X Y : Set OracleSeq) : symmDiff Xᶜ Yᶜ = symmDiff X Y := by
      ext ω; by_cases hx : ω ∈ X <;> by_cases hy : ω ∈ Y <;> simp [symmDiff, hx, hy]
    refine ⟨W, ?_⟩
    rw [hWcomp, ← hVeq, hsymm_compl]
    exact hU
  · intro f hdisj hf ih d hd
    have hsum_ne_top : (∑' n, oracleSeqMeasure (f n)) ≠ ∞ := by
      rw [← measure_iUnion hdisj hf]
      exact measure_ne_top oracleSeqMeasure _
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, oracleSeqMeasure (f n)) atTop
        (nhds (∑' n, oracleSeqMeasure (f n))) :=
      ENNReal.tendsto_nat_tsum (fun n => oracleSeqMeasure (f n))
    have hd2 : 0 < d / 2 := ENNReal.half_pos hd.ne'
    have htail : ∃ N : ℕ, oracleSeqMeasure (⋃ n ≥ N, f n) < d / 2 := by
      by_cases h0 : (∑' n, oracleSeqMeasure (f n)) = 0
      · refine ⟨0, lt_of_le_of_lt ?_ hd2⟩
        calc oracleSeqMeasure (⋃ n ≥ 0, f n) ≤ ∑' n, oracleSeqMeasure (f n) := by
              simpa using measure_iUnion_le f
          _ = 0 := h0
      · have hlt : (∑' n, oracleSeqMeasure (f n)) - d / 2 < ∑' n, oracleSeqMeasure (f n) :=
          ENNReal.sub_lt_self hsum_ne_top h0 hd2.ne'
        have hEv := (tendsto_order.mp htend).1 _ hlt
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
        refine ⟨N, ?_⟩
        have hfull : (⋃ n, f n) = (⋃ n < N, f n) ∪ (⋃ n ≥ N, f n) := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨n, hn⟩
            rcases lt_or_ge n N with h | h
            · exact Or.inl ⟨n, h, hn⟩
            · exact Or.inr ⟨n, h, hn⟩
          · rintro (⟨n, -, hn⟩ | ⟨n, -, hn⟩) <;> exact ⟨n, hn⟩
        have hdisj2 : Disjoint (⋃ n < N, f n) (⋃ n ≥ N, f n) := by
          rw [Set.disjoint_left]
          rintro ω h₁ h₂
          obtain ⟨n₁, hn₁, hω₁⟩ := Set.mem_iUnion₂.mp h₁
          obtain ⟨n₂, hn₂, hω₂⟩ := Set.mem_iUnion₂.mp h₂
          exact Set.disjoint_left.mp (hdisj (by omega : n₁ ≠ n₂)) hω₁ hω₂
        have hm₂ : MeasurableSet (⋃ n ≥ N, f n) :=
          MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n
        have hsum_split : oracleSeqMeasure (⋃ n, f n) =
            oracleSeqMeasure (⋃ n < N, f n) + oracleSeqMeasure (⋃ n ≥ N, f n) := by
          rw [hfull, measure_union hdisj2 hm₂]
        have hhead : oracleSeqMeasure (⋃ n < N, f n) =
            ∑ n ∈ Finset.range N, oracleSeqMeasure (f n) := by
          have : (⋃ n < N, f n) = ⋃ n ∈ Finset.range N, f n := by ext ω; simp
          rw [this, measure_biUnion_finset (fun a _ b _ hab => hdisj hab) (fun n _ => hf n)]
        rw [measure_iUnion hdisj hf, hhead] at hsum_split
        have hhead_gt : (∑' n, oracleSeqMeasure (f n)) - d / 2 <
            ∑ n ∈ Finset.range N, oracleSeqMeasure (f n) := hN N le_rfl
        by_contra hge
        push Not at hge
        by_cases hsub : d / 2 ≤ ∑' n, oracleSeqMeasure (f n)
        · have h1 : (∑' n, oracleSeqMeasure (f n)) - d / 2 + d / 2 =
              ∑' n, oracleSeqMeasure (f n) := tsub_add_cancel_of_le hsub
          have h2 : ∑' n, oracleSeqMeasure (f n) <
              (∑ n ∈ Finset.range N, oracleSeqMeasure (f n)) + d / 2 := by
            rw [← h1]
            exact ENNReal.add_lt_add_right (ne_top_of_le_ne_top hsum_ne_top hsub) hhead_gt
          have h3 : (∑ n ∈ Finset.range N, oracleSeqMeasure (f n)) + d / 2 ≤
              ∑' n, oracleSeqMeasure (f n) := by
            rw [hsum_split]; gcongr
          exact not_lt.mpr h3 h2
        · have hlt' : ∑' n, oracleSeqMeasure (f n) < d / 2 := lt_of_not_ge hsub
          have hle' : oracleSeqMeasure (⋃ n ≥ N, f n) ≤ ∑' n, oracleSeqMeasure (f n) := by
            rw [hsum_split]; exact le_add_self
          exact not_lt.mpr hge (hle'.trans_lt hlt')
    obtain ⟨N, hNtail⟩ := htail
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · refine ⟨∅, ?_⟩
      have h0 : (⋃ n, f n) = ⋃ n ≥ 0, f n := by ext ω; simp
      have hem : (⋃ z ∈ (∅ : Finset (List Bool)), seqCyl z) = ∅ := by simp
      have hsym : symmDiff (⋃ n, f n) ∅ = ⋃ n, f n := by ext ω; simp [symmDiff]
      rw [hem, hsym, h0]
      exact hNtail.trans_le ENNReal.half_le_self
    · have hNne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hdN : 0 < d / 2 / N := ENNReal.div_pos hd2.ne' (ENNReal.natCast_ne_top N)
      have hUex : ∀ n : Fin N, ∃ U : Finset (List Bool),
          oracleSeqMeasure (symmDiff (f n.1) (⋃ z ∈ U, seqCyl z)) < d / 2 / N :=
        fun n => ih n.1 (d / 2 / N) hdN
      choose Us hUs using hUex
      let U : Finset (List Bool) := Finset.univ.biUnion Us
      refine ⟨U, ?_⟩
      have hUeq : (⋃ z ∈ U, seqCyl z) = ⋃ n : Fin N, ⋃ z ∈ Us n, seqCyl z := by
        ext ω
        simp only [Set.mem_iUnion, U, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨z, ⟨n, hz⟩, hω⟩ => ⟨n, z, hz, hω⟩, fun ⟨n, z, hz, hω⟩ => ⟨z, ⟨n, hz⟩, hω⟩⟩
      have hsub : symmDiff (⋃ n, f n) (⋃ z ∈ U, seqCyl z) ⊆
          (⋃ n ≥ N, f n) ∪ ⋃ n : Fin N, symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z) := by
        rw [hUeq]
        intro ω hω
        rcases hω with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
          by_cases hlt : n < N
          · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨n, hlt⟩, Or.inl ⟨hn, fun h => hR ?_⟩⟩)
            exact Set.mem_iUnion.mpr ⟨⟨n, hlt⟩, h⟩
          · exact Or.inl (Set.mem_iUnion₂.mpr ⟨n, Nat.le_of_not_lt hlt, hn⟩)
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
          refine Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun h => hR ?_⟩⟩)
          exact Set.mem_iUnion.mpr ⟨n.1, h⟩
      have hsum_lt : (∑ n : Fin N, oracleSeqMeasure (symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z))) <
          d / 2 := by
        by_cases hd_top : d = ∞
        · rw [hd_top, ENNReal.top_div_of_ne_top (by norm_num)]
          exact lt_of_le_of_lt (Finset.sum_le_sum fun n _ => measure_mono (Set.subset_univ _))
            (by simp [ENNReal.natCast_lt_top])
        · have hd2_top : d / 2 ≠ ∞ := ENNReal.div_ne_top hd_top (by norm_num)
          have hdN_top : d / 2 / N ≠ ∞ := ENNReal.div_ne_top hd2_top hNne
          have hlt_real : (∑ n : Fin N,
              (oracleSeqMeasure (symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z))).toReal) <
              (∑ _n : Fin N, (d / 2 / N).toReal) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩)
              fun n _ => ENNReal.toReal_strict_mono hdN_top (hUs n)
          have hfin_lhs : ∀ n : Fin N,
              oracleSeqMeasure (symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z)) ≠ ∞ :=
            fun n => measure_ne_top _ _
          have hEqR : (∑ _n : Fin N, (d / 2 / N).toReal) = (d / 2).toReal := by
            rw [← ENNReal.toReal_sum (fun _ _ => hdN_top), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul,
              ENNReal.mul_div_cancel hNne (ENNReal.natCast_ne_top N)]
          rw [← ENNReal.toReal_sum (fun n _ => hfin_lhs n), hEqR] at hlt_real
          exact (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr fun n _ => hfin_lhs n)
            hd2_top).mp hlt_real
      calc oracleSeqMeasure (symmDiff (⋃ n, f n) (⋃ z ∈ U, seqCyl z))
          ≤ oracleSeqMeasure ((⋃ n ≥ N, f n) ∪
              ⋃ n : Fin N, symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z)) := measure_mono hsub
        _ ≤ oracleSeqMeasure (⋃ n ≥ N, f n) +
              oracleSeqMeasure (⋃ n : Fin N, symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z)) :=
            measure_union_le _ _
        _ ≤ oracleSeqMeasure (⋃ n ≥ N, f n) +
              ∑ n : Fin N, oracleSeqMeasure (symmDiff (f n.1) (⋃ z ∈ Us n, seqCyl z)) := by
            gcongr
            exact measure_iUnion_fintype_le _ _
        _ < d / 2 + d / 2 := ENNReal.add_lt_add hNtail hsum_lt
        _ = d := ENNReal.add_halves d

/-- **Cylinder density lemma** for positive-measure oracle events: if `E` is oracle-measurable
with `oracleMeasure E > 0`, then for every `ε > 0` (with `ε ≤ 1`) there exists a finite prefix
`z : List Bool` such that `(1 - ε) * oracleMeasure (cylinder z) ≤ oracleMeasure (E ∩ cylinder z)`.
-/
theorem exists_cylinder_density_ge {E : Set (Set (List Bool))} (hE : IsOracleMeasurable E)
    (hpos : 0 < oracleMeasure E) {ε : ℝ≥0∞} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ z : List Bool,
      (1 - ε) * oracleMeasure (cylinder z) ≤ oracleMeasure (E ∩ cylinder z) := by
  by_cases hε_eq : ε = 1
  · refine ⟨[], ?_⟩
    simp [hε_eq]
  have hε_ne_top : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have hμE_ne_top : oracleMeasure E ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (oracleMeasure_le_one E)
  let δ : ℝ≥0∞ := ε * oracleMeasure E / 2
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.mul_pos hε.ne' hpos.ne').ne'
  obtain ⟨U, hU⟩ := exists_finset_symmDiff_lt hE hδ
  obtain ⟨L, V, hVlen, hVeq⟩ := exists_equalLen_union U
  rw [hVeq] at hU
  set S : Set OracleSeq := langOfSeq ⁻¹' E
  set W : Set OracleSeq := ⋃ u ∈ V, seqCyl u
  have hμS_eq : oracleSeqMeasure S = oracleMeasure E := rfl
  have hWmeas : MeasurableSet W :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun u _ => isOracleMeasurable_cylinder u
  have hWS : oracleSeqMeasure (W \ S) < δ :=
    lt_of_le_of_lt (measure_mono (fun ω hω => Or.inr hω)) hU
  have hSW : oracleSeqMeasure (S \ W) < δ :=
    lt_of_le_of_lt (measure_mono (fun ω hω => Or.inl hω)) hU
  have hW_pos : 0 < oracleSeqMeasure W := by
    by_contra h0
    have hW0 : oracleSeqMeasure W = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hS_le : oracleSeqMeasure S ≤ oracleSeqMeasure (S \ W) + oracleSeqMeasure W := by
      calc oracleSeqMeasure S ≤ oracleSeqMeasure ((S \ W) ∪ W) :=
            measure_mono fun ω hω => by by_cases h : ω ∈ W <;> simp [h, hω]
        _ ≤ _ := measure_union_le _ _
    rw [hW0, add_zero] at hS_le
    have hδ_lt : δ < oracleSeqMeasure S := by
      dsimp only [δ]
      rw [← hμS_eq]
      calc ε * oracleSeqMeasure S / 2 ≤ 1 * oracleSeqMeasure S / 2 := by gcongr
        _ = oracleSeqMeasure S / 2 := by rw [one_mul]
        _ < oracleSeqMeasure S := ENNReal.half_lt_self hpos.ne' hμE_ne_top
    exact not_lt.mpr hS_le (hSW.trans hδ_lt)
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [W, hemp] at hW_pos
  have hmain : (1 - ε) * oracleSeqMeasure W ≤ oracleSeqMeasure (S ∩ W) := by
    have hW_eq : oracleSeqMeasure W = oracleSeqMeasure (S ∩ W) + oracleSeqMeasure (W \ S) := by
      have hWsplit : W = (S ∩ W) ∪ (W \ S) := by
        ext ω; by_cases h : ω ∈ S <;> simp [h]
      conv_lhs => rw [hWsplit]
      rw [measure_union (Set.disjoint_left.mpr fun ω (h₁ : ω ∈ S ∩ W) (h₂ : ω ∈ W \ S) =>
        h₂.2 h₁.1) (hWmeas.diff hE)]
    have hS_le_W : oracleSeqMeasure S ≤ oracleSeqMeasure W + δ := by
      have hSsub : S ⊆ W ∪ (S \ W) := fun ω hω => by by_cases h : ω ∈ W <;> simp [h, hω]
      calc oracleSeqMeasure S ≤ oracleSeqMeasure (W ∪ (S \ W)) := measure_mono hSsub
        _ ≤ oracleSeqMeasure W + oracleSeqMeasure (S \ W) := measure_union_le _ _
        _ ≤ oracleSeqMeasure W + δ := by gcongr
    have hWS_le : oracleSeqMeasure (W \ S) ≤ ε * oracleSeqMeasure W := by
      have h1 : oracleSeqMeasure (W \ S) ≤ ε * oracleSeqMeasure S / 2 := hWS.le
      have h2 : ε * oracleSeqMeasure S / 2 ≤ ε * (oracleSeqMeasure W + δ) / 2 := by gcongr
      have h3 : ε * oracleSeqMeasure S / 2 ≤ ε * oracleSeqMeasure W / 2 + ε * δ / 2 := by
        calc ε * oracleSeqMeasure S / 2 ≤ ε * (oracleSeqMeasure W + δ) / 2 := h2
          _ = (ε * oracleSeqMeasure W + ε * δ) / 2 := by rw [mul_add]
          _ = ε * oracleSeqMeasure W / 2 + ε * δ / 2 := ENNReal.add_div
      have hδ_le_W : δ ≤ oracleSeqMeasure W := by
        have hδ2 : δ + δ = ε * oracleSeqMeasure S := ENNReal.add_halves _
        have hle : δ + δ ≤ oracleSeqMeasure S := hδ2 ▸ (mul_le_of_le_one_left' hε1)
        have hδ_ne_top : δ ≠ ∞ := ne_top_of_le_ne_top hμE_ne_top (le_self_add.trans hle)
        exact ENNReal.le_of_add_le_add_right hδ_ne_top (hle.trans hS_le_W)
      calc oracleSeqMeasure (W \ S) ≤ ε * oracleSeqMeasure W / 2 + ε * δ / 2 := h1.trans h3
        _ ≤ ε * oracleSeqMeasure W / 2 + ε * oracleSeqMeasure W / 2 := by gcongr
        _ = ε * oracleSeqMeasure W := ENNReal.add_halves _
    have hW_ne_top : oracleSeqMeasure W ≠ ∞ := measure_ne_top _ _
    have hsplit_one : (1 - ε) * oracleSeqMeasure W + ε * oracleSeqMeasure W =
        oracleSeqMeasure W := by
      rw [← add_mul, tsub_add_cancel_of_le hε1, one_mul]
    have hεW_ne_top : ε * oracleSeqMeasure W ≠ ∞ := ENNReal.mul_ne_top hε_ne_top hW_ne_top
    refine ENNReal.le_of_add_le_add_right hεW_ne_top ?_
    calc (1 - ε) * oracleSeqMeasure W + ε * oracleSeqMeasure W
        = oracleSeqMeasure W := hsplit_one
      _ = oracleSeqMeasure (S ∩ W) + oracleSeqMeasure (W \ S) := hW_eq
      _ ≤ oracleSeqMeasure (S ∩ W) + ε * oracleSeqMeasure W := by gcongr
  have hdisjV : (V : Set (List Bool)).PairwiseDisjoint seqCyl := fun u₁ hu₁ u₂ hu₂ hne =>
    seqCyl_disjoint_of_same_len ((hVlen u₁ hu₁).trans (hVlen u₂ hu₂).symm) hne
  have hWsum : oracleSeqMeasure W = ∑ u ∈ V, oracleSeqMeasure (seqCyl u) :=
    measure_biUnion_finset hdisjV fun u _ => isOracleMeasurable_cylinder u
  have hSWsum : oracleSeqMeasure (S ∩ W) = ∑ u ∈ V, oracleSeqMeasure (S ∩ seqCyl u) := by
    have hEq : S ∩ W = ⋃ u ∈ V, (S ∩ seqCyl u) := by
      ext ω; simp [W]
    rw [hEq, measure_biUnion_finset (fun u₁ hu₁ u₂ hu₂ hne =>
      (hdisjV hu₁ hu₂ hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun u _ => hE.inter (isOracleMeasurable_cylinder u))]
  rw [hWsum, hSWsum, Finset.mul_sum] at hmain
  by_contra hall
  push Not at hall
  have hne_top_L (u : List Bool) : oracleSeqMeasure (S ∩ seqCyl u) ≠ ∞ := measure_ne_top _ _
  have hne_top_R (u : List Bool) : (1 - ε) * oracleSeqMeasure (seqCyl u) ≠ ∞ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (measure_ne_top _ _)
  have hlt_real : (∑ u ∈ V, (oracleSeqMeasure (S ∩ seqCyl u)).toReal) <
      ∑ u ∈ V, ((1 - ε) * oracleSeqMeasure (seqCyl u)).toReal :=
    Finset.sum_lt_sum_of_nonempty hVne fun u _ =>
      ENNReal.toReal_strict_mono (hne_top_R u) (hall u)
  rw [← ENNReal.toReal_sum (fun u _ => hne_top_L u),
    ← ENNReal.toReal_sum (fun u _ => hne_top_R u)] at hlt_real
  have hlt := (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr fun u _ => hne_top_L u)
    (ENNReal.sum_ne_top.mpr fun u _ => hne_top_R u)).mp hlt_real
  exact not_lt.mpr hmain hlt

/-! ### Complement complexity classes -/

/-- The class `coAM`: complements of languages in `AM`. -/
def coAM {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ AM enc}

theorem mem_coAM {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coAM enc ↔ Aᶜ ∈ AM enc := by rfl

@[simp]
theorem compl_mem_coAM {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ coAM enc ↔ A ∈ AM enc := by
  simp [coAM]

/-- The class `coFewP`: complements of languages in `FewP`. -/
def coFewP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ FewP enc}

theorem mem_coFewP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coFewP enc ↔ Aᶜ ∈ FewP enc := by rfl

@[simp]
theorem compl_mem_coFewP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ coFewP enc ↔ A ∈ FewP enc := by
  simp [coFewP]

/-- The class `coNP^A`: complements of languages in `NP^A`. -/
def coNPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle A enc}

theorem mem_coNPWithOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ coNPWithOracle A enc ↔ Lᶜ ∈ NPWithOracle A enc := by rfl

@[simp]
theorem compl_mem_coNPWithOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {L : Set α} : Lᶜ ∈ coNPWithOracle A enc ↔ L ∈ NPWithOracle A enc := by
  simp [coNPWithOracle]

/-- `P^A` is closed under complement. -/
theorem compl_mem_PWithOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PWithOracle A enc) : Lᶜ ∈ PWithOracle A enc := by
  obtain ⟨f, hf, hLf⟩ := hL
  refine ⟨fun a => !(f a), hf.map (ComputableInPolyTime.of_finite Bool.not), fun a => ?_⟩
  simp [hLf a]

/-- `P^A ⊆ NP^A ∩ coNP^A`. -/
theorem PWithOracle_subset_NPWithOracle_inter_coNPWithOracle (A : Set (List Bool))
    {α : Type} (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ NPWithOracle A enc ∩ coNPWithOracle A enc := fun _ hL =>
  ⟨PWithOracle_subset_NPWithOracle A enc hL,
    PWithOracle_subset_NPWithOracle A enc (compl_mem_PWithOracle hL)⟩

end CslibFrontier.Computability.Complexity.Classes.RandomOracle
