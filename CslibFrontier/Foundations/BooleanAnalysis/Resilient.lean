module
-- upstream: candidate

public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Resilient Boolean Functions via Linear Codes

This module defines `t`-resilient functions on the Boolean hypercube (`IsResilient`) and proves
constructively that linear-rate `(n / 3)`-resilient maps `(Fin n → Bool) → (Fin m → Bool)` with
`25 * m ≥ 2 * n` exist for every `n ≥ 3`, using parity-check matrices of linear binary codes
constructed by the Gilbert–Varshamov volume bound.

## Main definitions

* `IsResilient`: `φ : (Fin n → Bool) → X` is `t`-resilient if fixing at most `t` input bits leaves
  `φ(x)` uniformly distributed over `X` when the remaining bits are uniform.
* `patchAssignment`: completion of a partial assignment on a coordinate subset.

## Main results

* `isResilient_iff_map_uniform`: equivalence between combinatorial fiber uniformity and uniform
  pushforward measure under random completions.
* `exists_resilient_linear_code`: existence of `(n / 3)`-resilient maps with linear output length
  `25 * m ≥ 2 * n` for all `n ≥ 3`.
* `exists_resilient_for_bits`: existence of a `(C / 3)`-resilient map onto `Fin ℓ → Bool` with
  `2 * C ≤ 25 * ℓ + 2`.
-/

public section
namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib.Probability
open scoped BigOperators

/-! ### Definition and probabilistic characterization of `t`-resilient functions -/

section ResilientDef

/-- A function `φ : (Fin n → Bool) → X` is `t`-resilient if for every set `S` of at most `t`
coordinates, every fixing `a` of the coordinates in `S`, and every target value `v : X`, the
number of completions `x` agreeing with `a` on `S` that map to `v` equals `2^(n - |S|) / |X|`. -/
@[expose] def IsResilient {n : ℕ} {X : Type*} [Fintype X] (t : ℕ) (φ : (Fin n → Bool) → X) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ (a : Fin n → Bool) (v : X),
    (@Finset.filter _ (fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ φ x = v)
      (Classical.decPred _) Finset.univ).card * Fintype.card X = 2 ^ (n - S.card)

/-- Extending an assignment `a` on `S` by `y` on `Sᶜ`. -/
def patchAssignment {n : ℕ} (S : Finset (Fin n)) (a : Fin n → Bool)
    (y : ↥(Sᶜ : Finset (Fin n)) → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ S then a i else y ⟨i, Finset.mem_compl.mpr h⟩

/-- Equivalence between `IsResilient` and exact uniformity of `φ(patchAssignment S a Y)` for
uniform `Y` on `Sᶜ → Bool`. -/
theorem isResilient_iff_map_uniform {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    {t : ℕ} {φ : (Fin n → Bool) → X} :
    IsResilient t φ ↔
      ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ (a : Fin n → Bool),
        (PMF.uniformOfFintype (↥(Sᶜ : Finset (Fin n)) → Bool)).map
          (fun y => φ (patchAssignment S a y)) = PMF.uniformOfFintype X := by
  classical
  have hbij : ∀ (S : Finset (Fin n)) (a : Fin n → Bool) (v : X),
      (Finset.univ.filter fun y : ↥(Sᶜ : Finset (Fin n)) → Bool =>
        v = φ (patchAssignment S a y)).card =
      (Finset.univ.filter fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ φ x = v).card := by
    intro S a v
    refine Finset.card_bij (fun y _ => patchAssignment S a y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, fun i hi => by simp [patchAssignment, hi], hy.2.symm⟩
    · intro y₁ _ y₂ _ heq
      funext ⟨i, hi⟩
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simpa [patchAssignment, hni] using congrFun heq i
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨fun i => x i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : patchAssignment S a (fun i => x i.1) = x := by
          funext i
          by_cases hi : i ∈ S
          · simp [patchAssignment, hi, hx.2.1 i hi]
          · simp [patchAssignment, hi]
        rw [heq, hx.2.2]
      · funext i
        by_cases hi : i ∈ S
        · simp [patchAssignment, hi, hx.2.1 i hi]
        · simp [patchAssignment, hi]
  constructor
  · intro hres S hS a
    ext v
    rw [PMF.map_apply, PMF.uniformOfFintype_apply]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [tsum_fintype, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, hbij S a v]
    have hcardY : Fintype.card (↥(Sᶜ : Finset (Fin n)) → Bool) = 2 ^ (n - S.card) := by
      simp
    rw [hcardY]
    have hspec : (Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i ∈ S, x i = a i) ∧ φ x = v).card * Fintype.card X = 2 ^ (n - S.card) := by
      convert hres S hS a v
    have hXne : (Fintype.card X : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2ne : ((2 ^ (n - S.card) : ℕ) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    have hcast : ((Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i ∈ S, x i = a i) ∧ φ x = v).card : ENNReal) * (Fintype.card X : ENNReal) =
        ((2 ^ (n - S.card) : ℕ) : ENNReal) := by
      exact_mod_cast hspec
    have h1 : ((Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i ∈ S, x i = a i) ∧ φ x = v).card : ENNReal) =
        ((2 ^ (n - S.card) : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹ := by
      rw [← hcast, mul_assoc, ENNReal.mul_inv_cancel hXne (ENNReal.natCast_ne_top _), mul_one]
    rw [h1, mul_right_comm, ENNReal.mul_inv_cancel h2ne (ENNReal.natCast_ne_top _), one_mul]
  · intro hmap S hS a v
    have h := congrArg (fun p : PMF X => p v) (hmap S hS a)
    rw [PMF.map_apply, PMF.uniformOfFintype_apply] at h
    simp_rw [PMF.uniformOfFintype_apply] at h
    rw [tsum_fintype, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, hbij S a v] at h
    have hcardY : Fintype.card (↥(Sᶜ : Finset (Fin n)) → Bool) = 2 ^ (n - S.card) := by
      simp
    rw [hcardY] at h
    have h2ne : ((2 ^ (n - S.card) : ℕ) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    have hXne : (Fintype.card X : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul := congrArg (fun z : ENNReal => z * ((2 ^ (n - S.card) : ℕ) : ENNReal) *
      (Fintype.card X : ENNReal)) h
    rw [mul_assoc _ ((2 ^ (n - S.card) : ℕ) : ENNReal)⁻¹,
      ENNReal.inv_mul_cancel h2ne (ENNReal.natCast_ne_top _), mul_one,
      mul_comm ((Fintype.card X : ENNReal)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel hXne (ENNReal.natCast_ne_top _), mul_one] at hmul
    have hnat : (Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i ∈ S, x i = a i) ∧ φ x = v).card * Fintype.card X = 2 ^ (n - S.card) := by
      exact_mod_cast hmul
    convert hnat

/-- Transport `t`-resilience across an equivalence of finite codomains. -/
theorem IsResilient.comp_equiv {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] {t : ℕ}
    {φ : (Fin n → Bool) → X} (hφ : IsResilient t φ) (e : X ≃ Y) :
    IsResilient t (e ∘ φ) := by
  classical
  intro S hS a v
  rw [← Fintype.card_congr e]
  have hfilt : (@Finset.filter _ (fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ (e ∘ φ) x = v)
      (Classical.decPred _) Finset.univ) =
      (@Finset.filter _ (fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ φ x = e.symm v)
        (Classical.decPred _) Finset.univ) := by
    ext x
    simp [Function.comp_apply, ← Equiv.eq_symm_apply]
  rw [hfilt]
  exact hφ S hS a (e.symm v)

/-- Composing a `t`-resilient function with coordinate projection preserves `t`-resilience. -/
theorem IsResilient.comp_restrict {n m m' : ℕ} {t : ℕ}
    {φ : (Fin n → Bool) → (Fin m → Bool)} (hφ : IsResilient t φ) (h : m' ≤ m) :
    IsResilient t (fun x (i : Fin m') => φ x ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  classical
  intro S hS a v
  let proj : (Fin m → Bool) → (Fin m' → Bool) := fun u i => u ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hfib : (Finset.univ.filter fun u : Fin m → Bool => proj u = v).card = 2 ^ (m - m') := by
    let e : {u : Fin m → Bool // proj u = v} ≃ (Fin (m - m') → Bool) :=
      { toFun := fun u j => u.1 ⟨m' + j.val, by omega⟩
        invFun := fun w =>
          ⟨fun i => if hi : i.val < m' then v ⟨i.val, hi⟩ else w ⟨i.val - m', by omega⟩, by
            funext i
            simp [proj, i.isLt]⟩
        left_inv := fun ⟨u, hu⟩ => by
          ext i
          by_cases hi : i.val < m'
          · simp only [hi, ↓reduceDIte]
            exact (congrFun hu ⟨i.val, hi⟩).symm
          · simp only [hi, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun w => by
          funext j
          have hnot : ¬(m' + j.val < m') := by omega
          simp [hnot] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_subtype] at hcard
    simpa using hcard
  have hpart : (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ i ∈ S, x i = a i) ∧ proj (φ x) = v).card =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool => proj u = v),
        (Finset.univ.filter fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ φ x = u).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx, hp⟩; exact ⟨φ x, hp, hx, rfl⟩
      · rintro ⟨u, hu, hx, rfl⟩; exact ⟨hx, hu⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)
  have hmul : (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ i ∈ S, x i = a i) ∧ proj (φ x) = v).card * 2 ^ m =
      2 ^ (m - m') * 2 ^ (n - S.card) := by
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ u : Fin m → Bool,
        (Finset.univ.filter fun x : Fin n → Bool => (∀ i ∈ S, x i = a i) ∧ φ x = u).card *
          2 ^ m = 2 ^ (n - S.card) := fun u => by
      have h' := hφ S hS a u
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h'
      convert h'
    simp_rw [hterm, Finset.sum_const, smul_eq_mul, hfib]
  have h2m : 2 ^ m = 2 ^ (m - m') * 2 ^ m' := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [h2m] at hmul
  have hpos : 0 < 2 ^ (m - m') := pow_pos two_pos _
  have hres : (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ i ∈ S, x i = a i) ∧ proj (φ x) = v).card * 2 ^ m' = 2 ^ (n - S.card) := by
    have : 2 ^ (m - m') * ((Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i ∈ S, x i = a i) ∧ proj (φ x) = v).card * 2 ^ m') =
        2 ^ (m - m') * 2 ^ (n - S.card) := by
      calc _ = (Finset.univ.filter fun x : Fin n → Bool =>
                (∀ i ∈ S, x i = a i) ∧ proj (φ x) = v).card * (2 ^ (m - m') * 2 ^ m') := by ring
        _ = 2 ^ (m - m') * 2 ^ (n - S.card) := hmul
    exact Nat.eq_of_mul_eq_mul_left hpos this
  simpa [proj] using hres

end ResilientDef

/-! ### Theorem: Existence of Linear `(n / 3)`-Resilient Functions -/

section ChorEtAl

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private def zMod2ToBool (x : ZMod 2) : Bool := x.val == 1

private def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun := zMod2ToBool
  left_inv b := by cases b <;> rfl
  right_inv x := by match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- A binary linear map `φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` whose transpose rows
span a linear code with minimum Hamming weight `≥ t + 1` is `t`-resilient. -/
private theorem isResilient_of_linearCode {n m t : ℕ} (g : Fin m → Fin n → ZMod 2)
    (hdist : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      t + 1 ≤ hammingNorm (fun i : Fin n => ∑ j : Fin m, c j * g j i)) :
    IsResilient t (fun (x : Fin n → Bool) (j : Fin m) =>
      boolEquivZMod2.symm (∑ i : Fin n, g j i * boolEquivZMod2 (x i))) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let eIn : (Fin n → Bool) ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ => boolEquivZMod2
  let eOut : (Fin m → ZMod 2) ≃ (Fin m → Bool) := Equiv.piCongrRight fun _ => boolEquivZMod2.symm
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x j => ∑ i : Fin n, g j i * x i
      map_add' := fun x y => by funext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  intro S hS a v
  let aZ : Fin n → ZMod 2 := eIn a
  let vZ : Fin m → ZMod 2 := eOut.symm v
  let extZ : (↥(Sᶜ : Finset (Fin n)) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun y i => if h : i ∈ S then 0 else y ⟨i, Finset.mem_compl.mpr h⟩
      map_add' := fun y₁ y₂ => by funext i; by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun r y => by funext i; by_cases h : i ∈ S <;> simp [h] }
  let L : (↥(Sᶜ : Finset (Fin n)) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Φ.comp extZ
  have hL_surj : Function.Surjective L := by
    by_contra hnsurj
    have hne : LinearMap.range L ≠ ⊤ := fun htop =>
      hnsurj (LinearMap.range_eq_top.mp htop)
    have hex_not : ∃ u₀ : Fin m → ZMod 2, u₀ ∉ LinearMap.range L := by
      by_contra hall
      push Not at hall
      exact hne (top_unique fun u _ => hall u)
    obtain ⟨u₀, hu₀⟩ := hex_not
    let Q := (Fin m → ZMod 2) ⧸ LinearMap.range L
    have hq_ne : (Submodule.Quotient.mk u₀ : Q) ≠ 0 := by
      intro hz
      exact hu₀ ((Submodule.Quotient.mk_eq_zero _).mp hz)
    let B := Module.Basis.ofVectorSpace (ZMod 2) Q
    have hB_ne : ∃ b, (B.repr (Submodule.Quotient.mk u₀)) b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq_ne
      apply B.repr.injective
      ext b
      simpa using hall b
    obtain ⟨b₀, hb₀⟩ := hB_ne
    let ψ : Q →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply b₀).comp B.repr.toLinearMap
    let c : Fin m → ZMod 2 := fun j => ψ (Submodule.Quotient.mk (Pi.single j 1))
    have hψ_eval : ∀ u : Fin m → ZMod 2,
        ψ (Submodule.Quotient.mk u) = ∑ j : Fin m, c j * u j := by
      intro u
      have hu : u = ∑ j : Fin m, u j • Pi.single j (1 : ZMod 2) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have hmk : ∀ w : Fin m → ZMod 2, Submodule.Quotient.mk w = (LinearMap.range L).mkQ w :=
        fun _ => rfl
      conv_lhs => rw [hmk u, hu]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hz : ψ (Submodule.Quotient.mk u₀) = 0 := by rw [hψ_eval, hc0]; simp
      exact hb₀ hz
    have hc_orth : ∀ y : ↥(Sᶜ : Finset (Fin n)) → ZMod 2, ∑ j : Fin m, c j * L y j = 0 := by
      intro y
      rw [← hψ_eval (L y)]
      have hmem : L y ∈ LinearMap.range L := ⟨y, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    have hzero_outside : ∀ i : Fin n, i ∉ S → (∑ j : Fin m, c j * g j i) = 0 := by
      intro i hi
      let i' : ↥(Sᶜ : Finset (Fin n)) := ⟨i, Finset.mem_compl.mpr hi⟩
      have hval := hc_orth (Pi.single i' 1)
      have hLi : ∀ j : Fin m, L (Pi.single i' 1) j = g j i := fun j => by
        simp only [L, Φ, extZ, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp [hi, i']
        · intro k _ hki
          by_cases hkS : k ∈ S
          · simp [hkS]
          · have hne' : (⟨k, Finset.mem_compl.mpr hkS⟩ : ↥(Sᶜ : Finset (Fin n))) ≠ i' :=
              fun h => hki (congrArg Subtype.val h)
            simp [hkS, Pi.single_eq_of_ne hne']
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simpa [hLi] using hval
    have hsupp : (Finset.univ.filter fun i : Fin n => (∑ j : Fin m, c j * g j i) ≠ 0) ⊆ S := by
      intro i hi
      by_contra hni
      exact (Finset.mem_filter.mp hi).2 (hzero_outside i hni)
    have hnorm_le : hammingNorm (fun i : Fin n => ∑ j : Fin m, c j * g j i) ≤ t := by
      calc hammingNorm (fun i : Fin n => ∑ j : Fin m, c j * g j i)
          ≤ S.card := Finset.card_le_card hsupp
        _ ≤ t := hS
    have hnorm_ge := hdist c hc_ne
    omega
  let base : Fin n → ZMod 2 := fun i => if i ∈ S then aZ i else 0
  let target : Fin m → ZMod 2 := vZ - Φ base
  obtain ⟨y₀, hy₀⟩ := hL_surj target
  have hfib_card : (Finset.univ.filter fun y : ↥(Sᶜ : Finset (Fin n)) → ZMod 2 =>
      L y = target).card = Fintype.card (LinearMap.ker L) := by
    let e : {y // L y = target} ≃ LinearMap.ker L :=
      { toFun := fun y => ⟨y.1 - y₀, by rw [LinearMap.mem_ker, map_sub, y.2, hy₀, sub_self]⟩
        invFun := fun k => ⟨k.1 + y₀, by rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hy₀]⟩
        left_inv := fun y => by ext; simp
        right_inv := fun k => by ext; simp }
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hker_mul : Fintype.card (LinearMap.ker L) * Fintype.card (Fin m → ZMod 2) =
      Fintype.card (↥(Sᶜ : Finset (Fin n)) → ZMod 2) := by
    have hq := Fintype.card_congr (LinearMap.quotKerEquivOfSurjective L hL_surj).toEquiv
    have hsub := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker L)
    simp only [Nat.card_eq_fintype_card] at hsub
    rw [hq] at hsub
    exact hsub.symm
  have hbij : (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ i ∈ S, x i = a i) ∧
        (fun j : Fin m => boolEquivZMod2.symm (∑ i : Fin n, g j i * boolEquivZMod2 (x i))) =
          v).card =
      (Finset.univ.filter fun y : ↥(Sᶜ : Finset (Fin n)) → ZMod 2 => L y = target).card := by
    refine Finset.card_bij
      (fun x _ => fun i : ↥(Sᶜ : Finset (Fin n)) => boolEquivZMod2 (x i.1)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdecomp : eIn x = base +
          extZ (fun i : ↥(Sᶜ : Finset (Fin n)) => boolEquivZMod2 (x i.1)) := by
        funext i
        by_cases hi : i ∈ S
        · simp [eIn, base, extZ, hi, aZ, hx.2.1 i hi]
        · simp [eIn, base, extZ, hi]
      have hΦx : Φ (eIn x) = vZ := by
        have h' : eOut (Φ (eIn x)) = v := hx.2.2
        simpa [vZ] using congrArg eOut.symm h'
      have hadd : Φ base + L (fun i : ↥(Sᶜ : Finset (Fin n)) => boolEquivZMod2 (x i.1)) = vZ := by
        change Φ base + Φ (extZ (fun i : ↥(Sᶜ : Finset (Fin n)) => boolEquivZMod2 (x i.1))) = vZ
        rw [← map_add, ← hdecomp, hΦx]
      exact eq_sub_of_add_eq' hadd
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      funext i
      by_cases hi : i ∈ S
      · exact (hx₁.2.1 i hi).trans (hx₂.2.1 i hi).symm
      · exact boolEquivZMod2.injective (congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩)
    · intro y hy
      rw [Finset.mem_filter] at hy
      let x : Fin n → Bool := fun i =>
        if h : i ∈ S then a i else boolEquivZMod2.symm (y ⟨i, Finset.mem_compl.mpr h⟩)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [x, hi], ?_⟩, ?_⟩
      · have hdecomp : eIn x = base + extZ y := by
          funext i
          by_cases hi : i ∈ S
          · simp [x, eIn, base, extZ, hi, aZ]
          · simp [x, eIn, base, extZ, hi]
        have hΦx : Φ (eIn x) = vZ := by
          rw [hdecomp, map_add]
          change Φ base + L y = vZ
          rw [hy.2]
          exact add_sub_cancel _ _
        have heq := congrArg eOut hΦx
        funext j
        simpa [eOut, Φ, eIn, vZ] using congrFun heq j
      · funext ⟨i, hi⟩
        have hni : i ∉ S := Finset.mem_compl.mp hi
        simp [x, hni]
  have hcard1 : Fintype.card (Fin m → Bool) = Fintype.card (Fin m → ZMod 2) := by simp
  have hcard2 : Fintype.card (↥(Sᶜ : Finset (Fin n)) → ZMod 2) = 2 ^ (n - S.card) := by
    simp
  have hres : (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ i ∈ S, x i = a i) ∧
        (fun j : Fin m => boolEquivZMod2.symm (∑ i : Fin n, g j i * boolEquivZMod2 (x i))) =
          v).card * Fintype.card (Fin m → Bool) = 2 ^ (n - S.card) := by
    rw [hbij, hfib_card, hcard1, hker_mul, hcard2]
  convert hres

/-- Cardinality of a Hamming ball of radius `r` in `Fin n → ZMod 2`. -/
private theorem card_hammingBall_le_sum_choose (n r : ℕ) (v : Fin n → ZMod 2) :
    (Finset.univ.filter fun w : Fin n → ZMod 2 => hammingDist w v ≤ r).card ≤
      ∑ j ∈ Finset.range (r + 1), n.choose j := by
  classical
  have hbij : (Finset.univ.filter fun w : Fin n → ZMod 2 => hammingDist w v ≤ r).card =
      (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ r).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin n => w i ≠ v i) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, hw.2⟩
    · intro w₁ _ w₂ _ heq
      funext i
      have hiff : w₁ i ≠ v i ↔ w₂ i ≠ v i := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      have hz2 : ∀ a b c : ZMod 2, (a ≠ c ↔ b ≠ c) → a = b := by decide
      exact hz2 (w₁ i) (w₂ i) (v i) hiff
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine ⟨fun i => if i ∈ S then v i + 1 else v i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin n =>
            (if i ∈ S then v i + 1 else v i) ≠ v i) = S := by
          ext i
          by_cases hi : i ∈ S <;> simp [hi]
        simpa [hammingDist, hfilt] using hS.2
      · ext i
        by_cases hi : i ∈ S <;> simp [hi]
  rw [hbij]
  have hpart : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ r) =
      (Finset.range (r + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hS⟩ => by omega⟩
  rw [hpart]
  calc ((Finset.range (r + 1)).biUnion fun j =>
          Finset.powersetCard j (Finset.univ : Finset (Fin n))).card
      ≤ ∑ j ∈ Finset.range (r + 1),
          (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), n.choose j := by
        refine Finset.sum_congr rfl fun j _ => by simp

/-- Greedy linear Gilbert–Varshamov construction over `ZMod 2`. -/
private theorem exists_binary_linearCode_minWeight {n m d : ℕ} (hd : 1 ≤ d)
    (hvg : (∑ j ∈ Finset.range d, n.choose j) * 2 ^ (m - 1) < 2 ^ n) :
    ∃ g : Fin m → Fin n → ZMod 2,
      ∀ c : Fin m → ZMod 2, c ≠ 0 →
        d ≤ hammingNorm (fun i : Fin n => ∑ j : Fin m, c j * g j i) := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun c hc => absurd (funext fun i => i.elim0) hc⟩
  | succ k ih =>
    have hvg' : (∑ j ∈ Finset.range d, n.choose j) * 2 ^ (k - 1) < 2 ^ n := by
      refine lt_of_le_of_lt ?_ hvg
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
    obtain ⟨g, hg⟩ := ih hvg'
    let V : Finset (Fin n → ZMod 2) :=
      Finset.univ.image fun c : Fin k → ZMod 2 => fun i => ∑ j : Fin k, c j * g j i
    let bad : Finset (Fin n → ZMod 2) :=
      V.biUnion fun v => Finset.univ.filter fun w => hammingDist w v ≤ d - 1
    have hbad_lt : bad.card < (Finset.univ : Finset (Fin n → ZMod 2)).card := by
      have hVcard : V.card ≤ 2 ^ k := by
        calc V.card ≤ (Finset.univ : Finset (Fin k → ZMod 2)).card := Finset.card_image_le
          _ = 2 ^ k := by simp
      have hball : ∀ v : Fin n → ZMod 2,
          (Finset.univ.filter fun w : Fin n → ZMod 2 => hammingDist w v ≤ d - 1).card ≤
            ∑ j ∈ Finset.range d, n.choose j := fun v => by
        simpa [Nat.sub_add_cancel hd] using card_hammingBall_le_sum_choose n (d - 1) v
      have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
      rw [hcard_univ]
      calc bad.card
          ≤ ∑ v ∈ V, (Finset.univ.filter fun w : Fin n → ZMod 2 =>
              hammingDist w v ≤ d - 1).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ V, ∑ j ∈ Finset.range d, n.choose j := Finset.sum_le_sum fun v _ => hball v
        _ = V.card * ∑ j ∈ Finset.range d, n.choose j := by simp
        _ ≤ 2 ^ k * ∑ j ∈ Finset.range d, n.choose j := Nat.mul_le_mul_right _ hVcard
        _ = (∑ j ∈ Finset.range d, n.choose j) * 2 ^ k := Nat.mul_comm _ _
        _ < 2 ^ n := by simpa using hvg
    have hex : ∃ w : Fin n → ZMod 2, w ∉ bad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin n → ZMod 2)) ⊆ bad := fun w _ => hall w
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hex
    refine ⟨(Fin.cons w g : Fin (k + 1) → Fin n → ZMod 2), fun c hc => ?_⟩
    have hsum_eq : (fun i : Fin n => ∑ j : Fin (k + 1),
        c j * (Fin.cons w g : Fin (k + 1) → Fin n → ZMod 2) j i) =
        fun i => c 0 * w i + ∑ j : Fin k, c j.succ * g j i := by
      funext i
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum_eq]
    have hc0_cases : c 0 = 0 ∨ c 0 = 1 := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact hz2 (c 0)
    rcases hc0_cases with hc0 | hc0
    · have htail_ne : Fin.tail c ≠ 0 := by
        intro ht
        apply hc
        funext j
        induction j using Fin.cases with
        | zero => exact hc0
        | succ j => exact congrFun ht j
      simpa [hc0, Fin.tail] using hg (Fin.tail c) htail_ne
    · let v : Fin n → ZMod 2 := fun i => ∑ j : Fin k, c j.succ * g j i
      have hv : v ∈ V := Finset.mem_image.mpr ⟨Fin.tail c, Finset.mem_univ _, rfl⟩
      have hdist_ge : d ≤ hammingDist w v := by
        by_contra hlt
        push Not at hlt
        apply hw
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      have hnorm_eq : hammingNorm (fun i : Fin n => w i + v i) =
          hammingDist w v := by
        simp only [hammingNorm, hammingDist]
        congr 1
        ext i
        have hadd : ∀ a b : ZMod 2, a + b ≠ 0 ↔ a ≠ b := by decide
        simpa using hadd (w i) (v i)
      simpa [hc0, v, hnorm_eq] using hdist_ge

/-- Elementary binomial tail bound at rate `1 / 3` in `ℕ`:
`(∑ j ≤ n / 3, n.choose j) ^ 3 * 4 ^ n ≤ 27 ^ n`. -/
private theorem sum_choose_third_pow_three_le (n : ℕ) :
    (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n ≤ 27 ^ n := by
  let t : ℕ := n / 3
  have ht : 3 * t ≤ n := Nat.mul_div_le n 3
  have h1 : (∑ j ∈ Finset.range (t + 1), n.choose j) * 2 ^ (n - t) ≤ 3 ^ n := by
    have hbinom : (1 + 2 : ℕ) ^ n =
        ∑ j ∈ Finset.range (n + 1), n.choose j * 1 ^ j * 2 ^ (n - j) := by
      rw [add_pow 1 2 n]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hsub : Finset.range (t + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    calc (∑ j ∈ Finset.range (t + 1), n.choose j) * 2 ^ (n - t)
        = ∑ j ∈ Finset.range (t + 1), n.choose j * 2 ^ (n - t) := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (t + 1), n.choose j * 2 ^ (n - j) :=
          Finset.sum_le_sum fun j hj => by
            have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
      _ ≤ ∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ (n - j) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 3 ^ n := by simpa using hbinom.symm
  have hpow3 : (∑ j ∈ Finset.range (t + 1), n.choose j) ^ 3 * (2 ^ (n - t)) ^ 3 ≤ (3 ^ n) ^ 3 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h1 3
  have hexp : 2 * n ≤ 3 * (n - t) := by omega
  have h4le : 4 ^ n ≤ (2 ^ (n - t)) ^ 3 := by
    calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
      _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
      _ ≤ 2 ^ (3 * (n - t)) := Nat.pow_le_pow_right two_pos hexp
      _ = (2 ^ (n - t)) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  have h27 : (3 ^ n) ^ 3 = 27 ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc (∑ j ∈ Finset.range (t + 1), n.choose j) ^ 3 * 4 ^ n
      ≤ (∑ j ∈ Finset.range (t + 1), n.choose j) ^ 3 * (2 ^ (n - t)) ^ 3 :=
        Nat.mul_le_mul_left _ h4le
    _ ≤ (3 ^ n) ^ 3 := hpow3
    _ = 27 ^ n := h27

/-- **Theorem**: for every `n ≥ 3`, there exists a `(n / 3)`-resilient function
`φ : (Fin n → Bool) → (Fin m → Bool)` with `25 * m ≥ 2 * n` (i.e., `m ≥ 0.08 * n`).
-/
theorem exists_resilient_linear_code {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℕ) (φ : (Fin n → Bool) → (Fin m → Bool)),
      2 * n ≤ 25 * m ∧ IsResilient (n / 3) φ := by
  let m : ℕ := (2 * n + 24) / 25
  have hm_ge : 2 * n ≤ 25 * m := by omega
  have hm_le : 25 * m ≤ 2 * n + 24 := Nat.mul_div_le (2 * n + 24) 25
  have hvg : (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) * 2 ^ (m - 1) < 2 ^ n := by
    have hconst : 27 ^ 25 < 4 ^ 25 * 2 ^ 69 := by norm_num
    have hconst_n : (27 ^ n) ^ 25 < (4 ^ 25 * 2 ^ 69) ^ n := by
      have h1 : (27 ^ n) ^ 25 = (27 ^ 25) ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      rw [h1]
      exact Nat.pow_lt_pow_left hconst (by omega)
    have hS := sum_choose_third_pow_three_le n
    have hS25 : ((∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n) ^ 25 ≤
        (27 ^ n) ^ 25 :=
      Nat.pow_le_pow_left hS 25
    have hlt : (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 75 * (4 ^ n) ^ 25 <
        (4 ^ n) ^ 25 * (2 ^ 69) ^ n := by
      calc (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 75 * (4 ^ n) ^ 25
          = ((∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n) ^ 25 := by
            rw [mul_pow, ← pow_mul (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) 3 25]
        _ ≤ (27 ^ n) ^ 25 := hS25
        _ < (4 ^ 25 * 2 ^ 69) ^ n := hconst_n
        _ = (4 ^ n) ^ 25 * (2 ^ 69) ^ n := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 25 n, pow_mul]
    have hS75 : (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 75 < 2 ^ (69 * n) := by
      have := Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm ((4 ^ n) ^ 25)] using hlt)
      simpa only [← pow_mul] using this
    have hexp : 69 * n + 75 * (m - 1) ≤ 75 * n := by omega
    have h75 : ((∑ j ∈ Finset.range (n / 3 + 1), n.choose j) * 2 ^ (m - 1)) ^ 75 <
        (2 ^ n) ^ 75 := by
      calc ((∑ j ∈ Finset.range (n / 3 + 1), n.choose j) * 2 ^ (m - 1)) ^ 75
          = (∑ j ∈ Finset.range (n / 3 + 1), n.choose j) ^ 75 * 2 ^ (75 * (m - 1)) := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm (m - 1) 75]
        _ < 2 ^ (69 * n) * 2 ^ (75 * (m - 1)) :=
            Nat.mul_lt_mul_of_pos_right hS75 (pow_pos two_pos _)
        _ = 2 ^ (69 * n + 75 * (m - 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (75 * n) := Nat.pow_le_pow_right two_pos hexp
        _ = (2 ^ n) ^ 75 := by rw [← pow_mul, Nat.mul_comm]
    exact lt_of_pow_lt_pow_left₀ 75 (Nat.zero_le _) h75
  obtain ⟨g, hg⟩ := exists_binary_linearCode_minWeight (Nat.succ_pos (n / 3)) hvg
  exact ⟨m, fun x j => boolEquivZMod2.symm (∑ i : Fin n, g j i * boolEquivZMod2 (x i)),
    hm_ge, isResilient_of_linearCode g hg⟩

/-- Corollary of linear-code resilient function: for any target bit-length `ℓ ≥ 1`, choosing
`C = (25 * ℓ + 1) / 2` yields a `(C / 3)`-resilient function
`φ : (Fin C → Bool) → (Fin ℓ → Bool)`. -/
theorem exists_resilient_for_bits {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (C : ℕ) (φ : (Fin C → Bool) → (Fin ℓ → Bool)),
      3 ≤ C ∧ 2 * C ≤ 25 * ℓ + 2 ∧ IsResilient (C / 3) φ := by
  let C : ℕ := (25 * ℓ + 1) / 2
  have hC3 : 3 ≤ C := by omega
  have hC_ub : 2 * C ≤ 25 * ℓ + 2 := by omega
  have hC_lb : 25 * ℓ ≤ 2 * C := by omega
  obtain ⟨m, φ, hm, hres⟩ := exists_resilient_linear_code hC3
  have hℓm : ℓ ≤ m := by omega
  exact ⟨C, fun x i => φ x ⟨i.val, lt_of_lt_of_le i.isLt hℓm⟩, hC3, hC_ub, hres.comp_restrict hℓm⟩

end ChorEtAl

end CslibFrontier.Foundations.BooleanAnalysis
