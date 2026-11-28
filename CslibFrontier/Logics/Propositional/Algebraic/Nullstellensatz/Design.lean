module

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz Designs and Disjoint-Variable Tensor Closure

A *Nullstellensatz `d`-design* for a polynomial system `F` over a commutative ring `R` is an
`R`-linear functional `lin : MvPolynomial V R →ₗ[R] R` with `lin 1 = 1` that annihilates every
product `q * f` (`f ∈ F`) of total degree strictly below `d`.

Existence of a `d`-design certifies that `F` has no Nullstellensatz refutation of degree strictly
less than `d`. Over any field `K`, a Zorn-lemma hyperplane extension yields the exact converse:
`F` lacks a degree-`d` Nullstellensatz refutation if and only if it admits a `(d + 1)`-design.
Moreover, tensoring designs on disjoint variable sets `V` and `W` gives a `d`-design for the
disjoint union of polynomial systems, showing that Nullstellensatz refutation degree is preserved
under disjoint conjunctions of CNF formulas.

## Main definitions

* `NSDesign`: Nullstellensatz `d`-design over a commutative ring.
* `NSDesign.tensor`: tensor product of two `d`-designs over disjoint variable sets.

## Main results

* `not_refutableInDegree_of_nsDesign`: soundness of `d`-designs.
* `not_refutableInDegree_iff_nonempty_nsDesign`: exact duality between Nullstellensatz degree
  lower bounds and designs over fields.
* `not_refutableInDegree_disjoint_append`: disjoint-variable meet property for CNF Nullstellensatz
  degree lower bounds.
-/

namespace CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz

open Cslib Cslib.Logic.PL

public section

/-- A Nullstellensatz `d`-design over `R` for a list of polynomial axioms `F`: an `R`-linear
functional `lin : MvPolynomial V R →ₗ[R] R` with `lin 1 = 1` that vanishes on every multiple
`q * f` (`f ∈ F`) with `q.totalDegree + f.totalDegree < d`. -/
public structure NSDesign {V R : Type*} [CommRing R]
    (F : List (MvPolynomial V R)) (d : ℕ) where
  /-- Underlying `R`-linear functional on polynomials. -/
  lin : MvPolynomial V R →ₗ[R] R
  /-- Normalization on the constant polynomial `1`. -/
  map_one : lin 1 = 1
  /-- Annihilation of all low-degree axiom multiples. -/
  map_mul_axiom : ∀ f ∈ F, ∀ q : MvPolynomial V R,
    q.totalDegree + f.totalDegree < d → lin (q * f) = 0

/-- Soundness of a `d`-design: existence of a `d`-design rules out any Nullstellensatz refutation
of degree strictly below `d`. -/
public theorem not_refutableInDegree_of_nsDesign {V R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial V R)} {d d' : ℕ}
    (φ : NSDesign F d) (hd : d' < d) :
    ¬ NS.RefutableInDegree F d' := by
  rintro ⟨P, hP, hdeg⟩
  have h1 : φ.lin 1 = 1 := φ.map_one
  have hproof : (∑ i : Fin F.length, F.get i * P i) = 1 := hP
  rw [← hproof, map_sum] at h1
  have hzero : (∑ i : Fin F.length, φ.lin (F.get i * P i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi]
    · have hle := NS.degree_le_iff.mp hdeg i hPi
      have hlt : (P i).totalDegree + (F.get i).totalDegree < d := by omega
      rw [mul_comm]
      exact φ.map_mul_axiom (F.get i) (List.get_mem F i) (P i) hlt
  rw [hzero] at h1
  exact zero_ne_one h1

/-- Completeness of `d`-designs over a field `K`: if `F` has no degree-`d` Nullstellensatz
refutation, then `F` admits a `(d + 1)`-design. -/
public theorem exists_nsDesign_of_not_refutableInDegree {V K : Type*} [Field K]
    {F : List (MvPolynomial V K)} {d : ℕ}
    (h : ¬ NS.RefutableInDegree F d) :
    Nonempty (NSDesign F (d + 1)) := by
  classical
  let S : Set (MvPolynomial V K) :=
    { p | ∃ f ∈ F, ∃ q : MvPolynomial V K, q.totalDegree + f.totalDegree ≤ d ∧ p = q * f }
  let W : Submodule K (MvPolynomial V K) := Submodule.span K S
  have h1_not_mem : (1 : MvPolynomial V K) ∉ W := by
    intro h1W
    rw [Submodule.mem_span_set] at h1W
    rcases h1W with ⟨c, hc, hsum⟩
    have hmem : ∀ p ∈ c.support,
        ∃ f ∈ F, ∃ q : MvPolynomial V K, q.totalDegree + f.totalDegree ≤ d ∧ p = q * f :=
      fun p hp => hc hp
    choose f hf q hdeg hp using fun p : c.support => hmem p.1 p.2
    have hsum' :
        (∑ p ∈ c.support.attach, f p * (c p.1 • q p)) = (1 : MvPolynomial V K) := by
      rw [← hsum]
      simp only [Finsupp.sum]
      rw [← Finset.sum_attach (s := c.support)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hp p, mul_comm (f p), smul_mul_assoc]
    have hns := NS.exists_isProof_of_sum (V := V) (R := K) (F := F)
      c.support.attach f (fun p => c p.1 • q p)
      (fun p _ => hf p)
      (d := d)
      (fun p _ _ => by
        have hq : (c p.1 • q p).totalDegree ≤ (q p).totalDegree :=
          MvPolynomial.totalDegree_smul_le (c p.1) (q p)
        have hdp := hdeg p
        omega)
    rcases hns with ⟨P, hP, hPdeg⟩
    rw [hsum'] at hP
    exact h ⟨P, hP, hPdeg⟩
  let fam : Set (Submodule K (MvPolynomial V K)) := { N | W ≤ N ∧ (1 : MvPolynomial V K) ∉ N }
  obtain ⟨M₀, _, hM₀max⟩ :=
    zorn_le_nonempty₀ fam (fun c hc hchain N₀ hN₀ => by
      refine ⟨sSup c, ⟨?_, ?_⟩, fun N hN => le_sSup hN⟩
      · exact le_trans (hc hN₀).1 (le_sSup hN₀)
      · intro h1mem
        have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
        rcases (Submodule.mem_sSup_of_directed ⟨N₀, hN₀⟩ hdir).mp h1mem with ⟨N, hNc, h1N⟩
        exact (hc hNc).2 h1N) W ⟨le_rfl, h1_not_mem⟩
  have hWM₀ : W ≤ M₀ := hM₀max.prop.1
  have h1M₀ : (1 : MvPolynomial V K) ∉ M₀ := hM₀max.prop.2
  have hmax : ∀ N ∈ fam, M₀ ≤ N → N = M₀ := fun N hN hle =>
    le_antisymm (hM₀max.le_of_ge hN hle) hle
  have hexists : ∀ p : MvPolynomial V K, ∃ r : K, p - r • (1 : MvPolynomial V K) ∈ M₀ := by
    intro p
    by_cases hp : p ∈ M₀
    · exact ⟨0, by simpa using hp⟩
    · let N : Submodule K (MvPolynomial V K) := M₀ ⊔ Submodule.span K {p}
      have h1N : (1 : MvPolynomial V K) ∈ N := by
        by_contra h1not
        have hNeq : N = M₀ := hmax N ⟨le_trans hWM₀ le_sup_left, h1not⟩ le_sup_left
        have hpN : p ∈ N := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))
        rw [hNeq] at hpN
        exact hp hpN
      rcases Submodule.mem_sup.mp h1N with ⟨m, hm, s, hs, hms⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := by
        intro hc
        subst hc
        simp only [zero_smul, add_zero] at hms
        rw [← hms] at h1M₀
        exact h1M₀ hm
      refine ⟨c⁻¹, ?_⟩
      have heq : p - c⁻¹ • (1 : MvPolynomial V K) = (-c⁻¹) • m := by
        have h1 : c • p = (1 : MvPolynomial V K) - m := eq_sub_of_add_eq' hms
        calc p - c⁻¹ • (1 : MvPolynomial V K)
            = c⁻¹ • (c • p) - c⁻¹ • (1 : MvPolynomial V K) := by rw [inv_smul_smul₀ hc0]
          _ = c⁻¹ • ((1 : MvPolynomial V K) - m) - c⁻¹ • (1 : MvPolynomial V K) := by rw [h1]
          _ = (-c⁻¹) • m := by
              rw [smul_sub, neg_smul]
              abel
      rw [heq]
      exact M₀.smul_mem (-c⁻¹) hm
  have huniq : ∀ {p : MvPolynomial V K} {r₁ r₂ : K},
      p - r₁ • (1 : MvPolynomial V K) ∈ M₀ → p - r₂ • (1 : MvPolynomial V K) ∈ M₀ → r₁ = r₂ := by
    intro p r₁ r₂ h1 h2
    by_contra hne
    have hdiff : (r₂ - r₁) • (1 : MvPolynomial V K) ∈ M₀ := by
      have heq : (r₂ - r₁) • (1 : MvPolynomial V K) =
          (p - r₁ • (1 : MvPolynomial V K)) - (p - r₂ • (1 : MvPolynomial V K)) := by
        rw [sub_smul]; abel
      rw [heq]
      exact M₀.sub_mem h1 h2
    have hsub0 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1in : (1 : MvPolynomial V K) ∈ M₀ := by
      have := M₀.smul_mem (r₂ - r₁)⁻¹ hdiff
      rwa [inv_smul_smul₀ hsub0] at this
    exact h1M₀ h1in
  let lin : MvPolynomial V K →ₗ[K] K :=
    { toFun := fun p => Classical.choose (hexists p)
      map_add' := fun p q => by
        have hp := Classical.choose_spec (hexists p)
        have hq := Classical.choose_spec (hexists q)
        have hpq := Classical.choose_spec (hexists (p + q))
        have hsum : (p + q) - (Classical.choose (hexists p) + Classical.choose (hexists q)) •
            (1 : MvPolynomial V K) ∈ M₀ := by
          have heq : (p + q) - (Classical.choose (hexists p) + Classical.choose (hexists q)) •
              (1 : MvPolynomial V K) =
              (p - Classical.choose (hexists p) • (1 : MvPolynomial V K)) +
              (q - Classical.choose (hexists q) • (1 : MvPolynomial V K)) := by
            rw [add_smul]; abel
          rw [heq]
          exact M₀.add_mem hp hq
        exact huniq hpq hsum
      map_smul' := fun a p => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hp := Classical.choose_spec (hexists p)
        have hap := Classical.choose_spec (hexists (a • p))
        have hsm : a • p - (a * Classical.choose (hexists p)) • (1 : MvPolynomial V K) ∈ M₀ := by
          have heq : a • p - (a * Classical.choose (hexists p)) • (1 : MvPolynomial V K) =
              a • (p - Classical.choose (hexists p) • (1 : MvPolynomial V K)) := by
            rw [smul_sub, mul_smul]
          rw [heq]
          exact M₀.smul_mem a hp
        exact huniq hap hsm }
  refine ⟨⟨lin, ?_, ?_⟩⟩
  · have h1spec := Classical.choose_spec (hexists (1 : MvPolynomial V K))
    have h1mem : (1 : MvPolynomial V K) - (1 : K) • (1 : MvPolynomial V K) ∈ M₀ := by
      simp [M₀.zero_mem]
    exact huniq h1spec h1mem
  · intro f hf q hlt
    have hmem : q * f ∈ M₀ := hWM₀ (Submodule.subset_span ⟨f, hf, q, by omega, rfl⟩)
    have hspec := Classical.choose_spec (hexists (q * f))
    have h0mem : q * f - (0 : K) • (1 : MvPolynomial V K) ∈ M₀ := by simpa using hmem
    exact huniq hspec h0mem

/-- Construct an `R`-linear functional on `MvPolynomial V R` from its values on monomials. -/
public noncomputable def mvPolyLinearMap {V R : Type*} [CommRing R]
    (basisVal : (V →₀ ℕ) → R) : MvPolynomial V R →ₗ[R] R where
  toFun p := ∑ m ∈ p.support, p.coeff m * basisVal m
  map_add' p q := by
    classical
    have hsub1 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have hsub2 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub3 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hz : ∀ (r : MvPolynomial V R) (m : V →₀ ℕ), m ∉ r.support → r.coeff m * basisVal m = 0 :=
      fun r m hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [Finset.sum_subset hsub1 (fun m _ hm => hz (p + q) m hm),
      Finset.sum_subset hsub2 (fun m _ hm => hz p m hm),
      Finset.sum_subset hsub3 (fun m _ hm => hz q m hm),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' r p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsub : (r • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

public theorem mvPolyLinearMap_monomial {V R : Type*} [CommRing R]
    (basisVal : (V →₀ ℕ) → R) (m : V →₀ ℕ) (c : R) :
    mvPolyLinearMap basisVal (MvPolynomial.monomial m c) = c * basisVal m := by
  classical
  change (∑ k ∈ (MvPolynomial.monomial m c).support,
    (MvPolynomial.monomial m c).coeff k * basisVal k) = c * basisVal m
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => (hc h).elim),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

/-- Characterization of Nullstellensatz refutation degree via `d`-designs over any field `K`. -/
public theorem not_refutableInDegree_iff_nonempty_nsDesign {V K : Type*} [Field K]
    {F : List (MvPolynomial V K)} {d : ℕ} :
    ¬ NS.RefutableInDegree F d ↔ Nonempty (NSDesign F (d + 1)) :=
  ⟨exists_nsDesign_of_not_refutableInDegree,
    fun ⟨φ⟩ => not_refutableInDegree_of_nsDesign φ (Nat.lt_succ_self d)⟩

private noncomputable def splitLeft {V W : Type*} (m : (V ⊕ W) →₀ ℕ) : V →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def splitRight {V W : Type*} (m : (V ⊕ W) →₀ ℕ) : W →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

private theorem splitLeft_add {V W : Type*} (m₁ m₂ : (V ⊕ W) →₀ ℕ) :
    splitLeft (m₁ + m₂) = splitLeft m₁ + splitLeft m₂ := by
  ext v; simp [splitLeft]

private theorem splitRight_add {V W : Type*} (m₁ m₂ : (V ⊕ W) →₀ ℕ) :
    splitRight (m₁ + m₂) = splitRight m₁ + splitRight m₂ := by
  ext w; simp [splitRight]

private theorem splitLeft_mapDomain_inl {V W : Type*} (m : V →₀ ℕ) :
    splitLeft (m.mapDomain Sum.inl : (V ⊕ W) →₀ ℕ) = m := by
  ext v
  simp [splitLeft, Finsupp.comapDomain_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

private theorem splitRight_mapDomain_inl {V W : Type*} (m : V →₀ ℕ) :
    splitRight (m.mapDomain Sum.inl : (V ⊕ W) →₀ ℕ) = 0 := by
  ext w
  simp only [splitRight, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨v, h⟩; cases h

private theorem splitLeft_mapDomain_inr {V W : Type*} (m : W →₀ ℕ) :
    splitLeft (m.mapDomain Sum.inr : (V ⊕ W) →₀ ℕ) = 0 := by
  ext v
  simp only [splitLeft, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨w, h⟩; cases h

private theorem splitRight_mapDomain_inr {V W : Type*} (m : W →₀ ℕ) :
    splitRight (m.mapDomain Sum.inr : (V ⊕ W) →₀ ℕ) = m := by
  ext w
  simp [splitRight, Finsupp.comapDomain_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

private theorem sum_splitLeft_le {V W : Type*} (m : (V ⊕ W) →₀ ℕ) :
    (splitLeft m).sum (fun _ k => k) ≤ m.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum]
  have h1 : ∑ v ∈ (splitLeft m).support, splitLeft m v =
      ∑ x ∈ (splitLeft m).support.image Sum.inl, m x := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)]
    refine Finset.sum_congr rfl fun v _ => rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  exact (Finsupp.mem_support_iff (a := Sum.inl v)).mpr ((Finsupp.mem_support_iff (a := v)).mp hv)

private theorem sum_splitRight_le {V W : Type*} (m : (V ⊕ W) →₀ ℕ) :
    (splitRight m).sum (fun _ k => k) ≤ m.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum]
  have h1 : ∑ w ∈ (splitRight m).support, splitRight m w =
      ∑ x ∈ (splitRight m).support.image Sum.inr, m x := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun w _ => rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
  exact (Finsupp.mem_support_iff (a := Sum.inr w)).mpr ((Finsupp.mem_support_iff (a := w)).mp hw)

/-- Tensor product of two `d`-designs on disjoint variable sets `V` and `W`. -/
public noncomputable def NSDesign.tensor {V W R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {G : List (MvPolynomial W R)} {d : ℕ}
    (φ : NSDesign F d) (ψ : NSDesign G d) :
    NSDesign (F.map (MvPolynomial.rename Sum.inl) ++ G.map (MvPolynomial.rename Sum.inr)) d := by
  classical
  let basisVal : ((V ⊕ W) →₀ ℕ) → R := fun m =>
    φ.lin (MvPolynomial.monomial (splitLeft m) 1) *
    ψ.lin (MvPolynomial.monomial (splitRight m) 1)
  let Φ : MvPolynomial (V ⊕ W) R →ₗ[R] R := mvPolyLinearMap basisVal
  have hΦ_mon : ∀ (m : (V ⊕ W) →₀ ℕ) (c : R), Φ (MvPolynomial.monomial m c) = c * basisVal m :=
    mvPolyLinearMap_monomial basisVal
  have hΦ_mul_inl : ∀ (m : (V ⊕ W) →₀ ℕ) (a : MvPolynomial V R),
      Φ (MvPolynomial.monomial m 1 * MvPolynomial.rename Sum.inl a) =
        φ.lin (MvPolynomial.monomial (splitLeft m) 1 * a) *
        ψ.lin (MvPolynomial.monomial (splitRight m) 1) := by
    intro m a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hΦ_mon]
      dsimp only [basisVal]
      rw [splitLeft_add, splitRight_add, splitLeft_mapDomain_inl,
        splitRight_mapDomain_inl, add_zero]
      have hsc : MvPolynomial.monomial (splitLeft m + n) c =
          c • MvPolynomial.monomial (splitLeft m + n) 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, map_smul, smul_eq_mul]
      ring
    | add p q ihp ihq =>
      rw [map_add, mul_add, mul_add, map_add, map_add, add_mul, ihp, ihq]
  have hΦ_mul_inr : ∀ (m : (V ⊕ W) →₀ ℕ) (b : MvPolynomial W R),
      Φ (MvPolynomial.monomial m 1 * MvPolynomial.rename Sum.inr b) =
        φ.lin (MvPolynomial.monomial (splitLeft m) 1) *
        ψ.lin (MvPolynomial.monomial (splitRight m) 1 * b) := by
    intro m b
    induction b using MvPolynomial.induction_on' with
    | monomial n c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hΦ_mon]
      dsimp only [basisVal]
      rw [splitLeft_add, splitRight_add, splitLeft_mapDomain_inr,
        splitRight_mapDomain_inr, add_zero]
      have hsc : MvPolynomial.monomial (splitRight m + n) c =
          c • MvPolynomial.monomial (splitRight m + n) 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, map_smul, smul_eq_mul]
      ring
    | add p q ihp ihq =>
      rw [map_add, mul_add, mul_add, map_add, map_add, mul_add, ihp, ihq]
  refine ⟨Φ, ?_, ?_⟩
  · have h1 : (1 : MvPolynomial (V ⊕ W) R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, hΦ_mon]
    have h0L : splitLeft (0 : (V ⊕ W) →₀ ℕ) = 0 := by ext v; simp [splitLeft]
    have h0R : splitRight (0 : (V ⊕ W) →₀ ℕ) = 0 := by ext w; simp [splitRight]
    dsimp only [basisVal]
    rw [h0L, h0R, one_mul]
    change φ.lin 1 * ψ.lin 1 = 1
    rw [φ.map_one, ψ.map_one, mul_one]
  · intro f hf q hdeg
    rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmsum : m.sum (fun _ k => k) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
    have hsc : MvPolynomial.monomial m (q.coeff m) * f =
        q.coeff m • (MvPolynomial.monomial m 1 * f) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, map_smul]
    suffices h0 : Φ (MvPolynomial.monomial m 1 * f) = 0 by simp [h0]
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · rw [List.mem_map] at hf
      rcases hf with ⟨a, haF, rfl⟩
      rw [hΦ_mul_inl]
      have hdegA : a.totalDegree = (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a).totalDegree := by
        have hle1 := MvPolynomial.totalDegree_rename_le (R := R) (Sum.inl : V → V ⊕ W) a
        have hle2 : a.totalDegree ≤ (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a).totalDegree := by
          by_cases hV : Nonempty V
          · have hle' := MvPolynomial.totalDegree_rename_le
              (Sum.elim (id : V → V) (fun _ : W => Classical.choice hV))
              (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a)
            rw [MvPolynomial.rename_rename] at hle'
            have hcomp : Sum.elim (id : V → V) (fun _ : W => Classical.choice hV) ∘ Sum.inl = id :=
              rfl
            rw [hcomp, MvPolynomial.rename_id] at hle'
            exact hle'
          · have ha0 : a.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Finset.sup_eq_zero.mpr fun s _ => ?_
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun v _ => (hV ⟨v⟩).elim
            omega
        omega
      have hmonDeg : (MvPolynomial.monomial (splitLeft m) (1 : R)).totalDegree ≤
          (splitLeft m).sum (fun _ k => k) := MvPolynomial.totalDegree_monomial_le (splitLeft m) 1
      have hlt :
          (MvPolynomial.monomial (splitLeft m) (1 : R)).totalDegree + a.totalDegree < d := by
        have := sum_splitLeft_le m
        omega
      rw [φ.map_mul_axiom a haF _ hlt, zero_mul]
    · rw [List.mem_map] at hf
      rcases hf with ⟨b, hbG, rfl⟩
      rw [hΦ_mul_inr]
      have hdegB : b.totalDegree = (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b).totalDegree := by
        have hle1 := MvPolynomial.totalDegree_rename_le (R := R) (Sum.inr : W → V ⊕ W) b
        have hle2 : b.totalDegree ≤ (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b).totalDegree := by
          by_cases hW : Nonempty W
          · have hle' := MvPolynomial.totalDegree_rename_le
              (Sum.elim (fun _ : V => Classical.choice hW) (id : W → W))
              (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b)
            rw [MvPolynomial.rename_rename] at hle'
            have hcomp : Sum.elim (fun _ : V => Classical.choice hW) (id : W → W) ∘ Sum.inr = id :=
              rfl
            rw [hcomp, MvPolynomial.rename_id] at hle'
            exact hle'
          · have hb0 : b.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Finset.sup_eq_zero.mpr fun s _ => ?_
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun w _ => (hW ⟨w⟩).elim
            omega
        omega
      have hmonDeg : (MvPolynomial.monomial (splitRight m) (1 : R)).totalDegree ≤
          (splitRight m).sum (fun _ k => k) := MvPolynomial.totalDegree_monomial_le (splitRight m) 1
      have hlt :
          (MvPolynomial.monomial (splitRight m) (1 : R)).totalDegree + b.totalDegree < d := by
        have := sum_splitRight_le m
        omega
      rw [ψ.map_mul_axiom b hbG _ hlt, mul_zero]

private theorem toBoolPoly_relabel {V W R : Type*} [CommRing R] (f : V → W) (c : Clause V) :
    (c.relabel f).toBoolPoly R = MvPolynomial.rename f (c.toBoolPoly R) := by
  induction c with
  | nil => simp [Clause.relabel, Clause.toBoolPoly_nil]
  | cons l cs ih =>
    simp only [Clause.relabel, List.map_cons, Clause.toBoolPoly_cons, map_mul, map_sub, map_one]
    rw [← Clause.relabel, ih]
    congr 2
    cases l with
    | mk v b =>
      cases b <;> simp [Literal.truthPoly, MvPolynomial.rename_X]

private theorem toBoolPolys_relabel {V W R : Type*} [CommRing R] (f : V → W) (φ : CNF V) :
    (φ.relabel f).toBoolPolys R = (φ.toBoolPolys R).map (MvPolynomial.rename f) := by
  simp [CNF.relabel, CNF.toBoolPolys, List.map_map, Function.comp_def, toBoolPoly_relabel]

/-- Disjoint-variable meet property: if CNF formulas `F` over `V` and `G` over `W` each have no
degree-`d` Nullstellensatz refutation over a field `K`, then their disjoint union over `V ⊕ W`
also has no degree-`d` Nullstellensatz refutation over `K`. -/
public theorem not_refutableInDegree_disjoint_append {V W K : Type*} [Field K]
    [Fintype V] [Fintype W] {F : CNF V} {G : CNF W} {d : ℕ}
    (hF : ¬ NS.RefutableInDegree (F.toBoolPolys K ++ Algebraic.boolAxioms V K) d)
    (hG : ¬ NS.RefutableInDegree (G.toBoolPolys K ++ Algebraic.boolAxioms W K) d) :
    ¬ NS.RefutableInDegree
        ((F.relabel Sum.inl ++ G.relabel Sum.inr).toBoolPolys K ++
          Algebraic.boolAxioms (V ⊕ W) K) d := by
  obtain ⟨φ⟩ := exists_nsDesign_of_not_refutableInDegree hF
  obtain ⟨ψ⟩ := exists_nsDesign_of_not_refutableInDegree hG
  have hT := φ.tensor ψ
  have hsub :
      ((F.relabel Sum.inl ++ G.relabel Sum.inr).toBoolPolys K ++
        Algebraic.boolAxioms (V ⊕ W) K) ⊆
      ((F.toBoolPolys K ++ Algebraic.boolAxioms V K).map (MvPolynomial.rename Sum.inl) ++
        (G.toBoolPolys K ++ Algebraic.boolAxioms W K).map (MvPolynomial.rename Sum.inr)) := by
    intro p hp
    simp only [List.mem_append, CNF.toBoolPolys, List.map_append] at hp ⊢
    rcases hp with (hp | hp) | hp
    · rw [← CNF.toBoolPolys, toBoolPolys_relabel] at hp
      exact Or.inl (Or.inl hp)
    · rw [← CNF.toBoolPolys, toBoolPolys_relabel] at hp
      exact Or.inr (Or.inl hp)
    · rw [Algebraic.mem_boolAxioms] at hp
      rcases hp with ⟨x, rfl⟩
      cases x with
      | inl v =>
        refine Or.inl (Or.inr (List.mem_map.mpr ⟨Algebraic.boolAxiom v,
          Algebraic.boolAxiom_mem_boolAxioms v, ?_⟩))
        simp [Algebraic.boolAxiom, MvPolynomial.rename_X]
      | inr w =>
        refine Or.inr (Or.inr (List.mem_map.mpr ⟨Algebraic.boolAxiom w,
          Algebraic.boolAxiom_mem_boolAxioms w, ?_⟩))
        simp [Algebraic.boolAxiom, MvPolynomial.rename_X]
  intro href
  exact not_refutableInDegree_of_nsDesign hT (Nat.lt_succ_self d) (href.mono hsub le_rfl)

end

end CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz
