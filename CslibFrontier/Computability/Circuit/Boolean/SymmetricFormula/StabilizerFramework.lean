module

public import CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Subgroup-Stabilizer Lower-Bound Framework for Symmetric `TC` Formulas

Group-theoretic lower-bound framework for symmetric unbounded fan-in threshold (`TC`) formulas
invariant under an action `ρ : Q →* Equiv.Perm ι` of a finite group `Q` on input variables `ι`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.IsDomainInv`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.funcStab`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.formulaStab`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.coordStab`:
  domain invariance, semantic function stabilizers, syntactic formula stabilizers, and coordinate
  point stabilizers.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.BSubgroups`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.NSubgroups`:
  families of Boolean- and `ℕ`-valued function stabilizers on an invariant domain `Ω`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.conjCore`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.GoodDecomp`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.beta`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.betaLimit`:
  conjugate cores, orbit-stabilizer decompositions, and the inductive complexity measures `beta`
  and `betaLimit`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.LowerBoundWitness`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.FlooredLowerBoundWitness`:
  axiomatized subgroup complexity witnesses (`μ`) supporting depth-`d` and unrestricted-depth
  lower bounds.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.tcFormula_size_ge_beta`:
  every depth-`d` `TC` formula `φ` satisfies
  `beta ρ Ω hΩ d (formulaStab ρ φ) (funcStab ρ Ω hΩ φ.eval) ≤ φ.size`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.am_gm_step_bound`:
  weighted AM-GM inequality driving the depth-`d` inductive lower bound.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.beta_ge_of_witness_depth`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.beta_ge_log2_of_floored_witness`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.betaLimit_ge_of_witness`:
  depth-`d` (`c ^ (d * (μ^{1/d} - 1))`) and unrestricted-depth (`c ^ (log_2 μ)`) lower bounds
  from any subgroup complexity witness.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.tcFormula_size_ge_of_beta_bound`:
  bridge from `beta` lower bounds directly to symmetric `TC` formula size lower bounds.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

section Stabilizers

variable {ι Q : Type*} [Group Q]

/-- A domain `Ω ⊆ (ι → Bool)` is `Q`-invariant under `ρ : Q →* Equiv.Perm ι` if `permActInput`
of every `ρ q` maps `Ω` into `Ω`. -/
def IsDomainInv (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool)) : Prop :=
  ∀ q : Q, ∀ x ∈ Ω, permActInput (ρ q) x ∈ Ω

theorem isDomainInv_iff {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)} :
    IsDomainInv ρ Ω ↔ ∀ q : Q, ∀ x ∈ Ω, permActInput (ρ q) x ∈ Ω :=
  Iff.rfl

/-- The stabilizer in `Q` of any function `f : (ι → Bool) → α` restricted to a `Q`-invariant
domain `Ω`: `q ∈ funcStab ρ Ω hΩ f ↔ ∀ x ∈ Ω, f (permActInput (ρ q)⁻¹ x) = f x`. -/
def funcStab {α : Type*} (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (f : (ι → Bool) → α) : Subgroup Q where
  carrier := { q : Q | ∀ x ∈ Ω, f (permActInput (ρ q)⁻¹ x) = f x }
  one_mem' x _ := by simp
  mul_mem' {a b} ha hb x hx := by
    have hmul : permActInput (ρ (a * b))⁻¹ x =
        permActInput (ρ b)⁻¹ (permActInput (ρ a)⁻¹ x) := by
      rw [map_mul, mul_inv_rev, permActInput_mul]
    rw [hmul]
    have hax : permActInput (ρ a)⁻¹ x ∈ Ω := by
      rw [← map_inv]
      exact hΩ a⁻¹ x hx
    rw [hb _ hax, ha x hx]
  inv_mem' {a} ha x hx := by
    have hax : permActInput (ρ a) x ∈ Ω := hΩ a x hx
    have h1 := ha (permActInput (ρ a) x) hax
    have hcancel : permActInput (ρ a)⁻¹ (permActInput (ρ a) x) = x := by
      rw [← permActInput_mul, inv_mul_cancel, permActInput_one]
    rw [hcancel] at h1
    simpa [map_inv] using h1.symm

@[simp]
theorem mem_funcStab {α : Type*} {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {f : (ι → Bool) → α} {q : Q} :
    q ∈ funcStab ρ Ω hΩ f ↔ ∀ x ∈ Ω, f (permActInput (ρ q)⁻¹ x) = f x :=
  Iff.rfl

/-- The syntactic stabilizer in `Q` of a `TC` formula `φ : TCFormula ι d`. -/
def formulaStab (ρ : Q →* Equiv.Perm ι) {d : ℕ} (φ : TCFormula ι d) : Subgroup Q where
  carrier := { q : Q | ρ q • φ = φ }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ρ (a * b) • φ = φ
    rw [map_mul, mul_smul, hb, ha]
  inv_mem' {a} ha := by
    change ρ a⁻¹ • φ = φ
    calc
      ρ a⁻¹ • φ = ρ a⁻¹ • (ρ a • φ) := by rw [ha]
      _ = (ρ a⁻¹ * ρ a) • φ := by rw [mul_smul]
      _ = φ := by rw [map_inv, inv_mul_cancel, one_smul]

@[simp]
theorem mem_formulaStab {ρ : Q →* Equiv.Perm ι} {d : ℕ} {φ : TCFormula ι d} {q : Q} :
    q ∈ formulaStab ρ φ ↔ ρ q • φ = φ :=
  Iff.rfl

/-- The coordinate point-stabilizer `{ q : Q | ρ q i = i }` of variable index `i : ι`. -/
def coordStab (ρ : Q →* Equiv.Perm ι) (i : ι) : Subgroup Q where
  carrier := { q : Q | ρ q i = i }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ρ (a * b) i = i
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change ρ a⁻¹ i = i
    rw [map_inv]
    calc
      (ρ a)⁻¹ i = (ρ a)⁻¹ (ρ a i) := by rw [ha]
      _ = i := by simp [Equiv.Perm.inv_def]

@[simp]
theorem mem_coordStab {ρ : Q →* Equiv.Perm ι} {i : ι} {q : Q} :
    q ∈ coordStab ρ i ↔ ρ q i = i :=
  Iff.rfl

theorem formulaStab_le_funcStab (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {d : ℕ} (φ : TCFormula ι d) :
    formulaStab ρ φ ≤ funcStab ρ Ω hΩ φ.eval := by
  intro q hq x _
  dsimp only
  rw [← eval_smul_eq_eval_permActInput_inv, hq]

theorem formulaStab_ofLeaf_const (ρ : Q →* Equiv.Perm ι) {d : ℕ} (b : Bool) :
    formulaStab ρ (TCFormula.ofLeaf (d := d) (.const b)) = ⊤ := by
  ext q
  simp [TCFormula.smul_ofLeaf]

theorem formulaStab_ofLeaf_lit (ρ : Q →* Equiv.Perm ι) {d : ℕ} (i : ι) (p : Bool) :
    formulaStab ρ (TCFormula.ofLeaf (d := d) (.lit i p)) = coordStab ρ i := by
  ext q
  simp only [mem_formulaStab, mem_coordStab, TCFormula.smul_ofLeaf, FormulaLeaf.smul_lit]
  constructor
  · intro h
    have hlit := TCFormula.ofLeaf_inj h
    exact (FormulaLeaf.lit.inj hlit).1
  · intro h
    rw [h]

theorem funcStab_ofLeaf_const (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {d : ℕ} (b : Bool) :
    funcStab ρ Ω hΩ (TCFormula.ofLeaf (d := d) (.const b)).eval = ⊤ := by
  ext q
  simp

/-- The family of stabilizers of Boolean functions on `Ω`. -/
def BSubgroups (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) : Set (Subgroup Q) :=
  { K | ∃ f : (ι → Bool) → Bool, K = funcStab ρ Ω hΩ f }

theorem mem_BSubgroups {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {K : Subgroup Q} :
    K ∈ BSubgroups ρ Ω hΩ ↔ ∃ f : (ι → Bool) → Bool, K = funcStab ρ Ω hΩ f :=
  Iff.rfl

/-- The family of stabilizers of `ℕ`-valued functions on `Ω`. -/
def NSubgroups (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) : Set (Subgroup Q) :=
  { L | ∃ f : (ι → Bool) → ℕ, L = funcStab ρ Ω hΩ f }

theorem mem_NSubgroups {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {L : Subgroup Q} :
    L ∈ NSubgroups ρ Ω hΩ ↔ ∃ f : (ι → Bool) → ℕ, L = funcStab ρ Ω hΩ f :=
  Iff.rfl

theorem BSubgroups_subset_NSubgroups (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) :
    BSubgroups ρ Ω hΩ ⊆ NSubgroups ρ Ω hΩ := by
  rintro K ⟨f, rfl⟩
  refine ⟨fun x ↦ if f x then 1 else 0, ?_⟩
  ext q
  simp only [mem_funcStab]
  constructor
  · intro h x hx
    rw [h x hx]
  · intro h x hx
    have hx' := h x hx
    cases h1 : f (permActInput (ρ q)⁻¹ x) <;> cases h2 : f x <;> simp [h1, h2] at hx' ⊢

theorem top_mem_BSubgroups (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) :
    ⊤ ∈ BSubgroups ρ Ω hΩ :=
  ⟨fun _ ↦ false, by ext q; simp⟩

theorem funcStab_mem_BSubgroups (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (f : (ι → Bool) → Bool) :
    funcStab ρ Ω hΩ f ∈ BSubgroups ρ Ω hΩ :=
  ⟨f, rfl⟩

/-- The conjugate core `⋂_{h ∈ H} h⁻¹ U h` of a subgroup `U` with respect to `H` inside `Q`. -/
def conjCore (H U : Subgroup Q) : Subgroup Q where
  carrier := { q : Q | ∀ h ∈ H, h⁻¹ * q * h ∈ U }
  one_mem' h _ := by simp [U.one_mem]
  mul_mem' {a b} ha hb h hh := by
    have heq : h⁻¹ * (a * b) * h = (h⁻¹ * a * h) * (h⁻¹ * b * h) := by
      simp [mul_assoc]
    rw [heq]
    exact U.mul_mem (ha h hh) (hb h hh)
  inv_mem' {a} ha h hh := by
    have heq : h⁻¹ * a⁻¹ * h = (h⁻¹ * a * h)⁻¹ := by
      simp [mul_assoc]
    rw [heq]
    exact U.inv_mem (ha h hh)

@[simp]
theorem mem_conjCore {H U : Subgroup Q} {q : Q} :
    q ∈ conjCore H U ↔ ∀ h ∈ H, h⁻¹ * q * h ∈ U :=
  Iff.rfl

theorem conjCore_le_self (H U : Subgroup Q) : conjCore H U ≤ U := by
  intro q hq
  simpa using hq 1 H.one_mem

theorem conjCore_self (H : Subgroup Q) : conjCore H H = H := by
  apply le_antisymm (conjCore_le_self H H)
  intro q hq h hh
  exact H.mul_mem (H.mul_mem (H.inv_mem hh) hq) hh

theorem conjCore_eq_symm (H U : Subgroup Q) :
    conjCore H U = { q : Q | ∀ h ∈ H, h * q * h⁻¹ ∈ U } := by
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    simpa using h x⁻¹ (H.inv_mem hx)
  · intro h x hx
    simpa using h x⁻¹ (H.inv_mem hx)

/-- An `(H, K)`-good orbit-stabilizer decomposition tuple `(r, H_i, U_i, L_i, V_i)`. -/
structure GoodDecomp (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (H K : Subgroup Q) where
  /-- Number of orbit components `r`. -/
  r : ℕ
  /-- Orbit-level syntactic stabilizers `H_i ≤ Q`. -/
  H_sub : Fin r → Subgroup Q
  /-- Representative syntactic stabilizers `U_i ≤ Q`. -/
  U_sub : Fin r → Subgroup Q
  /-- Orbit-level Hamming-weight stabilizers `L_i ∈ NSubgroups`. -/
  L_sub : Fin r → Subgroup Q
  /-- Representative semantic stabilizers `V_i ∈ BSubgroups`. -/
  V_sub : Fin r → Subgroup Q
  /-- Each `L_i` lies in `NSubgroups`. -/
  L_mem : ∀ i, L_sub i ∈ NSubgroups ρ Ω hΩ
  /-- Each `V_i` lies in `BSubgroups`. -/
  V_mem : ∀ i, V_sub i ∈ BSubgroups ρ Ω hΩ
  /-- Inclusion `U_i ≤ V_i` for every `i`. -/
  U_le_V : ∀ i, U_sub i ≤ V_sub i
  /-- Inclusion `H_i ≤ L_i` for every `i`. -/
  H_le_L : ∀ i, H_sub i ≤ L_sub i
  /-- Intersection condition `⋂_i H_i = H`. -/
  iInf_H : (⨅ i, H_sub i) = H
  /-- Semantic intersection condition `⋂_i L_i ≤ K`. -/
  iInf_L_le : (⨅ i, L_sub i) ≤ K
  /-- Syntactic conjugate-core condition `conjCore (H_i) (U_i) ≤ H_i`. -/
  conjCore_U_le : ∀ i, conjCore (H_sub i) (U_sub i) ≤ H_sub i
  /-- Semantic conjugate-core condition `conjCore (H_i) (V_i) ≤ L_i`. -/
  conjCore_V_le : ∀ i, conjCore (H_sub i) (V_sub i) ≤ L_sub i

/-- The trivial 1-part `(H, K)`-good decomposition `(1, H, H, K, K)` when `H ≤ K` and
`K ∈ BSubgroups`. -/
def GoodDecomp.trivial (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {H K : Subgroup Q} (hHK : H ≤ K)
    (hK : K ∈ BSubgroups ρ Ω hΩ) : GoodDecomp ρ Ω hΩ H K where
  r := 1
  H_sub _ := H
  U_sub _ := H
  L_sub _ := K
  V_sub _ := K
  L_mem _ := BSubgroups_subset_NSubgroups ρ Ω hΩ hK
  V_mem _ := hK
  U_le_V _ := hHK
  H_le_L _ := hHK
  iInf_H := by simp
  iInf_L_le := by simp
  conjCore_U_le _ := conjCore_le_self H H
  conjCore_V_le _ := conjCore_le_self H K

/-- Inductive group-theoretic lower-bound measure `beta ρ Ω hΩ d H K : ℕ∞`. -/
noncomputable def beta (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) : ℕ → Subgroup Q → Subgroup Q → ℕ∞
  | 0, H, _ => by
      classical
      exact if H = ⊤ then 0 else if ∃ i : ι, H = coordStab ρ i then 1 else ⊤
  | d + 1, H, K =>
      ⨅ g : GoodDecomp ρ Ω hΩ H K,
        (Finset.univ : Finset (Fin g.r)).sup fun i ↦
          ((g.U_sub i).relIndex (g.H_sub i) : ℕ∞) * beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i)

/-- The unrestricted-depth limit `betaLimit ρ Ω hΩ H K = ⨅ d, beta ρ Ω hΩ d H K`. -/
noncomputable def betaLimit (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (H K : Subgroup Q) : ℕ∞ :=
  ⨅ d : ℕ, beta ρ Ω hΩ d H K

theorem beta_succ_le (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (d : ℕ) {H K : Subgroup Q} (hHK : H ≤ K)
    (hK : K ∈ BSubgroups ρ Ω hΩ) :
    beta ρ Ω hΩ (d + 1) H K ≤ beta ρ Ω hΩ d H K := by
  refine (iInf_le _ (GoodDecomp.trivial ρ Ω hΩ hHK hK)).trans ?_
  simp [GoodDecomp.trivial, Subgroup.relIndex_self]

theorem beta_antitone (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {H K : Subgroup Q} (hHK : H ≤ K)
    (hK : K ∈ BSubgroups ρ Ω hΩ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    beta ρ Ω hΩ d₂ H K ≤ beta ρ Ω hΩ d₁ H K := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact (beta_succ_le ρ Ω hΩ _ hHK hK).trans ih

theorem beta_top_top (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (d : ℕ) :
    beta ρ Ω hΩ d ⊤ ⊤ = 0 := by
  have hle : beta ρ Ω hΩ d ⊤ ⊤ ≤ beta ρ Ω hΩ 0 ⊤ ⊤ :=
    beta_antitone ρ Ω hΩ le_rfl (top_mem_BSubgroups ρ Ω hΩ) (Nat.zero_le d)
  have h0 : beta ρ Ω hΩ 0 ⊤ ⊤ = 0 := by simp [beta]
  rw [h0] at hle
  exact le_antisymm hle bot_le

/-! ### Orbit-Stabilizer Bridge -/

private lemma formulaStab_smul (ρ : Q →* Equiv.Perm ι) {d : ℕ} (h : Q) (ψ : TCFormula ι d) :
    formulaStab ρ (ρ h • ψ) = (formulaStab ρ ψ).map (MulAut.conj h).toMonoidHom := by
  ext q
  simp only [mem_formulaStab, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hq
    refine ⟨h⁻¹ * q * h, ?_, by simp [mul_assoc]⟩
    calc
      ρ (h⁻¹ * q * h) • ψ = ρ h⁻¹ • (ρ q • (ρ h • ψ)) := by simp [map_mul, mul_smul]
      _ = ρ h⁻¹ • (ρ h • ψ) := by rw [hq]
      _ = ψ := by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  · rintro ⟨s, hs, rfl⟩
    calc
      ρ (h * s * h⁻¹) • (ρ h • ψ) = (ρ (h * s * h⁻¹) * ρ h) • ψ := by rw [mul_smul]
      _ = ρ (h * s) • ψ := by rw [← map_mul]; simp [mul_assoc]
      _ = ρ h • (ρ s • ψ) := by rw [map_mul, mul_smul]
      _ = ρ h • ψ := by rw [hs]

private lemma funcStab_eval_smul (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {d : ℕ} (h : Q) (ψ : TCFormula ι d) :
    funcStab ρ Ω hΩ (ρ h • ψ).eval =
      (funcStab ρ Ω hΩ ψ.eval).map (MulAut.conj h).toMonoidHom := by
  ext q
  simp only [mem_funcStab, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hq
    refine ⟨h⁻¹ * q * h, ?_, by simp [mul_assoc]⟩
    intro y hy
    have hhy : permActInput (ρ h) y ∈ Ω := hΩ h y hy
    have hstep := hq (permActInput (ρ h) y) hhy
    simp only [eval_smul_eq_eval_permActInput_inv] at hstep
    have hlhs :
        permActInput (ρ h)⁻¹ (permActInput (ρ q)⁻¹ (permActInput (ρ h) y)) =
          permActInput (ρ (h⁻¹ * q * h))⁻¹ y := by
      rw [← permActInput_mul, ← permActInput_mul, map_mul, map_mul, map_inv]
      simp [mul_inv_rev, mul_assoc]
    have hrhs : permActInput (ρ h)⁻¹ (permActInput (ρ h) y) = y := by
      rw [← permActInput_mul, inv_mul_cancel, permActInput_one]
    rw [hlhs, hrhs] at hstep
    exact hstep
  · rintro ⟨s, hs, rfl⟩ x hx
    simp only [eval_smul_eq_eval_permActInput_inv]
    have hx' : permActInput (ρ h)⁻¹ x ∈ Ω := by
      rw [← map_inv]
      exact hΩ h⁻¹ x hx
    have hlhs :
        permActInput (ρ h)⁻¹ (permActInput (ρ (h * s * h⁻¹))⁻¹ x) =
          permActInput (ρ s)⁻¹ (permActInput (ρ h)⁻¹ x) := by
      rw [← permActInput_mul, ← permActInput_mul, map_mul, map_mul, map_inv]
      simp [mul_inv_rev, mul_assoc]
    rw [hlhs]
    exact hs _ hx'

private def finsetStab (ρ : Q →* Equiv.Perm ι) {d : ℕ}
    (S : Finset (TCFormula ι d)) : Subgroup Q where
  carrier := { q : Q | ∀ ψ, ψ ∈ S ↔ ρ q • ψ ∈ S }
  one_mem' ψ := by simp
  mul_mem' {a b} ha hb ψ := by
    rw [map_mul, mul_smul]
    exact (hb ψ).trans (ha (ρ b • ψ))
  inv_mem' {a} ha ψ := by
    have h1 := ha (ρ a⁻¹ • ψ)
    have hcancel : ρ a • (ρ a⁻¹ • ψ) = ψ := by
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    rw [hcancel] at h1
    exact h1.symm

private lemma relIndex_pos_of_finite [Finite Q] (U H : Subgroup Q) : 1 ≤ U.relIndex H := by
  rw [Subgroup.relIndex, Subgroup.index]
  have : Nonempty (H ⧸ U.subgroupOf H) := ⟨QuotientGroup.mk 1⟩
  exact Nat.card_pos

private lemma multiset_count_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Multiset α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (M.map f).count (f a) = M.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases hx : x = a
    · subst hx; simp
    · have hfx : f x ≠ f a := fun h ↦ hx (hf h)
      simp [Ne.symm hx, Ne.symm hfx]

private lemma card_orbit_eq_relIndex (ρ : Q →* Equiv.Perm ι) {d : ℕ}
    (H : Subgroup Q) (ψ : TCFormula ι d) (S : Finset (TCFormula ι d))
    (hS : ∀ χ, χ ∈ S ↔ ∃ h ∈ H, ρ h • ψ = χ) :
    S.card = (formulaStab ρ ψ).relIndex H := by
  classical
  let act : MulAction H (TCFormula ι d) :=
    { smul := fun h χ ↦ ρ h.1 • χ
      one_smul := fun χ ↦ by
        change ρ (1 : Q) • χ = χ
        simp
      mul_smul := fun a b χ ↦ by
        change ρ (a.1 * b.1) • χ = ρ a.1 • (ρ b.1 • χ)
        rw [map_mul, mul_smul] }
  let : MulAction H (TCFormula ι d) := act
  have horb : (S : Set (TCFormula ι d)) = MulAction.orbit H ψ := by
    ext χ
    simp only [Finset.mem_coe, hS, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨h, hh, rfl⟩
  have hstab : MulAction.stabilizer H ψ = (formulaStab ρ ψ).subgroupOf H := by
    ext ⟨h, hh⟩
    rfl
  have hequiv : (H ⧸ (formulaStab ρ ψ).subgroupOf H) ≃ MulAction.orbit H ψ :=
    (Equiv.cast (congrArg (fun K : Subgroup H ↦ H ⧸ K) hstab.symm)).trans
      (MulAction.orbitEquivQuotientStabilizer H ψ).symm
  have hcard1 : Nat.card (H ⧸ (formulaStab ρ ψ).subgroupOf H) =
      Nat.card (MulAction.orbit H ψ) :=
    Nat.card_congr hequiv
  rw [← horb, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard1
  rw [Subgroup.relIndex, Subgroup.index, ← hcard1]

/-- For any finite group `Q` acting on `ι` via `ρ`, any `Q`-invariant domain `Ω`, and any
depth-`d` `TC` formula `φ`,
`beta ρ Ω hΩ d (formulaStab ρ φ) (funcStab ρ Ω hΩ φ.eval) ≤ φ.size`. -/
theorem tcFormula_size_ge_beta [Finite Q] (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) {d : ℕ} (φ : TCFormula ι d) :
    beta ρ Ω hΩ d (formulaStab ρ φ) (funcStab ρ Ω hΩ φ.eval) ≤ (φ.size : ℕ∞) := by
  classical
  induction d with
  | zero =>
    cases φ with
    | const b =>
      rw [← TCFormula.ofLeaf_zero (.const b), formulaStab_ofLeaf_const]
      simp [beta]
    | lit i p =>
      rw [← TCFormula.ofLeaf_zero (.lit i p), formulaStab_ofLeaf_lit, TCFormula.size_ofLeaf,
        FormulaLeaf.size_lit, Nat.cast_one]
      simp only [beta]
      split_ifs with htop hex
      · exact bot_le
      · exact le_rfl
      · exact False.elim (hex ⟨i, rfl⟩)
  | succ d ih =>
    rcases TCFormula.eq_ofLeaf_or_maj φ with ⟨l, rfl⟩ | ⟨I, rfl⟩
    · have hbase : beta ρ Ω hΩ 0 (formulaStab ρ (TCFormula.ofLeaf (d := d + 1) l))
          (funcStab ρ Ω hΩ (TCFormula.ofLeaf (d := d + 1) l).eval) ≤ (l.size : ℕ∞) := by
        cases l with
        | const b =>
          rw [formulaStab_ofLeaf_const]
          simp [beta]
        | lit i p =>
          rw [formulaStab_ofLeaf_lit]
          simp only [beta, FormulaLeaf.size_lit, Nat.cast_one]
          split_ifs with htop hex
          · exact bot_le
          · exact le_rfl
          · exact False.elim (hex ⟨i, rfl⟩)
      have hle : beta ρ Ω hΩ (d + 1) (formulaStab ρ (TCFormula.ofLeaf (d := d + 1) l))
          (funcStab ρ Ω hΩ (TCFormula.ofLeaf (d := d + 1) l).eval) ≤
          beta ρ Ω hΩ 0 (formulaStab ρ (TCFormula.ofLeaf (d := d + 1) l))
          (funcStab ρ Ω hΩ (TCFormula.ofLeaf (d := d + 1) l).eval) :=
        beta_antitone ρ Ω hΩ (formulaStab_le_funcStab ρ Ω hΩ _)
          (funcStab_mem_BSubgroups ρ Ω hΩ _) (Nat.zero_le (d + 1))
      simpa [TCFormula.size_ofLeaf] using hle.trans hbase
    · let Φ : TCFormula ι (d + 1) := TCFormula.maj I
      let H : Subgroup Q := formulaStab ρ Φ
      let K : Subgroup Q := funcStab ρ Ω hΩ Φ.eval
      change beta ρ Ω hΩ (d + 1) H K ≤ (Φ.size : ℕ∞)
      let S : Finset (TCFormula ι d) := I.toFinset
      have hH_mem : ∀ h ∈ H, ∀ χ : TCFormula ι d, χ ∈ I ↔ ρ h • χ ∈ I := by
        intro h hh χ
        have hI : I.map (ρ h • ·) = I := by
          have := hh
          simp only [H, Φ, mem_formulaStab, TCFormula.smul_maj] at this
          exact TCFormula.maj_inj this
        constructor
        · intro hχ
          rw [← hI]
          exact Multiset.mem_map_of_mem _ hχ
        · intro hχ
          rw [← hI] at hχ
          rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, heq⟩
          have hcancel : ψ = χ := by
            have := congrArg (fun t ↦ ρ h⁻¹ • t) heq
            simpa [← mul_smul, ← map_mul] using this
          rwa [← hcancel]
      have hH_count : ∀ h ∈ H, ∀ χ : TCFormula ι d, I.count (ρ h • χ) = I.count χ := by
        intro h hh χ
        have hI : I.map (ρ h • ·) = I := by
          have := hh
          simp only [H, Φ, mem_formulaStab, TCFormula.smul_maj] at this
          exact TCFormula.maj_inj this
        have hinj : Function.Injective (fun ψ : TCFormula ι d ↦ ρ h • ψ) := by
          intro a b hab
          have := congrArg (fun t ↦ ρ h⁻¹ • t) hab
          simpa [← mul_smul, ← map_mul] using this
        calc
          I.count (ρ h • χ) = (I.map (ρ h • ·)).count (ρ h • χ) := by rw [hI]
          _ = I.count χ := multiset_count_map_of_injective I _ hinj χ
      let : Fintype Q := Fintype.ofFinite Q
      let : Fintype H := Fintype.ofFinite H
      let orbSet (ψ : TCFormula ι d) : Finset (TCFormula ι d) :=
        Finset.univ.image (fun h : H ↦ ρ h.1 • ψ)
      have horbSet_mem : ∀ ψ χ, χ ∈ orbSet ψ ↔ ∃ h ∈ H, ρ h • ψ = χ := by
        intro ψ χ
        simp [orbSet]
      have horbSet_sub : ∀ ψ ∈ S, orbSet ψ ⊆ S := by
        intro ψ hψ χ hχ
        rcases (horbSet_mem ψ χ).mp hχ with ⟨h, hh, rfl⟩
        exact Multiset.mem_toFinset.mpr ((hH_mem h hh ψ).mp (Multiset.mem_toFinset.mp hψ))
      have horbSet_eq_or_disj : ∀ ψ₁ ψ₂ : TCFormula ι d,
          orbSet ψ₁ = orbSet ψ₂ ∨ Disjoint (orbSet ψ₁) (orbSet ψ₂) := by
        intro ψ₁ ψ₂
        by_cases hne : (orbSet ψ₁ ∩ orbSet ψ₂).Nonempty
        · left
          rcases hne with ⟨χ, hχ⟩
          rw [Finset.mem_inter] at hχ
          rcases (horbSet_mem ψ₁ χ).mp hχ.1 with ⟨h₁, hh₁, h1eq⟩
          rcases (horbSet_mem ψ₂ χ).mp hχ.2 with ⟨h₂, hh₂, h2eq⟩
          ext τ
          simp only [horbSet_mem]
          constructor
          · rintro ⟨h, hh, rfl⟩
            refine ⟨h * h₁⁻¹ * h₂, H.mul_mem (H.mul_mem hh (H.inv_mem hh₁)) hh₂, ?_⟩
            calc
              ρ (h * h₁⁻¹ * h₂) • ψ₂ = ρ h • (ρ h₁⁻¹ • (ρ h₂ • ψ₂)) := by
                simp [map_mul, mul_smul]
              _ = ρ h • (ρ h₁⁻¹ • (ρ h₁ • ψ₁)) := by rw [h2eq, ← h1eq]
              _ = ρ h • ψ₁ := by
                rw [← mul_smul (ρ h₁⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul]
          · rintro ⟨h, hh, rfl⟩
            refine ⟨h * h₂⁻¹ * h₁, H.mul_mem (H.mul_mem hh (H.inv_mem hh₂)) hh₁, ?_⟩
            calc
              ρ (h * h₂⁻¹ * h₁) • ψ₁ = ρ h • (ρ h₂⁻¹ • (ρ h₁ • ψ₁)) := by
                simp [map_mul, mul_smul]
              _ = ρ h • (ρ h₂⁻¹ • (ρ h₂ • ψ₂)) := by rw [h1eq, ← h2eq]
              _ = ρ h • ψ₂ := by
                rw [← mul_smul (ρ h₂⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul]
        · right
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      let orbits : Finset (Finset (TCFormula ι d)) := S.image orbSet
      let r : ℕ := orbits.card
      let eOrb : Fin r ≃ orbits := (Fintype.equivFinOfCardEq (by simp [r])).symm
      have hrep_exists : ∀ i : Fin r, ∃ ψ ∈ S, orbSet ψ = (eOrb i).1 := by
        intro i
        have hi : (eOrb i).1 ∈ orbits := (eOrb i).2
        rcases Finset.mem_image.mp hi with ⟨ψ, hψ, heq⟩
        exact ⟨ψ, hψ, heq⟩
      let rep : Fin r → TCFormula ι d := fun i ↦ Classical.choose (hrep_exists i)
      have hrep_mem : ∀ i, rep i ∈ S := fun i ↦ (Classical.choose_spec (hrep_exists i)).1
      have hrep_orb : ∀ i, orbSet (rep i) = (eOrb i).1 :=
        fun i ↦ (Classical.choose_spec (hrep_exists i)).2
      let O : Fin r → Finset (TCFormula ι d) := fun i ↦ orbSet (rep i)
      have hO_sub : ∀ i, O i ⊆ S := fun i ↦ horbSet_sub (rep i) (hrep_mem i)
      have hO_cover : ∀ χ ∈ S, ∃ i : Fin r, χ ∈ O i := by
        intro χ hχ
        have hm : orbSet χ ∈ orbits := Finset.mem_image_of_mem _ hχ
        refine ⟨eOrb.symm ⟨orbSet χ, hm⟩, ?_⟩
        simp only [O, hrep_orb, Equiv.apply_symm_apply]
        exact (horbSet_mem χ χ).mpr ⟨1, H.one_mem, by simp⟩
      have hO_disj : Pairwise fun i j ↦ Disjoint (O i) (O j) := by
        intro i j hij
        rcases horbSet_eq_or_disj (rep i) (rep j) with heq | hdisj
        · exfalso
          apply hij
          apply eOrb.injective
          apply Subtype.ext
          rw [← hrep_orb i, ← hrep_orb j, heq]
        · exact hdisj
      let H_sub : Fin r → Subgroup Q := fun i ↦ finsetStab ρ (O i)
      let U_sub : Fin r → Subgroup Q := fun i ↦ formulaStab ρ (rep i)
      let V_sub : Fin r → Subgroup Q := fun i ↦ funcStab ρ Ω hΩ (rep i).eval
      let f_orb : Fin r → (ι → Bool) → ℕ :=
        fun i x ↦ ∑ χ ∈ O i, if χ.eval x = true then I.count χ else 0
      let L_sub : Fin r → Subgroup Q := fun i ↦ funcStab ρ Ω hΩ (f_orb i)
      have hH_le_Hsub : ∀ i, H ≤ H_sub i := by
        intro i h hh χ
        simp only [O, horbSet_mem]
        constructor
        · rintro ⟨h', hh', rfl⟩
          exact ⟨h * h', H.mul_mem hh hh', by rw [map_mul, mul_smul]⟩
        · rintro ⟨h', hh', heq⟩
          refine ⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', ?_⟩
          calc
            ρ (h⁻¹ * h') • rep i = ρ h⁻¹ • (ρ h' • rep i) := by rw [map_mul, mul_smul]
            _ = ρ h⁻¹ • (ρ h • χ) := by rw [heq]
            _ = χ := by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      have hHi_orb : ∀ i χ, χ ∈ O i ↔ ∃ h ∈ H_sub i, ρ h • rep i = χ := by
        intro i χ
        constructor
        · intro hχ
          rcases (horbSet_mem (rep i) χ).mp hχ with ⟨h, hh, rfl⟩
          exact ⟨h, hH_le_Hsub i hh, rfl⟩
        · rintro ⟨h, hh, rfl⟩
          have hrep_in : rep i ∈ O i := (horbSet_mem _ _).mpr ⟨1, H.one_mem, by simp⟩
          exact (hh (rep i)).mp hrep_in
      have hHsub_le_Lsub : ∀ i, H_sub i ≤ L_sub i := by
        intro i q hq x _
        simp only [f_orb]
        have hcount_const : ∀ χ ∈ O i, I.count χ = I.count (rep i) := by
          intro χ hχ
          rcases (horbSet_mem (rep i) χ).mp hχ with ⟨h, hh, rfl⟩
          exact hH_count h hh (rep i)
        have hbij :
            ∑ χ ∈ O i, (if χ.eval (permActInput (ρ q)⁻¹ x) = true then I.count χ else 0) =
              ∑ χ ∈ O i, (if χ.eval x = true then I.count χ else 0) := by
          refine Finset.sum_bij (fun χ _ ↦ ρ q • χ) ?_ ?_ ?_ ?_
          · intro χ hχ
            exact (hq χ).mp hχ
          · intro χ₁ _ χ₂ _ heq
            have := congrArg (fun t ↦ ρ q⁻¹ • t) heq
            simpa [← mul_smul, ← map_mul] using this
          · intro χ hχ
            refine ⟨ρ q⁻¹ • χ, ?_, by rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩
            have hqinv : q⁻¹ ∈ H_sub i := (H_sub i).inv_mem hq
            exact (hqinv χ).mp hχ
          · intro χ hχ
            have hqχ : ρ q • χ ∈ O i := (hq χ).mp hχ
            rw [← eval_smul_eq_eval_permActInput_inv, hcount_const χ hχ, hcount_const _ hqχ]
        exact hbij
      have hiInf_H : (⨅ i, H_sub i) = H := by
        apply le_antisymm
        · intro q hq
          have hq' : ∀ i, q ∈ H_sub i := Subgroup.mem_iInf.mp hq
          simp only [H, Φ, mem_formulaStab, TCFormula.smul_maj]
          congr 1
          ext χ
          have hinj : Function.Injective (fun ψ : TCFormula ι d ↦ ρ q • ψ) := by
            intro a b hab
            have := congrArg (fun t ↦ ρ q⁻¹ • t) hab
            simpa [← mul_smul, ← map_mul] using this
          have hcount_map : (I.map (ρ q • ·)).count χ = I.count (ρ q⁻¹ • χ) := by
            have hχ : χ = ρ q • (ρ q⁻¹ • χ) := by
              rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
            conv_lhs => rw [hχ]
            exact multiset_count_map_of_injective I _ hinj (ρ q⁻¹ • χ)
          rw [hcount_map]
          by_cases hmem : χ ∈ I
          · rcases hO_cover χ (Multiset.mem_toFinset.mpr hmem) with ⟨i, hi⟩
            have hqinv : q⁻¹ ∈ H_sub i := (H_sub i).inv_mem (hq' i)
            have hi' : ρ q⁻¹ • χ ∈ O i := (hqinv χ).mp hi
            rcases (horbSet_mem (rep i) χ).mp hi with ⟨h₁, hh₁, h1eq⟩
            rcases (horbSet_mem (rep i) (ρ q⁻¹ • χ)).mp hi' with ⟨h₂, hh₂, h2eq⟩
            rw [← h2eq, ← h1eq, hH_count h₂ hh₂, hH_count h₁ hh₁]
          · have hmem' : ρ q⁻¹ • χ ∉ I := by
              intro hcontra
              rcases hO_cover _ (Multiset.mem_toFinset.mpr hcontra) with ⟨i, hi⟩
              have hi' : ρ q • (ρ q⁻¹ • χ) ∈ O i := (hq' i _).mp hi
              have hcancel : ρ q • (ρ q⁻¹ • χ) = χ := by
                rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
              rw [hcancel] at hi'
              exact hmem (Multiset.mem_toFinset.mp (hO_sub i hi'))
            rw [Multiset.count_eq_zero.mpr hmem', Multiset.count_eq_zero.mpr hmem]
        · exact le_iInf hH_le_Hsub
      have hcount_eq_sum : ∀ x : ι → Bool,
          (I.map (TCFormula.eval x)).count true = ∑ i : Fin r, f_orb i x := by
        intro x
        have hS_eq : (Finset.univ : Finset (Fin r)).biUnion O = S := by
          ext χ
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hO_sub i hi, hO_cover χ⟩
        have hsum_biUnion :
            ∑ i : Fin r, f_orb i x =
              ∑ χ ∈ S, if χ.eval x = true then I.count χ else 0 := by
          rw [← hS_eq, Finset.sum_biUnion fun i _ j _ hij ↦ hO_disj hij]
        rw [hsum_biUnion]
        have haux : ∀ M : Multiset (TCFormula ι d),
            (M.map (TCFormula.eval x)).count true =
              ∑ χ ∈ M.toFinset, if χ.eval x = true then M.count χ else 0 := by
          intro M
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ihM =>
            by_cases ha : a ∈ M
            · have hfin : (a ::ₘ M).toFinset = M.toFinset := by
                ext b
                simp only [Multiset.mem_toFinset, Multiset.mem_cons]
                exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ ha) id, Or.inr⟩
              rw [Multiset.map_cons, Multiset.count_cons, ihM, hfin]
              have hsum_split :
                  ∑ χ ∈ M.toFinset, (if χ.eval x = true then (a ::ₘ M).count χ else 0) =
                    (∑ χ ∈ M.toFinset, if χ.eval x = true then M.count χ else 0) +
                      (if a.eval x = true then 1 else 0) := by
                rw [← Finset.sum_erase_add _ _ (Multiset.mem_toFinset.mpr ha)]
                rw [← Finset.sum_erase_add M.toFinset
                  (fun χ ↦ if χ.eval x = true then M.count χ else 0)
                  (Multiset.mem_toFinset.mpr ha)]
                have hcongr :
                    ∑ χ ∈ M.toFinset.erase a,
                        (if χ.eval x = true then (a ::ₘ M).count χ else 0) =
                      ∑ χ ∈ M.toFinset.erase a,
                        (if χ.eval x = true then M.count χ else 0) := by
                  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
                  have hne : χ ≠ a := Finset.ne_of_mem_erase hχ
                  rw [Multiset.count_cons_of_ne hne]
                rw [hcongr, Multiset.count_cons_self]
                cases hval : a.eval x <;> simp [add_assoc]
              rw [hsum_split]
              cases hval : a.eval x <;> simp [add_comm]
            · have hfin : (a ::ₘ M).toFinset = insert a M.toFinset := by
                ext b
                simp
              rw [Multiset.map_cons, Multiset.count_cons, ihM, hfin,
                Finset.sum_insert (by simpa using ha), Multiset.count_cons_self,
                Multiset.count_eq_zero.mpr ha]
              have hcongr :
                  ∑ χ ∈ M.toFinset, (if χ.eval x = true then (a ::ₘ M).count χ else 0) =
                    ∑ χ ∈ M.toFinset, (if χ.eval x = true then M.count χ else 0) := by
                refine Finset.sum_congr rfl fun χ hχ ↦ ?_
                have hne : χ ≠ a := fun heq ↦ ha (heq ▸ Multiset.mem_toFinset.mp hχ)
                rw [Multiset.count_cons_of_ne hne]
              rw [hcongr]
              cases hval : a.eval x <;> simp [add_comm]
        exact haux I
      have hiInf_L_le : (⨅ i, L_sub i) ≤ K := by
        intro q hq x hx
        have hq' : ∀ i, q ∈ L_sub i := Subgroup.mem_iInf.mp hq
        simp only [Φ, TCFormula.eval_maj, hcount_eq_sum]
        have hsum : ∑ i : Fin r, f_orb i (permActInput (ρ q)⁻¹ x) = ∑ i : Fin r, f_orb i x :=
          Finset.sum_congr rfl fun i _ ↦ hq' i x hx
        rw [hsum]
      have hconj_U : ∀ i, conjCore (H_sub i) (U_sub i) ≤ H_sub i := by
        intro i q hq χ
        have hq_fixes : ∀ ψ ∈ O i, ρ q • ψ = ψ := by
          intro ψ hψ
          rcases (hHi_orb i ψ).mp hψ with ⟨h, hh, rfl⟩
          have hmem : q ∈ formulaStab ρ (ρ h • rep i) := by
            rw [formulaStab_smul]
            exact ⟨h⁻¹ * q * h, hq h hh, by simp [mul_assoc]⟩
          exact hmem
        constructor
        · intro hχ
          rw [hq_fixes χ hχ]
          exact hχ
        · intro hχ
          have hqinv : q⁻¹ ∈ conjCore (H_sub i) (U_sub i) := (conjCore _ _).inv_mem hq
          have hfix_inv : ρ q⁻¹ • (ρ q • χ) = ρ q • χ := by
            rcases (hHi_orb i (ρ q • χ)).mp hχ with ⟨h, hh, heq⟩
            have hmem : q⁻¹ ∈ formulaStab ρ (ρ h • rep i) := by
              rw [formulaStab_smul]
              exact ⟨h⁻¹ * q⁻¹ * h, hqinv h hh, by simp [mul_assoc]⟩
            rw [← heq]
            exact hmem
          have hcancel : ρ q⁻¹ • (ρ q • χ) = χ := by
            rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
          rw [hcancel] at hfix_inv
          rwa [hfix_inv]
      have hconj_V : ∀ i, conjCore (H_sub i) (V_sub i) ≤ L_sub i := by
        intro i q hq x hx
        simp only [f_orb]
        refine Finset.sum_congr rfl fun χ hχ ↦ ?_
        rcases (hHi_orb i χ).mp hχ with ⟨h, hh, rfl⟩
        have hmem : q ∈ funcStab ρ Ω hΩ (ρ h • rep i).eval := by
          rw [funcStab_eval_smul]
          exact ⟨h⁻¹ * q * h, hq h hh, by simp [mul_assoc]⟩
        have heval : (ρ h • rep i).eval (permActInput (ρ q)⁻¹ x) = (ρ h • rep i).eval x :=
          hmem x hx
        rw [heval]
      let g : GoodDecomp ρ Ω hΩ H K :=
        { r := r
          H_sub := H_sub
          U_sub := U_sub
          L_sub := L_sub
          V_sub := V_sub
          L_mem := fun i ↦ ⟨f_orb i, rfl⟩
          V_mem := fun i ↦ ⟨(rep i).eval, rfl⟩
          U_le_V := fun i ↦ formulaStab_le_funcStab ρ Ω hΩ (rep i)
          H_le_L := hHsub_le_Lsub
          iInf_H := hiInf_H
          iInf_L_le := hiInf_L_le
          conjCore_U_le := hconj_U
          conjCore_V_le := hconj_V }
      refine (iInf_le _ g).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      have hcard_orb : (O i).card = (U_sub i).relIndex (H_sub i) :=
        card_orbit_eq_relIndex ρ (H_sub i) (rep i) (O i) (hHi_orb i)
      have hih : beta ρ Ω hΩ d (U_sub i) (V_sub i) ≤ ((rep i).size : ℕ∞) := ih (rep i)
      have hmul_le : ((U_sub i).relIndex (H_sub i) : ℕ∞) * beta ρ Ω hΩ d (U_sub i) (V_sub i) ≤
          (((O i).card * (rep i).size : ℕ) : ℕ∞) := by
        rw [← hcard_orb, Nat.cast_mul]
        exact mul_le_mul_right hih _
      refine hmul_le.trans ?_
      norm_cast
      have hsum_orb : (O i).card * (rep i).size = ∑ χ ∈ O i, χ.size := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun χ hχ ↦ ?_
        rcases (horbSet_mem (rep i) χ).mp hχ with ⟨h, _, rfl⟩
        exact (TCFormula.size_smul (ρ h) (rep i)).symm
      rw [hsum_orb]
      have hsum_le_S : ∑ χ ∈ O i, χ.size ≤ ∑ χ ∈ S, χ.size :=
        Finset.sum_le_sum_of_subset (hO_sub i)
      have hS_le_size : ∑ χ ∈ S, χ.size ≤ Φ.size := by
        simp only [Φ, TCFormula.size_maj, S]
        have haux_sz : ∀ M : Multiset (TCFormula ι d),
            ∑ χ ∈ M.toFinset, χ.size ≤ (M.map TCFormula.size).sum := by
          intro M
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ihM =>
            by_cases ha : a ∈ M
            · have hfin : (a ::ₘ M).toFinset = M.toFinset := by
                ext b
                simp only [Multiset.mem_toFinset, Multiset.mem_cons]
                exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ ha) id, Or.inr⟩
              rw [hfin, Multiset.map_cons, Multiset.sum_cons]
              exact ihM.trans (Nat.le_add_left _ _)
            · have hfin : (a ::ₘ M).toFinset = insert a M.toFinset := by
                ext b
                simp
              rw [hfin, Finset.sum_insert (by simpa using ha), Multiset.map_cons, Multiset.sum_cons]
              exact Nat.add_le_add_left ihM _
        exact haux_sz I
      exact hsum_le_S.trans hS_le_size

/-! ### Weighted AM-GM Step and General Lower Bounds -/

/-- Weighted AM-GM step: for `d ≥ 1`, `A > 0`, `m > 0`,
`(d + 1) * A ^ (1 / (d + 1)) ≤ m + d * (A / m) ^ (1 / d)`. -/
theorem am_gm_step_bound {d : ℕ} (hd : 1 ≤ d) {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    ((d + 1 : ℕ) : ℝ) * A ^ (1 / ((d + 1 : ℕ) : ℝ)) ≤
      m + (d : ℝ) * (A / m) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  set B : ℝ := A ^ (1 / ((d + 1 : ℕ) : ℝ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hA _
  set u : ℝ := Real.log (m / B)
  have h1 : 1 + u ≤ m / B := by
    have h := Real.add_one_le_exp u
    rw [Real.exp_log (div_pos hm hB_pos)] at h
    linarith
  have hdiv_eq : (A / m) ^ (1 / (d : ℝ)) / B = Real.exp (-u / (d : ℝ)) := by
    have hpos_lhs : 0 < (A / m) ^ (1 / (d : ℝ)) / B :=
      div_pos (Real.rpow_pos_of_pos (div_pos hA hm) _) hB_pos
    rw [← Real.exp_log hpos_lhs]
    congr 1
    rw [Real.log_div (Real.rpow_pos_of_pos (div_pos hA hm) _).ne' hB_pos.ne',
      Real.log_rpow (div_pos hA hm), Real.log_div hA.ne' hm.ne']
    have hlogB : Real.log B = Real.log A / ((d + 1 : ℕ) : ℝ) := by
      simp only [B, Real.log_rpow hA]
      ring
    have hu : u = Real.log m - Real.log A / ((d + 1 : ℕ) : ℝ) := by
      simp only [u, Real.log_div hm.ne' hB_pos.ne', hlogB]
    rw [hlogB, hu]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := hd1_pos.ne'
    push_cast at hd1_ne ⊢
    field_simp [hd_ne, hd1_ne]
    ring
  have h2 : 1 - u / (d : ℝ) ≤ (A / m) ^ (1 / (d : ℝ)) / B := by
    rw [hdiv_eq]
    have h := Real.add_one_le_exp (-u / (d : ℝ))
    have hneg : -u / (d : ℝ) = -(u / (d : ℝ)) := neg_div (d : ℝ) u
    linarith
  have hsum : ((d + 1 : ℕ) : ℝ) ≤ m / B + (d : ℝ) * ((A / m) ^ (1 / (d : ℝ)) / B) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hd_pos.le
    have hcancel : (d : ℝ) * (1 - u / (d : ℝ)) = (d : ℝ) - u := by
      field_simp [hd_pos.ne']
    push_cast
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hsum hB_pos.le
  have hrhs : (m / B + (d : ℝ) * ((A / m) ^ (1 / (d : ℝ)) / B)) * B =
      m + (d : ℝ) * (A / m) ^ (1 / (d : ℝ)) := by
    field_simp [hB_pos.ne']
  linarith

private lemma nat_le_two_pow_sub_one (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k + 1 + 1 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1]
    rw [h2] at ih
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc
      k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private lemma logb_two_le_sub_one (m : ℕ) (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    exact_mod_cast nat_le_two_pow_sub_one m hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog2]
  calc
    Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (m - 1)) := Real.log_le_log hm_pos hle
    _ = ((m - 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]

/-- Real-shrinkage subgroup complexity witness for bounded-depth lower bounds on `beta`. -/
structure LowerBoundWitness (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (c : ℝ) where
  /-- Base parameter `c > 1`. -/
  hc : 1 < c
  /-- Complexity witness `μ(H, L) ∈ ℕ`. -/
  μ : Subgroup Q → Subgroup Q → ℕ
  /-- Intersection property for `r ≥ 1`. -/
  inter : ∀ {H K : Subgroup Q} (_hHK : H ≤ K) (_hK : K ∈ BSubgroups ρ Ω hΩ)
    {r : ℕ} (_hr : 0 < r) (H_sub L_sub : Fin r → Subgroup Q)
    (_hL : ∀ i, L_sub i ∈ NSubgroups ρ Ω hΩ) (_hHL : ∀ i, H_sub i ≤ L_sub i)
    (_hiH : (⨅ i, H_sub i) = H) (_hiL : (⨅ i, L_sub i) ≤ K),
    ∃ i : Fin r, μ H K ≤ μ (H_sub i) (L_sub i)
  /-- Shrinkage property under `1 + log_c [H : H ∩ U]`. -/
  shrink : ∀ {H L U V : Subgroup Q} (_hHL : H ≤ L) (_hL : L ∈ NSubgroups ρ Ω hΩ)
    (_hUV : U ≤ V) (_hV : V ∈ BSubgroups ρ Ω hΩ)
    (_hcU : conjCore H U ≤ H) (_hcV : conjCore H V ≤ L),
    (μ H L : ℝ) / (1 + Real.logb c ((U.relIndex H : ℕ) : ℝ)) ≤ (μ U V : ℝ)
  /-- Literal coordinate stabilizers satisfy `μ ≤ 1`. -/
  literal : ∀ (i : ι) {K : Subgroup Q} (_hK : K ∈ BSubgroups ρ Ω hΩ)
    (_hle : coordStab ρ i ≤ K), μ (coordStab ρ i) K ≤ 1
  /-- Full-group vanishing `μ(⊤, ⊤) = 0`. -/
  top_zero : μ ⊤ ⊤ = 0

/-- Floored-shrinkage subgroup complexity witness supporting both depth-`d` and unrestricted-depth
`c ^ (log_2 μ)` lower bounds on `beta` and `betaLimit`. -/
structure FlooredLowerBoundWitness (ρ : Q →* Equiv.Perm ι) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInv ρ Ω) (c : ℝ) where
  /-- Base parameter `c > 1`. -/
  hc : 1 < c
  /-- Complexity witness `μ(H, L) ∈ ℕ`. -/
  μ : Subgroup Q → Subgroup Q → ℕ
  /-- Intersection property for `r ≥ 1`. -/
  inter : ∀ {H K : Subgroup Q} (_hHK : H ≤ K) (_hK : K ∈ BSubgroups ρ Ω hΩ)
    {r : ℕ} (_hr : 0 < r) (H_sub L_sub : Fin r → Subgroup Q)
    (_hL : ∀ i, L_sub i ∈ NSubgroups ρ Ω hΩ) (_hHL : ∀ i, H_sub i ≤ L_sub i)
    (_hiH : (⨅ i, H_sub i) = H) (_hiL : (⨅ i, L_sub i) ≤ K),
    ∃ i : Fin r, μ H K ≤ μ (H_sub i) (L_sub i)
  /-- Floored shrinkage property under `1 + ⌊log_c [H : H ∩ U]⌋₊`. -/
  shrink_floor : ∀ {H L U V : Subgroup Q} (_hHL : H ≤ L) (_hL : L ∈ NSubgroups ρ Ω hΩ)
    (_hUV : U ≤ V) (_hV : V ∈ BSubgroups ρ Ω hΩ)
    (_hcU : conjCore H U ≤ H) (_hcV : conjCore H V ≤ L),
    (μ H L : ℝ) / ((1 + Nat.floor (Real.logb c ((U.relIndex H : ℕ) : ℝ)) : ℕ) : ℝ) ≤ (μ U V : ℝ)
  /-- Literal coordinate stabilizers satisfy `μ ≤ 1`. -/
  literal : ∀ (i : ι) {K : Subgroup Q} (_hK : K ∈ BSubgroups ρ Ω hΩ)
    (_hle : coordStab ρ i ≤ K), μ (coordStab ρ i) K ≤ 1
  /-- Full-group vanishing `μ(⊤, ⊤) = 0`. -/
  top_zero : μ ⊤ ⊤ = 0

/-- Every `FlooredLowerBoundWitness` induces a `LowerBoundWitness`. -/
def FlooredLowerBoundWitness.toLowerBoundWitness {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {c : ℝ} [Finite Q]
    (W : FlooredLowerBoundWitness ρ Ω hΩ c) : LowerBoundWitness ρ Ω hΩ c where
  hc := W.hc
  μ := W.μ
  inter := W.inter
  shrink := fun {H L U V} hHL hL hUV hV hcU hcV ↦ by
    have hidx_pos : 1 ≤ U.relIndex H := relIndex_pos_of_finite U H
    have hidx_ge : (1 : ℝ) ≤ (U.relIndex H : ℝ) := by exact_mod_cast hidx_pos
    have hlog_nn : 0 ≤ Real.logb c (U.relIndex H : ℝ) :=
      Real.logb_nonneg W.hc hidx_ge
    have hfloor_le : (Nat.floor (Real.logb c (U.relIndex H : ℝ)) : ℝ) ≤
        Real.logb c (U.relIndex H : ℝ) :=
      Nat.floor_le hlog_nn
    have hden_pos : (0 : ℝ) < ((1 + Nat.floor (Real.logb c (U.relIndex H : ℝ)) : ℕ) : ℝ) := by
      positivity
    have hden_le : ((1 + Nat.floor (Real.logb c (U.relIndex H : ℝ)) : ℕ) : ℝ) ≤
        1 + Real.logb c (U.relIndex H : ℝ) := by
      push_cast
      linarith
    have hstep : (W.μ H L : ℝ) / (1 + Real.logb c (U.relIndex H : ℝ)) ≤
        (W.μ H L : ℝ) / ((1 + Nat.floor (Real.logb c (U.relIndex H : ℝ)) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
    exact hstep.trans (W.shrink_floor hHL hL hUV hV hcU hcV)
  literal := W.literal
  top_zero := W.top_zero

theorem FlooredLowerBoundWitness.toLowerBoundWitness_μ {ρ : Q →* Equiv.Perm ι}
    {Ω : Set (ι → Bool)} {hΩ : IsDomainInv ρ Ω} {c : ℝ} [Finite Q]
    (W : FlooredLowerBoundWitness ρ Ω hΩ c) (H L : Subgroup Q) :
    W.toLowerBoundWitness.μ H L = W.μ H L := by
  dsimp [FlooredLowerBoundWitness.toLowerBoundWitness]

private lemma exists_goodDecomp_cost_le {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {d : ℕ} {H K : Subgroup Q} {N : ℕ}
    (hbeta : beta ρ Ω hΩ (d + 1) H K = (N : ℕ∞)) :
    ∃ g : GoodDecomp ρ Ω hΩ H K,
      (Finset.univ : Finset (Fin g.r)).sup (fun i ↦
        ((g.U_sub i).relIndex (g.H_sub i) : ℕ∞) * beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i)) ≤
        (N : ℕ∞) := by
  by_contra hno
  push Not at hno
  have hlt : (N : ℕ∞) + 1 ≤ beta ρ Ω hΩ (d + 1) H K := by
    refine le_iInf fun g ↦ ?_
    exact Order.add_one_le_of_lt (hno g)
  rw [hbeta] at hlt
  have hlt' : N + 1 ≤ N := by exact_mod_cast hlt
  omega

/-- Depth-`d` lower bound on `beta` from a `LowerBoundWitness`:
for `c > 1`, `H ≤ K`, `K ∈ BSubgroups`, `1 ≤ W.μ H K`, and `1 ≤ d`,
`c ^ (d * (μ(H, K)^{1/d} - 1)) ≤ beta d H K`. -/
theorem beta_ge_of_witness_depth [Finite Q] {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {c : ℝ} (W : LowerBoundWitness ρ Ω hΩ c) :
    ∀ (d : ℕ), 1 ≤ d → ∀ {H K : Subgroup Q}, H ≤ K → K ∈ BSubgroups ρ Ω hΩ →
      1 ≤ W.μ H K → ∀ N : ℕ, beta ρ Ω hΩ d H K = (N : ℕ∞) →
      c ^ ((d : ℝ) * ((W.μ H K : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (N : ℝ) := by
  have hbase0 : ∀ {H K : Subgroup Q}, H ≤ K → K ∈ BSubgroups ρ Ω hΩ → ∀ N : ℕ,
      beta ρ Ω hΩ 0 H K = (N : ℕ∞) →
      (1 ≤ W.μ H K → 1 ≤ N) ∧ (2 ≤ W.μ H K → False) := by
    intro H K hHK hK N hN
    simp only [beta] at hN
    split_ifs at hN with htop hex
    · subst htop
      have hKtop : K = ⊤ := top_unique hHK
      subst hKtop
      rw [W.top_zero]
      exact ⟨by omega, by omega⟩
    · rcases hex with ⟨i, rfl⟩
      have hN1 : N = 1 := by exact_mod_cast hN.symm
      have hμ1 : W.μ (coordStab ρ i) K ≤ 1 := W.literal i hK hHK
      exact ⟨fun _ ↦ by omega, fun h2 ↦ by omega⟩
    · exact absurd hN (ENat.top_ne_natCast N)
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    intro H K hHK hK hμ N hN
    rcases exists_goodDecomp_cost_le hN with ⟨g, hg⟩
    have hr_pos : 0 < g.r := by
      by_contra hr0
      have hr : g.r = 0 := by omega
      have hHtop : H = ⊤ := by
        rw [← g.iInf_H]
        ext q
        simp [hr]
      have hKtop : K = ⊤ := top_unique (hHtop ▸ hHK)
      rw [hHtop, hKtop, W.top_zero] at hμ
      omega
    rcases W.inter hHK hK hr_pos g.H_sub g.L_sub g.L_mem g.H_le_L g.iInf_H g.iInf_L_le with
      ⟨i, hi⟩
    have hcost_i :
        ((g.U_sub i).relIndex (g.H_sub i) : ℕ∞) * beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) ≤
          (N : ℕ∞) :=
      (Finset.le_sup (Finset.mem_univ i)).trans hg
    set M : ℕ := (g.U_sub i).relIndex (g.H_sub i)
    have hM_pos : 1 ≤ M := relIndex_pos_of_finite (g.U_sub i) (g.H_sub i)
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hbeta_ne_top : beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) ≠ ⊤ := by
      intro htop
      rw [htop] at hcost_i
      have h1 : (1 : ℕ∞) * ⊤ ≤ (M : ℕ∞) * ⊤ :=
        mul_le_mul_left (by exact_mod_cast hM_pos) (⊤ : ℕ∞)
      rw [one_mul] at h1
      exact absurd (top_unique (h1.trans hcost_i)) (ENat.natCast_ne_top N)
    obtain ⟨N', hN'⟩ : ∃ N' : ℕ, beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) = (N' : ℕ∞) := by
      cases hb : beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) with
      | top => exact absurd hb hbeta_ne_top
      | coe k => exact ⟨k, rfl⟩
    rw [hN'] at hcost_i
    have hMN_le : M * N' ≤ N := by
      rw [← Nat.cast_mul] at hcost_i
      exact_mod_cast hcost_i
    set m : ℝ := 1 + Real.logb c (M : ℝ)
    have hc_pos : (0 : ℝ) < c := by linarith [W.hc]
    have hm_ge_one : 1 ≤ m := by
      simp only [m]
      linarith [Real.logb_nonneg W.hc hM_real]
    have hm_pos : 0 < m := by linarith
    have hcm : c ^ (m - 1) = (M : ℝ) := by
      have hm1 : m - 1 = Real.logb c (M : ℝ) := by ring
      rw [hm1, Real.rpow_logb hc_pos W.hc.ne' (by linarith)]
    have hshrink : (W.μ H K : ℝ) / m ≤ (W.μ (g.U_sub i) (g.V_sub i) : ℝ) := by
      have h1 : (W.μ H K : ℝ) / m ≤ (W.μ (g.H_sub i) (g.L_sub i) : ℝ) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hi) hm_pos.le
      exact h1.trans (W.shrink (g.H_le_L i) (g.L_mem i) (g.U_le_V i) (g.V_mem i)
        (g.conjCore_U_le i) (g.conjCore_V_le i))
    have hμU_pos : 1 ≤ W.μ (g.U_sub i) (g.V_sub i) := by
      have hA_pos : (0 : ℝ) < (W.μ H K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : (0 : ℝ) < (W.μ (g.U_sub i) (g.V_sub i) : ℝ) :=
        lt_of_lt_of_le (div_pos hA_pos hm_pos) hshrink
      exact_mod_cast (Nat.cast_pos.mp hpos)
    cases d with
    | zero =>
      have ⟨hN'_ge1, hno2⟩ := hbase0 (g.U_le_V i) (g.V_mem i) N' hN'
      have hμU_eq1 : W.μ (g.U_sub i) (g.V_sub i) = 1 := by
        by_contra hne
        exact hno2 (by omega)
      have hN'1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'_ge1 hμU_pos
      have hm_ge_A : (W.μ H K : ℝ) ≤ m := by
        rw [hμU_eq1, Nat.cast_one] at hshrink
        exact (div_le_one hm_pos).mp hshrink
      have hpow_le : c ^ ((1 : ℝ) * ((W.μ H K : ℝ) ^ (1 / (1 : ℝ)) - 1)) ≤ (M : ℝ) := by
        simp only [div_one, Real.rpow_one, one_mul, ← hcm]
        exact Real.rpow_le_rpow_of_exponent_le W.hc.le (by linarith)
      have hMN_real : (M : ℝ) * (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
      calc
        c ^ ((Nat.succ 0 : ℝ) * ((W.μ H K : ℝ) ^ (1 / (Nat.succ 0 : ℝ)) - 1))
            = c ^ ((1 : ℝ) * ((W.μ H K : ℝ) ^ (1 / (1 : ℝ)) - 1)) := by norm_num
        _ ≤ (M : ℝ) := hpow_le
        _ = (M : ℝ) * 1 := by ring
        _ ≤ (M : ℝ) * (N' : ℝ) := mul_le_mul_of_nonneg_left hN'1 (by linarith)
        _ ≤ (N : ℝ) := hMN_real
    | succ d' =>
      set k : ℕ := d' + 1
      have hk_ge1 : 1 ≤ k := Nat.succ_pos d'
      have hih := ih hk_ge1 (g.U_le_V i) (g.V_mem i) hμU_pos N' hN'
      have hA_pos : (0 : ℝ) < (W.μ H K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_pos : (0 : ℝ) < (W.μ H K : ℝ) / m := div_pos hA_pos hm_pos
      have hrpow_mono : ((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) ≤
          (W.μ (g.U_sub i) (g.V_sub i) : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hdiv_pos.le hshrink (by positivity)
      have hN'_ge : c ^ ((k : ℝ) * (((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) - 1)) ≤ (N' : ℝ) := by
        refine (Real.rpow_le_rpow_of_exponent_le W.hc.le ?_).trans hih
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_mono 1) (Nat.cast_nonneg k)
      have hMN_real : (M : ℝ) * (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
      have hexp_le :
          ((k + 1 : ℕ) : ℝ) * ((W.μ H K : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) - 1) ≤
            (m - 1) + (k : ℝ) * (((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) - 1) := by
        have ham := am_gm_step_bound hk_ge1 hA_pos hm_pos
        push_cast at ham ⊢
        linarith
      calc
        c ^ (((k + 1 : ℕ) : ℝ) * ((W.μ H K : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) - 1))
            ≤ c ^ ((m - 1) + (k : ℝ) * (((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le W.hc.le hexp_le
        _ = c ^ (m - 1) * c ^ ((k : ℝ) * (((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) - 1)) :=
          Real.rpow_add hc_pos _ _
        _ = (M : ℝ) * c ^ ((k : ℝ) * (((W.μ H K : ℝ) / m) ^ (1 / (k : ℝ)) - 1)) := by rw [hcm]
        _ ≤ (M : ℝ) * (N' : ℝ) := mul_le_mul_of_nonneg_left hN'_ge (by linarith)
        _ ≤ (N : ℝ) := hMN_real

/-- Unrestricted-depth lower bound `c ^ (log_2 μ(H, K)) ≤ beta d H K` from a
`FlooredLowerBoundWitness` for every depth `d`. -/
theorem beta_ge_log2_of_floored_witness [Finite Q] {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {c : ℝ} (W : FlooredLowerBoundWitness ρ Ω hΩ c) :
    ∀ (d : ℕ) {H K : Subgroup Q}, H ≤ K → K ∈ BSubgroups ρ Ω hΩ →
      1 ≤ W.μ H K → ∀ N : ℕ, beta ρ Ω hΩ d H K = (N : ℕ∞) →
      c ^ (Real.logb 2 (W.μ H K : ℝ)) ≤ (N : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro H K hHK hK hμ N hN
    simp only [beta] at hN
    split_ifs at hN with htop hex
    · subst htop
      have hKtop : K = ⊤ := top_unique hHK
      subst hKtop
      rw [W.top_zero] at hμ
      omega
    · rcases hex with ⟨i, rfl⟩
      have hN1 : N = 1 := by exact_mod_cast hN.symm
      have hμ1 : W.μ (coordStab ρ i) K ≤ 1 := W.literal i hK hHK
      have hμeq : W.μ (coordStab ρ i) K = 1 := by omega
      rw [hμeq, hN1]
      simp
    · exact absurd hN (ENat.top_ne_natCast N)
  | succ d ih =>
    intro H K hHK hK hμ N hN
    rcases exists_goodDecomp_cost_le hN with ⟨g, hg⟩
    have hr_pos : 0 < g.r := by
      by_contra hr0
      have hr : g.r = 0 := by omega
      have hHtop : H = ⊤ := by
        rw [← g.iInf_H]
        ext q
        simp [hr]
      have hKtop : K = ⊤ := top_unique (hHtop ▸ hHK)
      rw [hHtop, hKtop, W.top_zero] at hμ
      omega
    rcases W.inter hHK hK hr_pos g.H_sub g.L_sub g.L_mem g.H_le_L g.iInf_H g.iInf_L_le with
      ⟨i, hi⟩
    have hcost_i :
        ((g.U_sub i).relIndex (g.H_sub i) : ℕ∞) * beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) ≤
          (N : ℕ∞) :=
      (Finset.le_sup (Finset.mem_univ i)).trans hg
    set M : ℕ := (g.U_sub i).relIndex (g.H_sub i)
    have hM_pos : 1 ≤ M := relIndex_pos_of_finite (g.U_sub i) (g.H_sub i)
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hbeta_ne_top : beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) ≠ ⊤ := by
      intro htop
      rw [htop] at hcost_i
      have h1 : (1 : ℕ∞) * ⊤ ≤ (M : ℕ∞) * ⊤ :=
        mul_le_mul_left (by exact_mod_cast hM_pos) (⊤ : ℕ∞)
      rw [one_mul] at h1
      exact absurd (top_unique (h1.trans hcost_i)) (ENat.natCast_ne_top N)
    obtain ⟨N', hN'⟩ : ∃ N' : ℕ, beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) = (N' : ℕ∞) := by
      cases hb : beta ρ Ω hΩ d (g.U_sub i) (g.V_sub i) with
      | top => exact absurd hb hbeta_ne_top
      | coe k => exact ⟨k, rfl⟩
    rw [hN'] at hcost_i
    have hMN_le : M * N' ≤ N := by
      rw [← Nat.cast_mul] at hcost_i
      exact_mod_cast hcost_i
    set m : ℕ := 1 + Nat.floor (Real.logb c (M : ℝ))
    have hm_ge1 : 1 ≤ m := Nat.le_add_right 1 _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_pos : (0 : ℝ) < c := by linarith [W.hc]
    have hshrink : (W.μ H K : ℝ) / (m : ℝ) ≤ (W.μ (g.U_sub i) (g.V_sub i) : ℝ) := by
      have h1 : (W.μ H K : ℝ) / (m : ℝ) ≤ (W.μ (g.H_sub i) (g.L_sub i) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hi) hm_pos.le
      exact h1.trans (W.shrink_floor (g.H_le_L i) (g.L_mem i) (g.U_le_V i) (g.V_mem i)
        (g.conjCore_U_le i) (g.conjCore_V_le i))
    have hA_pos : (0 : ℝ) < (W.μ H K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμU_pos : 1 ≤ W.μ (g.U_sub i) (g.V_sub i) := by
      have hpos : (0 : ℝ) < (W.μ (g.U_sub i) (g.V_sub i) : ℝ) :=
        lt_of_lt_of_le (div_pos hA_pos hm_pos) hshrink
      exact_mod_cast (Nat.cast_pos.mp hpos)
    have hih := ih (g.U_le_V i) (g.V_mem i) hμU_pos N' hN'
    have hlog_M : ((m - 1 : ℕ) : ℝ) ≤ Real.logb c (M : ℝ) := by
      have hm1 : m - 1 = Nat.floor (Real.logb c (M : ℝ)) := by omega
      rw [hm1]
      exact Nat.floor_le (Real.logb_nonneg W.hc hM_real)
    have hM_ge : c ^ (Real.logb 2 (m : ℝ)) ≤ (M : ℝ) := by
      calc
        c ^ (Real.logb 2 (m : ℝ)) ≤ c ^ ((m - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le W.hc.le (logb_two_le_sub_one m hm_ge1)
        _ ≤ c ^ (Real.logb c (M : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le W.hc.le hlog_M
        _ = (M : ℝ) := Real.rpow_logb hc_pos W.hc.ne' (by linarith)
    have hlog2_mono : Real.logb 2 ((W.μ H K : ℝ) / (m : ℝ)) ≤
        Real.logb 2 (W.μ (g.U_sub i) (g.V_sub i) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hA_pos hm_pos) hshrink
    have hN'_ge : c ^ (Real.logb 2 (W.μ H K : ℝ) - Real.logb 2 (m : ℝ)) ≤ (N' : ℝ) := by
      rw [← Real.logb_div hA_pos.ne' hm_pos.ne']
      exact (Real.rpow_le_rpow_of_exponent_le W.hc.le hlog2_mono).trans hih
    have hMN_real : (M : ℝ) * (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
    calc
      c ^ (Real.logb 2 (W.μ H K : ℝ))
          = c ^ (Real.logb 2 (m : ℝ) + (Real.logb 2 (W.μ H K : ℝ) - Real.logb 2 (m : ℝ))) := by
        ring_nf
      _ = c ^ (Real.logb 2 (m : ℝ)) *
            c ^ (Real.logb 2 (W.μ H K : ℝ) - Real.logb 2 (m : ℝ)) :=
        Real.rpow_add hc_pos _ _
      _ ≤ (M : ℝ) * (N' : ℝ) :=
        mul_le_mul hM_ge hN'_ge (Real.rpow_nonneg hc_pos.le _) (by linarith)
      _ ≤ (N : ℝ) := hMN_real

/-- Unrestricted-depth limit bound `c ^ (log_2 μ(H, K)) ≤ betaLimit H K` from a
`FlooredLowerBoundWitness`. -/
theorem betaLimit_ge_of_witness [Finite Q] {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {c : ℝ} (W : FlooredLowerBoundWitness ρ Ω hΩ c)
    {H K : Subgroup Q} (hHK : H ≤ K) (hK : K ∈ BSubgroups ρ Ω hΩ)
    (hμ : 1 ≤ W.μ H K) (N : ℕ) (hN : betaLimit ρ Ω hΩ H K = (N : ℕ∞)) :
    c ^ (Real.logb 2 (W.μ H K : ℝ)) ≤ (N : ℝ) := by
  have hex : ∃ d : ℕ, beta ρ Ω hΩ d H K ≤ (N : ℕ∞) := by
    by_contra hno
    push Not at hno
    have hle : (N : ℕ∞) + 1 ≤ betaLimit ρ Ω hΩ H K :=
      le_iInf fun d ↦ Order.add_one_le_of_lt (hno d)
    rw [hN] at hle
    have hlt : N + 1 ≤ N := by exact_mod_cast hle
    omega
  rcases hex with ⟨d, hd⟩
  have hne : beta ρ Ω hΩ d H K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hd
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, beta ρ Ω hΩ d H K = (N' : ℕ∞) := by
    cases hb : beta ρ Ω hΩ d H K with
    | top => exact absurd hb hne
    | coe k => exact ⟨k, rfl⟩
  rw [hN'] at hd
  have hleN : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast (ENat.natCast_le_natCast.mp hd)
  exact (beta_ge_log2_of_floored_witness W d hHK hK hμ N' hN').trans hleN

/-- Bridge from `beta` lower bounds to symmetric `TC` formula size lower bounds. -/
theorem tcFormula_size_ge_of_beta_bound [Finite Q] {ρ : Q →* Equiv.Perm ι} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInv ρ Ω} {P₀ : Subgroup Q} {f : (ι → Bool) → Bool}
    (hf : funcStab ρ Ω hΩ f = P₀) {d : ℕ} {B : ℝ}
    (hB : ∀ N : ℕ, beta ρ Ω hΩ d P₀ P₀ = (N : ℕ∞) → B ≤ (N : ℝ))
    (φ : TCFormula ι d) (hinv : ∀ σ ∈ P₀.map ρ, σ • φ = φ)
    (hcomp : ∀ x ∈ Ω, φ.eval x = f x) :
    B ≤ (φ.size : ℝ) := by
  have hfunc_eq : funcStab ρ Ω hΩ φ.eval = P₀ := by
    rw [← hf]
    ext q
    simp only [mem_funcStab]
    constructor
    · intro h x hx
      have hx' : permActInput (ρ q)⁻¹ x ∈ Ω := by
        rw [← map_inv]
        exact hΩ q⁻¹ x hx
      rw [← hcomp _ hx', ← hcomp _ hx, h x hx]
    · intro h x hx
      have hx' : permActInput (ρ q)⁻¹ x ∈ Ω := by
        rw [← map_inv]
        exact hΩ q⁻¹ x hx
      rw [hcomp _ hx', hcomp _ hx, h x hx]
  have hstab_eq : formulaStab ρ φ = P₀ := by
    apply le_antisymm
    · rw [← hfunc_eq]
      exact formulaStab_le_funcStab ρ Ω hΩ φ
    · intro q hq
      exact hinv (ρ q) ⟨q, hq, rfl⟩
  have hbeta_le : beta ρ Ω hΩ d P₀ P₀ ≤ (φ.size : ℕ∞) := by
    simpa [hstab_eq, hfunc_eq] using tcFormula_size_ge_beta ρ Ω hΩ φ
  have hne : beta ρ Ω hΩ d P₀ P₀ ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbeta_le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, beta ρ Ω hΩ d P₀ P₀ = (N : ℕ∞) := by
    cases hb : beta ρ Ω hΩ d P₀ P₀ with
    | top => exact absurd hb hne
    | coe k => exact ⟨k, rfl⟩
  rw [hN] at hbeta_le
  have hle : (N : ℝ) ≤ (φ.size : ℝ) := by exact_mod_cast (ENat.natCast_le_natCast.mp hbeta_le)
  exact (hB N hN).trans hle

end Stabilizers

end CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

end
