module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Partition
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Communication.Announce
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Direct Sum and Functional Interlacing in Deterministic Communication Complexity

This module defines the `l`-fold direct sum `f^l` of a two-party function, the deterministic
Direct Sum Conjecture for families of total Boolean functions, and the functional interlacing
operator `f⟨κ⟩` together with its fiber decomposition and communication complexity bounds.

## Main definitions

* `CslibFrontier.Computability.Communication.directSum`: the `l`-fold parallel evaluation
  `(x, y) ↦ fun i ↦ f (x i) (y i)` of a two-party function `f : X → Y → Z`.
* `CslibFrontier.Computability.Communication.DirectSumConjecture`: the statement that for every
  family of total Boolean functions `f_n : {0,1}^n × {0,1}^n → {0,1}`, the amortized deterministic
  communication complexity `D(f_n^l) / l` stays within an additive constant of `D(f_n)`.
* `CslibFrontier.Computability.Communication.binaryInterlace`: binary interlacing of two Boolean
  functions `f : X₁ → Y₁ → Bool` and `g : X₂ → Y₂ → Bool`.
* `CslibFrontier.Computability.Communication.funcInterlace`: `κ`-fold functional interlacing
  `(Fin κ × X) → (Fin κ → Y) → Bool`.
* `CslibFrontier.Computability.Communication.gammaFiber`,
  `CslibFrontier.Computability.Communication.gammaPartition`,
  `CslibFrontier.Computability.Communication.sigmaProj`,
  `CslibFrontier.Computability.Communication.tauProj`: the fiber partition of Alice's direct-sum
  inputs by index tuple and the corresponding coordinate projections.

## Main results

* `CslibFrontier.Computability.Communication.ecomplexityFun_directSum_swap`: transposition
  invariance `D((fᵀ)^l) = D(f^l)`.
* `CslibFrontier.Computability.Communication.ecomplexityFun_directSum_comap_le`: precomposition
  monotonicity of direct-sum communication complexity.
* `CslibFrontier.Computability.Communication.ecomplexityFun_directSum_le_mul`: trivial upper bound
  `D(f^l) ≤ l * D(f)`.
* `CslibFrontier.Computability.Communication.directSum_funcInterlace_eq`: on each fiber
  `gammaFiber X u`, `(f⟨κ⟩)^l(x, y) = f^l(σ(x), τ_u(y))`.
* `CslibFrontier.Computability.Communication.ecomplexityFun_directSum_funcInterlace_le_clog`,
  `CslibFrontier.Computability.Communication.ecomplexityFun_directSum_funcInterlace_le`:
  one-round direct-sum upper bound `D(f⟨κ⟩^l) ≤ D(f^l) + ⌈l log₂ κ⌉` for `1 ≤ κ`.
* `CslibFrontier.Computability.Communication.rank_communicationMatrix_funcInterlace_le`:
  matrix rank over any field grows by at most a factor of `κ` under `κ`-fold interlacing.
* `CslibFrontier.Computability.Communication.tilingNumber_funcInterlace_le`,
  `CslibFrontier.Computability.Communication.foolingSet_card_funcInterlace_le`:
  monochromatic rectangle tiling number and fooling-set size grow by at most a factor of `κ`
  under `κ`-fold interlacing.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.Communication Finset

/-! ### Direct Sum and Deterministic Direct Sum Conjecture -/

/-- The `l`-fold direct sum `f^l` of a two-party function `f : X → Y → Z`, evaluating `f`
independently on `l` pairs of inputs. -/
@[expose] def directSum {X Y Z : Type*} (l : ℕ) (f : X → Y → Z) :
    (Fin l → X) → (Fin l → Y) → (Fin l → Z) :=
  fun x y i ↦ f (x i) (y i)

/-- Direct-sum deterministic communication complexity is invariant under swapping Alice and Bob:
`D((fᵀ)^l) = D(f^l)`. -/
theorem ecomplexityFun_directSum_swap {X Y Z : Type*} (l : ℕ) (f : X → Y → Z) :
    Protocol.ecomplexityFun (directSum l (fun y x ↦ f x y)) =
      Protocol.ecomplexityFun (directSum l f) :=
  Protocol.ecomplexityFun_swap (directSum l f)

/-- Direct-sum deterministic communication complexity does not increase under input maps. -/
theorem ecomplexityFun_directSum_comap_le {X Y X' Y' Z : Type*} (l : ℕ) (f : X → Y → Z)
    (σ : X' → X) (τ : Y' → Y) :
    Protocol.ecomplexityFun (directSum l (fun x y ↦ f (σ x) (τ y))) ≤
      Protocol.ecomplexityFun (directSum l f) :=
  Protocol.ecomplexityFun_comap_le (directSum l f)
    (fun (x : Fin l → X') i ↦ σ (x i)) (fun (y : Fin l → Y') i ↦ τ (y i))

/-- Running a protocol of depth at most `d` sequentially on `l` independent instances yields a
protocol for `directSum l f` of depth at most `l * d`. -/
private theorem exists_protocol_directSum {X Y Z : Type*} {f : X → Y → Z} {d : ℕ}
    (p : Protocol X Y Z) (hp_run : p.run = f) (hp_depth : p.depth ≤ d) (l : ℕ) :
    ∃ q : Protocol (Fin l → X) (Fin l → Y) (Fin l → Z),
      q.run = directSum l f ∧ q.depth ≤ l * d := by
  induction l with
  | zero =>
    refine ⟨Protocol.output (fun i ↦ Fin.elim0 i), ?_, by simp⟩
    funext x y i
    exact Fin.elim0 i
  | succ l ih =>
    obtain ⟨q₀, hq₀_run, hq₀_depth⟩ := ih
    let pHead : Protocol (Fin (l + 1) → X) (Fin (l + 1) → Y) Z :=
      p.comap (fun x ↦ x 0) (fun y ↦ y 0)
    let pTail : Protocol (Fin (l + 1) → X) (Fin (l + 1) → Y) (Fin l → Z) :=
      q₀.comap (fun x i ↦ x i.succ) (fun y i ↦ y i.succ)
    let q : Protocol (Fin (l + 1) → X) (Fin (l + 1) → Y) (Fin (l + 1) → Z) :=
      pHead.bind fun z₀ ↦ pTail.map fun zl ↦ (Fin.cons z₀ zl : Fin (l + 1) → Z)
    refine ⟨q, ?_, ?_⟩
    · funext x y
      simp only [q, pHead, pTail, Protocol.run_bind, Protocol.run_map, Protocol.run_comap, hp_run,
        hq₀_run]
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [directSum]
    · have hb : q.depth ≤ pHead.depth + l * d := by
        refine Protocol.depth_bind_le fun z₀ ↦ ?_
        simpa [pTail] using hq₀_depth
      have hhead : pHead.depth ≤ d := by simpa [pHead] using hp_depth
      have hmul : (l + 1) * d = d + l * d := by rw [Nat.succ_mul, Nat.add_comm]
      omega

/-- Trivial direct-sum upper bound: `D(f^l) ≤ l * D(f)`. -/
theorem ecomplexityFun_directSum_le_mul {X Y Z : Type*} (l : ℕ) (f : X → Y → Z) :
    Protocol.ecomplexityFun (directSum l f) ≤ (l : ℕ∞) * Protocol.ecomplexityFun f := by
  cases l with
  | zero =>
    have hrun : (Protocol.output (fun i : Fin 0 ↦ Fin.elim0 i) :
        Protocol (Fin 0 → X) (Fin 0 → Y) (Fin 0 → Z)).run = directSum 0 f := by
      funext x y i
      exact Fin.elim0 i
    exact (Protocol.ecomplexityFun_le_depth hrun).trans (by simp)
  | succ l =>
    cases h : Protocol.ecomplexityFun f using ENat.recTopCoe with
    | top =>
      have hne : ((l + 1 : ℕ) : ℕ∞) ≠ 0 := by simp
      rw [ENat.mul_top hne]
      exact le_top
    | coe d =>
      obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp h.le
      obtain ⟨q, hq_run, hq_depth⟩ := exists_protocol_directSum p hp_run hp_depth (l + 1)
      exact (Protocol.ecomplexityFun_le_depth hq_run).trans (by exact_mod_cast hq_depth)

/-- The Deterministic Direct Sum Conjecture for families of total Boolean functions
`f_n : {0,1}^n × {0,1}^n → {0,1}`: for every family `f`, there exist thresholds `N, L` and an
additive constant `C` such that `D(f_n^l) ≥ l * (D(f_n) - C)` for all `n ≥ N` and `l ≥ L`. -/
@[expose] def DirectSumConjecture : Prop :=
  ∀ f : ∀ n : ℕ, BitString n → BitString n → Bool,
    ∃ N L C : ℕ, ∀ n ≥ N, ∀ l ≥ L,
      (((Protocol.ecomplexityFun (f n)).toNat : ℝ) - (C : ℝ)) * (l : ℝ) ≤
        ((Protocol.ecomplexityFun (directSum l (f n))).toNat : ℝ)

/-! ### Functional Interlacing and Fiber Decomposition -/

/-- Binary interlacing of two Boolean functions: Alice chooses which function to play and supplies
her input to it, while Bob supplies inputs to both functions simultaneously. -/
@[expose] def binaryInterlace {X₁ Y₁ X₂ Y₂ : Type*}
    (f : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool) :
    (X₁ ⊕ X₂) → (Y₁ × Y₂) → Bool
  | Sum.inl x₁, (y₁, _) => f x₁ y₁
  | Sum.inr x₂, (_, y₂) => g x₂ y₂

/-- `κ`-fold functional interlacing `f⟨κ⟩`: Alice holds an index `a ∈ Fin κ` together with an
input `x ∈ X`, while Bob holds a `κ`-tuple `y : Fin κ → Y`; the output is `f x (y a)`. -/
@[expose] def funcInterlace {X Y : Type*} (f : X → Y → Bool) (κ : ℕ) :
    (Fin κ × X) → (Fin κ → Y) → Bool :=
  fun x y ↦ f x.2 (y x.1)

/-- Fiber of Alice's `l`-fold direct-sum inputs to `f⟨κ⟩` having fixed index tuple
`u : Fin l → Fin κ`. -/
def gammaFiber (X : Type*) {κ l : ℕ} (u : Fin l → Fin κ) : Set (Fin l → Fin κ × X) :=
  { x | ∀ i : Fin l, (x i).1 = u i }

/-- The fiber partition of Alice's direct-sum inputs to `f⟨κ⟩` indexed by `Fin l → Fin κ`. -/
def gammaPartition (X : Type*) (κ l : ℕ) : Set (Set (Fin l → Fin κ × X)) :=
  Set.range (gammaFiber X (κ := κ) (l := l))

/-- Alice's projection map `(Fin κ × X)^l → X^l` forgetting the interlacing indices. -/
@[expose] def sigmaProj {X : Type*} {κ l : ℕ} (x : Fin l → Fin κ × X) : Fin l → X :=
  fun i ↦ (x i).2

/-- Bob's projection map `(Y^κ)^l → Y^l` selecting coordinate `u i` in each instance `i`. -/
@[expose] def tauProj {Y : Type*} {κ l : ℕ} (u : Fin l → Fin κ) (y : Fin l → Fin κ → Y) :
    Fin l → Y :=
  fun i ↦ y i (u i)

/-- On the fiber `gammaFiber X u`, evaluating the `l`-fold direct sum of `f⟨κ⟩` reduces to
evaluating the `l`-fold direct sum of `f` on `(sigmaProj x, tauProj u y)`. -/
theorem directSum_funcInterlace_eq {X Y : Type*} {κ l : ℕ} (f : X → Y → Bool)
    (u : Fin l → Fin κ) {x : Fin l → Fin κ × X} (hx : x ∈ gammaFiber X u)
    (y : Fin l → Fin κ → Y) :
    directSum l (funcInterlace f κ) x y = directSum l f (sigmaProj x) (tauProj u y) := by
  funext i
  simp only [directSum, funcInterlace, sigmaProj, tauProj, hx i]

/-! ### One-Round Direct-Sum Upper Bound -/

/-- Exact identity `Nat.clog 2 (κ ^ l) = ⌈l * log₂ κ⌉₊` for `1 ≤ κ`. -/
theorem nat_clog_pow_eq_ceil_logb {κ l : ℕ} (hκ : 1 ≤ κ) :
    Nat.clog 2 (κ ^ l) = ⌈(l : ℝ) * Real.logb 2 (κ : ℝ)⌉₊ := by
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hpow_pos : (0 : ℝ) < (κ : ℝ) ^ l := pow_pos hκR l
  have hlog_eq : (l : ℝ) * Real.logb 2 (κ : ℝ) = Real.logb 2 ((κ : ℝ) ^ l) := by
    rw [Real.logb_pow]
  rw [hlog_eq]
  refine le_antisymm ?_ ?_
  · apply Nat.clog_le_of_le_pow
    have h1 : Real.logb 2 ((κ : ℝ) ^ l) ≤ (⌈Real.logb 2 ((κ : ℝ) ^ l)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (κ : ℝ) ^ l ≤ (2 : ℝ) ^ ⌈Real.logb 2 ((κ : ℝ) ^ l)⌉₊ := by
      have hpow2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpow_pos, Real.rpow_natCast] at hpow2
      exact hpow2
    exact_mod_cast h2
  · apply Nat.ceil_le.mpr
    have h1 : κ ^ l ≤ 2 ^ Nat.clog 2 (κ ^ l) := Nat.le_pow_clog (by norm_num) (κ ^ l)
    have h2 : (κ : ℝ) ^ l ≤ (2 : ℝ) ^ Nat.clog 2 (κ ^ l) := by exact_mod_cast h1
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hpow_pos (by positivity)).mpr h2
    simpa [Real.logb_pow] using hlog

/-- One-round direct-sum upper bound in `ℕ∞` using `Nat.clog`:
for `1 ≤ κ`, `D(f⟨κ⟩^l) ≤ D(f^l) + Nat.clog 2 (κ ^ l)`. -/
theorem ecomplexityFun_directSum_funcInterlace_le_clog {X Y : Type*} {κ l : ℕ}
    (hκ : 1 ≤ κ) (f : X → Y → Bool) :
    Protocol.ecomplexityFun (directSum l (funcInterlace f κ)) ≤
      Protocol.ecomplexityFun (directSum l f) + (Nat.clog 2 (κ ^ l) : ℕ∞) := by
  cases h : Protocol.ecomplexityFun (directSum l f) using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp h.le
    have : Nonempty (Fin l → Fin κ) := ⟨fun _ ↦ ⟨0, hκ⟩⟩
    obtain ⟨pA, hpA_depth, hpA_run⟩ := Protocol.exists_run_eq_left
      (X := Fin l → Fin κ × X) (Y := Fin l → Fin κ → Y) (fun x i ↦ (x i).1)
    let q : Protocol (Fin l → Fin κ × X) (Fin l → Fin κ → Y) (Fin l → Bool) :=
      pA.bind fun u ↦ p.comap sigmaProj (tauProj u)
    have hq_run : q.run = directSum l (funcInterlace f κ) := by
      funext x y
      simp only [q, Protocol.run_bind, hpA_run, Protocol.run_comap, hp_run]
      exact (directSum_funcInterlace_eq f (fun i ↦ (x i).1) (fun _ ↦ rfl) y).symm
    have hq_depth : q.depth ≤ d + Nat.clog 2 (κ ^ l) := by
      have hb := Protocol.depth_bind_le (p := pA) (q := fun u ↦ p.comap sigmaProj (tauProj u))
        (d := d) fun u ↦ by simpa using hp_depth
      have hcard : Fintype.card (Fin l → Fin κ) = κ ^ l := by simp
      rw [hcard] at hpA_depth
      dsimp only [q]
      omega
    exact (Protocol.ecomplexityFun_le_depth hq_run).trans (by exact_mod_cast hq_depth)

/-- One-round direct-sum upper bound in `ℕ∞` using real base-2 logarithm:
for `1 ≤ κ`, `D(f⟨κ⟩^l) ≤ D(f^l) + ⌈l log₂ κ⌉₊`. -/
theorem ecomplexityFun_directSum_funcInterlace_le {X Y : Type*} {κ l : ℕ}
    (hκ : 1 ≤ κ) (f : X → Y → Bool) :
    Protocol.ecomplexityFun (directSum l (funcInterlace f κ)) ≤
      Protocol.ecomplexityFun (directSum l f) + (⌈(l : ℝ) * Real.logb 2 (κ : ℝ)⌉₊ : ℕ∞) := by
  rw [← nat_clog_pow_eq_ceil_logb hκ]
  exact ecomplexityFun_directSum_funcInterlace_le_clog hκ f

/-! ### Linear Growth of Rank, Tiling Number, and Fooling-Set Size under Interlacing -/

/-- Communication matrix rank over any field `K` grows by at most a factor of `κ` under `κ`-fold
functional interlacing. -/
theorem rank_communicationMatrix_funcInterlace_le (K : Type*) [Field K]
    {X Y : Type*} [Fintype Y] (f : X → Y → Bool) (κ : ℕ) :
    (communicationMatrix K (funcInterlace f κ)).rank ≤ κ * (communicationMatrix K f).rank := by
  classical
  set M := communicationMatrix K f
  obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank M
  let C' : Matrix (Fin κ × X) (Fin κ × Fin M.rank) K :=
    Matrix.of fun ax ar ↦ if ax.1 = ar.1 then C ax.2 ar.2 else 0
  let D' : Matrix (Fin κ × Fin M.rank) (Fin κ → Y) K :=
    Matrix.of fun ar y ↦ D ar.2 (y ar.1)
  have hmul : communicationMatrix K (funcInterlace f κ) = C' * D' := by
    ext ax y
    simp only [communicationMatrix_apply, funcInterlace, Matrix.mul_apply, C', D',
      Matrix.of_apply, Fintype.sum_prod_type]
    have hsum : ∑ a' : Fin κ, ∑ r : Fin M.rank, (if ax.1 = a' then C ax.2 r else 0) * D r (y a') =
        ∑ r : Fin M.rank, C ax.2 r * D r (y ax.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp
    rw [hsum]
    have hCD_ij : M ax.2 (y ax.1) = (C * D) ax.2 (y ax.1) := congrFun (congrFun hCD ax.2) (y ax.1)
    simp only [M, communicationMatrix_apply, Matrix.mul_apply] at hCD_ij
    exact hCD_ij
  rw [hmul]
  calc (C' * D').rank ≤ C'.rank := Matrix.rank_mul_le_left C' D'
    _ ≤ Fintype.card (Fin κ × Fin M.rank) := Matrix.rank_le_card_width C'
    _ = κ * M.rank := by simp

/-- Monochromatic rectangle tiling number grows by at most a factor of `κ` under `κ`-fold
functional interlacing. -/
theorem tilingNumber_funcInterlace_le {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (κ : ℕ) :
    tilingNumber (funcInterlace f κ) ≤ (κ : ℕ∞) * tilingNumber f := by
  classical
  obtain ⟨p, hp_run, hp_min⟩ := exists_minimal_tiling f
  rw [← hp_min]
  let e : Fin (κ * p.size) ≃ Fin κ × Fin p.size := finProdFinEquiv.symm
  let q : RectanglePartition (Fin κ × X) (Fin κ → Y) Bool :=
    { size := κ * p.size
      alice := fun k ↦ {ax | ax.1 = (e k).1 ∧ ax.2 ∈ p.alice (e k).2}
      bob := fun k ↦ {y | y (e k).1 ∈ p.bob (e k).2}
      output := fun k ↦ p.output (e k).2
      partition := fun ax y ↦ by
        obtain ⟨j, ⟨hjx, hjy⟩, hjuniq⟩ := p.partition ax.2 (y ax.1)
        refine ⟨e.symm (ax.1, j), ?_, ?_⟩
        · simp [hjx, hjy]
        · intro k ⟨⟨hk1, hk2⟩, hky⟩
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hk1.symm (hjuniq (e k).2 ⟨hk2, hk1 ▸ hky⟩) }
  have hq_run : q.run = funcInterlace f κ := by
    funext ax y
    let j := p.part ax.2 (y ax.1)
    have hmem := p.part_mem ax.2 (y ax.1)
    have hqA : ax ∈ q.alice (e.symm (ax.1, j)) := by
      change ax.1 = (e (e.symm (ax.1, j))).1 ∧ ax.2 ∈ p.alice (e (e.symm (ax.1, j))).2
      rw [Equiv.apply_symm_apply]
      exact ⟨rfl, hmem.1⟩
    have hqB : y ∈ q.bob (e.symm (ax.1, j)) := by
      change y (e (e.symm (ax.1, j))).1 ∈ p.bob (e (e.symm (ax.1, j))).2
      rw [Equiv.apply_symm_apply]
      exact hmem.2
    have h := q.run_eq_output hqA hqB
    rw [h]
    change p.output (e (e.symm (ax.1, j))).2 = f ax.2 (y ax.1)
    rw [Equiv.apply_symm_apply, ← hp_run]
    exact (p.run_eq_output_part ax.2 (y ax.1)).symm
  have hle : tilingNumber (funcInterlace f κ) ≤ ((κ * p.size : ℕ) : ℕ∞) :=
    q.tilingNumber_le hq_run
  simpa only [Nat.cast_mul] using hle

/-- Every fooling set for `funcInterlace f κ` has cardinality at most `κ * tilingNumber f`. -/
theorem foolingSet_card_funcInterlace_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {κ : ℕ} {z : Bool} {S : Finset ((Fin κ × X) × (Fin κ → Y))}
    (hS : IsFoolingSet (funcInterlace f κ) z S) :
    (#S : ℕ∞) ≤ (κ : ℕ∞) * tilingNumber f :=
  hS.card_le_tilingNumber.trans (tilingNumber_funcInterlace_le f κ)

end CslibFrontier.Computability.Communication
