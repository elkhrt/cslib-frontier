/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Complexity.Parameterized.Compression
public import CslibFrontier.Computability.Complexity.Parameterized.Distillation
public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.PackingCover
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.OracleProtocol
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.VertexCoverPacking
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.KSATPacking

/-!
# Parameterized kernelization, cross-compositions, oracle protocols, and sparsification lower bounds

This module brings together the parameterized complexity infrastructure for parameterized languages
`(L, κ)`, kernelization, polynomial compression, OR-distillation, polynomial OR-cross-composition,
bounded-communication oracle protocols, and sharp conditional sparsification and kernel-size lower
bounds.

## Components

1. **Parameterized languages and polynomial-size data reduction**
   (`Cslib.Complexity.ParameterizedLanguage`, `Cslib.Complexity.IsDegreeORPacking`,
   `Cslib.Complexity.IsKernelization`, `Cslib.Complexity.HasPolyKernel`,
   `Cslib.Complexity.IsCompression`, `Cslib.Complexity.HasPolyCompression`,
   `Cslib.Complexity.IsORDistillation`, `Cslib.Complexity.IsORCrossComposition`,
   `Cslib.Complexity.ORCrossComposes`): parameterized decision problems `(L, κ)` with binary
   encodings, polynomial-time kernelizations and compressions, and OR-composition frameworks.
2. **Tuple-covering packing lemma** (`Finset.packingCover`, `Finset.IsTupleCover`,
   `Finset.exists_fraction_tupleCover`, `Finset.exists_packing_tupleCover`,
   `Finset.exists_packing_tupleCover_bits`): any map from `t`-tuples over a finite set `R` into
   fewer than `s ^ t` values (in particular into bit strings of length `c` with
   `2 ^ (c + 1) ≤ s ^ t`) has a tuple cover of `R` of size at most `s * (Nat.log 2 #R + 1)`.
3. **Bounded-communication oracle protocols and packing collapse**
   (`Cslib.Complexity.IsOracleProtocol`, `Cslib.Complexity.HasPolyOracleProtocol`,
   `Cslib.Complexity.HasExpOracleProtocol`, `Cslib.Complexity.HasExpCompression`,
   `Cslib.Complexity.HasExpKernel`): multi-round deterministic protocols between a polynomial-time
   player and an unbounded oracle. Every kernelization and every compression with polynomially
   bounded parameter yields an oracle communication protocol of the same bit-cost. Combining a
   degree-`d` OR-packing with a sub-threshold oracle protocol puts `coNP ⊆ NP/poly` and collapses
   `PH = Σ₃` (`Cslib.Complexity.IsDegreeORPacking.coNP_subset_NPPoly_of_expOracleProtocol`,
   `Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing`,
   `Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol`).
4. **Sharp `O(|V| ^ (2 - ε))` and `O(k ^ (2 - ε))` lower bounds for `VertexCover`**
   (`Cslib.Complexity.vertexCoverByVertices`, `Cslib.Complexity.vertexCoverByParam`,
   `Cslib.Complexity.packVertexCover`): quadratic OR-packing from `IndependentSet` rules out
   `O(|V| ^ e)` and `O(k ^ e)` protocols, compressions, and kernels for every real `e < 2` unless
   `coNP ⊆ NP/poly` (and `PH = Σ₃`), matched at exponent `2` by
   `Cslib.Complexity.VertexCover_hasExpCompression_two` and
   `Cslib.Complexity.VertexCover_hasExpOracleProtocol_two` (and at exponent `6` for kernels by
   `Cslib.Complexity.VertexCover_hasExpKernel_six`).
5. **Sharp `O(n ^ (d - ε))` sparsification lower bounds for `d`-SAT** (`d ≥ 3`)
   (`Cslib.Complexity.kSATByVars`, `Cslib.Complexity.threeSATByVars`, `Cslib.Complexity.packKSAT`):
   degree-`d` OR-packing from `IndependentSet` into `KSAT d` rules out `O(n ^ e)` protocols,
   compressions, and kernels for every real `e < d` unless `coNP ⊆ NP/poly` (and `PH = Σ₃`),
   matched at exponent `d` by `Cslib.Complexity.KSAT_hasExpCompression_self` and
   `Cslib.Complexity.KSAT_hasExpOracleProtocol_self`.

## Main definitions

* `Cslib.Complexity.ParameterizedLanguage`: a parameterized language `(L, κ)` with binary encoding
  `enc`, instantiated for `VertexCover`, `IndependentSet`, `KSAT d`, and `ThreeSAT`.
* `Cslib.Complexity.IsDegreeORPacking`: polynomial-time degree-`d` OR-packing from a source
  problem into a parameterized language, instantiated by `packVertexCover` (`d = 2`) and
  `packKSAT d` (`d ≥ 3`).

## Main results

* `Cslib.Complexity.IsDegreeORPacking.coNP_subset_NPPoly_of_expOracleProtocol`,
  `Cslib.Complexity.IsDegreeORPacking.PH_eq_SigmaP_three_of_expOracleProtocol`: degree-`d`
  OR-packing collapse for any `O(k ^ e)` (`e < d`) oracle communication protocol.
* Contrapositive lower bounds under `¬ coNP encC ⊆ NPPoly encC` and `PH encC ≠ SigmaP 3 encC` for
  `KSAT d` (`d ≥ 3`, `e < d`), `ThreeSAT` (`e < 3`), `VertexCover` (`e < 2`), `IndependentSet`
  (`e < 2`), and arbitrary `ORCrossComposes` targets.
* Concrete checked witnesses showing that `packVertexCover` and `packKSAT 3` map equivalent
  yes/no `IndependentSet` lists to genuine yes/no instances of `VertexCover` and `ThreeSAT`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Parameterized languages and degree-`d` OR-packings -/

/-- A parameterized language `(L, κ)` over an instance type `α` equipped with a binary encoding
`enc : α ↪ List Bool`. -/
structure ParameterizedLanguage (α : Type) where
  /-- Binary encoding of instances. -/
  enc : α ↪ List Bool
  /-- Parameter function `κ : α → ℕ`. -/
  param : α → ℕ
  /-- Underlying decision language `L ⊆ α`. -/
  lang : Set α

namespace ParameterizedLanguage

variable {α : Type}

/-- `(L, κ)` has a polynomial kernelization. -/
@[expose] def HasPolyKernel (P : ParameterizedLanguage α) : Prop :=
  Cslib.Complexity.HasPolyKernel P.enc P.param P.lang

/-- `(L, κ)` has a polynomial compression. -/
@[expose] def HasPolyCompression (P : ParameterizedLanguage α) : Prop :=
  Cslib.Complexity.HasPolyCompression P.enc P.param P.lang

/-- `(L, κ)` has a polynomial-cost oracle communication protocol. -/
@[expose] def HasPolyOracleProtocol (P : ParameterizedLanguage α) : Prop :=
  Cslib.Complexity.HasPolyOracleProtocol P.enc P.param P.lang

/-- `(L, κ)` has a kernelization of bit-size and parameter bound `O((κ a + 1) ^ e)`. -/
@[expose] def HasExpKernel (P : ParameterizedLanguage α) (e : ℝ) : Prop :=
  Cslib.Complexity.HasExpKernel P.enc P.param P.lang e

/-- `(L, κ)` has a compression of bit-size `O((κ a + 1) ^ e)`. -/
@[expose] def HasExpCompression (P : ParameterizedLanguage α) (e : ℝ) : Prop :=
  Cslib.Complexity.HasExpCompression P.enc P.param P.lang e

/-- `(L, κ)` has an oracle communication protocol of cost `O((κ a + 1) ^ e)` bits. -/
@[expose] def HasExpOracleProtocol (P : ParameterizedLanguage α) (e : ℝ) : Prop :=
  Cslib.Complexity.HasExpOracleProtocol P.enc P.param P.lang e

end ParameterizedLanguage

/-- `VertexCover` parameterized by the number of distinct declared vertices `|V|`. -/
@[expose] def vertexCoverByVertices : ParameterizedLanguage VertexCoverInstance :=
  ⟨encVertexCoverInstance, fun x => x.graph.distinctVertices.length, VertexCover⟩

/-- `VertexCover` parameterized by the cover-size target `k`. -/
@[expose] def vertexCoverByParam : ParameterizedLanguage VertexCoverInstance :=
  ⟨encVertexCoverInstance, fun x => x.k, VertexCover⟩

/-- `IndependentSet` parameterized by the number of distinct declared vertices `|V|`. -/
@[expose] def independentSetByVertices : ParameterizedLanguage IndependentSetInstance :=
  ⟨encIndependentSetInstance, fun x => x.graph.distinctVertices.length, IndependentSet⟩

/-- `KSAT d` parameterized by the number of distinct variables `CNF.numVars`. -/
@[expose] def kSATByVars (d : ℕ) : ParameterizedLanguage (CNF ℕ) :=
  ⟨encCNF, CNF.numVars, KSAT d⟩

/-- `ThreeSAT` parameterized by the number of distinct variables `CNF.numVars`. -/
@[expose] def threeSATByVars : ParameterizedLanguage (CNF ℕ) :=
  ⟨encCNF, CNF.numVars, ThreeSAT⟩

/-- A polynomial-time degree-`d` OR-packing from `(encA, A)` into a parameterized language `Q`
with respect to a polynomial equivalence relation `r`: every nonempty list of pairwise `r`-related
instances maps to a yes-instance of `Q` iff some entry belongs to `A`, and any list of `s ^ d`
(`s ≥ 1`) pairwise `r`-related instances of encoded length `≤ n` maps to an instance of parameter
at most `K * s * (n + 1) ^ E`. -/
structure IsDegreeORPacking {α β : Type} (encA : α ↪ List Bool) (A : Set α)
    (Q : ParameterizedLanguage β) (r : α × α → Bool) (P : List α → β) (d K E : ℕ) : Prop where
  /-- `r` is a polynomial equivalence relation on `(α, encA)`. -/
  polyEquiv : IsPolyEquivalence encA r
  /-- The packing map `P` is computable in polynomial time. -/
  polyTime : ComputableInPolyTime P (encList encA) Q.enc
  /-- OR-preservation on nonempty lists of pairwise `r`-related instances. -/
  mem_iff : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
    (P l ∈ Q.lang ↔ ∃ a ∈ l, a ∈ A)
  /-- Parameter growth bound on `s ^ d` pairwise `r`-related instances of length at most `n`. -/
  param_le : ∀ n s (l : List α), 1 ≤ s → l.length = s ^ d →
    (∀ a ∈ l, (encA a).length ≤ n) → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
    Q.param (P l) ≤ K * s * (n + 1) ^ E

/-- Any degree-`d` OR-packing from an `NP`-hard problem into `Q` rules out `O(k ^ e)` (`e < d`)
oracle communication protocols for `Q` unless `coNP ⊆ NP/poly`. -/
theorem IsDegreeORPacking.coNP_subset_NPPoly_of_expOracleProtocol {α β : Type}
    {encA : α ↪ List Bool} {A : Set α} {Q : ParameterizedLanguage β}
    {r : α × α → Bool} {P : List α → β} {d K E : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : e < d)
    (hA : NPHard encA A) (hPack : IsDegreeORPacking encA A Q r P d K E)
    (hQ : Q.HasExpOracleProtocol e) {γ : Type} (encC : γ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing hd he hA hPack.polyEquiv hPack.polyTime
    hPack.mem_iff hPack.param_le hQ encC

/-- Polynomial-hierarchy collapse `PH = Σ₃` from a degree-`d` OR-packing and an `O(k ^ e)`
(`e < d`) oracle communication protocol. -/
theorem IsDegreeORPacking.PH_eq_SigmaP_three_of_expOracleProtocol {α β : Type}
    {encA : α ↪ List Bool} {A : Set α} {Q : ParameterizedLanguage β}
    {r : α × α → Bool} {P : List α → β} {d K E : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : e < d)
    (hA : NPHard encA A) (hPack : IsDegreeORPacking encA A Q r P d K E)
    (hQ : Q.HasExpOracleProtocol e) {γ : Type} (encC : γ ↪ List Bool) :
    PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (hPack.coNP_subset_NPPoly_of_expOracleProtocol hd he hA hQ)

private theorem head_distinctVertices_le_of_len {l : List IndependentSetInstance} {n : ℕ}
    (hl : l ≠ []) (hlen : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (l.headD default).graph.distinctVertices.length ≤ n := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have h1 := (l.headD default).graph.length_distinctVertices_le
  have h2 : (encGraph (l.headD default).graph).length ≤
      (encIndependentSetInstance (l.headD default)).length := by
    rw [encIndependentSetInstance_apply]
    exact length_le_encPair_left encGraph encNat ((l.headD default).graph, (l.headD default).m)
  exact (h1.trans h2).trans (hlen _ hx₀)

/-- `packVertexCover` is a degree-`2` OR-packing from `IndependentSet` into
`vertexCoverByParam`. -/
theorem isDegreeORPacking_packVertexCover_param :
    IsDegreeORPacking encIndependentSetInstance IndependentSet vertexCoverByParam
      indepSetEquiv packVertexCover 2 3 2 := by
  refine ⟨isPolyEquivalence_indepSetEquiv, computableInPolyTime_packVertexCover,
    fun l hl hrel => packVertexCover_mem_iff hl hrel, fun n s l hs hlen hl _ => ?_⟩
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_len hlne hl
  have hk := packVertexCover_k_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hk
  have h1 : 1 ≤ s * (n + 1) ^ 2 := Nat.mul_pos hs (Nat.one_le_pow 2 _ (Nat.succ_pos n))
  have h2 : 2 * s * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 ≤
      2 * s * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have h3 : 2 * s * (n + 1) ^ 2 + 1 ≤ 3 * s * (n + 1) ^ 2 := by
    calc 2 * s * (n + 1) ^ 2 + 1
        ≤ 2 * s * (n + 1) ^ 2 + s * (n + 1) ^ 2 := Nat.add_le_add_left h1 _
      _ = (2 * s + s) * (n + 1) ^ 2 := (Nat.add_mul (2 * s) s _).symm
      _ = 3 * s * (n + 1) ^ 2 := by rw [show 2 * s + s = 3 * s by omega]
  exact hk.trans ((Nat.add_le_add_right h2 1).trans h3)

/-- `packKSAT d` (`d ≥ 3`) is a degree-`d` OR-packing from `IndependentSet` into `kSATByVars d`. -/
theorem isDegreeORPacking_packKSAT {d : ℕ} (hd : 3 ≤ d) :
    IsDegreeORPacking encIndependentSetInstance IndependentSet (kSATByVars d)
      indepSetEquiv (packKSAT d) d (3 * d + 4) 2 := by
  refine ⟨isPolyEquivalence_indepSetEquiv, computableInPolyTime_packKSAT d,
    fun l hl hrel => packKSAT_mem_iff hd hl hrel, fun n s l hs hlen hl _ => ?_⟩
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_len hlne hl
  have hV := packKSAT_numVars_le hd l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hV
  exact hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2))

/-! ### Contrapositive lower bounds under `coNP ⊄ NP/poly` and `PH ≠ Σ₃` -/

section Contrapositives

variable {γ : Type} {encC : γ ↪ List Bool}

/-- If `PH ≠ Σ₃`, no target of an OR-cross-composition from an `NP`-hard problem has an oracle
communication protocol of polynomial bit-cost. -/
theorem not_hasPolyOracleProtocol_of_orCrossComposes_of_PH_ne_SigmaP_three
    {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {κ : β → ℕ} {B : Set β}
    (hPH : PH encC ≠ SigmaP 3 encC) (hA : NPHard enc A) (hAB : ORCrossComposes enc A encB κ B) :
    ¬ HasPolyOracleProtocol encB κ B :=
  fun hB => hPH (PH_eq_SigmaP_three_of_orCrossComposes_oracleProtocol hA hAB hB encC)

/-- If `coNP ⊄ NP/poly`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit oracle communication protocol
for any real `e < d`. -/
theorem not_hasExpOracleProtocol_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ (kSATByVars d).HasExpOracleProtocol e :=
  fun hP => h (coNP_subset_NPPoly_of_expOracleProtocol_KSAT hd he hP encC)

/-- If `coNP ⊄ NP/poly`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit compression for any `e < d`. -/
theorem not_hasExpCompression_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ (kSATByVars d).HasExpCompression e :=
  fun hC => h (coNP_subset_NPPoly_of_expCompression_KSAT hd he hC encC)

/-- If `coNP ⊄ NP/poly`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit kernelization for `e < d`. -/
theorem not_hasExpKernel_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ (kSATByVars d).HasExpKernel e :=
  fun hK => h (coNP_subset_NPPoly_of_expKernel_KSAT hd he hK encC)

/-- If `PH ≠ Σ₃`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit oracle communication protocol for any
real `e < d`. -/
theorem not_hasExpOracleProtocol_KSAT_of_PH_ne_SigmaP_three {d : ℕ} (hd : 3 ≤ d) {e : ℝ}
    (he : e < d) (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ (kSATByVars d).HasExpOracleProtocol e :=
  fun hP => hPH (PH_eq_SigmaP_three_of_expOracleProtocol_KSAT hd he hP encC)

/-- If `PH ≠ Σ₃`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit compression for any `e < d`. -/
theorem not_hasExpCompression_KSAT_of_PH_ne_SigmaP_three {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ (kSATByVars d).HasExpCompression e :=
  fun hC => hPH (PH_eq_SigmaP_three_of_expCompression_KSAT hd he hC encC)

/-- If `PH ≠ Σ₃`, `KSAT d` (`d ≥ 3`) has no `O(n ^ e)`-bit kernelization for any `e < d`. -/
theorem not_hasExpKernel_KSAT_of_PH_ne_SigmaP_three {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ (kSATByVars d).HasExpKernel e :=
  fun hK => hPH (PH_eq_SigmaP_three_of_expKernel_KSAT hd he hK encC)

/-- If `coNP ⊄ NP/poly`, `ThreeSAT` has no `O(n ^ e)`-bit oracle protocol for any `e < 3`. -/
theorem not_hasExpOracleProtocol_ThreeSAT {e : ℝ} (he : e < 3) (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ threeSATByVars.HasExpOracleProtocol e :=
  fun hP => h (coNP_subset_NPPoly_of_expOracleProtocol_ThreeSAT he hP encC)

/-- If `coNP ⊄ NP/poly`, `ThreeSAT` has no `O(n ^ e)`-bit compression for any `e < 3`. -/
theorem not_hasExpCompression_ThreeSAT {e : ℝ} (he : e < 3) (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ threeSATByVars.HasExpCompression e :=
  fun hC => h (coNP_subset_NPPoly_of_expCompression_ThreeSAT he hC encC)

/-- If `coNP ⊄ NP/poly`, `ThreeSAT` has no `O(n ^ e)`-bit kernelization for any `e < 3`. -/
theorem not_hasExpKernel_ThreeSAT {e : ℝ} (he : e < 3) (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ threeSATByVars.HasExpKernel e :=
  fun hK => h (coNP_subset_NPPoly_of_expKernel_ThreeSAT he hK encC)

/-- If `coNP ⊄ NP/poly`, `VertexCover` parameterized by `|V|` has no `O(|V| ^ e)`-bit oracle
communication protocol for any real `e < 2`. -/
theorem not_hasExpOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ vertexCoverByVertices.HasExpOracleProtocol e :=
  fun hP => h (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices he hP encC)

/-- If `coNP ⊄ NP/poly`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit oracle
communication protocol for any real `e < 2`. -/
theorem not_hasExpOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ vertexCoverByParam.HasExpOracleProtocol e :=
  fun hP => h (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he hP encC)

/-- If `coNP ⊄ NP/poly`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit compression
for any real `e < 2`. -/
theorem not_hasExpCompression_VertexCover_param {e : ℝ} (he : e < 2)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ vertexCoverByParam.HasExpCompression e :=
  fun hC => h (coNP_subset_NPPoly_of_expCompression_VertexCover_param he hC encC)

/-- If `coNP ⊄ NP/poly`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit kernelization
for any real `e < 2`. -/
theorem not_hasExpKernel_VertexCover_param {e : ℝ} (he : e < 2)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ vertexCoverByParam.HasExpKernel e :=
  fun hK => h (coNP_subset_NPPoly_of_expKernel_VertexCover_param he hK encC)

/-- If `PH ≠ Σ₃`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit oracle communication
protocol for any real `e < 2`. -/
theorem not_hasExpOracleProtocol_VertexCover_param_of_PH_ne_SigmaP_three {e : ℝ} (he : e < 2)
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ vertexCoverByParam.HasExpOracleProtocol e :=
  fun hP => hPH (PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_param he hP encC)

/-- If `PH ≠ Σ₃`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit compression for any
real `e < 2`. -/
theorem not_hasExpCompression_VertexCover_param_of_PH_ne_SigmaP_three {e : ℝ} (he : e < 2)
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ vertexCoverByParam.HasExpCompression e :=
  fun hC => hPH (PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expCompression_VertexCover_param he hC))

/-- If `PH ≠ Σ₃`, `VertexCover` parameterized by `k` has no `O(k ^ e)`-bit kernelization for any
real `e < 2`. -/
theorem not_hasExpKernel_VertexCover_param_of_PH_ne_SigmaP_three {e : ℝ} (he : e < 2)
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ vertexCoverByParam.HasExpKernel e :=
  fun hK => hPH (PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expKernel_VertexCover_param he hK))

/-- If `coNP ⊄ NP/poly`, `IndependentSet` parameterized by `|V|` has no `O(|V| ^ e)`-bit oracle
communication protocol for any real `e < 2`. -/
theorem not_hasExpOracleProtocol_IndependentSet_vertices {e : ℝ} (he : e < 2)
    (h : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ independentSetByVertices.HasExpOracleProtocol e :=
  fun hP => h (coNP_subset_NPPoly_of_expOracleProtocol_IndependentSet_vertices he hP encC)

end Contrapositives

/-! ### Concrete non-vacuity witnesses for the OR-packings -/

section NonVacuity

/-- Two isolated vertices with independent-set target `2` (a yes-instance of `IndependentSet`). -/
private def edgelessPairInst : IndependentSetInstance :=
  ⟨⟨[0, 1], []⟩, 2⟩

/-- A single edge on two vertices with independent-set target `2` (a no-instance of
`IndependentSet`). -/
private def edgePairInst : IndependentSetInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 2⟩

private theorem edgelessPairInst_mem_IndependentSet : edgelessPairInst ∈ IndependentSet := by
  rw [mem_IndependentSet_iff_exists_fin]
  have hd : edgelessPairInst.graph.distinctVertices = [0, 1] := by decide
  refine ⟨fun a => a.1, fun a => by rw [hd]; exact a.2, fun _ _ h => Fin.ext h, ?_⟩
  rw [hd]
  decide

private theorem edgePairInst_not_mem_IndependentSet : edgePairInst ∉ IndependentSet := by
  intro h
  rw [mem_IndependentSet_iff_exists_fin] at h
  obtain ⟨f, hlt, hinj, hnonadj⟩ := h
  have hd : edgePairInst.graph.distinctVertices = [0, 1] := by decide
  rw [hd] at hlt hnonadj
  let i0 : Fin edgePairInst.m := ⟨0, by decide⟩
  let i1 : Fin edgePairInst.m := ⟨1, by decide⟩
  have h0 : f i0 < 2 := hlt i0
  have h1 : f i1 < 2 := hlt i1
  have hne : f i0 ≠ f i1 := fun heq => absurd (hinj heq) (by decide)
  have hna := hnonadj i0 i1 (by decide)
  have hcases : (f i0 = 0 ∧ f i1 = 1) ∨ (f i0 = 1 ∧ f i1 = 0) := by omega
  rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · rw [h0', h1'] at hna; exact absurd hna (by decide)
  · rw [h0', h1'] at hna; exact absurd hna (by decide)

private theorem indepSetEquiv_pair_yes_no :
    ∀ x ∈ [edgePairInst, edgelessPairInst], ∀ y ∈ [edgePairInst, edgelessPairInst],
      indepSetEquiv (x, y) = true := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem indepSetEquiv_pair_no_no :
    ∀ x ∈ [edgePairInst, edgePairInst], ∀ y ∈ [edgePairInst, edgePairInst],
      indepSetEquiv (x, y) = true := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Concrete non-vacuity witness: `packVertexCover` maps a mixed yes/no pair to a yes-instance of
`VertexCover`, and a no/no pair to a no-instance of `VertexCover`. -/
theorem packVertexCover_nonvacuous :
    packVertexCover [⟨⟨[0, 1], [(0, 1)]⟩, 2⟩, ⟨⟨[0, 1], []⟩, 2⟩] ∈ VertexCover ∧
      packVertexCover [⟨⟨[0, 1], [(0, 1)]⟩, 2⟩, ⟨⟨[0, 1], [(0, 1)]⟩, 2⟩] ∉ VertexCover := by
  change packVertexCover [edgePairInst, edgelessPairInst] ∈ VertexCover ∧
    packVertexCover [edgePairInst, edgePairInst] ∉ VertexCover
  constructor
  · rw [packVertexCover_mem_iff (by simp) indepSetEquiv_pair_yes_no]
    exact ⟨edgelessPairInst, by simp, edgelessPairInst_mem_IndependentSet⟩
  · rw [packVertexCover_mem_iff (by simp) indepSetEquiv_pair_no_no]
    rintro ⟨x, hx, hxInd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact edgePairInst_not_mem_IndependentSet hxInd

/-- Concrete non-vacuity witness: `packKSAT 3` maps a mixed yes/no pair to a yes-instance of
`ThreeSAT`, and a no/no pair to a no-instance of `ThreeSAT`. -/
theorem packKSAT_three_nonvacuous :
    packKSAT 3 [⟨⟨[0, 1], [(0, 1)]⟩, 2⟩, ⟨⟨[0, 1], []⟩, 2⟩] ∈ ThreeSAT ∧
      packKSAT 3 [⟨⟨[0, 1], [(0, 1)]⟩, 2⟩, ⟨⟨[0, 1], [(0, 1)]⟩, 2⟩] ∉ ThreeSAT := by
  change packKSAT 3 [edgePairInst, edgelessPairInst] ∈ KSAT 3 ∧
    packKSAT 3 [edgePairInst, edgePairInst] ∉ KSAT 3
  constructor
  · rw [packKSAT_mem_iff le_rfl (by simp) indepSetEquiv_pair_yes_no]
    exact ⟨edgelessPairInst, by simp, edgelessPairInst_mem_IndependentSet⟩
  · rw [packKSAT_mem_iff le_rfl (by simp) indepSetEquiv_pair_no_no]
    rintro ⟨x, hx, hxInd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact edgePairInst_not_mem_IndependentSet hxInd

end NonVacuity

end Cslib.Complexity
