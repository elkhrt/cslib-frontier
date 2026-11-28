module

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix-tree entropy bounds and zero-error constant-information-cost equality

This module develops leaf-depth entropy bounds, sequential protocol composition with conditional
entropy chain rules, and a zero-error public-coin two-party equality protocol with constant
expected transcript entropy on finite domains:

- Prefix-tree leaf depth (`protoLeafDepth`, `protoRunDepth`), Kraft equality (`kraft_sum_eq_one`,
  `kraftPMF`), and expected-depth upper bounds on conditional transcript entropy
  (`entropy_map_leaf_right_le`, `entropy_map_leaf_left_le`).
- Sequential two-party protocol combinators (`seqMap`, `seqBind`, `seqPair`, `seqRunList`)
  together with exact conditional transcript-entropy chain rules and subadditivity inequalities.
- A zero-error public-coin protocol deciding equality on `Fin n` (`eqProto`, `run_eqProto`) whose
  expected root-to-leaf transcript depth and expected conditional transcript entropy on each side
  are at most `6` bits under every input distribution (`expected_runDepth_eqProto_le`,
  `expected_entropy_eqProto_right`, `expected_entropy_eqProto_left`).
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ## Prefix-tree Kraft entropy bound and sequential composition -/

section PrefixTree

variable {X Y Z W : Type*}

/-- Depth (number of communicated bits) of leaf `ℓ` in a deterministic two-party protocol `p`. -/
def protoLeafDepth : ∀ (p : Protocol X Y Z), Fin p.leafCount → ℕ
  | .output _, _ => 0
  | .alice _ p₀ p₁, ℓ =>
      Fin.append (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) ℓ
  | .bob _ p₀ p₁, ℓ =>
      Fin.append (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) ℓ

/-- Number of bits communicated by `p` on input pair `(x, y)`. -/
def protoRunDepth (p : Protocol X Y Z) (x : X) (y : Y) : ℕ :=
  protoLeafDepth p (p.leaf x y)

@[simp] theorem protoRunDepth_output (z : Z) (x : X) (y : Y) :
    protoRunDepth (.output z : Protocol X Y Z) x y = 0 := by
  rw [protoRunDepth, protoLeafDepth]

@[simp] theorem protoRunDepth_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    protoRunDepth (.alice send p₀ p₁) x y =
      cond (send x) (protoRunDepth p₁ x y) (protoRunDepth p₀ x y) + 1 := by
  unfold protoRunDepth
  rw [Protocol.leaf_alice]
  cases send x
  · exact Fin.append_left (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) _
  · exact Fin.append_right (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) _

@[simp] theorem protoRunDepth_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    protoRunDepth (.bob send p₀ p₁) x y =
      cond (send y) (protoRunDepth p₁ x y) (protoRunDepth p₀ x y) + 1 := by
  unfold protoRunDepth
  rw [Protocol.leaf_bob]
  cases send y
  · exact Fin.append_left (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) _
  · exact Fin.append_right (fun i ↦ protoLeafDepth p₀ i + 1) (fun i ↦ protoLeafDepth p₁ i + 1) _

/-- Kraft equality for every finite binary protocol tree: `∑ ℓ, 2^(-depth(ℓ)) = 1`. -/
theorem kraft_sum_eq_one (p : Protocol X Y Z) :
    ∑ ℓ : Fin p.leafCount, (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p ℓ) = 1 := by
  induction p with
  | output z =>
    have h1 : (Protocol.output z : Protocol X Y Z).leafCount = 1 := rfl
    simp only [protoLeafDepth, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      h1, nsmul_eq_mul, Nat.cast_one, mul_one]
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hsplit :
        (∑ ℓ : Fin (Protocol.alice send p₀ p₁).leafCount,
            (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth (.alice send p₀ p₁) ℓ)) =
          (∑ i : Fin p₀.leafCount, (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p₀ i + 1)) +
          (∑ i : Fin p₁.leafCount, (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p₁ i + 1)) := by
      change (∑ ℓ : Fin (p₀.leafCount + p₁.leafCount),
          (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth (.alice send p₀ p₁) ℓ)) = _
      rw [Fin.sum_univ_add]
      simp only [protoLeafDepth, Fin.append_left, Fin.append_right]
    rw [hsplit]
    simp_rw [pow_succ, ← Finset.sum_mul, ih₀, ih₁, one_mul]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hsplit :
        (∑ ℓ : Fin (Protocol.bob send p₀ p₁).leafCount,
            (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth (.bob send p₀ p₁) ℓ)) =
          (∑ i : Fin p₀.leafCount, (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p₀ i + 1)) +
          (∑ i : Fin p₁.leafCount, (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p₁ i + 1)) := by
      change (∑ ℓ : Fin (p₀.leafCount + p₁.leafCount),
          (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth (.bob send p₀ p₁) ℓ)) = _
      rw [Fin.sum_univ_add]
      simp only [protoLeafDepth, Fin.append_left, Fin.append_right]
    rw [hsplit]
    simp_rw [pow_succ, ← Finset.sum_mul, ih₀, ih₁, one_mul]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

/-- Kraft distribution on the leaves of `p`: assigns mass `2^(-depth(ℓ))` to leaf `ℓ`. -/
noncomputable def kraftPMF (p : Protocol X Y Z) : PMF (Fin p.leafCount) :=
  PMF.ofFintype (fun ℓ ↦ (2⁻¹ : ℝ≥0∞) ^ (protoLeafDepth p ℓ)) (kraft_sum_eq_one p)

/-- Surprisal of leaf `ℓ` under `kraftPMF p` equals `protoLeafDepth p ℓ`. -/
theorem surprisal_kraftPMF (p : Protocol X Y Z) (ℓ : Fin p.leafCount) :
    surprisal (kraftPMF p) ℓ = (protoLeafDepth p ℓ : ℝ) := by
  unfold surprisal kraftPMF
  simp only [PMF.ofFintype_apply, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  ring

/-- Prefix-tree entropy bound (right-fixed): for any distribution `ν` on `X` and fixed `y`,
`H(p.leaf X y) ≤ E_{x ~ ν}[protoRunDepth p x y]`. -/
theorem entropy_map_leaf_right_le [Fintype X] (p : Protocol X Y Z) (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ p.leaf x y) ≤
      ∑ x : X, (ν x).toReal * (protoRunDepth p x y : ℝ) := by
  have hsupp : (ν.map fun x ↦ p.leaf x y).support ⊆ (kraftPMF p).support := by
    intro ℓ _
    rw [PMF.mem_support_iff, kraftPMF, PMF.ofFintype_apply]
    exact pow_ne_zero _ (by simp)
  calc entropy (ν.map fun x ↦ p.leaf x y)
      ≤ ∑ ℓ : Fin p.leafCount,
          ((ν.map fun x ↦ p.leaf x y) ℓ).toReal * surprisal (kraftPMF p) ℓ :=
        entropy_le_sum_mul_surprisal hsupp
    _ = ∑ x : X, (ν x).toReal * surprisal (kraftPMF p) (p.leaf x y) :=
        sum_map_mul ν (fun x ↦ p.leaf x y) (surprisal (kraftPMF p))
    _ = ∑ x : X, (ν x).toReal * (protoRunDepth p x y : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [surprisal_kraftPMF, protoRunDepth]

/-- Prefix-tree entropy bound (left-fixed): for any fixed `x` and distribution `ν` on `Y`,
`H(p.leaf x Y) ≤ E_{y ~ ν}[protoRunDepth p x y]`. -/
theorem entropy_map_leaf_left_le [Fintype Y] (p : Protocol X Y Z) (x : X) (ν : PMF Y) :
    entropy (ν.map fun y ↦ p.leaf x y) ≤
      ∑ y : Y, (ν y).toReal * (protoRunDepth p x y : ℝ) := by
  have hsupp : (ν.map fun y ↦ p.leaf x y).support ⊆ (kraftPMF p).support := by
    intro ℓ _
    rw [PMF.mem_support_iff, kraftPMF, PMF.ofFintype_apply]
    exact pow_ne_zero _ (by simp)
  calc entropy (ν.map fun y ↦ p.leaf x y)
      ≤ ∑ ℓ : Fin p.leafCount,
          ((ν.map fun y ↦ p.leaf x y) ℓ).toReal * surprisal (kraftPMF p) ℓ :=
        entropy_le_sum_mul_surprisal hsupp
    _ = ∑ y : Y, (ν y).toReal * surprisal (kraftPMF p) (p.leaf x y) :=
        sum_map_mul ν (fun y ↦ p.leaf x y) (surprisal (kraftPMF p))
    _ = ∑ y : Y, (ν y).toReal * (protoRunDepth p x y : ℝ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [surprisal_kraftPMF, protoRunDepth]

/-- Post-compose outputs of a two-party protocol without changing its tree shape. -/
def seqMap (f : Z → W) : Protocol X Y Z → Protocol X Y W
  | .output z => .output (f z)
  | .alice s p₀ p₁ => .alice s (seqMap f p₀) (seqMap f p₁)
  | .bob s p₀ p₁ => .bob s (seqMap f p₀) (seqMap f p₁)

@[simp] theorem run_seqMap (f : Z → W) (p : Protocol X Y Z) (x : X) (y : Y) :
    (seqMap f p).run x y = f (p.run x y) := by
  induction p with
  | output _ => rfl
  | alice s _ _ ih₀ ih₁ => cases h : s x <;> simp [seqMap, h, ih₀, ih₁]
  | bob s _ _ ih₀ ih₁ => cases h : s y <;> simp [seqMap, h, ih₀, ih₁]

@[simp] theorem depth_seqMap (f : Z → W) (p : Protocol X Y Z) :
    (seqMap f p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [seqMap, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [seqMap, ih₀, ih₁]

@[simp] theorem leafCount_seqMap (f : Z → W) (p : Protocol X Y Z) :
    (seqMap f p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [seqMap, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [seqMap, ih₀, ih₁]

/-- `seqMap` preserves the transcript leaf up to `Fin.cast`. -/
theorem leaf_seqMap_val (f : Z → W) (p : Protocol X Y Z) (x : X) (y : Y) :
    ((seqMap f p).leaf x y).val = (p.leaf x y).val := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [seqMap, Protocol.leaf_alice]
    cases s x <;> simp [ih₀, ih₁, leafCount_seqMap]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [seqMap, Protocol.leaf_bob]
    cases s y <;> simp [ih₀, ih₁, leafCount_seqMap]

theorem entropy_map_leaf_seqMap_right (f : Z → W) (p : Protocol X Y Z)
    (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ (seqMap f p).leaf x y) = entropy (ν.map fun x ↦ p.leaf x y) :=
  entropy_map_eq_of_comp ν (e := Fin.cast (leafCount_seqMap f p).symm)
    (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    fun x _ ↦ Fin.ext (by simpa using leaf_seqMap_val f p x y)

theorem entropy_map_leaf_seqMap_left (f : Z → W) (p : Protocol X Y Z)
    (x : X) (ν : PMF Y) :
    entropy (ν.map fun y ↦ (seqMap f p).leaf x y) = entropy (ν.map fun y ↦ p.leaf x y) :=
  entropy_map_eq_of_comp ν (e := Fin.cast (leafCount_seqMap f p).symm)
    (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    fun y _ ↦ Fin.ext (by simpa using leaf_seqMap_val f p x y)

/-- Sequential composition of two-party protocols. -/
def seqBind : Protocol X Y Z → (Z → Protocol X Y W) → Protocol X Y W
  | .output z, cont => cont z
  | .alice s p₀ p₁, cont => .alice s (seqBind p₀ cont) (seqBind p₁ cont)
  | .bob s p₀ p₁, cont => .bob s (seqBind p₀ cont) (seqBind p₁ cont)

@[simp] theorem run_seqBind (p : Protocol X Y Z) (cont : Z → Protocol X Y W) (x : X) (y : Y) :
    (seqBind p cont).run x y = (cont (p.run x y)).run x y := by
  induction p with
  | output _ => rfl
  | alice s _ _ ih₀ ih₁ => cases h : s x <;> simp [seqBind, h, ih₀, ih₁]
  | bob s _ _ ih₀ ih₁ => cases h : s y <;> simp [seqBind, h, ih₀, ih₁]

theorem depth_seqBind_le (p : Protocol X Y Z) (cont : Z → Protocol X Y W) (d : ℕ)
    (hd : ∀ z, (cont z).depth ≤ d) :
    (seqBind p cont).depth ≤ p.depth + d := by
  induction p with
  | output z => simp [seqBind, hd z]
  | alice _ _ _ ih₀ ih₁ => simp only [seqBind, Protocol.depth_alice]; omega
  | bob _ _ _ ih₀ ih₁ => simp only [seqBind, Protocol.depth_bob]; omega

private theorem fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) (y : Fin b) (hv : x.val = y.val) :
    HEq (x.cast h) y := by
  subst h
  exact heq_of_eq (Fin.ext hv)

/-- Bijection between leaves of `seqBind p cont` and dependent leaf pairs
`Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount`. -/
def bindLeafToSigma :
    ∀ (p : Protocol X Y Z) (cont : Z → Protocol X Y W),
      Fin (seqBind p cont).leafCount →
        Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount
  | .output _, _, ℓ => ⟨⟨0, Nat.one_pos⟩, ℓ⟩
  | .alice s p₀ p₁, cont, ℓ =>
      Fin.append
        (fun i ↦
          let q := bindLeafToSigma p₀ cont i
          ⟨Fin.castAdd p₁.leafCount q.1,
            q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
              (Protocol.leafOutput_alice_castAdd s p₀ p₁ q.1).symm)⟩)
        (fun i ↦
          let q := bindLeafToSigma p₁ cont i
          ⟨Fin.natAdd p₀.leafCount q.1,
            q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
              (Protocol.leafOutput_alice_natAdd s p₀ p₁ q.1).symm)⟩)
        ℓ
  | .bob s p₀ p₁, cont, ℓ =>
      Fin.append
        (fun i ↦
          let q := bindLeafToSigma p₀ cont i
          ⟨Fin.castAdd p₁.leafCount q.1,
            q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
              (Protocol.leafOutput_bob_castAdd s p₀ p₁ q.1).symm)⟩)
        (fun i ↦
          let q := bindLeafToSigma p₁ cont i
          ⟨Fin.natAdd p₀.leafCount q.1,
            q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
              (Protocol.leafOutput_bob_natAdd s p₀ p₁ q.1).symm)⟩)
        ℓ

private theorem bindLeafToSigma_alice_castAdd (s : X → Bool) (p₀ p₁ : Protocol X Y Z)
    (cont : Z → Protocol X Y W) (i : Fin (seqBind p₀ cont).leafCount) :
    bindLeafToSigma (.alice s p₀ p₁) cont (Fin.castAdd (seqBind p₁ cont).leafCount i) =
      let q := bindLeafToSigma p₀ cont i
      ⟨Fin.castAdd p₁.leafCount q.1,
        q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
          (Protocol.leafOutput_alice_castAdd s p₀ p₁ q.1).symm)⟩ :=
  Fin.append_left _ _ i

private theorem bindLeafToSigma_alice_natAdd (s : X → Bool) (p₀ p₁ : Protocol X Y Z)
    (cont : Z → Protocol X Y W) (i : Fin (seqBind p₁ cont).leafCount) :
    bindLeafToSigma (.alice s p₀ p₁) cont (Fin.natAdd (seqBind p₀ cont).leafCount i) =
      let q := bindLeafToSigma p₁ cont i
      ⟨Fin.natAdd p₀.leafCount q.1,
        q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
          (Protocol.leafOutput_alice_natAdd s p₀ p₁ q.1).symm)⟩ :=
  Fin.append_right _ _ i

private theorem bindLeafToSigma_bob_castAdd (s : Y → Bool) (p₀ p₁ : Protocol X Y Z)
    (cont : Z → Protocol X Y W) (i : Fin (seqBind p₀ cont).leafCount) :
    bindLeafToSigma (.bob s p₀ p₁) cont (Fin.castAdd (seqBind p₁ cont).leafCount i) =
      let q := bindLeafToSigma p₀ cont i
      ⟨Fin.castAdd p₁.leafCount q.1,
        q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
          (Protocol.leafOutput_bob_castAdd s p₀ p₁ q.1).symm)⟩ :=
  Fin.append_left _ _ i

private theorem bindLeafToSigma_bob_natAdd (s : Y → Bool) (p₀ p₁ : Protocol X Y Z)
    (cont : Z → Protocol X Y W) (i : Fin (seqBind p₁ cont).leafCount) :
    bindLeafToSigma (.bob s p₀ p₁) cont (Fin.natAdd (seqBind p₀ cont).leafCount i) =
      let q := bindLeafToSigma p₁ cont i
      ⟨Fin.natAdd p₀.leafCount q.1,
        q.2.cast (congrArg (fun z ↦ (cont z).leafCount)
          (Protocol.leafOutput_bob_natAdd s p₀ p₁ q.1).symm)⟩ :=
  Fin.append_right _ _ i

theorem bindLeafToSigma_injective (p : Protocol X Y Z) (cont : Z → Protocol X Y W) :
    Function.Injective (bindLeafToSigma p cont) := by
  induction p with
  | output _ =>
    intro a b h
    cases h
    rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    intro a b h
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a h
    · intro h'
      rw [bindLeafToSigma_alice_castAdd, bindLeafToSigma_alice_castAdd] at h'
      have h1 : (bindLeafToSigma p₀ cont i).1 = (bindLeafToSigma p₀ cont j).1 :=
        Fin.castAdd_injective _ _ (congrArg Sigma.fst h')
      have hsig : bindLeafToSigma p₀ cont i = bindLeafToSigma p₀ cont j := by
        cases hq1 : bindLeafToSigma p₀ cont i
        cases hq2 : bindLeafToSigma p₀ cont j
        rw [hq1, hq2] at h1 h'
        dsimp only at h1 h'
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h').2
        congr 1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact congrArg (Fin.castAdd _) (ih₀ hsig)
    · intro h'
      rw [bindLeafToSigma_alice_castAdd, bindLeafToSigma_alice_natAdd] at h'
      have hv := congrArg Fin.val (congrArg Sigma.fst h')
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · intro h'
      rw [bindLeafToSigma_alice_natAdd, bindLeafToSigma_alice_castAdd] at h'
      have hv := congrArg Fin.val (congrArg Sigma.fst h')
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    · intro h'
      rw [bindLeafToSigma_alice_natAdd, bindLeafToSigma_alice_natAdd] at h'
      have h1 : (bindLeafToSigma p₁ cont i).1 = (bindLeafToSigma p₁ cont j).1 :=
        Fin.natAdd_injective _ _ (congrArg Sigma.fst h')
      have hsig : bindLeafToSigma p₁ cont i = bindLeafToSigma p₁ cont j := by
        cases hq1 : bindLeafToSigma p₁ cont i
        cases hq2 : bindLeafToSigma p₁ cont j
        rw [hq1, hq2] at h1 h'
        dsimp only at h1 h'
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h').2
        congr 1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact congrArg (Fin.natAdd _) (ih₁ hsig)
  | bob s p₀ p₁ ih₀ ih₁ =>
    intro a b h
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a h
    · intro h'
      rw [bindLeafToSigma_bob_castAdd, bindLeafToSigma_bob_castAdd] at h'
      have h1 : (bindLeafToSigma p₀ cont i).1 = (bindLeafToSigma p₀ cont j).1 :=
        Fin.castAdd_injective _ _ (congrArg Sigma.fst h')
      have hsig : bindLeafToSigma p₀ cont i = bindLeafToSigma p₀ cont j := by
        cases hq1 : bindLeafToSigma p₀ cont i
        cases hq2 : bindLeafToSigma p₀ cont j
        rw [hq1, hq2] at h1 h'
        dsimp only at h1 h'
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h').2
        congr 1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact congrArg (Fin.castAdd _) (ih₀ hsig)
    · intro h'
      rw [bindLeafToSigma_bob_castAdd, bindLeafToSigma_bob_natAdd] at h'
      have hv := congrArg Fin.val (congrArg Sigma.fst h')
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · intro h'
      rw [bindLeafToSigma_bob_natAdd, bindLeafToSigma_bob_castAdd] at h'
      have hv := congrArg Fin.val (congrArg Sigma.fst h')
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    · intro h'
      rw [bindLeafToSigma_bob_natAdd, bindLeafToSigma_bob_natAdd] at h'
      have h1 : (bindLeafToSigma p₁ cont i).1 = (bindLeafToSigma p₁ cont j).1 :=
        Fin.natAdd_injective _ _ (congrArg Sigma.fst h')
      have hsig : bindLeafToSigma p₁ cont i = bindLeafToSigma p₁ cont j := by
        cases hq1 : bindLeafToSigma p₁ cont i
        cases hq2 : bindLeafToSigma p₁ cont j
        rw [hq1, hq2] at h1 h'
        dsimp only at h1 h'
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h').2
        congr 1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact congrArg (Fin.natAdd _) (ih₁ hsig)

private theorem fin_cast_leaf_heq {X Y Z W : Type*} {cont : Z → Protocol X Y W} {x : X} {y : Y}
    {z₁ z₂ : Z} (hz : z₁ = z₂) :
    HEq (((cont z₁).leaf x y).cast (congrArg (fun z ↦ (cont z).leafCount) hz))
      ((cont z₂).leaf x y) := by
  subst hz; exact HEq.rfl

theorem bindLeafToSigma_leaf (p : Protocol X Y Z) (cont : Z → Protocol X Y W) (x : X) (y : Y) :
    bindLeafToSigma p cont ((seqBind p cont).leaf x y) =
      ⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [seqBind, Protocol.leaf_alice]
    cases s x
    · simp only [Bool.cond_false]
      rw [bindLeafToSigma_alice_castAdd, ih₀]
      exact Sigma.ext rfl
        (fin_cast_leaf_heq (Protocol.leafOutput_alice_castAdd s p₀ p₁ (p₀.leaf x y)).symm)
    · simp only [Bool.cond_true]
      rw [bindLeafToSigma_alice_natAdd, ih₁]
      exact Sigma.ext rfl
        (fin_cast_leaf_heq (Protocol.leafOutput_alice_natAdd s p₀ p₁ (p₁.leaf x y)).symm)
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [seqBind, Protocol.leaf_bob]
    cases s y
    · simp only [Bool.cond_false]
      rw [bindLeafToSigma_bob_castAdd, ih₀]
      exact Sigma.ext rfl
        (fin_cast_leaf_heq (Protocol.leafOutput_bob_castAdd s p₀ p₁ (p₀.leaf x y)).symm)
    · simp only [Bool.cond_true]
      rw [bindLeafToSigma_bob_natAdd, ih₁]
      exact Sigma.ext rfl
        (fin_cast_leaf_heq (Protocol.leafOutput_bob_natAdd s p₀ p₁ (p₁.leaf x y)).symm)

/-- Entropy chain rule for `seqBind` (right-fixed):
`H((seqBind p cont).leaf X y) = H(p.leaf X y) + ∑ ℓ, Pr[ℓ] · H((cont (out ℓ)).leaf X y | ℓ)`. -/
theorem entropy_map_leaf_seqBind_right (p : Protocol X Y Z) (cont : Z → Protocol X Y W)
    (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ (seqBind p cont).leaf x y) =
      entropy (ν.map fun x ↦ p.leaf x y) +
        ∑ ℓ : Fin p.leafCount,
          ((ν.map fun x ↦ p.leaf x y) ℓ).toReal *
            entropy ((conditionalSnd (ν.map fun x ↦ (p.leaf x y, x)) ℓ).map
              fun x ↦ (cont (p.leafOutput ℓ)).leaf x y) := by
  have h1 : entropy (ν.map fun x ↦ (seqBind p cont).leaf x y) =
      entropy (ν.map fun x ↦
        (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
          Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) :=
    (entropy_map_eq_of_comp ν (bindLeafToSigma_injective p cont)
      fun x _ ↦ (bindLeafToSigma_leaf p cont x y).symm).symm
  rw [h1]
  have hbind : (ν.map fun x ↦
        (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
          Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) =
      (ν.map fun x ↦ p.leaf x y).bind fun ℓ ↦
        ((conditionalSnd (ν.map fun x ↦ (p.leaf x y, x)) ℓ).map
          fun x ↦ (cont (p.leafOutput ℓ)).leaf x y).map (Sigma.mk ℓ) := by
    have hsplit := bind_conditionalSnd (ν.map fun x ↦ (p.leaf x y, x))
    rw [map_fst_map_prodMk] at hsplit
    have hmap : (ν.map fun x ↦
          (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
            Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) =
        (ν.map fun x ↦ (p.leaf x y, x)).map fun q ↦
          (⟨q.1, (cont (p.leafOutput q.1)).leaf q.2 y⟩ :
            Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount) := by
      rw [PMF.map_comp]; rfl
    conv_lhs => rw [hmap, ← hsplit, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ℓ ↦ ?_)
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hbind, entropy_bind_sigma]

/-- Entropy chain rule for `seqBind` (left-fixed). -/
theorem entropy_map_leaf_seqBind_left (p : Protocol X Y Z) (cont : Z → Protocol X Y W)
    (x : X) (ν : PMF Y) :
    entropy (ν.map fun y ↦ (seqBind p cont).leaf x y) =
      entropy (ν.map fun y ↦ p.leaf x y) +
        ∑ ℓ : Fin p.leafCount,
          ((ν.map fun y ↦ p.leaf x y) ℓ).toReal *
            entropy ((conditionalSnd (ν.map fun y ↦ (p.leaf x y, y)) ℓ).map
              fun y ↦ (cont (p.leafOutput ℓ)).leaf x y) := by
  have h1 : entropy (ν.map fun y ↦ (seqBind p cont).leaf x y) =
      entropy (ν.map fun y ↦
        (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
          Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) :=
    (entropy_map_eq_of_comp ν (bindLeafToSigma_injective p cont)
      fun y _ ↦ (bindLeafToSigma_leaf p cont x y).symm).symm
  rw [h1]
  have hbind : (ν.map fun y ↦
        (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
          Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) =
      (ν.map fun y ↦ p.leaf x y).bind fun ℓ ↦
        ((conditionalSnd (ν.map fun y ↦ (p.leaf x y, y)) ℓ).map
          fun y ↦ (cont (p.leafOutput ℓ)).leaf x y).map (Sigma.mk ℓ) := by
    have hsplit := bind_conditionalSnd (ν.map fun y ↦ (p.leaf x y, y))
    rw [map_fst_map_prodMk] at hsplit
    have hmap : (ν.map fun y ↦
          (⟨p.leaf x y, (cont (p.leafOutput (p.leaf x y))).leaf x y⟩ :
            Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount)) =
        (ν.map fun y ↦ (p.leaf x y, y)).map fun q ↦
          (⟨q.1, (cont (p.leafOutput q.1)).leaf x q.2⟩ :
            Σ ℓ : Fin p.leafCount, Fin (cont (p.leafOutput ℓ)).leafCount) := by
      rw [PMF.map_comp]; rfl
    conv_lhs => rw [hmap, ← hsplit, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ℓ ↦ ?_)
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hbind, entropy_bind_sigma]

/-- Independent sequential pair `seqPair p q`: runs `p` then `q` and outputs `(p.run, q.run)`. -/
def seqPair (p : Protocol X Y Z) (q : Protocol X Y W) : Protocol X Y (Z × W) :=
  seqBind p fun z ↦ seqMap (z, ·) q

@[simp] theorem run_seqPair (p : Protocol X Y Z) (q : Protocol X Y W) (x : X) (y : Y) :
    (seqPair p q).run x y = (p.run x y, q.run x y) := by
  simp [seqPair]

theorem depth_seqPair_le (p : Protocol X Y Z) (q : Protocol X Y W) :
    (seqPair p q).depth ≤ p.depth + q.depth :=
  depth_seqBind_le p _ q.depth fun _ ↦ by simp [depth_seqMap]

/-- Subadditivity of transcript entropy under `seqPair` (right-fixed). -/
theorem entropy_map_leaf_seqPair_right (p : Protocol X Y Z) (q : Protocol X Y W)
    (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ (seqPair p q).leaf x y) ≤
      entropy (ν.map fun x ↦ p.leaf x y) + entropy (ν.map fun x ↦ q.leaf x y) := by
  let e : (Σ ℓ : Fin p.leafCount, Fin (seqMap (p.leafOutput ℓ, ·) q).leafCount) →
      Fin p.leafCount × Fin q.leafCount :=
    fun s ↦ (s.1, Fin.cast (leafCount_seqMap _ q) s.2)
  have he : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [e, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hb⟩
    congr 1
    exact Fin.ext (by simpa using congrArg Fin.val hb)
  have hcomp : entropy (ν.map fun x ↦ (seqPair p q).leaf x y) =
      entropy (ν.map fun x ↦ (p.leaf x y, q.leaf x y)) := by
    have h1 := entropy_map_eq_of_comp ν (he.comp (bindLeafToSigma_injective p _))
      (F := fun x ↦ (seqPair p q).leaf x y) (G := fun x ↦ (p.leaf x y, q.leaf x y))
      fun x _ ↦ by
        simp only [Function.comp_apply, seqPair]
        rw [bindLeafToSigma_leaf]
        exact Prod.ext rfl (Fin.ext (by simpa [e] using (leaf_seqMap_val _ q x y).symm))
    exact h1.symm
  rw [hcomp]
  have hsub := entropy_le_entropy_map_fst_add_entropy_map_snd
    (ν.map fun x ↦ (p.leaf x y, q.leaf x y))
  rw [PMF.map_comp, PMF.map_comp] at hsub
  exact hsub

/-- Subadditivity of transcript entropy under `seqPair` (left-fixed). -/
theorem entropy_map_leaf_seqPair_left (p : Protocol X Y Z) (q : Protocol X Y W)
    (x : X) (ν : PMF Y) :
    entropy (ν.map fun y ↦ (seqPair p q).leaf x y) ≤
      entropy (ν.map fun y ↦ p.leaf x y) + entropy (ν.map fun y ↦ q.leaf x y) := by
  let e : (Σ ℓ : Fin p.leafCount, Fin (seqMap (p.leafOutput ℓ, ·) q).leafCount) →
      Fin p.leafCount × Fin q.leafCount :=
    fun s ↦ (s.1, Fin.cast (leafCount_seqMap _ q) s.2)
  have he : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [e, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hb⟩
    congr 1
    exact Fin.ext (by simpa using congrArg Fin.val hb)
  have hcomp : entropy (ν.map fun y ↦ (seqPair p q).leaf x y) =
      entropy (ν.map fun y ↦ (p.leaf x y, q.leaf x y)) := by
    have h1 := entropy_map_eq_of_comp ν (he.comp (bindLeafToSigma_injective p _))
      (F := fun y ↦ (seqPair p q).leaf x y) (G := fun y ↦ (p.leaf x y, q.leaf x y))
      fun y _ ↦ by
        simp only [Function.comp_apply, seqPair]
        rw [bindLeafToSigma_leaf]
        exact Prod.ext rfl (Fin.ext (by simpa [e] using (leaf_seqMap_val _ q x y).symm))
    exact h1.symm
  rw [hcomp]
  have hsub := entropy_le_entropy_map_fst_add_entropy_map_snd
    (ν.map fun y ↦ (p.leaf x y, q.leaf x y))
  rw [PMF.map_comp, PMF.map_comp] at hsub
  exact hsub

/-- Run a list of Boolean protocols sequentially and collect their outputs. -/
def seqRunList : List (Protocol X Y Bool) → Protocol X Y (List Bool)
  | [] => .output []
  | p :: ps => seqMap (fun q ↦ q.1 :: q.2) (seqPair p (seqRunList ps))

@[simp] theorem run_seqRunList (ps : List (Protocol X Y Bool)) (x : X) (y : Y) :
    (seqRunList ps).run x y = ps.map fun p ↦ p.run x y := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [seqRunList, ih]

theorem entropy_map_leaf_seqRunList_right (ps : List (Protocol X Y Bool))
    (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ (seqRunList ps).leaf x y) ≤
      (ps.map fun p ↦ entropy (ν.map fun x ↦ p.leaf x y)).sum := by
  induction ps with
  | nil =>
    simp only [seqRunList, List.map_nil, List.sum_nil]
    have hsub : (ν.map fun x ↦
        (Protocol.output [] : Protocol X Y (List Bool)).leaf x y).support.Subsingleton := by
      intro a ha b hb
      rw [PMF.mem_support_map_iff] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      rw [Protocol.leaf_output, Protocol.leaf_output]
    have h0 := entropy_eq_zero_of_subsingleton_support _ hsub
    linarith
  | cons p ps ih =>
    simp only [seqRunList, List.map_cons, List.sum_cons]
    rw [entropy_map_leaf_seqMap_right]
    exact (entropy_map_leaf_seqPair_right p (seqRunList ps) ν y).trans (by linarith)

theorem entropy_map_leaf_seqRunList_left (ps : List (Protocol X Y Bool))
    (x : X) (ν : PMF Y) :
    entropy (ν.map fun y ↦ (seqRunList ps).leaf x y) ≤
      (ps.map fun p ↦ entropy (ν.map fun y ↦ p.leaf x y)).sum := by
  induction ps with
  | nil =>
    simp only [seqRunList, List.map_nil, List.sum_nil]
    have hsub : (ν.map fun y ↦
        (Protocol.output [] : Protocol X Y (List Bool)).leaf x y).support.Subsingleton := by
      intro a ha b hb
      rw [PMF.mem_support_map_iff] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      rw [Protocol.leaf_output, Protocol.leaf_output]
    have h0 := entropy_eq_zero_of_subsingleton_support _ hsub
    linarith
  | cons p ps ih =>
    simp only [seqRunList, List.map_cons, List.sum_cons]
    rw [entropy_map_leaf_seqMap_left]
    exact (entropy_map_leaf_seqPair_left p (seqRunList ps) x ν).trans (by linarith)

end PrefixTree

/-! ## Zero-error `O(1)` information-cost Equality protocol  -/

section ZeroErrorEq

private theorem mod_two_pow_succ (m d : ℕ) :
    m % 2 ^ (d + 1) = 2 * ((m / 2) % 2 ^ d) + m % 2 := by
  rw [pow_succ']
  have h1 := Nat.div_add_mod (m / 2) (2 ^ d)
  have h2 := Nat.div_add_mod m 2
  have h3 : m = 2 * 2 ^ d * (m / 2 / 2 ^ d) + (2 * (m / 2 % 2 ^ d) + m % 2) := by
    linarith
  have hlt : 2 * (m / 2 % 2 ^ d) + m % 2 < 2 * 2 ^ d := by
    have hm1 := Nat.mod_lt (m / 2) (by positivity : 0 < 2 ^ d)
    have hm2 := Nat.mod_lt m (by norm_num : 0 < 2)
    omega
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Alice transmits the lowest `d` bits of `f x : ℕ` (least-significant bit first), then executes
`cont (f x % 2 ^ d)`. -/
def sendNatBits {X Y Z : Type*} :
    (d : ℕ) → (X → ℕ) → (ℕ → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont 0
  | d + 1, f, cont =>
      .alice (fun x ↦ decide (f x % 2 = 1))
        (sendNatBits d (fun x ↦ f x / 2) fun v ↦ cont (2 * v))
        (sendNatBits d (fun x ↦ f x / 2) fun v ↦ cont (2 * v + 1))

theorem run_sendNatBits {X Y Z : Type*} (d : ℕ) (f : X → ℕ) (cont : ℕ → Protocol X Y Z)
    (x : X) (y : Y) :
    (sendNatBits d f cont).run x y = (cont (f x % 2 ^ d)).run x y := by
  induction d generalizing f cont with
  | zero => simp [sendNatBits, Nat.mod_one]
  | succ d ih =>
    simp only [sendNatBits, Protocol.run_alice]
    have hdm := mod_two_pow_succ (f x) d
    by_cases hodd : f x % 2 = 1
    · simp only [hodd, decide_true, Bool.cond_true, ih]
      congr 2
      omega
    · have heven : f x % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.cond_false, ih]
      congr 2
      omega

theorem runDepth_sendNatBits {X Y Z : Type*} (d : ℕ) (f : X → ℕ) (cont : ℕ → Protocol X Y Z)
    (x : X) (y : Y) :
    protoRunDepth (sendNatBits d f cont) x y =
      d + protoRunDepth (cont (f x % 2 ^ d)) x y := by
  induction d generalizing f cont with
  | zero => simp [sendNatBits, Nat.mod_one]
  | succ d ih =>
    simp only [sendNatBits, protoRunDepth_alice]
    have hdm := mod_two_pow_succ (f x) d
    by_cases hodd : f x % 2 = 1
    · simp only [hodd, decide_true, Bool.cond_true, ih]
      have heq : 2 * (f x / 2 % 2 ^ d) + 1 = f x % 2 ^ (d + 1) := by omega
      rw [heq]; omega
    · have heven : f x % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.cond_false, ih]
      have heq : 2 * (f x / 2 % 2 ^ d) = f x % 2 ^ (d + 1) := by omega
      rw [heq]; omega

/-- Deterministic fallback Equality protocol on `Fin n`: Alice sends `x` in `Nat.clog 2 n` bits
and Bob outputs `decide (x = y)`. -/
def eqBase (n : ℕ) : Protocol (Fin n) (Fin n) Bool :=
  sendNatBits (Nat.clog 2 n) Fin.val fun v ↦
    .bob (fun y ↦ decide (v = y.val)) (.output false) (.output true)

theorem run_eqBase (n : ℕ) (x y : Fin n) : (eqBase n).run x y = decide (x = y) := by
  unfold eqBase
  rw [run_sendNatBits]
  have hlt : x.val < 2 ^ Nat.clog 2 n := lt_of_lt_of_le x.isLt (Nat.le_pow_clog (by omega) n)
  rw [Nat.mod_eq_of_lt hlt, Protocol.run_bob]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hval : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    simp [hxy, hval]

theorem runDepth_eqBase (n : ℕ) (x y : Fin n) :
    protoRunDepth (eqBase n) x y = Nat.clog 2 n + 1 := by
  unfold eqBase
  rw [runDepth_sendNatBits, protoRunDepth_bob]
  cases decide (x.val % 2 ^ Nat.clog 2 n = y.val) <;> simp

/-- Hash-comparing rounds for zero-error Equality on `Fin n`: compare `t` random hash bits,
stopping early on mismatch, and falling back to `eqBase n` if all `t` bits match. -/
def eqHashes (n : ℕ) (r : Fin (Nat.clog 2 n) → Fin n → Bool) :
    (t : ℕ) → t ≤ Nat.clog 2 n → Protocol (Fin n) (Fin n) Bool
  | 0, _ => eqBase n
  | t + 1, ht =>
      .alice (fun x ↦ r ⟨t, ht⟩ x)
        (.bob (fun y ↦ r ⟨t, ht⟩ y) (eqHashes n r t (Nat.le_of_succ_le ht)) (.output false))
        (.bob (fun y ↦ r ⟨t, ht⟩ y) (.output false) (eqHashes n r t (Nat.le_of_succ_le ht)))

/-- Zero-error deterministic Equality protocol on `Fin n` parameterized by public coins
`r : Fin (Nat.clog 2 n) → Fin n → Bool`. -/
def eqProto (n : ℕ) (r : Fin (Nat.clog 2 n) → Fin n → Bool) : Protocol (Fin n) (Fin n) Bool :=
  eqHashes n r (Nat.clog 2 n) le_rfl

theorem run_eqHashes (n : ℕ) (r : Fin (Nat.clog 2 n) → Fin n → Bool)
    (t : ℕ) (ht : t ≤ Nat.clog 2 n) (x y : Fin n) :
    (eqHashes n r t ht).run x y = decide (x = y) := by
  induction t with
  | zero => exact run_eqBase n x y
  | succ t ih =>
    simp only [eqHashes, Protocol.run_alice, Protocol.run_bob]
    cases hx : r ⟨t, ht⟩ x <;> cases hy : r ⟨t, ht⟩ y
    · exact ih (Nat.le_of_succ_le ht)
    · have hne : x ≠ y := fun h ↦ by subst h; rw [hx] at hy; exact Bool.noConfusion hy
      simp [hne]
    · have hne : x ≠ y := fun h ↦ by subst h; rw [hx] at hy; exact Bool.noConfusion hy
      simp [hne]
    · exact ih (Nat.le_of_succ_le ht)

theorem run_eqProto (n : ℕ) (r : Fin (Nat.clog 2 n) → Fin n → Bool) (x y : Fin n) :
    (eqProto n r).run x y = decide (x = y) :=
  run_eqHashes n r (Nat.clog 2 n) le_rfl x y

private theorem runDepth_eqHashes_succ (n : ℕ) (r : Fin (Nat.clog 2 n) → Fin n → Bool)
    (t : ℕ) (ht : t + 1 ≤ Nat.clog 2 n) (x y : Fin n) :
    protoRunDepth (eqHashes n r (t + 1) ht) x y =
      2 + if r ⟨t, ht⟩ x = r ⟨t, ht⟩ y then
        protoRunDepth (eqHashes n r t (Nat.le_of_succ_le ht)) x y else 0 := by
  simp only [eqHashes, protoRunDepth_alice, protoRunDepth_bob, protoRunDepth_output]
  cases r ⟨t, ht⟩ x <;> cases r ⟨t, ht⟩ y <;> simp <;> omega

private theorem eqHashes_congr (n : ℕ) (m : ℕ) (hm : m ≤ Nat.clog 2 n)
    (r₁ r₂ : Fin (Nat.clog 2 n) → Fin n → Bool)
    (hag : ∀ j : Fin (Nat.clog 2 n), j.val < m → r₁ j = r₂ j) :
    eqHashes n r₁ m hm = eqHashes n r₂ m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have htop : r₁ ⟨m, hm⟩ = r₂ ⟨m, hm⟩ := hag ⟨m, hm⟩ (Nat.lt_succ_self m)
    have hrec := ih (Nat.le_of_succ_le hm) fun j hj ↦ hag j (Nat.lt_succ_of_lt hj)
    simp only [eqHashes, htop, hrec]

/-- Expected depth of `eqHashes` on distinct inputs `x ≠ y` over uniform public hash functions. -/
private theorem expected_runDepth_eqHashes (n : ℕ) {x y : Fin n} (hne : x ≠ y)
    (t : ℕ) (ht : t ≤ Nat.clog 2 n) :
    ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
          (protoRunDepth (eqHashes n r t ht) x y : ℝ) ≤
      4 + ((Nat.clog 2 n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  classical
  induction t with
  | zero =>
    simp only [pow_zero, div_one]
    have hconst : ∀ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (protoRunDepth (eqHashes n r 0 ht) x y : ℝ) = ((Nat.clog 2 n + 1 : ℕ) : ℝ) := fun r ↦ by
      simp [eqHashes, runDepth_eqBase]
    simp_rw [hconst, ← Finset.sum_mul, sum_toReal, one_mul]
    linarith
  | succ t ih =>
    have hih := ih (Nat.le_of_succ_le ht)
    let i₀ : Fin (Nat.clog 2 n) := ⟨t, ht⟩
    let e : (Fin (Nat.clog 2 n) → Fin n → Bool) ≃
        (Fin n → Bool) × ({j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool) :=
      { toFun := fun r ↦ (r i₀, fun j ↦ r j.1)
        invFun := fun q j ↦ if hj : j = i₀ then q.1 else q.2 ⟨j, hj⟩
        left_inv := fun r ↦ funext fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨f, rest⟩ ↦
          Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    -- Count `{f : Fin n → Bool | f x = f y}` = `|Fin n → Bool| / 2`.
    have hhalf :
        ((Finset.univ.filter fun f : Fin n → Bool ↦ f x = f y).card : ℝ) =
          (Fintype.card (Fin n → Bool) : ℝ) / 2 := by
      let S := Finset.univ.filter fun f : Fin n → Bool ↦ f x = f y
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun f ↦ Function.update f x !(f x)
      have hbij : S.card = (Finset.univ \ S).card := by
        refine Finset.card_bij (fun f _ ↦ flip f) ?_ ?_ ?_
        · intro f hf
          have hxy := (Finset.mem_filter.mp hf).2
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter, flip,
            Function.update_self, Function.update_of_ne hne.symm, hxy]
          cases f y <;> simp
        · intro f₁ _ f₂ _ heq
          funext a
          by_cases ha : a = x
          · subst ha
            have := congrFun heq a
            simp only [flip, Function.update_self] at this
            cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp_all
          · have := congrFun heq a
            simpa [flip, Function.update_of_ne ha] using this
        · intro g hg
          have hnot : g x ≠ g y := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter] at hg
            exact hg
          refine ⟨flip g, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, flip, Function.update_self,
              Function.update_of_ne hne.symm]
            cases h1 : g x <;> cases h2 : g y <;> simp_all
          · funext a
            by_cases ha : a = x
            · subst ha; simp [flip]
            · simp [flip, Function.update_of_ne ha]
      have htot : (Finset.univ \ S).card + S.card = Fintype.card (Fin n → Bool) := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
      rw [← hbij] at htot
      have hr : (S.card : ℝ) + (S.card : ℝ) = (Fintype.card (Fin n → Bool) : ℝ) := by
        exact_mod_cast htot
      linarith
    simp_rw [runDepth_eqHashes_succ, Nat.cast_add, Nat.cast_ofNat, mul_add, Finset.sum_add_distrib]
    have hterm1 : ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal * 2 = 2 := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [hterm1]
    have hterm2 :
        (∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
            (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
              ((if r i₀ x = r i₀ y then
                protoRunDepth (eqHashes n r t (Nat.le_of_succ_le ht)) x y else 0 : ℕ) : ℝ)) =
          (1 / 2 : ℝ) *
            ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
              (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
                (protoRunDepth (eqHashes n r t (Nat.le_of_succ_le ht)) x y : ℝ) := by
      let cA : ℝ := (Fintype.card (Fin n → Bool) : ℝ)⁻¹
      let cB : ℝ := (Fintype.card ({j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool) : ℝ)⁻¹
      have hcard_e : (Fintype.card (Fin (Nat.clog 2 n) → Fin n → Bool) : ℝ)⁻¹ = cA * cB := by
        rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_inv]
      have hprob (r : Fin (Nat.clog 2 n) → Fin n → Bool) :
          (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal = cA * cB := by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_e]
      simp_rw [hprob]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      let g (rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool) : ℝ :=
        (protoRunDepth (eqHashes n (e.symm (fun _ ↦ false, rest)) t (Nat.le_of_succ_le ht)) x y :
          ℝ)
      have hg (f : Fin n → Bool) (rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool) :
          (protoRunDepth (eqHashes n (e.symm (f, rest)) t (Nat.le_of_succ_le ht)) x y : ℝ) =
            g rest := by
        dsimp only [g]
        congr 2
        refine eqHashes_congr n t (Nat.le_of_succ_le ht) _ _ fun j hj ↦ ?_
        have hne_i : j ≠ i₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i₀] at this; omega
        simp [e, hne_i]
      have hlhs_eq :
          (∑ f : Fin n → Bool, ∑ rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool,
              cA * cB *
                ((if e.symm (f, rest) i₀ x = e.symm (f, rest) i₀ y then
                    protoRunDepth (eqHashes n (e.symm (f, rest)) t (Nat.le_of_succ_le ht)) x y
                  else 0 : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * ∑ rest, cB * g rest := by
        have hstep (f : Fin n → Bool) :
            (∑ rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool,
                cA * cB *
                  ((if e.symm (f, rest) i₀ x = e.symm (f, rest) i₀ y then
                      protoRunDepth (eqHashes n (e.symm (f, rest)) t (Nat.le_of_succ_le ht)) x y
                    else 0 : ℕ) : ℝ)) =
              if f x = f y then cA * ∑ rest, cB * g rest else 0 := by
          have hfi : ∀ rest, e.symm (f, rest) i₀ = f := fun _ ↦ by simp [e]
          simp_rw [hfi]
          by_cases hf : f x = f y
          · rw [ite_eq_left hf, Finset.mul_sum]
            refine Finset.sum_congr rfl fun rest _ ↦ ?_
            rw [ite_eq_left hf, hg f rest]; ring
          · rw [ite_eq_right hf]
            refine Finset.sum_eq_zero fun rest _ ↦ by simp [hf]
        simp_rw [hstep]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hhalf, ← mul_assoc]
        have hcard_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        dsimp [cA]
        field_simp [hcard_ne]
      have hrhs_eq :
          (∑ f : Fin n → Bool, ∑ rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool,
              cA * cB *
                (protoRunDepth (eqHashes n (e.symm (f, rest)) t (Nat.le_of_succ_le ht)) x y : ℝ)) =
            ∑ rest, cB * g rest := by
        have hstep (f : Fin n → Bool) :
            (∑ rest : {j : Fin (Nat.clog 2 n) // j ≠ i₀} → Fin n → Bool,
                cA * cB *
                  (protoRunDepth (eqHashes n (e.symm (f, rest)) t (Nat.le_of_succ_le ht)) x y :
                    ℝ)) =
              cA * ∑ rest, cB * g rest := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rest _ ↦ by rw [hg f rest]; ring
        simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hcard_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        dsimp [cA]
        rw [mul_inv_cancel₀ hcard_ne, one_mul]
      rw [hlhs_eq, hrhs_eq]
    rw [hterm2]
    have hpow : ((Nat.clog 2 n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (t + 1) =
        (1 / 2 : ℝ) * (((Nat.clog 2 n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t) := by
      rw [pow_succ]; ring
    push_cast at hih hpow ⊢
    linarith [hih, hpow]

/-- Expected depth of `eqProto n r` on any distinct inputs `x ≠ y` is at most `5`. -/
theorem expected_runDepth_eqProto_le (n : ℕ) {x y : Fin n} (hne : x ≠ y) :
    ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
          (protoRunDepth (eqProto n r) x y : ℝ) ≤ 5 := by
  have h1 := expected_runDepth_eqHashes n hne (Nat.clog 2 n) le_rfl
  have hle_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega
  have hdiv : ((Nat.clog 2 n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ Nat.clog 2 n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hle_pow (Nat.clog 2 n)
  exact h1.trans (by linarith)

/-- Expected transcript entropy of `eqProto n r` given fixed `y` is at most `6` bits for EVERY
distribution `ν` on `Fin n`. -/
theorem expected_entropy_eqProto_right (n : ℕ) (ν : PMF (Fin n)) (y : Fin n) :
    ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
          entropy (ν.map fun x ↦ (eqProto n r).leaf x y) ≤ 6 := by
  classical
  let E : Fin n → Bool := fun x ↦ decide (x = y)
  have hpt (r : Fin (Nat.clog 2 n) → Fin n → Bool) :
      entropy (ν.map fun x ↦ (eqProto n r).leaf x y) ≤
        1 + ∑ x : Fin n, if x ≠ y then (ν x).toReal * (protoRunDepth (eqProto n r) x y : ℝ)
          else 0 := by
    have hle_pair : entropy (ν.map fun x ↦ (eqProto n r).leaf x y) ≤
        entropy (ν.map fun x ↦ (E x, (eqProto n r).leaf x y)) := by
      have h := entropy_map_le (ν.map fun x ↦ (E x, (eqProto n r).leaf x y)) Prod.snd
      rw [PMF.map_comp] at h
      exact h
    rw [entropy_map_prodMk_eq_add_sum] at hle_pair
    have hE_le : entropy (ν.map E) ≤ 1 := by
      simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
        entropy_le_log_card (ν.map E)
    rw [Fintype.sum_bool] at hle_pair
    have htrue_zero :
        ((ν.map E) true).toReal *
          entropy ((conditionalSnd (ν.map fun x ↦ (E x, x)) true).map
            fun x ↦ (eqProto n r).leaf x y) = 0 := by
      by_cases h0 : (ν.map E) true = 0
      · simp [h0]
      · have hsub : ((conditionalSnd (ν.map fun x ↦ (E x, x)) true).map
            fun x ↦ (eqProto n r).leaf x y).support.Subsingleton := by
          intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
          rw [PMF.mem_support_map_iff] at hℓ₁ hℓ₂
          obtain ⟨x₁, hx₁, rfl⟩ := hℓ₁
          obtain ⟨x₂, hx₂, rfl⟩ := hℓ₂
          have h1 : E x₁ = true := eq_of_mem_support_conditionalSnd_map ν E h0 hx₁
          have h2 : E x₂ = true := eq_of_mem_support_conditionalSnd_map ν E h0 hx₂
          have hx1 : x₁ = y := by simpa [E] using h1
          have hx2 : x₂ = y := by simpa [E] using h2
          rw [hx1, hx2]
        rw [entropy_eq_zero_of_subsingleton_support _ hsub, mul_zero]
    have hfalse_le :
        ((ν.map E) false).toReal *
          entropy ((conditionalSnd (ν.map fun x ↦ (E x, x)) false).map
            fun x ↦ (eqProto n r).leaf x y) ≤
          ∑ x : Fin n, if x ≠ y then (ν x).toReal * (protoRunDepth (eqProto n r) x y : ℝ)
            else 0 := by
      by_cases h0 : (ν.map E) false = 0
      · simp only [h0, ENNReal.toReal_zero, zero_mul]
        exact Finset.sum_nonneg fun x _ ↦ by
          split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _); exact le_rfl]
      · have hkraft := entropy_map_leaf_right_le (eqProto n r)
          (conditionalSnd (ν.map fun x ↦ (E x, x)) false) y
        have hmul := mul_le_mul_of_nonneg_left hkraft
          (ENNReal.toReal_nonneg (a := (ν.map E) false))
        rw [Finset.mul_sum] at hmul
        refine hmul.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
        have happly := conditionalSnd_map_prodMk_apply ν E h0 x
        have hprod : (ν.map E) false * conditionalSnd (ν.map fun x ↦ (E x, x)) false x =
            if E x = false then ν x else 0 := by
          rw [happly, mul_comm, ENNReal.div_mul_cancel h0 (PMF.apply_ne_top _ _)]
        have hreal := congrArg ENNReal.toReal hprod
        rw [ENNReal.toReal_mul] at hreal
        rw [← mul_assoc, hreal]
        by_cases hne : x ≠ y
        · have hEx : E x = false := by simp [E, hne]
          simp [hne, hEx]
        · have hEx : E x = true := by simp [E, not_not.mp hne]
          simp [hne, hEx]
    linarith
  calc ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
            entropy (ν.map fun x ↦ (eqProto n r).leaf x y)
      ≤ ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
            (1 + ∑ x : Fin n, if x ≠ y then
              (ν x).toReal * (protoRunDepth (eqProto n r) x y : ℝ) else 0) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt r) ENNReal.toReal_nonneg
    _ = 1 + ∑ x : Fin n, if x ≠ y then
          (ν x).toReal * ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
            (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
              (protoRunDepth (eqProto n r) x y : ℝ) else 0 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hne : x ≠ y
        · rw [ite_eq_left hne]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [ite_eq_left hne]; ring
        · rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right hne, mul_zero]
    _ ≤ 1 + ∑ x : Fin n, (ν x).toReal * 5 := by
        gcongr with x _
        by_cases hne : x ≠ y
        · rw [ite_eq_left hne]
          exact mul_le_mul_of_nonneg_left (expected_runDepth_eqProto_le n hne) ENNReal.toReal_nonneg
        · rw [ite_eq_right hne]
          exact mul_nonneg ENNReal.toReal_nonneg (by norm_num)
    _ = 6 := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]; norm_num

/-- Symmetric expected transcript entropy bound of `eqProto n r` given fixed `x`: at most `6` bits
for EVERY distribution `ν` on `Fin n`. -/
theorem expected_entropy_eqProto_left (n : ℕ) (x : Fin n) (ν : PMF (Fin n)) :
    ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
          entropy (ν.map fun y ↦ (eqProto n r).leaf x y) ≤ 6 := by
  classical
  let E : Fin n → Bool := fun y ↦ decide (x = y)
  have hpt (r : Fin (Nat.clog 2 n) → Fin n → Bool) :
      entropy (ν.map fun y ↦ (eqProto n r).leaf x y) ≤
        1 + ∑ y : Fin n, if x ≠ y then (ν y).toReal * (protoRunDepth (eqProto n r) x y : ℝ)
          else 0 := by
    have hle_pair : entropy (ν.map fun y ↦ (eqProto n r).leaf x y) ≤
        entropy (ν.map fun y ↦ (E y, (eqProto n r).leaf x y)) := by
      have h := entropy_map_le (ν.map fun y ↦ (E y, (eqProto n r).leaf x y)) Prod.snd
      rw [PMF.map_comp] at h
      exact h
    rw [entropy_map_prodMk_eq_add_sum] at hle_pair
    have hE_le : entropy (ν.map E) ≤ 1 := by
      simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
        entropy_le_log_card (ν.map E)
    rw [Fintype.sum_bool] at hle_pair
    have htrue_zero :
        ((ν.map E) true).toReal *
          entropy ((conditionalSnd (ν.map fun y ↦ (E y, y)) true).map
            fun y ↦ (eqProto n r).leaf x y) = 0 := by
      by_cases h0 : (ν.map E) true = 0
      · simp [h0]
      · have hsub : ((conditionalSnd (ν.map fun y ↦ (E y, y)) true).map
            fun y ↦ (eqProto n r).leaf x y).support.Subsingleton := by
          intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
          rw [PMF.mem_support_map_iff] at hℓ₁ hℓ₂
          obtain ⟨y₁, hy₁, rfl⟩ := hℓ₁
          obtain ⟨y₂, hy₂, rfl⟩ := hℓ₂
          have h1 : E y₁ = true := eq_of_mem_support_conditionalSnd_map ν E h0 hy₁
          have h2 : E y₂ = true := eq_of_mem_support_conditionalSnd_map ν E h0 hy₂
          have hy1 : x = y₁ := by simpa [E] using h1
          have hy2 : x = y₂ := by simpa [E] using h2
          rw [← hy1, ← hy2]
        rw [entropy_eq_zero_of_subsingleton_support _ hsub, mul_zero]
    have hfalse_le :
        ((ν.map E) false).toReal *
          entropy ((conditionalSnd (ν.map fun y ↦ (E y, y)) false).map
            fun y ↦ (eqProto n r).leaf x y) ≤
          ∑ y : Fin n, if x ≠ y then (ν y).toReal * (protoRunDepth (eqProto n r) x y : ℝ)
            else 0 := by
      by_cases h0 : (ν.map E) false = 0
      · simp only [h0, ENNReal.toReal_zero, zero_mul]
        exact Finset.sum_nonneg fun y _ ↦ by
          split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _); exact le_rfl]
      · have hkraft := entropy_map_leaf_left_le (eqProto n r) x
          (conditionalSnd (ν.map fun y ↦ (E y, y)) false)
        have hmul := mul_le_mul_of_nonneg_left hkraft
          (ENNReal.toReal_nonneg (a := (ν.map E) false))
        rw [Finset.mul_sum] at hmul
        refine hmul.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
        have happly := conditionalSnd_map_prodMk_apply ν E h0 y
        have hprod : (ν.map E) false * conditionalSnd (ν.map fun y ↦ (E y, y)) false y =
            if E y = false then ν y else 0 := by
          rw [happly, mul_comm, ENNReal.div_mul_cancel h0 (PMF.apply_ne_top _ _)]
        have hreal := congrArg ENNReal.toReal hprod
        rw [ENNReal.toReal_mul] at hreal
        rw [← mul_assoc, hreal]
        by_cases hne : x ≠ y
        · have hEy : E y = false := by simp [E, hne]
          simp [hne, hEy]
        · have hEy : E y = true := by simp [E, not_not.mp hne]
          simp [hne, hEy]
    linarith
  calc ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
            entropy (ν.map fun y ↦ (eqProto n r).leaf x y)
      ≤ ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
            (1 + ∑ y : Fin n, if x ≠ y then
              (ν y).toReal * (protoRunDepth (eqProto n r) x y : ℝ) else 0) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt r) ENNReal.toReal_nonneg
    _ = 1 + ∑ y : Fin n, if x ≠ y then
          (ν y).toReal * ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
            (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal *
              (protoRunDepth (eqProto n r) x y : ℝ) else 0 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hne : x ≠ y
        · rw [ite_eq_left hne]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [ite_eq_left hne]; ring
        · rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right hne, mul_zero]
    _ ≤ 1 + ∑ y : Fin n, (ν y).toReal * 5 := by
        gcongr with y _
        by_cases hne : x ≠ y
        · rw [ite_eq_left hne]
          exact mul_le_mul_of_nonneg_left (expected_runDepth_eqProto_le n hne) ENNReal.toReal_nonneg
        · rw [ite_eq_right hne]
          exact mul_nonneg ENNReal.toReal_nonneg (by norm_num)
    _ = 6 := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]; norm_num

end ZeroErrorEq

end CslibFrontier.Computability.Communication
