module
-- upstream: candidate

public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Entropy
public import Mathlib.InformationTheory.Coding.PrefixFree
public import CslibFrontier.Computability.Communication.BiasedIndex
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.Shearer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal communication complexity lower bound for chained index

This module defines the `k`-player one-way blackboard chained index problem `CHAIN_{n, k}` and its
augmented variant `AUG-CHAIN_{n, k}` with prefix-free variable-length messages, integrated with
`Cslib.RandomizedCost`, and proves the tight randomized public-coin communication lower bound
`R^{1/3}(CHAIN_{n, k}) ≥ n / 100 - k * log₂ n` for all `n ≥ 1` and `k ≥ 1`.

* `ChainProtocol`, `AugChainProtocol`, `chainComplexity`, `augChainComplexity`: deterministic
  prefix-free blackboard protocols and public-coin communication complexities.
* `hardChainBalancedDist`, `hardChainInputDist`: hard input distribution over balanced strings.
* `augChain_cond_eq_biasedIndex`: conditioned on any blackboard prefix, round `(X_i, σ_i)` follows
  the biased index distribution determined by the conditional bias of the target bit.
* `augChain_transcript_entropy_le`, `augChain_det_entropy_lower_bound`: distributional entropy
  accounting via binary Fano and biased-index entropy lower bounds.
* `augChainComplexity_lower_bound`, `chainComplexity_lower_bound`, `chain_linear_lower_bound`:
  optimal `n / 100 - k * log₂ n` public-coin randomized lower bounds via Yao's minimax principle
  and parity padding for odd `n`.
-/

public section

namespace CslibFrontier.Computability.Communication


open Cslib Cslib.Probability.PMF Cslib.Probability.Coding CslibFrontier.Probability.Entropy Finset
open scoped ENNReal

/-! ###, 9, and 19: Chained Index and Augmented Chained Index protocols -/

/-- An input tuple `(X_i, σ_i)_{i ∈ Fin k}` to `CHAIN_{n, k}` or `AUG-CHAIN_{n, k}`. -/
abbrev ChainInput (n k : ℕ) : Type :=
  Fin k → (Fin n → Bool) × Fin n

/-- Promise set of `CHAIN_{n, k}` and `AUG-CHAIN_{n, k}`: all `k` instances share the same bit
`X_i(σ_i) = z`. -/
def ChainPromise (n k : ℕ) : Set (ChainInput n k) :=
  {inp | ∃ z : Bool, ∀ i : Fin k, (inp i).1 (inp i).2 = z}

/-- Target relation of `CHAIN_{n, k}` and `AUG-CHAIN_{n, k}`: output `z` matches `X_i(σ_i)` for
all `i`. -/
def ChainRel (n k : ℕ) (inp : ChainInput n k) (z : Bool) : Prop :=
  ∀ i : Fin k, (inp i).1 (inp i).2 = z

theorem mem_chainPromise_iff {n k : ℕ} {inp : ChainInput n k} :
    inp ∈ ChainPromise n k ↔ ∃ z : Bool, ∀ i : Fin k, (inp i).1 (inp i).2 = z := by rfl

theorem chainRel_iff {n k : ℕ} {inp : ChainInput n k} {z : Bool} :
    ChainRel n k inp z ↔ ∀ i : Fin k, (inp i).1 (inp i).2 = z := by rfl

/-- One round posted to the blackboard in `CHAIN_{n, k}`: player `i`'s message and revealed
index `σ_i`. -/
abbrev ChainRound (n : ℕ) : Type :=
  List Bool × Fin n

/-- One round posted to the blackboard in `AUG-CHAIN_{n, k}`: player `i`'s message, revealed
index `σ_i`, and revealed prefix `X_i(<σ_i)`. -/
abbrev AugChainRound (n : ℕ) : Type :=
  List Bool × Fin n × (Fin n → Option Bool)

/-- **Augmented chained index protocol**: deterministic one-way `(k + 1)`-party blackboard protocol
for `AUG-CHAIN_{n, k}`. In round `i`, player `P_{i+1}` reads the blackboard `γ_{<i}` and its string
`X_i`, writes a bitstring `send i γ_{<i} X_i` from a prefix-free codebook for `(i, γ_{<i})`,
after which `σ_i` and `X_i(<σ_i)` are posted at no cost. Player `P_{k+1}` outputs a bit from the
full transcript. -/
structure AugChainProtocol (n k : ℕ) where
  /-- Message sent by player `P_{i+1}` given blackboard history `γ` and string `X_i`. -/
  send : Fin k → List (AugChainRound n) → (Fin n → Bool) → List Bool
  /-- Self-delimiting (prefix-free) message codebook on the shared blackboard at each state. -/
  prefixFree : ∀ (i : Fin k) (γ : List (AugChainRound n)),
    InformationTheory.IsPrefixFree (Set.range (send i γ))
  /-- Final bit output by player `P_{k+1}` from the blackboard transcript. -/
  output : List (AugChainRound n) → Bool

/-- **Chained index blackboard protocol**: deterministic one-way `(k + 1)`-party blackboard protocol
for `CHAIN_{n, k}`. In round `i`, player `P_{i+1}` reads the blackboard `γ_{<i}` and its string
`X_i`, writes a prefix-free bitstring `send i γ_{<i} X_i`, after which `σ_i` is posted at no cost.
-/
structure ChainProtocol (n k : ℕ) where
  /-- Message sent by player `P_{i+1}` given blackboard history `γ` and string `X_i`. -/
  send : Fin k → List (ChainRound n) → (Fin n → Bool) → List Bool
  /-- Self-delimiting (prefix-free) message codebook on the shared blackboard at each state. -/
  prefixFree : ∀ (i : Fin k) (γ : List (ChainRound n)),
    InformationTheory.IsPrefixFree (Set.range (send i γ))
  /-- Final bit output by player `P_{k+1}` from the blackboard transcript. -/
  output : List (ChainRound n) → Bool

namespace AugChainProtocol

variable {n k : ℕ}

/-- Blackboard transcript after the first `j` rounds (`0 ≤ j ≤ k`). -/
def transcriptPrefix (π : AugChainProtocol n k) (inp : ChainInput n k) :
    (j : ℕ) → j ≤ k → List (AugChainRound n)
  | 0, _ => []
  | j + 1, hj =>
    let γ := π.transcriptPrefix inp j (Nat.le_of_succ_le hj)
    let idx : Fin k := ⟨j, hj⟩
    let m := π.send idx γ (inp idx).1
    γ ++ [(m, (inp idx).2, stringPrefix (inp idx).1 (inp idx).2)]

/-- Full blackboard transcript after all `k` rounds. -/
def transcript (π : AugChainProtocol n k) (inp : ChainInput n k) : List (AugChainRound n) :=
  π.transcriptPrefix inp k le_rfl

/-- Message sent by player `P_{i+1}` on input `inp`. -/
def message (π : AugChainProtocol n k) (inp : ChainInput n k) (i : Fin k) : List Bool :=
  π.send i (π.transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1

/-- Output bit produced by `P_{k+1}` on input `inp`. -/
def eval (π : AugChainProtocol n k) (inp : ChainInput n k) : Bool :=
  π.output (π.transcript inp)

/-- Total number of bits written to the blackboard on input `inp`. -/
def totalBits (π : AugChainProtocol n k) (inp : ChainInput n k) : ℕ :=
  ∑ i : Fin k, (π.message inp i).length

/-- Worst-case communication cost over valid promise inputs in `ChainPromise n k`. -/
noncomputable def cost (π : AugChainProtocol n k) : ℕ :=
  let _ := Classical.decPred (· ∈ ChainPromise n k)
  (Finset.univ.filter (· ∈ ChainPromise n k)).sup (fun inp => π.totalBits inp)

theorem totalBits_le_cost (π : AugChainProtocol n k) {inp : ChainInput n k}
    (hinp : inp ∈ ChainPromise n k) :
    π.totalBits inp ≤ π.cost := by
  classical
  unfold cost
  exact Finset.le_sup (f := fun x => π.totalBits x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ inp, hinp⟩)

theorem cost_le_of_forall (π : AugChainProtocol n k) {c : ℕ}
    (h : ∀ inp ∈ ChainPromise n k, π.totalBits inp ≤ c) :
    π.cost ≤ c := by
  classical
  unfold cost
  refine Finset.sup_le fun inp hinp => h inp (Finset.mem_filter.mp hinp).2

/-- The prefix transcript `Γ_{<j}` depends only on coordinates `l < j`. -/
theorem transcriptPrefix_congr (π : AugChainProtocol n k) {inp₁ inp₂ : ChainInput n k}
    (j : ℕ) (hj : j ≤ k) (h : ∀ l : Fin k, l.1 < j → inp₁ l = inp₂ l) :
    π.transcriptPrefix inp₁ j hj = π.transcriptPrefix inp₂ j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [transcriptPrefix]
    have hprev := ih (Nat.le_of_succ_le hj) fun l hl => h l (Nat.lt_succ_of_lt hl)
    have hcur := h ⟨j, hj⟩ (Nat.lt_succ_self j)
    rw [hprev, hcur]

/-- The tuple of messages `M_{<j}` is determined by the transcript prefix `Γ_{<j}`. -/
theorem message_eq_of_transcriptPrefix_eq (π : AugChainProtocol n k)
    {inp₁ inp₂ : ChainInput n k} {j : ℕ} {hj : j ≤ k}
    (h : π.transcriptPrefix inp₁ j hj = π.transcriptPrefix inp₂ j hj)
    {i : Fin k} (hi : i.1 < j) :
    π.message inp₁ i = π.message inp₂ i := by
  revert hi h hj
  induction j with
  | zero => intro _ _ hi; omega
  | succ j ih =>
    intro hj h hi
    simp only [transcriptPrefix] at h
    have hlen : (π.transcriptPrefix inp₁ j (Nat.le_of_succ_le hj)).length =
        (π.transcriptPrefix inp₂ j (Nat.le_of_succ_le hj)).length := by
      have hlen_fn : ∀ (x : ChainInput n k) (r : ℕ) (hr : r ≤ k),
          (π.transcriptPrefix x r hr).length = r := by
        intro x r hr
        induction r with
        | zero => rfl
        | succ r ihr => simp [transcriptPrefix, ihr (Nat.le_of_succ_le hr)]
      rw [hlen_fn, hlen_fn]
    have hsplit := List.append_inj h hlen
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih hsplit.1 hlt
    · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
      subst hi_eq
      have hsing := List.cons.inj hsplit.2
      exact (Prod.mk.inj hsing.1).1

end AugChainProtocol

namespace ChainProtocol

variable {n k : ℕ}

/-- Blackboard transcript after the first `j` rounds (`0 ≤ j ≤ k`). -/
def transcriptPrefix (π : ChainProtocol n k) (inp : ChainInput n k) :
    (j : ℕ) → j ≤ k → List (ChainRound n)
  | 0, _ => []
  | j + 1, hj =>
    let γ := π.transcriptPrefix inp j (Nat.le_of_succ_le hj)
    let idx : Fin k := ⟨j, hj⟩
    let m := π.send idx γ (inp idx).1
    γ ++ [(m, (inp idx).2)]

/-- Full blackboard transcript after all `k` rounds. -/
def transcript (π : ChainProtocol n k) (inp : ChainInput n k) : List (ChainRound n) :=
  π.transcriptPrefix inp k le_rfl

/-- Message sent by player `P_{i+1}` on input `inp`. -/
def message (π : ChainProtocol n k) (inp : ChainInput n k) (i : Fin k) : List Bool :=
  π.send i (π.transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1

/-- Output bit produced by `P_{k+1}` on input `inp`. -/
def eval (π : ChainProtocol n k) (inp : ChainInput n k) : Bool :=
  π.output (π.transcript inp)

/-- Total number of bits written to the blackboard on input `inp`. -/
def totalBits (π : ChainProtocol n k) (inp : ChainInput n k) : ℕ :=
  ∑ i : Fin k, (π.message inp i).length

/-- Worst-case communication cost over valid promise inputs in `ChainPromise n k`. -/
noncomputable def cost (π : ChainProtocol n k) : ℕ :=
  let _ := Classical.decPred (· ∈ ChainPromise n k)
  (Finset.univ.filter (· ∈ ChainPromise n k)).sup (fun inp => π.totalBits inp)

theorem transcriptPrefix_zero (π : ChainProtocol n k) (inp : ChainInput n k) (h0 : 0 ≤ k) :
    π.transcriptPrefix inp 0 h0 = [] := by rfl

theorem transcriptPrefix_succ (π : ChainProtocol n k) (inp : ChainInput n k) (j : ℕ)
    (hj : j + 1 ≤ k) :
    π.transcriptPrefix inp (j + 1) hj =
      let γ := π.transcriptPrefix inp j (Nat.le_of_succ_le hj)
      let idx : Fin k := ⟨j, hj⟩
      γ ++ [(π.send idx γ (inp idx).1, (inp idx).2)] := by rfl

theorem message_eq (π : ChainProtocol n k) (inp : ChainInput n k) (i : Fin k) :
    π.message inp i = π.send i (π.transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1 := by
  rfl

theorem totalBits_eq (π : ChainProtocol n k) (inp : ChainInput n k) :
    π.totalBits inp = ∑ i : Fin k, (π.message inp i).length := by rfl

theorem transcript_eq (π : ChainProtocol n k) (inp : ChainInput n k) :
    π.transcript inp = π.transcriptPrefix inp k le_rfl := by rfl

theorem eval_eq (π : ChainProtocol n k) (inp : ChainInput n k) :
    π.eval inp = π.output (π.transcript inp) := by rfl

theorem cost_le_of_forall (π : ChainProtocol n k) {c : ℕ}
    (h : ∀ inp ∈ ChainPromise n k, π.totalBits inp ≤ c) :
    π.cost ≤ c := by
  classical
  unfold cost
  refine Finset.sup_le fun inp hinp => h inp (Finset.mem_filter.mp hinp).2

/-- Embed any `CHAIN_{n, k}` protocol into `AUG-CHAIN_{n, k}` by ignoring the revealed prefixes. -/
def toAug (π : ChainProtocol n k) : AugChainProtocol n k where
  send i γ X := π.send i (γ.map fun r => (r.1, r.2.1)) X
  prefixFree i γ := π.prefixFree i (γ.map fun r => (r.1, r.2.1))
  output γ := π.output (γ.map fun r => (r.1, r.2.1))

theorem toAug_transcriptPrefix (π : ChainProtocol n k) (inp : ChainInput n k)
    (j : ℕ) (hj : j ≤ k) :
    (π.toAug.transcriptPrefix inp j hj).map (fun r => (r.1, r.2.1)) =
      π.transcriptPrefix inp j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep :
        π.toAug.transcriptPrefix inp (j + 1) hj =
          π.toAug.transcriptPrefix inp j (Nat.le_of_succ_le hj) ++
            [(π.toAug.send ⟨j, hj⟩ (π.toAug.transcriptPrefix inp j (Nat.le_of_succ_le hj))
                (inp ⟨j, hj⟩).1,
              (inp ⟨j, hj⟩).2, stringPrefix (inp ⟨j, hj⟩).1 (inp ⟨j, hj⟩).2)] := rfl
    have hsend : ∀ idx γ X, π.toAug.send idx γ X = π.send idx (γ.map fun r => (r.1, r.2.1)) X :=
      fun _ _ _ => rfl
    have hrhs :
        π.transcriptPrefix inp (j + 1) hj =
          π.transcriptPrefix inp j (Nat.le_of_succ_le hj) ++
            [(π.send ⟨j, hj⟩ (π.transcriptPrefix inp j (Nat.le_of_succ_le hj))
                (inp ⟨j, hj⟩).1, (inp ⟨j, hj⟩).2)] := rfl
    rw [hstep, hrhs, List.map_append, List.map_cons, List.map_nil, hsend,
      ih (Nat.le_of_succ_le hj)]

theorem toAug_eval (π : ChainProtocol n k) (inp : ChainInput n k) :
    π.toAug.eval inp = π.eval inp := by
  have h1 : π.toAug.eval inp = π.toAug.output (π.toAug.transcriptPrefix inp k le_rfl) := rfl
  have h2 : π.eval inp = π.output (π.transcriptPrefix inp k le_rfl) := rfl
  have hout : ∀ γ, π.toAug.output γ = π.output (γ.map fun r => (r.1, r.2.1)) := fun _ => rfl
  rw [h1, h2, hout, toAug_transcriptPrefix]

theorem toAug_cost (π : ChainProtocol n k) : π.toAug.cost = π.cost := by
  classical
  have hmsg : ∀ inp i, π.toAug.message inp i = π.message inp i := fun inp i => by
    have hm1 : π.toAug.message inp i =
        π.toAug.send i (π.toAug.transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1 := rfl
    have hm2 : π.message inp i =
        π.send i (π.transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1 := rfl
    have hs : ∀ idx γ X, π.toAug.send idx γ X = π.send idx (γ.map fun r => (r.1, r.2.1)) X :=
      fun _ _ _ => rfl
    rw [hm1, hm2, hs, toAug_transcriptPrefix]
  simp only [AugChainProtocol.cost, cost, AugChainProtocol.totalBits, totalBits, hmsg]

end ChainProtocol

/-- `Cslib.RandomizedCost` model for `AUG-CHAIN_{n, k}` blackboard protocols. -/
noncomputable def augChainRandomizedCost (n k : ℕ) :
    RandomizedCost (AugChainProtocol n k) (ChainInput n k) Bool where
  eval := AugChainProtocol.eval
  cost := AugChainProtocol.cost

/-- `Cslib.RandomizedCost` model for `CHAIN_{n, k}` blackboard protocols. -/
noncomputable def chainRandomizedCost (n k : ℕ) :
    RandomizedCost (ChainProtocol n k) (ChainInput n k) Bool where
  eval := ChainProtocol.eval
  cost := ChainProtocol.cost

@[simp]
theorem chainRandomizedCost_eval (n k : ℕ) :
    (chainRandomizedCost n k).eval = ChainProtocol.eval := by rfl

@[simp]
theorem chainRandomizedCost_cost (n k : ℕ) :
    (chainRandomizedCost n k).cost = ChainProtocol.cost := by rfl

/-- **Public-coin randomized complexity** specialized to `AUG-CHAIN_{n, k}`: randomized public-coin
communication complexity with worst-case error `ε`. -/
noncomputable def augChainComplexity (n k : ℕ) (ε : ℝ) : ℕ∞ :=
  (augChainRandomizedCost n k).ecomplexity ε (ChainRel n k) (ChainPromise n k)

/-- **Public-coin randomized complexity** specialized to `CHAIN_{n, k}`: randomized public-coin
communication complexity with worst-case error `ε`. -/
noncomputable def chainComplexity (n k : ℕ) (ε : ℝ) : ℕ∞ :=
  (chainRandomizedCost n k).ecomplexity ε (ChainRel n k) (ChainPromise n k)

theorem chainComplexity_eq (n k : ℕ) (ε : ℝ) :
    chainComplexity n k ε =
      (chainRandomizedCost n k).ecomplexity ε (ChainRel n k) (ChainPromise n k) := by rfl

/-- Every `CHAIN_{n, k}` protocol is an `AUG-CHAIN_{n, k}` protocol of equal cost. -/
theorem augChainComplexity_le_chainComplexity (n k : ℕ) (ε : ℝ) :
    augChainComplexity n k ε ≤ chainComplexity n k ε := by
  exact RandomizedCost.ecomplexity_comap_le (C := augChainRandomizedCost n k)
    (C' := chainRandomizedCost n k) ChainProtocol.toAug id
    (fun π inp => π.toAug_eval inp)
    (fun π => (π.toAug_cost).le)
    (fun _ h => h)

/-! ### the hard distribution: Hard distribution `𝒟` -/

/-- Uniform distribution over balanced string–index pairs `(Y, ρ) ∈ ℒ × Fin (2m)` with
`Y(ρ) = z`. -/
noncomputable def balancedPairDist (m : ℕ) (hm : 1 ≤ m) (z : Bool) :
    PMF (BalancedString m × Fin (2 * m)) :=
  uniformOfFinset
    (Finset.univ.filter fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = z)
    (by
      rw [← Finset.card_ne_zero, card_filter_balanced_eq]
      have hc : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
      positivity)

/-- Conditional distribution of the `k` balanced string–index pairs given answer bit `z`:
`k` independent copies of `balancedPairDist m hm z`. -/
noncomputable def condChainBalancedDist (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (z : Bool) :
    PMF (Fin k → BalancedString m × Fin (2 * m)) :=
  pi (fun _ : Fin k => balancedPairDist m hm z)

/-- **Distribution `𝒟`** (the hard distribution): sample `Z ~ Unif({false, true})`, then
independently sample `(X_i, σ_i)` uniformly from `{(Y, ρ) ∈ ℒ × Fin (2m) | Y(ρ) = Z}` for each
`i ∈ Fin k`. -/
noncomputable def hardChainBalancedDist (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    PMF (Bool × (Fin k → BalancedString m × Fin (2 * m))) :=
  (uniformOfFintype Bool).bind fun z => (condChainBalancedDist m hm k z).map (z, ·)

/-- Forget the balancedness proof to obtain a `ChainInput (2 * m) k`. -/
def toChainInput {m k : ℕ} (x : Fin k → BalancedString m × Fin (2 * m)) :
    ChainInput (2 * m) k :=
  fun i => ((x i).1.1, (x i).2)

/-- Input marginal of `𝒟` on `ChainInput (2 * m) k`. -/
noncomputable def hardChainInputDist (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    PMF (ChainInput (2 * m) k) :=
  (hardChainBalancedDist m hm k).map fun ω => toChainInput ω.2

theorem mem_support_hardChainBalancedDist_answer {m k : ℕ} {hm : 1 ≤ m}
    {ω : Bool × (Fin k → BalancedString m × Fin (2 * m))}
    (hω : ω ∈ (hardChainBalancedDist m hm k).support) (i : Fin k) :
    (ω.2 i).1.1 (ω.2 i).2 = ω.1 := by
  rcases ω with ⟨z', x'⟩
  rw [hardChainBalancedDist, PMF.mem_support_bind_iff] at hω
  obtain ⟨z, _, hz⟩ := hω
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  rcases Prod.mk.inj hzx with ⟨rfl, rfl⟩
  have hi : x i ∈ (balancedPairDist m hm z).support := by
    have hmap : x i ∈ ((condChainBalancedDist m hm k z).map fun v => v i).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    rwa [condChainBalancedDist, pi_map_eval] at hmap
  rw [balancedPairDist, PMF.mem_support_iff, uniformOfFinset_apply] at hi
  by_contra hne
  by_cases hmem : x i ∈ Finset.univ.filter (fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = z)
  · exact hne (Finset.mem_filter.mp hmem).2
  · rw [ite_eq_right hmem] at hi
    exact hi rfl

theorem mem_support_hardChainInputDist_promise {m k : ℕ} {hm : 1 ≤ m}
    {inp : ChainInput (2 * m) k} (hinp : inp ∈ (hardChainInputDist m hm k).support) :
    inp ∈ ChainPromise (2 * m) k := by
  rw [hardChainInputDist, PMF.mem_support_map_iff] at hinp
  obtain ⟨ω, hω, rfl⟩ := hinp
  exact ⟨ω.1, fun i => mem_support_hardChainBalancedDist_answer hω i⟩

/-! ### Finite image helpers for entropy of transcripts and messages -/

/-- Restrict a function `f : α → β` on a `Fintype α` to its finite image subtype. -/
def toFiniteRange {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (a : α) :
    {b // b ∈ Finset.univ.image f} :=
  ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩

/-! ### Round marginal characterization: Conditional distribution of `(X_i, σ_i)` given `Γ_{<i}` -/

/-- **Round marginal characterization**: under `𝒟`, for any `AugChainProtocol (2 * m) k`, any round
`i : Fin k`, and any blackboard prefix `γ` in the support of `Γ_{<i}`, the conditional distribution
of `(X_i, σ_i)` given `Γ_{<i} = γ` is identically `𝒟_θ` where `1/2 + θ = Pr[Z = true | Γ_{<i} = γ]`.
-/
theorem augChain_cond_eq_biasedIndex (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (π : AugChainProtocol (2 * m) k) (i : Fin k) :
    let Ω := Bool × (Fin k → BalancedString m × Fin (2 * m))
    let pref : Ω → List (AugChainRound (2 * m)) :=
      fun ω => π.transcriptPrefix (toChainInput ω.2) i.1 (Nat.le_of_lt i.2)
    let prefFin := toFiniteRange pref
    let jointZ : PMF ({γ // γ ∈ Finset.univ.image pref} × Bool) :=
      (hardChainBalancedDist m hm k).map fun ω => (prefFin ω, ω.1)
    let jointXi : PMF ({γ // γ ∈ Finset.univ.image pref} × (BalancedString m × Fin (2 * m))) :=
      (hardChainBalancedDist m hm k).map fun ω => (prefFin ω, ω.2 i)
    ∀ γ ∈ (jointZ.map Prod.fst).support,
      let q : ℝ := (conditionalSnd jointZ γ true).toReal
      have hq0 : -(1 / 2 : ℝ) ≤ q - 1 / 2 := by
        have : 0 ≤ q := ENNReal.toReal_nonneg; linarith
      have hq1 : q - 1 / 2 ≤ 1 / 2 := by
        have : q ≤ 1 := toReal_apply_le_one _ _; linarith
      conditionalSnd jointXi γ = biasedIndexDist m hm (q - 1 / 2) hq0 hq1 := by
  classical
  intro Ω pref prefFin jointZ jointXi γ hγ q hq0 hq1
  -- Key factorization: for fixed `z`, `pref` depends only on coordinates `< i`, hence is
  -- independent of coordinate `i` under `condChainBalancedDist m hm k z`.
  have hfact : ∀ (z : Bool) (p : BalancedString m × Fin (2 * m)),
      ((condChainBalancedDist m hm k z).map fun x => (prefFin (z, x), x i)) (γ, p) =
        ((condChainBalancedDist m hm k z).map fun x => prefFin (z, x)) γ *
          balancedPairDist m hm z p := by
    intro z p
    let P : Fin k → Prop := fun l => l.1 < i.1
    let split := Equiv.piEquivPiSubtypeProd P (fun _ : Fin k => BalancedString m × Fin (2 * m))
    let defaultPair : BalancedString m × Fin (2 * m) :=
      (Classical.choice (nonempty_balancedString m), ⟨0, by omega⟩)
    let extLeft : (∀ l : {l : Fin k // P l}, BalancedString m × Fin (2 * m)) →
        (Fin k → BalancedString m × Fin (2 * m)) :=
      fun a l => if hl : P l then a ⟨l, hl⟩ else defaultPair
    have hpref_left : ∀ x : Fin k → BalancedString m × Fin (2 * m),
        prefFin (z, x) = prefFin (z, extLeft (split x).1) := by
      intro x
      apply Subtype.ext
      simp only [pref]
      refine π.transcriptPrefix_congr i.1 (Nat.le_of_lt i.2) fun l hl => ?_
      simp only [toChainInput, extLeft, split, P, Equiv.piEquivPiSubtypeProd_apply,
        dite_eq_left hl]
    have hpi_split : (condChainBalancedDist m hm k z).map split =
        (pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).bind fun a =>
          (pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map (a, ·) :=
      pi_map_piEquivPiSubtypeProd P (fun _ => balancedPairDist m hm z)
    have hnotP : ¬P i := Nat.lt_irrefl i.1
    have hmap_pair :
        ((condChainBalancedDist m hm k z).map fun x => (prefFin (z, x), x i)) =
          ((condChainBalancedDist m hm k z).map split).map
            (fun ab => (prefFin (z, extLeft ab.1), ab.2 ⟨i, hnotP⟩)) := by
      rw [PMF.map_comp]
      congr 1; funext x
      exact Prod.ext (hpref_left x) rfl
    have hmap_left :
        ((condChainBalancedDist m hm k z).map fun x => prefFin (z, x)) =
          ((pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).map
            fun a => prefFin (z, extLeft a)) := by
      have h1 : ((condChainBalancedDist m hm k z).map fun x => prefFin (z, x)) =
          ((condChainBalancedDist m hm k z).map split).map (fun ab => prefFin (z,
            extLeft ab.1)) := by
        rw [PMF.map_comp]; congr 1; funext x; exact hpref_left x
      rw [h1, hpi_split, PMF.map_bind]
      calc ((pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).bind fun a =>
              ((pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map (a, ·)).map
                fun ab => prefFin (z, extLeft ab.1))
          = (pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).bind fun a =>
              PMF.pure (prefFin (z, extLeft a)) := by
            congr 1; funext a
            rw [PMF.map_comp]
            dsimp only [Function.comp_def]
            exact PMF.map_const _ _
        _ = (pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).map
              fun a => prefFin (z, extLeft a) :=
            (PMF.bind_pure_comp _ _).symm
    have hpi_eval_i :
        ((pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map
          fun b => b ⟨i, hnotP⟩) = balancedPairDist m hm z :=
      pi_map_eval (fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z) ⟨i, hnotP⟩
    rw [hmap_pair, hpi_split, PMF.map_bind]
    have hsimp :
        ((pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).bind fun a =>
          ((pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map (a, ·)).map
            fun ab => (prefFin (z, extLeft ab.1), ab.2 ⟨i, hnotP⟩)) =
        ((pi fun _ : {l : Fin k // P l} => balancedPairDist m hm z).map
            fun a => prefFin (z, extLeft a)).bind fun g =>
          (balancedPairDist m hm z).map (fun r => (g, r)) := by
      rw [PMF.bind_map]
      congr 1; funext a
      calc ((pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map (a, ·)).map
              (fun ab => (prefFin (z, extLeft ab.1), ab.2 ⟨i, hnotP⟩))
          = (pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map
              (fun x => (prefFin (z, extLeft a), x ⟨i, hnotP⟩)) := by
            rw [PMF.map_comp]; rfl
        _ = ((pi fun _ : {l : Fin k // ¬P l} => balancedPairDist m hm z).map
              (fun x => x ⟨i, hnotP⟩)).map (fun r => (prefFin (z, extLeft a), r)) := by
            rw [PMF.map_comp]; rfl
        _ = (balancedPairDist m hm z).map (fun r => (prefFin (z, extLeft a), r)) := by
            rw [hpi_eval_i]
    rw [hsimp, ← hmap_left, bind_map_prodMk_apply]
  -- Now compare point masses at every `p : BalancedString m × Fin (2 * m)`.
  have hmarg_eq : jointXi.map Prod.fst = jointZ.map Prod.fst := by
    simp only [jointXi, jointZ, PMF.map_comp, Function.comp_def]
  have hγXi : γ ∈ (jointXi.map Prod.fst).support := hmarg_eq.symm ▸ hγ
  have hjointZ_apply : ∀ z : Bool,
      jointZ (γ, z) =
        (2 : ℝ≥0∞)⁻¹ * ((condChainBalancedDist m hm k z).map fun x => prefFin (z, x)) γ := by
    intro z
    have hlaw : jointZ = (uniformOfFintype Bool).bind fun b =>
        ((condChainBalancedDist m hm k b).map fun x => prefFin (b, x)).map (·, b) := by
      simp only [jointZ, hardChainBalancedDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hmap_pair : ∀ (b : Bool) (p : PMF ↥(Finset.univ.image pref)),
        (p.map (·, b)) (γ, z) = if b = z then p γ else 0 := by
      intro b p
      rw [PMF.map_apply, tsum_eq_single γ]
      · simp [eq_comm]
      · intro x hx
        rw [ite_eq_right]
        intro h
        exact absurd (Prod.mk.inj h).1.symm hx
    rw [hlaw, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hmap_pair]
    cases z <;> simp
  have hjointXi_apply : ∀ p : BalancedString m × Fin (2 * m),
      jointXi (γ, p) = jointZ (γ, p.1.1 p.2) * balancedPairDist m hm (p.1.1 p.2) p := by
    intro p
    have hlaw : jointXi = (uniformOfFintype Bool).bind fun b =>
        (condChainBalancedDist m hm k b).map fun x => (prefFin (b, x), x i) := by
      simp only [jointXi, hardChainBalancedDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hlaw, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hfact,
      ← mul_assoc, ← hjointZ_apply]
    cases hp : p.1.1 p.2 <;>
      simp [balancedPairDist, uniformOfFinset_apply, hp]
  ext p
  rw [conditionalSnd_apply jointXi γ hγXi p, hjointXi_apply p, hmarg_eq,
    ENNReal.mul_div_right_comm, ← conditionalSnd_apply jointZ γ hγ (p.1.1 p.2)]
  -- Compare with `biasedIndexDist_eq_bind`!
  rw [biasedIndexDist_eq_bind m hm (q - 1 / 2) hq0 hq1]
  have hq_false : (conditionalSnd jointZ γ false).toReal = 1 - q := by
    have hsum := sum_toReal (conditionalSnd jointZ γ)
    rw [Fintype.sum_bool] at hsum
    linarith
  have hcoin_val : ∀ b : Bool,
      (if b then ENNReal.ofReal (1 / 2 + (q - 1 / 2))
       else ENNReal.ofReal (1 / 2 - (q - 1 / 2))) = conditionalSnd jointZ γ b := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (1 / 2 : ℝ) - (q - 1 / 2) = 1 - q by ring]
      apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)).mp
      rw [hq_false]
      exact ENNReal.toReal_ofReal (by linarith)
    · simp only [↓reduceIte, show (1 / 2 : ℝ) + (q - 1 / 2) = q by ring]
      apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)).mp
      exact ENNReal.toReal_ofReal (by linarith)
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, hcoin_val]
  cases hp : p.1.1 p.2 <;>
    simp [balancedPairDist, uniformOfFinset_apply, hp]

/-! ### Transcript entropy bound: Transcript entropy upper bound from success probability -/

/-- **Transcript entropy bound**: if a deterministic protocol `π` for `AUG-CHAIN_{2m, k}` (`k ≥ 1`)
has distributional error at most `1/3` under `𝒟`, then `H(Z | Γ) ≤ 24 / 25`. -/
theorem augChain_transcript_entropy_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k)
    (π : AugChainProtocol (2 * m) k)
    (herr : (augChainRandomizedCost (2 * m) k).distributionalError π
        (hardChainInputDist m hm k) (ChainRel (2 * m) k) ≤ 1 / 3) :
    let fullT : Bool × (Fin k → BalancedString m × Fin (2 * m)) → List (AugChainRound (2 * m)) :=
      fun ω => π.transcript (toChainInput ω.2)
    conditionalEntropy ((hardChainBalancedDist m hm k).map fun ω =>
      (toFiniteRange fullT ω, ω.1)) ≤ 24 / 25 := by
  classical
  intro fullT
  let g : {γ // γ ∈ Finset.univ.image fullT} → Bool := fun γ => π.output γ.1
  have herr' : ((hardChainBalancedDist m hm k).toOuterMeasure
      {ω | g (toFiniteRange fullT ω) ≠ ω.1}).toReal ≤ 1 / 3 := by
    refine le_trans ?_ herr
    unfold RandomizedCost.distributionalError Cslib.Probability.PMF.errorProb augChainRandomizedCost
    dsimp only
    rw [hardChainInputDist, PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ?_
    · calc ∑' x, ((fun ω => toChainInput ω.2) ⁻¹' {x | ¬ChainRel (2 * m) k x (π.eval x)}).indicator
            (hardChainBalancedDist m hm k) x
          ≤ ∑' x, (hardChainBalancedDist m hm k) x :=
            tsum_le_tsum fun x => Set.indicator_le_self _ _ x
        _ = 1 := PMF.tsum_coe _
    · refine tsum_le_tsum fun ω => ?_
      by_cases hsupp : ω ∈ (hardChainBalancedDist m hm k).support
      · by_cases hmem : ω ∈ {ω | g (toFiniteRange fullT ω) ≠ ω.1}
        · have hmem2 : ω ∈ (fun ω => toChainInput ω.2) ⁻¹'
              {x | ¬ChainRel (2 * m) k x (π.eval x)} := by
            intro hrel
            have h0 := hrel ⟨0, hk⟩
            have hans := mem_support_hardChainBalancedDist_answer hsupp ⟨0, hk⟩
            have heq : π.eval (toChainInput ω.2) = ω.1 := by
              simpa [toChainInput, hans] using h0.symm
            exact hmem heq
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
        · rw [Set.indicator_of_notMem hmem]
          exact bot_le
      · have hz : hardChainBalancedDist m hm k ω = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [Set.indicator_apply, hz]
  exact (fano_binary (hardChainBalancedDist m hm k) Prod.fst (toFiniteRange fullT) g
    (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) herr').trans binEntropyBits_one_third_le

/-! ### Round entropy lower bound: Step-by-step entropy drop via Biased Index -/

/-- Single-round entropy drop: for every round `i : Fin k`,
`H(Z | Γ_{<i}) - H(Z | Γ_{≤i}) ≤ (2 / (2m)) * (H(M_i | Γ_{<i}) + log₂(2m))`. -/
theorem augChain_round_entropy_drop (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (π : AugChainProtocol (2 * m) k) (i : Fin k) :
    let Ω := Bool × (Fin k → BalancedString m × Fin (2 * m))
    let pref : Ω → List (AugChainRound (2 * m)) :=
      fun ω => π.transcriptPrefix (toChainInput ω.2) i.1 (Nat.le_of_lt i.2)
    let next : Ω → List (AugChainRound (2 * m)) :=
      fun ω => π.transcriptPrefix (toChainInput ω.2) (i.1 + 1) i.2
    let msg_i : Ω → List Bool := fun ω => π.message (toChainInput ω.2) i
    let D := hardChainBalancedDist m hm k
    conditionalEntropy (D.map fun ω => (toFiniteRange pref ω, ω.1)) -
      conditionalEntropy (D.map fun ω => (toFiniteRange next ω, ω.1)) ≤
      (2 / (2 * (m : ℝ))) *
        (conditionalEntropy (D.map fun ω => (toFiniteRange pref ω, toFiniteRange msg_i ω)) +
          Real.logb 2 (2 * (m : ℝ))) := by
  classical
  intro Ω pref next msg_i D
  let PFin := {γ // γ ∈ Finset.univ.image pref}
  let MFin := {v // v ∈ Finset.univ.image msg_i}
  let NFin := {γ // γ ∈ Finset.univ.image next}
  let _ : Fintype PFin := show Fintype {γ // γ ∈ Finset.univ.image pref} from inferInstance
  let _ : Fintype MFin := show Fintype {v // v ∈ Finset.univ.image msg_i} from inferInstance
  let _ : Fintype NFin := show Fintype {γ // γ ∈ Finset.univ.image next} from inferInstance
  let _ : DecidableEq PFin := show DecidableEq {γ // γ ∈ Finset.univ.image pref} from inferInstance
  let _ : DecidableEq MFin := show DecidableEq {v // v ∈ Finset.univ.image msg_i} from inferInstance
  let _ : DecidableEq NFin := show DecidableEq {γ // γ ∈ Finset.univ.image next} from inferInstance
  let prefFin : Ω → PFin := toFiniteRange pref
  let msgFin : Ω → MFin := toFiniteRange msg_i
  let nextFin : Ω → NFin := toFiniteRange next
  let jointZ : PMF (PFin × Bool) := D.map fun ω => (prefFin ω, ω.1)
  let jointXi : PMF (PFin × (BalancedString m × Fin (2 * m))) := D.map fun ω => (prefFin ω, ω.2 i)
  have hmarg_eq : jointXi.map Prod.fst = jointZ.map Prod.fst := by
    simp only [jointXi, jointZ, PMF.map_comp, Function.comp_def]
  have hlaw_Xi : (jointXi.map Prod.fst).bind (fun γ => (conditionalSnd jointXi γ).map (γ, ·)) =
      jointXi := bind_conditionalSnd jointXi
  -- Deterministic message map at prefix `γ` into `MFin`.
  let dfltM : MFin :=
    ⟨msg_i (true, fun _ => (Classical.choice (nonempty_balancedString m), ⟨0, by omega⟩)),
      Finset.mem_image_of_mem msg_i (Finset.mem_univ _)⟩
  let fmsg (γ : PFin) (Y : BalancedString m) : MFin :=
    if h : π.send i γ.1 Y.1 ∈ Finset.univ.image msg_i then ⟨π.send i γ.1 Y.1, h⟩ else dfltM
  have hfmsg_eq : ∀ ω : Ω, fmsg (prefFin ω) (ω.2 i).1 = msgFin ω := by
    intro ω
    apply Subtype.ext
    have hmem : π.send i (prefFin ω).1 (ω.2 i).1.1 ∈ Finset.univ.image msg_i :=
      Finset.mem_image_of_mem msg_i (Finset.mem_univ ω)
    dsimp only [fmsg]
    rw [dite_eq_left hmem]
    rfl
  -- Step 1: `H(Z | Γ_{<i}) = ∑ γ, Pr[γ] * H₂(q_γ)`.
  have hH_prev :
      conditionalEntropy jointZ =
        ∑ γ : PFin, ((jointZ.map Prod.fst) γ).toReal *
          binEntropyBits (conditionalSnd jointZ γ true).toReal := by
    rw [conditionalEntropy_eq_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [entropy_bool, binEntropyBits_eq]
  -- Step 2: `H(M_i | Γ_{<i}) = ∑ γ, Pr[γ] * H(fmsg γ (X_i) | Γ_{<i} = γ)`.
  have hH_msg :
      conditionalEntropy (D.map fun ω => (prefFin ω, msgFin ω)) =
        ∑ γ : PFin, ((jointZ.map Prod.fst) γ).toReal *
          entropy ((conditionalSnd jointXi γ).map fun p => fmsg γ p.1) := by
    have hD_msg :
        (D.map fun ω => (prefFin ω, msgFin ω)) =
          jointXi.map fun q => (q.1, fmsg q.1 q.2.1) := by
      rw [show jointXi = D.map fun ω => (prefFin ω, ω.2 i) from rfl, PMF.map_comp]
      congr 1; funext ω
      exact Prod.ext rfl (hfmsg_eq ω).symm
    conv_lhs => rw [hD_msg, ← hlaw_Xi, PMF.map_bind]
    have hbind_eq :
        ((jointXi.map Prod.fst).bind fun γ =>
          ((conditionalSnd jointXi γ).map (γ, ·)).map fun q => (q.1, fmsg q.1 q.2.1)) =
        (jointXi.map Prod.fst).bind fun γ =>
          ((conditionalSnd jointXi γ).map fun p => fmsg γ p.1).map (γ, ·) := by
      congr 1; funext γ
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hbind_eq, conditionalEntropy_bind_pair, hmarg_eq]
  -- Step 3: `H(Z | Γ_{≤i}) = ∑ γ, Pr[γ] * H(Y(ρ) | fmsg γ Y, ρ, Y(<ρ) | Γ_{<i} = γ)`.
  have hH_next :
      conditionalEntropy (D.map fun ω => (nextFin ω, ω.1)) =
        ∑ γ : PFin, ((jointZ.map Prod.fst) γ).toReal *
          conditionalEntropy ((conditionalSnd jointXi γ).map fun p =>
            ((fmsg γ p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
    let pack (γ : PFin) (p : BalancedString m × Fin (2 * m)) :
        PFin × (MFin × Fin (2 * m) × (Fin (2 * m) → Option Bool)) :=
      (γ, (fmsg γ p.1, p.2, stringPrefix p.1.1 p.2))
    let unpack : PFin × (MFin × Fin (2 * m) × (Fin (2 * m) → Option Bool)) →
        List (AugChainRound (2 * m)) :=
      fun x => x.1.1 ++ [(x.2.1.1, x.2.2.1, x.2.2.2)]
    -- Note that on `D.support`, `ω.1 = (ω.2 i).1.1 (ω.2 i).2` and `next ω = unpack (pack ...)`.
    have hD_pack :
        conditionalEntropy (D.map fun ω => (nextFin ω, ω.1)) =
          conditionalEntropy (jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)) := by
      have hagree :
          (D.map fun ω => (nextFin ω, ω.1)) =
            (D.map fun ω => (nextFin ω, (ω.2 i).1.1 (ω.2 i).2)) := by
        refine map_congr_on_support D _ _ fun ω hω => ?_
        exact Prod.ext rfl (mem_support_hardChainBalancedDist_answer hω i).symm
      rw [hagree]
      have hinj_unpack : Function.Injective
          (fun x : PFin × (MFin × Fin (2 * m) × (Fin (2 * m) → Option Bool)) =>
            unpack x) := by
        intro a b hab
        have hlen : a.1.1.length = b.1.1.length := by
          have hlen_fn : ∀ (x : ChainInput (2 * m) k) (r : ℕ) (hr : r ≤ k),
              (π.transcriptPrefix x r hr).length = r := by
            intro x r hr
            induction r with
            | zero => rfl
            | succ r ihr => simp [AugChainProtocol.transcriptPrefix, ihr (Nat.le_of_succ_le hr)]
          obtain ⟨ωa, _, hωa⟩ := Finset.mem_image.mp a.1.2
          obtain ⟨ωb, _, hωb⟩ := Finset.mem_image.mp b.1.2
          rw [← hωa, ← hωb, hlen_fn, hlen_fn]
        have hsplit := List.append_inj hab hlen
        have h1 : a.1 = b.1 := Subtype.ext hsplit.1
        have hcons := List.cons.inj hsplit.2
        have hprod := Prod.mk.inj hcons.1
        have h21 : a.2.1 = b.2.1 := Subtype.ext hprod.1
        have h22 := Prod.mk.inj hprod.2
        exact Prod.ext h1 (Prod.ext h21 (Prod.ext h22.1 h22.2))
      have hunpack_eq : ∀ ω : Ω, unpack (pack (prefFin ω) (ω.2 i)) = next ω := by
        intro ω
        dsimp only [unpack, pack]
        rw [hfmsg_eq ω]
        have heq_idx : (⟨i.1, i.2⟩ : Fin k) = i := Fin.eta i i.2
        have hnext : next ω =
            pref ω ++ [(π.message (toChainInput ω.2) i, (ω.2 i).2,
              stringPrefix (ω.2 i).1.1 (ω.2 i).2)] := by
          change π.transcriptPrefix (toChainInput ω.2) (i.1 + 1) i.2 = _
          simp only [AugChainProtocol.transcriptPrefix, heq_idx, AugChainProtocol.message,
            toChainInput, pref]
        rw [hnext]
        rfl
      -- Instead of mapping to infinite `List`, factor through `NFin` directly!
      let toNFin : PFin × (MFin × Fin (2 * m) × (Fin (2 * m) → Option Bool)) →
          Option NFin :=
        fun x => if h : unpack x ∈ Finset.univ.image next then some ⟨unpack x, h⟩ else none
      have hmap_N :
          (jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)).map (fun q => (toNFin q.1, q.2)) =
            (D.map fun ω => (nextFin ω, (ω.2 i).1.1 (ω.2 i).2)).map (fun q => (some q.1, q.2)) := by
        rw [show jointXi = D.map fun ω => (prefFin ω, ω.2 i) from rfl, PMF.map_comp,
          PMF.map_comp, PMF.map_comp]
        congr 1; funext ω
        have hEq := hunpack_eq ω
        have hmem : unpack (pack (prefFin ω) (ω.2 i)) ∈ Finset.univ.image next := by
          rw [hEq]; exact Finset.mem_image_of_mem next (Finset.mem_univ ω)
        dsimp only [Function.comp_apply, toNFin]
        rw [dite_eq_left hmem]
        exact Prod.ext (congrArg some (Subtype.ext hEq)) rfl
      have hle1 :
          conditionalEntropy (jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)) ≤
            conditionalEntropy (D.map fun ω => (nextFin ω, (ω.2 i).1.1 (ω.2 i).2)) := by
        have h := conditionalEntropy_map_fst_ge
          (jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)) toNFin
        rw [hmap_N, conditionalEntropy_map_fst_injective _ (Option.some_injective _)] at h
        exact h
      -- Reverse direction: `toNFin` is injective on the support of `jointXi.map (pack ...)`.
      have hsupp_inj : Set.InjOn toNFin
          ((jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)).map Prod.fst).support := by
        intro x hx y hy hxy
        rw [PMF.map_comp] at hx hy
        obtain ⟨q₁, hq₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        obtain ⟨q₂, hq₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        obtain ⟨ω₁, _, hω₁⟩ := (PMF.mem_support_map_iff _ _ _).mp hq₁
        obtain ⟨ω₂, _, hω₂⟩ := (PMF.mem_support_map_iff _ _ _).mp hq₂
        have hq₁_eq : (prefFin ω₁, ω₁.2 i) = q₁ := hω₁
        have hq₂_eq : (prefFin ω₂, ω₂.2 i) = q₂ := hω₂
        subst hq₁_eq; subst hq₂_eq
        have heq1 := hunpack_eq ω₁
        have heq2 := hunpack_eq ω₂
        have hm1 : unpack (pack (prefFin ω₁) (ω₁.2 i)) ∈ Finset.univ.image next := by
          rw [heq1]; exact Finset.mem_image_of_mem next (Finset.mem_univ ω₁)
        have hm2 : unpack (pack (prefFin ω₂) (ω₂.2 i)) ∈ Finset.univ.image next := by
          rw [heq2]; exact Finset.mem_image_of_mem next (Finset.mem_univ ω₂)
        dsimp only [Function.comp_apply, toNFin] at hxy
        rw [dite_eq_left hm1, dite_eq_left hm2] at hxy
        exact hinj_unpack (congrArg Subtype.val (Option.some.inj hxy))
      -- Use `entropy_map_of_injOn` to establish equality!
      have hEq_ce :
          conditionalEntropy ((jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)).map
              fun q => (toNFin q.1, q.2)) =
            conditionalEntropy (jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)) := by
        let J := jointXi.map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)
        have hfst_map : (J.map fun q => (toNFin q.1, q.2)).map Prod.fst =
          (J.map Prod.fst).map toNFin := by
          simp only [PMF.map_comp, Function.comp_def]
        have hpair_inj : Set.InjOn (fun q : _ × Bool => (toNFin q.1, q.2)) J.support := by
          intro a ha b hb hab
          have ha1 : a.1 ∈ (J.map Prod.fst).support :=
            (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩
          have hb1 : b.1 ∈ (J.map Prod.fst).support :=
            (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩
          exact Prod.ext (hsupp_inj ha1 hb1 (Prod.mk.inj hab).1) (Prod.mk.inj hab).2
        rw [conditionalEntropy, conditionalEntropy, hfst_map,
          entropy_map_of_injOn J hpair_inj, entropy_map_of_injOn (J.map Prod.fst) hsupp_inj]
      rw [hmap_N, conditionalEntropy_map_fst_injective _ (Option.some_injective _)] at hEq_ce
      exact hEq_ce
    conv_lhs => rw [hD_pack, ← hlaw_Xi, PMF.map_bind]
    have hbind_eq :
        ((jointXi.map Prod.fst).bind fun γ =>
          ((conditionalSnd jointXi γ).map (γ, ·)).map fun q => (pack q.1 q.2, q.2.1.1 q.2.2)) =
        (jointXi.map Prod.fst).bind fun γ =>
          ((conditionalSnd jointXi γ).map fun p =>
            ((fmsg γ p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)).map fun r => ((γ, r.1),
              r.2) := by
      congr 1; funext γ
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hbind_eq, conditionalEntropy_bind_fst_pair, hmarg_eq]
  -- Step 4: Combine via Round marginal characterization and Augmented Biased Index (Biased index
  -- entropy lower bound) on each fiber `γ`!
  rw [hH_prev, hH_next, hH_msg, ← Finset.sum_sub_distrib,
    show Real.logb 2 (2 * (m : ℝ)) = ∑ γ : PFin, ((jointZ.map Prod.fst) γ).toReal *
      Real.logb 2 (2 * (m : ℝ)) by rw [← Finset.sum_mul, sum_toReal, one_mul],
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  by_cases hγ : γ ∈ (jointZ.map Prod.fst).support
  · have hobs := augChain_cond_eq_biasedIndex m hm k π i γ hγ
    set q : ℝ := (conditionalSnd jointZ γ true).toReal
    have hq0 : -(1 / 2 : ℝ) ≤ q - 1 / 2 := by
      have : 0 ≤ q := ENNReal.toReal_nonneg; linarith
    have hq1 : q - 1 / 2 ≤ 1 / 2 := by
      have : q ≤ 1 := toReal_apply_le_one _ _; linarith
    have hbi := augmented_biased_index_entropy_lower_bound m hm (q - 1 / 2) hq0 hq1 (fmsg γ)
    have hqeq : 1 / 2 + (q - 1 / 2) = q := by ring
    rw [hqeq, ← hobs] at hbi
    have hw_nn : 0 ≤ ((jointZ.map Prod.fst) γ).toReal := ENNReal.toReal_nonneg
    nlinarith
  · simp [(PMF.apply_eq_zero_iff (jointZ.map Prod.fst) γ).mpr hγ]

/-- **Round entropy lower bound (sum of conditional message entropies form)**: for any protocol
`π` for `AUG-CHAIN_{2m, k}`,
`1 - (2 / (2m)) * (∑ i, H(M_i | Γ_{<i}) + k log₂(2m)) ≤ H(Z | Γ)`. -/
theorem augChain_step_entropy_sum_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (π : AugChainProtocol (2 * m) k) :
    let Ω := Bool × (Fin k → BalancedString m × Fin (2 * m))
    let D := hardChainBalancedDist m hm k
    let fullT : Ω → List (AugChainRound (2 * m)) := fun ω => π.transcript (toChainInput ω.2)
    1 - (2 / (2 * (m : ℝ))) *
        ((∑ i : Fin k, conditionalEntropy (D.map fun ω =>
          (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
            (Nat.le_of_lt i.2)) ω,
           toFiniteRange (fun ω' : Ω => π.message (toChainInput ω'.2) i) ω))) +
         (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
      conditionalEntropy (D.map fun ω => (toFiniteRange fullT ω, ω.1)) := by
  classical
  intro Ω D fullT
  -- Define `h j = H(Z | Γ_{<j})` for `j ≤ k`.
  let h : (j : ℕ) → j ≤ k → ℝ := fun j hj =>
    conditionalEntropy (D.map fun ω =>
      (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) j hj) ω, ω.1))
  -- Base value `h 0 = H(Z) = 1`.
  have hh0 : h 0 (Nat.zero_le k) = 1 := by
    have hconst : ∀ ω : Ω,
        toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) 0 (Nat.zero_le k)) ω =
        ⟨[], Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩ := by
      intro ω; apply Subtype.ext; rfl
    have hmap :
        (D.map fun ω => (toFiniteRange (fun ω' : Ω =>
            π.transcriptPrefix (toChainInput ω'.2) 0 (Nat.zero_le k)) ω, ω.1)) =
          (D.map Prod.fst).map (⟨[], Finset.mem_image_of_mem _ (Finset.mem_univ
            (true, fun _ => (Classical.choice (nonempty_balancedString m), ⟨0, by omega⟩)))⟩,
              ·) := by
      rw [PMF.map_comp]
      rfl
    have hZ_unif : D.map Prod.fst = uniformOfFintype Bool := by
      calc D.map Prod.fst
          = (uniformOfFintype Bool).bind fun z =>
              (condChainBalancedDist m hm k z).map fun _ => z := by
            simp only [D, hardChainBalancedDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
        _ = (uniformOfFintype Bool).bind PMF.pure := by
            congr 1; funext z; exact PMF.map_const _ _
        _ = uniformOfFintype Bool := PMF.bind_pure _
    dsimp only [h]
    rw [hmap, conditionalEntropy_map_const, hZ_unif, entropy_uniform, Fintype.card_bool,
      Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  -- Telescope `h 0 - h k = ∑ i : Fin k, (h i - h (i + 1))`.
  have htele :
      h 0 (Nat.zero_le k) - h k le_rfl =
        ∑ i : Fin k, (h i.1 (Nat.le_of_lt i.2) - h (i.1 + 1) i.2) := by
    suffices haux : ∀ (r : ℕ) (hr : r ≤ k),
        h 0 (Nat.zero_le k) - h r hr =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r),
            (h i.1 (Nat.le_of_lt i.2) - h (i.1 + 1) i.2) by
      have hall : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by
        ext i; simp
      simpa only [hall] using haux k le_rfl
    intro r
    induction r with
    | zero =>
      intro hr
      simp
    | succ r ih =>
      intro hr
      have hfilt :
          Finset.univ.filter (fun i : Fin k => i.1 < r + 1) =
            insert ⟨r, hr⟩ (Finset.univ.filter fun i : Fin k => i.1 < r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨r, hr⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.1 < r) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hr)]
      ring
  have hsum_le :
      ∑ i : Fin k, (h i.1 (Nat.le_of_lt i.2) - h (i.1 + 1) i.2) ≤
        (2 / (2 * (m : ℝ))) *
          ((∑ i : Fin k, conditionalEntropy (D.map fun ω =>
            (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
              (Nat.le_of_lt i.2)) ω,
             toFiniteRange (fun ω' : Ω => π.message (toChainInput ω'.2) i) ω))) +
           (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) := by
    have hstep := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      fun i _ => augChain_round_entropy_drop m hm k π i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hstep
    exact hstep
  have hk_eq : h k le_rfl = conditionalEntropy (D.map fun ω => (toFiniteRange fullT ω, ω.1)) := rfl
  linarith

/-- **Round entropy lower bound**: for any protocol `π` for `AUG-CHAIN_{2m, k}`,
`1 - (12 / (2m)) * (H(M) + k log₂(2m)) ≤ H(Z | Γ)` (proved via the sharper `2 / (2m)` bound). -/
theorem augChain_det_entropy_lower_bound (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (π : AugChainProtocol (2 * m) k) :
    let Ω := Bool × (Fin k → BalancedString m × Fin (2 * m))
    let D := hardChainBalancedDist m hm k
    let fullT : Ω → List (AugChainRound (2 * m)) := fun ω => π.transcript (toChainInput ω.2)
    let allM : Ω → (Fin k → List Bool) := fun ω i => π.message (toChainInput ω.2) i
    1 - (12 / (2 * (m : ℝ))) *
        (entropy (D.map (toFiniteRange allM)) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
      conditionalEntropy (D.map fun ω => (toFiniteRange fullT ω, ω.1)) := by
  classical
  intro Ω D fullT allM
  have hstep := augChain_step_entropy_sum_le m hm k π
  -- Compare `∑ i, H(M_i | Γ_{<i}) ≤ ∑ i, H(M_i | M_{<i}) = H(M)`.
  let M_i (i : Fin k) : Ω →
    {v // v ∈ Finset.univ.image (fun ω : Ω => π.message (toChainInput ω.2) i)} :=
    toFiniteRange (fun ω : Ω => π.message (toChainInput ω.2) i)
  let Mtuple : Ω →
    ∀ i : Fin k, {v // v ∈ Finset.univ.image (fun ω : Ω => π.message (toChainInput ω.2) i)} :=
    fun ω i => M_i i ω
  have hM_ent : entropy (D.map Mtuple) = entropy (D.map (toFiniteRange allM)) := by
    let f : (∀ i : Fin k,
      {v // v ∈ Finset.univ.image (fun ω : Ω => π.message (toChainInput ω.2) i)}) →
        {v // v ∈ Finset.univ.image allM} :=
      fun t =>
        if h : (fun i => (t i).1) ∈ Finset.univ.image allM then ⟨fun i => (t i).1, h⟩
        else toFiniteRange allM (true, fun _ => (Classical.choice (nonempty_balancedString m), ⟨0,
          by omega⟩))
    have hmap : (D.map Mtuple).map f = D.map (toFiniteRange allM) := by
      rw [PMF.map_comp]
      congr 1; funext ω
      have hmem : (fun i => (Mtuple ω i).1) ∈ Finset.univ.image allM :=
        Finset.mem_image_of_mem allM (Finset.mem_univ ω)
      simp only [Function.comp_apply, f, dite_eq_left hmem]
      rfl
    have hinj : Set.InjOn f (D.map Mtuple).support := by
      intro t₁ ht₁ t₂ ht₂ h12
      obtain ⟨ω₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht₁
      obtain ⟨ω₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht₂
      have hm1 : (fun i => (Mtuple ω₁ i).1) ∈ Finset.univ.image allM :=
        Finset.mem_image_of_mem allM (Finset.mem_univ ω₁)
      have hm2 : (fun i => (Mtuple ω₂ i).1) ∈ Finset.univ.image allM :=
        Finset.mem_image_of_mem allM (Finset.mem_univ ω₂)
      simp only [f, dite_eq_left hm1, dite_eq_left hm2, Subtype.mk.injEq] at h12
      funext i
      exact Subtype.ext (congrFun h12 i)
    rw [← hmap, entropy_map_of_injOn _ hinj]
  have hchain := entropy_chain_rule_fin (D.map Mtuple)
  have hsum_le_HM :
      (∑ i : Fin k, conditionalEntropy (D.map fun ω =>
          (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
            (Nat.le_of_lt i.2)) ω, M_i i ω))) ≤
        entropy (D.map (toFiniteRange allM)) := by
    rw [← hM_ent, hchain]
    refine Finset.sum_le_sum fun i _ => ?_
    -- `M_{<i}` is a deterministic function of `Γ_{<i}` by `message_eq_of_transcriptPrefix_eq`.
    let pref_i : Ω → List (AugChainRound (2 * m)) :=
      fun ω => π.transcriptPrefix (toChainInput ω.2) i.1 (Nat.le_of_lt i.2)
    let extract (γ : {g // g ∈ Finset.univ.image pref_i}) :
        ∀ l : ↥((Finset.univ : Finset (Fin k)).filter (· < i)),
          {v // v ∈ Finset.univ.image (fun ω : Ω => π.message (toChainInput ω.2) l.1)} :=
      fun l =>
        let ω₀ := Classical.choose (Finset.mem_image.mp γ.2)
        M_i l.1 ω₀
    have hextract_eq : ∀ ω : Ω,
        extract (toFiniteRange pref_i ω) =
          ((Finset.univ : Finset (Fin k)).filter (· < i)).restrict (Mtuple ω) := by
      intro ω
      funext ⟨l, hl⟩
      have hli : l < i := (Finset.mem_filter.mp hl).2
      let γ := toFiniteRange pref_i ω
      have hspec := Classical.choose_spec (Finset.mem_image.mp γ.2)
      apply Subtype.ext
      exact π.message_eq_of_transcriptPrefix_eq hspec.2 hli
    have hdrop := conditionalEntropy_map_fst_ge
      (D.map fun ω => (toFiniteRange pref_i ω, M_i i ω)) extract
    have hmap_eq :
        ((D.map fun ω => (toFiniteRange pref_i ω, M_i i ω)).map fun q => (extract q.1, q.2)) =
          ((D.map Mtuple).map fun x =>
            (((Finset.univ : Finset (Fin k)).filter (· < i)).restrict x, x i)) := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1; funext ω
      exact Prod.ext (hextract_eq ω) rfl
    rwa [hmap_eq] at hdrop
  -- Compare `2 / (2m)` with `12 / (2m)` (both quantities inside parentheses are nonnegative).
  have hHM_nn : 0 ≤ entropy (D.map (toFiniteRange allM)) := entropy_nonneg _
  have hlog_nn : 0 ≤ (k : ℝ) * Real.logb 2 (2 * (m : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact mul_nonneg (Nat.cast_nonneg k) (Real.logb_nonneg one_lt_two h1)
  have hmR : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2_le_12 :
      (2 / (2 * (m : ℝ))) * (entropy (D.map (toFiniteRange allM)) +
        (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
      (12 / (2 * (m : ℝ))) * (entropy (D.map (toFiniteRange allM)) +
        (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) := by
    have hdiv : (2 : ℝ) / (2 * (m : ℝ)) ≤ 12 / (2 * (m : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hmR.le
    exact mul_le_mul_of_nonneg_right hdiv (by linarith)
  have hstep' :
      (2 / (2 * (m : ℝ))) *
          ((∑ i : Fin k, conditionalEntropy (D.map fun ω =>
            (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
              (Nat.le_of_lt i.2)) ω, M_i i ω))) +
           (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
        (2 / (2 * (m : ℝ))) *
          (entropy (D.map (toFiniteRange allM)) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### Kraft–Gibbs compression and deterministic lower bound for even `n = 2m` -/

/-- Kraft–Gibbs bound across all `k` rounds: `∑ i, H(M_i | Γ_{<i}) ≤ π.cost` for every
prefix-free blackboard protocol `π : AugChainProtocol (2 * m) k`. -/
theorem augChain_sum_condEntropy_le_cost (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (π : AugChainProtocol (2 * m) k) :
    let Ω := Bool × (Fin k → BalancedString m × Fin (2 * m))
    let D := hardChainBalancedDist m hm k
    (∑ i : Fin k, conditionalEntropy (D.map fun ω =>
      (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
        (Nat.le_of_lt i.2)) ω,
       toFiniteRange (fun ω' : Ω => π.message (toChainInput ω'.2) i) ω))) ≤
      (π.cost : ℝ) := by
  classical
  intro Ω D
  have hround : ∀ i : Fin k,
      conditionalEntropy (D.map fun ω =>
        (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
          (Nat.le_of_lt i.2)) ω,
         toFiniteRange (fun ω' : Ω => π.message (toChainInput ω'.2) i) ω)) ≤
        ∑ ω : Ω, (D ω).toReal * ((π.message (toChainInput ω.2) i).length : ℝ) := by
    intro i
    let pref_i : Ω → List (AugChainRound (2 * m)) :=
      fun ω => π.transcriptPrefix (toChainInput ω.2) i.1 (Nat.le_of_lt i.2)
    let msg_i : Ω → List Bool := fun ω => π.message (toChainInput ω.2) i
    refine conditionalEntropy_map_le_expected_length_of_isPrefixFree D
      (toFiniteRange pref_i) (toFiniteRange msg_i) msg_i ?_ ?_
    · intro o x hx y hy hxy
      rcases hx with ⟨ω₁, ⟨_, hω₁⟩, rfl⟩
      rcases hy with ⟨ω₂, ⟨_, hω₂⟩, rfl⟩
      have ho₁ : pref_i ω₁ = o.1 := congrArg Subtype.val hω₁
      have ho₂ : pref_i ω₂ = o.1 := congrArg Subtype.val hω₂
      exact π.prefixFree i o.1
        _ ⟨(toChainInput ω₁.2 i).1, by simp [msg_i, AugChainProtocol.message, ← ho₁, pref_i]⟩
        _ ⟨(toChainInput ω₂.2 i).1, by simp [msg_i, AugChainProtocol.message, ← ho₂, pref_i]⟩ hxy
    · intro ω₁ _ ω₂ _ _ hmsg
      exact Subtype.ext hmsg
  calc (∑ i : Fin k, conditionalEntropy (D.map fun ω =>
        (toFiniteRange (fun ω' : Ω => π.transcriptPrefix (toChainInput ω'.2) i.1
          (Nat.le_of_lt i.2)) ω,
         toFiniteRange (fun ω' : Ω => π.message (toChainInput ω'.2) i) ω)))
      ≤ ∑ i : Fin k, ∑ ω : Ω, (D ω).toReal * ((π.message (toChainInput ω.2) i).length : ℝ) :=
        Finset.sum_le_sum fun i _ => hround i
    _ = ∑ ω : Ω, (D ω).toReal * (π.totalBits (toChainInput ω.2) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum, AugChainProtocol.totalBits, Nat.cast_sum]
    _ ≤ ∑ ω : Ω, (D ω).toReal * (π.cost : ℝ) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hω : ω ∈ D.support
        · have hprom : toChainInput ω.2 ∈ ChainPromise (2 * m) k :=
            ⟨ω.1, fun i => mem_support_hardChainBalancedDist_answer hω i⟩
          have hle : (π.totalBits (toChainInput ω.2) : ℝ) ≤ π.cost := by
            exact_mod_cast π.totalBits_le_cost hprom
          exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
        · simp [(PMF.apply_eq_zero_iff D ω).mpr hω]
    _ = (π.cost : ℝ) := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- Deterministic lower bound for `AUG-CHAIN_{2m, k}` (`m ≥ 1, k ≥ 1`): any deterministic
protocol erring with probability at most `1/3` under `𝒟` has cost at least
`(2m) / 50 - k * log₂(2m)`. -/
theorem augChain_det_lower_bound_even (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k)
    (π : AugChainProtocol (2 * m) k)
    (herr : (augChainRandomizedCost (2 * m) k).distributionalError π
        (hardChainInputDist m hm k) (ChainRel (2 * m) k) ≤ 1 / 3) :
    (2 * (m : ℝ)) / 50 - (k : ℝ) * Real.logb 2 (2 * (m : ℝ)) ≤ (π.cost : ℝ) := by
  have h11 := augChain_transcript_entropy_le m hm k hk π herr
  have h12 := augChain_step_entropy_sum_le m hm k π
  have hkraft := augChain_sum_condEntropy_le_cost m hm k π
  have hmR : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hcomb : 1 - (2 / (2 * (m : ℝ))) * ((π.cost : ℝ) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
      24 / 25 := by
    have hmono :
        (2 / (2 * (m : ℝ))) * ((∑ i : Fin k, conditionalEntropy
            ((hardChainBalancedDist m hm k).map fun ω =>
              (toFiniteRange (fun ω' => π.transcriptPrefix (toChainInput ω'.2) i.1
                (Nat.le_of_lt i.2)) ω,
               toFiniteRange (fun ω' => π.message (toChainInput ω'.2) i) ω))) +
          (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) ≤
        (2 / (2 * (m : ℝ))) * ((π.cost : ℝ) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmul : (1 / 25 : ℝ) * (2 * (m : ℝ)) ≤
    2 * ((π.cost : ℝ) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) := by
    have h1 : 1 / 25 ≤
      (2 / (2 * (m : ℝ))) * ((π.cost : ℝ) + (k : ℝ) * Real.logb 2 (2 * (m : ℝ))) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hmR.le
    rw [mul_right_comm, div_mul_cancel₀ _ hmR.ne'] at h2
    linarith
  linarith

/-! ### Padding reduction `n → n + 1` and base case `n = 1` -/

/-- Padding an `n`-bit string with `false` at position `n`. -/
private def padString {n : ℕ} (X : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc X false

/-- Embedding a `ChainInput n k` into `ChainInput (n + 1) k` by padding strings with `false` at
position `n` and preserving indices via `Fin.castSucc`. -/
private def padInput {n k : ℕ} (inp : ChainInput n k) : ChainInput (n + 1) k :=
  fun i => (padString (inp i).1, (inp i).2.castSucc)

/-- Translating an `AugChainRound n` to an `AugChainRound (n + 1)` by extending the prefix with
`none` at position `n`. -/
private def padRound {n : ℕ} (r : AugChainRound n) : AugChainRound (n + 1) :=
  (r.1, r.2.1.castSucc, Fin.snoc r.2.2 none)

/-- Pull back a protocol for `AUG-CHAIN_{n + 1, k}` to `AUG-CHAIN_{n, k}`
without increasing cost. -/
private def pullBackAugProtocol {n k : ℕ} (π : AugChainProtocol (n + 1) k) :
    AugChainProtocol n k where
  send i γ X := π.send i (γ.map padRound) (padString X)
  prefixFree i γ x hx y hy hxy := by
    rcases hx with ⟨X₁, rfl⟩
    rcases hy with ⟨X₂, rfl⟩
    exact π.prefixFree i (γ.map padRound) _ ⟨padString X₁, rfl⟩ _ ⟨padString X₂, rfl⟩ hxy
  output γ := π.output (γ.map padRound)

private theorem padRound_stringPrefix {n : ℕ} (X : Fin n → Bool) (σ : Fin n) :
    Fin.snoc (stringPrefix X σ) none = stringPrefix (padString X) σ.castSucc := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc, stringPrefix_apply, show ¬(Fin.last n < σ.castSucc) from
      not_lt.mpr (Fin.le_last _)]
  · intro i
    simp only [Fin.snoc_castSucc, stringPrefix_apply, padString, Fin.castSucc_lt_castSucc_iff]

private theorem pullBackAugProtocol_transcriptPrefix {n k : ℕ} (π : AugChainProtocol (n + 1) k)
    (inp : ChainInput n k) (j : ℕ) (hj : j ≤ k) :
    ((pullBackAugProtocol π).transcriptPrefix inp j hj).map padRound =
      π.transcriptPrefix (padInput inp) j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep :
        (pullBackAugProtocol π).transcriptPrefix inp (j + 1) hj =
          (pullBackAugProtocol π).transcriptPrefix inp j (Nat.le_of_succ_le hj) ++
            [((pullBackAugProtocol π).send ⟨j, hj⟩
                ((pullBackAugProtocol π).transcriptPrefix inp j (Nat.le_of_succ_le hj))
                (inp ⟨j, hj⟩).1,
              (inp ⟨j, hj⟩).2, stringPrefix (inp ⟨j, hj⟩).1 (inp ⟨j, hj⟩).2)] := rfl
    have hsend : ∀ idx γ X,
        (pullBackAugProtocol π).send idx γ X = π.send idx (γ.map padRound) (padString X) :=
      fun _ _ _ => rfl
    have hrhs :
        π.transcriptPrefix (padInput inp) (j + 1) hj =
          π.transcriptPrefix (padInput inp) j (Nat.le_of_succ_le hj) ++
            [(π.send ⟨j, hj⟩ (π.transcriptPrefix (padInput inp) j (Nat.le_of_succ_le hj))
                (padInput inp ⟨j, hj⟩).1,
              (padInput inp ⟨j, hj⟩).2,
              stringPrefix (padInput inp ⟨j, hj⟩).1 (padInput inp ⟨j, hj⟩).2)] := rfl
    rw [hstep, hrhs, List.map_append, List.map_cons, List.map_nil, hsend,
      ih (Nat.le_of_succ_le hj)]
    simp only [padRound, padInput, padRound_stringPrefix]

/-- Monotonicity of `AUG-CHAIN` complexity in string length `n`:
`augChainComplexity n k ε ≤ augChainComplexity (n + 1) k ε`. -/
theorem augChainComplexity_le_succ (n k : ℕ) (ε : ℝ) :
    augChainComplexity n k ε ≤ augChainComplexity (n + 1) k ε := by
  have hrel : ChainRel n k = fun x z => ChainRel (n + 1) k (padInput x) z := by
    funext x z
    simp [ChainRel, padInput, padString, Fin.snoc_castSucc]
  rw [augChainComplexity, hrel]
  refine RandomizedCost.ecomplexity_comap_le (C := augChainRandomizedCost n k)
    (C' := augChainRandomizedCost (n + 1) k) pullBackAugProtocol padInput ?_ ?_ ?_
  · intro π inp
    have he1 : (augChainRandomizedCost n k).eval (pullBackAugProtocol π) inp =
        (pullBackAugProtocol π).output ((pullBackAugProtocol π).transcriptPrefix inp k le_rfl) :=
      rfl
    have he2 : (augChainRandomizedCost (n + 1) k).eval π (padInput inp) =
        π.output (π.transcriptPrefix (padInput inp) k le_rfl) := rfl
    have hout : ∀ γ, (pullBackAugProtocol π).output γ = π.output (γ.map padRound) :=
      fun _ => rfl
    rw [he1, he2, hout, pullBackAugProtocol_transcriptPrefix]
  · intro π
    refine AugChainProtocol.cost_le_of_forall _ fun inp hinp => ?_
    have hprom : padInput inp ∈ ChainPromise (n + 1) k := by
      rcases hinp with ⟨z, hz⟩
      refine ⟨z, fun i => ?_⟩
      simpa [padInput, padString, Fin.snoc_castSucc] using hz i
    have hbits : (pullBackAugProtocol π).totalBits inp = π.totalBits (padInput inp) := by
      simp only [AugChainProtocol.totalBits]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm1 : (pullBackAugProtocol π).message inp i =
          (pullBackAugProtocol π).send i
            ((pullBackAugProtocol π).transcriptPrefix inp i.1 (Nat.le_of_lt i.2)) (inp i).1 :=
        rfl
      have hm2 : π.message (padInput inp) i =
          π.send i (π.transcriptPrefix (padInput inp) i.1 (Nat.le_of_lt i.2))
            (padInput inp i).1 := rfl
      have hsend : ∀ idx γ X,
          (pullBackAugProtocol π).send idx γ X = π.send idx (γ.map padRound) (padString X) :=
        fun _ _ _ => rfl
      rw [hm1, hm2, hsend, pullBackAugProtocol_transcriptPrefix]
      rfl
    rw [hbits]
    exact π.totalBits_le_cost hprom
  · intro inp ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    simpa [padInput, padString, Fin.snoc_castSucc] using hz i

/-- Base case `n = 1`: any deterministic protocol for `AUG-CHAIN_{1, k}` (`k ≥ 1`) with error
at most `1/3` on uniform constant inputs must send at least `1` bit. -/
private theorem augChain_one_cost_ge_one (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ augChainComplexity 1 k (1 / 3) := by
  let inpOfBool : Bool → ChainInput 1 k := fun z _ => (fun _ => z, ⟨0, by omega⟩)
  let ν : PMF (ChainInput 1 k) := (uniformOfFintype Bool).map inpOfBool
  have hν_prom : ∀ inp ∈ ν.support, inp ∈ ChainPromise 1 k := by
    intro inp hinp
    obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hinp
    exact ⟨z, fun _ => rfl⟩
  refine le_trans
    (b := (augChainRandomizedCost 1 k).distributionalComplexity (1 / 3) (ChainRel 1 k) ν) ?_
    ((augChainRandomizedCost 1 k).distributionalComplexity_le_ecomplexity hν_prom)
  rw [RandomizedCost.le_distributionalComplexity_iff]
  intro π herr
  norm_cast
  by_contra hlt
  dsimp only [augChainRandomizedCost] at hlt
  have hcost0 : π.cost = 0 := by omega
  have hmsg0 : ∀ (z : Bool) (i : Fin k), π.message (inpOfBool z) i = [] := by
    intro z i
    have hbits : π.totalBits (inpOfBool z) ≤ 0 :=
      hcost0 ▸ π.totalBits_le_cost ⟨z, fun _ => rfl⟩
    have hle : (π.message (inpOfBool z) i).length ≤ π.totalBits (inpOfBool z) :=
      Finset.single_le_sum (f := fun j : Fin k => (π.message (inpOfBool z) j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact List.eq_nil_of_length_eq_zero (by omega)
  have htr_eq : ∀ (j : ℕ) (hj : j ≤ k),
      π.transcriptPrefix (inpOfBool false) j hj = π.transcriptPrefix (inpOfBool true) j hj := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [AugChainProtocol.transcriptPrefix]
      have hprev := ih (Nat.le_of_succ_le hj)
      have hm_f : π.send ⟨j, hj⟩ (π.transcriptPrefix (inpOfBool false) j (Nat.le_of_succ_le hj))
          (inpOfBool false ⟨j, hj⟩).1 = [] := hmsg0 false ⟨j, hj⟩
      have hm_t : π.send ⟨j, hj⟩ (π.transcriptPrefix (inpOfBool true) j (Nat.le_of_succ_le hj))
          (inpOfBool true ⟨j, hj⟩).1 = [] := hmsg0 true ⟨j, hj⟩
      have hpref_eq : stringPrefix (inpOfBool false ⟨j, hj⟩).1 (inpOfBool false ⟨j, hj⟩).2 =
          stringPrefix (inpOfBool true ⟨j, hj⟩).1 (inpOfBool true ⟨j, hj⟩).2 := by
        funext l
        have hl : l = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hl
        simp [stringPrefix_apply, inpOfBool]
      rw [hm_f, hprev, hm_t, hpref_eq]
  have heval_eq : π.eval (inpOfBool false) = π.eval (inpOfBool true) := by
    simp only [AugChainProtocol.eval, AugChainProtocol.transcript, htr_eq k le_rfl]
  -- Under `ν`, the protocol fails on exactly one of `false` or `true`, giving error `1/2 > 1/3`.
  have herr_half : (augChainRandomizedCost 1 k).distributionalError π ν (ChainRel 1 k) = 1 / 2 := by
    classical
    unfold RandomizedCost.distributionalError Cslib.Probability.PMF.errorProb augChainRandomizedCost
    dsimp only [ν]
    rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_uniformOfFintype_toReal]
    have hcard :
        (Finset.univ.filter fun b : Bool => ¬ChainRel 1 k (inpOfBool b)
          (π.eval (inpOfBool b))).card =
          1 := by
      have hrel : ∀ b : Bool,
          ChainRel 1 k (inpOfBool b) (π.eval (inpOfBool b)) ↔ π.eval (inpOfBool false) = b := by
        intro b
        constructor
        · intro h
          have h0 := h ⟨0, hk⟩
          dsimp only [inpOfBool] at h0
          cases b
          · exact h0.symm
          · exact heval_eq.trans h0.symm
        · intro h i
          have hbe : π.eval (inpOfBool b) = b := by
            cases b
            · exact h
            · rw [← heval_eq]; exact h
          simpa [inpOfBool] using hbe.symm
      cases hb : π.eval (inpOfBool false)
      · have hfilt : (Finset.univ.filter fun b : Bool =>
            ¬ChainRel 1 k (inpOfBool b) (π.eval (inpOfBool b))) = {true} := by
          ext b; simp [hrel, hb]
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (Finset.univ.filter fun b : Bool =>
            ¬ChainRel 1 k (inpOfBool b) (π.eval (inpOfBool b))) = {false} := by
          ext b; simp [hrel, hb]
        rw [hfilt, Finset.card_singleton]
    have hcard' : (Finset.univ.filter fun x : Bool =>
        x ∈ inpOfBool ⁻¹' {a | ¬ChainRel 1 k a (π.eval a)}).card = 1 := by
      simpa [Set.mem_preimage, Set.mem_ofPred_eq] using hcard
    rw [hcard', Fintype.card_bool]
    norm_num
  linarith

/-! ### Main Theorems: Augmented and standard chained index lower bounds -/

/-- **Augmented chained index lower bound** (Optimal communication lower bound for
`AUG-CHAIN_{n, k}`): for all `n ≥ 1` and `k ≥ 1`, any public-coin protocol solving
`AUG-CHAIN_{n, k}` with probability of success at least `2/3` (error at most `1/3`) and
worst-case communication cost at most `s` satisfies `s ≥ n / 100 - k * log₂ n`. -/
theorem augChainComplexity_lower_bound {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : augChainComplexity n k (1 / 3) ≤ s) :
    (n : ℝ) / 100 - (k : ℝ) * Real.logb 2 n ≤ (s : ℝ) := by
  -- Helper for even `n = 2 * m ≥ 2` via Yao's principle
  -- (`distributionalComplexity_le_ecomplexity`).
  have heven : ∀ {m : ℕ}, 1 ≤ m → augChainComplexity (2 * m) k (1 / 3) ≤ s →
      (2 * (m : ℝ)) / 50 - (k : ℝ) * Real.logb 2 (2 * (m : ℝ)) ≤ (s : ℝ) := by
    intro m hm hle
    have hyao : (augChainRandomizedCost (2 * m) k).distributionalComplexity (1 / 3)
        (ChainRel (2 * m) k) (hardChainInputDist m hm k) ≤ s :=
      ((augChainRandomizedCost (2 * m) k).distributionalComplexity_le_ecomplexity
        (fun _ hx => mem_support_hardChainInputDist_promise hx)).trans hle
    obtain ⟨π, herr, hcost⟩ := RandomizedCost.distributionalComplexity_le_iff.mp hyao
    have hdet := augChain_det_lower_bound_even m hm k hk π herr
    have hcostR : (π.cost : ℝ) ≤ s := by exact_mod_cast hcost
    linarith
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hge1 := (augChain_one_cost_ge_one k hk).trans hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (ENat.natCast_le_natCast.mp hge1)
    simp only [Nat.cast_one, Real.logb_one, mul_zero, sub_zero]
    linarith
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hs ⊢
      have h := heven hm hs
      have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      push_cast
      linarith
    · have hm : 1 ≤ m := by omega
      have hpad : augChainComplexity (2 * m) k (1 / 3) ≤ s :=
        (augChainComplexity_le_succ (2 * m) k (1 / 3)).trans hs
      have h := heven hm hpad
      have hlog : Real.logb 2 (2 * (m : ℝ)) ≤ Real.logb 2 ((2 * m + 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by push_cast; linarith)
      have hhalf : ((2 * m + 1 : ℕ) : ℝ) / 100 ≤ (2 * (m : ℝ)) / 50 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast; linarith
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

/-- **Chained index lower bound** (Optimal communication lower bound for `CHAIN_{n, k}`):
for all `n ≥ 1` and `k ≥ 1`, any public-coin protocol solving `CHAIN_{n, k}` with probability of
success at least `2/3` (error at most `1/3`) and worst-case communication cost at most `s`
satisfies `s ≥ n / 100 - k * log₂ n`. -/
theorem chainComplexity_lower_bound {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : chainComplexity n k (1 / 3) ≤ s) :
    (n : ℝ) / 100 - (k : ℝ) * Real.logb 2 n ≤ (s : ℝ) :=
  augChainComplexity_lower_bound hn hk
    ((augChainComplexity_le_chainComplexity n k (1 / 3)).trans hs)

/-- Corollary for `k = o(n / log n)`: whenever `k * log₂ n ≤ n / 200`, `CHAIN_{n, k}` requires
at least `n / 200` bits of communication. -/
theorem chain_linear_lower_bound {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hsmall : (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 200)
    (hs : chainComplexity n k (1 / 3) ≤ s) :
    (n : ℝ) / 200 ≤ (s : ℝ) := by
  have h := chainComplexity_lower_bound hn hk hs
  linarith

end CslibFrontier.Computability.Communication
