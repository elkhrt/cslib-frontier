module

public import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Probability.PMF.Event

/-!
# Fixed-weight set disjointness and output negation

This module extends the public-coin randomized communication complexity lower bound for set
disjointness (`Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`) to
**fixed-weight set disjointness**, where both Alice and Bob receive `u`-bit strings of exact
Hamming weight `m`, and proves that negating the Boolean output of a communication problem
preserves public-coin randomized communication complexity.

## Main definitions

* `Cslib.Communication.hammingWeight`: the Hamming weight (number of `true` coordinates) of a
  finite bit-string.
* `Cslib.Communication.disjFixedWeight`: set disjointness restricted to pairs of `u`-bit strings
  of exact Hamming weight `m`.

## Main results

* `Cslib.Communication.PublicCoin.ecomplexityFun_not_le`: negating the Boolean output of a
  two-party function does not increase its public-coin `ε`-error communication complexity.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjFixedWeight_add`: whenever
  `3 * m ≤ u`, fixed-weight set disjointness on `u`-bit strings of Hamming weight `m` has
  public-coin `1 / 3`-error communication complexity `Ω(m)` (explicitly
  `m ≤ 2 ^ 16 * R_{1/3}(disjFixedWeight u m) + 2 ^ 12`), proved via disjoint-block Hamming-weight
  padding.
-/

public section

namespace Cslib.Communication

open Finset Cslib

/-! ### Output Negation -/

/-- Negate the Boolean output at every leaf of a deterministic communication protocol without
changing its depth. -/
private def negateProtocol {X Y : Type*} : Protocol X Y Bool → Protocol X Y Bool
  | .output b => .output (!b)
  | .alice f p₀ p₁ => .alice f (negateProtocol p₀) (negateProtocol p₁)
  | .bob g p₀ p₁ => .bob g (negateProtocol p₀) (negateProtocol p₁)

private theorem run_negateProtocol {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    (negateProtocol p).run x y = !p.run x y := by
  induction p with
  | output b => rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [negateProtocol, Protocol.run]
    cases f x <;> simp [ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [negateProtocol, Protocol.run]
    cases g y <;> simp [ih₀, ih₁]

private theorem depth_negateProtocol {X Y : Type*} (p : Protocol X Y Bool) :
    (negateProtocol p).depth = p.depth := by
  induction p with
  | output b => rfl
  | alice f p₀ p₁ ih₀ ih₁ => simp [negateProtocol, Protocol.depth, ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ => simp [negateProtocol, Protocol.depth, ih₀, ih₁]

/-- Negating the Boolean output of a two-party function does not increase its public-coin
randomized communication complexity. -/
theorem PublicCoin.ecomplexityFun_not_le {X Y : Type*} (ε : ℝ) (f : X → Y → Bool) :
    PublicCoin.ecomplexityFun ε (fun x y => !f x y) ≤ PublicCoin.ecomplexityFun ε f := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  let μ' : PublicCoin X Y Bool := μ.map negateProtocol
  have hsol : μ'.Solves ε (fun x y z => (!f x y) = z) Set.univ Set.univ := by
    intro x _ y _
    refine le_trans ?_ (hμ x trivial y trivial)
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    simp only [μ', PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ ?_)
    rintro p ⟨hp, _⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, run_negateProtocol] at hp ⊢
    intro heq
    exact hp (congrArg Bool.not heq)
  have hdepth : μ'.depth ≤ μ.depth := by
    rw [PublicCoin.depth, Probability.PMF.maxCost_le_iff]
    intro p hp
    simp only [μ', PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [depth_negateProtocol]
    exact PublicCoin.depth_le_depth hq
  exact (PublicCoin.ecomplexity_le_depth hsol).trans hdepth

/-! ### Fixed-Weight Set Disjointness -/

/-- Hamming weight (number of `true` coordinates) of a `BitString u`. -/
@[expose] def hammingWeight {u : ℕ} (x : BitString u) : ℕ :=
  #{i : Fin u | x i = true}

/-- Fixed-weight set disjointness on `u`-bit strings of exact Hamming weight `m`. -/
@[expose] def disjFixedWeight (u m : ℕ) :
    {x : BitString u // hammingWeight x = m} →
    {y : BitString u // hammingWeight y = m} → Bool :=
  fun x y => disjointness x.1 y.1

private def padAlice {u m : ℕ} (x : BitString m) : BitString u :=
  fun i =>
    if h1 : i.val < m then x ⟨i.val, h1⟩
    else if i.val < 2 * m then decide (i.val - m < m - hammingWeight x)
    else false

private def padBob {u m : ℕ} (y : BitString m) : BitString u :=
  fun i =>
    if h1 : i.val < m then y ⟨i.val, h1⟩
    else if i.val < 2 * m then false
    else if i.val < 3 * m then decide (i.val - 2 * m < m - hammingWeight y)
    else false

private theorem hammingWeight_le {m : ℕ} (x : BitString m) : hammingWeight x ≤ m := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => x i = true)

private theorem hammingWeight_padAlice {u m : ℕ} (hum : 3 * m ≤ u) (x : BitString m) :
    hammingWeight (padAlice (u := u) x) = m := by
  unfold hammingWeight
  let S₁ : Finset (Fin u) := Finset.univ.filter fun i => i.val < m ∧ padAlice (u := u) x i = true
  let S₂ : Finset (Fin u) :=
    Finset.univ.filter fun i => m ≤ i.val ∧ i.val < 2 * m ∧ padAlice (u := u) x i = true
  have hpart : (Finset.univ.filter fun i : Fin u => padAlice (u := u) x i = true) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases h1 : i.val < m
      · exact Or.inl ⟨h1, hi⟩
      · by_cases h2 : i.val < 2 * m
        · exact Or.inr ⟨by omega, h2, hi⟩
        · simp [padAlice, h1, h2] at hi
    · rintro (⟨_, hi⟩ | ⟨_, _, hi⟩) <;> exact hi
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    omega
  have hcard₁ : S₁.card = hammingWeight x := by
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, htrue⟩ := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [padAlice, h1] using htrue
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp [S₁, padAlice, j.isLt, hj]
  have hcard₂ : S₂.card = m - hammingWeight x := by
    have hle : m - hammingWeight x ≤ m := Nat.sub_le m _
    have heq : S₂.card = (Finset.range (m - hammingWeight x)).card := by
      refine Finset.card_bij (fun i _ => i.val - m) ?_ ?_ ?_
      · intro i hi
        obtain ⟨h1, h2, htrue⟩ := (Finset.mem_filter.mp hi).2
        have hnot1 : ¬ i.val < m := by omega
        simp only [padAlice, hnot1, h2, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at htrue
        exact Finset.mem_range.mpr htrue
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2.1
        have h2 := (Finset.mem_filter.mp hi₂).2.1
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨m + r, by omega⟩, ?_, by simp⟩
        have hnot1 : ¬ m + r < m := by omega
        have h2 : m + r < 2 * m := by omega
        simp [S₂, padAlice, hnot1, h2, hr]
    simpa using heq
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]
  have hle := hammingWeight_le x
  omega

private theorem hammingWeight_padBob {u m : ℕ} (hum : 3 * m ≤ u) (y : BitString m) :
    hammingWeight (padBob (u := u) y) = m := by
  unfold hammingWeight
  let S₁ : Finset (Fin u) := Finset.univ.filter fun i => i.val < m ∧ padBob (u := u) y i = true
  let S₂ : Finset (Fin u) :=
    Finset.univ.filter fun i => 2 * m ≤ i.val ∧ i.val < 3 * m ∧ padBob (u := u) y i = true
  have hpart : (Finset.univ.filter fun i : Fin u => padBob (u := u) y i = true) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases h1 : i.val < m
      · exact Or.inl ⟨h1, hi⟩
      · by_cases h2 : i.val < 2 * m
        · simp [padBob, h1, h2] at hi
        · by_cases h3 : i.val < 3 * m
          · exact Or.inr ⟨by omega, h3, hi⟩
          · simp [padBob, h1, h2, h3] at hi
    · rintro (⟨_, hi⟩ | ⟨_, _, hi⟩) <;> exact hi
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    omega
  have hcard₁ : S₁.card = hammingWeight y := by
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, htrue⟩ := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [padBob, h1] using htrue
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp [S₁, padBob, j.isLt, hj]
  have hcard₂ : S₂.card = m - hammingWeight y := by
    have hle : m - hammingWeight y ≤ m := Nat.sub_le m _
    have heq : S₂.card = (Finset.range (m - hammingWeight y)).card := by
      refine Finset.card_bij (fun i _ => i.val - 2 * m) ?_ ?_ ?_
      · intro i hi
        obtain ⟨h2, h3, htrue⟩ := (Finset.mem_filter.mp hi).2
        have hnot1 : ¬ i.val < m := by omega
        have hnot2 : ¬ i.val < 2 * m := by omega
        simp only [padBob, hnot1, hnot2, h3, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at htrue
        exact Finset.mem_range.mpr htrue
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2.1
        have h2 := (Finset.mem_filter.mp hi₂).2.1
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨2 * m + r, by omega⟩, ?_, by simp⟩
        have hnot1 : ¬ 2 * m + r < m := by omega
        have hnot2 : ¬ 2 * m + r < 2 * m := by omega
        have h3 : 2 * m + r < 3 * m := by omega
        simp [S₂, padBob, hnot1, hnot2, h3, hr]
    simpa using heq
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]
  have hle := hammingWeight_le y
  omega

private theorem disjointness_pad {u m : ℕ} (hum : 3 * m ≤ u) (x y : BitString m) :
    disjointness (padAlice (u := u) x) (padBob (u := u) y) = disjointness x y := by
  unfold disjointness
  refine decide_eq_decide.mpr ⟨fun h j => ?_, fun h i => ?_⟩
  · have hi := h ⟨j.val, by omega⟩
    simpa [padAlice, padBob, j.isLt] using hi
  · by_cases h1 : i.val < m
    · simpa [padAlice, padBob, h1] using h ⟨i.val, h1⟩
    · by_cases h2 : i.val < 2 * m
      · simp [padAlice, padBob, h1, h2]
      · simp [padAlice, padBob, h1, h2]

/-- Public-coin `1 / 3`-error randomized communication complexity lower bound for fixed-weight
set disjointness: whenever `3 * m ≤ u`, `m ≤ 2 ^ 16 * R_{1/3}(disjFixedWeight u m) + 2 ^ 12`. -/
theorem PublicCoin.le_mul_ecomplexityFun_disjFixedWeight_add {u m : ℕ} (hum : 3 * m ≤ u) :
    (m : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (disjFixedWeight u m) + 2 ^ 12 := by
  have hred : PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString m → BitString m → Bool) ≤
      PublicCoin.ecomplexityFun (1 / 3) (disjFixedWeight u m) := by
    have hfun : (disjointness : BitString m → BitString m → Bool) =
        fun x y => disjFixedWeight u m
          ⟨padAlice (u := u) x, hammingWeight_padAlice hum x⟩
          ⟨padBob (u := u) y, hammingWeight_padBob hum y⟩ := by
      funext x y
      exact (disjointness_pad hum x y).symm
    rw [hfun]
    exact PublicCoin.ecomplexityFun_comap_le _ _ _
  calc
    (m : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
        (disjointness : BitString m → BitString m → Bool) + 2 ^ 12 :=
      PublicCoin.le_mul_ecomplexityFun_disjointness_add m
    _ ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (disjFixedWeight u m) + 2 ^ 12 := by gcongr

end Cslib.Communication

end
