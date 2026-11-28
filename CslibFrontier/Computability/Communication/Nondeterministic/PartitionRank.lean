module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Rank

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Real Matrix Rank and Partition Cover Number

For any two-party Boolean function `h : X → Y → Bool` on finite domains, the real rank of its
communication matrix `communicationMatrix ℝ h` is bounded above by its unambiguous `1`-rectangle
partition number `partitionCoverNumberFun true h Set.univ Set.univ`.

Each rectangle `A_i × B_i` in a `1`-partition contributes a rank-`1` indicator outer product
`1_{A_i} ⊗ 1_{B_i}`, and disjointness ensures these indicators sum pointwise to the communication
matrix of `h`, giving a factorization of inner dimension `r`.

## Main results

* `Cslib.Communication.Nondeterministic.rank_le_partitionCoverNumberFun`:
  `(communicationMatrix ℝ h).rank ≤ r` whenever `partitionCoverNumberFun true h univ univ ≤ r`.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Cslib.Communication

/-- The real rank of `communicationMatrix ℝ h` is at most the `1`-rectangle partition cover number
of `h`. -/
theorem rank_le_partitionCoverNumberFun {X Y : Type*} [Finite X] [Fintype Y]
    (h : X → Y → Bool) {r : ℕ}
    (hr : partitionCoverNumberFun true h Set.univ Set.univ ≤ r) :
    (communicationMatrix ℝ h).rank ≤ r := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨C, hC⟩ := (partitionCoverNumber_le_iff (z := true)).mp hr
  let U : Matrix X (Fin r) ℝ := Matrix.of fun x i => if x ∈ (C i).1 then 1 else 0
  let V : Matrix (Fin r) Y ℝ := Matrix.of fun i y => if y ∈ (C i).2 then 1 else 0
  have hfact : communicationMatrix ℝ h = U * V := by
    ext x y
    rw [communicationMatrix_apply, Matrix.mul_apply]
    by_cases hxy : h x y = true
    · simp only [hxy, ↓reduceIte]
      have hne : ¬ (h x y = !true) := by rw [hxy]; decide
      obtain ⟨i₀, ⟨hx₀, hy₀⟩, huniq⟩ := hC.2 x trivial y trivial hne
      symm
      rw [Finset.sum_eq_single i₀]
      · simp [U, V, hx₀, hy₀]
      · intro j _ hji
        by_cases hxj : x ∈ (C j).1
        · by_cases hyj : y ∈ (C j).2
          · exact False.elim (hji (huniq j ⟨hxj, hyj⟩))
          · simp [U, V, hyj]
        · simp [U, V, hxj]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · have hf : h x y = false := Bool.eq_false_iff.mpr hxy
      simp only [hxy]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hxi : x ∈ (C i).1
      · by_cases hyi : y ∈ (C i).2
        · have ht : h x y = true := hC.1 i x trivial hxi y trivial hyi
          rw [hf] at ht
          cases ht
        · simp [U, V, hyi]
      · simp [U, V, hxi]
  rw [hfact]
  have hU : U.rank ≤ r := by
    rw [Matrix.rank]
    exact (LinearMap.finrank_range_le U.mulVecLin).trans (by simp)
  exact (Matrix.rank_mul_le_left U V).trans hU

end Cslib.Communication.Nondeterministic
