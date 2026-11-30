/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Max

/-!
# Kinetic Nearest-Neighbour Clearance Certificates

A $k = 2$ kinetic nearest-neighbour certificate for a point `i` in a finite point set records its
nearest neighbour `nn` together with the two smallest neighbour distances `d₁ ≤ d₂`. The gap
`clearance = d₂ - d₁` yields a kinetic validity radius `clearance / 4`: under any motion step
displacing every point by at most `ε < clearance / 4`, the triangle inequality keeps `nn` the
strictly unique nearest neighbour of `i`.

Over multiple steps with per-step displacement bounds `ε s`, accumulating the clock
`cumClock ε t = ∑ s < t, ε s` preserves `nn` as long as `cumClock ε t < cumClock ε t₀ + r`,
so expired keys form a guaranteed superset of all changed nearest neighbours.

## Main definitions

* `Cslib.DataStructure.NearNeighbor.KineticNNCertificate`: `(nn, d₁, d₂)` record with
  `clearance` and `validityRadius`.
* `Cslib.DataStructure.NearNeighbor.IsNearestNeighbor`, `.IsValidNNCertificateOn`,
  `.IsValidNNCertificate`: exact $k = 1$ and $k = 2$ certificate validity predicates.
* `Cslib.DataStructure.NearNeighbor.cumClock`: cumulative displacement clock across steps.

## Main results

* `Cslib.DataStructure.NearNeighbor.nearestNeighbor_eq_of_clearance_gt_four_mul`: $4\varepsilon$
  kinetic stability of nearest neighbours in any pseudometric space.
* `Cslib.DataStructure.NearNeighbor.exists_nearestNeighbor_flip_of_lt_four`: sharpness of the
  constant `4` in `ℝ^d` (`d ≥ 1`) for every `N ≥ 3`, `ε > 0`, and `η ∈ [0, 4)`.
* `Cslib.DataStructure.NearNeighbor.nearestNeighbor_eq_of_cumClock_lt_expiry`: cumulative-clock
  certificate validity across arbitrary step sequences.
* `Cslib.DataStructure.NearNeighbor.isValidNNCertificate_of_ball_enclosed`: global $k = 2$
  exactness when recomputed on any search block enclosing at least two neighbours within a closed
  ball.
-/

public section

namespace Cslib.DataStructure.NearNeighbor

/-- A $k = 2$ kinetic nearest-neighbour certificate `(nn, d₁, d₂)` on `N` indexed points. -/
@[ext]
structure KineticNNCertificate (N : ℕ) where
  /-- Certified nearest-neighbour index. -/
  nn : Fin N
  /-- Distance to the nearest neighbour. -/
  d₁ : ℝ
  /-- Distance to the second nearest neighbour. -/
  d₂ : ℝ

namespace KineticNNCertificate

/-- Clearance margin `d₂ - d₁`. -/
@[expose] noncomputable def clearance {N : ℕ} (cert : KineticNNCertificate N) : ℝ :=
  cert.d₂ - cert.d₁

/-- Kinetic validity radius `clearance / 4`. -/
@[expose] noncomputable def validityRadius {N : ℕ} (cert : KineticNNCertificate N) : ℝ :=
  cert.clearance / 4

/-- `4 * cert.validityRadius = cert.clearance`. -/
theorem four_mul_validityRadius {N : ℕ} (cert : KineticNNCertificate N) :
    4 * cert.validityRadius = cert.clearance := by
  dsimp only [validityRadius]; ring

end KineticNNCertificate

section MetricStability

variable {X : Type*} [PseudoMetricSpace X]

/-- `j` is a nearest neighbour of `i` among all indices `k ≠ i`. -/
def IsNearestNeighbor {N : ℕ} (p : Fin N → X) (i j : Fin N) : Prop :=
  j ≠ i ∧ ∀ k : Fin N, k ≠ i → dist (p i) (p j) ≤ dist (p i) (p k)

/-- Validity of a $k = 2$ certificate for `i` restricted to subset `B : Finset (Fin N)`. -/
structure IsValidNNCertificateOn {N : ℕ} (p : Fin N → X) (B : Finset (Fin N))
    (i : Fin N) (cert : KineticNNCertificate N) : Prop where
  /-- The certified nearest neighbour lies in `B.erase i`. -/
  nn_mem : cert.nn ∈ B.erase i
  /-- `d₁` equals `dist (p i) (p cert.nn)`. -/
  d₁_eq : cert.d₁ = dist (p i) (p cert.nn)
  /-- `d₁` lower-bounds distances to all indices in `B.erase i`. -/
  d₁_le : ∀ k ∈ B.erase i, cert.d₁ ≤ dist (p i) (p k)
  /-- `d₂` is achieved by some second distinct neighbour in `(B.erase i).erase cert.nn`. -/
  exists_second : ∃ k₂ ∈ (B.erase i).erase cert.nn, cert.d₂ = dist (p i) (p k₂)
  /-- `d₂` lower-bounds distances to all indices in `(B.erase i).erase cert.nn`. -/
  d₂_le : ∀ k ∈ (B.erase i).erase cert.nn, cert.d₂ ≤ dist (p i) (p k)

/-- Global $k = 2$ certificate validity over all `Fin N`. -/
abbrev IsValidNNCertificate {N : ℕ} (p : Fin N → X) (i : Fin N)
    (cert : KineticNNCertificate N) : Prop :=
  IsValidNNCertificateOn p Finset.univ i cert

/-- Every valid certificate has nonnegative clearance. -/
theorem IsValidNNCertificateOn.clearance_nonneg {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)}
    {i : Fin N} {cert : KineticNNCertificate N} (h : IsValidNNCertificateOn p B i cert) :
    0 ≤ cert.clearance := by
  obtain ⟨k₂, hk₂, hd₂⟩ := h.exists_second
  exact sub_nonneg.mpr (hd₂ ▸ h.d₁_le k₂ (Finset.erase_subset _ _ hk₂))

/-- **Kinetic stability under bounded steps**: if every point moves by at most `ε` and
`4 * ε < cert.clearance`, then `cert.nn` is strictly closer to `p' i` than every `k ∉ {i, nn}`. -/
theorem dist_lt_of_clearance_gt_four_mul {N : ℕ} {p p' : Fin N → X} {i : Fin N}
    {cert : KineticNNCertificate N} {ε : ℝ} (hcert : IsValidNNCertificate p i cert)
    (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε) (hsafe : 4 * ε < cert.clearance)
    {k : Fin N} (hki : k ≠ i) (hknn : k ≠ cert.nn) :
    dist (p' i) (p' cert.nn) < dist (p' i) (p' k) := by
  have h1 : dist (p' i) (p' cert.nn) ≤ cert.d₁ + 2 * ε := by
    have htri := dist_triangle4 (p' i) (p i) (p cert.nn) (p' cert.nn)
    have hi : dist (p' i) (p i) ≤ ε := (dist_comm (p' i) (p i)).trans_le (hstep i)
    linarith [hcert.d₁_eq, hstep cert.nn]
  have hkmem : k ∈ (Finset.univ.erase i).erase cert.nn :=
    Finset.mem_erase.mpr ⟨hknn, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have h2 : cert.d₂ - 2 * ε ≤ dist (p' i) (p' k) := by
    have htri := dist_triangle4 (p i) (p' i) (p' k) (p k)
    have hk : dist (p' k) (p k) ≤ ε := (dist_comm (p' k) (p k)).trans_le (hstep k)
    linarith [hcert.d₂_le k hkmem, hstep i]
  have hc : 4 * ε < cert.d₂ - cert.d₁ := hsafe
  linarith

/-- If every point moves by at most `ε` and `4 * ε < cert.clearance`, then any post-step nearest
neighbour of `i` equals `cert.nn`. -/
theorem nearestNeighbor_eq_of_clearance_gt_four_mul {N : ℕ} {p p' : Fin N → X} {i : Fin N}
    {cert : KineticNNCertificate N} {ε : ℝ} (hcert : IsValidNNCertificate p i cert)
    (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε) (hsafe : 4 * ε < cert.clearance)
    {j : Fin N} (hj : IsNearestNeighbor p' i j) :
    j = cert.nn := by
  by_contra hne
  have hlt := dist_lt_of_clearance_gt_four_mul hcert hstep hsafe hj.1 hne
  have hnn_ne : cert.nn ≠ i := (Finset.mem_erase.mp hcert.nn_mem).1
  linarith [hj.2 cert.nn hnn_ne]

/-- Cumulative displacement clock across discrete motion steps. -/
def cumClock (ε : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, ε s

/-- Multi-step triangle inequality bound via `cumClock`. -/
theorem dist_le_cumClock_sub {N : ℕ} {p : ℕ → Fin N → X} {ε : ℕ → ℝ}
    (hstep : ∀ s (j : Fin N), dist (p s j) (p (s + 1) j) ≤ ε s)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (j : Fin N) :
    dist (p t₀ j) (p t j) ≤ cumClock ε t - cumClock ε t₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, cumClock, Finset.sum_range_succ, ← cumClock]
    have htri := dist_triangle (p t₀ j) (p (t₀ + k) j) (p (t₀ + k + 1) j)
    linarith [ih (Nat.le_add_right t₀ k), hstep (t₀ + k) j]

/-- Cumulative-clock stability: before expiry `cumClock ε t₀ + cert.validityRadius`, the nearest
neighbour of `i` remains `cert.nn`. -/
theorem nearestNeighbor_eq_of_cumClock_lt_expiry {N : ℕ} {p : ℕ → Fin N → X} {ε : ℕ → ℝ}
    (hstep : ∀ s (j : Fin N), dist (p s j) (p (s + 1) j) ≤ ε s)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {i : Fin N} {cert : KineticNNCertificate N}
    (hcert : IsValidNNCertificate (p t₀) i cert)
    (hunexpired : cumClock ε t < cumClock ε t₀ + cert.validityRadius)
    {j : Fin N} (hj : IsNearestNeighbor (p t) i j) :
    j = cert.nn := by
  have hsafe : 4 * (cumClock ε t - cumClock ε t₀) < cert.clearance := by
    linarith [cert.four_mul_validityRadius]
  exact nearestNeighbor_eq_of_clearance_gt_four_mul hcert (dist_le_cumClock_sub hstep ht) hsafe hj

/-- Global $k = 2$ exactness of local block recomputation whenever a block `B` contains all points
in a closed ball of radius `R` around `p i` holding at least two distinct neighbours of `i`. -/
theorem isValidNNCertificate_of_ball_enclosed {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)}
    {i : Fin N} {R : ℝ}
    (hball : ∀ j : Fin N, dist (p i) (p j) ≤ R → j ∈ B)
    (htwo : 2 ≤ ((Finset.univ.erase i).filter (fun j ↦ dist (p i) (p j) ≤ R)).card)
    {cert : KineticNNCertificate N} (hcert : IsValidNNCertificateOn p B i cert) :
    IsValidNNCertificate p i cert := by
  classical
  set ballN := (Finset.univ.erase i).filter (fun j ↦ dist (p i) (p j) ≤ R)
  have hsub : ballN ⊆ B.erase i := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    exact Finset.mem_erase.mpr ⟨hj.1.1, hball j hj.2⟩
  have hd1_le_R : cert.d₁ ≤ R := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ballN.card)
    exact (hcert.d₁_le a (hsub ha)).trans (Finset.mem_filter.mp ha).2
  have hd2_le_R : cert.d₂ ≤ R := by
    have hcard_er : 1 ≤ (ballN.erase cert.nn).card := by
      have hpred := Finset.pred_card_le_card_erase (s := ballN) (a := cert.nn)
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (ballN.erase cert.nn).card)
    have hb_ne : b ≠ cert.nn := (Finset.mem_erase.mp hb).1
    have hb_ball : b ∈ ballN := (Finset.mem_erase.mp hb).2
    exact (hcert.d₂_le b (Finset.mem_erase.mpr ⟨hb_ne, hsub hb_ball⟩)).trans
      (Finset.mem_filter.mp hb_ball).2
  refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcert.nn_mem).1, Finset.mem_univ _⟩,
    hcert.d₁_eq, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkR : dist (p i) (p k) ≤ R
    · exact hcert.d₁_le k (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hball k hkR⟩)
    · push Not at hkR
      exact hd1_le_R.trans hkR.le
  · obtain ⟨k₂, hk₂, hd₂⟩ := hcert.exists_second
    exact ⟨k₂, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk₂).1,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1,
        Finset.mem_univ k₂⟩⟩, hd₂⟩
  · intro k hk
    by_cases hkR : dist (p i) (p k) ≤ R
    · exact hcert.d₂_le k (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          hball k hkR⟩⟩)
    · push Not at hkR
      exact hd2_le_R.trans hkR.le

end MetricStability

section Tightness

private def sharpPreCoord (ε η : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then 3 * ε
  else if k = 2 then -(3 * ε + η * ε)
  else -(3 * ε + (4 + (k : ℝ)) * ε)

private theorem norm_e0 {d : ℕ} (hd : 1 ≤ d) :
    ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩

private theorem dist_smul_e0 {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    dist (a • u) (b • u) = |a - b| := by
  intro u
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e0 hd, mul_one, Real.norm_eq_abs]

/-- **Sharpness of the constant `4`**: for every dimension `d ≥ 1`, `N ≥ 3`, step bound `ε > 0`,
and `η ∈ [0, 4)`, there exists a configuration of `N` points in `ℝ^d` with clearance `η * ε` and
an `ε`-bounded step after which a former runner-up is strictly closer to `i` than `cert.nn`. -/
theorem exists_nearestNeighbor_flip_of_lt_four {d N : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη4 : η < 4) :
    ∃ (p p' : Fin N → EuclideanSpace ℝ (Fin d)) (i k : Fin N) (cert : KineticNNCertificate N),
      IsValidNNCertificate p i cert ∧
      k ≠ i ∧ k ≠ cert.nn ∧ dist (p i) (p k) = cert.d₂ ∧
      (∀ j : Fin N, dist (p j) (p' j) ≤ ε) ∧
      cert.clearance = η * ε ∧
      dist (p' i) (p' k) < dist (p' i) (p' cert.nn) ∧
      IsNearestNeighbor p' i k := by
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let p : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ sharpPreCoord ε η j.val • u
  let p' : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦
    if j.val = 0 then (-ε) • u
    else if j.val = 1 then (4 * ε) • u
    else if j.val = 2 then (-(2 * ε + η * ε)) • u
    else sharpPreCoord ε η j.val • u
  let i : Fin N := ⟨0, by omega⟩
  let a : Fin N := ⟨1, by omega⟩
  let k : Fin N := ⟨2, by omega⟩
  let cert : KineticNNCertificate N := ⟨a, 3 * ε, 3 * ε + η * ε⟩
  have hpi : p i = (0 : ℝ) • u := by simp [p, sharpPreCoord, i]
  have hpa : p a = (3 * ε) • u := by simp [p, sharpPreCoord, a]
  have hpk : p k = (-(3 * ε + η * ε)) • u := by simp [p, sharpPreCoord, k]
  have hp'i : p' i = (-ε) • u := by simp [p', i]
  have hp'a : p' a = (4 * ε) • u := by simp [p', a]
  have hp'k : p' k = (-(2 * ε + η * ε)) • u := by simp [p', k]
  have hdist_ia : dist (p i) (p a) = 3 * ε := by
    rw [hpi, hpa, dist_smul_e0 hd, abs_of_nonpos (by linarith)]; ring
  have hdist_ik : dist (p i) (p k) = 3 * ε + η * ε := by
    rw [hpi, hpk, dist_smul_e0 hd, abs_of_nonneg (by nlinarith)]; ring
  have hdist_other : ∀ j : Fin N, j ≠ i → j ≠ a → j ≠ k →
      3 * ε + η * ε < dist (p i) (p j) := by
    intro j hji hja hjk
    have hj0 : j.val ≠ 0 := fun h ↦ hji (Fin.ext h)
    have hj1 : j.val ≠ 1 := fun h ↦ hja (Fin.ext h)
    have hj2 : j.val ≠ 2 := fun h ↦ hjk (Fin.ext h)
    have hjge3 : (3 : ℝ) ≤ j.val := by exact_mod_cast (by omega : 3 ≤ j.val)
    have hpj : p j = (-(3 * ε + (4 + (j.val : ℝ)) * ε)) • u := by
      simp [p, sharpPreCoord, hj0, hj1, hj2]
    rw [hpi, hpj, dist_smul_e0 hd, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hvalid : IsValidNNCertificate p i cert := by
    refine ⟨Finset.mem_erase.mpr ⟨by simp [cert, a, i], Finset.mem_univ _⟩, hdist_ia.symm, ?_,
      ⟨k, Finset.mem_erase.mpr ⟨by simp [cert, k, a],
        Finset.mem_erase.mpr ⟨by simp [k, i], Finset.mem_univ k⟩⟩, hdist_ik.symm⟩, ?_⟩
    · intro m hm
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      by_cases hma : m = a
      · rw [hma, hdist_ia]
      · by_cases hmk : m = k
        · rw [hmk, hdist_ik]; nlinarith
        · exact (hdist_other m hmi hma hmk).le.trans' (by nlinarith)
    · intro m hm
      have hma : m ≠ a := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      by_cases hmk : m = k
      · rw [hmk, hdist_ik]
      · exact (hdist_other m hmi hma hmk).le
  have hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = i := Fin.ext hj0
      rw [hj, hpi, hp'i, dist_smul_e0 hd, abs_of_nonneg (by linarith)]; linarith
    · by_cases hj1 : j.val = 1
      · have hj : j = a := Fin.ext hj1
        rw [hj, hpa, hp'a, dist_smul_e0 hd, abs_of_nonpos (by linarith)]; linarith
      · by_cases hj2 : j.val = 2
        · have hj : j = k := Fin.ext hj2
          rw [hj, hpk, hp'k, dist_smul_e0 hd, abs_of_nonpos (by linarith)]; linarith
        · have heq : p j = p' j := by simp [p, p', hj0, hj1, hj2]
          rw [heq, dist_self]; exact hε.le
  have hdist'_ia : dist (p' i) (p' a) = 5 * ε := by
    rw [hp'i, hp'a, dist_smul_e0 hd, abs_of_nonpos (by linarith)]; ring
  have hdist'_ik : dist (p' i) (p' k) = ε + η * ε := by
    rw [hp'i, hp'k, dist_smul_e0 hd, abs_of_nonneg (by nlinarith)]; ring
  have hdist'_lt : dist (p' i) (p' k) < dist (p' i) (p' a) := by
    rw [hdist'_ik, hdist'_ia]; nlinarith
  have hnn' : IsNearestNeighbor p' i k := by
    refine ⟨by simp [k, i], fun m hm ↦ ?_⟩
    by_cases hmk : m = k
    · rw [hmk]
    · by_cases hma : m = a
      · rw [hma]; exact hdist'_lt.le
      · have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
        have hm1 : m.val ≠ 1 := fun h ↦ hma (Fin.ext h)
        have hm2 : m.val ≠ 2 := fun h ↦ hmk (Fin.ext h)
        have hmge3 : (3 : ℝ) ≤ m.val := by exact_mod_cast (by omega : 3 ≤ m.val)
        have hp'm : p' m = (-(3 * ε + (4 + (m.val : ℝ)) * ε)) • u := by
          simp [p', sharpPreCoord, hm0, hm1, hm2]
        rw [hdist'_ik, hp'i, hp'm, dist_smul_e0 hd, abs_of_nonneg (by nlinarith)]
        nlinarith
  refine ⟨p, p', i, k, cert, hvalid, by simp [k, i], by simp [cert, k, a], hdist_ik, hstep,
    ?_, hdist'_lt, hnn'⟩
  dsimp only [cert, KineticNNCertificate.clearance]
  ring

end Tightness

end Cslib.DataStructure.NearNeighbor
