module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend Sets, Shannon Entropy, Method of Types, and Modular Matrix Kernels

Combinatorial, information-theoretic, and modular linear-algebraic foundations:

1. **Generalized `k`-mode Behrend sets** (`IsKBehrend`, `exists_k_behrend_set`): for every
   `k ≥ 3` and `δ > 0`, all sufficiently large `M` possess `S ⊆ ZMod M` with `|S| ≥ M^{1 - δ}`
   having only constant solutions to `∑_{i < k - 1} x_i = (k - 1) y`.
2. **Shannon entropy & elementary method of types** (`IsProbDist`, `shannonEntropy`, `gibbs_ineq`,
   `shannonEntropy_le_logb_card_support`, `shannonEntropy_map_le`,
   `shannonEntropy_prod_le_add_max_fiber`, `shannonEntropy_cond_subadd`, `empCount`, `typeClass`,
   `card_typeClass_le_two_pow_entropy`, `card_typeClass_ge_poly_inv_mul_two_pow_entropy`).
3. **Uniform integer matrix kernel bound modulo prime `M`** (`card_kernel_zmod_le`).
-/

namespace CslibFrontier.Foundations.Combinatorics.Additive

open scoped Matrix

public section

/-! ### : Generalized `k`-mode Behrend sets in `ZMod M` -/

/-- A subset `S ⊆ ZMod M` is `k`-Behrend if the linear equation
`∑_{i : Fin (k - 1)} x_i = (k - 1) * y` has only constant solutions in `S`. -/
@[expose] def IsKBehrend {M : ℕ} (k : ℕ) (S : Finset (ZMod M)) : Prop :=
  ∀ (x : Fin (k - 1) → ZMod M) (y : ZMod M),
    (∀ i, x i ∈ S) → y ∈ S →
    (∑ i : Fin (k - 1), x i = ((k - 1 : ℕ) : ZMod M) * y) →
    ∀ i, x i = y

private lemma behrend_map_lt_pow {d b : ℕ} (z : Fin d → ℕ) (hz : ∀ t, z t < b) :
    Behrend.map b z < b ^ d := by
  induction d with
  | zero =>
    rw [Behrend.map_zero, pow_zero]
    exact Nat.zero_lt_one
  | succ d ih =>
    rw [Behrend.map_succ', pow_succ]
    have h0 : z 0 < b := hz 0
    have htail : Behrend.map b (z ∘ Fin.succ) < b ^ d := ih (z ∘ Fin.succ) fun t => hz t.succ
    have hmul : (Behrend.map b (z ∘ Fin.succ) + 1) * b ≤ b ^ d * b :=
      Nat.mul_le_mul_right b htail
    calc z 0 + Behrend.map b (z ∘ Fin.succ) * b
        < b + Behrend.map b (z ∘ Fin.succ) * b := Nat.add_lt_add_right h0 _
      _ = (Behrend.map b (z ∘ Fin.succ) + 1) * b := by ring
      _ ≤ b ^ d * b := hmul

private lemma behrend_sphere_sum_sq {d L r : ℕ} {x : Fin d → ℕ}
    (hx : x ∈ Behrend.sphere d L r) : ∑ t : Fin d, x t ^ 2 = r := by
  unfold Behrend.sphere at hx
  exact (Finset.mem_filter.mp hx).2

private lemma behrend_sphere_eq_of_sum_eq {c d L r : ℕ}
    (x : Fin c → (Fin d → ℕ)) (y : Fin d → ℕ)
    (hx : ∀ i, x i ∈ Behrend.sphere d L r) (hy : y ∈ Behrend.sphere d L r)
    (hsum : ∑ i : Fin c, x i = c • y) :
    ∀ i, x i = y := by
  have hsq_x : ∀ i, ∑ t : Fin d, (x i t : ℤ) ^ 2 = (r : ℤ) := fun i => by
    exact_mod_cast behrend_sphere_sum_sq (hx i)
  have hsq_y : ∑ t : Fin d, (y t : ℤ) ^ 2 = (r : ℤ) := by
    exact_mod_cast behrend_sphere_sum_sq hy
  have hcoord : ∀ t : Fin d, ∑ i : Fin c, (x i t : ℤ) = (c : ℤ) * (y t : ℤ) := fun t => by
    have h1 := congrFun hsum t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact_mod_cast h1
  have hzero : ∑ i : Fin c, ∑ t : Fin d, ((x i t : ℤ) - (y t : ℤ)) ^ 2 = 0 := by
    have hexp : ∀ i : Fin c, ∑ t : Fin d, ((x i t : ℤ) - (y t : ℤ)) ^ 2 =
        (∑ t : Fin d, (x i t : ℤ) ^ 2) - 2 * (∑ t : Fin d, (y t : ℤ) * (x i t : ℤ)) +
          ∑ t : Fin d, (y t : ℤ) ^ 2 := fun i => by
      have : ∀ t : Fin d, ((x i t : ℤ) - (y t : ℤ)) ^ 2 =
          (x i t : ℤ) ^ 2 - 2 * ((y t : ℤ) * (x i t : ℤ)) + (y t : ℤ) ^ 2 := fun t => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hexp, hsq_x, hsq_y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcross : ∑ t : Fin d, ∑ i : Fin c, (y t : ℤ) * (x i t : ℤ) = (c : ℤ) * (r : ℤ) := by
      calc ∑ t : Fin d, ∑ i : Fin c, (y t : ℤ) * (x i t : ℤ)
          = ∑ t : Fin d, (y t : ℤ) * (∑ i : Fin c, (x i t : ℤ)) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ t : Fin d, (y t : ℤ) * ((c : ℤ) * (y t : ℤ)) := by
            simp_rw [hcoord]
        _ = (c : ℤ) * ∑ t : Fin d, (y t : ℤ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = (c : ℤ) * (r : ℤ) := by rw [hsq_y]
    rw [hcross]
    ring
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin c)),
      ∑ t : Fin d, ((x i t : ℤ) - (y t : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun t _ => sq_nonneg _).mp hzero
  intro i
  funext t
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp
    (hall i (Finset.mem_univ i)) t (Finset.mem_univ t)
  have hsub : (x i t : ℤ) - (y t : ℤ) = 0 := sq_eq_zero_iff.mp ht
  omega

/-- Fixed-dimension generalized `k`-mode Behrend construction (`k ≥ 3`): for every `δ > 0` and all
sufficiently large `M`, there is a `k`-Behrend subset `S ⊆ ZMod M` with `|S| ≥ M^{1 - δ}`. -/
theorem exists_k_behrend_set {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ S : Finset (ZMod M), IsKBehrend k S ∧ (M : ℝ) ^ (1 - δ) ≤ (S.card : ℝ) := by
  let c : ℕ := k - 1
  have hc : 2 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  let d : ℕ := max 3 (⌈4 / δ⌉₊ + 1)
  have hd3 : 3 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_gt : 4 / δ < (d : ℝ) := by
    have h1 : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / δ⌉₊ + 1 : ℕ) ≤ d := le_max_right _ _
    have h3 : ((⌈4 / δ⌉₊ : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  have h2divd : (2 : ℝ) / (d : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hd_pos]
    have hmul : 4 < (d : ℝ) * δ := (div_lt_iff₀ hδ).mp hd_gt
    linarith
  let η : ℝ := δ - (2 : ℝ) / (d : ℝ)
  have hη_pos : 0 < η := by linarith
  let C : ℝ := (d : ℝ) * (2 * (c : ℝ)) ^ (d - 2)
  have hC_pos : 0 < C := by positivity
  let M₀ : ℕ := max ((2 * c) ^ d + 1) (⌈C ^ (1 / η)⌉₊ + 1)
  refine ⟨M₀, fun M hM => ?_⟩
  have hM_big1 : (2 * c) ^ d + 1 ≤ M := (le_max_left _ _).trans hM
  have hM_big2 : ⌈C ^ (1 / η)⌉₊ + 1 ≤ M := (le_max_right _ _).trans hM
  have hM_pos : 0 < M := by omega
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
  let u : ℝ := (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (c : ℝ)
  have hu_ge2 : 2 ≤ u := by
    rw [le_div_iff₀ hc_pos]
    have hpow : (2 * (c : ℝ)) ^ (d : ℝ) ≤ (M : ℝ) := by
      rw [Real.rpow_natCast]
      have : ((2 * c) ^ d : ℕ) ≤ M := by omega
      exact_mod_cast this
    have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hd_pos),
      Real.rpow_one] at hroot
    linarith
  let L : ℕ := ⌊u⌋₊
  have hL_ge1 : 1 ≤ L := by
    have : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu_ge2
    omega
  have hL_le_u : (L : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hL_ge_half : u / 2 ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one u
    linarith
  have hcL_pow_le : (c * L) ^ d ≤ M := by
    have h1 : ((c * L : ℕ) : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      push_cast
      have := (le_div_iff₀ hc_pos).mp hL_le_u
      linarith
    have h2 : (((c * L) ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      calc ((c : ℝ) * (L : ℝ)) ^ d
          ≤ ((M : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) (by push_cast at h1; exact h1) d
        _ = (M : ℝ) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_rpos.le]
        _ = (M : ℝ) := by
            rw [one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one]
    exact_mod_cast h2
  obtain ⟨r, hr⟩ := Behrend.exists_large_sphere d L
  let Sph : Finset (Fin d → ℕ) := Behrend.sphere d L r
  let φ : (Fin d → ℕ) → ZMod M := fun x => (Behrend.map (c * L) x : ZMod M)
  have hφ_lt : ∀ x ∈ Behrend.box d L, Behrend.map (c * L) x < M := fun x hx => by
    have hbox : ∀ t, x t < c * L := fun t => by
      have hxt : x t < L := (Behrend.mem_box.mp hx) t
      have hLle : L ≤ c * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    exact (behrend_map_lt_pow x hbox).trans_le hcL_pow_le
  have hφ_inj : Set.InjOn φ (Sph : Set (Fin d → ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hb₁ : x₁ ∈ Behrend.box d L := Behrend.sphere_subset_box hx₁
    have hb₂ : x₂ ∈ Behrend.box d L := Behrend.sphere_subset_box hx₂
    have : NeZero M := ⟨hM_pos.ne'⟩
    have hnat : Behrend.map (c * L) x₁ = Behrend.map (c * L) x₂ := by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (hφ_lt x₁ hb₁), ZMod.val_natCast_of_lt (hφ_lt x₂ hb₂)] at hv
    refine Behrend.map_injOn (d := c * L) ?_ ?_ hnat
    · intro t
      exact lt_of_lt_of_le ((Behrend.mem_box.mp hb₁) t) (Nat.le_mul_of_pos_left L (by omega))
    · intro t
      exact lt_of_lt_of_le ((Behrend.mem_box.mp hb₂) t) (Nat.le_mul_of_pos_left L (by omega))
  let S : Finset (ZMod M) := Sph.image φ
  refine ⟨S, ?_, ?_⟩
  · intro x y hx hy heq
    have : NeZero M := ⟨hM_pos.ne'⟩
    have hpre_x : ∀ i : Fin c, ∃ a ∈ Sph, φ a = x i := fun i => Finset.mem_image.mp (hx i)
    choose a ha_mem ha_eq using hpre_x
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.mem_image.mp hy
    have hsum_lt : Behrend.map (c * L) (∑ i : Fin c, a i) < M := by
      refine (behrend_map_lt_pow _ fun t => ?_).trans_le hcL_pow_le
      rw [Finset.sum_apply]
      calc ∑ i : Fin c, a i t
          < ∑ _i : Fin c, L :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              fun i _ => (Behrend.mem_box.mp (Behrend.sphere_subset_box (ha_mem i))) t
        _ = c * L := by simp
    have hmul_lt : Behrend.map (c * L) (c • b) < M := by
      refine (behrend_map_lt_pow _ fun t => ?_).trans_le hcL_pow_le
      rw [Pi.smul_apply, smul_eq_mul]
      exact Nat.mul_lt_mul_of_pos_left
        ((Behrend.mem_box.mp (Behrend.sphere_subset_box hb_mem)) t) (by omega)
    have hcast_eq : ((Behrend.map (c * L) (∑ i : Fin c, a i) : ℕ) : ZMod M) =
        ((Behrend.map (c * L) (c • b) : ℕ) : ZMod M) := by
      rw [map_sum, map_nsmul, Nat.cast_sum, smul_eq_mul, Nat.cast_mul]
      simpa only [φ, ha_eq, hb_eq] using heq
    have hnat_eq : Behrend.map (c * L) (∑ i : Fin c, a i) = Behrend.map (c * L) (c • b) := by
      have hv := congrArg ZMod.val hcast_eq
      rwa [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt hmul_lt] at hv
    have hvec_eq : ∑ i : Fin c, a i = c • b := by
      refine Behrend.map_injOn (d := c * L) ?_ ?_ hnat_eq
      · intro t
        rw [Finset.sum_apply]
        calc ∑ i : Fin c, a i t
            < ∑ _i : Fin c, L :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
                fun i _ => (Behrend.mem_box.mp (Behrend.sphere_subset_box (ha_mem i))) t
          _ = c * L := by simp
      · intro t
        rw [Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_lt_mul_of_pos_left
          ((Behrend.mem_box.mp (Behrend.sphere_subset_box hb_mem)) t) (by omega)
    have hall := behrend_sphere_eq_of_sum_eq a b ha_mem hb_mem hvec_eq
    intro i
    rw [← ha_eq i, ← hb_eq, hall i]
  · have hcard : S.card = Sph.card := Finset.card_image_of_injOn hφ_inj
    rw [hcard]
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hratio : ((L : ℝ) ^ (d - 2)) / (d : ℝ) ≤ (Sph.card : ℝ) := by
      have hrewrite : ((L ^ d : ℕ) : ℝ) / ((d * L ^ 2 : ℕ) : ℝ) =
          ((L : ℝ) ^ (d - 2)) / (d : ℝ) := by
        push_cast
        have hpow : (L : ℝ) ^ d = (L : ℝ) ^ (d - 2) * (L : ℝ) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow]
        field_simp [hd_pos.ne', hL_rpos.ne']
      linarith [hr]
    have hL_pow : ((M : ℝ) ^ ((1 : ℝ) - 2 / (d : ℝ))) / C ≤ ((L : ℝ) ^ (d - 2)) / (d : ℝ) := by
      have hhalf : (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (2 * (c : ℝ)) ≤ (L : ℝ) := by
        calc (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (2 * (c : ℝ))
            = u / 2 := by dsimp only [u]; ring
          _ ≤ (L : ℝ) := hL_ge_half
      have hpow_le : ((M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (2 * (c : ℝ))) ^ (d - 2) ≤
          (L : ℝ) ^ (d - 2) :=
        pow_le_pow_left₀ (by positivity) hhalf (d - 2)
      have hlhs : ((M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (2 * (c : ℝ))) ^ (d - 2) / (d : ℝ) =
          ((M : ℝ) ^ ((1 : ℝ) - 2 / (d : ℝ))) / C := by
        rw [div_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_rpos.le]
        have hexp : (1 : ℝ) / (d : ℝ) * ((d - 2 : ℕ) : ℝ) = 1 - 2 / (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ d)]
          push_cast
          field_simp [hd_pos.ne']
        rw [hexp]
        dsimp only [C]
        ring
      rw [← hlhs]
      exact div_le_div_of_nonneg_right hpow_le hd_pos.le
    have hM_eta : C ≤ (M : ℝ) ^ η := by
      have h1 : C ^ (1 / η) ≤ (M : ℝ) := by
        have hceil : C ^ (1 / η) ≤ (⌈C ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈C ^ (1 / η)⌉₊ : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (by omega : ⌈C ^ (1 / η)⌉₊ ≤ M)
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
      rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h2
      exact h2
    have hfinal : (M : ℝ) ^ (1 - δ) ≤ (M : ℝ) ^ ((1 : ℝ) - 2 / (d : ℝ)) / C := by
      rw [le_div_iff₀ hC_pos]
      calc (M : ℝ) ^ (1 - δ) * C
          ≤ (M : ℝ) ^ (1 - δ) * (M : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hM_eta (by positivity)
        _ = (M : ℝ) ^ ((1 - δ) + η) := (Real.rpow_add hM_rpos _ _).symm
        _ = (M : ℝ) ^ ((1 : ℝ) - 2 / (d : ℝ)) := by congr 1; dsimp only [η]; ring
    exact hfinal.trans (hL_pow.trans hratio)

/-! ### : Shannon entropy & elementary method of types -/

/-- A probability distribution on a finite type `α`. -/
@[expose] def IsProbDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∑ a : α, P a = 1

/-- Shannon entropy in bits: `H(P) = - ∑_a P(a) log_2 P(a)` (with `0 · log_2 0 = 0`). -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ a : α, -(P a * Real.logb 2 (P a))

theorem shannonEntropy_eq_sum {α : Type*} [Fintype α] (P : α → ℝ) :
    shannonEntropy P = ∑ a : α, -(P a * Real.logb 2 (P a)) := by
  unfold shannonEntropy
  rfl

lemma neg_mul_logb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ -(p * Real.logb 2 p) := by
  by_cases h0 : p = 0
  · simp [h0]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hlog : Real.logb 2 p ≤ 0 :=
      Real.logb_nonpos (by norm_num) hpos.le hp1
    nlinarith

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P) :
    0 ≤ shannonEntropy P := by
  refine Finset.sum_nonneg fun a _ => neg_mul_logb_nonneg (hP.1 a) ?_
  calc P a ≤ ∑ b : α, P b :=
        Finset.single_le_sum (fun b _ => hP.1 b) (Finset.mem_univ a)
    _ = 1 := hP.2

/-- **Gibbs' inequality** (in bits): for any probability distribution `P` and sub-probability `Q`
positive on the support of `P`, `H(P) ≤ - ∑_a P(a) log_2 Q(a)`. -/
theorem gibbs_ineq {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : IsProbDist P) (hQ0 : ∀ a, 0 ≤ Q a) (hQsum : ∑ a : α, Q a ≤ 1)
    (hsupp : ∀ a, P a ≠ 0 → 0 < Q a) :
    shannonEntropy P ≤ ∑ a : α, -(P a * Real.logb 2 (Q a)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ a : α, P a * (Real.log (Q a) - Real.log (P a)) ≤ Q a - P a := fun a => by
    by_cases h0 : P a = 0
    · simp only [h0, zero_mul, sub_zero]; exact hQ0 a
    · have hPa : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm h0)
      have hQa : 0 < Q a := hsupp a h0
      have hdiv : Real.log (Q a / P a) ≤ Q a / P a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hQa hPa)
      rw [Real.log_div hQa.ne' hPa.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hPa.le
      have hrhs : P a * (Q a / P a - 1) = Q a - P a := by field_simp [hPa.ne']
      linarith
  have hsum : ∑ a : α, P a * (Real.log (Q a) - Real.log (P a)) ≤ 0 := by
    calc ∑ a : α, P a * (Real.log (Q a) - Real.log (P a))
        ≤ ∑ a : α, (Q a - P a) := Finset.sum_le_sum fun a _ => hterm a
      _ = (∑ a : α, Q a) - (∑ a : α, P a) := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := by linarith [hQsum, hP.2]
      _ = 0 := by ring
  have hdiv2 : (∑ a : α, P a * (Real.log (Q a) - Real.log (P a))) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsum hlog2.le
  have hrewrite : shannonEntropy P - ∑ a : α, -(P a * Real.logb 2 (Q a)) =
      (∑ a : α, P a * (Real.log (Q a) - Real.log (P a))) / Real.log 2 := by
    rw [shannonEntropy, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Real.logb]
    ring
  linarith

/-- Entropy upper bound by log of support size. -/
theorem shannonEntropy_le_logb_card_support {α : Type*} [Fintype α]
    {P : α → ℝ} (hP : IsProbDist P) {S : Finset α} (hS : ∀ a ∉ S, P a = 0)
    (hSne : S.Nonempty) :
    shannonEntropy P ≤ Real.logb 2 (S.card : ℝ) := by
  classical
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  let Q : α → ℝ := fun a => if a ∈ S then (S.card : ℝ)⁻¹ else 0
  have hQ0 : ∀ a, 0 ≤ Q a := fun a => by dsimp only [Q]; split_ifs <;> positivity
  have hQsum : ∑ a : α, Q a ≤ 1 := by
    have : ∑ a : α, Q a = ∑ _a ∈ S, (S.card : ℝ)⁻¹ := by
      dsimp only [Q]
      rw [← Finset.sum_filter]
      congr 1; ext a; simp
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hScard_pos.ne']
  have hsupp : ∀ a, P a ≠ 0 → 0 < Q a := fun a ha => by
    have hmem : a ∈ S := by by_contra hnot; exact ha (hS a hnot)
    simp only [Q, hmem, ↓reduceIte]; positivity
  have hg := gibbs_ineq hP hQ0 hQsum hsupp
  have hrhs : ∑ a : α, -(P a * Real.logb 2 (Q a)) = Real.logb 2 (S.card : ℝ) := by
    have hterm : ∀ a : α, -(P a * Real.logb 2 (Q a)) = P a * Real.logb 2 (S.card : ℝ) := fun a => by
      by_cases ha : a ∈ S
      · simp only [Q, ha, ↓reduceIte, Real.logb_inv]; ring
      · simp only [hS a ha, zero_mul, neg_zero]
    simp_rw [hterm, ← Finset.sum_mul, hP.2, one_mul]
  linarith

/-- Data processing / marginal bound: `H(f(X)) ≤ H(X)`. -/
theorem shannonEntropy_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P : α → ℝ} (hP : IsProbDist P) (f : α → β) :
    shannonEntropy (fun b => ∑ a : α with f a = b, P a) ≤ shannonEntropy P := by
  let P_f : β → ℝ := fun b => ∑ a : α with f a = b, P a
  have hmono : ∀ a : α, -(P a * Real.logb 2 (P_f (f a))) ≤ -(P a * Real.logb 2 (P a)) := fun a => by
    by_cases h0 : P a = 0
    · simp [h0]
    · have hPa : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm h0)
      have hle : P a ≤ P_f (f a) :=
        Finset.single_le_sum (fun x _ => hP.1 x) (by simp)
      have hlog : Real.logb 2 (P a) ≤ Real.logb 2 (P_f (f a)) :=
        Real.logb_le_logb_of_le (by norm_num) hPa hle
      nlinarith
  calc shannonEntropy P_f
      = ∑ b : β, -(P_f b * Real.logb 2 (P_f b)) := rfl
    _ = ∑ b : β, ∑ a : α with f a = b, -(P a * Real.logb 2 (P_f b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [P_f]
        rw [Finset.sum_mul, Finset.sum_neg_distrib]
    _ = ∑ b : β, ∑ a : α with f a = b, -(P a * Real.logb 2 (P_f (f a))) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a : α, -(P a * Real.logb 2 (P_f (f a))) :=
        Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ => Finset.mem_univ (f a)) _
    _ ≤ ∑ a : α, -(P a * Real.logb 2 (P a)) := Finset.sum_le_sum fun a _ => hmono a

/-- Fiber-size conditional entropy bound: if for every `a`, `Q(a, ·)` is supported on `S a`, then
`H(Q) ≤ H(Q₁) + ∑_a Q₁(a) log_2 |S a|`. -/
theorem shannonEntropy_prod_le_add_max_fiber {α β : Type*} [Fintype α] [Fintype β]
    {Q : α × β → ℝ} (hQ : IsProbDist Q) (S : α → Finset β)
    (hsupp : ∀ a b, Q (a, b) ≠ 0 → b ∈ S a) (hSne : ∀ a, (S a).Nonempty) :
    shannonEntropy Q ≤
      shannonEntropy (fun a => ∑ b : β, Q (a, b)) +
        ∑ a : α, (∑ b : β, Q (a, b)) * Real.logb 2 ((S a).card : ℝ) := by
  classical
  let Q₁ : α → ℝ := fun a => ∑ b : β, Q (a, b)
  let R : α × β → ℝ := fun p => if p.2 ∈ S p.1 then Q₁ p.1 / ((S p.1).card : ℝ) else 0
  have hQ₁_nn : ∀ a, 0 ≤ Q₁ a := fun a => Finset.sum_nonneg fun b _ => hQ.1 (a, b)
  have hScard_pos : ∀ a, (0 : ℝ) < ((S a).card : ℝ) := fun a => by
    exact_mod_cast (hSne a).card_pos
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    dsimp only [R]; split_ifs
    · exact div_nonneg (hQ₁_nn p.1) (hScard_pos p.1).le
    · exact le_rfl
  have hRsum : ∑ p : α × β, R p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α, ∑ b : β, R (a, b) = Q₁ a := fun a => by
      dsimp only [R]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun b : β => b ∈ S a) = S a := by ext b; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hScard_pos a).ne']
    simp_rw [hinner]
    have : ∑ a : α, Q₁ a = ∑ p : α × β, Q p := (Fintype.sum_prod_type Q).symm
    linarith [hQ.2]
  have hRsupp : ∀ p, Q p ≠ 0 → 0 < R p := fun ⟨a, b⟩ hne => by
    have hmem : b ∈ S a := hsupp a b hne
    have hQpos : 0 < Q (a, b) := lt_of_le_of_ne (hQ.1 (a, b)) (Ne.symm hne)
    have hQ₁pos : 0 < Q₁ a :=
      lt_of_lt_of_le hQpos (Finset.single_le_sum (fun b' _ => hQ.1 (a, b')) (Finset.mem_univ b))
    simp only [R, hmem, ↓reduceIte]
    exact div_pos hQ₁pos (hScard_pos a)
  have hg := gibbs_ineq hQ hR0 hRsum hRsupp
  have hrhs : ∑ p : α × β, -(Q p * Real.logb 2 (R p)) =
      shannonEntropy Q₁ + ∑ a : α, Q₁ a * Real.logb 2 ((S a).card : ℝ) := by
    rw [Fintype.sum_prod_type, shannonEntropy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hterm : ∀ b : β, -(Q (a, b) * Real.logb 2 (R (a, b))) =
        -(Q (a, b) * Real.logb 2 (Q₁ a)) + Q (a, b) * Real.logb 2 ((S a).card : ℝ) := fun b => by
      by_cases h0 : Q (a, b) = 0
      · simp [h0]
      · have hmem : b ∈ S a := hsupp a b h0
        have hQpos : 0 < Q (a, b) := lt_of_le_of_ne (hQ.1 (a, b)) (Ne.symm h0)
        have hQ₁pos : 0 < Q₁ a :=
          lt_of_lt_of_le hQpos (Finset.single_le_sum (fun b' _ => hQ.1 (a, b')) (Finset.mem_univ b))
        simp only [R, hmem, ↓reduceIte]
        rw [Real.logb_div hQ₁pos.ne' (hScard_pos a).ne']
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  linarith

/-- **Conditional subadditivity** via Gibbs' inequality: if `(X, Y) ~ Q` satisfies `f X = g Y`
almost surely, then `H(X, Y) ≤ H(X) + H(Y) - H(f(X))`. -/
theorem shannonEntropy_cond_subadd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ]
    {Q : α × β → ℝ} (hQ : IsProbDist Q) (f : α → γ) (g : β → γ)
    (hfg : ∀ a b, Q (a, b) ≠ 0 → f a = g b) :
    shannonEntropy Q ≤
      shannonEntropy (fun a => ∑ b : β, Q (a, b)) +
        shannonEntropy (fun b => ∑ a : α, Q (a, b)) -
        shannonEntropy (fun z => ∑ a : α with f a = z, ∑ b : β, Q (a, b)) := by
  let Q₁ : α → ℝ := fun a => ∑ b : β, Q (a, b)
  let Q₂ : β → ℝ := fun b => ∑ a : α, Q (a, b)
  let P_Z : γ → ℝ := fun z => ∑ a : α with f a = z, Q₁ a
  have hQ₁_nn : ∀ a, 0 ≤ Q₁ a := fun a => Finset.sum_nonneg fun b _ => hQ.1 (a, b)
  have hQ₂_nn : ∀ b, 0 ≤ Q₂ b := fun b => Finset.sum_nonneg fun a _ => hQ.1 (a, b)
  have hPZ_nn : ∀ z, 0 ≤ P_Z z := fun z => Finset.sum_nonneg fun a _ => hQ₁_nn a
  have hPZ_eq_g : ∀ z : γ, (∑ b : β with g b = z, Q₂ b) = P_Z z := fun z => by
    dsimp only [P_Z, Q₁, Q₂]
    calc ∑ b : β with g b = z, ∑ a : α, Q (a, b)
        = ∑ b : β, ∑ a : α, if g b = z then Q (a, b) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
      _ = ∑ a : α, ∑ b : β, if g b = z then Q (a, b) else 0 := Finset.sum_comm
      _ = ∑ a : α, ∑ b : β, if f a = z then Q (a, b) else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h0 : Q (a, b) = 0
          · simp [h0]
          · rw [hfg a b h0]
      _ = ∑ a : α with f a = z, ∑ b : β, Q (a, b) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
  let R : α × β → ℝ := fun p =>
    if f p.1 = g p.2 ∧ P_Z (f p.1) ≠ 0 then Q₁ p.1 * Q₂ p.2 / P_Z (f p.1) else 0
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    dsimp only [R]; split_ifs
    · exact div_nonneg (mul_nonneg (hQ₁_nn p.1) (hQ₂_nn p.2)) (hPZ_nn _)
    · exact le_rfl
  have hRsum : ∑ p : α × β, R p ≤ 1 := by
    have hfib : ∑ p : α × β, R p = ∑ z : γ, ∑ p : α × β with f p.1 = z, R p :=
      (Finset.sum_fiberwise_of_maps_to (g := fun p : α × β => f p.1)
        (fun p _ => Finset.mem_univ (f p.1)) R).symm
    rw [hfib]
    have hterm : ∀ z : γ, ∑ p : α × β with f p.1 = z, R p ≤ P_Z z := fun z => by
      by_cases hz : P_Z z = 0
      · have : ∀ p ∈ Finset.univ.filter (fun p : α × β => f p.1 = z), R p = 0 := fun p hp => by
          have hf : f p.1 = z := (Finset.mem_filter.mp hp).2
          simp [R, hf, hz]
        rw [Finset.sum_eq_zero this, hz]
      · have hsum_z : ∑ p : α × β with f p.1 = z, R p =
            (∑ a : α with f a = z, Q₁ a) * (∑ b : β with g b = z, Q₂ b) / P_Z z := by
          rw [Finset.sum_mul_sum, Finset.sum_div]
          have hdiv_in : ∑ i with f i = z, (∑ j with g j = z, Q₁ i * Q₂ j) / P_Z z =
              ∑ i with f i = z, ∑ j with g j = z, Q₁ i * Q₂ j / P_Z z :=
            Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
          rw [hdiv_in, ← Finset.sum_product']
          have hset : (Finset.univ.filter fun p : α × β => f p.1 = z ∧ g p.2 = z) =
              (Finset.univ.filter fun a : α => f a = z) ×ˢ
                (Finset.univ.filter fun b : β => g b = z) := by
            ext ⟨a, b⟩; simp
          rw [← hset]
          have hsub : (Finset.univ.filter fun p : α × β => f p.1 = z ∧ g p.2 = z) ⊆
              (Finset.univ.filter fun p : α × β => f p.1 = z) := by
            intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hp' := (Finset.mem_filter.mp hp).2
            simp [R, hp'.1, hp'.2, hz]
          · intro p hp hnot
            have hp1 : f p.1 = z := (Finset.mem_filter.mp hp).2
            have hne : g p.2 ≠ z := fun hg =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hg⟩)
            simp [R, hp1, Ne.symm hne]
        rw [hsum_z, hPZ_eq_g z]
        have : P_Z z * P_Z z / P_Z z = P_Z z := mul_div_cancel_right₀ _ hz
        linarith
    calc ∑ z : γ, ∑ p : α × β with f p.1 = z, R p
        ≤ ∑ z : γ, P_Z z := Finset.sum_le_sum fun z _ => hterm z
      _ = ∑ a : α, Q₁ a :=
          Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ => Finset.mem_univ _) Q₁
      _ = ∑ p : α × β, Q p := (Fintype.sum_prod_type Q).symm
      _ = 1 := hQ.2
  have hRsupp : ∀ p, Q p ≠ 0 → 0 < R p := fun ⟨a, b⟩ hne => by
    have hQpos : 0 < Q (a, b) := lt_of_le_of_ne (hQ.1 (a, b)) (Ne.symm hne)
    have hQ₁pos : 0 < Q₁ a :=
      lt_of_lt_of_le hQpos (Finset.single_le_sum (fun b' _ => hQ.1 (a, b')) (Finset.mem_univ b))
    have hQ₂pos : 0 < Q₂ b :=
      lt_of_lt_of_le hQpos (Finset.single_le_sum (fun a' _ => hQ.1 (a', b)) (Finset.mem_univ a))
    have hPZpos : 0 < P_Z (f a) :=
      lt_of_lt_of_le hQ₁pos (Finset.single_le_sum (fun a' _ => hQ₁_nn a') (by simp))
    have hRval : R (a, b) = Q₁ a * Q₂ b / P_Z (f a) := by
      dsimp only [R]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨hfg a b hne, hPZpos.ne'⟩ h
    rw [hRval]
    exact div_pos (mul_pos hQ₁pos hQ₂pos) hPZpos
  have hg := gibbs_ineq hQ hR0 hRsum hRsupp
  have hrhs : ∑ p : α × β, -(Q p * Real.logb 2 (R p)) =
      shannonEntropy Q₁ + shannonEntropy Q₂ - shannonEntropy P_Z := by
    have hterm : ∀ p : α × β, -(Q p * Real.logb 2 (R p)) =
        -(Q p * Real.logb 2 (Q₁ p.1)) + -(Q p * Real.logb 2 (Q₂ p.2)) -
          -(Q p * Real.logb 2 (P_Z (f p.1))) := fun ⟨a, b⟩ => by
      by_cases h0 : Q (a, b) = 0
      · simp [h0]
      · have hQpos : 0 < Q (a, b) := lt_of_le_of_ne (hQ.1 (a, b)) (Ne.symm h0)
        have hQ₁pos : 0 < Q₁ a :=
          lt_of_lt_of_le hQpos (Finset.single_le_sum (fun b' _ => hQ.1 (a, b')) (Finset.mem_univ b))
        have hQ₂pos : 0 < Q₂ b :=
          lt_of_lt_of_le hQpos (Finset.single_le_sum (fun a' _ => hQ.1 (a', b)) (Finset.mem_univ a))
        have hPZpos : 0 < P_Z (f a) :=
          lt_of_lt_of_le hQ₁pos (Finset.single_le_sum (fun a' _ => hQ₁_nn a') (by simp))
        have hRval : R (a, b) = Q₁ a * Q₂ b / P_Z (f a) := by
          dsimp only [R]
          exact ite_eq_left_iff.mpr fun h => absurd ⟨hfg a b h0, hPZpos.ne'⟩ h
        rw [hRval, Real.logb_div (mul_pos hQ₁pos hQ₂pos).ne' hPZpos.ne',
          Real.logb_mul hQ₁pos.ne' hQ₂pos.ne']
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ p : α × β, -(Q p * Real.logb 2 (Q₁ p.1)) = shannonEntropy Q₁ := by
      rw [Fintype.sum_prod_type, shannonEntropy]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    have h2 : ∑ p : α × β, -(Q p * Real.logb 2 (Q₂ p.2)) = shannonEntropy Q₂ := by
      rw [Fintype.sum_prod_type_right, shannonEntropy]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    have h3 : ∑ p : α × β, -(Q p * Real.logb 2 (P_Z (f p.1))) = shannonEntropy P_Z := by
      rw [Fintype.sum_prod_type, shannonEntropy]
      calc ∑ a : α, ∑ b : β, -(Q (a, b) * Real.logb 2 (P_Z (f a)))
          = ∑ a : α, -(Q₁ a * Real.logb 2 (P_Z (f a))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        _ = ∑ z : γ, ∑ a : α with f a = z, -(Q₁ a * Real.logb 2 (P_Z (f a))) :=
            (Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ => Finset.mem_univ _)
              (fun a => -(Q₁ a * Real.logb 2 (P_Z (f a))))).symm
        _ = ∑ z : γ, -(P_Z z * Real.logb 2 (P_Z z)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            have : ∑ a : α with f a = z, -(Q₁ a * Real.logb 2 (P_Z (f a))) =
                ∑ a : α with f a = z, -(Q₁ a * Real.logb 2 (P_Z z)) :=
              Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
            rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [h1, h2, h3]
  linarith

/-- Empirical symbol count of a word `w : Fin n → α`. -/
@[expose] def empCount {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun t : Fin n => w t = a).card

/-- Type class of all length-`n` words over `α` with empirical count `c`. -/
def typeClass {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : α → ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w : Fin n → α => empCount w = c

theorem mem_typeClass {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {c : α → ℕ}
    {w : Fin n → α} : w ∈ typeClass n c ↔ empCount w = c := by
  unfold typeClass
  simp

lemma sum_empCount {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α) :
    ∑ a : α, empCount w a = n := by
  dsimp only [empCount]
  calc ∑ a : α, (Finset.univ.filter fun t : Fin n => w t = a).card
      = ∑ a : α, ∑ _t : Fin n with w _t = a, (1 : ℕ) := by simp
    _ = ∑ _t : Fin n, (1 : ℕ) :=
        Finset.sum_fiberwise_of_maps_to (g := w) (fun t _ => Finset.mem_univ _) (fun _ => 1)
    _ = n := by simp

private lemma prod_word_eq_prod_pow {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (w : Fin n → α) (P : α → ℝ) :
    ∏ t : Fin n, P (w t) = ∏ a : α, P a ^ empCount w a := by
  calc ∏ t : Fin n, P (w t)
      = ∏ a : α, ∏ t : Fin n with w t = a, P (w t) :=
        (Finset.prod_fiberwise_of_maps_to (g := w) (fun t _ => Finset.mem_univ _)
          (fun t => P (w t))).symm
    _ = ∏ a : α, ∏ _t : Fin n with w _t = a, P a := by
        refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2]
    _ = ∏ a : α, P a ^ empCount w a := by
        refine Finset.prod_congr rfl fun a _ => by rw [Finset.prod_const, empCount]

private lemma prod_pow_eq_two_rpow_neg_entropy {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    {c : α → ℕ} :
    (∏ a : α, ((c a : ℝ) / (n : ℝ)) ^ c a) =
      (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy (fun a => (c a : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hterm : ∀ a : α, ((c a : ℝ) / (n : ℝ)) ^ c a =
      (2 : ℝ) ^ ((n : ℝ) * (((c a : ℝ) / (n : ℝ)) * Real.logb 2 ((c a : ℝ) / (n : ℝ)))) :=
    fun a => by
      by_cases h0 : c a = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < (c a : ℝ) / (n : ℝ) := by positivity
        have hexp : (n : ℝ) * (((c a : ℝ) / (n : ℝ)) * Real.logb 2 ((c a : ℝ) / (n : ℝ))) =
            (c a : ℝ) * Real.logb 2 ((c a : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
        rw [hexp, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast]
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [shannonEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Upper bound on type-class cardinality: `|T_n(c)| ≤ 2^{n H(c / n)}`. -/
theorem card_typeClass_le_two_pow_entropy {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) {c : α → ℕ} (hc : ∑ a : α, c a = n) :
    ((typeClass n c).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (fun a => (c a : ℝ) / (n : ℝ))) := by
  let P : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
  have hPsum : ∑ a : α, P a = 1 := by
    dsimp only [P]
    rw [← Finset.sum_div]
    have hcn : (∑ a : α, (c a : ℝ)) = (n : ℝ) := by exact_mod_cast hc
    rw [hcn, div_self (by positivity)]
  have h1 : ∑ w : Fin n → α, ∏ t : Fin n, P (w t) = 1 := by
    rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPsum, one_pow]
  have h2 : ∑ w ∈ typeClass n c, ∏ t : Fin n, P (w t) ≤ 1 := by
    rw [← h1]
    refine Finset.sum_le_univ_sum_of_nonneg fun w => Finset.prod_nonneg fun t _ => ?_
    dsimp only [P]; positivity
  have hconst : ∑ w ∈ typeClass n c, ∏ t : Fin n, P (w t) =
      ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) := by
    have hval : ∀ w ∈ typeClass n c, ∏ t : Fin n, P (w t) =
        (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) := fun w hw => by
      rw [prod_word_eq_prod_pow, mem_typeClass.mp hw, prod_pow_eq_two_rpow_neg_entropy hn]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at h2
  calc ((typeClass n c).card : ℝ)
      = ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) *
          (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf; simp
    _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) := one_mul _

private lemma empCount_cons {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (w : Fin n → α) (b : α) :
    empCount (Fin.cons a w) b = (if a = b then 1 else 0) + empCount w b := by
  simp only [empCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma card_typeClass_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (c : α → ℕ), ∑ a : α, c a = n →
      (typeClass n c).card = Nat.multinomial Finset.univ c := by
  intro n
  induction n with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by
      funext a
      exact (Finset.sum_eq_zero_iff.mp hc) a (Finset.mem_univ a)
    subst hc0
    have huniv : typeClass 0 (0 : α → ℕ) = Finset.univ := by
      ext w
      simp only [mem_typeClass, Finset.mem_univ, iff_true]
      funext a
      simp [empCount]
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    have hspec := Nat.multinomial_spec Finset.univ (0 : α → ℕ)
    simp at hspec
    exact hspec.symm
  | succ n ih =>
    intro c hc
    have hprod_pos : 0 < ∏ a : α, (c a).factorial :=
      Finset.prod_pos fun a _ => Nat.factorial_pos _
    have hfib : (typeClass (n + 1) c).card =
        ∑ a : α, ((typeClass (n + 1) c).filter fun w => w 0 = a).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin (n + 1) → α => w 0)
          (fun w _ => Finset.mem_univ _) (fun _ => 1)]
      refine Finset.sum_congr rfl fun a _ => by simp
    have hpiece : ∀ a : α,
        ((typeClass (n + 1) c).filter fun w => w 0 = a).card * (∏ b : α, (c b).factorial) =
          c a * n.factorial := fun a => by
      by_cases hca : c a = 0
      · have hempty : ((typeClass (n + 1) c).filter fun w => w 0 = a) = ∅ := by
          ext w
          simp only [Finset.mem_filter, mem_typeClass, Finset.notMem_empty, iff_false, not_and]
          intro heq hw0
          have h1 : 1 ≤ empCount w a := Finset.card_pos.mpr ⟨0, by simp [hw0]⟩
          rw [heq] at h1
          omega
        rw [hempty, Finset.card_empty, hca, zero_mul, zero_mul]
      · let c' : α → ℕ := Function.update c a (c a - 1)
        have hc'_sum : ∑ b : α, c' b = n := by
          have hadd : ∑ b : α, c' b + 1 = ∑ b : α, c b := by
            rw [← Finset.add_sum_erase _ c' (Finset.mem_univ a),
              ← Finset.add_sum_erase _ c (Finset.mem_univ a)]
            have hrest : ∑ b ∈ Finset.univ.erase a, c' b = ∑ b ∈ Finset.univ.erase a, c b :=
              Finset.sum_congr rfl fun b hb =>
                Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
            have hca' : c' a = c a - 1 := Function.update_self a (c a - 1) c
            rw [hrest, hca']
            omega
          omega
        have hbij : ((typeClass (n + 1) c).filter fun w => w 0 = a).card =
            (typeClass n c').card := by
          refine Finset.card_bij (fun w _ => w ∘ Fin.succ) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, mem_typeClass] at hw ⊢
            funext b
            have hcons : Fin.cons (w 0) (w ∘ Fin.succ) = w := Fin.cons_self_tail w
            have hcb := empCount_cons (w 0) (w ∘ Fin.succ) b
            rw [hcons, hw.1, hw.2] at hcb
            by_cases hab : a = b
            · subst hab; simp only [c', Function.update_self, ↓reduceIte] at hcb ⊢; omega
            · simp only [c', Function.update_of_ne (Ne.symm hab), hab, ↓reduceIte,
                zero_add] at hcb ⊢
              exact hcb.symm
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [Finset.mem_filter] at hw₁ hw₂
            have htail : Fin.tail w₁ = Fin.tail w₂ := heq
            rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, hw₁.2, hw₂.2, htail]
          · intro w' hw'
            rw [mem_typeClass] at hw'
            refine ⟨Fin.cons a w', ?_, by funext i; simp⟩
            simp only [Finset.mem_filter, mem_typeClass, Fin.cons_zero, and_true]
            funext b
            rw [empCount_cons, hw']
            by_cases hab : a = b
            · subst hab; simp only [c', Function.update_self, ↓reduceIte]; omega
            · simp only [c', Function.update_of_ne (Ne.symm hab), hab, ↓reduceIte, zero_add]
        rw [hbij, ih c' hc'_sum]
        have hprod_rel : ∏ b : α, (c b).factorial = c a * ∏ b : α, (c' b).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          have hrest : ∏ b ∈ Finset.univ.erase a, (c' b).factorial =
              ∏ b ∈ Finset.univ.erase a, (c b).factorial :=
            Finset.prod_congr rfl fun b hb => by
              dsimp only [c']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
          have hca' : c' a = c a - 1 := Function.update_self a (c a - 1) c
          rw [hrest, hca', ← mul_assoc]
          congr 1
          cases h : c a with
          | zero => exact absurd h hca
          | succ m => exact Nat.factorial_succ m
        rw [hprod_rel]
        have hspec := Nat.multinomial_spec Finset.univ c'
        rw [hc'_sum] at hspec
        calc Nat.multinomial Finset.univ c' * (c a * ∏ b : α, (c' b).factorial)
            = c a * ((∏ b : α, (c' b).factorial) * Nat.multinomial Finset.univ c') := by ring
          _ = c a * n.factorial := by rw [hspec]
    have hmul : (typeClass (n + 1) c).card * (∏ b : α, (c b).factorial) = (n + 1).factorial := by
      rw [hfib, Finset.sum_mul]
      simp_rw [hpiece]
      rw [← Finset.sum_mul, hc, Nat.factorial_succ]
    have hspec := Nat.multinomial_spec Finset.univ c
    rw [hc] at hspec
    have hboth : (typeClass (n + 1) c).card * (∏ b : α, (c b).factorial) =
        Nat.multinomial Finset.univ c * (∏ b : α, (c b).factorial) := by
      rw [hmul, ← hspec, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hprod_pos hboth

private lemma factorial_mul_pow_le_factorial_mul_pow (x y : ℕ) :
    x.factorial * x ^ y ≤ y.factorial * x ^ x := by
  by_cases hx : x = 0
  · subst hx
    cases y with
    | zero => simp
    | succ m => simp
  · rcases le_total y x with hyx | hxy
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
      have hgen : ∀ k ≤ d, (y + k).factorial ≤ y.factorial * (y + d) ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          rw [← add_assoc, Nat.factorial_succ, pow_succ]
          calc (y + k + 1) * (y + k).factorial
              ≤ (y + d) * (y.factorial * (y + d) ^ k) := Nat.mul_le_mul (by omega) h1
            _ = y.factorial * ((y + d) ^ k * (y + d)) := by ring
      calc (y + d).factorial * (y + d) ^ y
          ≤ (y.factorial * (y + d) ^ d) * (y + d) ^ y :=
            Nat.mul_le_mul_right _ (hgen d le_rfl)
        _ = y.factorial * (y + d) ^ (y + d) := by rw [pow_add]; ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have hgen : ∀ k : ℕ, x.factorial * x ^ k ≤ (x + k).factorial := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← add_assoc, Nat.factorial_succ, pow_succ]
          calc x.factorial * (x ^ k * x)
              = x * (x.factorial * x ^ k) := by ring
            _ ≤ (x + k + 1) * (x + k).factorial := Nat.mul_le_mul (by omega) ih
      calc x.factorial * x ^ (x + d)
          = (x.factorial * x ^ d) * x ^ x := by rw [pow_add]; ring
        _ ≤ (x + d).factorial * x ^ x := Nat.mul_le_mul_right _ (hgen d)

/-- Elementary lower bound on type-class cardinality (no Stirling formula needed):
`2^{n H(c / n)} / (n + 1)^{|α|} ≤ |T_n(c)|`. -/
theorem card_typeClass_ge_poly_inv_mul_two_pow_entropy {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) {c : α → ℕ} (hc : ∑ a : α, c a = n) :
    (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (fun a => (c a : ℝ) / (n : ℝ))) /
        ((n + 1 : ℝ) ^ Fintype.card α) ≤
      ((typeClass n c).card : ℝ) := by
  let P : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
  have hPsum : ∑ a : α, P a = 1 := by
    dsimp only [P]
    rw [← Finset.sum_div]
    have hcn : (∑ a : α, (c a : ℝ)) = (n : ℝ) := by exact_mod_cast hc
    rw [hcn, div_self (by positivity)]
  have hmax : ∀ c' ∈ Finset.piAntidiag (Finset.univ : Finset α) n,
      (Nat.multinomial Finset.univ c' : ℝ) * ∏ a : α, P a ^ c' a ≤
        (Nat.multinomial Finset.univ c : ℝ) * ∏ a : α, P a ^ c a := by
    intro c' hc'
    have hc'_sum : ∑ a : α, c' a = n := (Finset.mem_piAntidiag.mp hc').1
    have hnat : Nat.multinomial Finset.univ c' * ∏ a : α, c a ^ c' a ≤
        Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a := by
      have hprod : (∏ a : α, (c a).factorial) * (∏ a : α, c a ^ c' a) ≤
          (∏ a : α, (c' a).factorial) * (∏ a : α, c a ^ c a) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun a _ =>
          factorial_mul_pow_le_factorial_mul_pow (c a) (c' a)
      have hspec1 := Nat.multinomial_spec Finset.univ c
      have hspec2 := Nat.multinomial_spec Finset.univ c'
      rw [hc] at hspec1
      rw [hc'_sum] at hspec2
      have hpos : 0 < (∏ a : α, (c a).factorial) * (∏ a : α, (c' a).factorial) :=
        Nat.mul_pos (Finset.prod_pos fun a _ => Nat.factorial_pos _)
          (Finset.prod_pos fun a _ => Nat.factorial_pos _)
      have hmul : (Nat.multinomial Finset.univ c' * ∏ a : α, c a ^ c' a) *
            ((∏ a : α, (c a).factorial) * (∏ a : α, (c' a).factorial)) ≤
          (Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a) *
            ((∏ a : α, (c a).factorial) * (∏ a : α, (c' a).factorial)) := by
        calc (Nat.multinomial Finset.univ c' * ∏ a : α, c a ^ c' a) *
              ((∏ a : α, (c a).factorial) * (∏ a : α, (c' a).factorial))
            = ((∏ a : α, (c' a).factorial) * Nat.multinomial Finset.univ c') *
                ((∏ a : α, (c a).factorial) * ∏ a : α, c a ^ c' a) := by ring
          _ = n.factorial * ((∏ a : α, (c a).factorial) * ∏ a : α, c a ^ c' a) := by rw [hspec2]
          _ ≤ n.factorial * ((∏ a : α, (c' a).factorial) * ∏ a : α, c a ^ c a) :=
              Nat.mul_le_mul_left _ hprod
          _ = ((∏ a : α, (c a).factorial) * Nat.multinomial Finset.univ c) *
                ((∏ a : α, (c' a).factorial) * ∏ a : α, c a ^ c a) := by rw [hspec1]
          _ = (Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a) *
                ((∏ a : α, (c a).factorial) * (∏ a : α, (c' a).factorial)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
    have hnat_r : (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (c a : ℝ) ^ c' a) ≤
        (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (c a : ℝ) ^ c a) := by
      exact_mod_cast hnat
    have hdiv_eq : ∀ d : α → ℕ, ∑ a : α, d a = n →
        ∏ a : α, P a ^ d a = (∏ a : α, (c a : ℝ) ^ d a) / ((n : ℝ) ^ n) := fun d hd => by
      dsimp only [P]
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd]
    rw [hdiv_eq c' hc'_sum, hdiv_eq c hc, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnat_r (by positivity)
  have hcard_anti : (Finset.piAntidiag (Finset.univ : Finset α) n).card ≤
      (n + 1) ^ Fintype.card α := by
    have hsub : Finset.piAntidiag (Finset.univ : Finset α) n ⊆
        Fintype.piFinset fun _ : α => Finset.range (n + 1) := by
      intro c' hc'
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_range]
      have h1 : c' a ≤ ∑ b : α, c' b :=
        Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
      have h2 : ∑ b : α, c' b = n := (Finset.mem_piAntidiag.mp hc').1
      omega
    calc (Finset.piAntidiag (Finset.univ : Finset α) n).card
        ≤ (Fintype.piFinset fun _ : α => Finset.range (n + 1)).card := Finset.card_le_card hsub
      _ = (n + 1) ^ Fintype.card α := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ Fintype.card α) *
      ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) := by
    calc (1 : ℝ)
        = (∑ a : α, P a) ^ n := by rw [hPsum, one_pow]
      _ = ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset α) n,
            (Nat.multinomial Finset.univ c' : ℝ) * ∏ a : α, P a ^ c' a :=
          Finset.sum_pow_eq_sum_piAntidiag Finset.univ P n
      _ ≤ ∑ _c' ∈ Finset.piAntidiag (Finset.univ : Finset α) n,
            ((Nat.multinomial Finset.univ c : ℝ) * ∏ a : α, P a ^ c a) :=
          Finset.sum_le_sum hmax
      _ = ((Finset.piAntidiag (Finset.univ : Finset α) n).card : ℝ) *
            ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← card_typeClass_eq_multinomial n c hc,
            prod_pow_eq_two_rpow_neg_entropy hn, mul_assoc]
      _ ≤ ((n + 1 : ℝ) ^ Fintype.card α) *
            ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P) := by
          have hcard_r : ((Finset.piAntidiag (Finset.univ : Finset α) n).card : ℝ) ≤
              ((n + 1 : ℝ) ^ Fintype.card α) := by exact_mod_cast hcard_anti
          gcongr
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P)
      = 1 * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) := (one_mul _).symm
    _ ≤ (((n + 1 : ℝ) ^ Fintype.card α) * ((typeClass n c).card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy P)) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((typeClass n c).card : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf
        simp [mul_comm]

/-! ### : Uniform integer matrix kernel bound modulo prime `M` -/

/-- If `A` is a `k × n` integer matrix with entries bounded by `B` in absolute value and `M` is a
prime exceeding `k! · B^k`, then `|ker(A mod M)| ≤ M^{n - rank_ℚ(A)}`. -/
theorem card_kernel_zmod_le {k n B M : ℕ} [Fact M.Prime]
    (A : Matrix (Fin k) (Fin n) ℤ) (hB : ∀ i t, |A i t| ≤ (B : ℤ))
    (hM : k.factorial * B ^ k < M) :
    (Finset.univ.filter fun w : Fin n → ZMod M =>
      A.map (Int.castRingHom (ZMod M)) *ᵥ w = 0).card ≤
      M ^ (n - (A.map (Int.castRingHom ℚ)).rank) := by
  let Aℚ : Matrix (Fin k) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  let r : ℕ := Aℚ.rank
  by_cases hr0 : r = 0
  · change (Finset.univ.filter fun w : Fin n → ZMod M =>
      A.map (Int.castRingHom (ZMod M)) *ᵥ w = 0).card ≤ M ^ (n - r)
    rw [hr0, Nat.sub_zero]
    calc (Finset.univ.filter fun w : Fin n → ZMod M =>
            A.map (Int.castRingHom (ZMod M)) *ᵥ w = 0).card
        ≤ (Finset.univ : Finset (Fin n → ZMod M)).card := Finset.card_filter_le _ _
      _ = M ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_le_k : r ≤ k := by
      have h1 : r ≤ Fintype.card (Fin k) := Matrix.rank_le_card_height Aℚ
      simpa using h1
    obtain ⟨rowIdx, colIdx, _hrow_inj, hcol_inj, hdetℚ⟩ := Matrix.exists_submatrix_det_ne_zero Aℚ
    let D : ℤ := (A.submatrix rowIdx colIdx).det
    have hDℚ : (D : ℚ) = (Aℚ.submatrix rowIdx colIdx).det := by
      have hmap := RingHom.map_det (Int.castRingHom ℚ) (A.submatrix rowIdx colIdx)
      simpa only [D, Aℚ, RingHom.mapMatrix_apply, Matrix.submatrix_map, Int.coe_castRingHom] using
        hmap
    have hD_ne : D ≠ 0 := fun h0 => hdetℚ (by rw [← hDℚ, h0, Int.cast_zero])
    have hB_pos : 1 ≤ B := by
      by_contra hB0
      have hBeq : B = 0 := by omega
      have hA0 : A = 0 := by
        ext i t
        have := hB i t
        rw [hBeq, Nat.cast_zero] at this
        exact abs_nonpos_iff.mp this
      have : D = 0 := by
        dsimp only [D]
        rw [hA0]
        have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
        exact Matrix.det_zero
      exact hD_ne this
    have hD_abs : |D| ≤ (r.factorial * B ^ r : ℕ) := by
      dsimp only [D]
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin r),
              Equiv.Perm.sign σ • ∏ j : Fin r, A (rowIdx (σ j)) (colIdx j)|
          ≤ ∑ σ : Equiv.Perm (Fin r),
              |Equiv.Perm.sign σ • ∏ j : Fin r, A (rowIdx (σ j)) (colIdx j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ σ : Equiv.Perm (Fin r), ∏ j : Fin r, |A (rowIdx (σ j)) (colIdx j)| := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 ∨
                ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = -1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
            rcases hsign with h | h <;> simp [h]
        _ ≤ ∑ _σ : Equiv.Perm (Fin r), (B : ℤ) ^ r := by
            refine Finset.sum_le_sum fun σ _ => ?_
            calc ∏ j : Fin r, |A (rowIdx (σ j)) (colIdx j)|
                ≤ ∏ _j : Fin r, (B : ℤ) :=
                  Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hB _ _
              _ = (B : ℤ) ^ r := by simp
        _ = (r.factorial * B ^ r : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; rfl
    have hD_nat_lt : D.natAbs < M := by
      have h1 : (D.natAbs : ℤ) ≤ (r.factorial * B ^ r : ℕ) := by
        rw [← Int.abs_eq_natAbs]; exact hD_abs
      have h2 : D.natAbs ≤ r.factorial * B ^ r := by exact_mod_cast h1
      have h3 : r.factorial * B ^ r ≤ k.factorial * B ^ k :=
        Nat.mul_le_mul (Nat.factorial_le hr_le_k) (Nat.pow_le_pow_right hB_pos hr_le_k)
      omega
    have hD_zmod_ne : (D : ZMod M) ≠ 0 := by
      intro h0
      have hdvd : (M : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D M).mp h0
      have hdvd_nat : M ∣ D.natAbs := Int.natCast_dvd.mp hdvd
      have hle : M ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) hdvd_nat
      omega
    let A_M : Matrix (Fin k) (Fin n) (ZMod M) := A.map (Int.castRingHom (ZMod M))
    have hdetM : (A_M.submatrix rowIdx colIdx).det ≠ 0 := by
      have hmap := RingHom.map_det (Int.castRingHom (ZMod M)) (A.submatrix rowIdx colIdx)
      have hEq : (A_M.submatrix rowIdx colIdx).det = (D : ZMod M) := by
        simpa only [D, A_M, RingHom.mapMatrix_apply, Matrix.submatrix_map, Int.coe_castRingHom]
          using hmap.symm
      rw [hEq]
      exact hD_zmod_ne
    let Scols : Finset (Fin n) := Finset.univ.image colIdx
    let Tcols : Finset (Fin n) := Scolsᶜ
    have hScard : Scols.card = r := by
      rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Fintype.card_fin]
    have hTcard : Tcols.card = n - r := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    let ker := Finset.univ.filter fun w : Fin n → ZMod M => A_M *ᵥ w = 0
    have hinj : Set.InjOn (fun (w : Fin n → ZMod M) (t : Tcols) => w t.1) (ker : Set _) := by
      intro w₁ hw₁ w₂ hw₂ hres
      have hker₁ : A_M *ᵥ w₁ = 0 := (Finset.mem_filter.mp hw₁).2
      have hker₂ : A_M *ᵥ w₂ = 0 := (Finset.mem_filter.mp hw₂).2
      let u : Fin n → ZMod M := w₁ - w₂
      have hu_ker : A_M *ᵥ u = 0 := by
        dsimp only [u]; rw [Matrix.mulVec_sub, hker₁, hker₂, sub_self]
      have hu_out : ∀ t ∉ Scols, u t = 0 := fun t ht => by
        have htT : t ∈ Tcols := Finset.mem_compl.mpr ht
        have heq := congrFun hres ⟨t, htT⟩
        dsimp only [u, Pi.sub_apply]
        exact sub_eq_zero.mpr heq
      have hsub_mul : (A_M.submatrix rowIdx colIdx) *ᵥ (u ∘ colIdx) = 0 := by
        funext a
        have hrow := congrFun hu_ker (rowIdx a)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.submatrix_apply,
          Function.comp_apply] at hrow ⊢
        rw [← hrow]
        have hsum_S : ∑ t : Fin n, A_M (rowIdx a) t * u t =
            ∑ t ∈ Scols, A_M (rowIdx a) t * u t := by
          refine (Finset.sum_subset (Finset.subset_univ Scols) ?_).symm
          intro t _ ht
          rw [hu_out t ht, mul_zero]
        rw [hsum_S, Finset.sum_image (fun x _ y _ hxy => hcol_inj hxy)]
      have hu_in : u ∘ colIdx = 0 := by
        have h1 := congrArg ((A_M.submatrix rowIdx colIdx).adjugate *ᵥ ·) hsub_mul
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
          Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        funext j
        have hj := congrFun h1 j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hdetM
      funext t
      by_cases ht : t ∈ Scols
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact sub_eq_zero.mp (congrFun hu_in j)
      · exact sub_eq_zero.mp (hu_out t ht)
    have hcard_le : ker.card ≤ Fintype.card (Tcols → ZMod M) := by
      have h := Finset.card_le_card_of_injOn
        (f := fun (w : Fin n → ZMod M) (t : Tcols) => w t.1)
        (fun w _ => Finset.mem_univ _) hinj
      simpa only [Finset.card_univ] using h
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hTcard] at hcard_le
    exact hcard_le

end

end CslibFrontier.Foundations.Combinatorics.Additive
