module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Semigroups, Finite Monoids, and Green's Relations

Foundational algebraic theory of finite semigroups and finite monoids:

* Positive semigroup powers (`spow`), uniform idempotent powers (`exists_idempotent_pow`,
  `monoidOmega`), and index/period stabilization (`exists_index_period`).
* Groups contained inside a semigroup or monoid (`IsGroupSubset`, `LocalGroup`), aperiodicity
  (`IsAperiodicSemigroup`, `IsAperiodicMonoid`, `IsAperiodicSubset`), and solvability
  (`IsSolvableMonoid`).
* Green's preorders and equivalence relations (`GreenRLe`, `GreenLLe`, `GreenJLe`, `GreenR`,
  `GreenL`, `GreenH`, `GreenJ`), finite stability, and `H`-triviality of finite aperiodic
  monoids.
* Semigroup word evaluation (`evalOpt`).
-/

public section

namespace CslibFrontier.Computability.Languages

/-! ### Positive semigroup powers and idempotent powers -/

/-- `spow x n` denotes the `(n + 1)`-th power of `x` in a semigroup (`spow x 0 = x`). -/
def spow {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => spow x n * x

@[simp]
theorem spow_zero {S : Type*} [Semigroup S] (x : S) : spow x 0 = x := by rfl

theorem spow_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    spow x (n + 1) = spow x n * x := by rfl

theorem spow_add {S : Type*} [Semigroup S] (x : S) (m n : ℕ) :
    spow x (m + n + 1) = spow x m * spow x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, spow_succ, ih, spow_succ, mul_assoc]

theorem spow_eq_pow_succ {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    spow x n = x ^ (n + 1) := by
  induction n with
  | zero => simp [spow]
  | succ n ih => rw [spow_succ, ih, ← pow_succ]

theorem spow_mul_comm {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    x * spow x n = spow x n * x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spow_succ, ← mul_assoc, ih, mul_assoc]

/-- Every element of a finite semigroup has a positive idempotent power. -/
theorem exists_spow_idempotent {S : Type*} [Semigroup S] [Finite S] (x : S) :
    ∃ m : ℕ, 0 < m ∧ spow x (m - 1) * spow x (m - 1) = spow x (m - 1) := by
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => spow x n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let p : ℕ := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hstep : ∀ k : ℕ, spow x (i + k + p) = spow x (i + k) := by
    intro k
    induction k with
    | zero => simpa [p, Nat.add_sub_of_le (le_of_lt hlt)] using hEq.symm
    | succ k ih =>
      rw [show i + (k + 1) + p = (i + k + p) + 1 by omega, spow_succ, ih]
      rfl
  have hmult : ∀ q k : ℕ, spow x (i + k + q * p) = spow x (i + k) := by
    intro q k
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, show i + k + q * p + p = i + (k + q * p) + p by omega,
        hstep, show i + (k + q * p) = i + k + q * p by omega, ih]
  let m : ℕ := (i + 1) * p
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos i) hp
  have hm_ge : i ≤ m - 1 := by
    have : i + 1 ≤ (i + 1) * p := Nat.le_mul_of_pos_right _ hp
    omega
  refine ⟨m, hm_pos, ?_⟩
  rw [← spow_add]
  have h1 : (m - 1) + (m - 1) + 1 = i + (m - 1 - i) + (i + 1) * p := by omega
  have h2 : i + (m - 1 - i) = m - 1 := by omega
  rw [h1, hmult, h2]

/-- Every finite semigroup has a uniform positive idempotent power `ω > 0`. -/
theorem exists_semigroup_idempotent_pow (S : Type*) [Semigroup S] [Finite S] :
    ∃ ω : ℕ, 0 < ω ∧ ∀ x : S, spow x (ω - 1) * spow x (ω - 1) = spow x (ω - 1) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  choose m hm_pos hm_idem using (exists_spow_idempotent (S := S))
  let ω : ℕ := ∏ x : S, m x
  have hω_pos : 0 < ω := by
    have : ∀ s : Finset S, 0 < ∏ x ∈ s, m x := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (hm_pos a) ih
    exact this Finset.univ
  refine ⟨ω, hω_pos, fun x => ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ x)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hpow : ∀ k : ℕ, 0 < k → spow x (k * m x - 1) = spow x (m x - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (k + 2) * m x - 1 = ((k + 1) * m x - 1) + (m x - 1) + 1 := by
          have := hm_pos x
          have hle : 1 ≤ (k + 1) * m x := Nat.mul_pos (Nat.succ_pos k) this
          ring_nf; omega
        rw [h1, spow_add, ih (Nat.succ_pos k), hm_idem x]
  have hq' : ω = m x * q := hq
  rw [hq', mul_comm, hpow q hq_pos, hm_idem x]

/-- Every finite monoid has a uniform positive idempotent power `ω > 0`: `x ^ ω * x ^ ω = x ^ ω`. -/
theorem exists_idempotent_pow (M : Type*) [Monoid M] [Finite M] :
    ∃ ω : ℕ, 0 < ω ∧ ∀ x : M, x ^ ω * x ^ ω = x ^ ω := by
  obtain ⟨ω, hpos, hidem⟩ := exists_semigroup_idempotent_pow M
  refine ⟨ω, hpos, fun x => ?_⟩
  have h := hidem x
  rw [spow_eq_pow_succ, Nat.sub_add_cancel hpos] at h
  exact h

/-- A chosen uniform positive idempotent power for a finite monoid `M`. -/
noncomputable def monoidOmega (M : Type*) [Monoid M] [Finite M] : ℕ :=
  Classical.choose (exists_idempotent_pow M)

theorem monoidOmega_pos (M : Type*) [Monoid M] [Finite M] : 0 < monoidOmega M :=
  (Classical.choose_spec (exists_idempotent_pow M)).1

theorem pow_monoidOmega_mul_self {M : Type*} [Monoid M] [Finite M] (x : M) :
    x ^ monoidOmega M * x ^ monoidOmega M = x ^ monoidOmega M :=
  (Classical.choose_spec (exists_idempotent_pow M)).2 x

theorem pow_mul_monoidOmega {M : Type*} [Monoid M] [Finite M] (x : M) {k : ℕ} (hk : 0 < k) :
    x ^ (k * monoidOmega M) = x ^ monoidOmega M := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_mul, pow_add, ih (Nat.succ_pos k), pow_monoidOmega_mul_self]

/-- Minimal index `s ≥ 1` and period `t ≥ 1` of an element `x` in a finite monoid `M`. -/
theorem exists_index_period {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
      (∀ i : ℕ, x ^ (s + i + t) = x ^ (s + i)) ∧
      (∀ i j : ℕ, i < t → j < t → x ^ (s + i) = x ^ (s + j) → i = j) := by
  classical
  have hrep : ∃ s : ℕ, 1 ≤ s ∧ ∃ t : ℕ, 1 ≤ t ∧ x ^ (s + t) = x ^ s := by
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ (n + 1))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    exact ⟨i + 1, by omega, j - i, by omega, by
      simpa [show i + 1 + (j - i) = j + 1 by omega] using hEq.symm⟩
  let s := Nat.find hrep
  have hs_spec : 1 ≤ s ∧ ∃ t : ℕ, 1 ≤ t ∧ x ^ (s + t) = x ^ s := Nat.find_spec hrep
  let t := Nat.find hs_spec.2
  have ht_spec : 1 ≤ t ∧ x ^ (s + t) = x ^ s := Nat.find_spec hs_spec.2
  refine ⟨s, t, hs_spec.1, ht_spec.1, ?_, ?_⟩
  · intro i
    rw [show s + i + t = s + t + i by omega, pow_add, ht_spec.2, ← pow_add]
  · intro i j hi hj hEq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hEq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hlt_t : j - i < t := by omega
    have hstep : ∀ k : ℕ, x ^ (s + i + k + (j - i)) = x ^ (s + i + k) := by
      intro k
      rw [show s + i + k + (j - i) = s + j + k by omega, pow_add, ← hEq, ← pow_add]
    have hper : ∀ m : ℕ, x ^ (s + m + t) = x ^ (s + m) := by
      intro m
      rw [show s + m + t = s + t + m by omega, pow_add, ht_spec.2, ← pow_add]
    have hmul_t : ∀ q m : ℕ, x ^ (s + m + q * t) = x ^ (s + m) := by
      intro q m
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, show s + m + q * t + t = s + (m + q * t) + t by omega,
          hper, show s + (m + q * t) = s + m + q * t by omega, ih]
    have hlt_t_s : x ^ (s + (j - i)) = x ^ s := by
      calc x ^ (s + (j - i))
          = x ^ (s + (j - i) + 1 * t) := (hmul_t 1 (j - i)).symm
        _ = x ^ (s + i + (t - i) + (j - i)) := by congr 1; omega
        _ = x ^ (s + i + (t - i)) := hstep (t - i)
        _ = x ^ (s + t) := by congr 1; omega
        _ = x ^ s := ht_spec.2
    exact Nat.find_min hs_spec.2 hlt_t ⟨by omega, hlt_t_s⟩

/-! ### Groups inside a semigroup or monoid, aperiodicity, and solvability -/

/-- A subset `S` of a semigroup `M` is a **group subset** (a group contained in `M`) if it is
closed under multiplication and possesses an identity element `e ∈ S` and two-sided inverses in
`S`. Note that `e` is an idempotent of `M`, not necessarily `1_M`. -/
@[expose] def IsGroupSubset {M : Type*} [Semigroup M] (S : Set M) : Prop :=
  ∃ e ∈ S,
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧
    (∀ x ∈ S, e * x = x ∧ x * e = x) ∧
    (∀ x ∈ S, ∃ y ∈ S, x * y = e ∧ y * x = e)

/-- The identity element of a group subset is unique. -/
theorem IsGroupSubset.unique_id {M : Type*} [Semigroup M] {S : Set M} {e₁ e₂ : M}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hid₁ : ∀ x ∈ S, e₁ * x = x ∧ x * e₁ = x)
    (hid₂ : ∀ x ∈ S, e₂ * x = x ∧ x * e₂ = x) : e₁ = e₂ := by
  calc e₁ = e₁ * e₂ := (hid₂ e₁ he₁).2.symm
    _ = e₂ := (hid₁ e₂ he₂).1

/-- Type wrapper equipping a group subset `S ⊆ M` with its genuine `Group` structure. -/
@[ext]
structure LocalGroup {M : Type*} [Semigroup M] {S : Set M} (hS : IsGroupSubset S) where
  /-- The underlying element of `M`. -/
  val : M
  /-- Membership in the group subset `S`. -/
  mem : val ∈ S

noncomputable instance {M : Type*} [Semigroup M] {S : Set M} (hS : IsGroupSubset S) :
    Group (LocalGroup hS) where
  mul a b := ⟨a.val * b.val, hS.choose_spec.2.1 a.val a.mem b.val b.mem⟩
  mul_assoc a b c := LocalGroup.ext (mul_assoc a.val b.val c.val)
  one := ⟨hS.choose, hS.choose_spec.1⟩
  one_mul a := LocalGroup.ext (hS.choose_spec.2.2.1 a.val a.mem).1
  mul_one a := LocalGroup.ext (hS.choose_spec.2.2.1 a.val a.mem).2
  inv a :=
    let hinv := hS.choose_spec.2.2.2 a.val a.mem
    ⟨hinv.choose, hinv.choose_spec.1⟩
  inv_mul_cancel a := LocalGroup.ext (hS.choose_spec.2.2.2 a.val a.mem).choose_spec.2.2

instance {M : Type*} [Semigroup M] [Finite M] {S : Set M} (hS : IsGroupSubset S) :
    Finite (LocalGroup hS) :=
  Finite.of_injective LocalGroup.val fun _ _ h => LocalGroup.ext h

@[simp]
theorem LocalGroup.val_mul {M : Type*} [Semigroup M] {S : Set M} {hS : IsGroupSubset S}
    (a b : LocalGroup hS) : (a * b).val = a.val * b.val := by rfl

theorem LocalGroup.val_list_prod {M : Type*} [Monoid M] {S : Set M} {hS : IsGroupSubset S}
    (w : List (LocalGroup hS)) (hw : w ≠ []) :
    (w.prod).val = (w.map LocalGroup.val).prod := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.prod_cons, LocalGroup.val_mul, ih (List.cons_ne_nil b t)]
      simp only [List.map_cons, List.prod_cons]

/-- A semigroup `S` is **aperiodic** if there exists `n` such that `spow x (n + 1) = spow x n` for
all `x ∈ S`. -/
@[expose]
def IsAperiodicSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∃ n : ℕ, ∀ x : S, spow x (n + 1) = spow x n

/-- A monoid `M` is **aperiodic** if there exists `n` such that `x ^ (n + 1) = x ^ n` for all
`x ∈ M`. -/
@[expose]
def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ n : ℕ, ∀ x : M, x ^ (n + 1) = x ^ n

theorem isAperiodicMonoid_iff_semigroup (M : Type*) [Monoid M] :
    IsAperiodicMonoid M ↔ IsAperiodicSemigroup M := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun x => ?_⟩
    rw [spow_eq_pow_succ, spow_eq_pow_succ, pow_succ, hn x, ← pow_succ, hn x]
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, fun x => ?_⟩
    have h := hn x
    rw [spow_eq_pow_succ, spow_eq_pow_succ] at h
    exact h

/-- A subset `P` of a semigroup `M` is **aperiodic** (group-free) if every group contained in `P`
is trivial (`Subsingleton`). -/
@[expose]
def IsAperiodicSubset {M : Type*} [Semigroup M] (P : Set M) : Prop :=
  ∀ S : Set M, S ⊆ P → IsGroupSubset S → S.Subsingleton

/-- A semigroup or monoid `M` is **solvable** if every group contained in `M` is solvable. -/
@[expose]
def IsSolvableMonoid (M : Type*) [Semigroup M] : Prop :=
  ∀ (S : Set M) (hS : IsGroupSubset S), Group.IsSolvable (LocalGroup hS)

/-- A finite monoid is aperiodic iff `x ^ (monoidOmega M + 1) = x ^ (monoidOmega M)` for all `x`. -/
theorem isAperiodicMonoid_iff_pow_omega {M : Type*} [Monoid M] [Finite M] :
    IsAperiodicMonoid M ↔ ∀ x : M, x ^ (monoidOmega M + 1) = x ^ monoidOmega M := by
  constructor
  · rintro ⟨n, hn⟩ x
    have hge : ∀ k : ℕ, n ≤ k → x ^ k = x ^ n := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hn x]
    have hpos : 0 < monoidOmega M := monoidOmega_pos M
    have hmul_ge : n ≤ (n + 1) * monoidOmega M := by
      have : n + 1 ≤ (n + 1) * monoidOmega M := Nat.le_mul_of_pos_right _ hpos
      omega
    have h1 : x ^ monoidOmega M = x ^ n := by
      rw [← pow_mul_monoidOmega x (Nat.succ_pos n), hge _ hmul_ge]
    rw [pow_succ, h1, ← pow_succ, hn x]
  · intro h
    exact ⟨monoidOmega M, h⟩

/-- A finite monoid is aperiodic iff it contains no nontrivial group. -/
theorem isAperiodicMonoid_iff_no_nontrivial_group {M : Type*} [Monoid M] [Finite M] :
    IsAperiodicMonoid M ↔ ∀ S : Set M, IsGroupSubset S → S.Subsingleton := by
  constructor
  · rintro ⟨n, hn⟩ S hS a ha b hb
    let G := LocalGroup hS
    have hone : ∀ g : G, g = 1 := by
      intro g
      have hpow : ∀ k : ℕ, (g ^ (k + 1)).val = g.val ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, LocalGroup.val_mul, ih, ← pow_succ]
      have hEq : g ^ (n + 2) = g ^ (n + 1) := by
        apply LocalGroup.ext
        rw [hpow (n + 1), hpow n, pow_succ, hn g.val, ← pow_succ, hn g.val]
      have hmul : g ^ (n + 1) * g = g ^ (n + 1) * 1 := by simpa [pow_succ] using hEq
      exact mul_left_cancel hmul
    have ha1 : (⟨a, ha⟩ : G) = 1 := hone ⟨a, ha⟩
    have hb1 : (⟨b, hb⟩ : G) = 1 := hone ⟨b, hb⟩
    exact congrArg LocalGroup.val (ha1.trans hb1.symm)
  · intro hnogrp
    rw [isAperiodicMonoid_iff_pow_omega]
    intro x
    obtain ⟨s, t, hs, ht, hper, hdist⟩ := exists_index_period x
    let S : Set M := { y | ∃ i : ℕ, i < t ∧ y = x ^ (s + i) }
    have hmul_t : ∀ q m : ℕ, x ^ (s + m + q * t) = x ^ (s + m) := by
      intro q m
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, show s + m + q * t + t = s + (m + q * t) + t by omega,
          hper, show s + (m + q * t) = s + m + q * t by omega, ih]
    have hmem_ge : ∀ m : ℕ, s ≤ m → x ^ m ∈ S := by
      intro m hm
      refine ⟨(m - s) % t, Nat.mod_lt _ (by omega), ?_⟩
      have hdiv : m = s + (m - s) % t + ((m - s) / t) * t := by
        have := Nat.div_add_mod (m - s) t
        rw [mul_comm]; omega
      nth_rw 1 [hdiv]
      exact hmul_t ((m - s) / t) ((m - s) % t)
    let k : ℕ := (t - s % t) % t
    have hk_lt : k < t := Nat.mod_lt _ (by omega)
    have hk_dvd : t ∣ s + k := by
      have h1 : (s + k) % t = 0 := by
        have hlt : s % t < t := Nat.mod_lt _ (by omega)
        rw [Nat.add_mod, Nat.mod_eq_of_lt hk_lt]
        by_cases h0 : s % t = 0
        · simp [k, h0]
        · have hsub : t - s % t < t := by omega
          simp only [k]
          rw [Nat.mod_eq_of_lt hsub, show s % t + (t - s % t) = t by omega, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero h1
    obtain ⟨q₀, hq₀⟩ := hk_dvd
    have hS : IsGroupSubset S := by
      refine ⟨x ^ (s + k), ⟨k, hk_lt, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
        rw [← pow_add]
        exact hmem_ge _ (by omega)
      · rintro _ ⟨i, _, rfl⟩
        have hmul_id : x ^ (s + k) * x ^ (s + i) = x ^ (s + i) := by
          rw [← pow_add, show s + k + (s + i) = s + i + q₀ * t by rw [mul_comm, ← hq₀]; omega,
            hmul_t]
        exact ⟨hmul_id, by rw [← pow_add, add_comm, pow_add]; exact hmul_id⟩
      · rintro _ ⟨i, hi, rfl⟩
        let m := (s + i + s + 1) * t - (s + i)
        have hmul_le : s + i + s + 1 ≤ (s + i + s + 1) * t := by
          have : (s + i + s + 1) * 1 ≤ (s + i + s + 1) * t := Nat.mul_le_mul_left _ ht
          simpa using this
        have hsub_add : m + (s + i) = (s + i + s + 1) * t :=
          Nat.sub_add_cancel (by omega)
        have hsum : s + i + m = (s + i + s + 1) * t := by linarith
        have hm_ge : s ≤ m := by omega
        have hbig : s + k ≤ (s + i + s + 1) * t := by nlinarith
        have hqle : q₀ ≤ s + i + s + 1 := by
          have : q₀ * t ≤ (s + i + s + 1) * t := by rw [mul_comm, ← hq₀]; exact hbig
          exact Nat.le_of_mul_le_mul_right this (by omega)
        have hq1 : (s + i + s + 1) * t = s + k + (s + i + s + 1 - q₀) * t := by
          rw [Nat.sub_mul, ← mul_comm t q₀, ← hq₀]
          have : s + k ≤ (s + i + s + 1) * t := hbig
          omega
        have hinv : x ^ (s + i) * x ^ m = x ^ (s + k) := by
          rw [← pow_add, hsum, hq1, hmul_t]
        exact ⟨x ^ m, hmem_ge m hm_ge, hinv, by rw [← pow_add, add_comm, pow_add]; exact hinv⟩
    have hsub := hnogrp S hS
    have ht1 : t = 1 := by
      by_contra hne
      have h1 : 1 < t := by omega
      have h0 : x ^ (s + 0) ∈ S := ⟨0, by omega, rfl⟩
      have h1m : x ^ (s + 1) ∈ S := ⟨1, h1, rfl⟩
      have heq := hsub h0 h1m
      have := hdist 0 1 (by omega) h1 heq
      omega
    have hstep : x ^ (s + 1) = x ^ s := by simpa [ht1] using hper 0
    have hstab : ∀ k : ℕ, s ≤ k → x ^ k = x ^ s := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hstep]
    have hmul_ge : s ≤ (s + 1) * monoidOmega M := by
      have := Nat.le_mul_of_pos_right (s + 1) (monoidOmega_pos M)
      omega
    have h1 : x ^ monoidOmega M = x ^ s := by
      rw [← pow_mul_monoidOmega x (Nat.succ_pos s), hstab _ hmul_ge]
    rw [pow_succ, h1, ← pow_succ, hstep]

/-! ### Green's preorders and relations -/

/-- Green's $\mathcal{R}$-preorder: $a \le_{\mathcal{R}} b \iff a M \subseteq b M$. -/
@[expose] def GreenRLe {M : Type*} [Monoid M] (a b : M) : Prop := ∃ x : M, a = b * x

/-- Green's $\mathcal{L}$-preorder: $a \le_{\mathcal{L}} b \iff M a \subseteq M b$. -/
@[expose] def GreenLLe {M : Type*} [Monoid M] (a b : M) : Prop := ∃ x : M, a = x * b

/-- Green's $\mathcal{J}$-preorder: $a \le_{\mathcal{J}} b \iff M a M \subseteq M b M$. -/
@[expose] def GreenJLe {M : Type*} [Monoid M] (a b : M) : Prop := ∃ x y : M, a = x * b * y

/-- Green's $\mathcal{R}$-equivalence. -/
@[expose] def GreenR {M : Type*} [Monoid M] (a b : M) : Prop := GreenRLe a b ∧ GreenRLe b a

/-- Green's $\mathcal{L}$-equivalence. -/
@[expose] def GreenL {M : Type*} [Monoid M] (a b : M) : Prop := GreenLLe a b ∧ GreenLLe b a

/-- Green's $\mathcal{H}$-equivalence: $\mathcal{H} = \mathcal{R} \cap \mathcal{L}$. -/
@[expose] def GreenH {M : Type*} [Monoid M] (a b : M) : Prop := GreenR a b ∧ GreenL a b

/-- Green's $\mathcal{J}$-equivalence. -/
@[expose] def GreenJ {M : Type*} [Monoid M] (a b : M) : Prop := GreenJLe a b ∧ GreenJLe b a

/-- Right stability in a finite monoid: $a \le_{\mathcal{R}} b \land a \mathrel{\mathcal{J}} b
\implies a \mathrel{\mathcal{R}} b$. -/
theorem greenR_of_greenRLe_of_greenJ {M : Type*} [Monoid M] [Finite M] {a b : M}
    (hR : GreenRLe a b) (hJ : GreenJ a b) : GreenR a b := by
  refine ⟨hR, ?_⟩
  obtain ⟨r, rfl⟩ := hR
  obtain ⟨x, y, hxy⟩ := hJ.2
  have hiter : ∀ k : ℕ, b = x ^ k * b * (r * y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b = x ^ k * b * (r * y) ^ k := ih
        _ = x ^ k * (x * (b * r) * y) * (r * y) ^ k := by rw [← hxy]
        _ = (x ^ k * x) * b * ((r * y) * (r * y) ^ k) := by simp only [mul_assoc]
        _ = x ^ (k + 1) * b * (r * y) ^ (k + 1) := by rw [pow_succ, pow_succ']
  let ω := monoidOmega M
  have hω : 0 < ω := monoidOmega_pos M
  have hbω := hiter ω
  have hxb : x ^ ω * b = b := by
    calc x ^ ω * b = x ^ ω * (x ^ ω * b * (r * y) ^ ω) := by nth_rw 1 [hbω]
      _ = (x ^ ω * x ^ ω) * b * (r * y) ^ ω := by simp only [mul_assoc]
      _ = x ^ ω * b * (r * y) ^ ω := by rw [pow_monoidOmega_mul_self]
      _ = b := hbω.symm
  refine ⟨y * (r * y) ^ (ω - 1), ?_⟩
  calc b = x ^ ω * b * (r * y) ^ ω := hbω
    _ = b * (r * y) ^ ω := by rw [hxb]
    _ = b * ((r * y) * (r * y) ^ (ω - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hω]
    _ = b * r * (y * (r * y) ^ (ω - 1)) := by simp only [mul_assoc]

/-- Left stability in a finite monoid: $a \le_{\mathcal{L}} b \land a \mathrel{\mathcal{J}} b
\implies a \mathrel{\mathcal{L}} b$. -/
theorem greenL_of_greenLLe_of_greenJ {M : Type*} [Monoid M] [Finite M] {a b : M}
    (hL : GreenLLe a b) (hJ : GreenJ a b) : GreenL a b := by
  refine ⟨hL, ?_⟩
  obtain ⟨l, rfl⟩ := hL
  obtain ⟨x, y, hxy⟩ := hJ.2
  have hiter : ∀ k : ℕ, b = (x * l) ^ k * b * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b = (x * l) ^ k * b * y ^ k := ih
        _ = (x * l) ^ k * (x * (l * b) * y) * y ^ k := by rw [← hxy]
        _ = ((x * l) ^ k * (x * l)) * b * (y * y ^ k) := by simp only [mul_assoc]
        _ = (x * l) ^ (k + 1) * b * y ^ (k + 1) := by rw [pow_succ, pow_succ']
  let ω := monoidOmega M
  have hω : 0 < ω := monoidOmega_pos M
  have hbω := hiter ω
  have hby : b * y ^ ω = b := by
    calc b * y ^ ω = ((x * l) ^ ω * b * y ^ ω) * y ^ ω := by nth_rw 1 [hbω]
      _ = (x * l) ^ ω * b * (y ^ ω * y ^ ω) := by simp only [mul_assoc]
      _ = (x * l) ^ ω * b * y ^ ω := by rw [pow_monoidOmega_mul_self]
      _ = b := hbω.symm
  refine ⟨(x * l) ^ (ω - 1) * x, ?_⟩
  calc b = (x * l) ^ ω * b * y ^ ω := hbω
    _ = (x * l) ^ ω * (b * y ^ ω) := by rw [mul_assoc]
    _ = (x * l) ^ ω * b := by rw [hby]
    _ = ((x * l) ^ (ω - 1) * (x * l)) * b := by rw [← pow_succ, Nat.sub_add_cancel hω]
    _ = (x * l) ^ (ω - 1) * x * (l * b) := by simp only [mul_assoc]

/-- Aperiodic monoids are $\mathcal{H}$-trivial: `GreenH a b → a = b`. -/
theorem eq_of_greenH_of_isAperiodic {M : Type*} [Monoid M]
    (hAp : IsAperiodicMonoid M) {a b : M} (hH : GreenH a b) : a = b := by
  obtain ⟨⟨⟨x, hax⟩, ⟨y, hby⟩⟩, ⟨⟨u, hau⟩, _⟩⟩ := hH
  have hux : ∀ k : ℕ, u ^ k * b = b * x ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc u ^ (k + 1) * b = u * (u ^ k * b) := by rw [pow_succ', mul_assoc]
        _ = u * (b * x ^ k) := by rw [ih]
        _ = (u * b) * x ^ k := by rw [mul_assoc]
        _ = (b * x) * x ^ k := by rw [← hau, hax]
        _ = b * x ^ (k + 1) := by rw [pow_succ', mul_assoc]
  have hcancel : ∀ k : ℕ, b * x ^ (k + 1) * y = b * x ^ k := by
    intro k
    calc b * x ^ (k + 1) * y = b * (x ^ k * x) * y := by rw [pow_succ]
      _ = (b * x ^ k) * (x * y) := by simp only [mul_assoc]
      _ = (u ^ k * b) * (x * y) := by rw [← hux k]
      _ = u ^ k * ((b * x) * y) := by simp only [mul_assoc]
      _ = u ^ k * (a * y) := by rw [← hax]
      _ = u ^ k * b := by rw [← hby]
      _ = b * x ^ k := hux k
  have hcancel_iter : ∀ j k : ℕ, b * x ^ (k + j) * y ^ j = b * x ^ k := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      calc b * x ^ (k + (j + 1)) * y ^ (j + 1)
          = (b * x ^ ((k + j) + 1) * y) * y ^ j := by rw [pow_succ', ← mul_assoc]; congr 2
        _ = b * x ^ (k + j) * y ^ j := by rw [hcancel (k + j)]
        _ = b * x ^ k := ih k
  obtain ⟨n, hn⟩ := hAp
  have h1 : b * x ^ (n + 1) = b * x ^ n := by rw [hn x]
  have h2 := congrArg (· * y ^ n) h1
  rw [show n + 1 = 1 + n by omega, hcancel_iter n 1] at h2
  have h3 : b * x ^ n * y ^ n = b := by simpa using hcancel_iter n 0
  rw [h3, pow_one, ← hax] at h2
  exact h2

/-! ### Semigroup word evaluation -/

/-- Evaluate a word over `α` in a semigroup `S` via `f : α → S` (`none` on `[]`). -/
def evalOpt {α S : Type*} [Semigroup S] (f : α → S) : List α → Option S
  | [] => none
  | a :: w =>
    match evalOpt f w with
    | none => some (f a)
    | some s => some (f a * s)

@[simp]
theorem evalOpt_nil {α S : Type*} [Semigroup S] (f : α → S) : evalOpt f [] = none := by rfl

theorem evalOpt_cons {α S : Type*} [Semigroup S] (f : α → S) (a : α) (w : List α) :
    evalOpt f (a :: w) =
      match evalOpt f w with
      | none => some (f a)
      | some s => some (f a * s) := by rfl

theorem evalOpt_map {α β S : Type*} [Semigroup S] (g : α → β) (f : β → S) (w : List α) :
    evalOpt f (w.map g) = evalOpt (fun a => f (g a)) w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, evalOpt_cons, ih]

@[simp]
theorem evalOpt_singleton {α S : Type*} [Semigroup S] (f : α → S) (a : α) :
    evalOpt f [a] = some (f a) := by rfl

theorem evalOpt_eq_none_iff {α S : Type*} [Semigroup S] (f : α → S) {w : List α} :
    evalOpt f w = none ↔ w = [] := by
  cases w with
  | nil => simp [evalOpt]
  | cons a t =>
    simp only [evalOpt, List.cons_ne_nil, iff_false]
    cases evalOpt f t <;> simp

theorem evalOpt_append {α S : Type*} [Semigroup S] (f : α → S) (u v : List α) :
    evalOpt f (u ++ v) =
      match evalOpt f u, evalOpt f v with
      | none, y => y
      | x, none => x
      | some x, some y => some (x * y) := by
  induction u with
  | nil => simp [evalOpt]
  | cons a u ih =>
    simp only [List.cons_append, evalOpt, ih]
    cases hu : evalOpt f u with
    | none =>
      cases hv : evalOpt f v with
      | none => rfl
      | some y => rfl
    | some x =>
      cases hv : evalOpt f v with
      | none => rfl
      | some y => simp [mul_assoc]

theorem evalOpt_replicate {α S : Type*} [Semigroup S] (f : α → S) (a : α) (n : ℕ) :
    evalOpt f (List.replicate (n + 1) a) = some (spow (f a) n) := by
  induction n with
  | zero => simp [spow]
  | succ n ih =>
    rw [List.replicate_succ, evalOpt, ih]
    dsimp only
    rw [spow_succ, spow_mul_comm]

theorem evalOpt_of_monoidHom {α M : Type*} [Monoid M] (h : FreeMonoid α →* M) (w : List α) :
    h (FreeMonoid.ofList w) = (evalOpt (fun a => h (FreeMonoid.of a)) w).getD 1 := by
  induction w with
  | nil => simp [evalOpt]
  | cons a t ih =>
    rw [show FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t from rfl,
      map_mul, ih, evalOpt]
    cases evalOpt (fun a => h (FreeMonoid.of a)) t <;> simp

end CslibFrontier.Computability.Languages
