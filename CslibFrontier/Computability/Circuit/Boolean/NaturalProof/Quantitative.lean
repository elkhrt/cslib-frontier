module

public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Crypto.Computational.GGM.Circuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Natural Proofs Barrier Against Subexponentially Hard PRGs

This module formalizes the quantitative Razborov–Rudich natural proofs barrier against
subexponentially hard pseudorandom generators: if a `2 ^ (k ^ ε)`-hard pseudorandom generator
exists in `SIZE(k ^ c)` (`c ≥ 1`, `ε > 0`), then no `P/poly`-constructible natural property of
density `1 / 2 ^ (n ^ d)` (`d ≥ 1`) is quasi-useful (and in particular useful) against
`SIZE((n + 1) ^ e)` whenever `e > 1 + c * d / ε`.

## Main definitions

* `CslibFrontier.Circuits.Boolean.IsHardPRG`: a `2 ^ (k ^ ε)`-hard pseudorandom generator in
  `SIZE(k ^ c)`.
* `CslibFrontier.Circuits.Boolean.IsNaturalWithDensity`: constructible Boolean properties meeting a
  quantitative density bound.
* `CslibFrontier.Circuits.Boolean.IsQuasiUsefulAgainst`,
  `CslibFrontier.Circuits.Boolean.IsUsefulAgainst`: quasi-usefulness and usefulness of a Boolean
  property against a language class.

## Main results

* `CslibFrontier.Circuits.Boolean.razborov_rudich_quantitative`: quantitative Razborov–Rudich
  barrier ruling out quasi-useful `P/poly`-natural properties.
* `CslibFrontier.Circuits.Boolean.razborov_rudich_quantitative_useful`: corollary for useful
  `P/poly`-natural properties.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter Finset
open scoped BigOperators NNReal

/-- A `2 ^ (k ^ ε)`-hard pseudorandom generator in `SIZE(k ^ c)`. -/
@[expose] def IsHardPRG
    (G : ∀ k, Cslib.Crypto.PRG.Generator (BitString k) (BitString (2 * k)))
    (ε : ℝ) (c : ℕ) : Prop :=
  (∀ᶠ k in atTop, complexity interpretation ⇑(G k) ≤ k ^ c) ∧
  (∀ᶠ k in atTop,
    (G k).Secure (Cslib.Crypto.PRG.IsCircuitTest (2 ^ ⌊(k : ℝ) ^ ε⌋₊))
      (((2 : ℝ≥0) ^ ⌊(k : ℝ) ^ ε⌋₊)⁻¹))

/-- A `Υ`-natural Boolean property with density `δ`: the property has density at least `δ n` on
all sufficiently large input sizes and its truth-table language lies in `Υ`. -/
@[expose] def IsNaturalWithDensity (Υ : Set (Language Bool)) (δ : ℕ → ℝ)
    (D : ∀ n, Set (BooleanFunction n)) : Prop :=
  (∃ n' : ℕ, ∀ n > n', (2 ^ 2 ^ n : ℝ) * δ n ≤ ((D n).ncard : ℝ)) ∧
  truthTableLanguage D ∈ Υ

/-- Usefulness against a complexity class `Λ`: no language in `Λ` has infinitely many slices in
`D`. -/
@[expose] def IsUsefulAgainst (Λ : Set (Language Bool))
    (D : ∀ n, Set (BooleanFunction n)) : Prop :=
  ∀ f : ∀ n, BooleanFunction n, (∀ n', ∃ n ≥ n', f n ∈ D n) → Language.ofSlices f ∉ Λ

/-- Quasi-usefulness against a complexity class `Λ`: no language in `Λ` has all sufficiently large
slices in `D`. -/
@[expose] def IsQuasiUsefulAgainst (Λ : Set (Language Bool))
    (D : ∀ n, Set (BooleanFunction n)) : Prop :=
  ∀ f : ∀ n, BooleanFunction n, (∃ n' : ℕ, ∀ n ≥ n', f n ∈ D n) → Language.ofSlices f ∉ Λ

private theorem frequently_forall_lt_complexity_of_quasiUseful {e : ℕ}
    {D : ∀ n, Set (BooleanFunction n)}
    (hD : IsQuasiUsefulAgainst (SIZE fun n => (n + 1) ^ e) D) :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ f ∈ D n, (n + 1) ^ e < complexity interpretation (single f) := by
  classical
  intro n₀
  by_contra hall
  push Not at hall
  let g (n : ℕ) : BooleanFunction n :=
    if h : ∃ f ∈ D n, complexity interpretation (single f) ≤ (n + 1) ^ e then h.choose
    else fun _ => false
  have hg_mem : Language.ofSlices g ∈ SIZE fun n => (n + 1) ^ e := by
    intro n
    rw [Language.slice_ofSlices]
    dsimp only [g]
    split_ifs with h
    · exact h.choose_spec.2
    · exact (Synthesis.const false).complexity_le.trans (pow_pos (Nat.succ_pos n) e)
  have hg_in : ∀ n ≥ n₀, g n ∈ D n := by
    intro n hn
    obtain ⟨f, hfD, hfc⟩ := hall n hn
    have h : ∃ f ∈ D n, complexity interpretation (single f) ≤ (n + 1) ^ e := ⟨f, hfD, hfc⟩
    simpa only [g, dite_eq_left h] using h.choose_spec.1
  exact hD g ⟨n₀, hg_in⟩ hg_mem

/-- Quantitative Razborov–Rudich natural proofs barrier: a `2 ^ (k ^ ε)`-hard PRG in `SIZE(k ^ c)`
(`c ≥ 1`, `ε > 0`) rules out any `P/poly`-natural property of density `1 / 2 ^ (n ^ d)` (`d ≥ 1`)
that is quasi-useful against `SIZE((n + 1) ^ e)` whenever `e > 1 + c * d / ε`. -/
theorem razborov_rudich_quantitative
    {G : ∀ k, Cslib.Crypto.PRG.Generator (BitString k) (BitString (2 * k))}
    {ε : ℝ} {c d e : ℕ} (hε : 0 < ε) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : (1 : ℝ) + (c : ℝ) * (d : ℝ) / ε < (e : ℝ))
    (hG : IsHardPRG G ε c)
    {D : ∀ n, Set (BooleanFunction n)}
    (hnat : IsNaturalWithDensity PPoly (fun n => 1 / (2 : ℝ) ^ (n ^ d)) D) :
    ¬ IsQuasiUsefulAgainst (SIZE fun n => (n + 1) ^ e) D := by
  intro hqu
  obtain ⟨⟨n_large, hlarge⟩, hPPoly⟩ := hnat
  obtain ⟨b, hb⟩ := exists_complexity_truthTableTest_le hPPoly
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hde_lt : (d : ℝ) / ε < ((e : ℝ) - 1) / (c : ℝ) := by
    rw [lt_div_iff₀ hc_pos]
    have hmul : (c : ℝ) * (d : ℝ) / ε < (e : ℝ) - 1 := by linarith
    calc (d : ℝ) / ε * (c : ℝ) = (c : ℝ) * (d : ℝ) / ε := by ring
      _ < (e : ℝ) - 1 := hmul
  set α : ℝ := ((d : ℝ) / ε + ((e : ℝ) - 1) / (c : ℝ)) / 2
  have hα_gt : (d : ℝ) / ε < α := by dsimp [α]; linarith
  have hα_lt : α < ((e : ℝ) - 1) / (c : ℝ) := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_trans (div_pos hd_pos hε) hα_gt
  have hαε_gt : (d : ℝ) < α * ε := by have := (div_lt_iff₀ hε).mp hα_gt; linarith
  have hcα_lt : 1 + (c : ℝ) * α < (e : ℝ) := by have := (lt_div_iff₀ hc_pos).mp hα_lt; linarith
  let k : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ α⌉₊ + 1
  have hk_tendsto : Tendsto k atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop_atTop] at h1 ⊢
    intro M; obtain ⟨N, hN⟩ := h1 M
    exact ⟨N, fun n hn => by
      have : (M : ℝ) ≤ (n : ℝ) ^ α := hN n hn
      dsimp only [k]
      have hM : M ≤ ⌈(n : ℝ) ^ α⌉₊ := by
        exact_mod_cast (show (M : ℝ) ≤ (⌈(n : ℝ) ^ α⌉₊ : ℝ) from this.trans (Nat.le_ceil _))
      omega⟩
  have hG_size := hk_tendsto.eventually hG.1
  have hG_sec := hk_tendsto.eventually hG.2
  have h_nα_ge2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  have h_member_small : ∀ᶠ n : ℕ in atTop, n * ((k n) ^ c + 4 * k n) + 2 ≤ (n + 1) ^ e := by
    have hdiff_pos : (0 : ℝ) < (e : ℝ) - (1 + (c : ℝ) * α) := by linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        ((2 : ℝ) ^ c + 10) * (n : ℝ) ^ (1 + (c : ℝ) * α) ≤ (n : ℝ) ^ (e : ℝ) := by
      have ht := ((tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((2 : ℝ) ^ c + 10))
      filter_upwards [ht, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc ((2 : ℝ) ^ c + 10) * (n : ℝ) ^ (1 + (c : ℝ) * α)
          ≤ (n : ℝ) ^ ((e : ℝ) - (1 + (c : ℝ) * α)) * (n : ℝ) ^ (1 + (c : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (n : ℝ) ^ (e : ℝ) := by rw [← Real.rpow_add hn_pos, sub_add_cancel]
    filter_upwards [h_nα_ge2, hev, eventually_ge_atTop 1] with n hge2 hbd hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hkn_le : (k n : ℝ) ≤ 2 * (n : ℝ) ^ α := by
      have hceil : (⌈(n : ℝ) ^ α⌉₊ : ℝ) ≤ (n : ℝ) ^ α + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [k]; push_cast; linarith
    have h1_le_nα : (1 : ℝ) ≤ (n : ℝ) ^ α := by linarith
    have hnα_le_c : (n : ℝ) ^ α ≤ ((n : ℝ) ^ α) ^ c := le_self_pow₀ h1_le_nα (by omega)
    have hcast : ((n * ((k n) ^ c + 4 * k n) + 2 : ℕ) : ℝ) ≤ ((n + 1) ^ e : ℕ) := by
      push_cast
      have hk_pow : (k n : ℝ) ^ c ≤ (2 * (n : ℝ) ^ α) ^ c :=
        pow_le_pow_left₀ (by positivity) hkn_le c
      have hstep : (n : ℝ) * ((k n : ℝ) ^ c + 4 * (k n : ℝ)) + 2 ≤
          ((2 : ℝ) ^ c + 10) * (n : ℝ) ^ (1 + (c : ℝ) * α) := by
        have hpow_eq : (n : ℝ) * ((n : ℝ) ^ α) ^ c = (n : ℝ) ^ (1 + (c : ℝ) * α) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm (c : ℝ) α,
            Real.rpow_mul hn_pos.le, Real.rpow_natCast]
        have h1_le : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ α) ^ c := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have : (1 : ℝ) ≤ ((n : ℝ) ^ α) ^ c := one_le_pow₀ h1_le_nα
          nlinarith
        rw [mul_pow] at hk_pow; rw [← hpow_eq]; nlinarith
      have hne : (n : ℝ) ^ (e : ℝ) = (n : ℝ) ^ e := Real.rpow_natCast n e
      have hne_le : (n : ℝ) ^ e ≤ ((n : ℝ) + 1) ^ e :=
        pow_le_pow_left₀ (by positivity) (by linarith) e
      linarith
    exact_mod_cast hcast
  have h_m_large : ∀ᶠ n : ℕ in atTop,
      (b + 2) * n + 1 ≤ ⌊(k n : ℝ) ^ ε⌋₊ ∧ n + n ^ d + 1 ≤ ⌊(k n : ℝ) ^ ε⌋₊ := by
    have hdiff_pos : (0 : ℝ) < α * ε - (d : ℝ) := by linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        ((b + 5 : ℕ) : ℝ) * (n : ℝ) ^ (d : ℝ) ≤ (n : ℝ) ^ (α * ε) := by
      have ht := ((tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((b + 5 : ℕ) : ℝ))
      filter_upwards [ht, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc ((b + 5 : ℕ) : ℝ) * (n : ℝ) ^ (d : ℝ)
          ≤ (n : ℝ) ^ (α * ε - (d : ℝ)) * (n : ℝ) ^ (d : ℝ) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (n : ℝ) ^ (α * ε) := by rw [← Real.rpow_add hn_pos, sub_add_cancel]
    filter_upwards [hev, eventually_ge_atTop 1] with n hbd hn1
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hkn_ge : (n : ℝ) ^ α ≤ (k n : ℝ) := by
      dsimp only [k]; push_cast; linarith [Nat.le_ceil ((n : ℝ) ^ α)]
    have hke_ge : (n : ℝ) ^ (α * ε) ≤ (k n : ℝ) ^ ε := by
      rw [Real.rpow_mul (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity) hkn_ge hε.le
    have hnd_eq : (n : ℝ) ^ (d : ℝ) = (n : ℝ) ^ d := Real.rpow_natCast n d
    have hn_le_nd : (n : ℝ) ≤ (n : ℝ) ^ d := le_self_pow₀ hn_ge1 (by omega)
    have h1_le_nd : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn_ge1
    constructor <;> (refine Nat.le_floor ?_; push_cast at hbd ⊢; rw [hnd_eq] at hbd; nlinarith)
  have hpoly_lt_exp : ∀ᶠ n : ℕ in atTop, (n + 1) ^ e < 2 ^ n := by
    have ht : Tendsto (fun m : ℕ => ((m : ℝ) ^ e) / (2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt e one_lt_two
    have hev := (ht.comp (tendsto_add_atTop_nat 1)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev] with n hn
    have hlt : ((n + 1 : ℕ) : ℝ) ^ e < (1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1) :=
      (div_lt_iff₀ (by positivity)).mp hn
    have hcast : (((n + 1) ^ e : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast at hlt ⊢; rw [pow_succ'] at hlt; linarith
    exact_mod_cast hcast
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      n_large < n ∧ 1 ≤ n ∧
      complexity interpretation ⇑(G (k n)) ≤ (k n) ^ c ∧
      (G (k n)).Secure (Cslib.Crypto.PRG.IsCircuitTest (2 ^ ⌊(k n : ℝ) ^ ε⌋₊))
        (((2 : ℝ≥0) ^ ⌊(k n : ℝ) ^ ε⌋₊)⁻¹) ∧
      n * ((k n) ^ c + 4 * k n) + 2 ≤ (n + 1) ^ e ∧
      ((b + 2) * n + 1 ≤ ⌊(k n : ℝ) ^ ε⌋₊ ∧ n + n ^ d + 1 ≤ ⌊(k n : ℝ) ^ ε⌋₊) ∧
      (n + 1) ^ e < 2 ^ n := by
    filter_upwards [eventually_gt_atTop n_large, eventually_ge_atTop 1, hG_size, hG_sec,
      h_member_small, h_m_large, hpoly_lt_exp] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall_ev
  obtain ⟨n, hnN₀, huseful_n⟩ := frequently_forall_lt_complexity_of_quasiUseful hqu N₀
  obtain ⟨hnl, hn1, hGs, hGsec, hmem_le, ⟨hm1, hm2⟩, hpoly_lt⟩ := hN₀ n hnN₀
  have : NeZero (k n) := ⟨Nat.succ_ne_zero _⟩
  have hF_size (seed : BitString (k n)) :
      complexity interpretation (single (Crypto.GGM.booleanFamily (G (k n)) n seed)) ≤
        (n + 1) ^ e := by
    refine (Crypto.GGM.complexity_booleanFamily_le (G (k n)) n seed).trans ?_
    calc n * (complexity interpretation ⇑(G (k n)) + 4 * k n) + 2
        ≤ n * ((k n) ^ c + 4 * k n) + 2 := by gcongr
      _ ≤ (n + 1) ^ e := hmem_le
  have hred_le : 2 ^ (b * n) + 2 ^ n * (n * complexity interpretation ⇑(G (k n)) + 1) ≤
      2 ^ ⌊(k n : ℝ) ^ ε⌋₊ := by
    have hinner : n * complexity interpretation ⇑(G (k n)) + 1 ≤ 2 ^ n := by
      have h1 : n * complexity interpretation ⇑(G (k n)) + 1 ≤ n * ((k n) ^ c + 4 * k n) + 2 := by
        have := Nat.mul_le_mul_left n (hGs.trans (Nat.le_add_right _ (4 * k n))); omega
      omega
    have hterm1 : 2 ^ (b * n) ≤ 2 ^ ((b + 2) * n) :=
      Nat.pow_le_pow_right two_pos (by nlinarith)
    have hterm2 : 2 ^ n * (n * complexity interpretation ⇑(G (k n)) + 1) ≤ 2 ^ ((b + 2) * n) := by
      calc 2 ^ n * (n * complexity interpretation ⇑(G (k n)) + 1)
          ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hinner
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ ((b + 2) * n) := Nat.pow_le_pow_right two_pos (by nlinarith)
    calc 2 ^ (b * n) + 2 ^ n * (n * complexity interpretation ⇑(G (k n)) + 1)
        ≤ 2 ^ ((b + 2) * n) + 2 ^ ((b + 2) * n) := Nat.add_le_add hterm1 hterm2
      _ = 2 ^ ((b + 2) * n + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ ⌊(k n : ℝ) ^ ε⌋₊ := Nat.pow_le_pow_right two_pos hm1
  have hsec_tt := Crypto.GGM.secure_truthTableGenerator_booleanFamily (n := n)
    (G := G (k n)) (t := 2 ^ (b * n))
    (fun A ⟨test, htest, hA⟩ => hGsec A ⟨test, htest.trans hred_le, hA⟩)
  have hdens : ((((2 : ℝ≥0) ^ n - 1) * ((2 : ℝ≥0) ^ ⌊(k n : ℝ) ^ ε⌋₊)⁻¹ : ℝ≥0) : ℝ) <
      ((D n).ncard : ℝ) / (2 : ℝ) ^ (2 ^ n) := by
    have hlarg := hlarge n hnl
    have hdens_ge : 1 / (2 : ℝ) ^ (n ^ d) ≤ ((D n).ncard : ℝ) / (2 : ℝ) ^ (2 ^ n) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hpow_lt : (2 : ℝ) ^ n * (2 : ℝ) ^ (n ^ d) < (2 : ℝ) ^ ⌊(k n : ℝ) ^ ε⌋₊ := by
      rw [← pow_add]; exact pow_lt_pow_right₀ one_lt_two (by omega)
    have hlt : ((((2 : ℝ≥0) ^ n - 1) * ((2 : ℝ≥0) ^ ⌊(k n : ℝ) ^ ε⌋₊)⁻¹ : ℝ≥0) : ℝ) <
        1 / (2 : ℝ) ^ (n ^ d) := by
      rw [NNReal.coe_mul, NNReal.coe_sub (one_le_pow₀ one_le_two), NNReal.coe_inv,
        NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, one_div]
      calc ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ ⌊(k n : ℝ) ^ ε⌋₊)⁻¹
          < (2 : ℝ) ^ n * ((2 : ℝ) ^ ⌊(k n : ℝ) ^ ε⌋₊)⁻¹ := by gcongr; linarith
        _ < (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n ^ d))⁻¹ := by gcongr
        _ = ((2 : ℝ) ^ (n ^ d))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact lt_of_lt_of_le hlt hdens_ge
  exact not_secure_truthTableGenerator (hb n hn1) huseful_n hF_size hdens hsec_tt

/-- Corollary: `razborov_rudich_quantitative` rules out useful `P/poly`-natural properties against
`SIZE((n + 1) ^ e)`. -/
theorem razborov_rudich_quantitative_useful
    {G : ∀ k, Cslib.Crypto.PRG.Generator (BitString k) (BitString (2 * k))}
    {ε : ℝ} {c d e : ℕ} (hε : 0 < ε) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : (1 : ℝ) + (c : ℝ) * (d : ℝ) / ε < (e : ℝ))
    (hG : IsHardPRG G ε c)
    {D : ∀ n, Set (BooleanFunction n)}
    (hnat : IsNaturalWithDensity PPoly (fun n => 1 / (2 : ℝ) ^ (n ^ d)) D) :
    ¬ IsUsefulAgainst (SIZE fun n => (n + 1) ^ e) D :=
  fun hu => razborov_rudich_quantitative hε hc hd he hG hnat
    fun f ⟨n', hn'⟩ => hu f fun m => ⟨max m n', le_max_left _ _, hn' _ (le_max_right _ _)⟩

end CslibFrontier.Circuits.Boolean
