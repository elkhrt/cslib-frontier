module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Algebraic Core of the Pietrzak Halving Verifiable Delay Function

Formalizes the algebraic halving relation underlying the Pietrzak verifiable delay function (VDF)
protocol over commutative monoids and finite prime-order commutative groups:

* `repeatedSquare x T` computes `x^(2^T)` by `T` sequential squarings.
* `pietrzakFold x y u r = (x^r · u, u^r · y)` folds a `2k`-squaring claim into a `k`-squaring
  claim with challenge `r`.
* Single-round and multi-round completeness hold over any `CommMonoid G` (including RSA rings
  `ZMod N`).
* Single-round soundness holds over any finite `CommGroup G` of prime order `q`: whenever
  `y ≠ x^(2^(2*k))`, for any claimed midpoint `u : G` at most one challenge `r : ZMod q`
  satisfies the folded equation `(x^r · u)^(2^k) = u^r · y`.

## Main definitions

* `CslibFrontier.Crypto.Protocols.VDF.repeatedSquare`: iterated squaring `x ↦ x^(2^T)`.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakFold`: single halving step `(x^r · u, u^r · y)`.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakVerify`: `m`-round verifier for `T = 2^m`.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakProve`: honest midpoint prover for `T = 2^m`.

## Main results

* `CslibFrontier.Crypto.Protocols.VDF.repeatedSquare_eq_pow`: `repeatedSquare x T = x ^ (2 ^ T)`.
* `CslibFrontier.Crypto.Protocols.VDF.repeatedSquare_add`: composition law for sequential
  squarings.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakFold_complete`: single-round completeness over any
  commutative monoid.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakFold_bad_challenges_subsingleton`: prime-order
  group uniqueness of bad challenges for any false squaring claim.
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakFold_card_bad_challenges_le_one`: finite-set
  cardinality form (`≤ 1` bad challenge in `ZMod q`).
* `CslibFrontier.Crypto.Protocols.VDF.pietrzakVerify_prove`: multi-round completeness for
  `T = 2^m` sequential squarings over any commutative monoid.
-/

public section

namespace CslibFrontier.Crypto.Protocols.VDF

/-- Repeated squaring `x ↦ x^(2^T)` computed via `T` sequential squarings in any monoid `G`. -/
@[expose]
def repeatedSquare {G : Type*} [Monoid G] (x : G) : ℕ → G
  | 0 => x
  | T + 1 =>
    let y := repeatedSquare x T
    y * y

/-- `repeatedSquare x T = x ^ (2 ^ T)` in any monoid `G`. -/
@[simp]
theorem repeatedSquare_eq_pow {G : Type*} [Monoid G] (x : G) (T : ℕ) :
    repeatedSquare x T = x ^ (2 ^ T) := by
  induction T with
  | zero => simp [repeatedSquare]
  | succ k ih =>
    simp only [repeatedSquare, ih, ← pow_add, pow_succ, mul_two]

/-- Composition law: `a + b` sequential squarings equal `a` squarings followed by `b` squarings. -/
theorem repeatedSquare_add {G : Type*} [Monoid G] (x : G) (a b : ℕ) :
    repeatedSquare x (a + b) = repeatedSquare (repeatedSquare x a) b := by
  simp only [repeatedSquare_eq_pow, ← pow_mul, ← pow_add]

/-- Single Pietrzak halving fold `(x, y, u, r) ↦ (x^r · u, u^r · y)`. -/
@[expose]
def pietrzakFold {G : Type*} [Monoid G] (x y u : G) (r : ℕ) : G × G :=
  (x ^ r * u, u ^ r * y)

/-- Completeness of one Pietrzak halving step in any commutative monoid `G`: if
`u = x^(2^k)` and `y = u^(2^k)`, then the folded pair `(x', y')` satisfies `y' = (x')^(2^k)` for
every challenge `r : ℕ`, and `y = x^(2^(2*k))`. -/
theorem pietrzakFold_complete {G : Type*} [CommMonoid G] {x y u : G} {k : ℕ}
    (hu : u = repeatedSquare x k) (hy : y = repeatedSquare u k) (r : ℕ) :
    (pietrzakFold x y u r).2 = repeatedSquare (pietrzakFold x y u r).1 k ∧
      y = repeatedSquare x (k + k) := by
  refine ⟨?_, ?_⟩
  · simp only [pietrzakFold, repeatedSquare_eq_pow] at hu hy ⊢
    rw [mul_pow, ← pow_mul, mul_comm r (2 ^ k), pow_mul, ← hu, ← hy]
  · rw [repeatedSquare_add, ← hu, hy]

/-- Prime-order group soundness of one Pietrzak halving step: in a finite commutative group `G`
of prime order `q`, if `y ≠ x^(2^(2*k))`, then for any claimed midpoint `u : G` at most one
challenge `r : ZMod q` makes the folded claim `(x^r · u)^(2^k) = u^r · y` hold. -/
theorem pietrzakFold_bad_challenges_subsingleton {G : Type*} [CommGroup G] [Fintype G]
    {q : ℕ} [Fact (Nat.Prime q)] (hcard : Fintype.card G = q)
    {x y u : G} {k : ℕ} (hne : y ≠ repeatedSquare x (k + k)) :
    {r : ZMod q | (pietrzakFold x y u r.val).2 =
      repeatedSquare (pietrzakFold x y u r.val).1 k}.Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  simp only [Set.mem_ofPred_eq, pietrzakFold, repeatedSquare_eq_pow] at hr₁ hr₂
  let d : G := x ^ (2 ^ k) * u⁻¹
  have hd_eq : ∀ r : ℕ, u ^ r * y = (x ^ r * u) ^ (2 ^ k) → d ^ r = y * (u ^ (2 ^ k))⁻¹ := by
    intro r hr
    have hr' : u ^ r * y = (x ^ (2 ^ k)) ^ r * u ^ (2 ^ k) := by
      rw [hr, mul_pow, ← pow_mul, mul_comm r (2 ^ k), pow_mul]
    calc
      d ^ r = (x ^ (2 ^ k)) ^ r * (u ^ r)⁻¹ := by
        simp only [d, mul_pow, inv_pow]
      _ = (u ^ r * y * (u ^ (2 ^ k))⁻¹) * (u ^ r)⁻¹ := by
        rw [hr', mul_inv_cancel_right]
      _ = y * (u ^ (2 ^ k))⁻¹ := by
        rw [mul_comm (u ^ r) y, mul_assoc y (u ^ r), mul_assoc y, mul_comm (u ^ r),
          mul_inv_cancel_right]
  have hd1 : d ^ r₁.val = y * (u ^ (2 ^ k))⁻¹ := hd_eq r₁.val hr₁
  have hd2 : d ^ r₂.val = y * (u ^ (2 ^ k))⁻¹ := hd_eq r₂.val hr₂
  have hd_ne_one : d ≠ 1 := by
    intro h1
    have hu : u = x ^ (2 ^ k) := by
      have := mul_eq_one_iff_eq_inv.mp h1
      simpa using this.symm
    have hy1 : y * (u ^ (2 ^ k))⁻¹ = 1 := by
      rw [← hd1, h1, one_pow]
    have hy : y = u ^ (2 ^ k) := mul_inv_eq_one.mp hy1
    apply hne
    rw [hy, hu, repeatedSquare_eq_pow, ← pow_mul, ← pow_add]
  have hord : orderOf d = q := by
    have hdvd : orderOf d ∣ q := hcard ▸ orderOf_dvd_card
    rcases (Fact.out : Nat.Prime q).eq_one_or_self_of_dvd (orderOf d) hdvd with h1 | hq
    · exact absurd (orderOf_eq_one_iff.mp h1) hd_ne_one
    · exact hq
  have hpow : d ^ r₁.val = d ^ r₂.val := hd1.trans hd2.symm
  have hmod : r₁.val ≡ r₂.val [MOD q] := by
    have hmod' : r₁.val ≡ r₂.val [MOD orderOf d] := (pow_eq_pow_iff_modEq (x := d)).mp hpow
    rwa [hord] at hmod'
  have hcast : (r₁.val : ZMod q) = (r₂.val : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa only [ZMod.natCast_zmod_val] using hcast

/-- Cardinality bound corresponding to `pietrzakFold_bad_challenges_subsingleton`: at most one
challenge in `ZMod q` accepts an invalid VDF claim. -/
theorem pietrzakFold_card_bad_challenges_le_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} [Fact (Nat.Prime q)] (hcard : Fintype.card G = q)
    {x y u : G} {k : ℕ} (hne : y ≠ repeatedSquare x (k + k)) :
    (Finset.univ.filter fun r : ZMod q =>
      (pietrzakFold x y u r.val).2 = repeatedSquare (pietrzakFold x y u r.val).1 k).card ≤ 1 := by
  have hsub := pietrzakFold_bad_challenges_subsingleton (u := u) hcard hne
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  exact hsub (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2

/-- Multi-round Pietrzak verifier for `T = 2 ^ m` sequential squarings: folds `(x, y)` through `m`
claimed midpoints `us` and challenges `rs`, then checks one base squaring `y = x * x`. -/
def pietrzakVerify {G : Type*} [Monoid G] [DecidableEq G] :
    (m : ℕ) → G → G → List G → List ℕ → Bool
  | 0, x, y, [], [] => decide (y = x * x)
  | m + 1, x, y, u :: us, r :: rs =>
    let folded := pietrzakFold x y u r
    pietrzakVerify m folded.1 folded.2 us rs
  | _, _, _, _, _ => false

/-- Honest midpoint proof generator for `pietrzakVerify` on `T = 2 ^ m` squarings given
challenges `rs` of length `m`. -/
def pietrzakProve {G : Type*} [Monoid G] : (m : ℕ) → G → List ℕ → List G
  | 0, _, _ => []
  | m + 1, x, r :: rs =>
    let u := repeatedSquare x (2 ^ m)
    let x' := x ^ r * u
    u :: pietrzakProve m x' rs
  | _ + 1, _, [] => []

/-- Multi-round completeness of Pietrzak's `O(log T)` VDF protocol in any commutative monoid `G`:
honest proofs for `y = x ^ (2 ^ (2 ^ m))` always pass `pietrzakVerify`. -/
theorem pietrzakVerify_prove {G : Type*} [CommMonoid G] [DecidableEq G]
    (m : ℕ) (x : G) (rs : List ℕ) (hrs : rs.length = m) :
    pietrzakVerify m x (repeatedSquare x (2 ^ m)) (pietrzakProve m x rs) rs = true := by
  induction m generalizing x rs with
  | zero =>
    cases rs with
    | nil =>
      simp [pietrzakVerify, pietrzakProve, sq]
    | cons _ _ => simp at hrs
  | succ k ih =>
    cases rs with
    | nil => simp at hrs
    | cons r rs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hrs
      simp only [pietrzakProve, pietrzakVerify]
      have hmid : repeatedSquare x (2 ^ (k + 1)) =
          repeatedSquare (repeatedSquare x (2 ^ k)) (2 ^ k) := by
        rw [← repeatedSquare_add, pow_succ, mul_two]
      have hfold := pietrzakFold_complete (x := x) (y := repeatedSquare x (2 ^ (k + 1)))
        (u := repeatedSquare x (2 ^ k)) (k := 2 ^ k) rfl hmid r
      have hx' : (pietrzakFold x (repeatedSquare x (2 ^ (k + 1)))
          (repeatedSquare x (2 ^ k)) r).1 = x ^ r * repeatedSquare x (2 ^ k) := rfl
      rw [hfold.1, hx']
      exact ih (x ^ r * repeatedSquare x (2 ^ k)) rs' hrs

end CslibFrontier.Crypto.Protocols.VDF
