module

public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Automatability of Cook–Reckhow Proof Systems

A Cook–Reckhow proof system `P` for a language `L` is *automatable* if there exist a deterministic
multi-tape Turing machine description `d` and a polynomial `p` such that, for every instance `a`
and every valid proof `π₀` of `a` (`P π₀ = a`), running `d` on `enc a` for
`p.eval ((enc a).length + π₀.length)` steps halts and outputs a valid proof `π` of `a`.

## Main definitions

* `CslibFrontier.Computability.Complexity.ProofSystem.Automatable`: automatability of a
  Cook–Reckhow proof system via clocked universal simulation.

## Main results

* `CslibFrontier.Computability.Complexity.ProofSystem.exists_mul_pow_lt_two_pow_div`:
  asymptotic dominance of `n ↦ 2 ^ (n / k)` over any polynomial `n ↦ C * n ^ D` (for `k ≥ 1`).
* `CslibFrontier.Computability.Complexity.ProofSystem.mem_P_of_automatable_of_gapReduction`:
  if a decision problem `A` admits a polynomial-time paddable gap reduction to a Cook–Reckhow
  proof system `P` (polynomial-size proofs on positive instances vs. exponential proof-size lower
  bounds on negative instances), then automatability of `P` places `A` in `P`.
* `CslibFrontier.Computability.Complexity.ProofSystem.P_eq_NP_of_automatable_of_gapReduction`:
  when `A` is `NP`-complete, such a gap reduction implies that automatability of `P` collapses
  `P = NP` for every encoding.
-/

public section

namespace CslibFrontier.Computability.Complexity.ProofSystem

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- A Cook–Reckhow proof system `P` is **automatable** if there exist a deterministic multi-tape
Turing machine description `d` and a polynomial `p` such that for every instance `a` and every
valid proof `π₀` (`P π₀ = a`), running `d` on `enc a` for `p.eval ((enc a).length + π₀.length)`
steps halts and outputs a valid proof `π` of `a` (`P π = a`). -/
@[expose] def Automatable {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (P : ProofSystem enc L) : Prop :=
  ∃ (d : Universal.Desc) (p : Polynomial ℕ),
    ∀ (a : α) (π₀ : List Bool), P π₀ = a →
      ∃ π : List Bool,
        Universal.runWord d (enc a) (p.eval ((enc a).length + π₀.length)) = some π ∧
        P π = a

/-- For every `C, D : ℕ` and divisor `k ≥ 1`, there exists a threshold `N₀` such that
`C * n ^ D < 2 ^ (n / k)` for all `n ≥ N₀`. -/
theorem exists_mul_pow_lt_two_pow_div (C D : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * n ^ D < 2 ^ (n / k) := by
  let s := k * (2 * D + 1)
  let M := max (2 * s) (C + 1)
  refine ⟨s * M, fun n hn => ?_⟩
  let m := n / s
  have hs_pos : 0 < s := Nat.mul_pos (by omega) (by omega)
  have hm_ge : M ≤ m := (Nat.le_div_iff_mul_le hs_pos).2 (by rw [Nat.mul_comm]; exact hn)
  have h2s_le : 2 * s ≤ m := (le_max_left _ _).trans hm_ge
  have hC1_le : C + 1 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_lt_pow : m < 2 ^ m := Nat.lt_two_pow_self
  have hn_lt : n < (2 ^ m) ^ 2 := by
    have hrem : n < s * (m + 1) := by
      have hdm : s * m + n % s = n := Nat.div_add_mod n s
      have hmod : n % s < s := Nat.mod_lt n hs_pos
      have hsm1 : s * (m + 1) = s * m + s := by ring
      omega
    have hm1 : m + 1 ≤ 2 * m := by omega
    have h1 : s * (m + 1) ≤ (2 * s) * m := by
      calc s * (m + 1) ≤ s * (2 * m) := Nat.mul_le_mul_left s hm1
        _ = (2 * s) * m := by ring
    have h2 : (2 * s) * m ≤ m * m := Nat.mul_le_mul_right m h2s_le
    have h3 : m * m ≤ (2 ^ m) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hm_lt_pow.le hm_lt_pow.le
    exact lt_of_lt_of_le hrem (h1.trans (h2.trans h3))
  have hC_lt : C < 2 ^ m := lt_of_lt_of_le (by omega : C < m) hm_lt_pow.le
  have hnD : n ^ D ≤ (2 ^ m) ^ (2 * D) := by
    calc n ^ D ≤ ((2 ^ m) ^ 2) ^ D := Nat.pow_le_pow_left hn_lt.le D
      _ = (2 ^ m) ^ (2 * D) := by rw [← pow_mul]
  have hprod : C * n ^ D < 2 ^ ((2 * D + 1) * m) := by
    have h1 : C * n ^ D < 2 ^ m * (2 ^ m) ^ (2 * D) := by
      have hpos : 0 < (2 ^ m) ^ (2 * D) := Nat.pow_pos (Nat.two_pow_pos m)
      calc C * n ^ D ≤ C * (2 ^ m) ^ (2 * D) := Nat.mul_le_mul_left C hnD
        _ < 2 ^ m * (2 ^ m) ^ (2 * D) := Nat.mul_lt_mul_of_pos_right hC_lt hpos
    have h2 : 2 ^ m * (2 ^ m) ^ (2 * D) = 2 ^ ((2 * D + 1) * m) := by
      rw [← pow_succ', ← pow_mul, Nat.mul_comm]
    rwa [h2] at h1
  have hexp_le : (2 * D + 1) * m ≤ n / k := by
    have hsm : s * m ≤ n := Nat.mul_div_le n s
    have hmul : k * ((2 * D + 1) * m) ≤ n := by
      calc k * ((2 * D + 1) * m) = s * m := by ring
        _ ≤ n := hsm
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hmul)
  exact lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hexp_le)

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) {X : ℕ} (hX : 1 ≤ X) :
    p.eval X ≤
      ((Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i) + 1) * X ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * X ^ i ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * X ^ p.natDegree := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hi')
  rw [← Finset.sum_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- **Gap-reduction criterion for automatability hardness**: Suppose `P` is a Cook–Reckhow proof
system over `α` (with lawful Boolean equality) and `A ⊆ β` admits:
* a polynomial-time padding family `pad : ℕ → β → β` preserving membership in `A`,
* a polynomial-time reduction `red : β → α` and unary size parameter `param : β → ℕ`,
* constants `C ≥ 1`, `D : ℕ`, `k ≥ 1` such that `1 ≤ param y` and `N₀ ≤ param (pad N₀ x)`,
  `(encA (red y)).length ≤ C * (param y) ^ D`,
  every `y ∈ A` has a proof `π` of `red y` with `π.length ≤ C * (param y) ^ D`, and
  every `y ∉ A` has every proof `π` of `red y` satisfying `2 ^ (param y / k) ≤ π.length`.

Then `Automatable P` implies `A ∈ Cslib.Complexity.P encB`. -/
theorem mem_P_of_automatable_of_gapReduction
    {α β : Type} [BEq α] [LawfulBEq α]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {A : Set β}
    (P : ProofSystem encA L)
    (hauto : Automatable P)
    (pad : ℕ → β → β) (red : β → α) (param : β → ℕ)
    (C D k : ℕ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hpad_poly : ∀ N₀, ComputableInPolyTime (pad N₀) encB encB)
    (hpad_mem : ∀ N₀ x, pad N₀ x ∈ A ↔ x ∈ A)
    (hpad_param : ∀ N₀ x, N₀ ≤ param (pad N₀ x))
    (hparam_pos : ∀ y, 1 ≤ param y)
    (hparam_poly : ComputableInPolyTime param encB encUnary)
    (hred_poly : ComputableInPolyTime red encB encA)
    (hred_len : ∀ y, (encA (red y)).length ≤ C * (param y) ^ D)
    (hyes : ∀ y, y ∈ A → ∃ π : List Bool, P π = red y ∧ π.length ≤ C * (param y) ^ D)
    (hno : ∀ y, y ∉ A → ∀ π : List Bool, P π = red y → 2 ^ (param y / k) ≤ π.length) :
    A ∈ Cslib.Complexity.P encB := by
  obtain ⟨d, p, hdp⟩ := hauto
  set C_p := (Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i) + 1
  set D_p := p.natDegree
  set C_T := C_p * (2 * C) ^ D_p
  set D_T := D * D_p
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_lt_two_pow_div C_T D_T hk
  let fPad : β → β := pad N₀
  let fRed : β → α := fun x => red (fPad x)
  let fN : β → ℕ := fun x => param (fPad x)
  let fBudget : β → ℕ := fun x => C_T * (fN x) ^ D_T
  let decA : β → Bool := fun x =>
    match Universal.runWord d (encA (fRed x)) (fBudget x) with
    | none => false
    | some π => P π == fRed x
  refine mem_P.2 ⟨decA, ?_, ?_⟩
  · have hpad : ComputableInPolyTime fPad encB encB := hpad_poly N₀
    have hred : ComputableInPolyTime fRed encB encA := hpad.trans hred_poly
    have hfN : ComputableInPolyTime fN encB encUnary := hpad.trans hparam_poly
    have hbudget : ComputableInPolyTime fBudget encB encUnary :=
      unary_mul' (const C_T) (hfN.trans (unary_pow D_T))
    have hencWord : ComputableInPolyTime (fun x => encA (fRed x)) encB encBits :=
      hred.trans (ComputableInPolyTime.of_eq fun _ => rfl)
    have hrun : ComputableInPolyTime
        (fun x => Universal.runWord d (encA (fRed x)) (fBudget x))
        encB (encOption encBits) :=
      Universal.computableInPolyTime_runWord (const d) hencWord hbudget
    have hcheck : ComputableInPolyTime
        (fun q : β × List Bool => P q.2 == fRed q.1)
        (encPair encB encBits) encBool :=
      ComputableInPolyTime.beq
        ((snd encB encBits).trans P.computable)
        ((fst encB encBits).trans hred)
    have hdec := hrun.optionElimWithInput
      (body := fun (x : β) (π : List Bool) => P π == fRed x)
      (const false) hcheck
    have heq : (fun x => (Universal.runWord d (encA (fRed x)) (fBudget x)).elim
        false (fun π => P π == fRed x)) = decA := by
      funext x
      dsimp only [decA]
      cases Universal.runWord d (encA (fRed x)) (fBudget x) <;> rfl
    rwa [← heq]
  · intro x
    have hN_ge : N₀ ≤ fN x := hpad_param N₀ x
    have hN_pos : 1 ≤ fN x := hparam_pos (fPad x)
    constructor
    · intro hx
      have hx_pad : fPad x ∈ A := (hpad_mem N₀ x).2 hx
      obtain ⟨π₀, hπ₀_eq, hπ₀_len⟩ := hyes (fPad x) hx_pad
      have hlen_le : (encA (fRed x)).length ≤ C * (fN x) ^ D := hred_len (fPad x)
      have hsum_le : (encA (fRed x)).length + π₀.length ≤ (2 * C) * (fN x) ^ D := by
        have h2 : C * (fN x) ^ D + C * (fN x) ^ D = (2 * C) * (fN x) ^ D := by ring
        change π₀.length ≤ C * (fN x) ^ D at hπ₀_len
        omega
      have hX_pos : 1 ≤ (2 * C) * (fN x) ^ D :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have ht_le : p.eval ((encA (fRed x)).length + π₀.length) ≤ fBudget x := by
        have hmono : p.eval ((encA (fRed x)).length + π₀.length) ≤
            p.eval ((2 * C) * (fN x) ^ D) := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
          exact Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_le i)
        have hpoly := poly_eval_le_const_mul_pow p hX_pos
        have heq_pow : C_p * ((2 * C) * (fN x) ^ D) ^ D_p = fBudget x := by
          unfold fBudget C_T D_T
          rw [mul_pow, ← pow_mul, ← mul_assoc]
        exact hmono.trans (hpoly.trans heq_pow.le)
      obtain ⟨π, hrun_eq, hπ_eq⟩ := hdp (fRed x) π₀ hπ₀_eq
      have hrun_bud : Universal.runWord d (encA (fRed x)) (fBudget x) = some π :=
        Universal.runWord_mono ht_le hrun_eq
      dsimp only [decA]
      rw [hrun_bud]
      exact beq_iff_eq.2 hπ_eq
    · intro hdec
      cases hrun : Universal.runWord d (encA (fRed x)) (fBudget x) with
      | none =>
        have hdec' : (match Universal.runWord d (encA (fRed x)) (fBudget x) with
            | none => false | some π => P π == fRed x) = true := hdec
        rw [hrun] at hdec'; cases hdec'
      | some π =>
        have hdec' : (match Universal.runWord d (encA (fRed x)) (fBudget x) with
            | none => false | some π => P π == fRed x) = true := hdec
        rw [hrun] at hdec'
        have hπ_eq : P π = fRed x := beq_iff_eq.1 hdec'
        have hπ_len : π.length ≤ fBudget x := Universal.length_le_of_runWord_eq_some hrun
        by_contra hnot
        have hnot_pad : fPad x ∉ A := fun h => hnot ((hpad_mem N₀ x).1 h)
        have hlb : 2 ^ (fN x / k) ≤ π.length := hno (fPad x) hnot_pad π hπ_eq
        have hstrict : fBudget x < 2 ^ (fN x / k) := hN₀ (fN x) hN_ge
        omega

/-- If an `NP`-complete problem `A` admits a polynomial-time paddable gap reduction to a
Cook–Reckhow proof system `P`, then automatability of `P` implies `P = NP` for every encoding. -/
theorem P_eq_NP_of_automatable_of_gapReduction
    {α β : Type} [BEq α] [LawfulBEq α]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {A : Set β}
    (hNPC : NPComplete encB A)
    (P : ProofSystem encA L)
    (hauto : Automatable P)
    (pad : ℕ → β → β) (red : β → α) (param : β → ℕ)
    (C D k : ℕ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hpad_poly : ∀ N₀, ComputableInPolyTime (pad N₀) encB encB)
    (hpad_mem : ∀ N₀ x, pad N₀ x ∈ A ↔ x ∈ A)
    (hpad_param : ∀ N₀ x, N₀ ≤ param (pad N₀ x))
    (hparam_pos : ∀ y, 1 ≤ param y)
    (hparam_poly : ComputableInPolyTime param encB encUnary)
    (hred_poly : ComputableInPolyTime red encB encA)
    (hred_len : ∀ y, (encA (red y)).length ≤ C * (param y) ^ D)
    (hyes : ∀ y, y ∈ A → ∃ π : List Bool, P π = red y ∧ π.length ≤ C * (param y) ^ D)
    (hno : ∀ y, y ∉ A → ∀ π : List Bool, P π = red y → 2 ^ (param y / k) ≤ π.length)
    {γ : Type} (enc : γ ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
  hNPC.P_eq_NP_of_mem_P
    (mem_P_of_automatable_of_gapReduction P hauto pad red param C D k hC hk
      hpad_poly hpad_mem hpad_param hparam_pos hparam_poly hred_poly hred_len hyes hno)
    enc

end CslibFrontier.Computability.Complexity.ProofSystem

end
