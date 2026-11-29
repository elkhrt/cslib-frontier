module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Time-Bounded Alternating Hierarchy, Bounded Nondeterminism, and Inductive Collapse

This module defines the time-bounded alternating complexity classes `SigmaTIME`
($\Sigma_k\mathrm{TIME}[t]$) and `PiTIME` ($\Pi_k\mathrm{TIME}[t]$), the bounded-nondeterminism
class `NPGuess` ($\mathrm{NTIMEGUESS}[\mathrm{poly}(n), g(n)]$), and proves:

1. Complement closure of `DTIME` and exact equality $\Sigma_1\mathrm{TIME}[n] = \mathrm{NTIME}[n]$.
2. A general inductive collapse theorem: for any scale-closed, superlinear, monotone family of time
   bounds `F : ℕ → ℕ → ℕ`, if $\mathrm{NTIME}[F_C] \subseteq \bigcup_{C'} \mathrm{DTIME}[F_{C'}]$
   for every $C$, then $\Sigma_k\mathrm{TIME}[n] \subseteq \bigcup_{C'} \mathrm{DTIME}[F_{C'}]$ for
   every constant $k \in \mathbb{N}$, together with the specialization to $2^{O(\sqrt{n \log n})}$.
3. Easy-witness compression: any `NP` language whose yes-instances possess witnesses of
   polynomial-time-bounded Kolmogorov complexity at most $g(n)$ belongs to `NPGuess enc g`.

## Main definitions

* `CslibFrontier.Complexity.SigmaTIME`, `CslibFrontier.Complexity.PiTIME`
* `CslibFrontier.Complexity.subexpSqrtLog`
* `CslibFrontier.Complexity.NPGuess`

## Main results

* `CslibFrontier.Complexity.compl_mem_DTIME`
* `CslibFrontier.Complexity.SigmaTIME_one_linear`
* `CslibFrontier.Complexity.sigmaTime_linear_subset_dtime_of_ntime_collapse`
* `CslibFrontier.Complexity.sigmaTime_linear_subset_dtime_subexpSqrtLog_of_ntime_collapse`
* `CslibFrontier.Complexity.mem_NPGuess_of_easyWitness`
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing.MultiTapeTM

/-! ### Complement closure of `DTIME` and linear unary helpers -/

/-- `DTIME enc t` is closed under complement: negating a Boolean decider preserves time and space
bounds up to constant factors. -/
theorem compl_mem_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {A : Set α}
    (hA : A ∈ DTIME enc t) : Aᶜ ∈ DTIME enc t := by
  have hnot := (computableInO_indicator_of_mem_DTIME hA).not'
  have hset : Aᶜ = {a | !(indicator A a) = true} := by
    ext a
    by_cases ha : a ∈ A <;> simp [indicator, ha]
  rw [hset]
  exact setOf_mem_DTIME_of_computableInO hnot fun _ => le_rfl

/-- Unary addition of two `ComputableInO` functions runs within the sum of their time and space
bounds. -/
private theorem computableInO_unaryAdd {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} {T₁ S₁ T₂ S₂ : γ → ℕ}
    (hf : ComputableInO f encIn encUnary T₁ S₁)
    (hg : ComputableInO g encIn encUnary T₂ S₂) :
    ComputableInO (fun x => f x + g x) encIn encUnary
      (fun x => T₁ x + T₂ x) (fun x => S₁ x + S₂ x) :=
  hf.append hg fun x => by
    simp only [encUnary_apply, ← List.replicate_add]

/-- Any affine function `c * x.length + d` of a bit string's length is computable in unary in
linear time and space `O(|x|)`. -/
private theorem computableInO_linear_unary (c d : ℕ) :
    ComputableInO (fun x : List Bool => c * x.length + d) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
  induction c with
  | zero =>
    simpa using (ComputableInO.const (encIn := encBits) (encMid := encUnary) d)
  | succ c ih =>
    have hadd := computableInO_unaryAdd ComputableInO.lengthUnary ih
    have heq : (fun x : List Bool => x.length + (c * x.length + d)) =
        (fun x : List Bool => (c + 1) * x.length + d) := by
      funext x; ring
    rw [heq] at hadd
    exact hadd.mono 2 (fun x => by omega) (fun x => by omega)

/-! ### Time-bounded alternating hierarchy (`SigmaTIME` and `PiTIME`) -/

/-- The `k`-th existential level $\Sigma_k\mathrm{TIME}[t]$ of the time-bounded alternating
hierarchy on `MultiTapeTM`, defined recursively by existential quantification over witnesses of
length `c * t(|enc a|) + d` verified by a $\Pi_{k-1}\mathrm{TIME}[t]$ predicate on the framed pair
`encPair enc encBits (a, w)`. At level `0`, this is `DTIME enc t`. -/
def SigmaTIME : ℕ → {α : Type} → (α ↪ List Bool) → (ℕ → ℕ) → Set (Set α)
  | 0, _, enc, t => DTIME enc t
  | k + 1, _, enc, t =>
      {A | ∃ (c d : ℕ) (B : Set (List Bool)), Bᶜ ∈ SigmaTIME k encBits t ∧
        ∀ a, a ∈ A ↔
          ∃ w : List Bool, w.length = c * t (enc a).length + d ∧
            encPair enc encBits (a, w) ∈ B}

/-- The `k`-th universal level $\Pi_k\mathrm{TIME}[t]$ of the time-bounded alternating hierarchy:
complements of languages in $\Sigma_k\mathrm{TIME}[t]$. -/
def PiTIME (k : ℕ) {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ SigmaTIME k enc t}

@[simp]
theorem SigmaTIME_zero {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    SigmaTIME 0 enc t = DTIME enc t := by
  rw [SigmaTIME]

theorem mem_PiTIME_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {A : Set α} :
    A ∈ PiTIME k enc t ↔ Aᶜ ∈ SigmaTIME k enc t := Iff.rfl

theorem compl_mem_PiTIME_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {A : Set α} :
    Aᶜ ∈ PiTIME k enc t ↔ A ∈ SigmaTIME k enc t := by
  simp [PiTIME]

theorem PiTIME_zero {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    PiTIME 0 enc t = DTIME enc t := by
  ext A
  exact ⟨fun h => by simpa [PiTIME] using compl_mem_DTIME h,
    fun h => by simpa [PiTIME] using compl_mem_DTIME h⟩

/-- Linear-time alternating level 1 equals nondeterministic linear time:
$\Sigma_1\mathrm{TIME}[n] = \mathrm{NTIME}[n]$. -/
theorem SigmaTIME_one_linear : SigmaTIME 1 encBits id = NTIME encBits id := by
  ext A
  constructor
  · rintro ⟨c, d, B, hBc, hA⟩
    have hB : B ∈ DTIME encBits id := by
      simpa [SigmaTIME_zero] using compl_mem_DTIME hBc
    have hV : ComputableInO
        (fun p : List Bool × List Bool => indicator B (encPair encBits encBits p))
        (encPair encBits encBits) encBool
        (fun p => (encPair encBits encBits p).length)
        (fun p => (encPair encBits encBits p).length) := by
      have hind := computableInO_indicator_of_mem_DTIME hB
      have hid : ComputableInO (fun p : List Bool × List Bool => encPair encBits encBits p)
          (encPair encBits encBits) encBits
          (fun p => (encPair encBits encBits p).length)
          (fun p => (encPair encBits encBits p).length) :=
        ComputableInO.of_eq fun _ => rfl
      refine (hind.comp hid).mono 2 (fun p => ?_) (fun p => ?_)
      all_goals
        simp only [encBits_apply, id_eq]
        omega
    have hset : A = {a | ∃ w : List Bool, w.length = c * a.length + d ∧
        indicator B (encPair encBits encBits (a, w)) = true} := by
      ext a
      rw [hA a]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      by_cases h : encPair encBits encBits (a, w) ∈ B <;>
        simp only [indicator, h, ↓reduceIte, Bool.false_eq_true]
    rw [hset]
    refine setOf_exists_mem_NTIME (C := c + d + 4) (computableInO_linear_unary c d) hV
      fun a w hw => ?_
    simp only [encBits_apply, id_eq, length_encPair, hw]
    nlinarith
  · intro hA
    obtain ⟨V, c, hV, hspec⟩ := exists_verifier_of_mem_NTIME hA
    let g : List Bool → Bool := fun z => V (unframe z, dropFrame z)
    have hg : ComputableInO g encBits encBool (fun z => z.length) (fun z => z.length) := by
      have hp : ComputableInO (fun z : List Bool => (unframe z, dropFrame z))
          encBits (encPair encBits encBits) (fun z => z.length) (fun z => z.length) := by
        have h1 := ComputableInO.unframe' (ComputableInO.id' (encMid := encBits))
        have h2 := ComputableInO.dropFrame' (ComputableInO.id' (encMid := encBits))
        exact (h1.prod h2).mono 2 (fun _ => by simp only [encBits_apply]; omega)
          (fun _ => by simp only [encBits_apply]; omega)
      refine (hV.comp hp).mono 4 (fun z => ?_) (fun z => ?_)
      all_goals
        have hud := length_unframe_add_dropFrame_le z
        simp only [encBits_apply, length_encPair]
        omega
    let B : Set (List Bool) := {z | g z = true}
    have hB : B ∈ DTIME encBits id := setOf_mem_DTIME_of_computableInO hg fun _ => le_rfl
    refine ⟨c, c, B, compl_mem_DTIME hB, fun a => ?_⟩
    rw [hspec a (c * a.length + c) le_rfl]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp [B, g, encPair_apply, unframe_frame_append, dropFrame_frame_append]

/-! ### Subexponential scale $2^{O(\sqrt{n \log n})}$ and inductive hierarchy collapse -/

/-- Canonical subexponential time bound
$2^{C \lfloor \sqrt{n (\lfloor \log_2 (n + 2) \rfloor + 1)} \rfloor}$, representing
$2^{O(\sqrt{n \log n})}$ with a positive shifted logarithm so every `n : ℕ` is well guarded. -/
def subexpSqrtLog (C n : ℕ) : ℕ :=
  2 ^ (C * Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)))

theorem subexpSqrtLog_eq (C n : ℕ) :
    subexpSqrtLog C n = 2 ^ (C * Nat.sqrt (n * (Nat.log 2 (n + 2) + 1))) := by
  rw [subexpSqrtLog]

theorem subexpSqrtLog_pos (C n : ℕ) : 0 < subexpSqrtLog C n :=
  Nat.two_pow_pos _

theorem subexpSqrtLog_mono_right (C : ℕ) : Monotone (subexpSqrtLog C) := by
  intro m n hmn
  unfold subexpSqrtLog
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.mul_le_mul_left
  apply Nat.sqrt_le_sqrt
  exact Nat.mul_le_mul hmn (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

theorem subexpSqrtLog_mono_left {C₁ C₂ : ℕ} (h : C₁ ≤ C₂) (n : ℕ) :
    subexpSqrtLog C₁ n ≤ subexpSqrtLog C₂ n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem add_two_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : n + 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | k
    · omega
    · omega
    · by_cases hk : k = 0
      · subst hk; decide
      · have hprev : k + 2 + 2 < 2 ^ (k + 2) := ih (by omega)
        have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
        omega

/-- `subexpSqrtLog 2 n` dominates `n` up to a factor of `2`. -/
theorem le_subexpSqrtLog_two (n : ℕ) : n ≤ 2 * subexpSqrtLog 2 n := by
  unfold subexpSqrtLog
  by_cases hn : n ≤ 2
  · have hpos := Nat.two_pow_pos (2 * Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)))
    omega
  · have hn3 : 3 ≤ n := by omega
    have hlog : Nat.log 2 (n + 2) + 1 ≤ n := by
      have hlt : Nat.log 2 (n + 2) < n :=
        Nat.log_lt_of_lt_pow (by omega) (add_two_lt_two_pow hn3)
      omega
    have hsq : Nat.log 2 (n + 2) + 1 ≤ Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)) := by
      rw [Nat.le_sqrt]
      exact Nat.mul_le_mul_right _ hlog
    have hpow : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hpow2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤
        2 ^ (2 * Nat.sqrt (n * (Nat.log 2 (n + 2) + 1))) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private theorem log_linear_le (a b n : ℕ) :
    Nat.log 2 (a * n + b + 2) + 1 ≤ (a + b + 2) * (Nat.log 2 (n + 2) + 1) := by
  have h1 : a * n + b + 2 ≤ (n + 2) * (a + b + 1) := by nlinarith
  have h2 : (n + 2) * (a + b + 1) < 2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ (a + b + 1) := by
    have ha : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hb : a + b + 1 < 2 ^ (a + b + 1) := Nat.lt_two_pow_self
    exact Nat.mul_lt_mul'' ha hb
  have h3 : a * n + b + 2 < 2 ^ ((Nat.log 2 (n + 2) + 1) + (a + b + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt h1 h2
  have hlog : Nat.log 2 (a * n + b + 2) < (Nat.log 2 (n + 2) + 1) + (a + b + 1) :=
    Nat.log_lt_of_lt_pow (by omega) h3
  have hpos : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
  nlinarith

/-- Linear input-length scaling preserves the `subexpSqrtLog` family up to a constant factor in the
exponent and an additive constant. -/
theorem exists_subexpSqrtLog_linear_bound (C a b : ℕ) :
    ∃ C' : ℕ, ∀ n, subexpSqrtLog C (a * n + b) ≤ C' * subexpSqrtLog C' n + C' := by
  let K := a + b + 2
  let C' := 2 * C * K + 1 + subexpSqrtLog C b
  refine ⟨C', fun n => ?_⟩
  rcases n with _ | n
  · simp only [Nat.mul_zero, Nat.zero_add]
    have : subexpSqrtLog C b ≤ C' := by omega
    omega
  · set m := n + 1 with hm
    have hm1 : 1 ≤ m := Nat.succ_pos n
    have hlin : a * m + b ≤ K * m := by
      dsimp [K]
      nlinarith
    have hlog : Nat.log 2 (a * m + b + 2) + 1 ≤ K * (Nat.log 2 (m + 2) + 1) :=
      log_linear_le a b m
    have hprod : (a * m + b) * (Nat.log 2 (a * m + b + 2) + 1) ≤
        K * K * (m * (Nat.log 2 (m + 2) + 1)) := by
      calc (a * m + b) * (Nat.log 2 (a * m + b + 2) + 1)
          ≤ (K * m) * (K * (Nat.log 2 (m + 2) + 1)) := Nat.mul_le_mul hlin hlog
        _ = K * K * (m * (Nat.log 2 (m + 2) + 1)) := by ring
    have hsqrt : Nat.sqrt ((a * m + b) * (Nat.log 2 (a * m + b + 2) + 1)) ≤
        K * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) + K := by
      set S := Nat.sqrt (m * (Nat.log 2 (m + 2) + 1))
      have hS : m * (Nat.log 2 (m + 2) + 1) < (S + 1) * (S + 1) := Nat.lt_succ_sqrt _
      have hlt : (a * m + b) * (Nat.log 2 (a * m + b + 2) + 1) <
          (K * S + K) * (K * S + K) := by
        have hKpos : 0 < K * K := by dsimp [K]; positivity
        calc (a * m + b) * (Nat.log 2 (a * m + b + 2) + 1)
            ≤ K * K * (m * (Nat.log 2 (m + 2) + 1)) := hprod
          _ < K * K * ((S + 1) * (S + 1)) := Nat.mul_lt_mul_of_pos_left hS hKpos
          _ = (K * S + K) * (K * S + K) := by ring
      have hlt2 : (a * m + b) * (Nat.log 2 (a * m + b + 2) + 1) <
          (K * S + K + 1) ^ 2 := by
        have : (K * S + K) * (K * S + K) ≤ (K * S + K + 1) ^ 2 := by nlinarith
        omega
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hlt2)
    have hS1 : 1 ≤ Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) := by
      rw [Nat.le_sqrt]
      have : 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.succ_pos _
      nlinarith
    have hexp : C * Nat.sqrt ((a * m + b) * (Nat.log 2 (a * m + b + 2) + 1)) ≤
        C' * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) := by
      have h2CK : 2 * C * K ≤ C' := by omega
      calc C * Nat.sqrt ((a * m + b) * (Nat.log 2 (a * m + b + 2) + 1))
          ≤ C * (K * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) + K) := Nat.mul_le_mul_left _ hsqrt
        _ ≤ C * (K * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) +
            K * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1))) := by
              apply Nat.mul_le_mul_left
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_right K hS1) _
        _ = (2 * C * K) * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) := by ring
        _ ≤ C' * Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) := Nat.mul_le_mul_right _ h2CK
    have hpow : subexpSqrtLog C (a * m + b) ≤ subexpSqrtLog C' m :=
      Nat.pow_le_pow_right (by norm_num) hexp
    have hC'1 : 1 ≤ C' := by omega
    calc subexpSqrtLog C (a * m + b)
        ≤ 1 * subexpSqrtLog C' m := by simpa using hpow
      _ ≤ C' * subexpSqrtLog C' m := Nat.mul_le_mul_right _ hC'1
      _ ≤ C' * subexpSqrtLog C' m + C' := Nat.le_add_right _ _

/-- **General Inductive Hierarchy Collapse:**
If a family of time bounds `F : ℕ → ℕ → ℕ` is monotone in the family index, eventually superlinear
up to constants, closed under linear input-length scaling, and satisfies
$\mathrm{NTIME}[F_C] \subseteq \bigcup_{C'} \mathrm{DTIME}[F_{C'}]$ for every $C$, then for every
constant $k \in \mathbb{N}$,
$\Sigma_k\mathrm{TIME}[n] \subseteq \bigcup_{C'} \mathrm{DTIME}[F_{C'}]$. -/
theorem sigmaTime_linear_subset_dtime_of_ntime_collapse
    (F : ℕ → ℕ → ℕ)
    (hmono_C : ∀ {C₁ C₂}, C₁ ≤ C₂ → ∀ n, F C₁ n ≤ F C₂ n)
    (hlin : ∃ C₀ K₀, ∀ n, n ≤ K₀ * F C₀ n + K₀)
    (hscale : ∀ C a b, ∃ C', ∀ n, F C (a * n + b) ≤ C' * F C' n + C')
    (hcollapse : ∀ C, NTIME encBits (F C) ⊆ ⋃ C', DTIME encBits (F C')) :
    ∀ k, SigmaTIME k encBits id ⊆ ⋃ C', DTIME encBits (F C') := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C₀, K₀, hK₀⟩ := hlin
    intro A hA
    exact Set.mem_iUnion.mpr ⟨C₀, DTIME_mono_of_le_mul_add (C := K₀) hK₀ hA⟩
  | succ k ih =>
    intro A hA
    rcases hA with ⟨c, d, B, hBc, hspec⟩
    obtain ⟨C₁, hBC₁⟩ := Set.mem_iUnion.mp (ih hBc)
    have hB : B ∈ DTIME encBits (F C₁) := by
      simpa using compl_mem_DTIME hBC₁
    obtain ⟨C₂, hC₂⟩ := hscale C₁ (c + 2) (d + 1)
    obtain ⟨C₀, K₀, hK₀⟩ := hlin
    let C₃ := max C₂ C₀
    have hind := computableInO_indicator_of_mem_DTIME hB
    have hid : ComputableInO (fun p : List Bool × List Bool => encPair encBits encBits p)
        (encPair encBits encBits) encBits
        (fun p => (encPair encBits encBits p).length)
        (fun p => (encPair encBits encBits p).length) :=
      ComputableInO.of_eq fun _ => rfl
    have hV : ComputableInO
        (fun p : List Bool × List Bool => indicator B (encPair encBits encBits p))
        (encPair encBits encBits) encBool
        (fun p => (encPair encBits encBits p).length + F C₁ (encPair encBits encBits p).length)
        (fun p => (encPair encBits encBits p).length + F C₁ (encPair encBits encBits p).length) :=
      hind.comp hid
    have hset : A = {a | ∃ w : List Bool, w.length = c * a.length + d ∧
        indicator B (encPair encBits encBits (a, w)) = true} := by
      ext a
      rw [hspec a]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      by_cases h : encPair encBits encBits (a, w) ∈ B <;>
        simp only [indicator, h, ↓reduceIte, Bool.false_eq_true]
    have hNT : A ∈ NTIME encBits (F C₃) := by
      rw [hset]
      refine setOf_exists_mem_NTIME (C := (c + 4) * K₀ + C₂ + d + 4)
        (computableInO_linear_unary c d) hV fun a w hw => ?_
      have hlen_pair : (encPair encBits encBits (a, w)).length = (c + 2) * a.length + (d + 1) := by
        simp only [length_encPair, encBits_apply, hw]
        ring
      have hF1 : F C₁ ((c + 2) * a.length + (d + 1)) ≤ C₂ * F C₂ a.length + C₂ := hC₂ a.length
      have hFC₂ : F C₂ a.length ≤ F C₃ a.length := hmono_C (le_max_left _ _) a.length
      have hFC₀ : F C₀ a.length ≤ F C₃ a.length := hmono_C (le_max_right _ _) a.length
      have hlin_a : a.length ≤ K₀ * F C₃ a.length + K₀ :=
        (hK₀ a.length).trans (Nat.add_le_add_right (Nat.mul_le_mul_left K₀ hFC₀) K₀)
      have hF1' : F C₁ ((c + 2) * a.length + (d + 1)) ≤ C₂ * F C₃ a.length + C₂ :=
        hF1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C₂ hFC₂) C₂)
      simp only [encBits_apply, hlen_pair]
      have hmul : (c + 4) * a.length ≤ (c + 4) * (K₀ * F C₃ a.length + K₀) :=
        Nat.mul_le_mul_left _ hlin_a
      calc a.length + a.length + ((c + 2) * a.length + (d + 1) +
            F C₁ ((c + 2) * a.length + (d + 1)))
          = (c + 4) * a.length + (d + 1) + F C₁ ((c + 2) * a.length + (d + 1)) := by ring
        _ ≤ (c + 4) * (K₀ * F C₃ a.length + K₀) + (d + 1) + (C₂ * F C₃ a.length + C₂) := by omega
        _ ≤ ((c + 4) * K₀ + C₂ + d + 4) * F C₃ a.length + ((c + 4) * K₀ + C₂ + d + 4) := by
            have : (c + 4) * (K₀ * F C₃ a.length + K₀) + (C₂ * F C₃ a.length + C₂) =
                ((c + 4) * K₀ + C₂) * F C₃ a.length + ((c + 4) * K₀ + C₂) := by ring
            have : ((c + 4) * K₀ + C₂ + d + 4) * F C₃ a.length =
                ((c + 4) * K₀ + C₂) * F C₃ a.length + (d + 4) * F C₃ a.length := by ring
            omega
    exact hcollapse C₃ hNT

/-- **Subexponential Hierarchy Collapse:**
If $\mathrm{NTIME}[2^{O(\sqrt{n \log n})}] \subseteq \mathrm{DTIME}[2^{O(\sqrt{n \log n})}]$,
then for every constant $k \in \mathbb{N}$,
$\Sigma_k\mathrm{TIME}[n] \subseteq \mathrm{DTIME}[2^{O(\sqrt{n \log n})}]$. -/
theorem sigmaTime_linear_subset_dtime_subexpSqrtLog_of_ntime_collapse
    (hcollapse : ∀ C, NTIME encBits (subexpSqrtLog C) ⊆ ⋃ C', DTIME encBits (subexpSqrtLog C')) :
    ∀ k, SigmaTIME k encBits id ⊆ ⋃ C', DTIME encBits (subexpSqrtLog C') :=
  sigmaTime_linear_subset_dtime_of_ntime_collapse subexpSqrtLog
    (fun h n => subexpSqrtLog_mono_left h n)
    ⟨2, 2, fun n => (le_subexpSqrtLog_two n).trans (Nat.le_add_right _ _)⟩
    exists_subexpSqrtLog_linear_bound hcollapse

/-- Contrapositive form of the subexponential hierarchy collapse: if $\Sigma_k\mathrm{TIME}[n]$
cannot be decided in deterministic time $2^{O(\sqrt{n \log n})}$ for some constant $k$, then
$\mathrm{NTIME}[2^{O(\sqrt{n \log n})}] \nsubseteq \mathrm{DTIME}[2^{O(\sqrt{n \log n})}]$. -/
theorem not_ntime_subexpSqrtLog_subset_dtime_of_not_sigmaTime
    (h : ∃ k, ¬SigmaTIME k encBits id ⊆ ⋃ C', DTIME encBits (subexpSqrtLog C')) :
    ∃ C, ¬NTIME encBits (subexpSqrtLog C) ⊆ ⋃ C', DTIME encBits (subexpSqrtLog C') := by
  by_contra hall
  push Not at hall
  obtain ⟨k, hk⟩ := h
  exact hk (sigmaTime_linear_subset_dtime_subexpSqrtLog_of_ntime_collapse hall k)

/-! ### Bounded nondeterminism `NPGuess` and easy-witness compression -/

/-- $\mathrm{NTIMEGUESS}[\mathrm{poly}(n), g(n)]$: languages decided by a polynomial-time
deterministic verifier using at most `g(|enc a|)` nondeterministic bits. -/
def NPGuess {α : Type} (enc : α ↪ List Bool) (g : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    ComputableInPolyTime V (encPair enc encBits) encBool ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length ≤ g (enc a).length ∧ V (a, w) = true}

theorem P_subset_NPGuess {α : Type} {enc : α ↪ List Bool} (g : ℕ → ℕ) :
    P enc ⊆ NPGuess enc g := by
  rintro A ⟨f, hf, hA⟩
  refine ⟨fun p => f p.1, hf.comp (.fst enc encBits), fun a => ?_⟩
  rw [hA a]
  exact ⟨fun h => ⟨[], Nat.zero_le _, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- `NPGuess` is monotone in the nondeterminism bound when the smaller bound `g₁` is computable in
polynomial time in unary. -/
theorem NPGuess_mono {α : Type} {enc : α ↪ List Bool} {g₁ g₂ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encUnary)
    (h : ∀ n, g₁ n ≤ g₂ n) : NPGuess enc g₁ ⊆ NPGuess enc g₂ := by
  rintro A ⟨V, hV, hA⟩
  let V' : α × List Bool → Bool := fun p =>
    decide (p.2.length ≤ g₁ (enc p.1).length) && V p
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool := by
    have hlen_a : ComputableInPolyTime (fun p : α × List Bool => (enc p.1).length)
        (encPair enc encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.of_eq (f := enc) (fun _ => rfl)).comp (.fst enc encBits))
    have hlen_w : ComputableInPolyTime (fun p : α × List Bool => p.2.length)
        (encPair enc encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (.snd enc encBits)
    have hg1p : ComputableInPolyTime (fun p : α × List Bool => g₁ (enc p.1).length)
        (encPair enc encBits) encUnary := hg₁.comp hlen_a
    have hle : ComputableInPolyTime
        (fun p : α × List Bool => decide (p.2.length ≤ g₁ (enc p.1).length))
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.unary_le.comp (hlen_w.prod hg1p)
    have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
        (encPair encBool encBool) encBool :=
      ComputableInPolyTime.of_finite _
    exact hand.comp (hle.prod hV)
  refine ⟨V', hV', fun a => ?_⟩
  rw [hA a]
  constructor
  · rintro ⟨w, hw, hVw⟩
    exact ⟨w, hw.trans (h _), by simp [V', hw, hVw]⟩
  · rintro ⟨w, _, hV'w⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hV'w
    exact ⟨w, hV'w.1, hV'w.2⟩

/-- **Easy-Witness Compression to `NPGuess`:**
If an `NP` language `A` has a polynomial-time verifier `V` (with witness length polynomial `pV`)
and a polynomial clock `q` such that every yes-instance `a ∈ A` has an accepting witness `y`
with time-bounded Kolmogorov complexity $\mathrm{K}^{q(|a|)}(y) \le g(|a|)$, then
$A \in \mathrm{NTIMEGUESS}[\mathrm{poly}(n), g(n)]$. -/
theorem mem_NPGuess_of_easyWitness {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {pV q : Polynomial ℕ} {V : α × List Bool → Bool} {g : ℕ → ℕ}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hver : IsVerifier enc pV V A)
    (heasy : ∀ a ∈ A, ∃ y : List Bool, y.length = pV.eval (enc a).length ∧ V (a, y) = true ∧
      timeBoundedAt (q.eval (enc a).length) y ≤ g (enc a).length) :
    A ∈ NPGuess enc g := by
  let V' : α × List Bool → Bool := fun p =>
    match universalTMRunFor p.2 (q.eval (enc p.1).length) with
    | none => false
    | some y => decide (y.length = pV.eval (enc p.1).length) && V (p.1, y)
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool := by
    open ComputableInPolyTime in
    have ha := fst enc encBits
    have hp := snd enc encBits
    have hlen := (encoding_length enc).comp ha
    have hq := (unary_eval q).comp hlen
    have hpV := (unary_eval pV).comp hlen
    have hrun := computableInPolyTime_universalTMRunFor.comp (hp.prod hq)
    have hget := (optionGetD encBits).comp
      (hrun.prod (const (encIn := encPair enc encBits) (encOut := encBits) ([] : List Bool)))
    have hleny := length_bits.comp hget
    have heq := hleny.decide_eq' hpV
    have hVy := hV.comp (ha.prod hget)
    have hbody := bool_and.comp (heq.prod hVy)
    have hite := ite' (optionIsSome hrun) hbody
      (const (encIn := encPair enc encBits) false)
    refine hite.of_enc_eq fun p => ?_
    dsimp only [V', Function.comp_apply]
    congr 1
    rcases Option.eq_none_or_eq_some (universalTMRunFor p.2 (q.eval (enc p.1).length)) with
      h | ⟨y, h⟩ <;> simp [h]
  refine ⟨V', hV', fun a => ⟨fun ha => ?_, fun ⟨prog, _, hprog⟩ => ?_⟩⟩
  · obtain ⟨y, hylen, hVy, hK⟩ := heasy a ha
    obtain ⟨prog, hplen, hrun⟩ := etimeBoundedComplexity_le_natCast_iff.mp hK
    refine ⟨prog, hplen, ?_⟩
    have hrun' : universalTMRunFor prog (q.eval (enc a).length) = some y :=
      Option.mem_def.mp hrun
    simp [V', hrun', hylen, hVy]
  · dsimp only [V'] at hprog
    cases hrun : universalTMRunFor prog (q.eval (enc a).length) with
    | none => simp [hrun] at hprog
    | some y =>
      simp only [hrun, Bool.and_eq_true, decide_eq_true_eq] at hprog
      exact (hver a).mpr ⟨y, hprog.1, hprog.2⟩

end CslibFrontier.Complexity
