module
-- upstream: candidate

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word Separation from Every Start State via Horner Automata

This module formalizes deterministic finite automaton (DFA) word separation from every start state,
Horner automata, and nearly tight asymptotic bounds on the universal-start separating-word function
$D_\forall(n)$ over arbitrary finite or infinite alphabets $\alpha$.

## Main definitions

* `CslibFrontier.Computability.Automata.ExistsSeparates` and
  `CslibFrontier.Computability.Automata.ForallSeparates`: existential and universal-start word
  separation by a `DFA α σ`, together with minimum state counts `existsSepDist`, `forallSepDist`,
  and the worst-case length-$n$ separation distance `maxForallSepDist`.
* `CslibFrontier.Computability.Automata.binaryPoly`: integer polynomial
  $s(x) = \sum_{j=0}^{n-1} s_j x^{n-1-j} \in \mathbb{Z}[X]$ associated to a binary word
  `s : List Bool`.
* `CslibFrontier.Computability.Automata.hornerDFA`: the Horner automaton $H_{b,m}$ on states
  `Fin m` with transition $(i, a) \mapsto (ib + a) \bmod m$, along with `hornerDist` and
  `hornerSepDist`.

## Main results

* `evalFrom_hornerDFA`: Horner evaluation identity $\delta'(i, s) = (ib^n + s(b)) \bmod m$.
* `horner_separation_tfae`: distinct equal-length binary words are equivalently
  $\exists$-separated or $\forall$-separated by some $H_{b,m}$ with $m \le 2n$.
* `maxForallSepDist_eq_bool` and `maxForallSepDist_le_hornerSepDist`: alphabet-size independence
  of $D_\forall(\alpha, n)$ for nontrivial alphabets $\alpha$ and reduction to $D_H(n)$.
* `hornerSepDist_isBigOmega`: counting lower bound $D_H(n) \in \Omega(\sqrt{n / \log_2 n})$.
* `vanishesMod_prime_iff_X_pow_sub_X_dvd`: for polynomials $P \in \mathbb{Z}[X]$ of degree $\le n$
  with coefficients in $\{-1, 0, 1\}$ and primes $p \ge 1 + \sqrt{n}$, $P$ vanishes identically
  modulo $p$ if and only if $(X^p - X) \mid P$ in $\mathbb{Z}[X]$.
* `hornerSepDist_isBigO` and `maxForallSepDist_isBigO`: cyclotomic upper bounds
  $D_\forall(\alpha, n) \le D_H(n) \in O(\sqrt{n} \log n \log \log n)$.
-/

public section

open Asymptotics Filter Polynomial

namespace CslibFrontier.Computability.Automata

section Separation

/-- A DFA `M` existentially separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
some state `q`. -/
def ExistsSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∃ q : σ, M.evalFrom q x ≠ M.evalFrom q y

/-- A DFA `M` universally separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
every state `q`. -/
def ForallSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∀ q : σ, M.evalFrom q x ≠ M.evalFrom q y

theorem existsSeparates_iff {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) :
    ExistsSeparates M x y ↔ ∃ q : σ, M.evalFrom q x ≠ M.evalFrom q y :=
  Iff.rfl

theorem forallSeparates_iff {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) :
    ForallSeparates M x y ↔ ∀ q : σ, M.evalFrom q x ≠ M.evalFrom q y :=
  Iff.rfl

theorem ForallSeparates.existsSeparates {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : ExistsSeparates M x y :=
  ⟨M.start, h M.start⟩

theorem ExistsSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ExistsSeparates M x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨_, hq⟩
  exact hq rfl

theorem ForallSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : x ≠ y :=
  h.existsSeparates.ne

theorem forallSeparates_comap_iff {α α' : Type*} {σ : Type*} (f : α' → α) (M : DFA α σ)
    (x y : List α') :
    ForallSeparates (M.comap f) x y ↔ ForallSeparates M (x.map f) (y.map f) := by
  simp only [forallSeparates_iff, DFA.evalFrom_comap]

theorem two_le_card_of_existsSeparates {α : Type*} {σ : Type*} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ExistsSeparates M x y) : 2 ≤ Fintype.card σ := by
  rcases h with ⟨q, hq⟩
  have h1 : 1 < Fintype.card σ := Fintype.one_lt_card_iff.mpr ⟨_, _, hq⟩
  omega

/-- Minimum number of states of a DFA that existentially separates `x` and `y` (`0` if none). -/
noncomputable def existsSepDist {α : Type*} (x y : List α) : ℕ :=
  sInf {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    Fintype.card σ = m ∧ ExistsSeparates M x y}

/-- Minimum number of states of a DFA that universally separates `x` and `y` (`0` if none). -/
noncomputable def forallSepDist {α : Type*} (x y : List α) : ℕ :=
  sInf {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    Fintype.card σ = m ∧ ForallSeparates M x y}

/-- Maximum universal-start separation distance over all distinct length-`n` words over `α`. -/
noncomputable def maxForallSepDist (α : Type*) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ x y : List α, x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}

theorem forallSepDist_le_of_forallSeparates {α : Type*} {σ : Type} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ForallSeparates M x y) : forallSepDist x y ≤ Fintype.card σ :=
  Nat.sInf_le ⟨σ, inferInstance, M, rfl, h⟩

theorem forallSepDist_map_le {α β : Type*} (f : α → β) {x y : List α}
    (hsep : ∃ (σ : Type) (_ : Fintype σ) (M : DFA β σ),
      ForallSeparates M (x.map f) (y.map f)) :
    forallSepDist x y ≤ forallSepDist (x.map f) (y.map f) := by
  rcases hsep with ⟨σ₀, inst₀, M₀, hM₀⟩
  have hne : {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA β σ),
      Fintype.card σ = m ∧ ForallSeparates M (x.map f) (y.map f)}.Nonempty :=
    ⟨Fintype.card σ₀, σ₀, inst₀, M₀, rfl, hM₀⟩
  rcases Nat.sInf_mem hne with ⟨σ, inst, M, hcard, hM⟩
  conv_rhs => unfold forallSepDist
  rw [← hcard]
  exact forallSepDist_le_of_forallSeparates ((forallSeparates_comap_iff f M x y).mpr hM)

theorem le_maxForallSepDist {α : Type*} {x y : List α} {n : ℕ}
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y)
    (hbdd : BddAbove {m : ℕ | ∃ x y : List α,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}) :
    forallSepDist x y ≤ maxForallSepDist α n :=
  le_csSup hbdd ⟨x, y, hx, hy, hne, rfl⟩

theorem maxForallSepDist_le {α : Type*} {n k : ℕ}
    (hne : {m : ℕ | ∃ x y : List α,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty)
    (hk : ∀ x y : List α, x.length = n → y.length = n → x ≠ y → forallSepDist x y ≤ k) :
    maxForallSepDist α n ≤ k := by
  refine csSup_le hne ?_
  rintro m ⟨x, y, hx, hy, hxy, rfl⟩
  exact hk x y hx hy hxy

theorem maxForallSepDist_eq_zero_of_not_nonempty {α : Type*} {n : ℕ}
    (hne : ¬ {m : ℕ | ∃ x y : List α,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty) :
    maxForallSepDist α n = 0 := by
  rw [maxForallSepDist, Set.not_nonempty_iff_eq_empty.mp hne]
  simp

theorem maxForallSepDist_zero (α : Type*) : maxForallSepDist α 0 = 0 := by
  simp [maxForallSepDist]

end Separation

section BinaryPolynomials

/-- Integer polynomial $\sum_{j=0}^{n-1} s_j X^{n-1-j} \in \mathbb{Z}[X]$ associated to a binary
word `s : List Bool`. -/
noncomputable def binaryPoly (s : List Bool) : ℤ[X] :=
  s.foldl (fun p b ↦ p * X + if b then 1 else 0) 0

@[simp]
theorem binaryPoly_nil : binaryPoly [] = 0 := by
  simp [binaryPoly]

@[simp]
theorem binaryPoly_append_singleton (s : List Bool) (a : Bool) :
    binaryPoly (s ++ [a]) = binaryPoly s * X + if a then 1 else 0 := by
  simp [binaryPoly, List.foldl_append]

@[simp]
theorem binaryPoly_singleton (a : Bool) :
    binaryPoly [a] = if a then 1 else 0 := by
  simpa using binaryPoly_append_singleton [] a

theorem binaryPoly_eq_sum (s : List Bool) :
    binaryPoly s =
      ∑ j : Fin s.length, (if s[j] then (1 : ℤ[X]) else 0) * X ^ (s.length - 1 - j.val) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    rw [binaryPoly_append_singleton, ih]
    have hlen : (s ++ [a]).length = s.length + 1 := by simp
    let e : Fin (s.length + 1) ≃ Fin (s ++ [a]).length := finCongr hlen.symm
    have he_val : ∀ k : Fin (s.length + 1), (e k).val = k.val := fun _ ↦ rfl
    symm
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    simp only [Fin.getElem_fin, he_val, Fin.val_last, hlen, Nat.add_sub_cancel, tsub_self,
      pow_zero, mul_one]
    have hlast : (s ++ [a])[s.length]'(by omega) = a := by simp
    rw [hlast, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.val < s.length := j.isLt
    have hget : (s ++ [a])[j.val]'(by omega) = s[j.val] := List.getElem_append_left hj
    have hpow : s.length - 1 - j.val + 1 = s.length - j.val := by omega
    simp only [Fin.val_castSucc, hget, mul_assoc]
    rw [← pow_succ, hpow]

theorem binaryPoly_coeff_of_lt (s : List Bool) {k : ℕ} (hk : k < s.length) :
    (binaryPoly s).coeff k = if s[s.length - 1 - k] then 1 else 0 := by
  rw [binaryPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  have hterm : ∀ j : Fin s.length,
      ((if s[j] then (1 : ℤ[X]) else 0) * X ^ (s.length - 1 - j.val)).coeff k =
        if j.val = s.length - 1 - k then (if s[j] then (1 : ℤ) else 0) else 0 := by
    intro j
    by_cases hb : s[j]
    · simp only [hb, ↓reduceIte, one_mul, coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    · simp [hb]
  simp only [hterm]
  have hmem : (⟨s.length - 1 - k, by omega⟩ : Fin s.length) ∈
      (Finset.univ : Finset (Fin s.length)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨s.length - 1 - k, by omega⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro heq
    exact (hj (Fin.ext heq)).elim
  · intro habs
    exact (habs hmem).elim

theorem binaryPoly_coeff_of_le (s : List Bool) {k : ℕ} (hk : s.length ≤ k) :
    (binaryPoly s).coeff k = 0 := by
  rw [binaryPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : s.length - 1 - j.val ≠ k := by omega
  by_cases hb : s[j]
  · simp [hb, hj.symm]
  · simp [hb]

theorem natDegree_binaryPoly_le (s : List Bool) :
    (binaryPoly s).natDegree ≤ s.length - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  exact binaryPoly_coeff_of_le s (by omega)

theorem binaryPoly_coeff_mem (s : List Bool) (k : ℕ) :
    (binaryPoly s).coeff k = 0 ∨ (binaryPoly s).coeff k = 1 := by
  by_cases hk : k < s.length
  · rw [binaryPoly_coeff_of_lt s hk]
    split_ifs <;> simp
  · rw [binaryPoly_coeff_of_le s (le_of_not_gt hk)]
    exact Or.inl rfl

theorem abs_coeff_sub_binaryPoly_le_one (s t : List Bool) (k : ℕ) :
    |(binaryPoly s - binaryPoly t).coeff k| ≤ 1 := by
  rw [coeff_sub]
  rcases binaryPoly_coeff_mem s k with hs | hs <;>
    rcases binaryPoly_coeff_mem t k with ht | ht <;>
    simp [hs, ht]

theorem binaryPoly_injective_of_length_eq {s t : List Bool} (hlen : s.length = t.length)
    (hpoly : binaryPoly s = binaryPoly t) : s = t := by
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hk : s.length - 1 - i < s.length := by omega
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (s.length - 1 - i)) hpoly
  rw [binaryPoly_coeff_of_lt s hk, binaryPoly_coeff_of_lt t (hlen ▸ hk)] at hcoeff
  have hidx1 : s.length - 1 - (s.length - 1 - i) = i := by omega
  have hidx2 : t.length - 1 - (s.length - 1 - i) = i := by omega
  simp only [hidx1, hidx2] at hcoeff
  cases hs : s[i] <;> cases ht : t[i] <;> simp_all

end BinaryPolynomials

section HornerAutomata

/-- The Horner automaton $H_{b, m}$ on `m` states `Fin m` (`0 < m`) over `Bool`, with transition
function $\delta(i, a) = (ib + a) \bmod m$. -/
def hornerDFA (b m : ℕ) (hm : 0 < m := by omega) : DFA Bool (Fin m) where
  step i a := ⟨(i.val * b + a.toNat) % m, Nat.mod_lt _ hm⟩
  start := ⟨0, hm⟩
  accept := {⟨0, hm⟩}

@[simp]
theorem hornerDFA_step (b m : ℕ) (hm : 0 < m) (i : Fin m) (a : Bool) :
    ((hornerDFA b m hm).step i a).val = (i.val * b + a.toNat) % m := by
  simp [hornerDFA]

/-- Starting from state `i : Fin m`, the Horner automaton `hornerDFA b m hm` ends in state
$(ib^n + s(b)) \bmod m$ after reading a binary word `s` of length `n`. -/
theorem evalFrom_hornerDFA (b m : ℕ) (hm : 0 < m) (i : Fin m) (s : List Bool) :
    (((hornerDFA b m hm).evalFrom i s).val : ℤ) =
      ((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) % (m : ℤ) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [DFA.evalFrom_nil, List.length_nil, pow_zero, mul_one, binaryPoly_nil, eval_zero,
      add_zero]
    exact (Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)).symm
  | append_singleton s a ih =>
    rw [DFA.evalFrom_append_singleton, hornerDFA_step, Int.natCast_emod, Nat.cast_add, Nat.cast_mul,
      ih]
    have hmod_mul_add :
        (((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) % (m : ℤ) * (b : ℤ) +
          (a.toNat : ℤ)) % (m : ℤ) =
        (((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) * (b : ℤ) +
          (a.toNat : ℤ)) % (m : ℤ) := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [hmod_mul_add]
    simp only [List.length_append, List.length_singleton, binaryPoly_append_singleton, eval_add,
      eval_mul, eval_X, apply_ite (eval (b : ℤ)), eval_one, eval_zero]
    have ha : (if a then (1 : ℤ) else 0) = (a.toNat : ℤ) := by cases a <;> simp
    rw [ha, pow_succ]
    congr 1
    ring

theorem hornerDFA_evalFrom_eq_iff (b m : ℕ) (hm : 0 < m) (i : Fin m) {s t : List Bool}
    (hlen : s.length = t.length) :
    (hornerDFA b m hm).evalFrom i s = (hornerDFA b m hm).evalFrom i t ↔
      (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  rw [← Fin.val_inj, ← Nat.cast_inj (R := ℤ), evalFrom_hornerDFA, evalFrom_hornerDFA, hlen]
  change _ ≡ _ [ZMOD m] ↔ _
  constructor
  · intro h
    have hdiff : (m : ℤ) ∣ (binaryPoly t).eval (b : ℤ) - (binaryPoly s).eval (b : ℤ) := by
      convert Int.modEq_iff_dvd.mp h using 1
      ring
    exact Int.modEq_iff_dvd.mpr hdiff
  · intro h
    exact Int.ModEq.add_left ((i.val : ℤ) * (b : ℤ) ^ t.length) h

theorem hornerDFA_existsSeparates_iff (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ExistsSeparates (hornerDFA b m hm) s t ↔
      ¬ ((binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m]) := by
  constructor
  · rintro ⟨i, hi⟩ heq
    exact hi ((hornerDFA_evalFrom_eq_iff b m hm i hlen).mpr heq)
  · intro hne
    refine ⟨⟨0, hm⟩, fun h ↦ hne ((hornerDFA_evalFrom_eq_iff b m hm ⟨0, hm⟩ hlen).mp h)⟩

theorem hornerDFA_forallSeparates_iff_existsSeparates (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ForallSeparates (hornerDFA b m hm) s t ↔ ExistsSeparates (hornerDFA b m hm) s t := by
  constructor
  · exact ForallSeparates.existsSeparates
  · intro hex i heq
    rw [hornerDFA_existsSeparates_iff b m hm hlen] at hex
    exact hex ((hornerDFA_evalFrom_eq_iff b m hm i hlen).mp heq)

/-- Minimum number of states `m` of a Horner automaton $H_{b, m}$ (`0 ≤ b < m`) separating binary
words `s` and `t`. -/
noncomputable def hornerDist (s t : List Bool) : ℕ :=
  sInf {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧ ExistsSeparates (hornerDFA b m hm) s t}

/-- Maximum Horner separation distance $D_H(n)$ over distinct binary words of length `n`. -/
noncomputable def hornerSepDist (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ s t : List Bool, s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}

theorem hornerDist_le_of_existsSeparates {b m : ℕ} (hm : 0 < m) (hbm : b < m) {s t : List Bool}
    (h : ExistsSeparates (hornerDFA b m hm) s t) : hornerDist s t ≤ m :=
  Nat.sInf_le ⟨hm, b, hbm, h⟩

theorem hornerDist_mem_of_nonempty {s t : List Bool}
    (hnonempty : {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧
      ExistsSeparates (hornerDFA b m hm) s t}.Nonempty) :
    ∃ (hm : 0 < hornerDist s t) (b : ℕ),
      b < hornerDist s t ∧ ExistsSeparates (hornerDFA b (hornerDist s t) hm) s t :=
  Nat.sInf_mem hnonempty

theorem le_hornerSepDist {s t : List Bool} {n : ℕ} (hs : s.length = n) (ht : t.length = n)
    (hne : s ≠ t) (hbdd : BddAbove {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}) :
    hornerDist s t ≤ hornerSepDist n :=
  le_csSup hbdd ⟨s, t, hs, ht, hne, rfl⟩

theorem hornerSepDist_le {n k : ℕ}
    (hne : {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}.Nonempty)
    (hk : ∀ s t : List Bool, s.length = n → t.length = n → s ≠ t → hornerDist s t ≤ k) :
    hornerSepDist n ≤ k := by
  refine csSup_le hne ?_
  rintro m ⟨s, t, hs, ht, hst, rfl⟩
  exact hk s t hs ht hst

theorem hornerSepDist_zero : hornerSepDist 0 = 0 := by
  simp [hornerSepDist]

theorem forallSepDist_le_hornerDist {s t : List Bool} (hlen : s.length = t.length)
    (hnonempty : {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧
      ExistsSeparates (hornerDFA b m hm) s t}.Nonempty) :
    forallSepDist s t ≤ hornerDist s t := by
  rcases hornerDist_mem_of_nonempty hnonempty with ⟨hm, b, _, hsep⟩
  have hforall : ForallSeparates (hornerDFA b (hornerDist s t) hm) s t :=
    (hornerDFA_forallSeparates_iff_existsSeparates b (hornerDist s t) hm hlen).mpr hsep
  exact (forallSepDist_le_of_forallSeparates hforall).trans_eq (Fintype.card_fin _)

end HornerAutomata

section LinearUpperBound

private theorem exists_hornerDFA_existsSeparates_of_ne_aux {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t := by
  set n := s.length
  have hn_pos : 0 < n := by
    by_contra h0
    have hs0 : s.length = 0 := by dsimp [n] at h0; omega
    have ht0 : t.length = 0 := by rw [← hlen]; exact hs0
    rw [List.length_eq_zero_iff] at hs0 ht0
    exact hne (hs0.trans ht0.symm)
  by_cases hn1 : n = 1
  · refine ⟨2, by omega, 1, by omega, by omega, ?_⟩
    rw [hornerDFA_existsSeparates_iff 1 2 (by omega) hlen]
    have hs1 : s = [s[0]] := by
      cases s with
      | nil => simp [n] at hn1
      | cons a s' =>
        simp only [n, List.length_cons] at hn1
        have hs' : s' = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hs']
    have ht1 : t = [t[0]] := by
      cases t with
      | nil => simp only [n, List.length_nil] at hlen hn1; omega
      | cons a t' =>
        simp only [n, List.length_cons] at hlen hn1
        have ht' : t' = [] := List.length_eq_zero_iff.mp (by omega)
        simp [ht']
    have h0ne : s[0] ≠ t[0] := by
      intro heq
      apply hne
      rw [hs1, ht1, heq]
    cases hs0 : s[0] <;> cases ht0 : t[0]
    · exact (h0ne (hs0.trans ht0.symm)).elim
    · rw [hs1, ht1, hs0, ht0]
      simp [binaryPoly_singleton, Int.ModEq]
    · rw [hs1, ht1, hs0, ht0]
      simp [binaryPoly_singleton, Int.ModEq]
    · exact (h0ne (hs0.trans ht0.symm)).elim
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hfact : Fact p.Prime := ⟨hp⟩
    set P : ℤ[X] := binaryPoly s - binaryPoly t
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hne (binaryPoly_injective_of_length_eq hlen (sub_eq_zero.mp h0))
    have hP_deg : P.natDegree ≤ n - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_binaryPoly_le s) ?_)
      simpa [hlen, n] using natDegree_binaryPoly_le t
    set Pbar : (ZMod p)[X] := P.map (Int.castRingHom (ZMod p))
    have hPbar_ne : Pbar ≠ 0 := by
      intro h0
      have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
      have habs : |P.coeff P.natDegree| ≤ 1 := by
        simpa [P] using abs_coeff_sub_binaryPoly_le_one s t P.natDegree
      have hc0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff P.natDegree) h0
      rw [coeff_map, coeff_zero] at hc0
      have hp2 : 2 < p := lt_of_le_of_lt hn2 hnp
      have hone : (1 : ZMod p) ≠ 0 := by
        intro h1
        have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simp at h1)
        exact absurd (Nat.le_of_dvd zero_lt_one hdvd) (by omega)
      rcases (abs_le.mp habs) with ⟨hge, hle⟩
      have hcases : P.coeff P.natDegree = -1 ∨ P.coeff P.natDegree = 0 ∨
          P.coeff P.natDegree = 1 := by omega
      rcases hcases with hcv | hcv | hcv
      · exact hone (neg_eq_zero.mp (by simp [hcv] at hc0))
      · exact hlc hcv
      · exact hone (by simp [hcv] at hc0)
    have hPbar_deg : Pbar.natDegree < p :=
      (natDegree_map_le).trans_lt (hP_deg.trans_lt (by omega))
    have hex_nonroot : ∃ x : ZMod p, Pbar.eval x ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have hcard_roots : p ≤ Pbar.roots.card := by
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Pbar.roots.toFinset := fun x _ ↦
          Multiset.mem_toFinset.mpr ((mem_roots hPbar_ne).mpr (h_all x))
        calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
          _ = (Finset.univ : Finset (ZMod p)).card := rfl
          _ ≤ Pbar.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Pbar.roots.card := Multiset.toFinset_card_le _
      have hle_deg : Pbar.roots.card ≤ Pbar.natDegree := card_roots' Pbar
      omega
    rcases hex_nonroot with ⟨x, hx⟩
    refine ⟨p, hp.pos, x.val, ZMod.val_lt x, hp2n, ?_⟩
    rw [hornerDFA_existsSeparates_iff x.val p hp.pos hlen]
    intro hmod
    apply hx
    have hdiff_mod : (p : ℤ) ∣ P.eval (x.val : ℤ) := by
      simpa [P, eval_sub] using (Int.modEq_iff_dvd.mp hmod.symm)
    have hcast : Int.castRingHom (ZMod p) (P.eval (x.val : ℤ)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiff_mod
    have hxval : Int.castRingHom (ZMod p) (x.val : ℤ) = x := by simp
    rw [← hxval, Polynomial.eval_map_apply]
    exact hcast

/-- Characterization of distinct equal-length binary words via Horner automaton separation of
size at most `2n`. -/
theorem horner_separation_tfae {s t : List Bool} (hlen : s.length = t.length) :
    List.TFAE [
      s ≠ t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ForallSeparates (hornerDFA b m hm) s t
    ] := by
  tfae_have 1 → 2 := exists_hornerDFA_existsSeparates_of_ne_aux hlen
  tfae_have 2 → 3 := by
    rintro ⟨m, hm, b, hbm, hm2n, hsep⟩
    exact ⟨m, hm, b, hbm, hm2n,
      (hornerDFA_forallSeparates_iff_existsSeparates b m hm hlen).mpr hsep⟩
  tfae_have 3 → 1 := by
    rintro ⟨m, hm, b, _, _, hsep⟩
    exact hsep.ne
  tfae_finish

theorem exists_hornerDFA_existsSeparates_of_ne {s t : List Bool} (hlen : s.length = t.length)
    (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t :=
  exists_hornerDFA_existsSeparates_of_ne_aux hlen hne

theorem exists_hornerDFA_forallSeparates_of_ne {s t : List Bool} (hlen : s.length = t.length)
    (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      b < m ∧ m ≤ 2 * s.length ∧ ForallSeparates (hornerDFA b m hm) s t :=
  ((horner_separation_tfae hlen).out 1 3).mp hne

theorem hornerDist_nonempty_of_ne {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧ ExistsSeparates (hornerDFA b m hm) s t}.Nonempty := by
  obtain ⟨m, hm, b, hbm, _, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne hlen hne
  exact ⟨m, hm, b, hbm, hsep⟩

theorem hornerDist_le_two_mul {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    hornerDist s t ≤ 2 * s.length := by
  obtain ⟨m, hm, b, hbm, hm2n, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne hlen hne
  exact (hornerDist_le_of_existsSeparates hm hbm hsep).trans hm2n

theorem two_le_hornerDist {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    2 ≤ hornerDist s t := by
  rcases hornerDist_mem_of_nonempty (hornerDist_nonempty_of_ne hlen hne) with ⟨hm, b, _, hsep⟩
  exact (two_le_card_of_existsSeparates hsep).trans_eq (Fintype.card_fin _)

theorem hornerDist_spec {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    ∃ (hm : 0 < hornerDist s t) (b : ℕ),
      b < hornerDist s t ∧ ExistsSeparates (hornerDFA b (hornerDist s t) hm) s t :=
  hornerDist_mem_of_nonempty (hornerDist_nonempty_of_ne hlen hne)

theorem eval_modEq_of_lt_hornerDist {s t : List Bool} (hlen : s.length = t.length)
    {b m : ℕ} (hm : 0 < m) (hbm : b < m) (hlt : m < hornerDist s t) :
    (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  by_contra hne
  have hsep : ExistsSeparates (hornerDFA b m hm) s t :=
    (hornerDFA_existsSeparates_iff b m hm hlen).mpr hne
  exact absurd (hornerDist_le_of_existsSeparates hm hbm hsep) (not_le_of_gt hlt)

theorem forallSepDist_le_hornerDist_of_ne {s t : List Bool} (hlen : s.length = t.length)
    (hne : s ≠ t) : forallSepDist s t ≤ hornerDist s t :=
  forallSepDist_le_hornerDist hlen (hornerDist_nonempty_of_ne hlen hne)

theorem hornerSepDist_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}.Nonempty := by
  refine ⟨hornerDist (List.replicate n false) (List.replicate n true),
    List.replicate n false, List.replicate n true, List.length_replicate, List.length_replicate,
    ?_, rfl⟩
  intro heq
  have h0 := congrArg (fun l : List Bool ↦ l[0]?) heq
  cases n with
  | zero => omega
  | succ k => simp at h0

theorem hornerSepDist_set_bddAbove (n : ℕ) :
    BddAbove {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m} := by
  refine ⟨2 * n, ?_⟩
  rintro m ⟨s, t, hs, ht, hne, rfl⟩
  rw [← hs]
  exact hornerDist_le_two_mul (hs.trans ht.symm) hne

theorem hornerDist_le_hornerSepDist {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    hornerDist s t ≤ hornerSepDist s.length :=
  le_hornerSepDist rfl hlen.symm hne (hornerSepDist_set_bddAbove s.length)

theorem hornerSepDist_le_two_mul (n : ℕ) : hornerSepDist n ≤ 2 * n := by
  by_cases hn : 1 ≤ n
  · refine hornerSepDist_le (hornerSepDist_set_nonempty hn) fun s t hs ht hne ↦ ?_
    rw [← hs]
    exact hornerDist_le_two_mul (hs.trans ht.symm) hne
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [hornerSepDist_zero]

theorem two_le_hornerSepDist {n : ℕ} (hn : 1 ≤ n) : 2 ≤ hornerSepDist n := by
  obtain ⟨m, s, t, hs, ht, hne, rfl⟩ := hornerSepDist_set_nonempty hn
  exact (two_le_hornerDist (hs.trans ht.symm) hne).trans
    (by simpa [hs] using hornerDist_le_hornerSepDist (hs.trans ht.symm) hne)

end LinearUpperBound

section AlphabetIndependence

private lemma exists_bool_proj_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ f : α → Bool, x.map f ≠ y.map f := by
  classical
  have hex_idx : ∃ i : ℕ, ∃ (hi1 : i < x.length) (hi2 : i < y.length), x[i] ≠ y[i] := by
    by_contra h_all
    apply hne
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    by_contra hneq
    exact h_all ⟨i, hi1, hi2, hneq⟩
  rcases hex_idx with ⟨i, hi1, hi2, hxy⟩
  refine ⟨fun a ↦ decide (a = x[i]), fun heq ↦ ?_⟩
  have hget := congrArg (fun l : List Bool ↦ l[i]?) heq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq, decide_true,
    decide_eq_false_iff_not.mpr (Ne.symm hxy)] at hget
  exact Bool.noConfusion hget

private theorem exists_forallSep_of_length_eq_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      Fintype.card σ ≤ 2 * x.length ∧ ForallSeparates M x y := by
  obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
  have hmap_len : (x.map f).length = (y.map f).length := by simp [hlen]
  obtain ⟨m, hm, b, _, hm2n, hsep⟩ := exists_hornerDFA_forallSeparates_of_ne hmap_len hmap_ne
  refine ⟨Fin m, inferInstance, (hornerDFA b m hm).comap f, ?_, ?_⟩
  · simpa [Fintype.card_fin] using hm2n
  · exact (forallSeparates_comap_iff f (hornerDFA b m hm) x y).mpr hsep

theorem forallSepDist_le_hornerSepDist_of_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    forallSepDist x y ≤ hornerSepDist x.length := by
  obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
  have hmap_len : (x.map f).length = (y.map f).length := by simp [hlen]
  obtain ⟨m, hm, b, _, _, hsep⟩ := exists_hornerDFA_forallSeparates_of_ne hmap_len hmap_ne
  have hle_map := forallSepDist_map_le f ⟨Fin m, inferInstance, hornerDFA b m hm, hsep⟩
  have hle_hd := forallSepDist_le_hornerDist_of_ne hmap_len hmap_ne
  have hle_hs := hornerDist_le_hornerSepDist hmap_len hmap_ne
  simp only [List.length_map] at hle_hs
  exact hle_map.trans (hle_hd.trans hle_hs)

theorem maxForallSepDist_le_hornerSepDist (α : Type*) (n : ℕ) :
    maxForallSepDist α n ≤ hornerSepDist n := by
  by_cases hne : {m : ℕ | ∃ x y : List α,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty
  · refine maxForallSepDist_le hne fun x y hx hy hxy ↦ ?_
    rw [← hx]
    exact forallSepDist_le_hornerSepDist_of_ne (hx.trans hy.symm) hxy
  · rw [maxForallSepDist_eq_zero_of_not_nonempty hne]
    exact Nat.zero_le _

/-- Independence of alphabet size: for any nontrivial alphabet `α`, `maxForallSepDist α n` equals
the binary universal-start separation distance `maxForallSepDist Bool n`. -/
theorem maxForallSepDist_eq_bool (α : Type*) [Nontrivial α] (n : ℕ) :
    maxForallSepDist α n = maxForallSepDist Bool n := by
  by_cases hn : 1 ≤ n
  · have hbdd_bool : BddAbove {m : ℕ | ∃ x y : List Bool,
        x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m} := by
      refine ⟨2 * n, ?_⟩
      rintro m ⟨s, t, hs, ht, hst, rfl⟩
      exact (forallSepDist_le_hornerSepDist_of_ne (hs.trans ht.symm) hst).trans
        (by rw [hs]; exact hornerSepDist_le_two_mul n)
    have hbdd_α : BddAbove {m : ℕ | ∃ x y : List α,
        x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m} := by
      refine ⟨2 * n, ?_⟩
      rintro m ⟨x, y, hx, hy, hxy, rfl⟩
      exact (forallSepDist_le_hornerSepDist_of_ne (hx.trans hy.symm) hxy).trans
        (by rw [hx]; exact hornerSepDist_le_two_mul n)
    have hne_bool : {m : ℕ | ∃ x y : List Bool,
        x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty := by
      refine ⟨forallSepDist (List.replicate n false) (List.replicate n true),
        List.replicate n false, List.replicate n true, List.length_replicate, List.length_replicate,
        ?_, rfl⟩
      intro heq
      have h0 := congrArg (fun l : List Bool ↦ l[0]?) heq
      cases n with
      | zero => omega
      | succ k => simp at h0
    obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
    have hne_α : {m : ℕ | ∃ x y : List α,
        x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty := by
      refine ⟨forallSepDist (List.replicate n a₀) (List.replicate n a₁),
        List.replicate n a₀, List.replicate n a₁, List.length_replicate, List.length_replicate,
        ?_, rfl⟩
      intro heq
      have h0 := congrArg (fun l : List α ↦ l[0]?) heq
      cases n with
      | zero => omega
      | succ k => simp [ha] at h0
    refine le_antisymm ?_ ?_
    · refine maxForallSepDist_le hne_α fun x y hx hy hxy ↦ ?_
      obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne (hx.trans hy.symm) hxy
      obtain ⟨σ, inst, M, _, hM⟩ :=
        exists_forallSep_of_length_eq_ne (by simp [hx, hy] : (x.map f).length = (y.map f).length)
          hmap_ne
      exact (forallSepDist_map_le f ⟨σ, inst, M, hM⟩).trans
        (le_maxForallSepDist (by simp [hx]) (by simp [hy]) hmap_ne hbdd_bool)
    · refine maxForallSepDist_le hne_bool fun s t hs ht hst ↦ ?_
      let g : Bool → α := fun b ↦ if b then a₁ else a₀
      have hg_inj : Function.Injective g := by
        intro b₁ b₂ hb
        cases b₁ <;> cases b₂ <;> simp_all [g, ha.symm]
      have hmap_ne : s.map g ≠ t.map g := fun heq ↦ hst (List.map_injective_iff.mpr hg_inj heq)
      obtain ⟨σ, inst, M, _, hM⟩ :=
        exists_forallSep_of_length_eq_ne (by simp [hs, ht] : (s.map g).length = (t.map g).length)
          hmap_ne
      exact (forallSepDist_map_le g ⟨σ, inst, M, hM⟩).trans
        (le_maxForallSepDist (by simp [hs]) (by simp [ht]) hmap_ne hbdd_α)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [maxForallSepDist_zero, maxForallSepDist_zero]

end AlphabetIndependence

section LowerBound

/-- Quantitative lower bound $D_H(n) \ge c \sqrt{n / \ln n}$ for $n \ge 2$. -/
theorem hornerSepDist_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (hornerSepDist n : ℝ) := by
  refine ⟨Real.sqrt (4 * Real.log 2 / 27),
    Real.sqrt_pos.mpr (by positivity [Real.log_pos one_lt_two]), fun n hn ↦ ?_⟩
  set M := hornerSepDist n
  have hM2 : 2 ≤ M := two_le_hornerSepDist (by omega)
  have hM2n : M ≤ 2 * n := hornerSepDist_le_two_mul n
  let sig : (Fin n → Bool) → (Fin (M + 1) → Fin (M + 1) → Fin (M + 1)) :=
    fun f m b ↦
      if hm : 2 ≤ m.val ∧ b.val < m.val then
        ⟨(((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) % (m.val : ℤ)).toNat, by
          have hm_pos : (0 : ℤ) < m.val := by omega
          have hlt := Int.emod_lt_of_pos ((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) hm_pos
          have hnonneg : 0 ≤ ((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) % (m.val : ℤ) :=
            Int.emod_nonneg _ hm_pos.ne'
          have htoNat : (((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) % (m.val : ℤ)).toNat <
              m.val := by
            omega
          exact htoNat.trans m.isLt⟩
      else ⟨0, Nat.succ_pos M⟩
  have hsig_inj : Function.Injective sig := by
    intro f g hfg
    by_contra hne_fg
    have hne_list : List.ofFn f ≠ List.ofFn g :=
      fun heq ↦ hne_fg (List.ofFn_injective heq)
    have hlen_f : (List.ofFn f).length = n := List.length_ofFn
    have hlen_g : (List.ofFn g).length = n := List.length_ofFn
    have hlen_eq : (List.ofFn f).length = (List.ofFn g).length := hlen_f.trans hlen_g.symm
    obtain ⟨hm, b, hbm, hsep⟩ := hornerDist_spec hlen_eq hne_list
    have hd2 : 2 ≤ hornerDist (List.ofFn f) (List.ofFn g) := two_le_hornerDist hlen_eq hne_list
    have hdM : hornerDist (List.ofFn f) (List.ofFn g) ≤ M := by
      simpa [M, hlen_f] using hornerDist_le_hornerSepDist hlen_eq hne_list
    let mFin : Fin (M + 1) := ⟨hornerDist (List.ofFn f) (List.ofFn g), by omega⟩
    let bFin : Fin (M + 1) := ⟨b, by omega⟩
    have hpt := congrArg (fun k ↦ k mFin bFin) hfg
    have hm_cond : 2 ≤ mFin.val ∧ bFin.val < mFin.val := ⟨hd2, hbm⟩
    simp only [sig, hm_cond, Fin.ext_iff] at hpt
    have hmod : (binaryPoly (List.ofFn f)).eval (b : ℤ) % (mFin.val : ℤ) =
        (binaryPoly (List.ofFn g)).eval (b : ℤ) % (mFin.val : ℤ) := by
      have hm_pos : (0 : ℤ) < mFin.val := by exact_mod_cast hm
      have h1 := Int.emod_nonneg ((binaryPoly (List.ofFn f)).eval (b : ℤ)) hm_pos.ne'
      have h2 := Int.emod_nonneg ((binaryPoly (List.ofFn g)).eval (b : ℤ)) hm_pos.ne'
      have hptz : (((binaryPoly (List.ofFn f)).eval (b : ℤ) % (mFin.val : ℤ)).toNat : ℤ) =
          (((binaryPoly (List.ofFn g)).eval (b : ℤ) % (mFin.val : ℤ)).toNat : ℤ) :=
        congrArg ((↑) : ℕ → ℤ) hpt
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hptz
      exact hptz
    rw [hornerDFA_existsSeparates_iff b mFin.val hm hlen_eq] at hsep
    exact hsep hmod
  have hcard : 2 ^ n ≤ (M + 1) ^ ((M + 1) * (M + 1)) := by
    have hle := Fintype.card_le_of_injective sig hsig_inj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.pow_mul] using hle
  have hcard_real : (2 : ℝ) ^ n ≤ ((M : ℝ) + 1) ^ ((M + 1) * (M + 1)) := by
    exact_mod_cast hcard
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_card : (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1) := by
    have h1 := Real.log_le_log (by positivity) hcard_real
    rw [Real.log_pow, Real.log_pow] at h1
    simpa [sq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using h1
  have hM1_le_3M : (M : ℝ) + 1 ≤ 3 / 2 * (M : ℝ) := by
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hlog_M1 : Real.log ((M : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) := by
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hM1_le_n3 : (M : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
      have hM2nr : (M : ℝ) ≤ 2 * n := by exact_mod_cast hM2n
      have hn2sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcube : 2 * (n : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by nlinarith
      linarith
    calc Real.log ((M : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hM1_le_n3
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hineq : (n : ℝ) * Real.log 2 ≤ (27 / 4 : ℝ) * (M : ℝ) ^ 2 * Real.log (n : ℝ) := by
    calc (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1) := hlog_card
      _ ≤ (3 / 2 * (M : ℝ)) ^ 2 * (3 * Real.log (n : ℝ)) := by
          gcongr
          exact Real.log_nonneg (by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM2])
      _ = (27 / 4 : ℝ) * (M : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
  have hM_sq : (4 * Real.log 2 / 27) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (M : ℝ) ^ 2 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith
  calc Real.sqrt (4 * Real.log 2 / 27) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
      = Real.sqrt ((4 * Real.log 2 / 27) * ((n : ℝ) / Real.log (n : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt hM_sq
    _ = (M : ℝ) := Real.sqrt_sq (Nat.cast_nonneg M)

/-- Counting lower bound $D_H(n) \in \Omega(\sqrt{n / \log_2 n})$ as $n \to \infty$. -/
theorem hornerSepDist_isBigOmega :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := hornerSepDist_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (Real.sqrt (Real.log 2) / c) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb_eq : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hsqrt_eq : Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [hlogb_eq, div_div_eq_mul_div, mul_comm (n : ℝ) (Real.log 2), mul_div_assoc,
      Real.sqrt_mul hlog2_pos.le]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    hsqrt_eq]
  have h1 := hbound n hn
  calc Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
      = (Real.sqrt (Real.log 2) / c) * (c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
        field_simp [hc.ne']
    _ ≤ (Real.sqrt (Real.log 2) / c) * (hornerSepDist n : ℝ) := by gcongr

end LowerBound

section VanishingPolynomials

/-- A polynomial `P : ℤ[X]` vanishes modulo `m` if `m ∣ P.eval x` for all `x : ℤ`. -/
def VanishesMod (P : ℤ[X]) (m : ℕ) : Prop :=
  ∀ x : ℤ, (m : ℤ) ∣ P.eval x

theorem vanishesMod_iff (P : ℤ[X]) (m : ℕ) :
    VanishesMod P m ↔ ∀ x : ℤ, (m : ℤ) ∣ P.eval x :=
  Iff.rfl

theorem vanishesMod_iff_zmod (P : ℤ[X]) (m : ℕ) :
    VanishesMod P m ↔ ∀ x : ZMod m, (P.map (Int.castRingHom (ZMod m))).eval x = 0 := by
  constructor
  · intro h x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have hxz : Int.castRingHom (ZMod m) z = (z : ZMod m) := rfl
    rw [← hxz, Polynomial.eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval z) m).mpr (h z)
  · intro h x
    have hx := h (x : ZMod m)
    have hxz : Int.castRingHom (ZMod m) x = (x : ZMod m) := rfl
    rw [← hxz, Polynomial.eval_map_apply] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval x) m).mp hx

private theorem X_pow_sub_X_vanishesMod_prime {p : ℕ} (hp : p.Prime) :
    VanishesMod (X ^ p - X : ℤ[X]) p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [vanishesMod_iff_zmod]
  intro x
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_pow, eval_X,
    ZMod.pow_card, sub_self]

private theorem monic_X_pow_sub_X {p : ℕ} (hp : 2 ≤ p) :
    (X ^ p - X : ℤ[X]).Monic := by
  refine monic_X_pow p |>.sub_of_left ?_
  rw [degree_X_pow, degree_X]
  exact_mod_cast (by omega : 1 < p)

private theorem natDegree_X_pow_sub_X {p : ℕ} (hp : 2 ≤ p) :
    (X ^ p - X : ℤ[X]).natDegree = p := by
  have hlt : (X : ℤ[X]).degree < (X ^ p : ℤ[X]).degree := by
    rw [degree_X_pow, degree_X]
    exact_mod_cast (by omega : 1 < p)
  rw [sub_eq_add_neg, add_comm, natDegree_add_eq_right_of_degree_lt (by simpa using hlt),
    natDegree_X_pow]

private theorem coeff_X_pow_mul_eq (p : ℕ) (Q : ℤ[X]) (m : ℕ) :
    ((X ^ p : ℤ[X]) * Q).coeff m = if p ≤ m then Q.coeff (m - p) else 0 := by
  rw [coeff_mul]
  by_cases hpm : p ≤ m
  · simp only [hpm, ↓reduceIte]
    have hmem : (p, m - p) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hpm)
    rw [Finset.sum_eq_single (p, m - p)]
    · simp
    · intro x hx hne
      have hxp : x.1 ≠ p := by
        intro h1
        apply hne
        ext
        · exact h1
        · have hxsum := Finset.mem_antidiagonal.mp hx
          omega
      simp [coeff_X_pow, hxp]
    · intro habs
      exact (habs hmem).elim
  · simp only [hpm, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxsum := Finset.mem_antidiagonal.mp hx
    have hxp : x.1 ≠ p := by omega
    simp [coeff_X_pow, hxp]

private theorem coeff_X_pow_sub_X_mul (p : ℕ) (Q : ℤ[X]) (m : ℕ) :
    ((X ^ p - X : ℤ[X]) * Q).coeff m =
      (if p ≤ m then Q.coeff (m - p) else 0) - (if 1 ≤ m then Q.coeff (m - 1) else 0) := by
  rw [sub_mul, coeff_sub, coeff_X_pow_mul_eq]
  congr 1
  simpa using coeff_X_pow_mul_eq 1 Q m

private theorem coeff_mul_shift_telescoping (P Q : ℤ[X]) (p : ℕ)
    (hrec : ∀ k : ℕ, Q.coeff k = Q.coeff (k + (p - 1)) + P.coeff (k + p)) :
    ∀ t k : ℕ, Q.coeff k =
      Q.coeff (k + t * (p - 1)) + ∑ i ∈ Finset.range t, P.coeff (k + p + i * (p - 1)) := by
  intro t
  induction t with
  | zero => intro k; simp
  | succ t ih =>
    intro k
    rw [ih k, hrec (k + t * (p - 1)), Finset.sum_range_succ]
    have hstep : k + (t + 1) * (p - 1) = k + t * (p - 1) + (p - 1) := by ring
    have hstep2 : k + t * (p - 1) + p = k + p + t * (p - 1) := by ring
    rw [hstep, hstep2]
    ring

/-- Let $P(x) \in \mathbb{Z}[X]$ have degree at most `n` and coefficients in `{-1, 0, 1}`, and let
`p ≥ 1 + √n` be prime. Then `P` vanishes identically modulo `p` if and only if `(X ^ p - X) ∣ P`
in `ℤ[X]`. -/
theorem vanishesMod_prime_iff_X_pow_sub_X_dvd {P : ℤ[X]} {n p : ℕ} (hp : p.Prime)
    (hdeg : P.natDegree ≤ n) (hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1)
    (hp_ge : 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ)) :
    VanishesMod P p ↔ (X ^ p - X : ℤ[X]) ∣ P := by
  constructor
  · intro hvan
    have hp2 : 2 ≤ p := hp.two_le
    set D : ℤ[X] := X ^ p - X
    have hD_monic : D.Monic := monic_X_pow_sub_X hp2
    have hD_deg : D.natDegree = p := natDegree_X_pow_sub_X hp2
    set Q : ℤ[X] := P /ₘ D
    set R : ℤ[X] := P %ₘ D
    have hdiv : R + D * Q = P := modByMonic_add_div P D
    have hR_deg_lt : R.degree < D.degree := degree_modByMonic_lt P hD_monic
    have hR_natDeg : R.natDegree < p := by
      by_cases hR0 : R = 0
      · simpa [hR0] using hp.pos
      · have h1 : R.degree < (p : WithBot ℕ) := by
          rw [degree_eq_natDegree hD_monic.ne_zero, hD_deg] at hR_deg_lt
          exact hR_deg_lt
        rw [degree_eq_natDegree hR0] at h1
        exact_mod_cast h1
    have hR_van : VanishesMod R p := by
      rw [vanishesMod_iff] at hvan ⊢
      intro x
      have hRx : R.eval x = P.eval x - (D.eval x) * (Q.eval x) := by
        have h := congrArg (eval x) hdiv
        simp only [eval_add, eval_mul] at h
        linarith
      rw [hRx]
      have hD_van := X_pow_sub_X_vanishesMod_prime hp
      rw [vanishesMod_iff] at hD_van
      exact dvd_sub (hvan x) (dvd_mul_of_dvd_left (hD_van x) _)
    have hR_dvd : ∀ j : ℕ, (p : ℤ) ∣ R.coeff j := by
      have hfact : Fact p.Prime := ⟨hp⟩
      set Rbar : (ZMod p)[X] := R.map (Int.castRingHom (ZMod p))
      have hRbar0 : Rbar = 0 := by
        by_contra hne
        have h_all : ∀ x : ZMod p, Rbar.eval x = 0 := (vanishesMod_iff_zmod R p).mp hR_van
        have hp_le : p ≤ Rbar.roots.card := by
          have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Rbar.roots.toFinset := fun x _ ↦
            Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (h_all x))
          calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
            _ = (Finset.univ : Finset (ZMod p)).card := rfl
            _ ≤ Rbar.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ Rbar.roots.card := Multiset.toFinset_card_le _
        have hdeg_le : Rbar.roots.card ≤ Rbar.natDegree := card_roots' Rbar
        have hdeg_R : Rbar.natDegree ≤ R.natDegree := natDegree_map_le
        omega
      intro j
      have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff j) hRbar0
      rw [coeff_map, coeff_zero] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff j) p).mp hc
    have hsq : n ≤ (p - 1) ^ 2 := by
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have h1 : (n : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
        calc (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
          _ ≤ ((p : ℝ) - 1) ^ 2 := by gcongr
      exact_mod_cast (by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
        simpa [Nat.cast_sub (by omega : 1 ≤ p)] using h1 : (n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2)
    have hR_abs_lt : ∀ j : ℕ, |R.coeff j| < (p : ℤ) := by
      intro j
      by_cases hjp : p ≤ j
      · have hRj0 : R.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_le hjp)
        rw [hRj0, abs_zero]
        exact_mod_cast hp.pos
      · by_cases hj0 : j = 0
        · subst hj0
          have h0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hdiv
          rw [coeff_add, coeff_X_pow_sub_X_mul p Q 0] at h0
          have hp0_ne : ¬ p ≤ 0 := by omega
          have h10_ne : ¬ 1 ≤ 0 := by omega
          simp only [hp0_ne, h10_ne, ↓reduceIte, sub_zero, add_zero] at h0
          rw [h0]
          exact (hcoeff 0).trans_lt (by exact_mod_cast hp2)
        · have hj1 : 1 ≤ j := by omega
          by_cases hQ0 : Q = 0
          · have hRP : R = P := by simpa [hQ0] using hdiv
            rw [hRP]
            exact (hcoeff j).trans_lt (by exact_mod_cast hp2)
          · have hQ_deg : p + Q.natDegree ≤ n := by
              have hDQ_ne : D * Q ≠ 0 := by
                rw [mul_comm]
                exact hD_monic.mul_left_ne_zero hQ0
              have hDQ_deg : (D * Q).natDegree = p + Q.natDegree := by
                rw [hD_monic.natDegree_mul' hQ0, hD_deg]
              have hR_lt_DQ : R.degree < (D * Q).degree := by
                refine hR_deg_lt.trans_le ?_
                rw [degree_eq_natDegree hDQ_ne, hDQ_deg, degree_eq_natDegree hD_monic.ne_zero,
                  hD_deg]
                exact_mod_cast Nat.le_add_right p Q.natDegree
              have hP_deg : P.natDegree = (D * Q).natDegree := by
                rw [← hdiv, add_comm, natDegree_add_eq_left_of_degree_lt hR_lt_DQ]
              omega
            have hrec : ∀ k : ℕ, Q.coeff k = Q.coeff (k + (p - 1)) + P.coeff (k + p) := by
              intro k
              have hkp := congrArg (fun f : ℤ[X] ↦ f.coeff (k + p)) hdiv
              have hRkp : R.coeff (k + p) = 0 :=
                coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_le (by omega))
              rw [coeff_add, hRkp, zero_add, coeff_X_pow_sub_X_mul p Q (k + p)] at hkp
              have h1 : p ≤ k + p := by omega
              have h2 : 1 ≤ k + p := by omega
              have hsub : k + p - 1 = k + (p - 1) := by omega
              simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, hsub] at hkp
              linarith
            have hQ_formula : ∀ k : ℕ,
                Q.coeff k = ∑ i ∈ Finset.range (n + 1), P.coeff (k + p + i * (p - 1)) := by
              intro k
              have htel := coeff_mul_shift_telescoping P Q p hrec (n + 1) k
              have hQ_tail : Q.coeff (k + (n + 1) * (p - 1)) = 0 := by
                refine coeff_eq_zero_of_natDegree_lt ?_
                have hp1 : 1 ≤ p - 1 := by omega
                have hn1 : n + 1 ≤ (n + 1) * (p - 1) := Nat.le_mul_of_pos_right _ hp1
                omega
              rw [hQ_tail, zero_add] at htel
              exact htel
            have hR_eq_P_add_Q : R.coeff j = P.coeff j + Q.coeff (j - 1) := by
              have hj := congrArg (fun f : ℤ[X] ↦ f.coeff j) hdiv
              rw [coeff_add, coeff_X_pow_sub_X_mul p Q j] at hj
              simp only [show ¬ p ≤ j by omega, hj1, ↓reduceIte, zero_sub] at hj
              linarith
            have hR_sum : R.coeff j =
                ∑ i ∈ Finset.range (n + 2), P.coeff (j + i * (p - 1)) := by
              rw [hR_eq_P_add_Q, hQ_formula (j - 1)]
              symm
              rw [Finset.sum_range_succ']
              simp only [zero_mul, add_zero]
              rw [add_comm _ (P.coeff j)]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hidx : j + (i + 1) * (p - 1) = j - 1 + p + i * (p - 1) := by
                rw [add_mul, one_mul]
                omega
              rw [hidx]
            have hterm_zero : ∀ i : ℕ, p - 1 ≤ i → P.coeff (j + i * (p - 1)) = 0 := by
              intro i hi
              refine coeff_eq_zero_of_natDegree_lt ?_
              have hsq' : n ≤ (p - 1) * (p - 1) := by simpa [sq] using hsq
              have hmul : (p - 1) * (p - 1) ≤ i * (p - 1) := Nat.mul_le_mul_right _ hi
              omega
            have hsum_le : |R.coeff j| ≤ (p : ℤ) - 1 := by
              rw [hR_sum]
              by_cases hnp : n + 2 ≤ p - 1
              · calc |∑ i ∈ Finset.range (n + 2), P.coeff (j + i * (p - 1))|
                    ≤ ∑ i ∈ Finset.range (n + 2), |P.coeff (j + i * (p - 1))| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _ ∈ Finset.range (n + 2), (1 : ℤ) :=
                      Finset.sum_le_sum fun i _ ↦ hcoeff _
                  _ = ((n + 2 : ℕ) : ℤ) := by simp
                  _ ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hnp
                  _ = (p : ℤ) - 1 := by omega
              · have hsub : p - 1 ≤ n + 2 := by omega
                have hsplit : ∑ i ∈ Finset.range (n + 2), P.coeff (j + i * (p - 1)) =
                    ∑ i ∈ Finset.range (p - 1), P.coeff (j + i * (p - 1)) := by
                  rw [← Finset.sum_subset (Finset.range_mono hsub)]
                  intro i hi hnot
                  rw [Finset.mem_range] at hnot
                  exact hterm_zero i (by omega)
                rw [hsplit]
                calc |∑ i ∈ Finset.range (p - 1), P.coeff (j + i * (p - 1))|
                    ≤ ∑ i ∈ Finset.range (p - 1), |P.coeff (j + i * (p - 1))| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _ ∈ Finset.range (p - 1), (1 : ℤ) :=
                      Finset.sum_le_sum fun i _ ↦ hcoeff _
                  _ = ((p - 1 : ℕ) : ℤ) := by simp
                  _ = (p : ℤ) - 1 := by omega
            linarith
    have hR0 : R = 0 := by
      ext j
      obtain ⟨k, hk⟩ := hR_dvd j
      have habs := hR_abs_lt j
      have hk0 : k = 0 := by
        by_contra hne
        have hk_ge : 1 ≤ |k| := Int.one_le_abs hne
        have hmul : (p : ℤ) ≤ |R.coeff j| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hp.pos : (0 : ℤ) < p)]
          exact le_mul_of_one_le_right (by positivity) hk_ge
        linarith
      simp [hk, hk0]
    rw [hR0, zero_add] at hdiv
    exact ⟨Q, hdiv.symm⟩
  · rintro ⟨Q, rfl⟩
    rw [vanishesMod_iff]
    intro x
    rw [eval_mul]
    have hD_van := X_pow_sub_X_vanishesMod_prime hp
    rw [vanishesMod_iff] at hD_van
    exact dvd_mul_of_dvd_left (hD_van x) _

/-- Cyclotomic degree-sum inequality: if a nonzero `P : ℤ[X]` has degree at most `n`,
coefficients in `{-1, 0, 1}`, and vanishes modulo every prime `p ∈ S` with `p ≥ 1 + √n`,
then `∑ p ∈ S, φ (p - 1) ≤ P.natDegree`. -/
theorem sum_totient_le_natDegree_of_vanishesMod {P : ℤ[X]} {n : ℕ} (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ n) (hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1) (S : Finset ℕ)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ))
    (hS_van : ∀ p ∈ S, VanishesMod P p) :
    ∑ p ∈ S, Nat.totient (p - 1) ≤ P.natDegree := by
  set Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPq_ne : Pq ≠ 0 := by
    intro h0
    apply hP
    ext j
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff j) h0
    rw [coeff_map, coeff_zero] at hc
    exact Int.cast_eq_zero.mp hc
  have h_dvd_each : ∀ p ∈ S, cyclotomic (p - 1) ℚ ∣ Pq := by
    intro p hp
    have hdvd_int : (X ^ p - X : ℤ[X]) ∣ P :=
      (vanishesMod_prime_iff_X_pow_sub_X_dvd (hS_prime p hp) hdeg hcoeff (hS_ge p hp)).mp
        (hS_van p hp)
    have hdvd_rat : (X ^ p - X : ℚ[X]) ∣ Pq := by
      have hmap := map_dvd (Int.castRingHom ℚ) hdvd_int
      simpa [Pq] using hmap
    have hp1 : 1 ≤ p := (hS_prime p hp).one_lt.le
    have hX_dvd : (X ^ (p - 1) - 1 : ℚ[X]) ∣ (X ^ p - X : ℚ[X]) := by
      refine ⟨X, ?_⟩
      have hpow : (X : ℚ[X]) ^ (p - 1) * X = X ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [sub_mul, one_mul, hpow]
    have hcyc_dvd : cyclotomic (p - 1) ℚ ∣ (X ^ (p - 1) - 1 : ℚ[X]) :=
      cyclotomic.dvd_X_pow_sub_one (p - 1) ℚ
    exact hcyc_dvd.trans (hX_dvd.trans hdvd_rat)
  have hcop : (S : Set ℕ).Pairwise fun p q ↦
      IsCoprime (cyclotomic (p - 1) ℚ) (cyclotomic (q - 1) ℚ) := by
    intro p hp q hq hpq
    have hp2 : 2 ≤ p := (hS_prime p hp).two_le
    have hq2 : 2 ≤ q := (hS_prime q hq).two_le
    exact cyclotomic.isCoprime_rat (by omega)
  have hprod_dvd : (∏ p ∈ S, cyclotomic (p - 1) ℚ) ∣ Pq :=
    Finset.prod_dvd_of_coprime hcop h_dvd_each
  have hdeg_prod : (∏ p ∈ S, cyclotomic (p - 1) ℚ).natDegree = ∑ p ∈ S, Nat.totient (p - 1) := by
    rw [natDegree_prod _ _ (by intro p _; exact cyclotomic_ne_zero (p - 1) ℚ)]
    refine Finset.sum_congr rfl fun p _ ↦ natDegree_cyclotomic (p - 1) ℚ
  have hle_Pq : (∏ p ∈ S, cyclotomic (p - 1) ℚ).natDegree ≤ Pq.natDegree :=
    natDegree_le_of_dvd hprod_dvd hPq_ne
  rw [hdeg_prod] at hle_Pq
  exact hle_Pq.trans natDegree_map_le

end VanishingPolynomials

section UpperBounds

private theorem neg_log_one_sub_le {u : ℝ} (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  have hid : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by
    field_simp [h1u.ne']
    ring
  have hrem : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
    calc u ^ 2 / (1 - u) ≤ u ^ 2 / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
      _ = 2 * u ^ 2 := by ring
  linarith

private theorem prod_Icc_one_eq_factorial (N : ℕ) :
    ∏ m ∈ Finset.Icc 1 N, m = Nat.factorial N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), ih, mul_comm]

private theorem factorial_le_pow_self (N : ℕ) : Nat.factorial N ≤ N ^ N := by
  rw [← prod_Icc_one_eq_factorial]
  calc ∏ m ∈ Finset.Icc 1 N, m ≤ ∏ _ ∈ Finset.Icc 1 N, N := by
        gcongr with m hm
        exact (Finset.mem_Icc.mp hm).2
    _ = N ^ N := by simp

private theorem pow_div_dvd_factorial (N p : ℕ) (hp : p.Prime) :
    p ^ (N / p) ∣ Nat.factorial N := by
  have hp_pos : 0 < p := hp.pos
  have hpow : p ^ (N / p) ∣ ∏ j ∈ Finset.Icc 1 (N / p), (j * p) := by
    calc p ^ (N / p) = ∏ _ ∈ Finset.Icc 1 (N / p), p := by simp
      _ ∣ ∏ j ∈ Finset.Icc 1 (N / p), (j * p) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ dvd_mul_left p j
  have himg : Finset.image (fun j ↦ j * p) (Finset.Icc 1 (N / p)) ⊆ Finset.Icc 1 N := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨Nat.mul_pos hj.1 hp_pos, (Nat.mul_le_mul_right p hj.2).trans
      (Nat.div_mul_le_self N p)⟩
  have hdvd_fac : (∏ j ∈ Finset.Icc 1 (N / p), (j * p)) ∣ Nat.factorial N := by
    calc (∏ j ∈ Finset.Icc 1 (N / p), (j * p))
        = ∏ m ∈ Finset.image (fun j ↦ j * p) (Finset.Icc 1 (N / p)), m :=
          (Finset.prod_image (f := id)
            (fun a _ b _ hab ↦ mul_right_cancel₀ hp_pos.ne' hab)).symm
      _ ∣ ∏ m ∈ Finset.Icc 1 N, m := Finset.prod_dvd_prod_of_subset _ _ id himg
      _ = Nat.factorial N := prod_Icc_one_eq_factorial N
  exact hpow.trans hdvd_fac

private theorem nat_finset_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun a b ↦ Nat.Coprime (f a) (f b)))
    (hdvd : ∀ x ∈ s, f x ∣ n) : (∏ x ∈ s, f x) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx ↦ hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) (fun h ↦ ha (h ▸ hx))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.subset_insert a s)) fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx))

private theorem sum_primesLE_log_div_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) ≤ Real.log N + Real.log 4 := by
  have hprod_dvd : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ∣ Nat.factorial N := by
    refine nat_finset_prod_dvd_of_coprime ?_ fun p hp ↦
      pow_div_dvd_factorial N p (Nat.prime_of_mem_primesLE hp)
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq).pow _ _
  have hprod_le : (∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p)) ≤ (N : ℝ) ^ N := by
    have h1 : ∏ p ∈ Nat.primesLE N, p ^ (N / p) ≤ Nat.factorial N :=
      Nat.le_of_dvd (Nat.factorial_pos N) hprod_dvd
    have h2 : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ≤ N ^ N := h1.trans (factorial_le_pow_self N)
    exact_mod_cast h2
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) _
  have hlog_le : ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p ≤ (N : ℝ) * Real.log N := by
    have h1 := Real.log_le_log hprod_pos hprod_le
    rw [Real.log_prod (fun p hp ↦ pow_ne_zero _
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)),
      Real.log_pow] at h1
    simpa [Real.log_pow] using h1
  have hfloor_ge : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) -
      Chebyshev.theta N ≤ ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hp_posr : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pos)
    have hlt_nat : N < N / p * p + p := Nat.lt_div_mul_add hp_pos
    have hlt_real : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hlt_nat
    have hlt_real' : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by linarith
    have hdiv_le : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have : (N : ℝ) / (p : ℝ) < ((N / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_posr).mpr hlt_real'
      linarith
    calc (N : ℝ) * (Real.log p / p) - Real.log p
        = ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log p := mul_le_mul_of_nonneg_right hdiv_le hlogp
  have htheta : Chebyshev.theta N ≤ Real.log 4 * N := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hmul_le : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤
      (N : ℝ) * (Real.log N + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hmul_le hN_pos

private theorem sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private theorem abel_summation_Ico (S w : ℕ → ℝ) (hS1 : S 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Ico 2 (N + 1), (S j - S (j - 1)) * w j =
      S N * w N + ∑ j ∈ Finset.Ico 2 N, S j * (w j - w (j + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [hS1]
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top (by omega),
      Nat.add_sub_cancel]
    ring

private theorem sum_primesLE_one_div_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ ≤
      Real.log (Real.log N) + (1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2)) := by
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)
  let w : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ))⁻¹
  have hS1 : S 1 = 0 := by simp [S, Nat.primesLE]
  have hS_step : ∀ j : ℕ, 2 ≤ j →
      (if j.Prime then (j : ℝ)⁻¹ else 0) = (S j - S (j - 1)) * w j := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := by positivity
    have hj_log : Real.log (j : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hj)).ne'
    have hsplit : Nat.primesLE j =
        if j.Prime then insert j (Nat.primesLE (j - 1)) else Nat.primesLE (j - 1) := by
      ext p
      by_cases hp : j.Prime
      · simp only [hp, ↓reduceIte, Finset.mem_insert, Nat.mem_primesLE]
        constructor
        · rintro ⟨hle, hpp⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, hpp⟩
        · rintro (rfl | ⟨hle, hpp⟩)
          · exact ⟨le_rfl, hp⟩
          · exact ⟨by omega, hpp⟩
      · simp only [hp, ↓reduceIte, Nat.mem_primesLE]
        constructor
        · rintro ⟨hle, hpp⟩
          have hne : p ≠ j := by rintro rfl; exact hp hpp
          exact ⟨by omega, hpp⟩
        · rintro ⟨hle, hpp⟩
          exact ⟨by omega, hpp⟩
    have hdiff : S j - S (j - 1) = if j.Prime then Real.log j / (j : ℝ) else 0 := by
      simp only [S]
      rw [hsplit]
      split_ifs with hp
      · have hnot : j ∉ Nat.primesLE (j - 1) := by
          rw [Nat.mem_primesLE]
          omega
        rw [Finset.sum_insert hnot]
        ring
      · ring
    rw [hdiff]
    split_ifs
    · simp only [w]
      field_simp [hj_log]
    · simp
  have hsum_eq : ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ =
      ∑ j ∈ Finset.Ico 2 (N + 1), (S j - S (j - 1)) * w j := by
    have h1 : ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ =
        ∑ j ∈ Finset.Ico 2 (N + 1), (if j.Prime then (j : ℝ)⁻¹ else 0) := by
      have hsub : Nat.primesLE N = (Finset.Ico 2 (N + 1)).filter Nat.Prime := by
        ext p
        rw [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h ↦ ⟨⟨h.2.two_le, Nat.lt_succ_of_le h.1⟩, h.2⟩,
          fun h ↦ ⟨Nat.le_of_lt_succ h.1.2, h.2⟩⟩
      rw [hsub, Finset.sum_filter]
    rw [h1]
    refine Finset.sum_congr rfl fun j hj ↦ hS_step j (Finset.mem_Ico.mp hj).1
  rw [hsum_eq, abel_summation_Ico S w hS1 hN]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog2N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hhead : S N * w N ≤ 1 + Real.log 4 / Real.log 2 := by
    have hSN : S N ≤ Real.log N + Real.log 4 := sum_primesLE_log_div_le N hN
    calc S N * w N ≤ (Real.log N + Real.log 4) * (Real.log (N : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hSN (inv_nonneg.mpr hlogN.le)
      _ = 1 + Real.log 4 / Real.log (N : ℝ) := by field_simp [hlogN.ne']
      _ ≤ 1 + Real.log 4 / Real.log 2 := by gcongr
  have htail : ∑ j ∈ Finset.Ico 2 N, S j * (w j - w (j + 1)) ≤
      Real.log 4 / Real.log 2 + (Real.log (Real.log N) - Real.log (Real.log 2)) := by
    have hle1 : ∑ j ∈ Finset.Ico 2 N, S j * (w j - w (j + 1)) ≤
        ∑ j ∈ Finset.Ico 2 N,
          ((Real.log (j : ℝ) + Real.log 4) * (w j - w (j + 1))) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      have hlogj1 : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ j)
      have hw_diff : 0 ≤ w j - w (j + 1) :=
        sub_nonneg.mpr (inv_anti₀ hlogj hlogj1)
      exact mul_le_mul_of_nonneg_right (sum_primesLE_log_div_le j hj2) hw_diff
    have hsplit : ∑ j ∈ Finset.Ico 2 N, ((Real.log (j : ℝ) + Real.log 4) * (w j - w (j + 1))) =
        ∑ j ∈ Finset.Ico 2 N, Real.log 4 * (w j - w (j + 1)) +
        ∑ j ∈ Finset.Ico 2 N, Real.log (j : ℝ) * (w j - w (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have htelescope1 : ∑ j ∈ Finset.Ico 2 N, (w j - w (j + 1)) = w 2 - w N :=
      sum_Ico_sub_eq w hN
    have hpart1 : ∑ j ∈ Finset.Ico 2 N, Real.log 4 * (w j - w (j + 1)) ≤
        Real.log 4 / Real.log 2 := by
      rw [← Finset.mul_sum, htelescope1]
      have hwN_nonneg : 0 ≤ w N := inv_nonneg.mpr hlogN.le
      have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc Real.log 4 * (w 2 - w N) ≤ Real.log 4 * w 2 := by nlinarith
        _ = Real.log 4 / Real.log 2 := by simp [w, div_eq_mul_inv]
    have hpart2 : ∑ j ∈ Finset.Ico 2 N, Real.log (j : ℝ) * (w j - w (j + 1)) ≤
        Real.log (Real.log N) - Real.log (Real.log 2) := by
      have hstep : ∀ j : ℕ, 2 ≤ j →
          Real.log (j : ℝ) * (w j - w (j + 1)) ≤
            -(Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j + 1 : ℕ) : ℝ))) := by
        intro j hj2
        have hlj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
        have hlj1 : 0 < Real.log ((j + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlj hlj1)
        rw [Real.log_div hlj.ne' hlj1.ne'] at h1
        have heq : Real.log (j : ℝ) * (w j - w (j + 1)) =
            1 - Real.log (j : ℝ) / Real.log ((j + 1 : ℕ) : ℝ) := by
          simp only [w]
          field_simp [hlj.ne', hlj1.ne']
        linarith
      have htel2 :
          ∑ j ∈ Finset.Ico 2 N,
              (-(Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j + 1 : ℕ) : ℝ)))) =
            Real.log (Real.log N) - Real.log (Real.log 2) := by
        rw [Finset.sum_neg_distrib,
          sum_Ico_sub_eq (fun k ↦ Real.log (Real.log (k : ℝ))) hN]
        simp only [Nat.cast_ofNat]
        ring
      calc ∑ j ∈ Finset.Ico 2 N, Real.log (j : ℝ) * (w j - w (j + 1))
          ≤ ∑ j ∈ Finset.Ico 2 N,
              (-(Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j + 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_Ico.mp hj).1
        _ = Real.log (Real.log N) - Real.log (Real.log 2) := htel2
    linarith
  linarith [show Real.log 4 / Real.log 2 + Real.log 4 / Real.log 2 =
    2 * Real.log 4 / Real.log 2 by ring]

private theorem sum_primesLE_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) ^ 2 ≤ 1 := by
  have hIco : ∑ k ∈ Finset.Ico 2 (N + 2), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      push_cast
      ring
  have hsub : Nat.primesLE N ⊆ Finset.Ico 2 (N + 2) := by
    intro p hp
    rw [Finset.mem_Ico]
    exact ⟨Nat.two_le_of_mem_primesLE hp, Nat.lt_succ_of_le ((Nat.le_of_mem_primesLE hp).trans
      (Nat.le_succ N))⟩
  have hle : ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) ^ 2 ≤
      ∑ k ∈ Finset.Ico 2 (N + 2), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = (((k : ℝ) - 1) * k)⁻¹ := by
      field_simp [hk1.ne', hk0.ne']
      ring
    rw [hdiff, inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith)
  refine hle.trans ?_
  rw [hIco]
  have hnonneg : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  linarith

private theorem prod_primesLE_one_sub_inv_eq_exp (N : ℕ) :
    (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) =
      Real.exp (-(∑ p ∈ Nat.primesLE N, -Real.log (1 - (p : ℝ)⁻¹))) := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  rw [Real.exp_neg, Real.exp_log hpos, inv_inv]

private theorem exists_pos_div_log_le_prod_primesLE_one_sub_inv :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c / Real.log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹) := by
  set B : ℝ := 1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2) + 2
  refine ⟨Real.exp (-B), Real.exp_pos _, fun x hx ↦ ?_⟩
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := by positivity
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hlog_ge : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
  have hlog_le : Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ Real.log (Real.log x) :=
    Real.log_le_log (Real.log_pos (by exact_mod_cast hN2)) (Real.log_le_log hN_pos hN_le)
  have hsum1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ ≤ Real.log (Real.log x) + (B - 2) := by
    have h1 := sum_primesLE_one_div_le ⌊x⌋₊ hN2
    simp only [B]
    linarith
  have hsum2 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹) ≤
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + 2 := by
    calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
          have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hp2
          exact neg_log_one_sub_le hinv
      _ = (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) +
            2 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + 2 * 1 := by
          gcongr
          exact sum_primesLE_inv_sq_le_one ⌊x⌋₊
      _ = (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + 2 := by ring
  rw [prod_primesLE_one_sub_inv_eq_exp, div_eq_mul_inv, ← Real.exp_log hlogx, ← Real.exp_neg,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem totient_real_eq_mul_prod_factors (n : ℕ) :
    (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hq := Nat.totient_eq_mul_prod_factors n
  have hr := congrArg ((↑) : ℚ → ℝ) hq
  simpa using hr

private theorem totient_ge_large :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      c * n / Real.log (Real.log n) ≤ (Nat.totient n : ℝ) := by
  obtain ⟨c₁, hc₁, hprod⟩ := exists_pos_div_log_le_prod_primesLE_one_sub_inv
  refine ⟨c₁ / 2, by positivity, 20000, by norm_num, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_real : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < 9 := by
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ < 3 * 3 := mul_lt_mul' hexp1.le hexp1 (Real.exp_pos 1).le (by norm_num)
      _ = 9 := by norm_num
  have hexp_exp2 : Real.exp (Real.exp 2) ≤ 20000 := by
    calc Real.exp (Real.exp 2) ≤ Real.exp 9 := Real.exp_le_exp.mpr hexp2.le
      _ = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 9 := by gcongr
      _ ≤ 20000 := by norm_num
  set y : ℝ := Real.log (n : ℝ)
  have hy_ge_exp2 : Real.exp 2 ≤ y :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_exp2.trans hn_real)
  have hy_ge_two : 2 ≤ y := by
    have h2e : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    exact h2e.trans hy_ge_exp2
  have hlogy_ge_two : 2 ≤ Real.log y :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hy_ge_exp2
  have hlogy_pos : 0 < Real.log y := by linarith
  set S₁ : Finset ℕ := n.primeFactors.filter fun p ↦ (p : ℝ) ≤ y
  set S₂ : Finset ℕ := n.primeFactors.filter fun p ↦ ¬ ((p : ℝ) ≤ y)
  have hsplit : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) := by
    simpa [S₁, S₂] using (Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p ↦ (p : ℝ) ≤ y) (fun p ↦ 1 - (p : ℝ)⁻¹)).symm
  have hS₁_sub : S₁ ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hS₁_prod : c₁ / Real.log y ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) := by
    refine (hprod y hy_ge_two).trans ?_
    refine Finset.prod_le_prod_of_subset_of_le_one₀ hS₁_sub
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)))
      (fun p _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
  have hS₂_card : (S₂.card : ℝ) ≤ y / Real.log y := by
    have hS₂_sub : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
    have hdvd_pf : (∏ p ∈ S₂, p) ∣ ∏ p ∈ n.primeFactors, p := by
      rw [← Finset.prod_sdiff hS₂_sub]
      exact dvd_mul_left _ _
    have hdvd : (∏ p ∈ S₂, p) ∣ n := hdvd_pf.trans (Nat.prod_primeFactors_dvd n)
    have hprod_le_n : (∏ p ∈ S₂, (p : ℝ)) ≤ n := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn_pos hdvd)
    have hy_pow_le : y ^ S₂.card ≤ ∏ p ∈ S₂, (p : ℝ) := by
      calc y ^ S₂.card = ∏ _ ∈ S₂, y := by simp
        _ ≤ ∏ p ∈ S₂, (p : ℝ) := by
          gcongr with p hp
          rw [Finset.mem_filter] at hp
          exact le_of_not_ge hp.2
    have hpow_le_n : y ^ S₂.card ≤ n := hy_pow_le.trans hprod_le_n
    have hlog_pow : (S₂.card : ℝ) * Real.log y ≤ y := by
      calc (S₂.card : ℝ) * Real.log y = Real.log (y ^ S₂.card) := by rw [Real.log_pow]
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow_le_n
    exact (le_div_iff₀ hlogy_pos).mpr hlog_pow
  have hS₂_prod : (1 / 2 : ℝ) ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
    have hy_inv_le : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hterm : (1 - y⁻¹) ^ S₂.card ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
      calc (1 - y⁻¹) ^ S₂.card = ∏ _ ∈ S₂, (1 - y⁻¹) := by simp
        _ ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
          gcongr with p hp
          rw [Finset.mem_filter] at hp
          exact (lt_of_not_ge hp.2).le
    have hbern : 1 - (S₂.card : ℝ) * y⁻¹ ≤ (1 - y⁻¹) ^ S₂.card := by
      have h1 : (-2 : ℝ) ≤ -y⁻¹ := by linarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow h1 S₂.card
    have hsub_le : (S₂.card : ℝ) * y⁻¹ ≤ 1 / 2 := by
      calc (S₂.card : ℝ) * y⁻¹ ≤ (y / Real.log y) * y⁻¹ := by
            gcongr
        _ = (Real.log y)⁻¹ := by
            have hy0 : y ≠ 0 := by linarith
            field_simp [hy0]
        _ ≤ 1 / 2 := by
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le two_pos hlogy_ge_two
    linarith
  have hS₁_nonneg : 0 ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
  have hfull : (c₁ / 2) / Real.log y ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [hsplit]
    calc (c₁ / 2) / Real.log y = (c₁ / Real.log y) * (1 / 2) := by ring
      _ ≤ (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul hS₁_prod hS₂_prod (by positivity) hS₁_nonneg
  rw [totient_real_eq_mul_prod_factors]
  calc (c₁ / 2) * n / Real.log (Real.log n)
      = (n : ℝ) * ((c₁ / 2) / Real.log y) := by simp only [y]; ring
    _ ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by gcongr

private theorem exists_pos_mul_div_log_log_le_totient :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * n / Real.log (Real.log n) ≤ (Nat.totient n : ℝ) := by
  obtain ⟨c₀, hc₀, N₀, hN₀, hlarge⟩ := totient_ge_large
  have hratio_pos : ∀ n : ℕ, 3 ≤ n →
      0 < (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ) := by
    intro n hn
    have hlog1 : 1 < Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le (by exact_mod_cast hn))
    have hloglog : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
    have hphi : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hne : (Finset.Ico 3 N₀).Nonempty := ⟨3, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Ico 3 N₀)
    (fun n ↦ (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ)) hne
  set c_small : ℝ := (Nat.totient m : ℝ) * Real.log (Real.log m) / (m : ℝ)
  have hc_small_pos : 0 < c_small := hratio_pos m (Finset.mem_Ico.mp hm_mem).1
  refine ⟨min c₀ c_small, lt_min hc₀ hc_small_pos, fun n hn ↦ ?_⟩
  by_cases hlt : n < N₀
  · have hn_mem : n ∈ Finset.Ico 3 N₀ := Finset.mem_Ico.mpr ⟨hn, hlt⟩
    have hc_le : min c₀ c_small ≤
        (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ) :=
      (min_le_right c₀ c_small).trans (hm_min n hn_mem)
    have hlog1 : 1 < Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le (by exact_mod_cast hn))
    have hloglog : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
    have hn_pos : (0 : ℝ) < n := by positivity
    calc min c₀ c_small * n / Real.log (Real.log n)
        ≤ ((Nat.totient n : ℝ) * Real.log (Real.log n) / n) * n / Real.log (Real.log n) := by
          gcongr
      _ = (Nat.totient n : ℝ) := by
          field_simp [hn_pos.ne', hloglog.ne']
  · have hn_ge : N₀ ≤ n := le_of_not_gt hlt
    have hlog1 : 1 < Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le (by exact_mod_cast hn))
    have hloglog : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
    calc min c₀ c_small * n / Real.log (Real.log n)
        ≤ c₀ * n / Real.log (Real.log n) := by
          gcongr
          exact min_le_left _ _
      _ ≤ (Nat.totient n : ℝ) := hlarge n hn_ge

private theorem vanishesMod_sub_binaryPoly_of_lt_hornerDist {s t : List Bool}
    (hlen : s.length = t.length) {p : ℕ} (hp : p.Prime) (hlt : p < hornerDist s t) :
    VanishesMod (binaryPoly s - binaryPoly t) p := by
  rw [vanishesMod_iff]
  intro x
  set b : ℕ := (x % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hb_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hp_pos.ne'
  have hb_lt : b < p := by
    have h1 := Int.emod_lt_of_pos x hp_pos
    exact_mod_cast (by rw [Int.toNat_of_nonneg hb_nonneg]; exact h1 : ((b : ℤ) < p))
  have hmod_xb : x ≡ (b : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    have hb_eq : (b : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg hb_nonneg
    rw [hb_eq, Int.emod_def]
    refine ⟨-(x / (p : ℤ)), ?_⟩
    ring
  have hpeval : (binaryPoly s - binaryPoly t).eval x ≡
      (binaryPoly s - binaryPoly t).eval (b : ℤ) [ZMOD p] := by
    have hx_eq_b : ((x : ℤ) : ZMod p) = (((b : ℤ) : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff x (b : ℤ) p).mpr hmod_xb
    have hx : (((binaryPoly s - binaryPoly t).eval x : ℤ) : ZMod p) =
        ((binaryPoly s - binaryPoly t).map (Int.castRingHom (ZMod p))).eval
          ((x : ℤ) : ZMod p) := by
      simp
    have hb : (((binaryPoly s - binaryPoly t).eval (b : ℤ) : ℤ) : ZMod p) =
        ((binaryPoly s - binaryPoly t).map (Int.castRingHom (ZMod p))).eval
          (((b : ℤ) : ℤ) : ZMod p) := by
      simp
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by rw [hx, hx_eq_b, ← hb])
  have heval_b : (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD p] :=
    eval_modEq_of_lt_hornerDist hlen hp.pos hb_lt hlt
  have hdiff0 : (p : ℤ) ∣ (binaryPoly s - binaryPoly t).eval (b : ℤ) := by
    rw [eval_sub]
    exact Int.modEq_iff_dvd.mp heval_b.symm
  have h1 : (p : ℤ) ∣ (binaryPoly s - binaryPoly t).eval (b : ℤ) -
      (binaryPoly s - binaryPoly t).eval x := Int.modEq_iff_dvd.mp hpeval
  have h2 : (p : ℤ) ∣ (binaryPoly s - binaryPoly t).eval (b : ℤ) -
      ((binaryPoly s - binaryPoly t).eval (b : ℤ) -
        (binaryPoly s - binaryPoly t).eval x) := dvd_sub hdiff0 h1
  simpa using h2

private theorem hornerDist_upper_bound_large :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 256 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ s t : List Bool, s.length = n → t.length = n → s ≠ t →
        (hornerDist s t : ℝ) ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
  obtain ⟨c_phi, hc_phi, h_tot⟩ := exists_pos_mul_div_log_log_le_totient
  have h_eps_pos : (0 : ℝ) < 2 - Real.log 4 := by
    have hlog2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le h_eps_pos)
  set N₀ : ℕ := max 256 (Nat.ceil (X₀ ^ 2))
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  set C : ℝ := max (8 / (c_phi * Real.log 2) + 1) 42
  refine ⟨C, by positivity, N₀, le_max_left _ _, fun n hn s t hs ht hne ↦ ?_⟩
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hn
  have hlen : s.length = t.length := hs.trans ht.symm
  have hd_le_2n : hornerDist s t ≤ 2 * n := by
    simpa [hs] using hornerDist_le_two_mul hlen hne
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    calc (16 : ℝ) = Real.sqrt ((16 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn256)
  have hlogn_ge4 : 4 ≤ Real.log (n : ℝ) := by
    have hexp4 : Real.exp 4 ≤ 256 := by
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 4 := by gcongr
        _ ≤ 256 := by norm_num
    exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp4.trans (by exact_mod_cast hn256))
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have hexp1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp1.trans hlogn_ge4)
  set d := hornerDist s t
  set K := d - 1
  by_cases hK_small : (K : ℝ) < 40 * Real.sqrt n
  · have hd_real : (d : ℝ) ≤ (K : ℝ) + 1 := by
      have : d ≤ K + 1 := by omega
      exact_mod_cast this
    have hK_le : (d : ℝ) ≤ 41 * Real.sqrt n := by linarith
    calc (d : ℝ) ≤ 41 * Real.sqrt n := hK_le
      _ ≤ 42 * Real.sqrt n * 1 * 1 := by linarith [Real.sqrt_nonneg n]
      _ ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
          gcongr
          · exact le_max_right _ _
          · linarith
  · have hK_ge : 40 * Real.sqrt n ≤ (K : ℝ) := le_of_not_gt hK_small
    have hd_ge2 : 2 ≤ d := two_le_hornerDist hlen hne
    have hK_ge4 : 4 ≤ K := by
      have hK_ge640 : (640 : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast (by linarith : (4 : ℝ) ≤ K)
    have hK_lt_d : K < d := by omega
    have hsqrt1_ge_X0 : X₀ ≤ Real.sqrt n + 1 := by
      have hX_le_sqrt : X₀ ≤ Real.sqrt n := by
        by_cases hX_nonneg : 0 ≤ X₀
        · have h1 : X₀ ^ 2 ≤ (n : ℝ) := by
            calc X₀ ^ 2 ≤ (Nat.ceil (X₀ ^ 2) : ℝ) := Nat.le_ceil _
              _ ≤ n := by exact_mod_cast (le_max_right 256 _).trans hn
          calc X₀ = Real.sqrt (X₀ ^ 2) := (Real.sqrt_sq hX_nonneg).symm
            _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1
        · linarith [Real.sqrt_nonneg n]
      linarith
    have hpi_upper : (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) ≤
        6 * Real.sqrt n / Real.log (n : ℝ) := by
      have hfl : ⌊Real.sqrt n + 1⌋₊ = ⌊Real.sqrt n⌋₊ + 1 :=
        Nat.floor_add_one (Real.sqrt_nonneg n)
      have hcheb := hX₀ (Real.sqrt n + 1) hsqrt1_ge_X0
      rw [hfl] at hcheb
      have hlog_sq1 : (1 / 2 : ℝ) * Real.log n ≤ Real.log (Real.sqrt n + 1) := by
        have h1 : (1 / 2 : ℝ) * Real.log n = Real.log (Real.sqrt n) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
        rw [h1]
        exact Real.log_le_log (Real.sqrt_pos.mpr hn_pos) (by linarith)
      have hsqrt_le : Real.sqrt n + 1 ≤ 3 / 2 * Real.sqrt n := by linarith
      have hlog_sq1_pos : 0 < Real.log (Real.sqrt n + 1) := by linarith
      calc (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ)
          ≤ (Real.log 4 + (2 - Real.log 4)) * (Real.sqrt n + 1) / Real.log (Real.sqrt n + 1) :=
            hcheb
        _ = 2 * (Real.sqrt n + 1) / Real.log (Real.sqrt n + 1) := by ring
        _ ≤ 2 * (3 / 2 * Real.sqrt n) / ((1 / 2 : ℝ) * Real.log n) := by gcongr
        _ = 6 * Real.sqrt n / Real.log n := by ring
    have hpi_lower : (Real.log 2 / 2) * (K : ℝ) / Real.log n ≤ (Nat.primeCounting K : ℝ) := by
      have hcheb := Chebyshev.pi_ge_of_four_le hK_ge4
      have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log n := by
        have hKn2 : (K : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hK2n : (K : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : K ≤ 2 * n)
          have hn16 : (16 : ℝ) ≤ n := by linarith [show (256 : ℝ) ≤ n by exact_mod_cast hn256]
          nlinarith
        calc Real.log (K : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) hKn2
          _ = 2 * Real.log n := by rw [Real.log_pow]; ring
      have hlogK_pos : 0 < Real.log (K : ℝ) := by
        have h4 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
        exact Real.log_pos h4
      calc (Real.log 2 / 2) * (K : ℝ) / Real.log n
          = (K : ℝ) * Real.log 2 / (2 * Real.log n) := by ring
        _ ≤ (K : ℝ) * Real.log 2 / Real.log K := by gcongr
        _ ≤ (Nat.primeCounting K : ℝ) := hcheb
    set S : Finset ℕ := Nat.primesLE K \ Nat.primesLE (⌊Real.sqrt n⌋₊ + 1)
    have hfl_le_K : ⌊Real.sqrt n⌋₊ + 1 ≤ K := by
      have hfl_le : (⌊Real.sqrt n⌋₊ : ℝ) + 1 ≤ Real.sqrt n + 1 := by
        linarith [Nat.floor_le (Real.sqrt_nonneg n)]
      exact_mod_cast (by push_cast; linarith : ((⌊Real.sqrt n⌋₊ + 1 : ℕ) : ℝ) ≤ K)
    have hsub_primes : Nat.primesLE (⌊Real.sqrt n⌋₊ + 1) ⊆ Nat.primesLE K :=
      Nat.primesLE_mono hfl_le_K
    have hS_card : (S.card : ℝ) ≥ (Real.log 2 / 4) * (K : ℝ) / Real.log n := by
      have hcard_nat : S.card = Nat.primeCounting K - Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) := by
        rw [Finset.card_sdiff_of_subset hsub_primes, Nat.primesLE_card_eq_primeCounting,
          Nat.primesLE_card_eq_primeCounting]
      have hle_pi : Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) ≤ Nat.primeCounting K :=
        Nat.monotone_primeCounting hfl_le_K
      have hcard_real : (S.card : ℝ) =
          (Nat.primeCounting K : ℝ) - (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) := by
        rw [hcard_nat, Nat.cast_sub hle_pi]
      have hdiff : (Real.log 2 / 4) * (K : ℝ) / Real.log n ≤
          (Real.log 2 / 2) * (K : ℝ) / Real.log n - 6 * Real.sqrt n / Real.log n := by
        have h1 : 6 * Real.sqrt n ≤ (Real.log 2 / 4) * (K : ℝ) := by
          have h2 : (6 : ℝ) ≤ 10 * Real.log 2 := by linarith
          calc 6 * Real.sqrt n ≤ (10 * Real.log 2) * Real.sqrt n := by gcongr
            _ = (Real.log 2 / 4) * (40 * Real.sqrt n) := by ring
            _ ≤ (Real.log 2 / 4) * (K : ℝ) := by gcongr
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    set P : ℤ[X] := binaryPoly s - binaryPoly t
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hne (binaryPoly_injective_of_length_eq hlen (sub_eq_zero.mp h0))
    have hP_deg : P.natDegree ≤ n := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_binaryPoly_le s).trans (by omega)
      · exact (natDegree_binaryPoly_le t).trans (by omega)
    have hP_coeff : ∀ j : ℕ, |P.coeff j| ≤ 1 := abs_coeff_sub_binaryPoly_le_one s t
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hS_ge : ∀ p ∈ S, 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp_prime := Nat.prime_of_mem_primesLE hp.1
      have hnot : ¬ p ≤ ⌊Real.sqrt n⌋₊ + 1 := fun hle ↦
        hp.2 (Nat.mem_primesLE.mpr ⟨hle, hp_prime⟩)
      have hgt : ⌊Real.sqrt n⌋₊ + 2 ≤ p := by omega
      have hsqrt_lt : Real.sqrt n < (⌊Real.sqrt n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊Real.sqrt n⌋₊ : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hgt
      linarith
    have hS_van : ∀ p ∈ S, VanishesMod P p := by
      intro p hp
      have hpK : p ≤ K := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      exact vanishesMod_sub_binaryPoly_of_lt_hornerDist hlen (hS_prime p hp) (by omega)
    have hsum_dvd := sum_totient_le_natDegree_of_vanishesMod hP_ne hP_deg hP_coeff S hS_prime hS_ge
      hS_van
    have hsum_le_n : (∑ p ∈ S, (Nat.totient (p - 1) : ℝ)) ≤ n := by
      exact_mod_cast hsum_dvd.trans hP_deg
    have hterm_ge : ∀ p ∈ S,
        (c_phi / 2) * Real.sqrt n / Real.log (Real.log n) ≤ (Nat.totient (p - 1) : ℝ) := by
      intro p hp
      have hp_ge := hS_ge p hp
      have hp1_ge_sqrt : Real.sqrt n ≤ ((p - 1 : ℕ) : ℝ) := by
        have hp_gt1 : 1 ≤ p := (hS_prime p hp).one_lt.le
        rw [Nat.cast_sub hp_gt1, Nat.cast_one]
        linarith
      have hp1_ge3 : 3 ≤ p - 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) ≤ ((p - 1 : ℕ) : ℝ))
      have hp1_le_n2 : ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hpK : p ≤ K := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
        have hp1_2n : ((p - 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : p - 1 ≤ 2 * n)
        have hn16 : (16 : ℝ) ≤ n := by linarith [show (256 : ℝ) ≤ n by exact_mod_cast hn256]
        nlinarith
      have hloglog_le : Real.log (Real.log ((p - 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log n) := by
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
        have hlogp_gt1 : 1 < Real.log ((p - 1 : ℕ) : ℝ) := by
          have hexp1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
          exact (Real.lt_log_iff_exp_lt hp1_pos).mpr (hexp1.trans_le (by exact_mod_cast hp1_ge3))
        have hlogp_le : Real.log ((p - 1 : ℕ) : ℝ) ≤ 2 * Real.log n := by
          calc Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
                Real.log_le_log hp1_pos hp1_le_n2
            _ = 2 * Real.log n := by rw [Real.log_pow]; ring
        have h1 : Real.log (Real.log ((p - 1 : ℕ) : ℝ)) ≤ Real.log (2 * Real.log n) :=
          Real.log_le_log (by linarith) hlogp_le
        have h2 : Real.log (2 * Real.log n) = Real.log 2 + Real.log (Real.log n) :=
          Real.log_mul two_ne_zero (by linarith)
        have hlog2_lt1 : Real.log 2 ≤ 1 := by
          have : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
          linarith
        linarith
      have htot_p := h_tot (p - 1) hp1_ge3
      have hloglog_p_pos : 0 < Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := by
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
        have hexp1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        exact Real.log_pos ((Real.lt_log_iff_exp_lt hp1_pos).mpr
          (hexp1.trans_le (by exact_mod_cast hp1_ge3)))
      calc (c_phi / 2) * Real.sqrt n / Real.log (Real.log n)
          = c_phi * Real.sqrt n / (2 * Real.log (Real.log n)) := by ring
        _ ≤ c_phi * ((p - 1 : ℕ) : ℝ) / Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := by
            gcongr
        _ ≤ (Nat.totient (p - 1) : ℝ) := htot_p
    have hprod_le_n :
        (S.card : ℝ) * ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) ≤ n := by
      calc (S.card : ℝ) * ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n))
          = ∑ _ ∈ S, ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S, (Nat.totient (p - 1) : ℝ) := Finset.sum_le_sum hterm_ge
        _ ≤ n := hsum_le_n
    have hmul_le_n :
        ((Real.log 2 / 4) * (K : ℝ) / Real.log n) *
          ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) ≤ n := by
      refine (mul_le_mul_of_nonneg_right hS_card (by positivity)).trans hprod_le_n
    have hK_bound :
        (K : ℝ) ≤ (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n)
          := by
      have hn_eq_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n /
          (Real.log n * Real.log (Real.log n)) ≤ Real.sqrt n * Real.sqrt n := by
        calc (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n /
              (Real.log n * Real.log (Real.log n))
            = ((Real.log 2 / 4) * (K : ℝ) / Real.log n) *
                ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) := by ring
          _ ≤ (n : ℝ) := hmul_le_n
          _ = Real.sqrt n * Real.sqrt n := hn_eq_sq
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have h2 : (K : ℝ) * (c_phi * Real.log 2 / 8) / (Real.log n * Real.log (Real.log n)) ≤
          Real.sqrt n := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (show 0 < Real.log n * Real.log (Real.log n) by positivity)).mp h1
        have hmul' : (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n ≤
            Real.sqrt n * (Real.log n * Real.log (Real.log n)) * Real.sqrt n := by linarith
        exact le_of_mul_le_mul_right hmul' hsqrt_pos
      rw [div_le_iff₀ (by positivity)] at h2
      have h3 : (K : ℝ) * (c_phi * Real.log 2 / 8) ≤
          Real.sqrt n * Real.log n * Real.log (Real.log n) := by linarith
      calc (K : ℝ) = ((K : ℝ) * (c_phi * Real.log 2 / 8)) * (8 / (c_phi * Real.log 2)) := by
            field_simp [hc_phi.ne', hlog2_pos.ne']
        _ ≤ (Real.sqrt n * Real.log n * Real.log (Real.log n)) * (8 / (c_phi * Real.log 2)) := by
            gcongr
        _ = (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by ring
    have hd_real : (d : ℝ) ≤ (K : ℝ) + 1 := by
      have : d ≤ K + 1 := by omega
      exact_mod_cast this
    have h1_le : (1 : ℝ) ≤ 1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ 1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
            gcongr
            · linarith
            · linarith
    calc (d : ℝ) ≤ (K : ℝ) + 1 := hd_real
      _ ≤ (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) +
            1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := add_le_add hK_bound h1_le
      _ = (8 / (c_phi * Real.log 2) + 1) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
          ring
      _ ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
          gcongr
          exact le_max_left _ _

/-- Cyclotomic upper bound $D_H(n) \in O(\sqrt{n} \ln n \ln \ln n)$ as $n \to \infty$. -/
theorem hornerSepDist_isBigO :
    (fun n : ℕ ↦ (hornerSepDist n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, _, N₀, hN₀, hbound⟩ := hornerDist_upper_bound_large
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have hexp1 : Real.exp 1 ≤ 16 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (hexp1.trans (by exact_mod_cast hn16))
  have hloglog_ge : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge
  have hR_nonneg : 0 ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by positivity
  have hle : hornerSepDist n ≤ ⌊C * Real.sqrt n * Real.log n * Real.log (Real.log n)⌋₊ :=
    hornerSepDist_le (hornerSepDist_set_nonempty hn1) fun s t hs ht hne ↦
      Nat.le_floor (hbound n hn s t hs ht hne)
  have hbound_n := (Nat.cast_le.mpr hle).trans (Nat.floor_le hR_nonneg)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simpa [mul_assoc] using hbound_n

/-- Cyclotomic upper bound $D_\forall(\alpha, n) \in O(\sqrt{n} \ln n \ln \ln n)$ over every
alphabet `α`. -/
theorem maxForallSepDist_isBigO (α : Type*) :
    (fun n : ℕ ↦ (maxForallSepDist α n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hle : (fun n : ℕ ↦ (maxForallSepDist α n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast maxForallSepDist_le_hornerSepDist α n
  exact hle.trans hornerSepDist_isBigO

end UpperBounds

end CslibFrontier.Computability.Automata
