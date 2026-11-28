module

public import CslibFrontier.Probability.MarkovChain.AbsorptionPerturbation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superharmonic Bounds and Positive Absorption Lower Bounds for Markov Chains

This module extends `CslibFrontier.Probability.MarkovChain.AbsorptionPerturbation` with
superharmonic
upper/lower bounds on absorption probabilities and positive lower bounds (`c ^ |V|`) on nonzero
absorption and non-absorption (loop) probabilities in finite-state Markov chains.

## Main results

* `CslibFrontier.Probability.MarkovChain.absorbProb_le_of_superharmonic`: any nonnegative
  superharmonic vector upper-bounds `absorbProb`.
* `CslibFrontier.Probability.MarkovChain.sum_absorbProb_mul_le_of_superharmonic`: multi-outcome
  superharmonic bound on `∑ b, absorbProb P u b * y b`.
* `CslibFrontier.Probability.MarkovChain.sum_absorbProb_eq_one_of_canReachAbs`: when every transient
  state can reach `A`, the absorption probabilities sum to `1`.
* `CslibFrontier.Probability.MarkovChain.pow_le_absorbProb_of_pos`: every nonzero absorption
  probability is at least `c ^ |V|` when every positive step has probability at least `c`.
* `CslibFrontier.Probability.MarkovChain.pow_le_loopProb_of_pos`: every nonzero non-absorption
  probability `1 - ∑ a, absorbProb P u a` is at least `c ^ |V|`.
* `CslibFrontier.Probability.MarkovChain.absorbProb_le_exp_mul`: the Dwork–Stockmeyer multiplicative
  perturbation bound `absorbProb Q u a ≤ exp (2 * |V| * δ) * absorbProb P u a`.
-/

public section

namespace CslibFrontier.Probability.MarkovChain

open scoped BigOperators
open Matrix Finset

variable {V A : Type*} [Fintype V]

/-- Any nonnegative superharmonic vector upper-bounds `absorbProbAt` at every step `t`. -/
theorem absorbProbAt_le_of_superharmonic {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    {a : A} {z : V → ℝ} (hz_nn : ∀ u, 0 ≤ z u)
    (hsuper : ∀ u, P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * z v ≤ z u) :
    ∀ (t : ℕ) (u : V), absorbProbAt P t u a ≤ z u
  | 0, u => hz_nn u
  | t + 1, u => by
    simp only [absorbProbAt]
    calc
      P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProbAt P t v a
        ≤ P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * z v := by
          gcongr with v
          · exact hnn u (Sum.inl v)
          · exact absorbProbAt_le_of_superharmonic hnn hz_nn hsuper t v
      _ ≤ z u := hsuper u

/-- Any nonnegative superharmonic vector upper-bounds `absorbProb`. -/
theorem absorbProb_le_of_superharmonic {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    {a : A} {z : V → ℝ} (hz_nn : ∀ u, 0 ≤ z u)
    (hsuper : ∀ u, P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * z v ≤ z u) (u : V) :
    absorbProb P u a ≤ z u :=
  ciSup_le fun t => absorbProbAt_le_of_superharmonic hnn hz_nn hsuper t u

/-- Multi-outcome superharmonic lower bound. -/
theorem sum_absorbProbAt_mul_le_of_superharmonic [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) {y : A → ℝ} (hy_nn : ∀ b, 0 ≤ y b)
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u)
    (hsuper : ∀ u, (∑ b : A, P u (Sum.inr b) * y b) + ∑ v : V, P u (Sum.inl v) * x v ≤ x u) :
    ∀ (t : ℕ) (u : V), ∑ b : A, absorbProbAt P t u b * y b ≤ x u
  | 0, u => by
    simp only [absorbProbAt, zero_mul, Finset.sum_const_zero]
    exact hx_nn u
  | t + 1, u => by
    simp only [absorbProbAt, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hcomm :
        (∑ b : A, ∑ v : V, P u (Sum.inl v) * absorbProbAt P t v b * y b) =
          ∑ v : V, P u (Sum.inl v) * ∑ b : A, absorbProbAt P t v b * y b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hcomm]
    calc
      (∑ b : A, P u (Sum.inr b) * y b) +
          ∑ v : V, P u (Sum.inl v) * ∑ b : A, absorbProbAt P t v b * y b
        ≤ (∑ b : A, P u (Sum.inr b) * y b) + ∑ v : V, P u (Sum.inl v) * x v := by
          gcongr with v
          · exact hnn u (Sum.inl v)
          · exact sum_absorbProbAt_mul_le_of_superharmonic hnn hy_nn hx_nn hsuper t v
      _ ≤ x u := hsuper u

/-- Limiting multi-outcome superharmonic bound. -/
theorem sum_absorbProb_mul_le_of_superharmonic [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1)
    {y : A → ℝ} (hy_nn : ∀ b, 0 ≤ y b)
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u)
    (hsuper : ∀ u, (∑ b : A, P u (Sum.inr b) * y b) + ∑ v : V, P u (Sum.inl v) * x v ≤ x u)
    (u : V) :
    ∑ b : A, absorbProb P u b * y b ≤ x u := by
  classical
  have hbdd : ∀ b, BddAbove (Set.range fun t => absorbProbAt P t u b) := fun b =>
    ⟨1, Set.forall_mem_range.mpr fun t => absorbProbAt_le_one hnn hrow t u b⟩
  have htend : Filter.Tendsto (fun t => ∑ b : A, absorbProbAt P t u b * y b) Filter.atTop
      (nhds (∑ b : A, absorbProb P u b * y b)) := by
    have hsum_tend : ∀ (S : Finset A),
        Filter.Tendsto (fun t => ∑ b ∈ S, absorbProbAt P t u b * y b) Filter.atTop
          (nhds (∑ b ∈ S, absorbProb P u b * y b)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have h1 : Filter.Tendsto (fun t => absorbProbAt P t u a * y a) Filter.atTop
            (nhds (absorbProb P u a * y a)) :=
          (tendsto_atTop_ciSup (absorbProbAt_mono hnn u a) (hbdd a)).mul tendsto_const_nhds
        simpa [Finset.sum_insert ha] using h1.add ih
    exact hsum_tend Finset.univ
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun t =>
    sum_absorbProbAt_mul_le_of_superharmonic hnn hy_nn hx_nn hsuper t u)

/-- Sum of `absorbProb` over all absorbing states is at most `1`. -/
theorem sum_absorbProb_le_one [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1) (u : V) :
    ∑ b : A, absorbProb P u b ≤ 1 := by
  simpa using sum_absorbProb_mul_le_of_superharmonic hnn hrow (y := fun _ => 1)
    (fun _ => zero_le_one) (x := fun _ => 1) (fun _ => zero_le_one)
    (fun v => by simpa [Fintype.sum_sum_type, add_comm] using hrow v) u

/-- If every transient state can reach `A`, then `∑ b, absorbProb P u b = 1`. -/
theorem sum_absorbProb_eq_one_of_canReachAbs [Fintype A]
    {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (hrow : ∀ u, ∑ x : V ⊕ A, P u x = 1) (hreach : ∀ u, CanReachAbs P u) (u : V) :
    ∑ b : A, absorbProb P u b = 1 := by
  classical
  let L : Matrix V V ℝ := 1 - Matrix.of (fun x y : V => P x (Sum.inl y))
  let s : V → ℝ := fun x => ∑ b : A, absorbProb P x b
  let z : V → ℝ := fun x => 1 - s x
  have hLz : L *ᵥ z = 0 := by
    ext x
    simp only [L, z, s, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum_eq : ∑ b : A, absorbProb P x b =
        (∑ b : A, P x (Sum.inr b)) + ∑ v : V, P x (Sum.inl v) * ∑ b : A, absorbProb P v b := by
      have h1 : ∀ b, absorbProb P x b =
          P x (Sum.inr b) + ∑ v : V, P x (Sum.inl v) * absorbProb P v b :=
        fun b => absorbProb_eq_add_sum hnn (fun v => le_of_eq (hrow v)) x b
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hrowx := hrow x
    rw [Fintype.sum_sum_type] at hrowx
    have hmul_sub : ∑ v : V, P x (Sum.inl v) * (1 - ∑ b : A, absorbProb P v b) =
        (∑ v : V, P x (Sum.inl v)) - ∑ v : V, P x (Sum.inl v) * ∑ b : A, absorbProb P v b := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have hdet : 0 < L.det := det_one_sub_pos hnn hrow hreach
  have hcram : L.det • z = 0 := by
    rw [← Matrix.one_mulVec z, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, hLz, Matrix.mulVec_zero]
  have hzu : z u = 0 := by
    have := congrFun hcram u
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (ne_of_gt hdet)
  linarith

/-- If every positive step of `P` has probability at least `c ∈ (0, 1]`, then every nonzero
absorption probability is at least `c ^ |V|`. -/
theorem pow_le_absorbProb_of_pos [Fintype A] {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmin : ∀ u x, 0 < P u x → c ≤ P u x) {u : V} {a : A}
    (hpos : 0 < absorbProb P u a) :
    c ^ Fintype.card V ≤ absorbProb P u a := by
  classical
  have hreach_a : ∃ v : V, Relation.ReflTransGen (fun x y => 0 < P x (Sum.inl y)) u v ∧
      0 < P v (Sum.inr a) := by
    by_contra hnot
    have hzero : ∀ t v,
        (¬ ∃ w : V, Relation.ReflTransGen (fun x y => 0 < P x (Sum.inl y)) v w ∧
          0 < P w (Sum.inr a)) → absorbProbAt P t v a = 0 := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro v hv
        simp only [absorbProbAt]
        have ha0 : P v (Sum.inr a) = 0 := by
          by_contra hne
          exact hv ⟨v, Relation.ReflTransGen.refl, lt_of_le_of_ne (hnn v _) (Ne.symm hne)⟩
        rw [ha0, zero_add]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hvw : 0 < P v (Sum.inl w)
        · have hw : ¬ ∃ z, Relation.ReflTransGen (fun x y => 0 < P x (Sum.inl y)) w z ∧
              0 < P z (Sum.inr a) := fun ⟨z, hwz, hza⟩ =>
            hv ⟨z, Relation.ReflTransGen.head hvw hwz, hza⟩
          rw [ih w hw, mul_zero]
        · have h0 : P v (Sum.inl w) = 0 := le_antisymm (not_lt.mp hvw) (hnn v _)
          rw [h0, zero_mul]
    have h0 : absorbProb P u a = 0 := by unfold absorbProb; simp [hzero _ u hnot]
    linarith
  obtain ⟨v, huv, hva⟩ := hreach_a
  have hpath : ∃ k : ℕ, ∃ p : Fin (k + 1) → V, p 0 = u ∧
      (∀ i : Fin k, 0 < P (p i.castSucc) (Sum.inl (p i.succ))) ∧
      0 < P (p (Fin.last k)) (Sum.inr a) := by
    clear hpos
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ => v, rfl, fun i => Fin.elim0 i, hva⟩
    | @head x y hxy _ ih =>
      obtain ⟨k, p, hp0, hst, hlast⟩ := ih
      refine ⟨k + 1, Fin.cons x p, rfl, fun i => Fin.cases (by simpa [hp0] using hxy) hst i, ?_⟩
      rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ]
      exact hlast
  let k := Nat.find hpath
  obtain ⟨p, hp0, hst, hlast⟩ := Nat.find_spec hpath
  have hk_lt : k < Fintype.card V := by
    by_contra hge
    have hnotinj : ¬ Function.Injective p := by
      intro hinj
      have := Fintype.card_le_of_injective p hinj
      simp only [Fintype.card_fin] at this
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    let k' := k - (j.val - i.val)
    have hk'_lt : k' < k := by omega
    let q : Fin (k' + 1) → V := fun m =>
      if hm : m.val ≤ i.val then p ⟨m.val, by omega⟩
      else p ⟨m.val + (j.val - i.val), by omega⟩
    have hq_valid : ∃ p' : Fin (k' + 1) → V, p' 0 = u ∧
        (∀ r : Fin k', 0 < P (p' r.castSucc) (Sum.inl (p' r.succ))) ∧
        0 < P (p' (Fin.last k')) (Sum.inr a) := by
      refine ⟨q, by simp [q, hp0], fun r => ?_, ?_⟩
      · by_cases hr1 : r.val + 1 ≤ i.val
        · have hr0 : r.val ≤ i.val := by omega
          simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, ↓reduceDIte]
          exact hst ⟨r.val, by omega⟩
        · by_cases hr0 : r.val ≤ i.val
          · have hreq : r.val = i.val := by omega
            simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, ↓reduceDIte]
            have hp_eq : p ⟨r.val, by omega⟩ = p j := by
              rw [show (⟨r.val, by omega⟩ : Fin (k + 1)) = i from Fin.ext hreq, hij]
            rw [hp_eq]
            have hjeq : (⟨r.val + 1 + (j.val - i.val), by omega⟩ : Fin (k + 1)) =
                (⟨j.val, by omega⟩ : Fin k).succ := by ext; simp; omega
            rw [hjeq]
            exact hst ⟨j.val, by omega⟩
          · simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, ↓reduceDIte]
            have := hst ⟨r.val + (j.val - i.val), by omega⟩
            simpa [show r.val + (j.val - i.val) + 1 = r.val + 1 + (j.val - i.val) from by omega]
              using this
      · by_cases hli : k' ≤ i.val
        · have hj_eq : j.val = k := by omega
          have hi_eq : i.val = k' := by omega
          simp only [q, Fin.val_last, hli, ↓reduceDIte]
          rw [show (⟨k', by omega⟩ : Fin (k + 1)) = i from Fin.ext hi_eq.symm, hij,
            show j = Fin.last k from Fin.ext hj_eq]
          exact hlast
        · simp only [q, Fin.val_last, hli, ↓reduceDIte]
          rw [show (⟨k' + (j.val - i.val), by omega⟩ : Fin (k + 1)) = Fin.last k from by
            ext; dsimp [Fin.last]; omega]
          exact hlast
    exact Nat.find_min hpath hk'_lt hq_valid
  have hlower : ∀ m : ℕ, (hm : m ≤ k) →
      c ^ (m + 1) ≤ absorbProbAt P (m + 1) (p ⟨k - m, by omega⟩) a := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_add, pow_one, absorbProbAt, mul_zero, Finset.sum_const_zero,
        add_zero]
      exact hmin _ _ hlast
    | succ m ih =>
      intro hm
      rw [absorbProbAt]
      have hstep : c ≤ P (p ⟨k - (m + 1), by omega⟩) (Sum.inl (p ⟨k - m, by omega⟩)) := by
        have := hmin _ _ (hst ⟨k - (m + 1), by omega⟩)
        have heq : (⟨k - (m + 1), by omega⟩ : Fin k).succ = ⟨k - m, by omega⟩ := by
          ext; simp; omega
        rwa [heq] at this
      have hterm : c * c ^ (m + 1) ≤
          P (p ⟨k - (m + 1), by omega⟩) (Sum.inl (p ⟨k - m, by omega⟩)) *
            absorbProbAt P (m + 1) (p ⟨k - m, by omega⟩) a :=
        mul_le_mul hstep (ih (by omega)) (by positivity) (hnn _ _)
      have hle_sum :
          P (p ⟨k - (m + 1), by omega⟩) (Sum.inl (p ⟨k - m, by omega⟩)) *
            absorbProbAt P (m + 1) (p ⟨k - m, by omega⟩) a ≤
          ∑ w : V, P (p ⟨k - (m + 1), by omega⟩) (Sum.inl w) * absorbProbAt P (m + 1) w a :=
        Finset.single_le_sum
          (f := fun w : V =>
            P (p ⟨k - (m + 1), by omega⟩) (Sum.inl w) * absorbProbAt P (m + 1) w a)
          (fun w _ => mul_nonneg (hnn _ _) (absorbProbAt_nonneg hnn _ _ _))
          (Finset.mem_univ (p ⟨k - m, by omega⟩))
      have hnn_a : 0 ≤ P (p ⟨k - (m + 1), by omega⟩) (Sum.inr a) := hnn _ _
      rw [pow_succ']
      linarith
  have hAt := hlower k le_rfl
  simp only [Nat.sub_self] at hAt
  have hp0' : p ⟨0, by omega⟩ = u := hp0
  rw [hp0'] at hAt
  have hpow_le : c ^ Fintype.card V ≤ c ^ (k + 1) :=
    pow_le_pow_of_le_one (le_of_lt hc0) hc1 (by omega)
  have hle_sup : absorbProbAt P (k + 1) u a ≤ absorbProb P u a :=
    le_ciSup ⟨1, Set.forall_mem_range.mpr fun t => absorbProbAt_le_one hnn hrow t u a⟩ (k + 1)
  linarith

/-- Nonzero lower bound for the non-absorption ("loop") probability `1 - ∑ a, absorbProb P u a`. -/
theorem pow_le_loopProb_of_pos [Fintype A]
    {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (hrow : ∀ u, ∑ x : V ⊕ A, P u x = 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmin : ∀ u x, 0 < P u x → c ≤ P u x) {u : V}
    (hpos : 0 < 1 - ∑ a : A, absorbProb P u a) :
    c ^ Fintype.card V ≤ 1 - ∑ a : A, absorbProb P u a := by
  classical
  by_cases hru : CanReachAbs P u
  · let Vr := {v : V // CanReachAbs P v}
    let A' := A ⊕ Unit
    let Pr : Vr → Vr ⊕ A' → ℝ := fun v x =>
      match x with
      | Sum.inl w => P v.1 (Sum.inl w.1)
      | Sum.inr (Sum.inl a) => P v.1 (Sum.inr a)
      | Sum.inr (Sum.inr ()) => ∑ w : V with ¬ CanReachAbs P w, P v.1 (Sum.inl w)
    have hPr_nn : ∀ v x, 0 ≤ Pr v x := by
      intro v x
      rcases x with w | (a | ⟨⟩)
      · exact hnn _ _
      · exact hnn _ _
      · exact Finset.sum_nonneg fun w _ => hnn _ _
    have hPr_row : ∀ v, ∑ x : Vr ⊕ A', Pr v x = 1 := by
      intro v
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsplit : ∑ w : V, P v.1 (Sum.inl w) =
          (∑ w : Vr, P v.1 (Sum.inl w.1)) + ∑ w : V with ¬ CanReachAbs P w, P v.1 (Sum.inl w) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (CanReachAbs P)]
        congr 1
        refine (Finset.sum_bij (fun (w : Vr) _ => w.1) ?_ ?_ ?_ ?_).symm
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro w hw; exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have htot := hrow v.1
      rw [Fintype.sum_sum_type] at htot
      simp only [Pr, Fintype.sum_unique]
      linarith
    have hPr_reach : ∀ v : Vr, CanReachAbs Pr v := by
      intro v
      obtain ⟨w, hvw, a, ha⟩ := v.2
      have hvw' : ∀ x y, Relation.ReflTransGen (fun p q => 0 < P p (Sum.inl q)) x y →
          (hy : CanReachAbs P y) → (hx : CanReachAbs P x) →
          Relation.ReflTransGen (fun p q : Vr => 0 < Pr p (Sum.inl q)) ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy hy hx
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head p q hpq hqy ih =>
          have hq : CanReachAbs P q := by
            obtain ⟨z, hqz, b, hb⟩ := hy; exact ⟨z, hqy.trans hqz, b, hb⟩
          exact Relation.ReflTransGen.head (b := (⟨q, hq⟩ : Vr)) (by simpa [Pr] using hpq) (ih hq)
      exact ⟨⟨w, ⟨w, Relation.ReflTransGen.refl, a, ha⟩⟩,
        hvw' v.1 w hvw ⟨w, Relation.ReflTransGen.refl, a, ha⟩ v.2, Sum.inl a,
          by simpa [Pr] using ha⟩
    have hPr_min : ∀ v x, 0 < Pr v x → c ≤ Pr v x := by
      intro v x hx
      rcases x with w | (a | ⟨⟩)
      · exact hmin _ _ hx
      · exact hmin _ _ hx
      · simp only [Pr] at hx ⊢
        have hex : ∃ w ∈ Finset.univ.filter (fun w => ¬ CanReachAbs P w),
          0 < P v.1 (Sum.inl w) := by
          by_contra hno
          push Not at hno
          have hle0 : ∑ w : V with ¬ CanReachAbs P w, P v.1 (Sum.inl w) ≤ 0 :=
            Finset.sum_nonpos fun w hw => hno w hw
          linarith
        obtain ⟨w, hw, hpw⟩ := hex
        exact (hmin _ _ hpw).trans (Finset.single_le_sum (fun z _ => hnn _ _) hw)
    have hdead_zero : ∀ t w, ¬ CanReachAbs P w → ∀ a : A, absorbProbAt P t w a = 0 := by
      intro t
      induction t with
      | zero => intro _ _ _; rfl
      | succ t ih =>
        intro w hw a
        simp only [absorbProbAt]
        have ha0 : P w (Sum.inr a) = 0 := by
          by_contra hne
          exact hw ⟨w, Relation.ReflTransGen.refl, a, lt_of_le_of_ne (hnn w _) (Ne.symm hne)⟩
        rw [ha0, zero_add]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hrz : CanReachAbs P z
        · have h0 : P w (Sum.inl z) = 0 := by
            by_contra hne
            obtain ⟨y, hzy, b, hb⟩ := hrz
            exact hw ⟨y, Relation.ReflTransGen.head (lt_of_le_of_ne (hnn w _) (Ne.symm hne)) hzy, b,
              hb⟩
          rw [h0, zero_mul]
        · rw [ih z hrz a, mul_zero]
    have habs_eq : ∀ t (v : Vr) (a : A), absorbProbAt Pr t v (Sum.inl a) =
      absorbProbAt P t v.1 a := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro v a
        simp only [absorbProbAt, Pr]
        congr 1
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (CanReachAbs P)]
        have hzr : ∑ w : V with ¬ CanReachAbs P w, P v.1 (Sum.inl w) * absorbProbAt P t w a = 0 :=
          Finset.sum_eq_zero fun w hw => by rw [hdead_zero t w (Finset.mem_filter.mp hw).2 a,
            mul_zero]
        rw [hzr, add_zero]
        refine (Finset.sum_bij (fun (w : Vr) _ => w.1) ?_ ?_ ?_ ?_).symm
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
        · intro a' _ b' _ hab; exact Subtype.ext hab
        · intro w hw; exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
        · intro w _; rw [ih w a]
    have hsum_eq : ∑ a : A, absorbProb P u a = ∑ a : A, absorbProb Pr ⟨u, hru⟩ (Sum.inl a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold absorbProb
      congr 1; funext t; exact (habs_eq t ⟨u, hru⟩ a).symm
    have htot1 := sum_absorbProb_eq_one_of_canReachAbs hPr_nn hPr_row hPr_reach ⟨u, hru⟩
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at htot1
    have hloop_eq : 1 - ∑ a : A, absorbProb P u a = absorbProb Pr ⟨u, hru⟩ (Sum.inr ()) := by
      linarith
    rw [hloop_eq] at hpos ⊢
    have hcard_le : Fintype.card Vr ≤ Fintype.card V := Fintype.card_subtype_le _
    exact (pow_le_pow_of_le_one (le_of_lt hc0) hc1 hcard_le).trans
      (pow_le_absorbProb_of_pos hPr_nn (fun v => le_of_eq (hPr_row v)) hc0 hc1 hPr_min hpos)
  · have h0 : ∀ a : A, absorbProb P u a = 0 := by
      intro a
      have hzero : ∀ t w, ¬ CanReachAbs P w → absorbProbAt P t w a = 0 := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t ih =>
          intro w hw
          simp only [absorbProbAt]
          have ha0 : P w (Sum.inr a) = 0 := by
            by_contra hne
            exact hw ⟨w, Relation.ReflTransGen.refl, a, lt_of_le_of_ne (hnn w _) (Ne.symm hne)⟩
          rw [ha0, zero_add]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hrz : CanReachAbs P z
          · have h0' : P w (Sum.inl z) = 0 := by
              by_contra hne
              obtain ⟨y, hzy, b, hb⟩ := hrz
              exact hw ⟨y, Relation.ReflTransGen.head (lt_of_le_of_ne (hnn w _) (Ne.symm hne)) hzy,
                b, hb⟩
            rw [h0', zero_mul]
          · rw [ih z hrz, mul_zero]
      unfold absorbProb; simp [hzero _ u hru]
    simp only [h0, Finset.sum_const_zero, sub_zero]
    exact pow_le_one₀ (le_of_lt hc0) hc1

/-- **Dwork–Stockmeyer multiplicative perturbation bound**: for any two row-stochastic Markov
chains `P, P' : V → V ⊕ A → ℝ` on finite state sets satisfying
`exp (-δ) * P u x ≤ P' u x ≤ exp δ * P u x` (`δ ≥ 0`), the absorption probabilities satisfy
`absorbProb P' u a ≤ exp (2 * |V| * δ) * absorbProb P u a`. -/
theorem absorbProb_le_exp_mul [Fintype A]
    {P P' : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x) (hnn' : ∀ u x, 0 ≤ P' u x)
    (hrow : ∀ u : V, ∑ x : V ⊕ A, P u x = 1) (hrow' : ∀ u : V, ∑ x : V ⊕ A, P' u x = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ u x, Real.exp (-δ) * P u x ≤ P' u x)
    (hhi : ∀ u x, P' u x ≤ Real.exp δ * P u x)
    (u₀ : V) (a₀ : A) :
    absorbProb P' u₀ a₀ ≤ Real.exp (2 * (Fintype.card V : ℝ) * δ) * absorbProb P u₀ a₀ := by
  classical
  have hpos_iff : ∀ u x, 0 < P u x ↔ 0 < P' u x := by
    intro u x
    constructor
    · intro hp; exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hp) (hlo u x)
    · intro hp'
      by_contra hnot
      have hp0 : P u x = 0 := le_antisymm (not_lt.mp hnot) (hnn u x)
      have := hhi u x; rw [hp0, mul_zero] at this; linarith
  have hreach_iff : ∀ u, CanReachAbs P u ↔ CanReachAbs P' u := by
    intro u; unfold CanReachAbs
    have hrt : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a (Sum.inl b)) x y ↔
        Relation.ReflTransGen (fun a b => 0 < P' a (Sum.inl b)) x y := by
      intro x y
      have heq : (fun a b => 0 < P a (Sum.inl b)) = (fun a b => 0 < P' a (Sum.inl b)) := by
        funext a b; exact propext (hpos_iff a (Sum.inl b))
      rw [heq]
    simp_rw [hrt, hpos_iff]
  by_cases hru0 : CanReachAbs P u₀
  · let Vr := {u : V // CanReachAbs P u}
    let A' := A ⊕ Unit
    let Pr (K : V → V ⊕ A → ℝ) : Vr → Vr ⊕ A' → ℝ := fun u x =>
      match x with
      | Sum.inl v => K u.1 (Sum.inl v.1)
      | Sum.inr (Sum.inl a) => K u.1 (Sum.inr a)
      | Sum.inr (Sum.inr ()) => ∑ v : V with ¬ CanReachAbs P v, K u.1 (Sum.inl v)
    have hPr_nn : ∀ (K : V → V ⊕ A → ℝ), (∀ u x, 0 ≤ K u x) → ∀ u x, 0 ≤ Pr K u x := by
      intro K hK u x
      rcases x with v | (a | ⟨⟩)
      · exact hK _ _
      · exact hK _ _
      · exact Finset.sum_nonneg fun v _ => hK _ _
    have hPr_row : ∀ (K : V → V ⊕ A → ℝ), (∀ u, ∑ x : V ⊕ A, K u x = 1) →
        ∀ u, ∑ x : Vr ⊕ A', Pr K u x = 1 := by
      intro K hK u
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsplit : ∑ v : V, K u.1 (Sum.inl v) =
          (∑ v : Vr, K u.1 (Sum.inl v.1)) + ∑ v : V with ¬ CanReachAbs P v, K u.1 (Sum.inl v) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (CanReachAbs P)
          (fun v => K u.1 (Sum.inl v))]
        congr 1; symm
        refine Finset.sum_bij (fun (v : Vr) _ => v.1) ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have htot := hK u.1; rw [Fintype.sum_sum_type] at htot
      simp only [Pr, Fintype.sum_unique]; linarith
    have hPr_reach : ∀ u : Vr, CanReachAbs (Pr P) u := by
      intro u; obtain ⟨v, hrv, a, ha⟩ := u.2
      have hrv' : ∀ x y, Relation.ReflTransGen (fun c d => 0 < P c (Sum.inl d)) x y →
          (hy : CanReachAbs P y) → (hx : CanReachAbs P x) →
          Relation.ReflTransGen (fun c d : Vr => 0 < Pr P c (Sum.inl d)) ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy hy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @head c d hcd hdy ih =>
          intro hc
          have hd : CanReachAbs P d := by
            obtain ⟨z, hdz, b, hb⟩ := hy; exact ⟨z, hdy.trans hdz, b, hb⟩
          exact Relation.ReflTransGen.head
            (show 0 < Pr P ⟨c, hc⟩ (Sum.inl ⟨d, hd⟩) from hcd) (ih hd)
      have hv_reach : CanReachAbs P v := ⟨v, Relation.ReflTransGen.refl, a, ha⟩
      exact ⟨⟨v, hv_reach⟩, hrv' u.1 v hrv hv_reach u.2, Sum.inl a, by simpa [Pr] using ha⟩
    have hPr'_reach : ∀ u : Vr, CanReachAbs (Pr P') u := by
      intro u; obtain ⟨v, hrv, a, ha⟩ := (hreach_iff u.1).mp u.2
      have hrv' : ∀ x y, Relation.ReflTransGen (fun c d => 0 < P' c (Sum.inl d)) x y →
          (hy : CanReachAbs P y) → (hx : CanReachAbs P x) →
          Relation.ReflTransGen (fun c d : Vr => 0 < Pr P' c (Sum.inl d)) ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy hy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @head c d hcd hdy ih =>
          intro hc
          have hd : CanReachAbs P d := (hreach_iff d).mpr (by
            obtain ⟨z, hdz, b, hb⟩ := (hreach_iff y).mp hy; exact ⟨z, hdy.trans hdz, b, hb⟩)
          exact Relation.ReflTransGen.head
            (show 0 < Pr P' ⟨c, hc⟩ (Sum.inl ⟨d, hd⟩) from hcd) (ih hd)
      have hv_reach : CanReachAbs P v :=
        (hreach_iff v).mpr ⟨v, Relation.ReflTransGen.refl, a, ha⟩
      exact ⟨⟨v, hv_reach⟩, hrv' u.1 v hrv hv_reach u.2, Sum.inl a, by simpa [Pr] using ha⟩
    have hdead_zero : ∀ (K : V → V ⊕ A → ℝ), (∀ u x, 0 ≤ K u x) →
        (∀ v, CanReachAbs K v ↔ CanReachAbs P v) →
        ∀ t v, ¬ CanReachAbs P v → absorbProbAt K t v a₀ = 0 := by
      intro K hK_nn hK t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro v hv; simp only [absorbProbAt]
        have ha0 : K v (Sum.inr a₀) = 0 := by
          by_contra hne
          exact hv ((hK v).mp ⟨v, Relation.ReflTransGen.refl, a₀,
            lt_of_le_of_ne (hK_nn v _) (Ne.symm hne)⟩)
        rw [ha0, zero_add]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hrw : CanReachAbs P w
        · have h0 : K v (Sum.inl w) = 0 := by
            by_contra hne
            obtain ⟨z, hwz, b, hb⟩ := (hK w).mpr hrw
            exact hv ((hK v).mp ⟨z, Relation.ReflTransGen.head
              (lt_of_le_of_ne (hK_nn v _) (Ne.symm hne)) hwz, b, hb⟩)
          rw [h0, zero_mul]
        · rw [ih w hrw, mul_zero]
    have habs_eq : ∀ (K : V → V ⊕ A → ℝ), (∀ u x, 0 ≤ K u x) →
        (∀ v, CanReachAbs K v ↔ CanReachAbs P v) →
        ∀ t (u : Vr), absorbProbAt (Pr K) t u (Sum.inl a₀) = absorbProbAt K t u.1 a₀ := by
      intro K hK_nn hK t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro u; simp only [absorbProbAt, Pr]; congr 1
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (CanReachAbs P)]
        have hzero_rest :
            ∑ v : V with ¬ CanReachAbs P v, K u.1 (Sum.inl v) * absorbProbAt K t v a₀ = 0 :=
          Finset.sum_eq_zero fun v hv => by
            rw [hdead_zero K hK_nn hK t v (Finset.mem_filter.mp hv).2, mul_zero]
        rw [hzero_rest, add_zero]
        refine (Finset.sum_bij (fun (v : Vr) _ => v.1) ?_ ?_ ?_ ?_).symm
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
        · intro v _; rw [ih v]
    have heq_P : absorbProb P u₀ a₀ = absorbProb (Pr P) ⟨u₀, hru0⟩ (Sum.inl a₀) := by
      unfold absorbProb; congr 1; funext t
      exact (habs_eq P hnn (fun _ => Iff.rfl) t ⟨u₀, hru0⟩).symm
    have heq_P' : absorbProb P' u₀ a₀ = absorbProb (Pr P') ⟨u₀, hru0⟩ (Sum.inl a₀) := by
      unfold absorbProb; congr 1; funext t
      exact (habs_eq P' hnn' (fun v => (hreach_iff v).symm) t ⟨u₀, hru0⟩).symm
    have hPr_lo : ∀ u x, Real.exp (-δ) * Pr P u x ≤ Pr P' u x := by
      intro u x; rcases x with v | (a | ⟨⟩)
      · exact hlo _ _
      · exact hlo _ _
      · simp only [Pr, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => hlo _ _
    have hPr_hi : ∀ u x, Pr P' u x ≤ Real.exp δ * Pr P u x := by
      intro u x; rcases x with v | (a | ⟨⟩)
      · exact hhi _ _
      · exact hhi _ _
      · simp only [Pr, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => hhi _ _
    rw [heq_P, heq_P',
      absorbProb_eq_ratio (hPr_nn P hnn) (hPr_row P hrow) hPr_reach,
      absorbProb_eq_ratio (hPr_nn P' hnn') (hPr_row P' hrow') hPr'_reach]
    set numP := ∑ f : Vr → Vr ⊕ A' with IsAcyclic f ∧ EndsAt f ⟨u₀, hru0⟩ (Sum.inl a₀),
      forestWeight (Pr P) f
    set denP := ∑ f : Vr → Vr ⊕ A' with IsAcyclic f, forestWeight (Pr P) f
    set numP' := ∑ f : Vr → Vr ⊕ A' with IsAcyclic f ∧ EndsAt f ⟨u₀, hru0⟩ (Sum.inl a₀),
      forestWeight (Pr P') f
    set denP' := ∑ f : Vr → Vr ⊕ A' with IsAcyclic f, forestWeight (Pr P') f
    have hdenP_pos : 0 < denP := by
      dsimp only [denP]; rw [← det_one_sub_eq_sum_forests (Pr P) (hPr_row P hrow)]
      exact det_one_sub_pos (hPr_nn P hnn) (hPr_row P hrow) hPr_reach
    have hdenP'_pos : 0 < denP' := by
      dsimp only [denP']; rw [← det_one_sub_eq_sum_forests (Pr P') (hPr_row P' hrow')]
      exact det_one_sub_pos (hPr_nn P' hnn') (hPr_row P' hrow') hPr'_reach
    have hprod_le : ∀ (S : Finset Vr) (f g : Vr → ℝ),
        (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ g x) → ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
      intro S f g hf hle
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a (Finset.mem_insert_self a S))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
            (fun x hx => hle x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a S)).trans (hle a (Finset.mem_insert_self a S)))
    have hnum_le : numP' ≤ Real.exp ((Fintype.card Vr : ℝ) * δ) * numP := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f _ => ?_
      have hprod : ∏ u : Vr, Pr P' u (f u) ≤ ∏ u : Vr, (Real.exp δ * Pr P u (f u)) :=
        hprod_le Finset.univ _ _ (fun u _ => hPr_nn P' hnn' u (f u)) (fun u _ => hPr_hi u (f u))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hprod
      exact hprod
    have hden_ge : Real.exp (-((Fintype.card Vr : ℝ) * δ)) * denP ≤ denP' := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f _ => ?_
      have hprod : ∏ u : Vr, (Real.exp (-δ) * Pr P u (f u)) ≤ ∏ u : Vr, Pr P' u (f u) :=
        hprod_le Finset.univ _ _
          (fun u _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hPr_nn P hnn u (f u)))
          (fun u _ => hPr_lo u (f u))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hprod
      simpa [forestWeight, mul_neg] using hprod
    have hnumP_nn : 0 ≤ numP :=
      Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun u _ => hPr_nn P hnn u (f u)
    have hcard_le : (Fintype.card Vr : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (CanReachAbs P)
    have hexp_mono :
        Real.exp (2 * (Fintype.card Vr : ℝ) * δ) ≤ Real.exp (2 * (Fintype.card V : ℝ) * δ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hstep1 : numP' / denP' ≤ (Real.exp ((Fintype.card Vr : ℝ) * δ) * numP) /
        (Real.exp (-((Fintype.card Vr : ℝ) * δ)) * denP) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hstep2 : (Real.exp ((Fintype.card Vr : ℝ) * δ) * numP) /
        (Real.exp (-((Fintype.card Vr : ℝ) * δ)) * denP) =
        Real.exp (2 * (Fintype.card Vr : ℝ) * δ) * (numP / denP) := by
      rw [div_eq_mul_inv, mul_inv, Real.exp_neg, inv_inv]
      have h2 : Real.exp ((Fintype.card Vr : ℝ) * δ) * Real.exp ((Fintype.card Vr : ℝ) * δ) =
          Real.exp (2 * (Fintype.card Vr : ℝ) * δ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp ((Fintype.card Vr : ℝ) * δ) * numP *
            (Real.exp ((Fintype.card Vr : ℝ) * δ) * denP⁻¹)
          = (Real.exp ((Fintype.card Vr : ℝ) * δ) * Real.exp ((Fintype.card Vr : ℝ) * δ)) *
              (numP * denP⁻¹) := by ring
        _ = Real.exp (2 * (Fintype.card Vr : ℝ) * δ) * (numP / denP) := by
            rw [h2, ← div_eq_mul_inv]
    calc
      numP' / denP' ≤ Real.exp (2 * (Fintype.card Vr : ℝ) * δ) * (numP / denP) := hstep2 ▸ hstep1
      _ ≤ Real.exp (2 * (Fintype.card V : ℝ) * δ) * (numP / denP) :=
        mul_le_mul_of_nonneg_right hexp_mono (div_nonneg hnumP_nn (le_of_lt hdenP_pos))
  · have hdead_P' : ∀ t v, ¬ CanReachAbs P v → absorbProbAt P' t v a₀ = 0 := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro v hv; simp only [absorbProbAt]
        have ha0 : P' v (Sum.inr a₀) = 0 := by
          by_contra hne
          exact hv ((hreach_iff v).mpr ⟨v, Relation.ReflTransGen.refl, a₀,
            lt_of_le_of_ne (hnn' v _) (Ne.symm hne)⟩)
        rw [ha0, zero_add]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hrw : CanReachAbs P w
        · have h0 : P' v (Sum.inl w) = 0 := by
            by_contra hne
            obtain ⟨z, hwz, b, hb⟩ := (hreach_iff w).mp hrw
            exact hv ((hreach_iff v).mpr ⟨z, Relation.ReflTransGen.head
              (lt_of_le_of_ne (hnn' v _) (Ne.symm hne)) hwz, b, hb⟩)
          rw [h0, zero_mul]
        · rw [ih w hrw, mul_zero]
    have h0 : absorbProb P' u₀ a₀ = 0 := by
      unfold absorbProb; simp [hdead_P' _ u₀ hru0]
    rw [h0]
    exact mul_nonneg (le_of_lt (Real.exp_pos _))
      (absorbProb_nonneg hnn (fun u => le_of_eq (hrow u)) u₀ a₀)

end CslibFrontier.Probability.MarkovChain
