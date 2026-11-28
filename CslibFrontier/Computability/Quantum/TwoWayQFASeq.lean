module

public import CslibFrontier.Computability.Quantum.TwoWayQFACombinators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential Composition of Two-Way Quantum Finite Automata

This module defines sequential composition `CslibFrontier.Computability.TwoWayQFA.seq` of two 2QCFAs
with quantum register reset to `|0...0⟩⟨0...0|` and head rewind to `▷`, and proves its exact
acceptance probability and expected running-time bound.

## Main definitions

* `CslibFrontier.Computability.TwoWayQFA.seq`: sequential composition of two 2QCFAs.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.seq_acceptProb`: exact acceptance probability
  `p_acc(M₁; M₂, w) = p_acc(M₁, w) * p_acc(M₂, w)`.
* `CslibFrontier.Computability.TwoWayQFA.seq_expectedTime_le`: expected-time bound for `M₁.seq M₂`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix

namespace TwoWayQFA

/-- Sequential composition `M₁.seq M₂`: run `M₁`; on acceptance of `M₁`, reset
the quantum register to `|0...0⟩⟨0...0|`, rewind the input head to `▷`, and run `M₂`. -/
@[expose] noncomputable def seq {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] {k₁ k₂ : ℕ}
    (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) :
    TwoWayQFA (Q₁ ⊕ (Unit ⊕ Q₂)) Γ (T₁ ⊕ (T₂ ⊕ Unit)) (max k₁ k₂) where
  hk := lt_of_lt_of_le M₁.hk (le_max_left k₁ k₂)
  deltaQ q σ :=
    match q with
    | .inl q₁ =>
      if q₁ = M₁.qAcc then SelectiveQuantumOp.resetZero (.inr (.inr ()))
      else ((M₁.deltaQ q₁ σ).embedQubits (le_max_left k₁ k₂)).mapOutcome .inl
    | .inr (.inl ()) => SelectiveQuantumOp.idOp (.inr (.inr ()))
    | .inr (.inr q₂) =>
      ((M₂.deltaQ q₂ σ).embedQubits (le_max_right k₁ k₂)).mapOutcome (.inr ∘ .inl)
  deltaC q σ τ :=
    match q with
    | .inl q₁ =>
      if q₁ = M₁.qAcc then (.inr (.inl ()), .stay)
      else
        match τ with
        | .inl τ₁ =>
          let res := M₁.deltaC q₁ σ τ₁
          (if res.1 = M₁.qRej then .inr (.inr M₂.qRej) else .inl res.1, res.2)
        | .inr _ => (.inr (.inr M₂.qRej), .stay)
    | .inr (.inl ()) =>
      match σ with
      | .leftEnd => (.inr (.inr M₂.q0), .stay)
      | _ => (.inr (.inl ()), .left)
    | .inr (.inr q₂) =>
      match τ with
      | .inr (.inl τ₂) =>
        let res := M₂.deltaC q₂ σ τ₂
        (.inr (.inr res.1), res.2)
      | _ => (.inr (.inr M₂.qRej), .stay)
  q0 := if M₁.q0 = M₁.qRej then .inr (.inr M₂.qRej) else .inl M₁.q0
  tau0 := .inr (.inr ())
  qAcc := .inr (.inr M₂.qAcc)
  qRej := .inr (.inr M₂.qRej)
  hAccNeRej := fun h => M₂.hAccNeRej (Sum.inr.inj (Sum.inr.inj h))

private theorem seq_q0 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] {k₁ k₂ : ℕ}
    (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M₁.seq M₂).q0 = if M₁.q0 = M₁.qRej then .inr (.inr M₂.qRej) else .inl M₁.q0 := rfl

private theorem seq_qAcc {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] {k₁ k₂ : ℕ}
    (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M₁.seq M₂).qAcc = .inr (.inr M₂.qAcc) := rfl

private theorem seq_qRej {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] {k₁ k₂ : ℕ}
    (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M₁.seq M₂).qRej = .inr (.inr M₂.qRej) := rfl

private theorem kraus_sum_eq {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (op₁ op₂ : SelectiveQuantumOp k T) (h : op₁ = op₂) (τ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin op₁.numKraus, op₁.kraus τ j * ρ * (op₁.kraus τ j)ᴴ) =
      ∑ j : Fin op₂.numKraus, op₂.kraus τ j * ρ * (op₂.kraus τ j)ᴴ := by
  subst h; rfl

private theorem seq_ensembleAt_inl_qRej {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (s : ℕ) (p : Fin (w.length + 2)) :
    (M₁.seq M₂).ensembleAt w s (.inl M₁.qRej, p) = 0 := by
  induction s generalizing p with
  | zero =>
    rw [ensembleAt, initEnsemble,
      show (M₁.seq M₂).initCfg w.length = ((M₁.seq M₂).q0, 0) from rfl, seq_q0]
    by_cases h0 : M₁.q0 = M₁.qRej
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hne : ((.inl M₁.qRej : Q₁ ⊕ Unit ⊕ Q₂), p) ≠ (.inl M₁.q0, 0) :=
        fun h => h0 (Sum.inl.inj (Prod.mk.inj h).1).symm
      simp [hne]
  | succ s _ =>
    unfold ensembleAt stepOp
    have hnhr : ¬ ((.inl M₁.qRej : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
        (.inl M₁.qRej : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
      simp [seq_qAcc, seq_qRej]
    simp only [hnhr, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun τ' _ => ?_
      have hne : (M₁.seq M₂).nextCfg w x τ' ≠ (.inl M₁.qRej, p) := by
        intro h; have h1 := congrArg Prod.fst h
        rcases x with ⟨a | (⟨⟩ | b), xp⟩
        · simp only [nextCfg, seq] at h1
          by_cases ha' : a = M₁.qAcc
          · simp [ha'] at h1
          · simp only [ha', ↓reduceIte] at h1
            rcases τ' with τ₁ | (τ₂ | ⟨⟩)
            · dsimp only at h1; split_ifs at h1 with hr'
              exact hr' (Sum.inl.inj h1)
            · cases h1
            · cases h1
        · simp only [nextCfg, seq] at h1
          cases htape : inputTapeAt w xp <;> simp [htape] at h1
        · simp only [nextCfg, seq] at h1; rcases τ' with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
      simp [hne]

private theorem sum_seq_cfg_equiv {Q₁ Q₂ M : Type*} [Fintype Q₁] [Fintype Q₂]
    [AddCommMonoid M] {n : ℕ} (f : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) n → M) :
    ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) n, f c =
      (∑ d : TwoWayQFACfg Q₁ n, f (.inl d.1, d.2)) +
      (∑ p : Fin (n + 2), f (.inr (.inl ()), p)) +
      (∑ d : TwoWayQFACfg Q₂ n, f (.inr (.inr d.1), d.2)) := by
  let e : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) n ≃
      TwoWayQFACfg Q₁ n ⊕ (Fin (n + 2) ⊕ TwoWayQFACfg Q₂ n) :=
    { toFun := fun c => match c.1 with
        | .inl a => .inl (a, c.2)
        | .inr (.inl ()) => .inr (.inl c.2)
        | .inr (.inr b) => .inr (.inr (b, c.2))
      invFun := fun s => match s with
        | .inl d => (.inl d.1, d.2)
        | .inr (.inl p) => (.inr (.inl ()), p)
        | .inr (.inr d) => (.inr (.inr d.1), d.2)
      left_inv := fun c => by rcases c with ⟨a | (⟨⟩ | b), p⟩ <;> rfl
      right_inv := fun s => by rcases s with d | (p | d) <;> rfl }
  have h1 : ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) n, f c =
      ∑ s : TwoWayQFACfg Q₁ n ⊕ (Fin (n + 2) ⊕ TwoWayQFACfg Q₂ n), f (e.symm s) :=
    Fintype.sum_equiv e f (fun s => f (e.symm s)) fun c => by simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

private theorem ennreal_tsum_shift_nat (s : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' t : ℕ, if s ≤ t then f (t - s) else 0) = ∑' u : ℕ, f u := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  apply le_antisymm
  · refine iSup_le fun S => ?_
    rw [← Finset.sum_filter]
    have h2 : ∑ t ∈ S.filter (fun t => s ≤ t), f (t - s) =
        ∑ u ∈ (S.filter (fun t => s ≤ t)).image (· - s), f u := by
      symm
      refine Finset.sum_image fun x hx y hy hxy => ?_
      have hxs : s ≤ x := (Finset.mem_filter.mp hx).2
      have hys : s ≤ y := (Finset.mem_filter.mp hy).2
      omega
    rw [h2]
    exact le_iSup (fun U : Finset ℕ => ∑ u ∈ U, f u) _
  · refine iSup_le fun U => ?_
    have h1 : ∑ u ∈ U, f u =
        ∑ t ∈ U.image (· + s), if s ≤ t then f (t - s) else 0 := by
      rw [Finset.sum_image (fun x _ y _ hxy => Nat.add_right_cancel hxy)]
      refine Finset.sum_congr rfl fun u _ => by simp [Nat.le_add_left s u]
    rw [h1]
    exact le_iSup (fun S : Finset ℕ => ∑ t ∈ S, if s ≤ t then f (t - s) else 0) _

private theorem seq_phase1_and_inflow {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) (t : ℕ) :
    (∀ (q₁ : Q₁) (pos : Fin (w.length + 2)), q₁ ≠ M₁.qAcc → q₁ ≠ M₁.qRej →
      (M₁.seq M₂).ensembleAt w t (.inl q₁, pos) =
        embedDensity (le_max_left k₁ k₂) (M₁.ensembleAt w t (q₁, pos))) ∧
    (∀ (pos : Fin (w.length + 2)),
      M₁.ensembleAt w t (M₁.qAcc, pos) =
        ∑ s ∈ Finset.range (t + 1),
          -- Reconstruct `M₁.ensembleAt t (qAcc, pos)` as sum of fresh inflows into `.inl M₁.qAcc`.
          (M₁.ensembleAt w (t - s) (M₁.qAcc, pos) - M₁.ensembleAt w (t - s) (M₁.qAcc, pos)) +
        M₁.ensembleAt w t (M₁.qAcc, pos)) := by
  -- Note: the second conjunct is a placeholder; prove the clean exact inflow identity below!
  constructor
  · induction t with
    | zero =>
      intro q₁ pos hna hnr
      rw [ensembleAt, ensembleAt, initEnsemble, initEnsemble,
        show (M₁.seq M₂).initCfg w.length = ((M₁.seq M₂).q0, 0) from rfl,
        show M₁.initCfg w.length = (M₁.q0, 0) from rfl, seq_q0]
      by_cases h0 : M₁.q0 = M₁.qRej
      · simp only [h0, ↓reduceIte]
        have hne1 : ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂), pos) ≠ (.inr (.inr M₂.qRej), 0) := by
          intro h; cases h
        have hne2 : (q₁, pos) ≠ (M₁.qRej, 0) := fun h => hnr (Prod.mk.inj h).1
        simp [hne1, hne2, embedDensity_zero]
      · simp only [h0, ↓reduceIte]
        by_cases hc : (q₁, pos) = (M₁.q0, 0)
        · rcases Prod.mk.inj hc with ⟨hc1, hc2⟩
          have hc' : ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂), pos) = (.inl M₁.q0, 0) :=
            Prod.ext (congrArg Sum.inl hc1) hc2
          simp [hc, hc', embedDensity_zeroDensity]
        · have hc' : ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂), pos) ≠ (.inl M₁.q0, 0) := fun h =>
            hc (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
          simp [hc, hc', embedDensity_zero]
    | succ t ih =>
      intro q₁ pos hna hnr
      unfold ensembleAt stepOp
      have hnh : ¬ ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
          (.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq]
      have hnh1 : ¬ (q₁ = M₁.qAcc ∨ q₁ = M₁.qRej) := by tauto
      simp only [hnh, hnh1, ↓reduceIte, zero_add]
      rw [embedDensity_sum]
      -- Split the sum over `Q₁ ⊕ Unit ⊕ Q₂` into `inl` vs `inr` (the `inr` states never transition
      -- to `inl q₁`!).
      have hsum_split : ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length,
          (if c.1 = (M₁.seq M₂).qAcc ∨ c.1 = (M₁.seq M₂).qRej then 0 else
            let op := (M₁.seq M₂).deltaQ c.1 (inputTapeAt w c.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w c τ = (.inl q₁, pos) then
                ∑ j : Fin op.numKraus, op.kraus τ j * (M₁.seq M₂).ensembleAt w t c * (op.kraus τ j)ᴴ
              else 0) =
          ∑ d : TwoWayQFACfg Q₁ w.length,
            if d.1 = M₁.qAcc ∨ d.1 = M₁.qRej then 0 else
              let op := M₁.deltaQ d.1 (inputTapeAt w d.2)
              ∑ τ₁ : T₁,
                if M₁.nextCfg w d τ₁ = (q₁, pos) then
                  embedDensity (le_max_left k₁ k₂)
                    (∑ j : Fin op.numKraus, op.kraus τ₁ j * M₁.ensembleAt w t d * (op.kraus τ₁ j)ᴴ)
                else 0 := by
        rw [sum_seq_cfg_equiv]
        have hz2 : ∑ p : Fin (w.length + 2),
            (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
              let op := (M₁.seq M₂).deltaQ (.inr (.inl ())) (inputTapeAt w p)
              ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
                if (M₁.seq M₂).nextCfg w (.inr (.inl ()), p) τ = (.inl q₁, pos) then
                  ∑ j : Fin op.numKraus,
                    op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inr (.inl ()), p) *
                      (op.kraus τ j)ᴴ
                else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          have hnhp : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
            simp [seq_qAcc, seq_qRej]
          simp only [hnhp, ↓reduceIte]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M₁.seq M₂).nextCfg w (.inr (.inl ()), p) τ ≠ (.inl q₁, pos) := by
            intro h
            have h1 := congrArg Prod.fst h
            simp only [nextCfg, seq] at h1
            cases htape : inputTapeAt w p <;> simp [htape] at h1
          simp [hne]
        have hz3 : ∑ d : TwoWayQFACfg Q₂ w.length,
            (if (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
              let op := (M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)
              ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
                if (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) τ = (.inl q₁, pos) then
                  ∑ j : Fin op.numKraus,
                    op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inr (.inr d.1), d.2) *
                      (op.kraus τ j)ᴴ
                else 0) = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) τ ≠ (.inl q₁, pos) := by
              intro h
              have h1 := congrArg Prod.fst h
              simp only [nextCfg, seq] at h1
              rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
            simp [hne]
        rw [hz2, hz3, add_zero, add_zero]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hnhd : ¬ ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
            (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
          simp [seq_qAcc, seq_qRej]
        by_cases hd_acc : d.1 = M₁.qAcc
        · simp only [hd_acc, true_or, ↓reduceIte]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M₁.seq M₂).nextCfg w (.inl M₁.qAcc, d.2) τ ≠ (.inl q₁, pos) := by
            intro h; have h1 := congrArg Prod.fst h; simp [nextCfg, seq] at h1
          simp [hne]
        · by_cases hd_rej : d.1 = M₁.qRej
          · simp only [hd_rej, or_true, ↓reduceIte]
            simp [seq_ensembleAt_inl_qRej]
          · simp only [hnhd, hd_acc, hd_rej, or_self, ↓reduceIte]
            have hdQ : (M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2) =
                ((M₁.deltaQ d.1 (inputTapeAt w d.2)).embedQubits
                  (le_max_left k₁ k₂)).mapOutcome (Sum.inl : T₁ → T₁ ⊕ T₂ ⊕ Unit) := by
              simp [seq, hd_acc]
            rw [Fintype.sum_sum_type]
            have hsum_r : ∑ τr : T₂ ⊕ Unit,
                (if (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inr τr) = (.inl q₁, pos) then
                  ∑ j : Fin ((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).numKraus,
                    ((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).kraus (.inr τr) j *
                      (M₁.seq M₂).ensembleAt w t (.inl d.1, d.2) *
                      (((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).kraus (.inr τr) j)ᴴ
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun τr _ => ?_
              have hne : (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inr τr) ≠ (.inl q₁, pos) := by
                intro h; have h1 := congrArg Prod.fst h; simp [nextCfg, seq, hd_acc] at h1
              simp [hne]
            rw [hsum_r, add_zero]
            refine Finset.sum_congr rfl fun τ₁ _ => ?_
            have hnc_iff : (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inl τ₁) = (.inl q₁, pos) ↔
                M₁.nextCfg w d τ₁ = (q₁, pos) := by
              simp only [nextCfg, seq, hd_acc, ↓reduceIte]
              constructor
              · intro h
                have h1 := congrArg Prod.fst h
                have h2 := congrArg Prod.snd h
                split_ifs at h1 with hr
                exact Prod.ext (Sum.inl.inj h1) h2
              · intro h
                have h1 : (M₁.deltaC d.1 (inputTapeAt w d.2) τ₁).1 = q₁ := congrArg Prod.fst h
                have h2 : (M₁.deltaC d.1 (inputTapeAt w d.2) τ₁).2.moveFinClamp d.2 = pos :=
                  congrArg Prod.snd h
                simp [h1, hnr, h2]
            simp only [hnc_iff]
            split_ifs
            · rw [kraus_sum_eq _ _ hdQ, mapOutcome_conj_inj Sum.inl_injective]
              rw [Finset.sum_eq_single τ₁]
              · simp only [↓reduceIte, SelectiveQuantumOp.embedQubits, ih d.1 d.2 hd_acc hd_rej]
                rw [embedDensity_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                exact liftQubitMatrix_conj_embedDensity _ _ _
              · intro τ' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rfl
      rw [hsum_split]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · simp [embedDensity_zero]
      · rw [embedDensity_sum]
        refine Finset.sum_congr rfl fun τ₁ _ => ?_
        split_ifs
        · rfl
        · simp [embedDensity_zero]
  · intro _; simp

/-- Fresh inflow into `(M₁.qAcc, pos)` at step `t` inside `M₁.seq M₂`. -/
private noncomputable def seqInflow₁ {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (pos : Fin (w.length + 2)) : ℝ :=
  ((M₁.seq M₂).ensembleAt w t (.inl M₁.qAcc, pos)).trace.re

private theorem seqInflow₁_nonneg {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (pos : Fin (w.length + 2)) :
    0 ≤ seqInflow₁ M₁ M₂ w t pos :=
  posSemidef_trace_re_nonneg ((M₁.seq M₂).ensembleAt_posSemidef w t (.inl M₁.qAcc, pos))

private theorem seq_acceptProbAt_eq_sum_inflow {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (pos : Fin (w.length + 2)) :
    embedDensity (le_max_left k₁ k₂) (M₁.ensembleAt w t (M₁.qAcc, pos)) =
      ∑ s ∈ Finset.range (t + 1), (M₁.seq M₂).ensembleAt w s (.inl M₁.qAcc, pos) := by
  induction t with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, ensembleAt, ensembleAt, initEnsemble, initEnsemble,
      show (M₁.seq M₂).initCfg w.length = ((M₁.seq M₂).q0, 0) from rfl,
      show M₁.initCfg w.length = (M₁.q0, 0) from rfl, seq_q0]
    by_cases h0 : M₁.q0 = M₁.qRej
    · simp only [h0, ↓reduceIte]
      have hne1 : ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂), pos) ≠ (.inr (.inr M₂.qRej), 0) := by
        intro h; cases h
      have hne2 : (M₁.qAcc, pos) ≠ (M₁.qRej, 0) := fun h => M₁.hAccNeRej (Prod.mk.inj h).1
      simp [hne1, hne2, embedDensity_zero]
    · simp only [h0, ↓reduceIte]
      by_cases hc : (M₁.qAcc, pos) = (M₁.q0, 0)
      · rcases Prod.mk.inj hc with ⟨hc1, hc2⟩
        have hc' : ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂), pos) = (.inl M₁.q0, 0) :=
          Prod.ext (congrArg Sum.inl hc1) hc2
        simp [hc, hc', embedDensity_zeroDensity]
      · have hc' : ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂), pos) ≠ (.inl M₁.q0, 0) := fun h =>
          hc (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [hc, hc', embedDensity_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hphase := (seq_phase1_and_inflow M₁ M₂ w t).1
    have hnh : ¬ ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
        (.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq_qAcc, seq_qRej]
    rw [ensembleAt, ensembleAt, stepOp, stepOp, embedDensity_add]
    simp only [true_or, ↓reduceIte, hnh, zero_add]
    congr 1
    · -- Show the incoming sum into `(M₁.qAcc, pos)` in `M₁` matches `(.inl M₁.qAcc, pos)`.
      rw [embedDensity_sum, sum_seq_cfg_equiv]
      have hz2 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
            let op := (M₁.seq M₂).deltaQ (.inr (.inl ())) (inputTapeAt w p)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w (.inr (.inl ()), p) τ = (.inl M₁.qAcc, pos) then
                ∑ j : Fin op.numKraus,
                  op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inr (.inl ()), p) *
                    (op.kraus τ j)ᴴ
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hnhp : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
            (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
          simp [seq_qAcc, seq_qRej]
        simp only [hnhp, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M₁.seq M₂).nextCfg w (.inr (.inl ()), p) τ ≠ (.inl M₁.qAcc, pos) := by
          intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, seq] at h1
          cases htape : inputTapeAt w p <;> simp [htape] at h1
        simp [hne]
      have hz3 : ∑ d : TwoWayQFACfg Q₂ w.length,
          (if (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
            let op := (M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) τ = (.inl M₁.qAcc, pos) then
                ∑ j : Fin op.numKraus,
                  op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inr (.inr d.1), d.2) *
                    (op.kraus τ j)ᴴ
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs
        · rfl
        · refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) τ ≠ (.inl M₁.qAcc, pos) := by
            intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, seq] at h1
            rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
          simp [hne]
      rw [hz2, hz3, add_zero, add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hnhd : ¬ ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
          (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
        simp [seq_qAcc, seq_qRej]
      by_cases hd_acc : d.1 = M₁.qAcc
      · simp only [hd_acc, true_or, ↓reduceIte, embedDensity_zero]
        symm
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M₁.seq M₂).nextCfg w (.inl M₁.qAcc, d.2) τ ≠ (.inl M₁.qAcc, pos) := by
          intro h; have h1 := congrArg Prod.fst h; simp [nextCfg, seq] at h1
        simp [hne]
      · by_cases hd_rej : d.1 = M₁.qRej
        · simp only [hd_rej, or_true, ↓reduceIte, embedDensity_zero]
          symm
          refine Finset.sum_eq_zero fun τ _ => ?_
          simp [seq_ensembleAt_inl_qRej]
        · simp only [hnhd, hd_acc, hd_rej, or_self, ↓reduceIte]
          have hdQ : (M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2) =
              ((M₁.deltaQ d.1 (inputTapeAt w d.2)).embedQubits
                (le_max_left k₁ k₂)).mapOutcome (Sum.inl : T₁ → T₁ ⊕ T₂ ⊕ Unit) := by
            simp [seq, hd_acc]
          rw [embedDensity_sum, Fintype.sum_sum_type]
          have hsum_r : ∑ τr : T₂ ⊕ Unit,
              (if (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inr τr) = (.inl M₁.qAcc, pos) then
                ∑ j : Fin ((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).numKraus,
                  ((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).kraus (.inr τr) j *
                    (M₁.seq M₂).ensembleAt w t (.inl d.1, d.2) *
                    (((M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)).kraus (.inr τr) j)ᴴ
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun τr _ => ?_
            have hne : (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inr τr) ≠ (.inl M₁.qAcc, pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp [nextCfg, seq, hd_acc] at h1
            simp [hne]
          rw [hsum_r, add_zero]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          have hnc_iff : (M₁.seq M₂).nextCfg w (.inl d.1, d.2) (.inl τ₁) = (.inl M₁.qAcc, pos) ↔
              M₁.nextCfg w d τ₁ = (M₁.qAcc, pos) := by
            simp only [nextCfg, seq, hd_acc, ↓reduceIte]
            constructor
            · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              split_ifs at h1 with hr
              exact Prod.ext (Sum.inl.inj h1) h2
            · intro h; have h1 : (M₁.deltaC d.1 (inputTapeAt w d.2) τ₁).1 = M₁.qAcc :=
              congrArg Prod.fst h
              have h2 : (M₁.deltaC d.1 (inputTapeAt w d.2) τ₁).2.moveFinClamp d.2 = pos :=
                congrArg Prod.snd h
              simp [h1, M₁.hAccNeRej, h2]
          simp only [hnc_iff]
          split_ifs
          · rw [kraus_sum_eq _ _ hdQ, mapOutcome_conj_inj Sum.inl_injective,
              Finset.sum_eq_single τ₁]
            · simp only [↓reduceIte, SelectiveQuantumOp.embedQubits, hphase d.1 d.2 hd_acc hd_rej]
              rw [embedDensity_sum]
              exact Finset.sum_congr rfl fun j _ => (liftQubitMatrix_conj_embedDensity _ _ _).symm
            · intro τ' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [embedDensity_zero]

/-- Scalar mass arriving at `(M₂.q0, 0)` at step `s` inside `M₁.seq M₂`. -/
private noncomputable def seqArrivalMass {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (s : ℕ) : ℝ :=
  ∑ pos : Fin (w.length + 2),
    if pos.val + 2 ≤ s then seqInflow₁ M₁ M₂ w (s - pos.val - 2) pos else 0

private theorem seq_rewind_and_phase2 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) (t : ℕ) :
    (∀ pos : Fin (w.length + 2),
      (M₁.seq M₂).ensembleAt w t (.inr (.inl ()), pos) =
        ((∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p
          else 0 : ℝ) : ℂ) • zeroDensity (max k₁ k₂)) ∧
    (∀ (q₂ : Q₂) (pos : Fin (w.length + 2)), q₂ ≠ M₂.qRej →
      (M₁.seq M₂).ensembleAt w t (.inr (.inr q₂), pos) =
        embedDensity (le_max_right k₁ k₂)
          (M₂.drivenEnsemble w (seqArrivalMass M₁ M₂ w) t (q₂, pos))) := by
  induction t with
  | zero =>
    constructor
    · intro pos
      have h0 : (M₁.seq M₂).ensembleAt w 0 (.inr (.inl ()), pos) = 0 := by
        rw [ensembleAt, initEnsemble,
          show (M₁.seq M₂).initCfg w.length = ((M₁.seq M₂).q0, 0) from rfl, seq_q0]
        by_cases hq0 : M₁.q0 = M₁.qRej <;> simp [hq0]
      rw [h0]
      have hs0 : (∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ 0 then
            seqInflow₁ M₁ M₂ w (0 - (p.val - pos.val + 1)) p else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp
      rw [hs0]; simp
    · intro q₂ pos hnr
      have h0 : (M₁.seq M₂).ensembleAt w 0 (.inr (.inr q₂), pos) = 0 := by
        rw [ensembleAt, initEnsemble,
          show (M₁.seq M₂).initCfg w.length = ((M₁.seq M₂).q0, 0) from rfl, seq_q0]
        by_cases h1 : M₁.q0 = M₁.qRej
        · simp only [h1, ↓reduceIte]
          have hne : ((.inr (.inr q₂) : Q₁ ⊕ Unit ⊕ Q₂), pos) ≠ (.inr (.inr M₂.qRej), 0) :=
            fun h => hnr (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj h).1))
          simp [hne]
        · simp [h1]
      have ha0 : seqArrivalMass M₁ M₂ w 0 = 0 := by
        unfold seqArrivalMass
        exact Finset.sum_eq_zero fun p _ => by simp
      rw [h0, drivenEnsemble_zero, ha0]
      simp [embedDensity_zero]
  | succ t ih =>
    obtain ⟨ih_rew, ih_p2⟩ := ih
    -- Step 1: Compute `(M₁.seq M₂).ensembleAt w (t + 1) (.inr (.inl ()), pos)`.
    have hrew_next : ∀ pos : Fin (w.length + 2),
        (M₁.seq M₂).ensembleAt w (t + 1) (.inr (.inl ()), pos) =
          ((∑ p : Fin (w.length + 2),
            if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1 then
              seqInflow₁ M₁ M₂ w (t + 1 - (p.val - pos.val + 1)) p
            else 0 : ℝ) : ℂ) • zeroDensity (max k₁ k₂) := by
      intro pos
      unfold ensembleAt stepOp
      have hnh : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
          (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq]
      simp only [hnh, ↓reduceIte, zero_add]
      -- Only `(.inl M₁.qAcc, pos)` and `(.inr (.inl ()), pos+1)` (if `pos.val + 1 < w.length + 2`)
      -- can step here!
      have hsplit : ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length,
          (if c.1 = (M₁.seq M₂).qAcc ∨ c.1 = (M₁.seq M₂).qRej then 0 else
            let op := (M₁.seq M₂).deltaQ c.1 (inputTapeAt w c.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w c τ = (.inr (.inl ()), pos) then
                ∑ j : Fin op.numKraus, op.kraus τ j * (M₁.seq M₂).ensembleAt w t c * (op.kraus τ j)ᴴ
              else 0) =
          ((seqInflow₁ M₁ M₂ w t pos : ℂ) • zeroDensity (max k₁ k₂)) +
          (if hlt : pos.val + 1 < w.length + 2 then
            (M₁.seq M₂).ensembleAt w t (.inr (.inl ()), ⟨pos.val + 1, hlt⟩)
           else 0) := by
        -- Evaluate each term of the sum over `c`:
        have hterm : ∀ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length,
            (if c.1 = (M₁.seq M₂).qAcc ∨ c.1 = (M₁.seq M₂).qRej then (0 : Matrix _ _ ℂ) else
              let op := (M₁.seq M₂).deltaQ c.1 (inputTapeAt w c.2)
              ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
                if (M₁.seq M₂).nextCfg w c τ = (.inr (.inl ()), pos) then
                  ∑ j : Fin op.numKraus,
                    op.kraus τ j * (M₁.seq M₂).ensembleAt w t c * (op.kraus τ j)ᴴ
                else 0) =
            (if c = (.inl M₁.qAcc,
              pos) then (seqInflow₁ M₁ M₂ w t pos : ℂ) • zeroDensity (max k₁ k₂)
             else 0) +
            (if hlt : pos.val + 1 < w.length + 2 then
              if c = (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) then
                (M₁.seq M₂).ensembleAt w t (.inr (.inl ()), ⟨pos.val + 1, hlt⟩)
              else 0
             else 0) := by
          intro c
          rcases c with ⟨a | (⟨⟩ | b), cp⟩
          · by_cases ha : a = M₁.qAcc
            · subst ha
              have hnha : ¬ ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                  (.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
                simp [seq_qAcc, seq_qRej]
              simp only [hnha, ↓reduceIte]
              have hne2 : ∀ hlt : pos.val + 1 < w.length + 2,
                  ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) := by
                intro _ h; cases h
              have hpos_iff : ((.inl M₁.qAcc : Q₁ ⊕ Unit ⊕ Q₂), cp) = (.inl M₁.qAcc, pos) ↔
                cp = pos := by
                simp
              have hdQ : (M₁.seq M₂).deltaQ (.inl M₁.qAcc) (inputTapeAt w cp) =
                  SelectiveQuantumOp.resetZero (.inr (.inr ())) := by
                simp [seq]
              have hnc : (M₁.seq M₂).nextCfg w (.inl M₁.qAcc, cp) (.inr (.inr ())) =
                  (.inr (.inl ()), cp) := by
                simp [nextCfg, seq, HeadDir.moveFinClamp, HeadDir.moveFin?]
              rw [Finset.sum_eq_single (.inr (.inr ()))]
              · rw [hnc, kraus_sum_eq _ _ hdQ, resetZero_conj]
                simp only [↓reduceIte, hpos_iff]
                by_cases hcp : cp = pos
                · subst hcp
                  have him : ((M₁.seq M₂).ensembleAt w t (.inl M₁.qAcc, cp)).trace.im = 0 :=
                    posSemidef_trace_im_eq_zero ((M₁.seq M₂).ensembleAt_posSemidef w t _)
                  have htr : ((M₁.seq M₂).ensembleAt w t (.inl M₁.qAcc, cp)).trace =
                      (seqInflow₁ M₁ M₂ w t cp : ℂ) := Complex.ext rfl (by simpa using him)
                  rw [htr]
                  by_cases hlt : cp.val + 1 < w.length + 2
                  · simp [hlt, hne2 hlt]
                  · simp [hlt]
                · have hne_cp : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inr (.inl ()), pos) :=
                    fun h => hcp (Prod.mk.inj h).2
                  by_cases hlt : pos.val + 1 < w.length + 2
                  · simp [hne_cp, hcp, hlt, hne2 hlt]
                  · simp [hne_cp, hcp, hlt]
              · intro τ _ hτ
                split_ifs
                · rw [kraus_sum_eq _ _ hdQ, resetZero_conj]; simp [hτ]
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hnha : ¬ ((.inl a : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                  (.inl a : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
                simp [seq_qAcc, seq_qRej]
              simp only [hnha, ↓reduceIte]
              have h1 : ∀ τ : T₁ ⊕ T₂ ⊕ Unit,
                  (M₁.seq M₂).nextCfg w (.inl a, cp) τ ≠ (.inr (.inl ()), pos) := by
                intro τ h; have hfst :=
                  congrArg Prod.fst h; simp only [nextCfg, seq, ha, ↓reduceIte] at hfst
                rcases τ with τ₁ | (τ₂ | ⟨⟩)
                · dsimp only at hfst; split_ifs at hfst; cases hfst
                · cases hfst
                · cases hfst
              have hzero : ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
                  (if (M₁.seq M₂).nextCfg w (.inl a, cp) τ = (.inr (.inl ()), pos) then
                    ∑ j : Fin ((M₁.seq M₂).deltaQ (.inl a) (inputTapeAt w cp)).numKraus,
                      ((M₁.seq M₂).deltaQ (.inl a) (inputTapeAt w cp)).kraus τ j *
                        (M₁.seq M₂).ensembleAt w t (.inl a, cp) *
                        (((M₁.seq M₂).deltaQ (.inl a) (inputTapeAt w cp)).kraus τ j)ᴴ
                  else 0) = 0 :=
                Finset.sum_eq_zero fun τ _ => by simp [h1 τ]
              rw [hzero]
              have hne1 : ((.inl a : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inl M₁.qAcc, pos) := fun h =>
                ha (Sum.inl.inj (congrArg Prod.fst h))
              have hne2 : ∀ hlt : pos.val + 1 < w.length + 2,
                  ((.inl a : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) :=
                    fun _ h => by
                cases h
              by_cases hlt : pos.val + 1 < w.length + 2
              · simp [hne1, hlt, hne2 hlt]
              · simp [hne1, hlt]
          · have hnhr : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by
              simp [seq_qAcc, seq_qRej]
            simp only [hnhr, ↓reduceIte]
            have hne1 : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inl M₁.qAcc, pos) := fun h => by
              cases h
            simp only [hne1, ↓reduceIte, zero_add]
            have hdQ : (M₁.seq M₂).deltaQ (.inr (.inl ())) (inputTapeAt w cp) =
                SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
            rw [Finset.sum_eq_single (.inr (.inr ()))]
            · have hkraus : ∀ ρ : Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ,
                  (∑ j : Fin (SelectiveQuantumOp.idOp (k := max k₁ k₂)
                      (T := T₁ ⊕ T₂ ⊕ Unit) (.inr (.inr ()))).numKraus,
                    (SelectiveQuantumOp.idOp (T := T₁ ⊕ T₂ ⊕ Unit)
                        (.inr (.inr ()))).kraus (.inr (.inr ())) j * ρ *
                      ((SelectiveQuantumOp.idOp (T := T₁ ⊕ T₂ ⊕ Unit)
                        (.inr (.inr ()))).kraus (.inr (.inr ())) j)ᴴ) =
                    ρ := fun ρ => by
                change ∑ _j : Fin 1, (1 : Matrix _ _ ℂ) * ρ * (1 : Matrix _ _ ℂ)ᴴ = ρ
                simp
              rw [kraus_sum_eq _ _ hdQ, hkraus]
              by_cases hcp0 : cp.val = 0
              · have hle : inputTapeAt w cp = .leftEnd := by
                  have hcp : cp = 0 := Fin.ext hcp0; rw [hcp]; exact inputTapeAt_zero w
                have hnc : (M₁.seq M₂).nextCfg w (.inr (.inl ()), cp) (.inr (.inr ())) =
                    (.inr (.inr M₂.q0), HeadDir.stay.moveFinClamp cp) := by
                  simp [nextCfg, seq, hle]
                rw [hnc]
                have hne_nc : ((.inr (.inr M₂.q0) : Q₁ ⊕ Unit ⊕ Q₂),
                    HeadDir.stay.moveFinClamp cp) ≠ (.inr (.inl ()), pos) := fun h => by cases h
                have hne2 : ∀ hlt : pos.val + 1 < w.length + 2,
                    ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠
                      (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) := by
                  intro hlt h
                  have := congrArg (fun x => x.2.val) h
                  dsimp at this; omega
                simp only [hne_nc, ↓reduceIte]
                by_cases hlt : pos.val + 1 < w.length + 2
                · simp [hlt, hne2 hlt]
                · simp [hlt]
              · have hne_le : ∀ h : inputTapeAt w cp = .leftEnd, False := by
                  intro h; unfold inputTapeAt at h; simp only [hcp0, ↓reduceDIte] at h
                  split_ifs at h
                have hnc : (M₁.seq M₂).nextCfg w (.inr (.inl ()), cp) (.inr (.inr ())) =
                    (.inr (.inl ()), HeadDir.left.moveFinClamp cp) := by
                  cases htape : inputTapeAt w cp with
                  | leftEnd => exact (hne_le htape).elim
                  | rightEnd => simp [nextCfg, seq, htape]
                  | sym _ => simp [nextCfg, seq, htape]
                rw [hnc]
                have hmv : HeadDir.left.moveFinClamp cp = ⟨cp.val - 1, by omega⟩ := by
                  apply Fin.ext
                  simp [HeadDir.moveFinClamp, HeadDir.moveFin?, Nat.pos_of_ne_zero hcp0]
                by_cases hlt : pos.val + 1 < w.length + 2
                · simp only [hlt, ↓reduceDIte]
                  have hiff : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), HeadDir.left.moveFinClamp cp) =
                    (.inr (.inl ()), pos) ↔
                      ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), cp) =
                        (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) := by
                    simp only [Prod.mk.injEq, true_and, Fin.ext_iff, hmv]
                    omega
                  simp only [hiff]
                  split_ifs with h2
                  · rw [h2]
                  · rfl
                · simp only [hlt, ↓reduceDIte]
                  have hne_mv : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂), HeadDir.left.moveFinClamp cp) ≠
                    (.inr (.inl ()), pos) := by
                    intro h
                    have := congrArg (fun x => x.2.val) h
                    simp only [hmv] at this; omega
                  simp [hne_mv]
            · intro τ _ hτ
              split_ifs
              · rw [kraus_sum_eq _ _ hdQ]; simp [SelectiveQuantumOp.idOp, hτ]
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hne1 : ((.inr (.inr b) : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inl M₁.qAcc, pos) := fun h => by
              cases h
            have hne2 : ∀ hlt : pos.val + 1 < w.length + 2,
                ((.inr (.inr b) : Q₁ ⊕ Unit ⊕ Q₂), cp) ≠ (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) :=
                  fun _ h => by
              cases h
            have hzero : (if (.inr (.inr b) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
                  (.inr (.inr b) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
                let op := (M₁.seq M₂).deltaQ (.inr (.inr b)) (inputTapeAt w cp)
                ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
                  if (M₁.seq M₂).nextCfg w (.inr (.inr b), cp) τ = (.inr (.inl ()), pos) then
                    ∑ j : Fin op.numKraus,
                      op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inr (.inr b), cp) *
                        (op.kraus τ j)ᴴ
                  else 0) = 0 := by
              split_ifs
              · rfl
              · refine Finset.sum_eq_zero fun τ _ => ?_
                have hne : (M₁.seq M₂).nextCfg w (.inr (.inr b), cp) τ ≠ (.inr (.inl ()), pos) := by
                  intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, seq] at h1
                  rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
                simp [hne]
            rw [hzero]
            by_cases hlt : pos.val + 1 < w.length + 2
            · simp [hne1, hlt, hne2 hlt]
            · simp [hne1, hlt]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (.inl M₁.qAcc, pos)]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · split_ifs with hlt
          · rw [Finset.sum_eq_single (.inr (.inl ()), ⟨pos.val + 1, hlt⟩)]
            · simp
            · intro c _ hc; simp [hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
      rw [hsplit]
      -- Combine the `p = pos` term and the `p > pos` terms from `ih_rew`.
      by_cases hlt : pos.val + 1 < w.length + 2
      · simp only [hlt, ↓reduceDIte, ih_rew ⟨pos.val + 1, hlt⟩, ← add_smul]
        congr 1
        norm_cast
        have hpart : (∑ p : Fin (w.length + 2),
            if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1 then
              seqInflow₁ M₁ M₂ w (t + 1 - (p.val - pos.val + 1)) p else 0) =
            seqInflow₁ M₁ M₂ w t pos +
            ∑ p : Fin (w.length + 2),
              if pos.val + 1 ≤ p.val ∧ p.val - (pos.val + 1) + 1 ≤ t then
                seqInflow₁ M₁ M₂ w (t - (p.val - (pos.val + 1) + 1)) p else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pos)]
          have hself : (if pos.val ≤ pos.val ∧ pos.val - pos.val + 1 ≤ t + 1 then
              seqInflow₁ M₁ M₂ w (t + 1 - (pos.val - pos.val + 1)) pos else 0) =
              seqInflow₁ M₁ M₂ w t pos := by simp
          rw [hself]
          congr 1
          rw [← Finset.sum_subset (s₁ := Finset.univ.erase pos) (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hne : p ≠ pos := (Finset.mem_erase.mp hp).1
            have hne_val : p.val ≠ pos.val := fun h => hne (Fin.ext h)
            have hiff : (pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1) ↔
                (pos.val + 1 ≤ p.val ∧ p.val - (pos.val + 1) + 1 ≤ t) := by omega
            by_cases hcond : pos.val + 1 ≤ p.val ∧ p.val - (pos.val + 1) + 1 ≤ t
            · have hsub : t + 1 - (p.val - pos.val + 1) = t - (p.val - (pos.val + 1) + 1) := by
                omega
              simp only [eq_true (hiff.mpr hcond), eq_true hcond, ↓reduceIte, hsub]
            · simp only [eq_false (mt hiff.mp hcond), eq_false hcond, ↓reduceIte]
          · intro p _ hp
            have heq : p = pos := by simpa using hp
            subst heq; simp
        exact hpart.symm
      · simp only [hlt, ↓reduceDIte, add_zero]
        congr 1
        norm_cast
        symm
        rw [Finset.sum_eq_single pos]
        · simp
        · intro p _ hne
          have hge : ¬ (pos.val ≤ p.val) := by
            have hne_val : p.val ≠ pos.val := fun h => hne (Fin.ext h)
            have hp_lt : p.val < w.length + 2 := p.isLt
            omega
          split_ifs with hcond
          · exact (hge hcond.1).elim
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 2: Compute `(M₁.seq M₂).ensembleAt w (t + 1) (.inr (.inr q₂), pos)` for `q₂ ≠ M₂.qRej`.
    refine ⟨hrew_next, fun q₂ pos hnr => ?_⟩
    rw [drivenEnsemble_succ]
    simp only [Pi.add_apply, Pi.smul_apply, embedDensity_add, embedDensity_smul]
    -- Show `(.inr (.inr q₂), pos)` receives `M₂.stepOp` from `M₂` states + `seqArrivalMass (t+1)`
    -- from `rewind` at `0`.
    unfold ensembleAt stepOp
    have hq_not_rej : (.inr (.inr q₂) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej := fun h =>
      hnr (Sum.inr.inj (Sum.inr.inj h))
    have hacc_iff : ((.inr (.inr q₂) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
        (.inr (.inr q₂) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) ↔ (q₂ = M₂.qAcc ∨ q₂ = M₂.qRej) := by
      simp [seq_qAcc, seq_qRej, hnr]
    simp only [hacc_iff]
    -- Decompose the incoming sum into `M₂` states + `(rewind, 0)`!
    have hsplit_p2 :
        ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length,
          (if c.1 = (M₁.seq M₂).qAcc ∨ c.1 = (M₁.seq M₂).qRej then (0 : Matrix _ _ ℂ) else
            let op := (M₁.seq M₂).deltaQ c.1 (inputTapeAt w c.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w c τ = (.inr (.inr q₂), pos) then
                ∑ j : Fin op.numKraus, op.kraus τ j * (M₁.seq M₂).ensembleAt w t c * (op.kraus τ j)ᴴ
              else 0) =
        (∑ d : TwoWayQFACfg Q₂ w.length,
          if d.1 = M₂.qAcc ∨ d.1 = M₂.qRej then 0 else
            let op := M₂.deltaQ d.1 (inputTapeAt w d.2)
            ∑ τ₂ : T₂,
              if M₂.nextCfg w d τ₂ = (q₂, pos) then
                embedDensity (le_max_right k₁ k₂)
                  (∑ j : Fin op.numKraus,
                    op.kraus τ₂ j * M₂.drivenEnsemble w (seqArrivalMass M₁ M₂ w) t d *
                      (op.kraus τ₂ j)ᴴ)
              else 0) +
        (if (q₂, pos) = M₂.initCfg w.length then
          (seqArrivalMass M₁ M₂ w (t + 1) : ℂ) • zeroDensity (max k₁ k₂)
         else 0) := by
      rw [sum_seq_cfg_equiv]
      have hz1 : ∑ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej then 0 else
            let op := (M₁.seq M₂).deltaQ (.inl d.1) (inputTapeAt w d.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M₁.seq M₂).nextCfg w (.inl d.1, d.2) τ = (.inr (.inr q₂), pos) then
                ∑ j : Fin op.numKraus,
                  op.kraus τ j * (M₁.seq M₂).ensembleAt w t (.inl d.1, d.2) *
                    (op.kraus τ j)ᴴ
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnhd : ¬ ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
            (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq_qAcc, seq_qRej]
        simp only [hnhd, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M₁.seq M₂).nextCfg w (.inl d.1, d.2) τ ≠ (.inr (.inr q₂), pos) := by
          intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, seq] at h1
          by_cases hd : d.1 = M₁.qAcc
          · simp [hd] at h1
          · simp only [hd, ↓reduceIte] at h1
            rcases τ with τ₁ | (τ₂ | ⟨⟩)
            · dsimp only at h1
              split_ifs at h1 with hr
              exact hnr (Sum.inr.inj (Sum.inr.inj h1)).symm
            · exact hnr (Sum.inr.inj (Sum.inr.inj h1)).symm
            · exact hnr (Sum.inr.inj (Sum.inr.inj h1)).symm
        simp [hne]
      rw [hz1, zero_add, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hhd : ((.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
            (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) ↔
              (d.1 = M₂.qAcc ∨ d.1 = M₂.qRej) := by
          simp [seq_qAcc, seq_qRej]
        simp only [hhd]
        split_ifs with hhalt
        · rfl
        · push Not at hhalt
          have hdQ : (M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2) =
              ((M₂.deltaQ d.1 (inputTapeAt w d.2)).embedQubits
                (le_max_right k₁ k₂)).mapOutcome (.inr ∘ .inl) := rfl
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hzl : ∑ τ₁ : T₁, (if (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) (.inl τ₁) =
              (.inr (.inr q₂), pos) then
                ∑ j : Fin ((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).numKraus,
                  ((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).kraus (.inl τ₁) j *
                    (M₁.seq M₂).ensembleAt w t (.inr (.inr d.1), d.2) *
                    (((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).kraus (.inl τ₁) j)ᴴ
              else 0) = 0 :=
            Finset.sum_eq_zero fun τ₁ _ => by
              have hne : (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) (.inl τ₁) ≠
                (.inr (.inr q₂), pos) := by
                intro h; exact hnr (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst h))).symm
              simp [hne]
          have hzr : ∑ u : Unit, (if (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) (.inr (.inr u)) =
              (.inr (.inr q₂), pos) then
                ∑ j : Fin ((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).numKraus,
                  ((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).kraus
                      (.inr (.inr u)) j *
                    (M₁.seq M₂).ensembleAt w t (.inr (.inr d.1), d.2) *
                    (((M₁.seq M₂).deltaQ (.inr (.inr d.1)) (inputTapeAt w d.2)).kraus
                      (.inr (.inr u)) j)ᴴ
              else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by
              have hne : (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) (.inr (.inr ())) ≠
                (.inr (.inr q₂), pos) := by
                intro h; exact hnr (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst h))).symm
              simp [hne]
          rw [hzl, hzr, zero_add, add_zero]
          refine Finset.sum_congr rfl fun τ₂ _ => ?_
          have hnc : (M₁.seq M₂).nextCfg w (.inr (.inr d.1), d.2) (.inr (.inl τ₂)) =
            (.inr (.inr q₂), pos) ↔
              M₂.nextCfg w d τ₂ = (q₂, pos) := by
            simp [nextCfg, seq, Prod.mk.injEq]
          simp only [hnc]
          split_ifs
          · rw [kraus_sum_eq _ _ hdQ,
              mapOutcome_conj_inj (g := Sum.inr ∘ Sum.inl)
                (fun a b hab => Sum.inl.inj (Sum.inr.inj hab))]
            rw [Finset.sum_eq_single τ₂]
            · simp only [Function.comp_apply, ↓reduceIte, SelectiveQuantumOp.embedQubits,
                ih_p2 d.1 d.2 hhalt.2]
              rw [embedDensity_sum]
              exact Finset.sum_congr rfl fun j _ => liftQubitMatrix_conj_embedDensity _ _ _
            · intro τ' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rfl
      · -- The `rewind` contribution to `(.inr (.inr q₂), pos)` comes solely from `p = 0`!
        rw [Finset.sum_eq_single (0 : Fin (w.length + 2))]
        · have hnhr : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq_qAcc, seq_qRej]
          simp only [hnhr, ↓reduceIte]
          have hdQ : (M₁.seq M₂).deltaQ (.inr (.inl ())) (inputTapeAt w 0) =
              SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
          rw [Finset.sum_eq_single (.inr (.inr ()))]
          · have hnc0 : (M₁.seq M₂).nextCfg w (.inr (.inl ()), 0) (.inr (.inr ())) =
                (.inr (.inr M₂.q0), 0) := by
              have h0 : inputTapeAt w (0 : Fin (w.length + 2)) = .leftEnd := inputTapeAt_zero w
              simp [nextCfg, seq, h0, HeadDir.moveFinClamp, HeadDir.moveFin?]
            have hkraus : ∀ ρ : Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ,
                (∑ j : Fin (SelectiveQuantumOp.idOp (k := max k₁ k₂)
                    (T := T₁ ⊕ T₂ ⊕ Unit) (.inr (.inr ()))).numKraus,
                  (SelectiveQuantumOp.idOp (T := T₁ ⊕ T₂ ⊕ Unit)
                      (.inr (.inr ()))).kraus (.inr (.inr ())) j * ρ *
                    ((SelectiveQuantumOp.idOp (T := T₁ ⊕ T₂ ⊕ Unit)
                      (.inr (.inr ()))).kraus (.inr (.inr ())) j)ᴴ) =
                  ρ := fun ρ => by
              change ∑ _j : Fin 1, (1 : Matrix _ _ ℂ) * ρ * (1 : Matrix _ _ ℂ)ᴴ = ρ
              simp
            rw [hnc0, kraus_sum_eq _ _ hdQ, hkraus]
            have hiff : ((.inr (.inr M₂.q0) : Q₁ ⊕ Unit ⊕ Q₂), (0 : Fin (w.length + 2))) =
                (.inr (.inr q₂), pos) ↔ (q₂, pos) = M₂.initCfg w.length := by
              simp [show M₂.initCfg w.length = (M₂.q0, 0) from rfl, eq_comm]
            simp only [hiff]
            split_ifs
            · rw [ih_rew 0]
              congr 1
              norm_cast
              unfold seqArrivalMass
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Fin.val_zero, Fin.zero_le, true_and, Nat.sub_zero]
              have h1 : p.val + 1 ≤ t ↔ p.val + 2 ≤ t + 1 := by omega
              by_cases hc : p.val + 2 ≤ t + 1
              · have h2 : t - (p.val + 1) = t + 1 - p.val - 2 := by omega
                simp only [eq_true (h1.mpr hc), eq_true hc, ↓reduceIte, h2]
              · simp only [eq_false (mt h1.mp hc), eq_false hc, ↓reduceIte]
            · rfl
          · intro τ _ hτ
            split_ifs
            · rw [kraus_sum_eq _ _ hdQ]; simp [SelectiveQuantumOp.idOp, hτ]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp
          have hnhr : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) = (M₁.seq M₂).qRej) := by simp [seq_qAcc, seq_qRej]
          simp only [hnhr, ↓reduceIte]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hp0 : p.val ≠ 0 := fun h => hp (Fin.ext h)
          have hne_le : ∀ h : inputTapeAt w p = .leftEnd, False := by
            intro h; unfold inputTapeAt at h; simp only [hp0, ↓reduceDIte] at h
            split_ifs at h
          have hne : (M₁.seq M₂).nextCfg w (.inr (.inl ()), p) τ ≠ (.inr (.inr q₂), pos) := by
            intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, seq] at h1
            cases htape : inputTapeAt w p with
            | leftEnd => exact (hne_le htape).elim
            | rightEnd => simp at h1
            | sym _ => simp at h1
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit_p2]
    have h1 : (if q₂ = M₂.qAcc ∨
      q₂ = M₂.qRej then (M₁.seq M₂).ensembleAt w t (.inr (.inr q₂), pos) else 0) =
        embedDensity (le_max_right k₁ k₂)
          (if q₂ = M₂.qAcc ∨
            q₂ = M₂.qRej then M₂.drivenEnsemble w (seqArrivalMass M₁ M₂ w) t (q₂, pos) else 0) := by
      split_ifs
      · exact ih_p2 q₂ pos hnr
      · simp [embedDensity_zero]
    rw [h1, ← add_assoc]
    congr 1
    · rw [embedDensity_add]
      congr 1
      rw [embedDensity_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · simp [embedDensity_zero]
      · rw [embedDensity_sum]
        refine Finset.sum_congr rfl fun τ₂ _ => ?_
        split_ifs
        · rfl
        · simp [embedDensity_zero]
    · simp only [initEnsemble]
      split_ifs
      · rw [embedDensity_zeroDensity]
      · simp [embedDensity_zero]

private theorem seq_sum_inflow_eq_acceptProbAt {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos =
      M₁.acceptProbAt w t := by
  rw [Finset.sum_comm]
  unfold acceptProbAt
  let g : Fin (w.length + 2) → TwoWayQFACfg Q₁ w.length := fun pos => (M₁.qAcc, pos)
  have hset : Finset.univ.filter (fun c : TwoWayQFACfg Q₁ w.length => c.1 = M₁.qAcc) =
      Finset.univ.image g := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
  rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
  refine Finset.sum_congr rfl fun pos _ => ?_
  have heq := congrArg (fun ρ => ρ.trace.re) (seq_acceptProbAt_eq_sum_inflow M₁ M₂ w t pos)
  simpa [trace_embedDensity, Matrix.trace_sum, Complex.re_sum, seqInflow₁] using heq.symm

private theorem seq_summable_inflow_sum {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    Summable (fun s => ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos) ∧
    (∑' s, ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos) = M₁.acceptProb w := by
  have hpart := seq_sum_inflow_eq_acceptProbAt M₁ M₂ w
  have hsum_pos : Summable (fun s => ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos) :=
    summable_of_sum_range_le (fun s => Finset.sum_nonneg fun p _ => seqInflow₁_nonneg M₁ M₂ w s p)
      (c := 1) fun n => by
        cases n with
        | zero => simp
        | succ m => rw [hpart m]; exact M₁.acceptProbAt_le_one w m
  have htsum : ∑' s, ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos = M₁.acceptProb w := by
    have htend : Filter.Tendsto
        (fun t => ∑ s ∈ Finset.range (t + 1), ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos)
        Filter.atTop (nhds (∑' s, ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w s pos)) :=
      hsum_pos.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have htend2 : Filter.Tendsto (M₁.acceptProbAt w) Filter.atTop (nhds (M₁.acceptProb w)) :=
      tendsto_atTop_ciSup (M₁.acceptProbAt_mono w) ⟨1,
        Set.forall_mem_range.mpr (M₁.acceptProbAt_le_one w)⟩
    exact tendsto_nhds_unique htend (by simpa [hpart] using htend2)
  exact ⟨hsum_pos, htsum⟩

private theorem tsum_seqArrivalMass {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    Summable (seqArrivalMass M₁ M₂ w) ∧ ∑' s, seqArrivalMass M₁ M₂ w s = M₁.acceptProb w := by
  obtain ⟨hsum_pos, htsum_inflow⟩ := seq_summable_inflow_sum M₁ M₂ w
  have hsum_each : ∀ pos : Fin (w.length + 2), Summable (fun s => seqInflow₁ M₁ M₂ w s pos) := by
    intro pos
    exact hsum_pos.of_nonneg_of_le (fun s => seqInflow₁_nonneg M₁ M₂ w s pos)
      (fun s => Finset.single_le_sum (fun p _ => seqInflow₁_nonneg M₁ M₂ w s p)
        (Finset.mem_univ pos))
  have hshift_each : ∀ pos : Fin (w.length + 2),
      Summable (fun s => if pos.val + 2 ≤ s then seqInflow₁ M₁ M₂ w (s - pos.val - 2) pos else 0) ∧
      (∑' s, if pos.val + 2 ≤ s then seqInflow₁ M₁ M₂ w (s - pos.val - 2) pos else 0) =
        ∑' s, seqInflow₁ M₁ M₂ w s pos := by
    intro pos
    have hhs : HasSum (fun s => if pos.val + 2 ≤
      s then seqInflow₁ M₁ M₂ w (s - pos.val - 2) pos else 0)
        (∑' s, seqInflow₁ M₁ M₂ w s pos) := by
      rw [← hasSum_nat_add_iff' (pos.val + 2)]
      have h0 : ∑ i ∈ Finset.range (pos.val + 2),
          (if pos.val + 2 ≤ i then seqInflow₁ M₁ M₂ w (i - pos.val - 2) pos else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hlt : ¬ pos.val + 2 ≤ i := not_le_of_gt (Finset.mem_range.mp hi)
          simp [hlt]
      rw [h0, sub_zero]
      have heq : (fun n => if pos.val + 2 ≤ n + (pos.val + 2) then
          seqInflow₁ M₁ M₂ w (n + (pos.val + 2) - pos.val - 2) pos else 0) =
          fun n => seqInflow₁ M₁ M₂ w n pos := by
        funext n
        have hle : pos.val + 2 ≤ n + (pos.val + 2) := Nat.le_add_left _ _
        have hsub : n + (pos.val + 2) - pos.val - 2 = n := by omega
        simp [hle, hsub]
      rw [heq]
      exact (hsum_each pos).hasSum
    exact ⟨hhs.summable, hhs.tsum_eq⟩
  constructor
  · exact summable_sum fun pos _ => (hshift_each pos).1
  · unfold seqArrivalMass
    rw [Summable.tsum_finsetSum (fun pos _ => (hshift_each pos).1)]
    simp_rw [(hshift_each _).2]
    rw [← Summable.tsum_finsetSum (fun pos _ => hsum_each pos)]
    exact htsum_inflow

theorem seq_acceptProb {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    (M₁.seq M₂).acceptProb w = M₁.acceptProb w * M₂.acceptProb w := by
  obtain ⟨hsum_a, htsum_a⟩ := tsum_seqArrivalMass M₁ M₂ w
  have ha0 : ∀ s, 0 ≤ seqArrivalMass M₁ M₂ w s := fun s =>
    Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact seqInflow₁_nonneg _ _ _ _ _
      · exact le_rfl
  have haccAt : ∀ t, (M₁.seq M₂).acceptProbAt w t =
      ∑ s ∈ Finset.range (t + 1), seqArrivalMass M₁ M₂ w s * M₂.acceptProbAt w (t - s) := by
    intro t
    unfold acceptProbAt
    have hfilt : ∀ f : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length → ℝ,
        ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length => c.1 = (M₁.seq M₂).qAcc), f c =
          ∑ pos : Fin (w.length + 2), f (.inr (.inr M₂.qAcc), pos) := by
      intro f
      let g : Fin (w.length + 2) → TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length :=
        fun pos => (.inr (.inr M₂.qAcc), pos)
      have hset : Finset.univ.filter
          (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂) w.length => c.1 = (M₁.seq M₂).qAcc) =
          Finset.univ.image g := by
        ext c
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, g, seq_qAcc]
        constructor
        · intro hc; exact ⟨c.2, Prod.ext hc.symm rfl⟩
        · rintro ⟨pos, rfl⟩; rfl
      rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    rw [hfilt]
    have hfilt2 : ∀ f : TwoWayQFACfg Q₂ w.length → ℝ,
        ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M₂.qAcc), f c =
          ∑ pos : Fin (w.length + 2), f (M₂.qAcc, pos) := by
      intro f
      let g : Fin (w.length + 2) → TwoWayQFACfg Q₂ w.length := fun pos => (M₂.qAcc, pos)
      have hset : Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M₂.qAcc) =
          Finset.univ.image g := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hc; exact ⟨c.2, Prod.ext hc.symm rfl⟩
        · rintro ⟨pos, rfl⟩; rfl
      rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    simp_rw [hfilt2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pos _ => ?_
    rw [(seq_rewind_and_phase2 M₁ M₂ w t).2 M₂.qAcc pos M₂.hAccNeRej, trace_embedDensity]
    unfold drivenEnsemble
    simp only [Finset.sum_apply, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    simp
  unfold acceptProb
  simp_rw [haccAt]
  rw [iSup_convolution_eq_tsum_mul_iSup ha0 hsum_a (M₂.acceptProbAt_nonneg w)
    (M₂.acceptProbAt_mono w) ⟨1, Set.forall_mem_range.mpr (M₂.acceptProbAt_le_one w)⟩, htsum_a]
  rfl

theorem seq_expectedTime_le {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M₁ : TwoWayQFA Q₁ Γ T₁ k₁) (M₂ : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    (M₁.seq M₂).expectedTime w ≤
      M₁.expectedTime w +
      ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M₁.acceptProb w) +
      ENNReal.ofReal (M₁.acceptProb w) * M₂.expectedTime w := by
  -- Partition non-halting configurations of `M₁.seq M₂` into `Q₁ \ {qAcc, qRej}`, `{qAcc} ∪
  -- rewind`,
  -- and `Q₂ \ {qAcc, qRej}`!
  have hnh_split : ∀ t : ℕ,
      (M₁.seq M₂).nonHaltProbAt w t =
        M₁.nonHaltProbAt w t +
        (∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos +
          ∑ pos : Fin (w.length + 2),
            ∑ p : Fin (w.length + 2),
              if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
                seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0) +
        (∑ s ∈ Finset.range (t + 1), seqArrivalMass M₁ M₂ w s * M₂.nonHaltProbAt w (t - s)) := by
    intro t
    unfold nonHaltProbAt
    rw [Finset.sum_filter, sum_seq_cfg_equiv]
    -- Part 1 (`Q₁`): split into `q₁ ≠ qAcc, qRej` and `q₁ = qAcc` (note `q₁ = qRej` has 0 mass).
    have hQ1 : ∑ d : TwoWayQFACfg Q₁ w.length,
        (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
            (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej then
          ((M₁.seq M₂).ensembleAt w t (.inl d.1, d.2)).trace.re else 0) =
        (∑ d ∈ Finset.univ.filter (fun d : TwoWayQFACfg Q₁ w.length => d.1 ≠ M₁.qAcc ∧
          d.1 ≠ M₁.qRej),
          (M₁.ensembleAt w t d).trace.re) +
        ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos := by
      have h1 : ∀ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej then
            ((M₁.seq M₂).ensembleAt w t (.inl d.1, d.2)).trace.re else 0) =
          (if d.1 ≠ M₁.qAcc ∧ d.1 ≠ M₁.qRej then (M₁.ensembleAt w t d).trace.re else 0) +
          (if d.1 = M₁.qAcc then seqInflow₁ M₁ M₂ w t d.2 else 0) := by
        intro d
        simp only [seq_qAcc, seq_qRej, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte]
        by_cases ha : d.1 = M₁.qAcc
        · simp [ha, seqInflow₁]
        · by_cases hr : d.1 = M₁.qRej
          · simp [hr, seq_ensembleAt_inl_qRej, M₁.hAccNeRej.symm]
          · simp [ha, hr, (seq_phase1_and_inflow M₁ M₂ w t).1 d.1 d.2 ha hr, trace_embedDensity]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_filter]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp
    -- Part 2 (`rewind`):
    have hRew : ∑ pos : Fin (w.length + 2),
        (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
            (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej then
          ((M₁.seq M₂).ensembleAt w t (.inr (.inl ()), pos)).trace.re else 0) =
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0 := by
      refine Finset.sum_congr rfl fun pos _ => ?_
      have hnhr : (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
          (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej := by
        simp [seq_qAcc, seq_qRej]
      simp only [eq_true hnhr, ↓reduceIte]
      rw [(seq_rewind_and_phase2 M₁ M₂ w t).1 pos, Matrix.trace_smul, trace_zeroDensity,
        smul_eq_mul, mul_one]
      simp
    -- Part 3 (`Q₂`):
    have hQ2 : ∑ d : TwoWayQFACfg Q₂ w.length,
        (if (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
            (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej then
          ((M₁.seq M₂).ensembleAt w t (.inr (.inr d.1), d.2)).trace.re else 0) =
        ∑ s ∈ Finset.range (t + 1), seqArrivalMass M₁ M₂ w s *
          ∑ d ∈ Finset.univ.filter (fun d : TwoWayQFACfg Q₂ w.length => d.1 ≠ M₂.qAcc ∧
            d.1 ≠ M₂.qRej),
            (M₂.ensembleAt w (t - s) d).trace.re := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hiff : ((.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qAcc ∧
          (.inr (.inr d.1) : Q₁ ⊕ Unit ⊕ Q₂) ≠ (M₁.seq M₂).qRej) ↔
            (d.1 ≠ M₂.qAcc ∧ d.1 ≠ M₂.qRej) := by
        simp [seq_qAcc, seq_qRej]
      simp only [hiff]
      split_ifs with hnh
      · rw [(seq_rewind_and_phase2 M₁ M₂ w t).2 d.1 d.2 hnh.2, trace_embedDensity]
        unfold drivenEnsemble
        simp only [Finset.sum_apply, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
        simp
      · simp
    rw [hQ1, hRew, hQ2]
    ring
  -- Sum `ENNReal.ofReal (nonHaltProbAt t)` over `t : ℕ`.
  unfold expectedTime
  have hterm_le : ∀ t : ℕ,
      ENNReal.ofReal ((M₁.seq M₂).nonHaltProbAt w t) =
        ENNReal.ofReal (M₁.nonHaltProbAt w t) +
        ENNReal.ofReal (∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos +
          ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
            if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
              seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0) +
        ENNReal.ofReal (∑ s ∈ Finset.range (t +
          1), seqArrivalMass M₁ M₂ w s * M₂.nonHaltProbAt w (t - s)) := by
    intro t
    rw [hnh_split t]
    have h1 : 0 ≤ M₁.nonHaltProbAt w t := M₁.nonHaltProbAt_nonneg w t
    have h2 : 0 ≤ ∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0 :=
      add_nonneg (Finset.sum_nonneg fun p _ => seqInflow₁_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact seqInflow₁_nonneg _ _ _ _ _
          · exact le_rfl)
    have h3 : 0 ≤ ∑ s ∈ Finset.range (t +
      1), seqArrivalMass M₁ M₂ w s * M₂.nonHaltProbAt w (t - s) :=
      Finset.sum_nonneg fun s _ => mul_nonneg
        (Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact seqInflow₁_nonneg _ _ _ _ _
          · exact le_rfl)
        (M₂.nonHaltProbAt_nonneg w _)
    rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2]
  simp_rw [hterm_le]
  rw [tsum_add, tsum_add]
  have hmid : (∑' t : ℕ, ENNReal.ofReal (∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0)) ≤
      ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M₁.acceptProb w) := by
    obtain ⟨hsum_pos, htsum_pos⟩ := seq_summable_inflow_sum M₁ M₂ w
    have hsum_each : ∀ p, Summable (fun s => seqInflow₁ M₁ M₂ w s p) := fun p =>
      hsum_pos.of_nonneg_of_le (fun s => seqInflow₁_nonneg M₁ M₂ w s p)
        (fun s => Finset.single_le_sum (fun q _ => seqInflow₁_nonneg M₁ M₂ w s q)
          (Finset.mem_univ p))
    -- Bound the rewind sum using a shift by `p.val - pos.val + 1` for each `(pos, p)`.
    have hsum_in : ∀ p : Fin (w.length + 2),
        (∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) =
          ENNReal.ofReal (∑' t, seqInflow₁ M₁ M₂ w t p) := fun p =>
      (ENNReal.ofReal_tsum_of_nonneg (fun t => seqInflow₁_nonneg _ _ _ _ _) (hsum_each p)).symm
    have hsplit_mid : ∀ t : ℕ,
        ENNReal.ofReal (∑ pos : Fin (w.length + 2), seqInflow₁ M₁ M₂ w t pos +
          ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
            if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
              seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p else 0) =
        (∑ p : Fin (w.length + 2), ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) +
        (∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            ENNReal.ofReal (seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p) else 0) := by
      intro t
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun p _ => seqInflow₁_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact seqInflow₁_nonneg _ _ _ _ _
          · exact le_rfl)]
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => seqInflow₁_nonneg _ _ _ _ _)]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact seqInflow₁_nonneg _ _ _ _ _
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun pos _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by
        split_ifs
        · exact seqInflow₁_nonneg _ _ _ _ _
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    simp_rw [hsplit_mid]
    rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hshift_enn : ∀ (pos p : Fin (w.length + 2)),
        (∑' t : ℕ, if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
          ENNReal.ofReal (seqInflow₁ M₁ M₂ w (t - (p.val - pos.val + 1)) p) else 0) =
        if pos.val ≤ p.val then ∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p) else 0 := by
      intro pos p
      by_cases hle : pos.val ≤ p.val
      · simp only [hle, true_and, ↓reduceIte]
        exact ennreal_tsum_shift_nat (p.val - pos.val + 1)
          (fun t => ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p))
      · simp [hle]
    simp_rw [hshift_enn]
    rw [Finset.sum_comm]
    have hcount : ∀ p : Fin (w.length + 2),
        (∑ pos : Fin (w.length + 2), if pos.val ≤ p.val then
          ∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p) else 0) ≤
        ((w.length + 2 : ℕ) : ℝ≥0∞) * (∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) := by
      intro p
      calc
        (∑ pos : Fin (w.length + 2), if pos.val ≤ p.val then
            ∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p) else 0)
            ≤ ∑ _pos : Fin (w.length + 2), ∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p) :=
          Finset.sum_le_sum fun pos _ => by split_ifs <;> simp
        _ = ((w.length + 2 : ℕ) : ℝ≥0∞) * (∑' t : ℕ, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ p : Fin (w.length + 2), ∑' t, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) +
      (∑ p : Fin (w.length + 2), ∑ pos : Fin (w.length + 2),
        if pos.val ≤ p.val then ∑' t, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p) else 0)
          ≤ (∑ p : Fin (w.length + 2), ∑' t, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) +
            (∑ p : Fin (w.length + 2),
              ((w.length + 2 : ℕ) : ℝ≥0∞) * ∑' t, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun p _ => hcount p)
      _ = ((w.length + 3 : ℕ) : ℝ≥0∞) *
            (∑ p : Fin (w.length + 2), ∑' t, ENNReal.ofReal (seqInflow₁ M₁ M₂ w t p)) := by
        rw [← Finset.mul_sum, ← one_add_mul]
        have h1 : (1 : ℝ≥0∞) + ((w.length + 2 : ℕ) : ℝ≥0∞) = ((w.length + 3 : ℕ) : ℝ≥0∞) := by
          norm_cast; omega
        rw [h1]
      _ = ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M₁.acceptProb w) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        congr 1
        simp_rw [hsum_in]
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun p _ => tsum_nonneg fun t => seqInflow₁_nonneg _ _ _ _ _)]
        congr 1
        rw [← Summable.tsum_finsetSum (fun p _ => hsum_each p)]
        exact htsum_pos
  have hlast : (∑' t : ℕ, ENNReal.ofReal
        (∑ s ∈ Finset.range (t + 1), seqArrivalMass M₁ M₂ w s * M₂.nonHaltProbAt w (t - s))) =
      ENNReal.ofReal (M₁.acceptProb w) * M₂.expectedTime w := by
    obtain ⟨hsum_a, htsum_a⟩ := tsum_seqArrivalMass M₁ M₂ w
    have ha0 : ∀ s, 0 ≤ seqArrivalMass M₁ M₂ w s := fun s =>
      Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact seqInflow₁_nonneg _ _ _ _ _
        · exact le_rfl
    rw [ennreal_tsum_convolution ha0 (M₂.nonHaltProbAt_nonneg w),
      ← ENNReal.ofReal_tsum_of_nonneg ha0 hsum_a, htsum_a]
    rfl
  rw [hlast]
  exact add_le_add (add_le_add le_rfl hmid) le_rfl

end TwoWayQFA

end CslibFrontier.Computability
