module

public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Markov Stopping-Time Sampling on Uniform Bit Streams

This module establishes a discrete Strong Markov identity for prefix-determined stopping times on
uniform bit streams (`Cslib.BitString.uniformList`), together with its iterated i.i.d. consequence.

When a single trial reads up to `S` uniform random bits and halts at a prefix-determined stopping
time `stopTime c ≤ S` producing `stopOut c`, advancing the coin stream by `stopTime c` bits leaves
the remaining coin stream uniformly distributed and independent of the trial output. Iterating
this process `t` times on a single uniform coin stream of length `t * S + extra` produces the exact
`t`-fold independent identically distributed list law `iidListPMF`.

## Main definitions

* `CslibFrontier.Probability.iterateStopping`: collect `t` sequential outputs by advancing a single
  coin stream by `stopTime` bits after each trial.
* `CslibFrontier.Probability.iidListPMF`: the `t`-fold independent identically distributed list
  distribution of a `PMF`.

## Main results

* `CslibFrontier.Probability.uniformList_bind_stopping`: one-step Strong Markov coin-splitting
  identity for prefix-determined stopping times on `Cslib.BitString.uniformList`.
* `CslibFrontier.Probability.iterateStopping_dist`: exact i.i.d. distribution theorem for `t`
  sequential stopping-time trials on a single uniform coin tape.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-- One-step Strong Markov lemma on `Cslib.BitString.uniformList`: if `stopOut` and `stopTime` on
length-`S` coin prefixes are prefix-determined (`stopTime c ≤ S` and both depend only on
`c.take (stopTime c)`), and `cont y rest` depends only on `rest.take M`, then running the trial on
`r.take S` and continuing with `r.drop (stopTime (r.take S))` yields the exact independent product
distribution of `stopOut` on `uniformList S` and `cont` on `uniformList M`. -/
theorem uniformList_bind_stopping {α β : Type*} (S M : ℕ)
    (stopOut : List Bool → β) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S)
    (hprefix : ∀ c c' : List Bool, c.length = S → c'.length = S →
      c'.take (stopTime c) = c.take (stopTime c) →
      stopTime c' = stopTime c ∧ stopOut c' = stopOut c)
    (cont : β → List Bool → PMF α)
    (hcont : ∀ (y : β) (r₁ r₂ : List Bool), r₁.take M = r₂.take M → cont y r₁ = cont y r₂) :
    (BitString.uniformList (S + M)).bind (fun r =>
      cont (stopOut (r.take S)) (r.drop (stopTime (r.take S)))) =
    ((BitString.uniformList S).map stopOut).bind (fun y =>
      (BitString.uniformList M).bind (fun rest => cont y rest)) := by
  classical
  ext a
  rw [PMF.bind_apply, PMF.bind_apply]
  have hLHS : (∑' r, BitString.uniformList (S + M) r *
      cont (stopOut (r.take S)) (r.drop (stopTime (r.take S))) a) =
      (∑ f : Fin (S + M) → Bool,
        cont (stopOut ((List.ofFn f).take S))
          ((List.ofFn f).drop (stopTime ((List.ofFn f).take S))) a) / 2 ^ (S + M) := by
    have h1 : (BitString.uniformList (S + M)).bind (fun r =>
        cont (stopOut (r.take S)) (r.drop (stopTime (r.take S)))) a =
        ((PMF.uniformOfFintype (Fin (S + M) → Bool)).bind fun f =>
          cont (stopOut ((List.ofFn f).take S))
            ((List.ofFn f).drop (stopTime ((List.ofFn f).take S)))) a := by
      rw [BitString.uniformList, PMF.bind_map]; rfl
    rw [← PMF.bind_apply, h1, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    push_cast; rfl
  have hRHS : (∑' y, ((BitString.uniformList S).map stopOut) y *
      ((BitString.uniformList M).bind (fun rest => cont y rest)) a) =
      (∑ c : Fin S → Bool, ∑ v : Fin M → Bool,
        cont (stopOut (List.ofFn c)) (List.ofFn v) a) / 2 ^ (S + M) := by
    have h1 : (((BitString.uniformList S).map stopOut).bind fun y =>
        (BitString.uniformList M).bind fun rest => cont y rest) a =
        ((PMF.uniformOfFintype (Fin S → Bool)).bind fun c =>
          (PMF.uniformOfFintype (Fin M → Bool)).bind fun v =>
            cont (stopOut (List.ofFn c)) (List.ofFn v)) a := by
      simp only [BitString.uniformList, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_apply, h1, PMF.bind_apply, tsum_fintype]
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
    rw [div_eq_mul_inv, pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    push_cast; ring
  rw [hLHS, hRHS]
  congr 1
  have hpartL : (∑ f : Fin (S + M) → Bool,
      cont (stopOut ((List.ofFn f).take S))
        ((List.ofFn f).drop (stopTime ((List.ofFn f).take S))) a) =
      ∑ k ∈ Finset.range (S + 1),
        ∑ f ∈ Finset.univ.filter (fun f : Fin (S + M) → Bool =>
            stopTime ((List.ofFn f).take S) = k),
          cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (S + M) → Bool =>
      stopTime ((List.ofFn f).take S)) (t := Finset.range (S + 1))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (htime_le _ (by simp))))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.mp hf).2]
  have hpartR : (∑ c : Fin S → Bool, ∑ v : Fin M → Bool,
      cont (stopOut (List.ofFn c)) (List.ofFn v) a) =
      ∑ k ∈ Finset.range (S + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin S → Bool => stopTime (List.ofFn c) = k),
          ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Fin S → Bool => stopTime (List.ofFn c))
      (t := Finset.range (S + 1))
      (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (htime_le _ (by simp))))]
  rw [hpartL, hpartR]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkS : k ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let splitL : ((Fin k → Bool) × (Fin M → Bool) × (Fin (S - k) → Bool)) ≃
      (Fin (S + M) → Bool) :=
    { toFun := fun ⟨u, v, w⟩ i =>
        if h1 : i.val < k then u ⟨i.val, h1⟩
        else if h2 : i.val < k + M then v ⟨i.val - k, by omega⟩
        else w ⟨i.val - (k + M), by omega⟩
      invFun := fun f =>
        (fun i => f ⟨i.val, by omega⟩,
         fun i => f ⟨k + i.val, by omega⟩,
         fun i => f ⟨k + M + i.val, by omega⟩)
      left_inv := fun ⟨u, v, w⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt])
          (Prod.ext (funext fun i => by
              have h1 : ¬ k + i.val < k := by omega
              have h2 : k + i.val < k + M := by omega
              simp [h1, h2])
            (funext fun i => by
              have h1 : ¬ k + M + i.val < k := by omega
              have h2 : ¬ k + M + i.val < k + M := by omega
              simp [h1, h2]))
      right_inv := fun f => by
        funext i
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega }
  let splitR : ((Fin k → Bool) × (Fin (S - k) → Bool)) ≃ (Fin S → Bool) :=
    { toFun := fun ⟨u, w⟩ i =>
        if h1 : i.val < k then u ⟨i.val, h1⟩ else w ⟨i.val - k, by omega⟩
      invFun := fun c =>
        (fun i => c ⟨i.val, by omega⟩, fun i => c ⟨k + i.val, by omega⟩)
      left_inv := fun ⟨u, w⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => by
          have h1 : ¬ k + i.val < k := by omega
          simp [h1])
      right_inv := fun c => by
        funext i
        dsimp only
        split_ifs with h1
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega }
  let padZero (u : Fin k → Bool) : List Bool := List.ofFn u ++ List.replicate (S - k) false
  have hpad_len (u : Fin k → Bool) : (padZero u).length = S := by simp [padZero]; omega
  have htake_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).take S).take k = List.ofFn u := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hik : i < k := by simpa [hkS] using hi
    simp [splitL, hik]
  have hdrop_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).drop k).take M = List.ofFn v := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hiM : i < M := (by simpa [hkS] using hi : i < M ∧ _).1
    have h1 : ¬ k + i < k := by omega
    have h2 : k + i < k + M := by omega
    simp [splitL, h1, h2]
  have htake_splitR (u : Fin k → Bool) (w : Fin (S - k) → Bool) :
      (List.ofFn (splitR (u, w))).take k = List.ofFn u := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hik : i < k := by simpa [hkS] using hi
    simp [splitR, hik]
  have htake_pad (u : Fin k → Bool) : (padZero u).take k = List.ofFn u := by
    simp [padZero]
  have hlen_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).take S).length = S := by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
  have hiffL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      stopTime ((List.ofFn (splitL (u, v, w))).take S) = k ↔ stopTime (padZero u) = k := by
    constructor
    · intro ht
      have hpr := hprefix _ (padZero u) (hlen_splitL u v w) (hpad_len u)
        (by rw [ht, htake_pad, htake_splitL])
      exact hpr.1.trans ht
    · intro ht
      have hpr := hprefix (padZero u) _ (hpad_len u) (hlen_splitL u v w)
        (by rw [ht, htake_splitL, htake_pad])
      exact hpr.1.trans ht
  have hiffR (u : Fin k → Bool) (w : Fin (S - k) → Bool) :
      stopTime (List.ofFn (splitR (u, w))) = k ↔ stopTime (padZero u) = k := by
    constructor
    · intro ht
      have hpr := hprefix (List.ofFn (splitR (u, w))) (padZero u) (by simp) (hpad_len u)
        (by rw [ht, htake_pad, htake_splitR])
      exact hpr.1.trans ht
    · intro ht
      have hpr := hprefix (padZero u) (List.ofFn (splitR (u, w))) (hpad_len u) (by simp)
        (by rw [ht, htake_splitR, htake_pad])
      exact hpr.1.trans ht
  have hsumL : (∑ f ∈ Finset.univ.filter (fun f : Fin (S + M) → Bool =>
        stopTime ((List.ofFn f).take S) = k),
      cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => stopTime (padZero u) = k),
        ∑ v : Fin M → Bool, ∑ _w : Fin (S - k) → Bool,
          cont (stopOut (padZero u)) (List.ofFn v) a := by
    rw [Finset.sum_filter,
      ← Equiv.sum_comp splitL (fun f : Fin (S + M) → Bool =>
        if stopTime ((List.ofFn f).take S) = k then
          cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a else 0)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : stopTime (padZero u) = k
    · simp only [hu, ite_true]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      have hst : stopTime ((List.ofFn (splitL (u, v, w))).take S) = k := (hiffL u v w).mpr hu
      simp only [hst, ite_true]
      have hout := (hprefix (padZero u) _ (hpad_len u) (hlen_splitL u v w)
        (by rw [hu, htake_splitL, htake_pad])).2
      rw [hout]
      exact congrArg (· a) (hcont (stopOut (padZero u)) ((List.ofFn (splitL (u, v, w))).drop k)
        (List.ofFn v) (by rw [hdrop_splitL, List.take_of_length_le (by simp)]))
    · simp only [hu, ite_false]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
      simp [(hiffL u v w).not.mpr hu]
  have hsumR : (∑ c ∈ Finset.univ.filter (fun c : Fin S → Bool => stopTime (List.ofFn c) = k),
      ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => stopTime (padZero u) = k),
        ∑ v : Fin M → Bool, ∑ _w : Fin (S - k) → Bool,
          cont (stopOut (padZero u)) (List.ofFn v) a := by
    rw [Finset.sum_filter,
      ← Equiv.sum_comp splitR (fun c : Fin S → Bool =>
        if stopTime (List.ofFn c) = k then
          ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a else 0)]
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : stopTime (padZero u) = k
    · simp only [hu, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hst : stopTime (List.ofFn (splitR (u, w))) = k := (hiffR u w).mpr hu
      simp only [hst, ite_true]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hout := (hprefix (padZero u) (List.ofFn (splitR (u, w))) (hpad_len u) (by simp)
        (by rw [hu, htake_splitR, htake_pad])).2
      rw [hout]
    · simp only [hu, ite_false]
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [(hiffR u w).not.mpr hu]
  rw [hsumL, hsumR]

/-- Iterated stopping-time sampler collecting `t` sequential outputs from a single coin tape `r`. -/
@[expose] def iterateStopping {β : Type*} (S : ℕ) (stopOut : List Bool → β)
    (stopTime : List Bool → ℕ) : ℕ → List Bool → List β
  | 0, _ => []
  | t + 1, r =>
    let y := stopOut (r.take S)
    let k := stopTime (r.take S)
    y :: iterateStopping S stopOut stopTime t (r.drop k)

@[simp] theorem iterateStopping_zero {β : Type*} (S : ℕ) (stopOut : List Bool → β)
    (stopTime : List Bool → ℕ) (r : List Bool) :
    iterateStopping S stopOut stopTime 0 r = [] := rfl

@[simp] theorem iterateStopping_succ {β : Type*} (S : ℕ) (stopOut : List Bool → β)
    (stopTime : List Bool → ℕ) (t : ℕ) (r : List Bool) :
    iterateStopping S stopOut stopTime (t + 1) r =
      stopOut (r.take S) ::
        iterateStopping S stopOut stopTime t (r.drop (stopTime (r.take S))) := rfl

private theorem iterateStopping_eq_take {β : Type*} (S : ℕ)
    (stopOut : List Bool → β) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S) :
    ∀ (t : ℕ) (r₁ r₂ : List Bool), r₁.take (t * S) = r₂.take (t * S) →
      t * S ≤ r₁.length → t * S ≤ r₂.length →
      iterateStopping S stopOut stopTime t r₁ = iterateStopping S stopOut stopTime t r₂ := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _; rfl
  | succ t ih =>
    intro r₁ r₂ htake hlen₁ hlen₂
    have hS_le : S ≤ (t + 1) * S := by nlinarith
    have htakeS : r₁.take S = r₂.take S := by
      have := congrArg (List.take S) htake
      rwa [List.take_take, List.take_take, Nat.min_eq_left hS_le] at this
    simp only [iterateStopping, htakeS]
    congr 1
    set k := stopTime (r₂.take S)
    have hkS : k ≤ S := htime_le _ (by rw [List.length_take, Nat.min_eq_left (by omega)])
    have hmul : (t + 1) * S = t * S + S := by ring
    refine ih (r₁.drop k) (r₂.drop k) ?_ (by simp; omega) (by simp; omega)
    have h1 : (r₁.drop k).take (t * S) = ((r₁.take ((t + 1) * S)).drop k).take (t * S) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (r₂.drop k).take (t * S) = ((r₂.take ((t + 1) * S)).drop k).take (t * S) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, h2, htake]

/-- The `t`-fold i.i.d. list distribution of a `PMF α`. -/
@[expose] noncomputable def iidListPMF {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | t + 1 => μ.bind fun y => (iidListPMF μ t).map (y :: ·)

@[simp] theorem iidListPMF_zero {α : Type*} (μ : PMF α) :
    iidListPMF μ 0 = PMF.pure [] := rfl

@[simp] theorem iidListPMF_succ {α : Type*} (μ : PMF α) (t : ℕ) :
    iidListPMF μ (t + 1) = μ.bind fun y => (iidListPMF μ t).map (y :: ·) := rfl

/-- Exact i.i.d. distribution of `t` sequential stopping-time trials: running `iterateStopping`
for `t` trials on `BitString.uniformList (t * S + extra)` produces the exact `t`-fold i.i.d.
distribution `iidListPMF ((BitString.uniformList S).map stopOut) t`. -/
theorem iterateStopping_dist {β : Type*} (S extra : ℕ)
    (stopOut : List Bool → β) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S)
    (hprefix : ∀ c c' : List Bool, c.length = S → c'.length = S →
      c'.take (stopTime c) = c.take (stopTime c) →
      stopTime c' = stopTime c ∧ stopOut c' = stopOut c)
    (t : ℕ) :
    (BitString.uniformList (t * S + extra)).map (iterateStopping S stopOut stopTime t) =
      iidListPMF ((BitString.uniformList S).map stopOut) t := by
  have haux : ∀ m : ℕ,
      (BitString.uniformList (m * S)).map (iterateStopping S stopOut stopTime m) =
        iidListPMF ((BitString.uniformList S).map stopOut) m := by
    intro m
    induction m with
    | zero => simp [iterateStopping, iidListPMF]
    | succ m ih =>
      rw [show (m + 1) * S = S + m * S by ring]
      change (BitString.uniformList (S + m * S)).bind (fun r =>
        PMF.pure (stopOut (r.take S) ::
          iterateStopping S stopOut stopTime m (r.drop (stopTime (r.take S))))) = _
      have hstep := uniformList_bind_stopping S (m * S) stopOut stopTime htime_le hprefix
        (fun y rest => PMF.pure (y :: iterateStopping S stopOut stopTime m (rest.take (m * S))))
        (fun y r₁ r₂ h => by rw [h])
      have hLHS_eq :
          (BitString.uniformList (S + m * S)).bind (fun r =>
            PMF.pure (stopOut (r.take S) ::
              iterateStopping S stopOut stopTime m (r.drop (stopTime (r.take S))))) =
          (BitString.uniformList (S + m * S)).bind (fun r =>
            PMF.pure (stopOut (r.take S) ::
              iterateStopping S stopOut stopTime m
                ((r.drop (stopTime (r.take S))).take (m * S)))) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hlen := BitString.length_of_mem_support_uniformList hr
        have hk : stopTime (r.take S) ≤ S :=
          htime_le _ (by rw [List.length_take, Nat.min_eq_left (by omega)])
        have hdrop_len : m * S ≤ (r.drop (stopTime (r.take S))).length := by simp [hlen]; omega
        congr 2
        exact iterateStopping_eq_take S stopOut stopTime htime_le m _ _
          (by rw [List.take_take, Nat.min_self]) hdrop_len
          (by rw [List.length_take, Nat.min_eq_left hdrop_len])
      rw [hLHS_eq, hstep]
      simp only [iidListPMF]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_
      rw [← ih, PMF.map_comp]
      change (BitString.uniformList (m * S)).bind (fun rest =>
        PMF.pure (y :: iterateStopping S stopOut stopTime m (rest.take (m * S)))) =
        (BitString.uniformList (m * S)).bind fun rest =>
          PMF.pure (y :: iterateStopping S stopOut stopTime m rest)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
      rw [← BitString.length_of_mem_support_uniformList hrest, List.take_length]
  rw [← haux t]
  have htake_eq : (BitString.uniformList (t * S + extra)).map
      (iterateStopping S stopOut stopTime t) =
      (BitString.uniformList (t * S + extra)).map
        (fun r => iterateStopping S stopOut stopTime t (r.take (t * S))) := by
    ext y
    simp only [PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (BitString.uniformList (t * S + extra)).support
    · have hlen := BitString.length_of_mem_support_uniformList hr
      have heq := iterateStopping_eq_take S stopOut stopTime htime_le t r (r.take (t * S))
        (by rw [List.take_take, Nat.min_self]) (by omega)
        (by rw [List.length_take, Nat.min_eq_left (by omega)])
      rw [heq]
    · have h0 : BitString.uniformList (t * S + extra) r = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hr)
      simp [h0]
  rw [htake_eq, ← BitString.uniformList_take (show t * S ≤ t * S + extra by omega), PMF.map_comp]
  rfl

end CslibFrontier.Probability
