module

public import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Simulation, Automatability, and Weak Automatability of Proof Systems

This module develops effective simulation and automatability for general Cook–Reckhow proof systems
`Cslib.Complexity.ProofSystem enc L` over an arbitrary encoded target language `L`.

A proof system `P` *effectively simulates* `Q` when there is a polynomial-time instance
transformation `f(a, 1^s)` preserving membership in `L` such that every `Q`-proof of `a` of length
at most `s` corresponds to a `P`-proof of `f(a, s)` of length bounded by a polynomial in
`|enc a| + s`. When `f` depends only on `a` (and not on the unary size parameter `s`), the
simulation is *strict*. Effective simulation extends ordinary Cook–Reckhow simulation and forms a
preorder on proof systems.

A proof system `P` is *automatable via `R`* if a fixed deterministic multi-tape Turing machine,
given an encoded member `enc a`, produces an `R`-proof of `a` in time polynomial in `|enc a| + |π|`
for every `P`-proof `π` of `a`. A system is *automatable* if it is automatable via itself, and
*weakly automatable* if it is automatable via some proof system `R`. Using universal clocked
simulation and partial polynomial-time iteration (dovetailing over the unary size parameter `r`),
effective simulation reduces weak automatability whenever the instance encoding has a total
polynomial-time decoder.

## Main definitions (in `CslibFrontier.Computability.Complexity.ProofSystem`)

* `EffectivelySimulates`: effective simulation between Cook–Reckhow proof systems.
* `StrictlyEffectivelySimulates`: strict effective simulation (parameter-free instance map).
* `AutomatesVia`: automation of one proof system via another by a fixed deterministic multi-tape
  Turing machine.
* `Automatable`, `WeaklyAutomatable`: automatability and weak automatability of a proof system.

## Main results

* `StrictlyEffectivelySimulates.of_simulates`: ordinary proof-system simulation implies strict
  effective simulation.
* `StrictlyEffectivelySimulates.effectivelySimulates`: strict effective simulation implies
  effective simulation.
* `EffectivelySimulates.refl`, `EffectivelySimulates.trans`: effective simulation is a preorder.
* `automatesVia_of_effective_projection`: dovetailing transfer of automation across an effective
  simulation equipped with a polynomial-time proof projection.
* `WeaklyAutomatable.of_effectivelySimulates`: effective simulation reduces weak automatability for
  any proof system whose encoding has a decoder.
-/

public section

namespace CslibFrontier.Computability.Complexity.ProofSystem

open Cslib.Complexity Turing Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

/-! ### Effective and strict effective simulation -/

/-- `P` **effectively simulates** `Q` if there exists a polynomial-time function
`f : α × ℕ → α` (with the second argument encoded in unary) preserving membership in `L` and a
polynomial `p` such that, whenever `π` is a `Q`-proof of `a` with `|π| ≤ s`, there exists a
`P`-proof `π_P` of `f (a, s)` of length at most `p(|enc a| + s)`. -/
@[expose] def EffectivelySimulates (P Q : ProofSystem enc L) : Prop :=
  ∃ (f : α × ℕ → α),
    ComputableInPolyTime f (encPair enc encUnary) enc ∧
    (∀ a s, a ∈ L ↔ f (a, s) ∈ L) ∧
    ∃ p : Polynomial ℕ,
      ∀ (a : α) (s : ℕ) (π : List Bool), Q π = a → π.length ≤ s →
        ∃ π_P : List Bool, P π_P = f (a, s) ∧ π_P.length ≤ p.eval ((enc a).length + s)

/-- `P` **strictly effectively simulates** `Q` if the polynomial-time reduction `f : α → α` depends
only on the instance `a` and not on the target proof-size parameter `s`. -/
@[expose] def StrictlyEffectivelySimulates (P Q : ProofSystem enc L) : Prop :=
  ∃ (f : α → α),
    ComputableInPolyTime f enc enc ∧
    (∀ a, a ∈ L ↔ f a ∈ L) ∧
    ∃ p : Polynomial ℕ,
      ∀ (a : α) (π : List Bool), Q π = a →
        ∃ π_P : List Bool, P π_P = f a ∧ π_P.length ≤ p.eval ((enc a).length + π.length)

/-- Strict effective simulation implies effective simulation. -/
theorem StrictlyEffectivelySimulates.effectivelySimulates {P Q : ProofSystem enc L}
    (h : StrictlyEffectivelySimulates P Q) : EffectivelySimulates P Q := by
  obtain ⟨f, hf_poly, hf_mem, p, hp⟩ := h
  refine ⟨fun x => f x.1, hf_poly.comp (fst enc encUnary), fun a _ => hf_mem a, p, ?_⟩
  intro a s π hQ hπs
  obtain ⟨π_P, hP, hlen⟩ := hp a π hQ
  exact ⟨π_P, hP, hlen.trans (poly_eval_mono p (by omega))⟩

/-- Ordinary Cook–Reckhow simulation implies strict effective simulation (via the identity map). -/
theorem StrictlyEffectivelySimulates.of_simulates {P Q : ProofSystem enc L}
    (h : P.Simulates Q) : StrictlyEffectivelySimulates P Q := by
  obtain ⟨p, hp⟩ := h
  refine ⟨id, id', fun _ => Iff.rfl, p, fun a π hQ => ?_⟩
  obtain ⟨π', hP', hlen'⟩ := hp π
  exact ⟨π', hP'.trans hQ, hlen'.trans (poly_eval_mono p (Nat.le_add_left _ _))⟩

/-- Ordinary Cook–Reckhow simulation implies effective simulation. -/
theorem EffectivelySimulates.of_simulates {P Q : ProofSystem enc L}
    (h : P.Simulates Q) : EffectivelySimulates P Q :=
  (StrictlyEffectivelySimulates.of_simulates h).effectivelySimulates

/-- Every proof system strictly effectively simulates itself. -/
@[refl]
theorem StrictlyEffectivelySimulates.refl (P : ProofSystem enc L) :
    StrictlyEffectivelySimulates P P :=
  StrictlyEffectivelySimulates.of_simulates ProofSystem.Simulates.refl

/-- Every proof system effectively simulates itself. -/
@[refl]
theorem EffectivelySimulates.refl (P : ProofSystem enc L) : EffectivelySimulates P P :=
  (StrictlyEffectivelySimulates.refl P).effectivelySimulates

/-- Effective simulation is transitive. -/
@[trans]
theorem EffectivelySimulates.trans {P Q R : ProofSystem enc L}
    (hPQ : EffectivelySimulates P Q) (hQR : EffectivelySimulates Q R) :
    EffectivelySimulates P R := by
  obtain ⟨f₁, hf₁_poly, hf₁_mem, p₁, hp₁⟩ := hPQ
  obtain ⟨f₂, hf₂_poly, hf₂_mem, p₂, hp₂⟩ := hQR
  let f : α × ℕ → α := fun x => f₁ (f₂ x, p₂.eval ((enc x.1).length + x.2))
  have harg : ComputableInPolyTime (fun x : α × ℕ => p₂.eval ((enc x.1).length + x.2))
      (encPair enc encUnary) encUnary :=
    (unary_eval p₂).comp
      (unary_add' ((encoding_length enc).comp (fst enc encUnary)) (snd enc encUnary))
  have hf_poly : ComputableInPolyTime f (encPair enc encUnary) enc :=
    hf₁_poly.comp (hf₂_poly.prod harg)
  have hf_mem : ∀ a s, a ∈ L ↔ f (a, s) ∈ L :=
    fun a s => (hf₂_mem a s).trans (hf₁_mem (f₂ (a, s)) _)
  obtain ⟨c₂, d₂, hf₂_len⟩ := hf₂_poly.polyBounded_length.exists_le
  let q₂ : Polynomial ℕ := .C c₂ * (2 * .X + 2) ^ d₂
  refine ⟨f, hf_poly, hf_mem, p₁.comp (q₂ + p₂), fun a s π hR hπs => ?_⟩
  obtain ⟨π_Q, hQ, hπQ_le⟩ := hp₂ a s π hR hπs
  obtain ⟨π_P, hP, hπP_le⟩ := hp₁ (f₂ (a, s)) (p₂.eval ((enc a).length + s)) π_Q hQ hπQ_le
  refine ⟨π_P, hP, hπP_le.trans ?_⟩
  have hf₂_le : (enc (f₂ (a, s))).length ≤ q₂.eval ((enc a).length + s) := by
    have h1 := hf₂_len (a, s)
    have hpair : (encPair enc encUnary (a, s)).length + 1 ≤ 2 * ((enc a).length + s) + 2 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have h2 := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair d₂)
    simpa [q₂] using h1.trans h2
  have hsum : (enc (f₂ (a, s))).length + p₂.eval ((enc a).length + s) ≤
      (q₂ + p₂).eval ((enc a).length + s) := by
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add_right hf₂_le _
  simpa [Polynomial.eval_comp] using poly_eval_mono p₁ hsum

/-! ### Automatability and weak automatability -/

/-- `P` is **automatable via `R`** if there exists a deterministic binary multi-tape Turing machine
with finitely many states and a polynomial `p` such that, for every instance `a` and every `P`-proof
`π` of `a`, the machine halts on `enc a` with an `R`-proof `π'` of `a` within time
`p(|enc a| + |π|)`. -/
@[expose] def AutomatesVia (P R : ProofSystem enc L) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
    (p : Polynomial ℕ),
    ∀ (a : α) (π : List Bool), P π = a →
      ∃ π' : List Bool, R π' = a ∧
        tm.Computes (enc a) π' ∧
        tm.RunsInTime (enc a) (p.eval ((enc a).length + π.length))

/-- `P` is **automatable** if it is automatable via itself. -/
@[expose] def Automatable (P : ProofSystem enc L) : Prop :=
  AutomatesVia P P

/-- `P` is **weakly automatable** if there exists a proof system `R` for `L` via which `P` is
automatable. -/
@[expose] def WeaklyAutomatable (P : ProofSystem enc L) : Prop :=
  ∃ R : ProofSystem enc L, AutomatesVia P R

/-- Every automatable proof system is weakly automatable. -/
theorem Automatable.weaklyAutomatable {P : ProofSystem enc L} (h : Automatable P) :
    WeaklyAutomatable P :=
  ⟨P, h⟩

/-! ### Dovetailed automation transfer across effective simulations -/

private theorem halted_and_output_of_computes_runsInTime {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {w out : List Bool} {t : ℕ}
    (hcomp : tm.Computes w out) (htime : tm.RunsInTime w t) :
    (tm.runFrom (tm.initCfg w) t).Halted ∧ (tm.runFrom (tm.initCfg w) t).output = out := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w t
  have hhalt : (tm.runFrom (tm.initCfg w) t).Halted := htime p le_rfl
  obtain ⟨u, hu, hout⟩ := hcomp
  have heq : tm.runFrom (tm.initCfg w) t = tm.runFrom (tm.initCfg w) u :=
    (le_total t u).elim (fun h => (runFrom_eq_of_halt tm _ h hhalt).symm)
      (fun h => runFrom_eq_of_halt tm _ h hu)
  exact ⟨hhalt, heq ▸ hout⟩

/-- **Dovetailed automation transfer**: if `f` effectively reduces `Q`-proofs to polynomial-size
`P`-proofs, `P` is automatable via `R`, and `proj` converts any `R`-proof of `f (a, r)` into an
`S`-proof of `a` in polynomial time, then `Q` is automatable via `S`. -/
theorem automatesVia_of_effective_projection
    {P Q R S : ProofSystem enc L}
    {f : α × ℕ → α}
    (hf_poly : ComputableInPolyTime f (encPair enc encUnary) enc)
    {p_sim : Polynomial ℕ}
    (hsim : ∀ (a : α) (s : ℕ) (π : List Bool),
      Q π = a → π.length ≤ s →
      ∃ π_P : List Bool, P π_P = f (a, s) ∧ π_P.length ≤ p_sim.eval ((enc a).length + s))
    (hauto : AutomatesVia P R)
    {proj : (α × ℕ) × List Bool → List Bool}
    (hproj_poly : ComputableInPolyTime proj (encPair (encPair enc encUnary) encBits) encBits)
    (hproj_ok : ∀ (a : α) (r : ℕ) (π_R : List Bool),
      R π_R = f (a, r) → S (proj ((a, r), π_R)) = a) :
    AutomatesVia Q S := by
  classical
  obtain ⟨kA, StateA, hFinA, tmA, pA, htmA⟩ := hauto
  have : Fintype StateA := Fintype.ofFinite StateA
  let eS : StateA ↪ ℕ := (Fintype.equivFin StateA).toEmbedding.trans Fin.valEmbedding
  let dA : Universal.Desc := Universal.desc eS Universal.eBit tmA
  obtain ⟨c_f, d_f, hf_len⟩ := hf_poly.polyBounded_length.exists_le
  let q_f : Polynomial ℕ := .C c_f * (2 * .X + 2) ^ d_f
  let T : Polynomial ℕ := pA.comp (q_f + p_sim)
  let St := Option ((α × ℕ) × Option (List Bool))
  let encSt := encOption (encPair (encPair enc encUnary) (encOption encBits))
  let init : α → St := fun a => some ((a, 0), none)
  let step : St → St := fun st =>
    st.elim none fun pair =>
      pair.2.elim
        (let a := pair.1.1
         let r := pair.1.2
         let budget := T.eval ((enc a).length + r)
         (Universal.runWord dA (enc (f (a, r))) budget).elim
           (some ((a, r + 1), none))
           fun π_R =>
             if decide (R π_R = f (a, r)) then some ((a, r), some π_R)
             else some ((a, r + 1), none))
        fun _ => none
  let fin : St → List Bool := fun st =>
    st.elim [] fun pair =>
      pair.2.elim [] fun π_R => proj (pair.1, π_R)
  have hinit_poly : ComputableInPolyTime init enc encSt :=
    (optionSome _).comp ((id'.prod (const 0)).prod (const none))
  have hfin_poly : ComputableInPolyTime fin encSt encBits :=
    optionElimWithInput id' (const [])
      (optionElimWithInput (snd _ _).snd' (const [])
        (hproj_poly.comp ((fst _ _).snd'.fst'.prod (snd _ _))))
  have hstep_poly : ComputableInPolyTime step encSt encSt := by
    refine optionElimWithInput id' (const none) ?_
    let encA1 := encPair encSt (encPair (encPair enc encUnary) (encOption encBits))
    have h1 := id' (encIn := encA1)
    refine optionElimWithInput h1.snd'.snd' ?_ (const none)
    have har := h1.snd'.fst'
    have ha := har.fst'
    have hr := har.snd'
    have hbudget : ComputableInPolyTime
        (fun x : St × ((α × ℕ) × Option (List Bool)) =>
          T.eval ((enc x.2.1.1).length + x.2.1.2)) encA1 encUnary :=
      (unary_eval T).comp (unary_add' ((encoding_length enc).comp ha) hr)
    have hf_word : ComputableInPolyTime
        (fun x : St × ((α × ℕ) × Option (List Bool)) => enc (f x.2.1)) encA1 encBits :=
      (of_eq (f := enc) (encOut := encBits) fun _ => rfl).comp (hf_poly.comp har)
    have hrun : ComputableInPolyTime
        (fun x : St × ((α × ℕ) × Option (List Bool)) =>
          Universal.runWord dA (enc (f x.2.1)) (T.eval ((enc x.2.1.1).length + x.2.1.2)))
        encA1 (encOption encBits) :=
      Universal.computableInPolyTime_runWord (const dA) hf_word hbudget
    have hnext1 : ComputableInPolyTime
        (fun x : St × ((α × ℕ) × Option (List Bool)) =>
          (some ((x.2.1.1, x.2.1.2 + 1), none) : St)) encA1 encSt :=
      (optionSome _).comp ((ha.prod (unary_add' hr (const 1))).prod (const none))
    refine optionElimWithInput hrun hnext1 ?_
    let encA2 := encPair encA1 encBits
    have h2 := id' (encIn := encA2)
    have hchk := decide_eq' (R.computable.comp h2.snd') (hf_poly.comp (har.comp h2.fst'))
    have hfound : ComputableInPolyTime
        (fun b : (St × ((α × ℕ) × Option (List Bool))) × List Bool =>
          (some (b.1.2.1, some b.2) : St)) encA2 encSt :=
      (optionSome _).comp ((har.comp h2.fst').prod ((optionSome encBits).comp h2.snd'))
    exact hchk.ite' hfound (hnext1.comp h2.fst')
  obtain ⟨k, State, hFin, tm, c, d, hterm, -⟩ :=
    exists_partial_iterateWhile hinit_poly hstep_poly hfin_poly
  let p_out : Polynomial ℕ := .C c * (.X + 2) * (5 * .X + T + 6) ^ d
  refine ⟨k, State, hFin, tm, p_out, fun a π hQ => ?_⟩
  set s := π.length
  set X := (enc a).length + s
  let Good : ℕ → Prop := fun r =>
    ∃ π_R : List Bool,
      Universal.runWord dA (enc (f (a, r))) (T.eval ((enc a).length + r)) = some π_R ∧
      R π_R = f (a, r)
  have hGood_s : Good s := by
    obtain ⟨π_P, hP, hπP_le⟩ := hsim a s π hQ le_rfl
    obtain ⟨π_R, hR, hcomp, htime⟩ := htmA (f (a, s)) π_P hP
    obtain ⟨hhalt, hout⟩ := halted_and_output_of_computes_runsInTime hcomp htime
    have hf_s : (enc (f (a, s))).length ≤ q_f.eval X := by
      have h1 := hf_len (a, s)
      have hpair : (encPair enc encUnary (a, s)).length + 1 ≤ 2 * X + 2 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate, X]; omega
      have h2 := Nat.mul_le_mul_left c_f (Nat.pow_le_pow_left hpair d_f)
      simpa [q_f] using h1.trans h2
    have htime_le : pA.eval ((enc (f (a, s))).length + π_P.length) ≤ T.eval X := by
      have harg : (enc (f (a, s))).length + π_P.length ≤ (q_f + p_sim).eval X := by
        simp only [Polynomial.eval_add]
        exact Nat.add_le_add hf_s hπP_le
      simpa [T, Polynomial.eval_comp] using poly_eval_mono pA harg
    have hrun := Universal.runWord_desc_of_halted eS tmA hhalt htime_le
    rw [hout] at hrun
    exact ⟨π_R, hrun, hR⟩
  let r₀ := Nat.find (⟨s, hGood_s⟩ : ∃ r, Good r)
  have hr₀_le : r₀ ≤ s := Nat.find_min' ⟨s, hGood_s⟩ hGood_s
  have hr₀_good : Good r₀ := Nat.find_spec (⟨s, hGood_s⟩ : ∃ r, Good r)
  have hr₀_min : ∀ n < r₀, ¬ Good n := fun n hn => Nat.find_min (⟨s, hGood_s⟩ : ∃ r, Good r) hn
  obtain ⟨π_R, hrun_r₀, hR_r₀⟩ := hr₀_good
  have htrace : ∀ n ≤ r₀, step^[n] (init a) = some ((a, n), none) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply', hprev]
      have hbad : ¬ Good m := hr₀_min m (by omega)
      dsimp only [step, Option.elim_some, Option.elim_none]
      cases hrm : Universal.runWord dA (enc (f (a, m))) (T.eval ((enc a).length + m)) with
      | none => rfl
      | some w =>
        have hne : R w ≠ f (a, m) := fun heq => hbad ⟨w, hrm, heq⟩
        simp [hne]
  have hstep_r₀ : step^[r₀ + 1] (init a) = some ((a, r₀), some π_R) := by
    rw [Function.iterate_succ_apply', htrace r₀ le_rfl]
    dsimp only [step, Option.elim_some, Option.elim_none]
    rw [hrun_r₀]
    simp [hR_r₀]
  have hstep_halt : step^[r₀ + 2] (init a) = none := by
    rw [Function.iterate_succ_apply', hstep_r₀]
    rfl
  let l := 4 * X + T.eval X + 5
  have hlen_bound : ∀ n ≤ r₀ + 1, (encSt (step^[n] (init a))).length ≤ l := by
    intro n hn
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [htrace n (Nat.le_of_lt_succ hlt)]
      simp only [encSt, encOption_some, encOption_none, List.length_cons, List.length_nil,
        length_encPair, encUnary_apply, List.length_replicate]
      omega
    · rw [hstep_r₀]
      have hpiR_len : π_R.length ≤ T.eval X := by
        have h1 := Universal.length_le_of_runWord_eq_some hrun_r₀
        have h2 := poly_eval_mono T (show (enc a).length + r₀ ≤ X by omega)
        exact h1.trans h2
      simp only [encSt, encOption_some, List.length_cons, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      omega
  have hne_before : ∀ n < r₀ + 1, encSt (step^[n + 1] (init a)) ≠ [] := by
    intro n hn
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · rw [htrace (n + 1) (by omega)]
      simp [encSt]
    · rw [hstep_r₀]
      simp [encSt]
  have hnil_end : encSt (step^[r₀ + 1 + 1] (init a)) = [] := by
    rw [show r₀ + 1 + 1 = r₀ + 2 from rfl, hstep_halt]
    rfl
  have hrun_tm := hterm a (r₀ + 1) l hlen_bound hne_before hnil_end
  have hfin_eq : fin (step^[r₀ + 1] (init a)) = proj ((a, r₀), π_R) := by
    rw [hstep_r₀]; rfl
  rw [hfin_eq, encBits_apply] at hrun_tm
  refine ⟨proj ((a, r₀), π_R), hproj_ok a r₀ π_R hR_r₀, hrun_tm.1, ?_⟩
  refine hrun_tm.2.1.mono ?_
  have hr_le : r₀ + 1 + 1 ≤ X + 2 := by omega
  have hl_le : l + (enc a).length + 1 ≤ (5 * .X + T + 6).eval X := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, l]
    omega
  have hpow : (l + (enc a).length + 1) ^ d ≤ ((5 * .X + T + 6).eval X) ^ d :=
    Nat.pow_le_pow_left hl_le d
  have hmul : c * (r₀ + 1 + 1) * (l + (enc a).length + 1) ^ d ≤
      c * (X + 2) * ((5 * .X + T + 6).eval X) ^ d :=
    Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) hpow
  simpa only [p_out, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] using hmul

private def effectiveCompanionProofSystem
    (D : Decoder enc)
    (f : α × ℕ → α)
    (hf_poly : ComputableInPolyTime f (encPair enc encUnary) enc)
    (hf_mem : ∀ a s, a ∈ L ↔ f (a, s) ∈ L)
    (R : ProofSystem enc L) : ProofSystem enc L where
  toFun π :=
    let dec : Decoder (encPair (encPair enc encUnary) encBits) :=
      .pair (.pair D .unary) .bits
    let cert := dec.decode π
    if decide (enc (R cert.2) = enc (f cert.1)) then cert.1.1 else R []
  computable := by
    let dec : Decoder (encPair (encPair enc encUnary) encBits) :=
      .pair (.pair D .unary) .bits
    obtain ⟨_, _, hD⟩ := dec.computable
    have hdec : ComputableInPolyTime dec.decode encBits
        (encPair (encPair enc encUnary) encBits) := hD.computableInPolyTime
    have henc : ComputableInPolyTime enc enc encBits := of_eq fun _ => rfl
    have hchk := decide_eq' (henc.comp (R.computable.comp hdec.snd'))
      (henc.comp (hf_poly.comp hdec.fst'))
    exact hchk.ite' hdec.fst'.fst' (const (R []))
  range_eq := by
    let dec : Decoder (encPair (encPair enc encUnary) encBits) :=
      .pair (.pair D .unary) .bits
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · have heq : R (dec.decode π).2 = f (dec.decode π).1 :=
          enc.injective (of_decide_eq_true h)
        have hmem : f (dec.decode π).1 ∈ L := heq ▸ R.mem (dec.decode π).2
        exact (hf_mem (dec.decode π).1.1 (dec.decode π).1.2).2 hmem
      · exact R.mem []
    · have hf0 : f (a, 0) ∈ L := (hf_mem a 0).1 ha
      obtain ⟨π_R, hπR⟩ := R.exists_eq hf0
      refine ⟨encPair (encPair enc encUnary) encBits ((a, 0), π_R), ?_⟩
      dsimp only
      rw [dec.decode_enc]
      simp [hπR]

/-- **Effective simulation reduces weak automatability**: for any encoded target language with a
total polynomial-time decoder, if `P` effectively simulates `Q` and `P` is weakly automatable,
then `Q` is weakly automatable. -/
theorem WeaklyAutomatable.of_effectivelySimulates (D : Decoder enc)
    {P Q : ProofSystem enc L}
    (hsim : EffectivelySimulates P Q) (hP : WeaklyAutomatable P) : WeaklyAutomatable Q := by
  obtain ⟨f, hf_poly, hf_mem, p_sim, hp_sim⟩ := hsim
  obtain ⟨R, hauto⟩ := hP
  let S := effectiveCompanionProofSystem D f hf_poly hf_mem R
  refine ⟨S, automatesVia_of_effective_projection hf_poly hp_sim hauto
    (of_eq (f := encPair (encPair enc encUnary) encBits) (encOut := encBits) fun _ => rfl)
    fun a r π_R hR => ?_⟩
  let dec : Decoder (encPair (encPair enc encUnary) encBits) :=
    .pair (.pair D .unary) .bits
  change (if decide (enc (R (dec.decode (encPair (encPair enc encUnary) encBits ((a, r), π_R))).2) =
      enc (f (dec.decode (encPair (encPair enc encUnary) encBits ((a, r), π_R))).1)) then
      (dec.decode (encPair (encPair enc encUnary) encBits ((a, r), π_R))).1.1 else R []) = a
  rw [dec.decode_enc]
  simp [hR]

end CslibFrontier.Computability.Complexity.ProofSystem
