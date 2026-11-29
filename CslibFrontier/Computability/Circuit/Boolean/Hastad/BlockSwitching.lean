module

public import CslibFrontier.Computability.Circuit.Boolean.Hastad.BlockTree
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Projection Switching Lemma and Sipser Survival Bounds

Continuation of `CslibFrontier.Computability.Circuit.Boolean.Hastad.BlockTree`: proves the exact
decoder inverse, product weight accounting, hint-sum bound, main block-projection switching lemma
(`blockSwitching_bound` and `blockSwitching_bound_general`), and the two Sipser survival bounds
(`allTrueBlock_weight_bound` and `fewAliveBlocks_weight_bound`).
-/

public section

namespace CslibFrontier.Circuits.Boolean.Hastad

open Cslib Finset

/-! ### Fixed-Size Hint Codes, Decoder Inverse, and Weight Accounting -/

/-- A fixed-size hint code for a trace of total block count `r` and DNF width `t`:
* `pos k`: `(literal index in Fin t, branch value in Bool)` for the `k`-th block (`k : Fin r`),
* `stepEnd k`: whether the `k`-th block ends its trace step,
* `flips k`: bitmask in `Fin t → Bool` of literals whose `v` coordinate was flipped from `false`
  to `true` at the step ending at `k` (all `false` when `stepEnd k = false`). -/
abbrev HintCode (t r : ℕ) :=
  (Fin r → Fin t × Bool) × (Fin r → Bool) × (Fin r → Fin t → Bool)

/-- Total number of `false → true` flips recorded in a hint code. -/
def hintCodeFlips {t r : ℕ} (h : HintCode t r) : ℕ :=
  ∑ k : Fin r, (Finset.univ.filter fun j : Fin t => h.2.2 k j = true).card

/-- Helper: build the list of `(pos, val)` pairs and flip mask for one step `(C, pairs)`. -/
noncomputable def encodeStepHint {m b t : ℕ} (ht : 1 ≤ t) (v : Fin m → Fin b → Bool)
    (step : TraceStep m b) : List (Fin t × Bool) × (Fin t → Bool) :=
  let J := step.2.map Prod.fst
  let posPairs : List (Fin t × Bool) := step.2.map fun (i, val) =>
    let idx := (step.1.findIdx fun l => l.block == i)
    (if h : idx < t then ⟨idx, h⟩ else ⟨0, ht⟩, val)
  let flipMask : Fin t → Bool := fun j =>
    if h : j.1 < step.1.length then
      let l := step.1[j.1]'h
      decide (l.block ∈ J) && l.pol && !v l.block l.slot
    else false
  (posPairs, flipMask)

/-- Encode a list of step hints of total block length `r` into a `HintCode t r`. -/
def packSteps {t : ℕ} (ht : 1 ≤ t) :
    (steps : List (List (Fin t × Bool) × (Fin t → Bool))) →
    HintCode t ((steps.map fun st => st.1.length).sum)
  | [] => (fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k)
  | (bs, fl) :: rest =>
    let tail := packSteps ht rest
    let n₁ := bs.length
    let n₂ := (rest.map fun st => st.1.length).sum
    have hsum : (((bs, fl) :: rest).map fun st => st.1.length).sum = n₁ + n₂ := by
      simp [n₁, n₂]
    (fun k =>
      if h : k.1 < n₁ then bs[k.1]'h
      else tail.1 ⟨k.1 - n₁, by have := k.2; omega⟩,
     fun k =>
      if h : k.1 < n₁ then decide (k.1 + 1 = n₁)
      else tail.2.1 ⟨k.1 - n₁, by have := k.2; omega⟩,
     fun k =>
      if h : k.1 < n₁ then if k.1 + 1 = n₁ then fl else fun _ => false
      else tail.2.2 ⟨k.1 - n₁, by have := k.2; omega⟩)

/-- Cast a `HintCode t r₁` along `r₁ = r₂`. -/
def castHintCode {t r₁ r₂ : ℕ} (h : r₁ = r₂) (c : HintCode t r₁) : HintCode t r₂ :=
  h ▸ c

theorem hintCodeFlips_cast {t r₁ r₂ : ℕ} (heq : r₁ = r₂) (c : HintCode t r₁) :
    hintCodeFlips (castHintCode heq c) = hintCodeFlips c := by
  subst heq; rfl

theorem hintCodeFlips_packSteps {t : ℕ} (ht : 1 ≤ t)
    (steps : List (List (Fin t × Bool) × (Fin t → Bool)))
    (hne : ∀ st ∈ steps, st.1 ≠ []) :
    hintCodeFlips (packSteps ht steps) =
      (steps.map fun st => (Finset.univ.filter fun j : Fin t => st.2 j = true).card).sum := by
  induction steps with
  | nil => simp [packSteps, hintCodeFlips]
  | cons st rest ih =>
    rcases st with ⟨bs, fl⟩
    have hbs : bs ≠ [] := hne _ List.mem_cons_self
    have hn₁ : 0 < bs.length := List.length_pos_of_ne_nil hbs
    have hrest := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    set n₁ := bs.length
    set n₂ := (rest.map fun st => st.1.length).sum
    simp only [List.map_cons, List.sum_cons, ← hrest]
    unfold hintCodeFlips
    change ∑ k : Fin (n₁ + n₂),
        (Finset.univ.filter fun j : Fin t =>
          (packSteps ht ((bs, fl) :: rest)).2.2 k j = true).card = _
    rw [Fin.sum_univ_add]
    congr 1
    · have hsingle : ∀ k : Fin n₁,
          (Finset.univ.filter fun j : Fin t => (packSteps ht ((bs, fl) :: rest)).2.2
            (Fin.castAdd n₂ k) j = true).card =
          if k = ⟨n₁ - 1, by omega⟩ then
            (Finset.univ.filter fun j : Fin t => fl j = true).card
          else 0 := by
        intro k
        have hlt : k.1 < bs.length := k.2
        simp only [packSteps, Fin.val_castAdd, hlt, ↓reduceDIte]
        by_cases hk : k.1 + 1 = bs.length
        · have hk' : k = ⟨n₁ - 1, by omega⟩ := Fin.ext (show k.1 = n₁ - 1 by dsimp only [n₁]; omega)
          simp only [hk, ↓reduceIte]; simp only [hk', ↓reduceIte]
        · have hk' : k ≠ ⟨n₁ - 1, by omega⟩ := fun h =>
            hk (by have := congrArg Fin.val h; dsimp only [n₁] at this; omega)
          simp [hk, hk']
      simp only [hsingle]
      rw [Finset.sum_ite_eq' Finset.univ (⟨n₁ - 1, by omega⟩ : Fin n₁)]
      simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hge : ¬ (n₁ + k.1 < bs.length) := by omega
      simp [packSteps, hge, n₁]

/-- Restore a single step from `(s_cur, v_cur, σ)` using `(bs, fl)` and the found term `C`. -/
def restoreStep {m b t : ℕ} (C : BlockTerm m b)
    (s : Fin m → Bool) (v : Fin m → Fin b → Bool) (σ : Fin m → Option Bool)
    (bs : List (Fin t × Bool)) (fl : Fin t → Bool) :
    (Fin m → Bool) × (Fin m → Fin b → Bool) × (Fin m → Option Bool) :=
  let pairs : List (Fin m × Bool) := bs.filterMap fun (pos, val) =>
    if h : pos.1 < C.length then some ((C[pos.1]'h).block, val) else none
  let J := pairs.map Prod.fst
  let sNext := fun i => if i ∈ J then true else s i
  let vNext := fun i j =>
    if (Finset.univ.filter fun idx : Fin t =>
        fl idx = true ∧ ∃ h : idx.1 < C.length,
          (C[idx.1]'h).block = i ∧ (C[idx.1]'h).slot = j).Nonempty
    then false else v i j
  (sNext, vNext, updateMany σ pairs)

/-- Decode a list of step hints from `(s_cur, v_cur, σ)` to recover `(s, v)`. -/
def decodeSteps {m b t : ℕ} (F : BlockDNF m b)
    (s : Fin m → Bool) (v : Fin m → Fin b → Bool) (σ : Fin m → Option Bool) :
    List (List (Fin t × Bool) × (Fin t → Bool)) → (Fin m → Bool) × (Fin m → Fin b → Bool)
  | [] => (s, v)
  | (bs, fl) :: rest =>
    match F.find? (fun C => !termFalsified s v σ C) with
    | none => (s, v)
    | some C =>
      let nxt := restoreStep C s v σ bs fl
      decodeSteps F nxt.1 nxt.2.1 nxt.2.2 rest

/-- Unpack a `HintCode t r` directly into `List (List (Fin t × Bool) × (Fin t → Bool))`. -/
def unpackHintCode {t r : ℕ} (h : HintCode t r) : List (List (Fin t × Bool) × (Fin t → Bool)) :=
  let rec go : (k : ℕ) → k ≤ r → List (Fin t × Bool) →
      List (List (Fin t × Bool) × (Fin t → Bool))
    | 0, _, _ => []
    | k + 1, hk, acc =>
      let idx : Fin r := ⟨r - (k + 1), by omega⟩
      let acc' := h.1 idx :: acc
      if h.2.1 idx then (acc'.reverse, h.2.2 idx) :: go k (by omega) []
      else go k (by omega) acc'
  go r le_rfl []

private theorem unpackHintCode_go_congr {t r k₁ k₂ : ℕ} (h : HintCode t r)
    (heq : k₁ = k₂) (h₁ : k₁ ≤ r) (h₂ : k₂ ≤ r) (acc : List (Fin t × Bool)) :
    unpackHintCode.go h k₁ h₁ acc = unpackHintCode.go h k₂ h₂ acc := by
  subst heq; rfl

theorem unpackHintCode_packSteps {t : ℕ} (ht : 1 ≤ t)
    (steps : List (List (Fin t × Bool) × (Fin t → Bool)))
    (hne : ∀ st ∈ steps, st.1 ≠ []) :
    unpackHintCode (packSteps ht steps) = steps := by
  have hgen : ∀ (r : ℕ) (h : HintCode t r) (steps' : List (List (Fin t × Bool) × (Fin t → Bool)))
      (k : ℕ) (hk : k ≤ r) (acc : List (Fin t × Bool)),
      (∀ st ∈ steps', st.1 ≠ []) →
      (hsum : (steps'.map fun st => st.1.length).sum = k) →
      (∀ (j : Fin (steps'.map fun st => st.1.length).sum),
        h.1 ⟨r - k + j.1, by have := j.2; omega⟩ = (packSteps ht steps').1 j ∧
        h.2.1 ⟨r - k + j.1, by have := j.2; omega⟩ = (packSteps ht steps').2.1 j ∧
        h.2.2 ⟨r - k + j.1, by have := j.2; omega⟩ = (packSteps ht steps').2.2 j) →
      acc = [] →
      unpackHintCode.go h k hk acc = steps' := by
    intro r h steps'
    induction steps' with
    | nil =>
      intro k hk acc _ hsum _ _
      simp only [List.map_nil, List.sum_nil] at hsum
      subst hsum; rfl
    | cons st rest ih =>
      rcases st with ⟨bs, fl⟩
      intro k hk acc hne' hsum hagree hacc
      subst hacc
      have hbs : bs ≠ [] := hne' _ List.mem_cons_self
      have hlen : bs.length + (rest.map fun st => st.1.length).sum = k := by
        simpa [List.map_cons, List.sum_cons] using hsum
      -- Step through the `bs.length` entries of `bs`
      have hstep : ∀ (m : ℕ) (hm : m ≤ bs.length) (pref : List (Fin t × Bool)),
          pref.reverse = bs.take m →
          (m < bs.length →
            unpackHintCode.go h (k - m) (by omega) pref =
              (bs, fl) :: unpackHintCode.go h (k - bs.length) (by omega) []) := by
        intro m
        induction hrem : bs.length - m generalizing m with
        | zero => intro hm _ _ hlt; omega
        | succ d ihd =>
          intro hm pref hpref hlt
          have hkm : k - m = (k - (m + 1)) + 1 := by omega
          rw [unpackHintCode_go_congr h hkm (by omega) (by omega) pref]
          conv_lhs => unfold unpackHintCode.go
          have hidxEq : r - (k - (m + 1) + 1) = r - k + m := by omega
          have hidx : (⟨r - (k - (m + 1) + 1), by omega⟩ : Fin r) = ⟨r - k + m, by omega⟩ :=
            Fin.ext hidxEq
          have hag := hagree ⟨m, by omega⟩
          dsimp only at hag ⊢
          rw [hidx, hag.1, hag.2.1, hag.2.2]
          simp only [packSteps, hlt, ↓reduceDIte]
          by_cases hlast : m + 1 = bs.length
          · simp only [hlast, decide_true, ↓reduceIte]
            have hrev : (bs[m]'hlt :: pref).reverse = bs := by
              rw [List.reverse_cons, hpref]
              have htake := List.take_succ_eq_append_getElem (l := bs) hlt
              rw [← htake, hlast, List.take_length]
            rw [hrev]
          · simp only [decide_eq_false hlast, Bool.false_eq_true, ↓reduceIte]
            have hpref' : (bs[m]'hlt :: pref).reverse = bs.take (m + 1) := by
              rw [List.reverse_cons, hpref, List.take_succ_eq_append_getElem hlt]
            exact ihd (m + 1) (by omega) (by omega) (bs[m]'hlt :: pref) hpref' (by omega)
      have hpos : 0 < bs.length := List.length_pos_of_ne_nil hbs
      have hgo0 := hstep 0 (Nat.zero_le _) [] rfl hpos
      rw [unpackHintCode_go_congr h (Nat.sub_zero k).symm hk (by omega) [], hgo0]
      congr 1
      apply ih (k - bs.length) (by omega) [] (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
        (by omega) _ rfl
      intro j
      have hag := hagree ⟨bs.length + j.1, by have := j.2; omega⟩
      have hge : ¬ (bs.length + j.1 < bs.length) := by omega
      have hidxEq : r - (k - bs.length) + j.1 = r - k + (bs.length + j.1) := by omega
      have hfinEq : (⟨r - (k - bs.length) + j.1, by have := j.2; omega⟩ : Fin r) =
          ⟨r - k + (bs.length + j.1), by have := j.2; omega⟩ := Fin.ext hidxEq
      rw [hfinEq, hag.1, hag.2.1, hag.2.2]
      simp [packSteps, hge]
  unfold unpackHintCode
  exact hgen _ (packSteps ht steps) steps _ le_rfl [] hne rfl
    (fun j => by
      have : ((steps.map fun st => st.1.length).sum - (steps.map fun st => st.1.length).sum + j.1) =
          j.1 := by omega
      have hf : (⟨(steps.map fun st => st.1.length).sum -
          (steps.map fun st => st.1.length).sum + j.1, by have := j.2; omega⟩ : Fin _) = j :=
        Fin.ext this
      rw [hf]; exact ⟨rfl, rfl, rfl⟩)
    rfl

/-- Encode a valid trace into a list of step hints. -/
noncomputable def encodeTraceHints {m b t : ℕ} (ht : 1 ≤ t) (v : Fin m → Fin b → Bool)
    (trace : List (TraceStep m b)) : List (List (Fin t × Bool) × (Fin t → Bool)) :=
  trace.map (encodeStepHint ht v)

theorem encodeTraceHints_lengths {m b t : ℕ} (ht : 1 ≤ t) (v : Fin m → Fin b → Bool)
    (trace : List (TraceStep m b)) :
    ((encodeTraceHints ht v trace).map fun st => st.1.length).sum = traceLen trace := by
  induction trace with
  | nil => rfl
  | cons step rest ih =>
    simp only [encodeTraceHints, traceLen_def, List.map_cons, List.sum_cons, encodeStepHint,
      List.length_map] at ih ⊢
    omega

/-- Exact decoder recovery: `decodeSteps` recovers `(s, v)` from `(applyTrace s v trace)` and
`encodeTraceHints ht v trace`! -/
theorem decodeSteps_applyTrace {m b t : ℕ} (ht : 1 ≤ t) {F : BlockDNF m b} (hF : F.IsClean t)
    {s : Fin m → Bool} {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ}
    {trace : List (TraceStep m b)} (hvt : ValidTrace F s v σ r trace) :
    decodeSteps F (applyTrace s v trace).1 (applyTrace s v trace).2 σ
      (encodeTraceHints ht v trace) = (s, v) := by
  induction trace generalizing σ r with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨C, pairs⟩
    have hspec := validTrace_blocks_spec hvt
    have hfind' := find?_applyTrace_eq_some hF hvt
    rcases hvt with ⟨hfind0, hne, hnd, hsub, htail⟩
    have hCF : C ∈ F := List.mem_of_find?_eq_some hfind0
    have hCclean : C.IsClean t := hF C hCF
    simp only [encodeTraceHints, List.map_cons, decodeSteps, hfind']
    -- Check `restoreStep` recovers `(applyTrace s v rest, updateMany σ pairs)`!
    have hpairsEq : ((encodeStepHint ht v (C, pairs)).1.filterMap fun (pos, val) =>
        if h : pos.1 < C.length then some ((C[pos.1]'h).block, val) else none) = pairs := by
      simp only [encodeStepHint, List.filterMap_map]
      have hconv : ∀ p ∈ pairs,
          (let idx := C.findIdx fun l => l.block == p.1
           let pos : Fin t := if h : idx < t then ⟨idx, h⟩ else ⟨0, ht⟩
           if h : pos.1 < C.length then some ((C[pos.1]'h).block, p.2) else none) = some p := by
        intro p hp
        have hiFB : p.1 ∈ freeBlocks s v σ C := hsub p.1 (List.mem_map_of_mem hp)
        obtain ⟨l, hlC, hlB, -⟩ := mem_freeBlocks_iff.mp hiFB
        have hex : ∃ l' ∈ C, (l'.block == p.1) = true := ⟨l, hlC, by simp [hlB]⟩
        have hltC : C.findIdx (fun l' => l'.block == p.1) < C.length :=
          List.findIdx_lt_length.mpr hex
        have hltT : C.findIdx (fun l' => l'.block == p.1) < t := lt_of_lt_of_le hltC hCclean.1
        have hpred : (C[C.findIdx (fun l' => l'.block == p.1)]'hltC).block = p.1 := by
          simpa using List.findIdx_getElem (w := hltC)
        simp only [hltT, ↓reduceDIte, hltC, hpred]
      have hfm : ∀ (l : List (Fin m × Bool)) (g : Fin m × Bool → Option (Fin m × Bool)),
          (∀ x ∈ l, g x = some x) → l.filterMap g = l := by
        intro l g hg
        induction l with
        | nil => rfl
        | cons x xs ihx =>
          simp [hg x List.mem_cons_self,
            ihx (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
      exact hfm pairs _ hconv
    have hndAll : (traceBlocks ((C, pairs) :: rest)).Nodup := hspec.2.1
    simp only [traceBlocks_def, List.flatMap_cons, List.nodup_append] at hndAll
    have hsRest : (restoreStep C (applyTrace s v ((C, pairs) :: rest)).1
        (applyTrace s v ((C, pairs) :: rest)).2 σ
        (encodeStepHint ht v (C, pairs)).1 (encodeStepHint ht v (C, pairs)).2).1 =
        (applyTrace s v rest).1 := by
      funext i
      simp only [restoreStep, hpairsEq]
      by_cases hi : i ∈ pairs.map Prod.fst
      · simp only [hi, ↓reduceIte]
        have hnotR : i ∉ traceBlocks rest := fun h => hndAll.2.2 i hi i h rfl
        have hsi : s i = true := (hspec.2.2 i (by simp [traceBlocks_def, hi])).1
        simp [applyTrace_s_eq, hnotR, hsi]
      · simp only [hi, ↓reduceIte, applyTrace_cons, applyStep_def]
    have hvRest : (restoreStep C (applyTrace s v ((C, pairs) :: rest)).1
        (applyTrace s v ((C, pairs) :: rest)).2 σ
        (encodeStepHint ht v (C, pairs)).1 (encodeStepHint ht v (C, pairs)).2).2.1 =
        (applyTrace s v rest).2 := by
      funext i j
      simp only [restoreStep, hpairsEq]
      by_cases hfl : (Finset.univ.filter fun idx : Fin t =>
          (encodeStepHint ht v (C, pairs)).2 idx = true ∧
          ∃ h : idx.1 < C.length, (C[idx.1]'h).block = i ∧ (C[idx.1]'h).slot = j).Nonempty
      · simp only [hfl, ↓reduceIte]
        obtain ⟨idx, hidx⟩ := hfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeStepHint] at hidx
        rcases hidx with ⟨hflIdx, hltC, hb, hs'⟩
        simp only [hltC, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at hflIdx
        have hiJ : i ∈ pairs.map Prod.fst := hb ▸ hflIdx.1.1
        have hnotR : i ∉ traceBlocks rest := fun h => hndAll.2.2 i hiJ i h rfl
        rw [applyTrace_v_of_not_mem s v rest hnotR j, ← hb, ← hs', hflIdx.2]
      · simp only [hfl, ↓reduceIte, applyTrace_cons, applyStep_def]
        by_cases hiJ : i ∈ pairs.map Prod.fst
        · have hnotR : i ∉ traceBlocks rest := fun h => hndAll.2.2 i hiJ i h rfl
          by_cases hpos : C.any (fun l => l.block == i && l.slot == j && l.pol) = true
          · simp only [hiJ, decide_true, hpos, Bool.true_and, ↓reduceIte]
            rw [applyTrace_v_of_not_mem s v rest hnotR j]
            obtain ⟨l, hlC, hlP⟩ := List.any_eq_true.mp hpos
            simp only [Bool.and_eq_true, beq_iff_eq] at hlP
            obtain ⟨idx, hidxC, rfl⟩ := List.getElem_of_mem hlC
            have hidxT : idx < t := lt_of_lt_of_le hidxC hCclean.1
            by_contra hvne
            have hv0 : v i j = false := by
              cases h : v i j
              · rfl
              · exact absurd h.symm hvne
            apply hfl
            refine ⟨⟨idx, hidxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hidxC,
              hlP.1.1, hlP.1.2⟩⟩
            simp only [encodeStepHint, hidxC, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true']
            exact ⟨⟨hlP.1.1.symm ▸ hiJ, hlP.2⟩, hlP.1.1.symm ▸ hlP.1.2.symm ▸ hv0⟩
          · simp only [hiJ, decide_true, Bool.true_and, Bool.eq_false_iff.mpr hpos,
              Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false hiJ, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hσRest : (restoreStep C (applyTrace s v ((C, pairs) :: rest)).1
        (applyTrace s v ((C, pairs) :: rest)).2 σ
        (encodeStepHint ht v (C, pairs)).1 (encodeStepHint ht v (C, pairs)).2).2.2 =
        updateMany σ pairs := by
      simp [restoreStep, hpairsEq]
    rw [hsRest, hvRest, hσRest]
    cases rest with
    | nil => rfl
    | cons step2 tail =>
      exact ih htail.2.2

/-- Exact weight equation for `applyTrace`: every block in `trace` multiplies `sWeight` by
`Q - 1`, and every flipped literal multiplies `vWeight` by `P - 1`. -/
theorem blockWeight_applyTrace {m b t Q P : ℕ} (ht : 1 ≤ t) {F : BlockDNF m b} (hF : F.IsClean t)
    {s : Fin m → Bool} {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ}
    {trace : List (TraceStep m b)} (hvt : ValidTrace F s v σ r trace) :
    blockWeight Q P (applyTrace s v trace).1 (applyTrace s v trace).2 =
      (Q - 1) ^ r *
      (P - 1) ^ ((encodeTraceHints ht v trace).map fun st =>
        (Finset.univ.filter fun j : Fin t => st.2 j = true).card).sum *
      blockWeight Q P s v := by
  induction trace generalizing σ r with
  | nil =>
    rw [validTrace_nil_iff] at hvt
    subst hvt
    simp [applyTrace_nil, encodeTraceHints]
  | cons step rest ih =>
    rcases step with ⟨C, pairs⟩
    have hspec := validTrace_blocks_spec hvt
    rcases hvt with ⟨hfind0, -, hnd, -, htail⟩
    have hCF : C ∈ F := List.mem_of_find?_eq_some hfind0
    have hCclean : C.IsClean t := hF C hCF
    have hndAll : (traceBlocks ((C, pairs) :: rest)).Nodup := hspec.2.1
    simp only [traceBlocks_def, List.flatMap_cons, List.nodup_append] at hndAll
    set J := pairs.map Prod.fst
    -- Compare `sWeight` across `applyStep`
    have hsStep : sWeight Q (applyTrace s v ((C, pairs) :: rest)).1 =
        (Q - 1) ^ pairs.length * sWeight Q (applyTrace s v rest).1 := by
      set sR := (applyTrace s v rest).1
      have hcard : (Finset.univ.filter fun i : Fin m => i ∈ J).card = pairs.length := by
        have h1 : (Finset.univ.filter fun i : Fin m => i ∈ J) = J.toFinset := by
          ext i; simp
        rw [h1, List.toFinset_card_of_nodup hnd, List.length_map]
      rw [sWeight_def, sWeight_def]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ J)]
      conv_rhs =>
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ J)]
      have hOnJ : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ J),
          (if (applyTrace s v ((C, pairs) :: rest)).1 i then 1 else Q - 1) =
          (Q - 1) ^ pairs.length := by
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ J),
            (if (applyTrace s v ((C, pairs) :: rest)).1 i then 1 else Q - 1) = Q - 1 := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi' : i ∈ pairs.map Prod.fst := hi
          simp only [applyTrace_cons, applyStep_def, hi', ↓reduceIte, Bool.false_eq_true]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
      have hOnJ_R : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ J),
          (if sR i then 1 else Q - 1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hnotR : i ∉ traceBlocks rest := fun h => hndAll.2.2 i hi i h rfl
        have hsi : s i = true := (hspec.2.2 i (by simp [traceBlocks_def, J, hi])).1
        simp [sR, applyTrace_s_eq, hnotR, hsi]
      have hOffJ : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i ∈ J),
          (if (applyTrace s v ((C, pairs) :: rest)).1 i then 1 else Q - 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i ∈ J),
          (if sR i then 1 else Q - 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi' : i ∉ pairs.map Prod.fst := hi
        simp only [sR, applyTrace_cons, applyStep_def, hi', ↓reduceIte]
      rw [hOnJ, hOnJ_R, hOffJ, one_mul]
    -- Compare `vWeight` across `applyStep`
    set fl := (encodeStepHint ht v (C, pairs)).2
    have hvStep : vWeight P (applyTrace s v ((C, pairs) :: rest)).2 =
        (P - 1) ^ (Finset.univ.filter fun idx : Fin t => fl idx = true).card *
          vWeight P (applyTrace s v rest).2 := by
      set vR := (applyTrace s v rest).2
      let flipPred : Fin m × Fin b → Bool := fun p =>
        decide (p.1 ∈ J) && C.any (fun l => l.block == p.1 && l.slot == p.2 && l.pol) && !v p.1 p.2
      have hcardEq : (Finset.univ.filter fun p : Fin m × Fin b => flipPred p = true).card =
          (Finset.univ.filter fun idx : Fin t => fl idx = true).card := by
        refine Finset.card_bij
          (fun p hp =>
            let idx := C.findIdx (fun l => l.block == p.1 && l.slot == p.2)
            if h : idx < t then ⟨idx, h⟩ else ⟨0, ht⟩)
          ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true'] at hp ⊢
          obtain ⟨⟨hpJ, hhas⟩, hpv0⟩ := hp
          obtain ⟨l, hlC, hlP⟩ := List.any_eq_true.mp hhas
          simp only [Bool.and_eq_true, beq_iff_eq] at hlP
          have hltC : C.findIdx (fun l' => l'.block == p.1 && l'.slot == p.2) < C.length :=
            List.findIdx_lt_length.mpr ⟨l, hlC, by simp [hlP.1.1, hlP.1.2]⟩
          have hltT : C.findIdx (fun l' => l'.block == p.1 && l'.slot == p.2) < t :=
            lt_of_lt_of_le hltC hCclean.1
          have hget := List.findIdx_getElem (w := hltC)
          simp only [Bool.and_eq_true, beq_iff_eq] at hget
          -- Since `C` has distinct `(block, slot)`, `C[idx] = l`!
          have hgetEq : C[C.findIdx (fun l' => l'.block == p.1 && l'.slot == p.2)]'hltC = l := by
            obtain ⟨idx₂, h₂, rfl⟩ := List.getElem_of_mem hlC
            have hnodup := hCclean.2
            have hmap := List.nodup_iff_injective_getElem.mp hnodup
            have hlen1 : C.findIdx (fun l' => l'.block == p.1 && l'.slot == p.2) <
                (C.map fun l => (l.block, l.slot)).length := by simpa using hltC
            have hlen2 : idx₂ < (C.map fun l => (l.block, l.slot)).length := by simpa using h₂
            have hfeq : (⟨_, hlen1⟩ : Fin _) = ⟨idx₂, hlen2⟩ := hmap (by
              simp [hget.1, hget.2, hlP.1.1, hlP.1.2])
            have hveq : C.findIdx (fun l' => l'.block == p.1 && l'.slot == p.2) = idx₂ :=
              congrArg Fin.val hfeq
            simp [hveq]
          simp only [hltT, ↓reduceDIte, fl, encodeStepHint, hltC, hgetEq, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true']
          exact ⟨⟨hlP.1.1.symm ▸ hpJ, hlP.2⟩, hlP.1.1.symm ▸ hlP.1.2.symm ▸ hpv0⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true'] at hp₁ hp₂
          obtain ⟨l₁, hl₁C, hl₁P⟩ := List.any_eq_true.mp hp₁.1.2
          obtain ⟨l₂, hl₂C, hl₂P⟩ := List.any_eq_true.mp hp₂.1.2
          simp only [Bool.and_eq_true, beq_iff_eq] at hl₁P hl₂P
          have hlt₁ : C.findIdx (fun l' => l'.block == p₁.1 && l'.slot == p₁.2) < C.length :=
            List.findIdx_lt_length.mpr ⟨l₁, hl₁C, by simp [hl₁P.1.1, hl₁P.1.2]⟩
          have hlt₂ : C.findIdx (fun l' => l'.block == p₂.1 && l'.slot == p₂.2) < C.length :=
            List.findIdx_lt_length.mpr ⟨l₂, hl₂C, by simp [hl₂P.1.1, hl₂P.1.2]⟩
          have hT₁ := lt_of_lt_of_le hlt₁ hCclean.1
          have hT₂ := lt_of_lt_of_le hlt₂ hCclean.1
          simp only [hT₁, hT₂, ↓reduceDIte, Fin.mk.injEq] at heq
          have hg₁ := List.findIdx_getElem (w := hlt₁)
          have hg₂ := List.findIdx_getElem (w := hlt₂)
          simp only [Bool.and_eq_true, beq_iff_eq] at hg₁ hg₂
          have hCeq : C[C.findIdx (fun l' => l'.block == p₁.1 && l'.slot == p₁.2)]'hlt₁ =
              C[C.findIdx (fun l' => l'.block == p₂.1 && l'.slot == p₂.2)]'hlt₂ := by
            congr 1
          ext
          · rw [← hg₁.1, hCeq, hg₂.1]
          · rw [← hg₁.2, hCeq, hg₂.2]
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fl, encodeStepHint] at hidx
          split_ifs at hidx with hltC
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hidx
          set l := C[idx.1]'hltC
          refine ⟨(l.block, l.slot), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true']
            exact ⟨⟨hidx.1.1, List.any_eq_true.mpr ⟨l, List.getElem_mem hltC, by simp [hidx.1.2]⟩⟩,
              hidx.2⟩
          · have hltC' : C.findIdx (fun l' => l'.block == l.block && l'.slot == l.slot) <
                C.length :=
              List.findIdx_lt_length.mpr ⟨l, List.getElem_mem hltC, by simp⟩
            have hT' := lt_of_lt_of_le hltC' hCclean.1
            have hget := List.findIdx_getElem (w := hltC')
            simp only [Bool.and_eq_true, beq_iff_eq] at hget
            have hmap := List.nodup_iff_injective_getElem.mp hCclean.2
            have hlen1 : C.findIdx (fun l' => l'.block == l.block && l'.slot == l.slot) <
                (C.map fun l => (l.block, l.slot)).length := by simpa using hltC'
            have hlen2 : idx.1 < (C.map fun l => (l.block, l.slot)).length := by simpa using hltC
            have hfeq : (⟨_, hlen1⟩ : Fin _) = ⟨idx.1, hlen2⟩ := hmap (by
              simp [hget.1, hget.2, l])
            have hveq : C.findIdx (fun l' => l'.block == l.block && l'.slot == l.slot) = idx.1 :=
              congrArg Fin.val hfeq
            simp only [hT', ↓reduceDIte]
            exact Fin.ext hveq
      rw [vWeight_def, vWeight_def]
      rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun p : Fin m × Fin b => flipPred p = true)]
      conv_rhs =>
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : Fin m × Fin b => flipPred p = true)]
      have hOnF : ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin b => flipPred p = true),
          (if (applyTrace s v ((C, pairs) :: rest)).2 p.1 p.2 then P - 1 else 1) =
          (P - 1) ^ (Finset.univ.filter fun idx : Fin t => fl idx = true).card := by
        have hterm : ∀ p ∈ Finset.univ.filter (fun p : Fin m × Fin b => flipPred p = true),
            (if (applyTrace s v ((C, pairs) :: rest)).2 p.1 p.2 then P - 1 else 1) = P - 1 := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
            decide_eq_true_eq] at hp
          have hpJ : p.1 ∈ pairs.map Prod.fst := hp.1.1
          simp only [applyTrace_cons, applyStep_def, hpJ, decide_true, hp.1.2, Bool.true_and,
            ↓reduceIte]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcardEq]
      have hOnF_R : ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin b => flipPred p = true),
          (if vR p.1 p.2 then P - 1 else 1) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true'] at hp
        have hnotR : p.1 ∉ traceBlocks rest := fun h => hndAll.2.2 p.1 hp.1.1 p.1 h rfl
        rw [show vR p.1 p.2 = v p.1 p.2 from applyTrace_v_of_not_mem s v rest hnotR p.2, hp.2]
        rfl
      have hOffF : ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin b => ¬ flipPred p = true),
          (if (applyTrace s v ((C, pairs) :: rest)).2 p.1 p.2 then P - 1 else 1) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin b => ¬ flipPred p = true),
          (if vR p.1 p.2 then P - 1 else 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPred, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true', not_and] at hp
        simp only [applyTrace_cons, applyStep_def]
        by_cases hcond : decide (p.1 ∈ pairs.map Prod.fst) &&
            C.any (fun l => l.block == p.1 && l.slot == p.2 && l.pol)
        · have hcond' := hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          have hv1 : v p.1 p.2 = true := by
            cases h : v p.1 p.2
            · exact absurd h (hp hcond')
            · rfl
          have hnotR : p.1 ∉ traceBlocks rest := fun h => hndAll.2.2 p.1 hcond'.1 p.1 h rfl
          have hvR1 : vR p.1 p.2 = true := by
            rw [show vR p.1 p.2 = v p.1 p.2 from applyTrace_v_of_not_mem s v rest hnotR p.2, hv1]
          simp only [hcond, ↓reduceIte, hvR1]
        · simp only [vR, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
      rw [hOnF, hOnF_R, hOffF, one_mul]
    cases rest with
    | nil =>
      rw [blockWeight_def, hsStep, hvStep]
      simp only [applyTrace_nil, blockWeight_def, encodeTraceHints, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, htail]
      dsimp only [fl]
      ring
    | cons step2 tail =>
      have hih := ih htail.2.2
      rw [blockWeight_def, hsStep, hvStep]
      simp only [blockWeight_def, encodeTraceHints, List.map_cons, List.sum_cons] at hih ⊢
      have hpow : (Q - 1) ^ r = (Q - 1) ^ pairs.length * (Q - 1) ^ (r - pairs.length) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt htail.2.1)]
      rw [hpow, pow_add]
      dsimp only [fl]
      calc (Q - 1) ^ pairs.length * sWeight Q (applyTrace s v (step2 :: tail)).1 *
            ((P - 1) ^ (Finset.univ.filter fun idx : Fin t =>
                (encodeStepHint ht v (C, pairs)).2 idx = true).card *
              vWeight P (applyTrace s v (step2 :: tail)).2)
          = (Q - 1) ^ pairs.length *
              (P - 1) ^ (Finset.univ.filter fun idx : Fin t =>
                (encodeStepHint ht v (C, pairs)).2 idx = true).card *
              (sWeight Q (applyTrace s v (step2 :: tail)).1 *
                vWeight P (applyTrace s v (step2 :: tail)).2) := by ring
        _ = (Q - 1) ^ pairs.length *
              (P - 1) ^ (Finset.univ.filter fun idx : Fin t =>
                (encodeStepHint ht v (C, pairs)).2 idx = true).card *
              ((Q - 1) ^ (r - pairs.length) *
                (P - 1) ^ ((Finset.univ.filter fun j : Fin t =>
                    (encodeStepHint ht v step2).2 j = true).card +
                  ((tail.map (encodeStepHint ht v)).map fun st =>
                    (Finset.univ.filter fun j : Fin t => st.2 j = true).card).sum) *
                (sWeight Q s * vWeight P v)) := by rw [hih]
        _ = _ := by ring

/-! ### Hint-Sum Bound and the Main Block-Projection Switching Lemma -/

/-- Exact sum of `(P - 1) ^ (-#flips)` over all `HintCode t r` is bounded by `2 ^ (-r)` when
`P = t + 1` and `Q = 24 * t + 1`. -/
theorem sum_hintCode_weight_le {t r : ℕ} (ht : 1 ≤ t) :
    let P := t + 1
    let Q := 24 * t + 1
    (∑ h : HintCode t r,
      ((Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h))⁻¹) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  intro P Q
  have hQsub : (Q - 1 : ℝ) = (24 * t : ℝ) := by simp [Q]
  have hPsub : (P - 1 : ℝ) = (t : ℝ) := by simp [P]
  have htPos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hfactor : ∀ h : HintCode t r,
      ((Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h))⁻¹ =
      ((Q - 1 : ℝ) ^ r)⁻¹ *
        ∏ k : Fin r, ∏ j : Fin t, if h.2.2 k j then (P - 1 : ℝ)⁻¹ else 1 := by
    intro h
    rw [mul_inv]
    congr 1
    unfold hintCodeFlips
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin t => h.2.2 k j = true)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => h.2.2 k j = true),
        (if h.2.2 k j = true then (P - 1 : ℝ)⁻¹ else 1) =
        ((P - 1 : ℝ) ^ (Finset.univ.filter fun j : Fin t => h.2.2 k j = true).card)⁻¹ := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin t => h.2.2 k j = true),
          (if h.2.2 k j = true then (P - 1 : ℝ)⁻¹ else 1) = (P - 1 : ℝ)⁻¹ := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, inv_pow]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => ¬ h.2.2 k j = true),
        (if h.2.2 k j = true then (P - 1 : ℝ)⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
    rw [h1, h2, mul_one]
  have hsumCode :
      (∑ h : HintCode t r,
        ∏ k : Fin r, ∏ j : Fin t, if h.2.2 k j then (P - 1 : ℝ)⁻¹ else 1) =
      (((t * 2) ^ r : ℕ) : ℝ) *
        ((((2 : ℕ) ^ r : ℕ) : ℝ) *
          (∑ f : Fin r → Fin t → Bool,
            ∏ k : Fin r, ∏ j : Fin t, if f k j then (P - 1 : ℝ)⁻¹ else 1)) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin r → Fin t × Bool,
        (∑ bc : (Fin r → Bool) × (Fin r → Fin t → Bool),
          ∏ k : Fin r, ∏ j : Fin t, if (a, bc).2.2 k j then (P - 1 : ℝ)⁻¹ else 1) =
        (((2 : ℕ) ^ r : ℕ) : ℝ) *
          ∑ f : Fin r → Fin t → Bool,
            ∏ k : Fin r, ∏ j : Fin t, if f k j then (P - 1 : ℝ)⁻¹ else 1 := by
      intro a
      change (∑ bc : (Fin r → Bool) × (Fin r → Fin t → Bool),
        ∏ k : Fin r, ∏ j : Fin t, if bc.2 k j then (P - 1 : ℝ)⁻¹ else 1) = _
      rw [Fintype.sum_prod_type]
      change (∑ _b : Fin r → Bool, ∑ f : Fin r → Fin t → Bool,
        ∏ k : Fin r, ∏ j : Fin t, if f k j then (P - 1 : ℝ)⁻¹ else 1) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [hsumCode]
  have hflSum : (∑ f : Fin r → Fin t → Bool,
      ∏ k : Fin r, ∏ j : Fin t, if f k j = true then (P - 1 : ℝ)⁻¹ else 1) =
      ((1 + (P - 1 : ℝ)⁻¹) ^ t) ^ r := by
    rw [← Fintype.prod_sum
      (fun (_ : Fin r) (g : Fin t → Bool) => ∏ j : Fin t, if g j = true then (P - 1 : ℝ)⁻¹ else 1)]
    have hinner :
        (∑ g : Fin t → Bool, ∏ j : Fin t, if g j = true then (P - 1 : ℝ)⁻¹ else 1) =
        (1 + (P - 1 : ℝ)⁻¹) ^ t := by
      rw [← Fintype.prod_sum
        (fun (_ : Fin t) (x : Bool) => if x = true then (P - 1 : ℝ)⁻¹ else 1)]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, prod_const, card_univ,
        Fintype.card_fin]
      rw [add_comm]
    simp only [hinner, prod_const, card_univ, Fintype.card_fin]
  rw [hflSum, hPsub, hQsub]
  have hexp : (1 + (t : ℝ)⁻¹) ^ t ≤ 3 := by
    have h1 : 1 + (t : ℝ)⁻¹ ≤ Real.exp ((t : ℝ)⁻¹) := by
      simpa [add_comm] using Real.add_one_le_exp ((t : ℝ)⁻¹)
    have h2 : (1 + (t : ℝ)⁻¹) ^ t ≤ (Real.exp ((t : ℝ)⁻¹)) ^ t :=
      pow_le_pow_left₀ (by positivity) h1 t
    rw [← Real.exp_nat_mul, mul_inv_cancel₀ htPos.ne'] at h2
    exact h2.trans (by linarith [Real.exp_one_lt_d9])
  have hpow3 : ((1 + (t : ℝ)⁻¹) ^ t) ^ r ≤ (3 : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) hexp r
  have hlhs : ((24 * (t : ℝ)) ^ r)⁻¹ *
      (((t * 2) ^ r : ℕ) * (((2 : ℕ) ^ r : ℕ) * ((1 + (t : ℝ)⁻¹) ^ t) ^ r)) ≤
      ((24 * (t : ℝ)) ^ r)⁻¹ *
      (((t * 2) ^ r : ℕ) * (((2 : ℕ) ^ r : ℕ) * (3 : ℝ) ^ r)) := by
    gcongr
  refine hlhs.trans ?_
  push_cast
  have hsimp : ((24 * (t : ℝ)) ^ r)⁻¹ *
      (((t : ℝ) * 2) ^ r * ((2 : ℝ) ^ r * (3 : ℝ) ^ r)) = (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    have hne : (24 * (t : ℝ)) ^ r ≠ 0 := pow_ne_zero r (by positivity)
    have h24 : (24 * (t : ℝ)) ^ r =
        (2 : ℝ) ^ r * (((t : ℝ) * 2) ^ r * ((2 : ℝ) ^ r * (3 : ℝ) ^ r)) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    rw [h24, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  exact le_of_eq hsimp

/-- **Block-Projection Switching Lemma**: for any clean `t`-DNF `F` (`t ≥ 1`) on `Fin m × Fin b`,
setting `P = t + 1` and `Q = 24 * t + 1`, the weight of block restrictions `(s, v)` for which
`DecisionTree.complexity (F ∘ blockProj s v) ≥ r` (`r ≥ 1`) is at most
`(Q ^ m * P ^ (m * b)) / 2 ^ r`. -/
theorem blockSwitching_bound {m b t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (F : BlockDNF m b) (hF : F.IsClean t) :
    let P := t + 1
    let Q := 24 * t + 1
    (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
        r ≤ DecisionTree.complexity (fun y => F.eval (blockProj sv.1 sv.2 y))),
      (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
    ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) / (2 : ℝ) ^ r := by
  classical
  intro P Q
  set Bad := Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
    r ≤ DecisionTree.complexity (fun y => F.eval (blockProj sv.1 sv.2 y)))
  -- For each `sv ∈ Bad`, choose a valid trace of length `r`
  have hexTrace : ∀ sv ∈ Bad,
      ∃ trace : List (TraceStep m b), ValidTrace F sv.1 sv.2 (fun _ => none) r trace := by
    intro sv hsv
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hsv
    exact exists_validTrace_of_le_depth F sv.1 sv.2 (m + 1) (fun _ => none) r hr
      (hsv.trans (complexity_le_canonTreeAux_depth F sv.1 sv.2))
  let encPair : (sv : (Fin m → Bool) × (Fin m → Fin b → Bool)) →
      ((Fin m → Bool) × (Fin m → Fin b → Bool)) × HintCode t r := fun sv =>
    if hsv : sv ∈ Bad then
      let trace := (hexTrace sv hsv).choose
      let hvt := (hexTrace sv hsv).choose_spec
      let hlen : ((encodeTraceHints ht sv.2 trace).map fun st => st.1.length).sum = r :=
        (encodeTraceHints_lengths ht sv.2 trace).trans (validTrace_blocks_spec hvt).1
      (applyTrace sv.1 sv.2 trace,
        castHintCode hlen (packSteps ht (encodeTraceHints ht sv.2 trace)))
    else (sv, (fun _ => (⟨0, ht⟩, false), fun _ => false, fun _ _ => false))
  -- Decoder from `(sv', h)` recovers `sv` for every `sv ∈ Bad`
  have hdec : ∀ sv ∈ Bad,
      decodeSteps F (encPair sv).1.1 (encPair sv).1.2 (fun _ => none)
        (unpackHintCode (encPair sv).2) = sv := by
    intro sv hsv
    simp only [encPair, hsv, ↓reduceDIte]
    set trace := (hexTrace sv hsv).choose
    have hvt := (hexTrace sv hsv).choose_spec
    have hne : ∀ st ∈ encodeTraceHints ht sv.2 trace, st.1 ≠ [] := by
      intro st hst
      obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hst
      simp only [encodeStepHint, ne_eq, List.map_eq_nil_iff]
      -- every step in a valid trace has `pairs ≠ []`
      have hneAll : ∀ (σ : Fin m → Option Bool) (r' : ℕ) (tr : List (TraceStep m b)),
          ValidTrace F sv.1 sv.2 σ r' tr → ∀ st' ∈ tr, st'.2 ≠ [] := by
        intro σ r' tr htr
        induction tr generalizing σ r' with
        | nil => intro _ h; simp at h
        | cons s1 rs ihrs =>
          intro st' hst'
          rcases List.mem_cons.mp hst' with rfl | hmem
          · exact htr.2.1
          · cases rs with
            | nil => simp at hmem
            | cons s2 tl => exact ihrs _ _ htr.2.2.2.2.2.2 st' hmem
      exact hneAll _ _ _ hvt step hstep
    have hunp : unpackHintCode (castHintCode
        ((encodeTraceHints_lengths ht sv.2 trace).trans (validTrace_blocks_spec hvt).1)
        (packSteps ht (encodeTraceHints ht sv.2 trace))) = encodeTraceHints ht sv.2 trace := by
      have hcast : ∀ {r₁ r₂ : ℕ} (heq : r₁ = r₂) (c : HintCode t r₁),
          unpackHintCode (castHintCode heq c) = unpackHintCode c := by
        intro r₁ r₂ heq c; subst heq; rfl
      rw [hcast, unpackHintCode_packSteps ht _ hne]
    rw [hunp]
    exact decodeSteps_applyTrace ht hF hvt
  -- Weight relation for every `sv ∈ Bad`
  have hwt : ∀ sv ∈ Bad,
      (blockWeight Q P (encPair sv).1.1 (encPair sv).1.2 : ℝ) =
      (Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips (encPair sv).2) *
        (blockWeight Q P sv.1 sv.2 : ℝ) := by
    intro sv hsv
    simp only [encPair, hsv, ↓reduceDIte]
    set trace := (hexTrace sv hsv).choose
    have hvt := (hexTrace sv hsv).choose_spec
    have hne : ∀ st ∈ encodeTraceHints ht sv.2 trace, st.1 ≠ [] := by
      intro st hst
      obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hst
      simp only [encodeStepHint, ne_eq, List.map_eq_nil_iff]
      have hneAll : ∀ (σ : Fin m → Option Bool) (r' : ℕ) (tr : List (TraceStep m b)),
          ValidTrace F sv.1 sv.2 σ r' tr → ∀ st' ∈ tr, st'.2 ≠ [] := by
        intro σ r' tr htr
        induction tr generalizing σ r' with
        | nil => intro _ h; simp at h
        | cons s1 rs ihrs =>
          intro st' hst'
          rcases List.mem_cons.mp hst' with rfl | hmem
          · exact htr.2.1
          · cases rs with
            | nil => simp at hmem
            | cons s2 tl => exact ihrs _ _ htr.2.2.2.2.2.2 st' hmem
      exact hneAll _ _ _ hvt step hstep
    have hfl : hintCodeFlips (castHintCode
        ((encodeTraceHints_lengths ht sv.2 trace).trans (validTrace_blocks_spec hvt).1)
        (packSteps ht (encodeTraceHints ht sv.2 trace))) =
        ((encodeTraceHints ht sv.2 trace).map fun st =>
          (Finset.univ.filter fun j : Fin t => st.2 j = true).card).sum := by
      rw [hintCodeFlips_cast, hintCodeFlips_packSteps ht _ hne]
    rw [hfl]
    have hnat := blockWeight_applyTrace (Q := Q) (P := P) ht hF hvt
    have hQ1 : 1 ≤ Q := by omega
    have hP1 : 1 ≤ P := by omega
    exact_mod_cast hnat
  -- Group `Bad` by `h := (encPair sv).2`
  have hfiber : ∀ h : HintCode t r,
      ∑ sv ∈ Bad.filter (fun sv => (encPair sv).2 = h), (blockWeight Q P sv.1 sv.2 : ℝ) ≤
      ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) *
        ((Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h))⁻¹ := by
    intro h
    have hdenPos : (0 : ℝ) < (Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h) := by
      have hQpos : (0 : ℝ) < Q - 1 := by
        have : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
        linarith
      have hPpos : (0 : ℝ) < P - 1 := by
        have : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
        linarith
      positivity
    rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀' hdenPos, Finset.mul_sum]
    have hrewrite : ∀ sv ∈ Bad.filter (fun sv => (encPair sv).2 = h),
        (Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h) * (blockWeight Q P sv.1 sv.2 : ℝ) =
        (blockWeight Q P (encPair sv).1.1 (encPair sv).1.2 : ℝ) := by
      intro sv hsv
      simp only [Finset.mem_filter] at hsv
      rw [← hsv.2, ← hwt sv hsv.1]
    rw [Finset.sum_congr rfl hrewrite]
    have hinj : Set.InjOn (fun sv => (encPair sv).1)
        (Bad.filter (fun sv => (encPair sv).2 = h)) := by
      intro sv₁ hsv₁ sv₂ hsv₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hsv₁ hsv₂
      have h1 := hdec sv₁ hsv₁.1
      have h2 := hdec sv₂ hsv₂.1
      rw [hsv₁.2] at h1
      rw [hsv₂.2] at h2
      rw [← h1, ← h2, heq]
    have hle : ∑ sv ∈ Bad.filter (fun sv => (encPair sv).2 = h),
        (blockWeight Q P (encPair sv).1.1 (encPair sv).1.2 : ℝ) ≤
        ∑ sv' : (Fin m → Bool) × (Fin m → Fin b → Bool),
          (blockWeight Q P sv'.1 sv'.2 : ℝ) := by
      rw [← Finset.sum_image (f := fun sv' => (blockWeight Q P sv'.1 sv'.2 : ℝ)) hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    refine hle.trans (le_of_eq ?_)
    exact_mod_cast sum_blockWeight (Q := Q) (P := P) (m := m) (b := b) (by omega) (by omega)
  have hpart : ∑ sv ∈ Bad, (blockWeight Q P sv.1 sv.2 : ℝ) =
      ∑ h : HintCode t r, ∑ sv ∈ Bad.filter (fun sv => (encPair sv).2 = h),
        (blockWeight Q P sv.1 sv.2 : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun sv => (encPair sv).2)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ h : HintCode t r, ∑ sv ∈ Bad.filter (fun sv => (encPair sv).2 = h),
        (blockWeight Q P sv.1 sv.2 : ℝ)
      ≤ ∑ h : HintCode t r, ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) *
          ((Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h))⁻¹ :=
        Finset.sum_le_sum fun h _ => hfiber h
    _ = ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) *
          ∑ h : HintCode t r, ((Q - 1 : ℝ) ^ r * (P - 1 : ℝ) ^ (hintCodeFlips h))⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
        gcongr
        exact sum_hintCode_weight_le ht
    _ = ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) / (2 : ℝ) ^ r := by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Dual switching bound: works identically for `blockProjNeg`, and for both `F` and `!F`! -/
theorem blockSwitching_bound_general {m b t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (useNegProj negOut : Bool) (F : BlockDNF m b) (hF : F.IsClean t) :
    let P := t + 1
    let Q := 24 * t + 1
    let proj := if useNegProj then blockProjNeg else blockProj
    (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
        r ≤ DecisionTree.complexity (fun y =>
          let val := F.eval (proj sv.1 sv.2 y)
          if negOut then !val else val)),
      (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
    ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) / (2 : ℝ) ^ r := by
  intro P Q proj
  cases useNegProj
  · cases negOut
    · exact blockSwitching_bound ht hr F hF
    · simpa only [proj, Bool.false_eq_true, ↓reduceIte, dt_complexity_not_eq] using
        blockSwitching_bound ht hr F hF
  · have hproj : ∀ (s : Fin m → Bool) (v : Fin m → Fin b → Bool),
        DecisionTree.complexity (fun y => F.eval (blockProjNeg s v y)) =
        DecisionTree.complexity (fun y => F.flipPol.eval (blockProj s v y)) := by
      intro s v
      have heq : (fun y => F.eval (blockProjNeg s v y)) =
          (fun y => F.flipPol.eval (blockProj s v (fun i => !y i))) := by
        funext y
        rw [← F.eval_flipPol (blockProjNeg s v y)]
        congr 1
        funext p
        simp [blockProjNeg_def]
      rw [heq, dt_complexity_comp_not_eq (fun y => F.flipPol.eval (blockProj s v y))]
    cases negOut
    · simpa only [proj, ↓reduceIte, Bool.false_eq_true, hproj] using
        blockSwitching_bound ht hr F.flipPol (BlockDNF.isClean_flipPol hF)
    · simpa only [proj, ↓reduceIte, dt_complexity_not_eq, hproj] using
        blockSwitching_bound ht hr F.flipPol (BlockDNF.isClean_flipPol hF)

/-! ### Sipser Survival Weight Bounds (Bad Event 1 & Bad Event 2) -/

private theorem allTrueBlock_one_nat {Q P m b : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) (i₀ : Fin m) :
    ∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
        ∀ j : Fin b, sv.2 i₀ j = true), blockWeight Q P sv.1 sv.2 =
      Q ^ m * ((P - 1) ^ b * P ^ ((m - 1) * b)) := by
  have hprod : Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
        ∀ j : Fin b, sv.2 i₀ j = true) =
      Finset.univ ×ˢ (Finset.univ.filter fun v : Fin m → Fin b → Bool =>
        ∀ j : Fin b, v i₀ j = true) := by
    ext ⟨s, v⟩; simp
  rw [hprod, Finset.sum_product]
  simp only [blockWeight_def, ← Finset.mul_sum, ← Finset.sum_mul, sum_sWeight hQ]
  congr 1
  let S : Finset (Fin m) := Finset.univ.erase i₀
  have hcardS : S.card = m - 1 := by simp [S]
  have hrew : ∀ v : Fin m → Fin b → Bool,
      (∀ j, v i₀ j = true) →
      vWeight P v = (P - 1) ^ b * ∏ i ∈ S, ∏ j : Fin b, if v i j then P - 1 else 1 := by
    intro v hv
    rw [vWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    simp [hv]
  rw [Finset.sum_congr rfl fun v hv => hrew v (Finset.mem_filter.mp hv).2, ← Finset.mul_sum]
  congr 1
  have hbi :
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → Fin b → Bool => ∀ j, v i₀ j = true),
        ∏ i ∈ S, ∏ j : Fin b, (if v i j then P - 1 else 1) =
      ∑ f : S → Fin b → Bool, ∏ i : S, ∏ j : Fin b, (if f i j then P - 1 else 1) := by
    refine Finset.sum_bij (fun v _ => fun i : S => v i.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      funext i j
      by_cases hi : i = i₀
      · subst hi; rw [hv₁ j, hv₂ j]
      · exact congrFun (congrFun h ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩) j
    · intro f _
      refine ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else fun _ => true, ?_, ?_⟩
      · simp [S]
      · funext ⟨i, hi⟩ j; simp [hi]
    · intro v _
      rw [← Finset.prod_coe_sort S]
  rw [hbi, ← Fintype.prod_sum
    (fun (_ : S) (w : Fin b → Bool) => ∏ j : Fin b, if w j = true then P - 1 else 1)]
  have hinner :
      ∑ w : Fin b → Bool, (∏ j : Fin b, if w j = true then P - 1 else 1) = P ^ b := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (x : Bool) => if x = true then P - 1 else 1)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, prod_const, card_univ,
      Fintype.card_fin]
    congr 1; omega
  simp only [hinner, prod_const, card_univ, Fintype.card_coe, hcardS, ← pow_mul, Nat.mul_comm]

/-- **Bad Event 1**: the weight of `(s, v)` for which some block `i` has `∀ j, v i j = true`
is at most `m * exp (-b / P) * total`. -/
theorem allTrueBlock_weight_bound {Q P m b : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
        ∃ i : Fin m, ∀ j : Fin b, sv.2 i j = true),
      (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
    (m : ℝ) * Real.exp (-(b : ℝ) / (P : ℝ)) * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hone : ∀ i₀ : Fin m,
      (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
          ∀ j : Fin b, sv.2 i₀ j = true),
        (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
      Real.exp (-(b : ℝ) / (P : ℝ)) * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) := by
    intro i₀
    have hreal : (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
          ∀ j : Fin b, sv.2 i₀ j = true),
        (blockWeight Q P sv.1 sv.2 : ℝ)) =
        (Q : ℝ) ^ m * (((P - 1 : ℕ) : ℝ) ^ b * (P : ℝ) ^ ((m - 1) * b)) := by
      exact_mod_cast allTrueBlock_one_nat hQ hP i₀
    rw [hreal]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun hm => Fin.elim0 (hm ▸ i₀))
    have hmb : m * b = b + (m - 1) * b := by
      calc m * b = (1 + (m - 1)) * b := by congr 1; omega
        _ = b + (m - 1) * b := by ring
    have hsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) * (1 - (P : ℝ)⁻¹) := by
      rw [Nat.cast_sub hP, Nat.cast_one, mul_sub, mul_one, mul_inv_cancel₀ hPpos.ne']
    have hexp : (1 - (P : ℝ)⁻¹) ^ b ≤ Real.exp (-(b : ℝ) / (P : ℝ)) := by
      have h1 : 1 - (P : ℝ)⁻¹ ≤ Real.exp (-(P : ℝ)⁻¹) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(P : ℝ)⁻¹)
      have hnonneg : (0 : ℝ) ≤ 1 - (P : ℝ)⁻¹ := by
        have : (P : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hP)
        linarith
      have h2 := pow_le_pow_left₀ hnonneg h1 b
      rw [← Real.exp_nat_mul] at h2
      simpa [div_eq_mul_inv, mul_neg] using h2
    calc (Q : ℝ) ^ m * (((P - 1 : ℕ) : ℝ) ^ b * (P : ℝ) ^ ((m - 1) * b))
        = (1 - (P : ℝ)⁻¹) ^ b * ((Q : ℝ) ^ m * ((P : ℝ) ^ b * (P : ℝ) ^ ((m - 1) * b))) := by
          rw [hsub, mul_pow]; ring
      _ = (1 - (P : ℝ)⁻¹) ^ b * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) := by
          rw [hmb, pow_add]; push_cast; ring
      _ ≤ Real.exp (-(b : ℝ) / (P : ℝ)) * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) := by
          gcongr
  calc (∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
          ∃ i : Fin m, ∀ j : Fin b, sv.2 i j = true),
        (blockWeight Q P sv.1 sv.2 : ℝ))
      = ∑ sv : (Fin m → Bool) × (Fin m → Fin b → Bool),
          if (∃ i : Fin m, ∀ j : Fin b, sv.2 i j = true) then
            (blockWeight Q P sv.1 sv.2 : ℝ)
          else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ sv : (Fin m → Bool) × (Fin m → Fin b → Bool),
          ∑ i₀ : Fin m,
            if (∀ j : Fin b, sv.2 i₀ j = true) then (blockWeight Q P sv.1 sv.2 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun sv _ => ?_
        split_ifs with h
        · obtain ⟨i₀, hi₀⟩ := h
          have hle := Finset.single_le_sum
            (f := fun i : Fin m =>
              if (∀ j : Fin b, sv.2 i j = true) then (blockWeight Q P sv.1 sv.2 : ℝ) else 0)
            (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
          simpa [hi₀] using hle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ i₀ : Fin m, ∑ sv ∈ Finset.univ.filter (fun sv : (Fin m → Bool) × (Fin m → Fin b → Bool) =>
          ∀ j : Fin b, sv.2 i₀ j = true),
        (blockWeight Q P sv.1 sv.2 : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₀ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _i₀ : Fin m, Real.exp (-(b : ℝ) / (P : ℝ)) * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i₀ _ => hone i₀
    _ = (m : ℝ) * Real.exp (-(b : ℝ) / (P : ℝ)) * ((Q ^ m * P ^ (m * b) : ℕ) : ℝ) := by
        simp [mul_assoc]

/-- One-sided Chernoff bound via `2 ^ (-X)` for a single group of `W` independent `Bernoulli(1/Q)`
variables: the `sWeight`-weighted fraction with `#{c | s c = true} ≤ W / (2 * Q)` is at most
`exp (-W / (8 * Q))`. -/
theorem chernoff_sWeight_group {Q W : ℕ} (hQ : 1 ≤ Q) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin W → Bool =>
        (Finset.univ.filter fun c : Fin W => s c = true).card ≤ W / (2 * Q)),
      (sWeight Q s : ℝ)) ≤
    Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * (Q : ℝ) ^ W := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  let X : (Fin W → Bool) → ℕ := fun s => (Finset.univ.filter fun c : Fin W => s c = true).card
  -- Compute `∑ s, sWeight Q s * (1/2) ^ (X s) = (Q - 1/2) ^ W`
  have hmgf : ∑ s : Fin W → Bool, (sWeight Q s : ℝ) * ((1 / 2 : ℝ) ^ (X s)) =
      ((Q : ℝ) - 1 / 2) ^ W := by
    have hterm : ∀ s : Fin W → Bool,
        (sWeight Q s : ℝ) * ((1 / 2 : ℝ) ^ (X s)) =
        ∏ c : Fin W, if s c then (1 / 2 : ℝ) else ((Q - 1 : ℕ) : ℝ) := by
      intro s
      unfold sWeight X
      rw [Nat.cast_prod]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin W => s c = true)]
      conv_rhs =>
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin W => s c = true)]
      have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin W => s c = true),
          ((if s c = true then 1 else Q - 1 : ℕ) : ℝ) = 1 :=
        Finset.prod_eq_one fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc]
      have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin W => s c = true),
          (if s c = true then (1 / 2 : ℝ) else ((Q - 1 : ℕ) : ℝ)) =
          (1 / 2 : ℝ) ^ (Finset.univ.filter fun c : Fin W => s c = true).card := by
        have hcongr : ∀ c ∈ Finset.univ.filter (fun c : Fin W => s c = true),
            (if s c = true then (1 / 2 : ℝ) else ((Q - 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) := fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      have h3 : ∏ c ∈ Finset.univ.filter (fun c : Fin W => ¬ s c = true),
          ((if s c = true then 1 else Q - 1 : ℕ) : ℝ) =
          ∏ c ∈ Finset.univ.filter (fun c : Fin W => ¬ s c = true),
          (if s c = true then (1 / 2 : ℝ) else ((Q - 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc]
      rw [h1, one_mul, h2, h3, mul_comm]
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun (_ : Fin W) (x : Bool) => if x = true then (1 / 2 : ℝ) else ((Q - 1 : ℕ) : ℝ))]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, prod_const, card_univ,
      Fintype.card_fin]
    congr 1
    rw [Nat.cast_sub hQ, Nat.cast_one]
    ring
  -- Markov's inequality on `(1/2) ^ X`
  let K : ℝ := (W : ℝ) / (2 * (Q : ℝ))
  have hmarkov' : (2 : ℝ) ^ (-K) *
      ∑ s ∈ Finset.univ.filter (fun s : Fin W → Bool => X s ≤ W / (2 * Q)), (sWeight Q s : ℝ) ≤
      ((Q : ℝ) - 1 / 2) ^ W := by
    rw [Finset.mul_sum, ← hmgf]
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin W → Bool => X s ≤ W / (2 * Q)),
          (2 : ℝ) ^ (-K) * (sWeight Q s : ℝ)
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin W → Bool => X s ≤ W / (2 * Q)),
          (sWeight Q s : ℝ) * (1 / 2 : ℝ) ^ (X s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hXK : (X s : ℝ) ≤ K := by
            have h1 : ((X s : ℕ) : ℝ) ≤ ((W / (2 * Q) : ℕ) : ℝ) := by exact_mod_cast hs
            have h2 : ((W / (2 * Q) : ℕ) : ℝ) ≤ (W : ℝ) / ((2 * Q : ℕ) : ℝ) := Nat.cast_div_le
            exact h1.trans (by push_cast at h2; exact h2)
          have hpow : (2 : ℝ) ^ (-K) ≤ (1 / 2 : ℝ) ^ (X s) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ ≤ ∑ s : Fin W → Bool, (sWeight Q s : ℝ) * (1 / 2 : ℝ) ^ (X s) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hdiv : ∑ s ∈ Finset.univ.filter (fun s : Fin W → Bool => X s ≤ W / (2 * Q)),
      (sWeight Q s : ℝ) ≤ (2 : ℝ) ^ K * ((Q : ℝ) - 1 / 2) ^ W := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov'
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) K).le
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero,
      one_mul] at hmul
    exact hmul
  refine hdiv.trans ?_
  have hsub : (Q : ℝ) - 1 / 2 = (Q : ℝ) * (1 - (2 * (Q : ℝ))⁻¹) := by
    rw [mul_sub, mul_one, mul_inv, ← mul_assoc, mul_comm (Q : ℝ), mul_assoc,
      mul_inv_cancel₀ hQpos.ne', mul_one, one_div]
  have h1 : (1 - (2 * (Q : ℝ))⁻¹) ^ W ≤ Real.exp (-K) := by
    have ha : 1 - (2 * (Q : ℝ))⁻¹ ≤ Real.exp (-(2 * (Q : ℝ))⁻¹) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(2 * (Q : ℝ))⁻¹)
    have hnn : (0 : ℝ) ≤ 1 - (2 * (Q : ℝ))⁻¹ := by
      have : (2 * (Q : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [show (1 : ℝ) ≤ Q by exact_mod_cast hQ])
      linarith
    have hb := pow_le_pow_left₀ hnn ha W
    rw [← Real.exp_nat_mul] at hb
    simpa [K, div_eq_mul_inv, mul_neg] using hb
  have h2 : (2 : ℝ) ^ K = Real.exp (Real.log 2 * K) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have h3 : Real.log 2 * K + (-K) ≤ -(W : ℝ) / (8 * (Q : ℝ)) := by
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hKnn : 0 ≤ K := by positivity
    have h4 : (Real.log 2 - 1) * K ≤ (-1 / 4 : ℝ) * K :=
      mul_le_mul_of_nonneg_right (by linarith) hKnn
    have h5 : (-1 / 4 : ℝ) * K = -(W : ℝ) / (8 * (Q : ℝ)) := by
      simp only [K]; ring
    linarith
  calc (2 : ℝ) ^ K * ((Q : ℝ) - 1 / 2) ^ W
      = ((2 : ℝ) ^ K * (1 - (2 * (Q : ℝ))⁻¹) ^ W) * (Q : ℝ) ^ W := by
        rw [hsub, mul_pow]; ring
    _ ≤ (Real.exp (Real.log 2 * K) * Real.exp (-K)) * (Q : ℝ) ^ W := by
        rw [← h2]; gcongr
    _ = Real.exp (Real.log 2 * K + (-K)) * (Q : ℝ) ^ W := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * (Q : ℝ) ^ W := by
        gcongr

private theorem fewAliveBlocks_one_group {Q P p W b : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) (g₀ : Fin p) :
    (∑ sv ∈ Finset.univ.filter (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
        (Finset.univ.filter fun c : Fin W =>
          sv.1 (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)),
      (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
    Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * ((Q ^ (p * W) * P ^ ((p * W) * b) : ℕ) : ℝ) := by
  have hprod : Finset.univ.filter (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
        (Finset.univ.filter fun c : Fin W =>
          sv.1 (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)) =
      (Finset.univ.filter fun s : Fin (p * W) → Bool =>
        (Finset.univ.filter fun c : Fin W =>
          s (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)) ×ˢ Finset.univ := by
    ext ⟨s, v⟩; simp
  rw [hprod, Finset.sum_product]
  simp only [blockWeight_def, Nat.cast_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hvsum : ∑ v : Fin (p * W) → Fin b → Bool, (vWeight P v : ℝ) =
      (P : ℝ) ^ ((p * W) * b) := by
    exact_mod_cast sum_vWeight (P := P) (m := p * W) (b := b) hP
  rw [hvsum]
  let e : (Fin (p * W) → Bool) ≃ (Fin p → Fin W → Bool) :=
    { toFun := fun s g c => s (finProdFinEquiv (g, c))
      invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun s => by
        funext idx
        change s (finProdFinEquiv (finProdFinEquiv.symm idx)) = s idx
        rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun f => by
        funext g c
        change f (finProdFinEquiv.symm (finProdFinEquiv (g, c))).1
          (finProdFinEquiv.symm (finProdFinEquiv (g, c))).2 = f g c
        rw [finProdFinEquiv.symm_apply_apply] }
  have hsWeight_eq : ∀ s : Fin (p * W) → Bool,
      (sWeight Q s : ℝ) = ∏ g : Fin p, (sWeight Q (e s g) : ℝ) := by
    intro s
    rw [sWeight_def]
    simp only [sWeight_def]
    rw [Nat.cast_prod]
    have h1 : ∏ i : Fin (p * W), ((if s i = true then 1 else Q - 1 : ℕ) : ℝ) =
        ∏ gc : Fin p × Fin W, ((if s (finProdFinEquiv gc) = true then 1 else Q - 1 : ℕ) : ℝ) :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    rw [h1, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [Nat.cast_prod]; rfl
  let S : Finset (Fin p) := Finset.univ.erase g₀
  have hcardS : S.card = p - 1 := by simp [S]
  have hsumS : ∑ s ∈ Finset.univ.filter (fun s : Fin (p * W) → Bool =>
        (Finset.univ.filter fun c : Fin W =>
          s (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)), (sWeight Q s : ℝ) =
      (∑ w ∈ Finset.univ.filter (fun w : Fin W → Bool =>
          (Finset.univ.filter fun c : Fin W => w c = true).card ≤ W / (2 * Q)),
        (sWeight Q w : ℝ)) *
      ((Q : ℝ) ^ W) ^ (p - 1) := by
    have hbij :
        ∑ s ∈ Finset.univ.filter (fun s : Fin (p * W) → Bool =>
          (Finset.univ.filter fun c : Fin W =>
            s (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)), (sWeight Q s : ℝ) =
        ∑ p' ∈ (Finset.univ.filter (fun w : Fin W → Bool =>
            (Finset.univ.filter fun c : Fin W => w c = true).card ≤ W / (2 * Q))) ×ˢ
            (Finset.univ : Finset (S → Fin W → Bool)),
          (sWeight Q p'.1 : ℝ) * ∏ g : S, (sWeight Q (p'.2 g) : ℝ) := by
      refine Finset.sum_bij (fun s _ => (e s g₀, fun g : S => e s g.1)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
          at hs ⊢
        exact hs
      · intro s₁ _ s₂ _ h
        have h1 : e s₁ g₀ = e s₂ g₀ := congrArg Prod.fst h
        have h2 : (fun g : S => e s₁ g.1) = (fun g : S => e s₂ g.1) := congrArg Prod.snd h
        apply e.injective
        funext g c
        by_cases hg : g = g₀
        · subst hg; exact congrFun h1 c
        · exact congrFun (congrFun h2 ⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩⟩) c
      · intro p' hp'
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          at hp'
        let f : Fin p → Fin W → Bool := fun g => if h : g ∈ S then p'.2 ⟨g, h⟩ else p'.1
        refine ⟨e.symm f, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : ∀ c : Fin W, (e.symm f) (finProdFinEquiv (g₀, c)) = p'.1 c := by
            intro c
            change f (finProdFinEquiv.symm (finProdFinEquiv (g₀, c))).1
              (finProdFinEquiv.symm (finProdFinEquiv (g₀, c))).2 = p'.1 c
            rw [finProdFinEquiv.symm_apply_apply]
            simp [f, S]
          simpa only [heq] using hp'
        · ext
          · simp only [Equiv.apply_symm_apply, f, S, Finset.mem_erase, ne_eq, not_true_eq_false,
              false_and, ↓reduceDIte]
          · simp only [Equiv.apply_symm_apply, f, Finset.coe_mem, ↓reduceDIte]
      · intro s _
        rw [hsWeight_eq s, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g₀)]
        congr 1
        rw [← Finset.prod_coe_sort S]
    rw [hbij, Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : S) (w : Fin W → Bool) => (sWeight Q w : ℝ))]
    have hinner : ∑ w : Fin W → Bool, (sWeight Q w : ℝ) = (Q : ℝ) ^ W := by
      exact_mod_cast sum_sWeight (Q := Q) (m := W) hQ
    simp only [hinner, prod_const, card_univ, Fintype.card_coe, hcardS]
  rw [hsumS]
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (fun hp => Fin.elim0 (hp ▸ g₀))
  have hpowQ : (Q : ℝ) ^ W * ((Q : ℝ) ^ W) ^ (p - 1) = (Q : ℝ) ^ (p * W) := by
    rw [← pow_succ', Nat.sub_add_cancel hp1, ← pow_mul, Nat.mul_comm]
  calc (∑ w ∈ Finset.univ.filter (fun w : Fin W → Bool =>
          (Finset.univ.filter fun c : Fin W => w c = true).card ≤ W / (2 * Q)),
        (sWeight Q w : ℝ)) * ((Q : ℝ) ^ W) ^ (p - 1) * (P : ℝ) ^ (p * W * b)
      ≤ (Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * (Q : ℝ) ^ W) *
          ((Q : ℝ) ^ W) ^ (p - 1) * (P : ℝ) ^ (p * W * b) := by
        gcongr; exact chernoff_sWeight_group hQ
    _ = Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) *
          ((Q : ℝ) ^ W * ((Q : ℝ) ^ W) ^ (p - 1)) * (P : ℝ) ^ (p * W * b) := by ring
    _ = Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) *
          (((Q ^ (p * W) : ℕ) : ℝ) * ((P ^ (p * W * b) : ℕ) : ℝ)) := by
        rw [hpowQ, Nat.cast_pow, Nat.cast_pow]; ring

/-- **Bad Event 2**: for `m = p * W` indexed via `Equiv.finProdFinEquiv`, the weight of `(s, v)`
for which some parent `g : Fin p` has at most `W / (2 * Q)` alive children is at most
`p * exp (-W / (8 * Q)) * total`. -/
theorem fewAliveBlocks_weight_bound {Q P p W b : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    (∑ sv ∈ Finset.univ.filter (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
        ∃ g : Fin p, (Finset.univ.filter fun c : Fin W =>
          sv.1 (finProdFinEquiv (g, c)) = true).card ≤ W / (2 * Q)),
      (blockWeight Q P sv.1 sv.2 : ℝ)) ≤
    (p : ℝ) * Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) *
      ((Q ^ (p * W) * P ^ ((p * W) * b) : ℕ) : ℝ) := by
  calc (∑ sv ∈ Finset.univ.filter (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
          ∃ g : Fin p, (Finset.univ.filter fun c : Fin W =>
            sv.1 (finProdFinEquiv (g, c)) = true).card ≤ W / (2 * Q)),
        (blockWeight Q P sv.1 sv.2 : ℝ))
      = ∑ sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool),
          if (∃ g : Fin p, (Finset.univ.filter fun c : Fin W =>
              sv.1 (finProdFinEquiv (g, c)) = true).card ≤ W / (2 * Q))
          then (blockWeight Q P sv.1 sv.2 : ℝ) else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool),
          ∑ g₀ : Fin p,
            if ((Finset.univ.filter fun c : Fin W =>
                sv.1 (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q))
            then (blockWeight Q P sv.1 sv.2 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun sv _ => ?_
        split_ifs with h
        · obtain ⟨g₀, hg₀⟩ := h
          have hle := Finset.single_le_sum
            (f := fun g : Fin p =>
              if ((Finset.univ.filter fun c : Fin W =>
                  sv.1 (finProdFinEquiv (g, c)) = true).card ≤ W / (2 * Q))
              then (blockWeight Q P sv.1 sv.2 : ℝ) else 0)
            (fun g _ => by split_ifs <;> positivity) (Finset.mem_univ g₀)
          simpa [hg₀] using hle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ g₀ : Fin p, ∑ sv ∈ Finset.univ.filter
          (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
            (Finset.univ.filter fun c : Fin W =>
              sv.1 (finProdFinEquiv (g₀, c)) = true).card ≤ W / (2 * Q)),
        (blockWeight Q P sv.1 sv.2 : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g₀ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _g₀ : Fin p, Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) *
          ((Q ^ (p * W) * P ^ ((p * W) * b) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun g₀ _ => ?_
        exact fewAliveBlocks_one_group (Q := Q) (P := P) (p := p) (W := W) (b := b) hQ hP g₀
    _ = (p : ℝ) * Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) *
          ((Q ^ (p * W) * P ^ (p * W * b) : ℕ) : ℝ) := by
        simp [mul_assoc]

end CslibFrontier.Circuits.Boolean.Hastad
