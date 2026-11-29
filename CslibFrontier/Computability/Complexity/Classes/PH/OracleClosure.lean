module

public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# Relativized Polynomial Hierarchy: Closure Properties and Collapse

This module develops the basic structural theory of the relativized polynomial hierarchy
`SigmaPWithOracle` / `PiPWithOracle`:

* `PiPWithOracle`: universal level `Π_k^O` relative to an oracle `O`.
* `InfinitePH`: predicate asserting `∀ k, Σ_k^B ≠ Σ_{k+1}^B` on `encBits`.
* Complement duality, level monotonicity, Boolean closure (`∩`, `∪`), polynomial-time many-one
  reduction closure, oracle substitution, quantifier projection and merging.
* `SigmaPWithOracle_subset_of_eq_succ`: if `Σ_k^B = Σ_{k+1}^B` on `encBits`, then
  `Σ_m^B ⊆ Σ_k^B` for every `m` and every instance encoding `enc`.
* `exists_pos_uniform_of_mem_SigmaPWithOracle`: every `Σ_k^O` language admits a verifier with a
  single positive polynomial length bound shared across all `k` certificate blocks.
-/

public section

namespace CslibFrontier.Complexity.PH

open Cslib Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}

/-- The universal level `k` relative to `O`. Its oracle verifier checks `k` alternating blocks of
polynomially long certificates, starting with a universal block. -/
@[expose] def PiPWithOracle (O : Set (List Bool)) (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool), ps.length = k ∧
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) encBool ∧
      IsAlternatingVerifier enc false ps V L}

/-- The polynomial hierarchy relative to `B` is infinite (`Σ_k^B ≠ Σ_{k+1}^B` for every `k`). -/
@[expose] def InfinitePH (B : Set (List Bool)) : Prop :=
  ∀ k : ℕ, SigmaPWithOracle B k encBits ≠ SigmaPWithOracle B (k + 1) encBits

/-- Any plain polynomial-time function is polynomial-time relative to any oracle `O`. -/
theorem ComputableInPolyTime.withOracle {f : α → β} {O : Set (List Bool)}
    (hf : ComputableInPolyTime f enc encB) :
    ComputableInPolyTimeWithOracle O f enc encB :=
  ⟨fun a => pure (f a), hf.isOraclePPTOn, fun _ => rfl⟩

theorem SigmaPWithOracle_zero (O : Set (List Bool)) (enc : α ↪ List Bool) :
    SigmaPWithOracle O 0 enc = PWithOracle O enc := by
  ext L
  constructor
  · rintro ⟨ps, V, hlen, hV, hL⟩
    cases ps with
    | nil =>
      exact ⟨fun a => V (a, []), hV.preprocess (.prod .id' (.const [])),
        fun a => by simpa using hL a⟩
    | cons _ _ => cases hlen
  · rintro ⟨f, hf, hL⟩
    exact ⟨[], fun x => f x.1, rfl, hf.preprocess (.fst enc encBits),
      fun a => by simpa using hL a⟩

theorem PiPWithOracle_zero (O : Set (List Bool)) (enc : α ↪ List Bool) :
    PiPWithOracle O 0 enc = PWithOracle O enc := by
  ext L
  constructor
  · rintro ⟨ps, V, hlen, hV, hL⟩
    cases ps with
    | nil =>
      exact ⟨fun a => V (a, []), hV.preprocess (.prod .id' (.const [])),
        fun a => by simpa using hL a⟩
    | cons _ _ => cases hlen
  · rintro ⟨f, hf, hL⟩
    exact ⟨[], fun x => f x.1, rfl, hf.preprocess (.fst enc encBits),
      fun a => by simpa using hL a⟩

theorem SigmaPWithOracle_one (O : Set (List Bool)) (enc : α ↪ List Bool) :
    SigmaPWithOracle O 1 enc = NPWithOracle O enc := by
  ext L
  constructor
  · rintro ⟨ps, V, hlen, hV, hL⟩
    rcases ps with _ | ⟨p, _ | ⟨_, _⟩⟩
    · cases hlen
    · exact ⟨p, V, hV, fun a => by simpa [IsAlternatingVerifier, Alternation] using hL a⟩
    · cases hlen
  · rintro ⟨p, V, hV, hL⟩
    exact ⟨[p], V, rfl, hV, fun a => by simpa [IsAlternatingVerifier, Alternation] using hL a⟩

theorem compl_mem_PiPWithOracle_iff {O : Set (List Bool)} {k : ℕ} {L : Set α} :
    Lᶜ ∈ PiPWithOracle O k enc ↔ L ∈ SigmaPWithOracle O k enc := by
  constructor
  · rintro ⟨ps, V, hlen, hV, hL⟩
    refine ⟨ps, fun x => !V x, hlen, hV.map ComputableInPolyTime.bool_not, fun a => ?_⟩
    have ha := hL a
    simp only [Set.mem_compl_iff] at ha
    rw [← not_iff_not, ha, not_alternation]
    exact alternation_congr fun w => by cases h : V (a, w) <;> simp [h]
  · rintro ⟨ps, V, hlen, hV, hL⟩
    refine ⟨ps, fun x => !V x, hlen, hV.map ComputableInPolyTime.bool_not, fun a => ?_⟩
    simp only [Set.mem_compl_iff, hL a, not_alternation]
    exact alternation_congr fun w => by cases V (a, w) <;> simp

theorem compl_mem_SigmaPWithOracle_iff {O : Set (List Bool)} {k : ℕ} {L : Set α} :
    Lᶜ ∈ SigmaPWithOracle O k enc ↔ L ∈ PiPWithOracle O k enc := by
  simpa only [compl_compl] using (compl_mem_PiPWithOracle_iff (O := O) (k := k) (L := Lᶜ)).symm

private theorem altVerifier_snoc_zero {q : Bool} {ps : List (Polynomial ℕ)}
    {V : α × List Bool → Bool} {L : Set α} (hL : IsAlternatingVerifier enc q ps V L) :
    IsAlternatingVerifier enc q (ps ++ [0]) V L := by
  intro a
  rw [hL a]
  simp only [List.map_append, List.map_singleton, Polynomial.eval_zero]
  suffices ∀ (b : Bool) (ns : List ℕ) (P : List Bool → Prop),
      Alternation b ns P ↔ Alternation b (ns ++ [0]) P by
    exact this q _ _
  intro b ns
  induction ns generalizing b with
  | nil =>
    intro P
    cases b <;> simp [Alternation]
  | cons n ns ih =>
    intro P
    cases b with
    | true =>
      simp only [List.cons_append, alternation_true_cons]
      exact exists_congr fun w => and_congr_right fun _ => ih false (fun v => P (w ++ v))
    | false =>
      simp only [List.cons_append, alternation_false_cons]
      exact forall_congr' fun w => imp_congr_right fun _ => ih true (fun v => P (w ++ v))

theorem SigmaPWithOracle_subset_SigmaPWithOracle_succ (O : Set (List Bool)) (k : ℕ)
    (enc : α ↪ List Bool) :
    SigmaPWithOracle O k enc ⊆ SigmaPWithOracle O (k + 1) enc := by
  rintro L ⟨ps, V, hlen, hV, hL⟩
  exact ⟨ps ++ [0], V, by simp [hlen], hV, altVerifier_snoc_zero hL⟩

theorem PiPWithOracle_subset_PiPWithOracle_succ (O : Set (List Bool)) (k : ℕ)
    (enc : α ↪ List Bool) :
    PiPWithOracle O k enc ⊆ PiPWithOracle O (k + 1) enc := by
  intro L hL
  exact compl_mem_SigmaPWithOracle_iff.mp
    (SigmaPWithOracle_subset_SigmaPWithOracle_succ O k enc (compl_mem_SigmaPWithOracle_iff.mpr hL))

theorem PiPWithOracle_subset_SigmaPWithOracle_succ (O : Set (List Bool)) (k : ℕ)
    (enc : α ↪ List Bool) :
    PiPWithOracle O k enc ⊆ SigmaPWithOracle O (k + 1) enc := by
  rintro L ⟨ps, V, hlen, hV, hL⟩
  refine ⟨0 :: ps, V, by simp [hlen], hV, fun a => ?_⟩
  simp only [List.map_cons, Polynomial.eval_zero, alternation_true_cons,
    List.length_eq_zero_iff, exists_eq_left, List.nil_append]
  exact hL a

theorem SigmaPWithOracle_subset_PiPWithOracle_succ (O : Set (List Bool)) (k : ℕ)
    (enc : α ↪ List Bool) :
    SigmaPWithOracle O k enc ⊆ PiPWithOracle O (k + 1) enc := by
  intro L hL
  exact compl_mem_SigmaPWithOracle_iff.mp
    (PiPWithOracle_subset_SigmaPWithOracle_succ O k enc (compl_mem_PiPWithOracle_iff.mpr hL))

theorem SigmaPWithOracle_mono {O : Set (List Bool)} {k m : ℕ} (h : k ≤ m) :
    SigmaPWithOracle O k enc ⊆ SigmaPWithOracle O m enc := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (SigmaPWithOracle_subset_SigmaPWithOracle_succ O _ enc)

theorem PiPWithOracle_mono {O : Set (List Bool)} {k m : ℕ} (h : k ≤ m) :
    PiPWithOracle O k enc ⊆ PiPWithOracle O m enc := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (PiPWithOracle_subset_PiPWithOracle_succ O _ enc)

/-- Boolean closure (`∧` and `∨`) at each level of `Σ_k^O` and `Π_k^O`. -/
theorem inter_mem_SigmaPWithOracle {O : Set (List Bool)} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : L₁ ∈ SigmaPWithOracle O k enc) (h₂ : L₂ ∈ SigmaPWithOracle O k enc) :
    L₁ ∩ L₂ ∈ SigmaPWithOracle O k enc := by
  obtain ⟨ps₁, V₁, hlen₁, hV₁, hL₁⟩ := h₁
  obtain ⟨ps₂, V₂, hlen₂, hV₂, hL₂⟩ := h₂
  let ps := ps₁.zip ps₂
  have hlen : ps.length = k := by simp [ps, hlen₁, hlen₂]
  have hfst : ps.map Prod.fst = ps₁ := List.map_fst_zip (by omega)
  have hsnd : ps.map Prod.snd = ps₂ := List.map_snd_zip (by omega)
  let splitFn : α × List Bool → List Bool × List Bool := fun x =>
    splitAlternatingBlocks
      (ps.map fun pq => (pq.1.eval (enc x.1).length, pq.2.eval (enc x.1).length)) x.2
  have hsplit : ComputableInPolyTime splitFn (encPair enc encBits) (encPair encBits encBits) :=
    computableInPolyTime_splitAlternatingBlocks ps
      ((ComputableInPolyTime.encoding_length enc).comp (.fst _ _)) (.snd _ _)
  let W : α × List Bool → Bool := fun x =>
    let s := splitFn x
    V₁ (x.1, s.1) && V₂ (x.1, s.2)
  have hW : ComputableInPolyTimeWithOracle O W (encPair enc encBits) encBool :=
    ((hV₁.preprocess ((ComputableInPolyTime.fst _ _).prod hsplit.fst')).prod
      (hV₂.preprocess ((ComputableInPolyTime.fst _ _).prod hsplit.snd'))).map
      ComputableInPolyTime.bool_and
  refine ⟨ps.map fun pq => pq.1 + pq.2, W, by simp [hlen], hW, fun a => ?_⟩
  have hspec := alternation_splitAlternatingBlocks
    (ps.map fun pq => (pq.1.eval (enc a).length, pq.2.eval (enc a).length)) true
    (fun w => V₁ (a, w) = true) (fun w => V₂ (a, w) = true)
  simp only [List.map_map, Function.comp_def, Polynomial.eval_add] at hspec ⊢
  rw [Set.mem_inter_iff, hL₁ a, hL₂ a]
  rw [← hfst, ← hsnd, List.map_map, List.map_map]
  simpa only [W, splitFn, Bool.and_eq_true, Function.comp_def] using hspec.symm

theorem union_mem_PiPWithOracle {O : Set (List Bool)} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : L₁ ∈ PiPWithOracle O k enc) (h₂ : L₂ ∈ PiPWithOracle O k enc) :
    L₁ ∪ L₂ ∈ PiPWithOracle O k enc := by
  rw [← compl_mem_SigmaPWithOracle_iff, Set.compl_union]
  exact inter_mem_SigmaPWithOracle (compl_mem_SigmaPWithOracle_iff.mpr h₁)
    (compl_mem_SigmaPWithOracle_iff.mpr h₂)

theorem inter_mem_PiPWithOracle {O : Set (List Bool)} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : L₁ ∈ PiPWithOracle O k enc) (h₂ : L₂ ∈ PiPWithOracle O k enc) :
    L₁ ∩ L₂ ∈ PiPWithOracle O k enc := by
  obtain ⟨ps₁, V₁, hlen₁, hV₁, hL₁⟩ := h₁
  obtain ⟨ps₂, V₂, hlen₂, hV₂, hL₂⟩ := h₂
  let ps := ps₁.zip ps₂
  have hlen : ps.length = k := by simp [ps, hlen₁, hlen₂]
  have hfst : ps.map Prod.fst = ps₁ := List.map_fst_zip (by omega)
  have hsnd : ps.map Prod.snd = ps₂ := List.map_snd_zip (by omega)
  let splitFn : α × List Bool → List Bool × List Bool := fun x =>
    splitAlternatingBlocks
      (ps.map fun pq => (pq.1.eval (enc x.1).length, pq.2.eval (enc x.1).length)) x.2
  have hsplit : ComputableInPolyTime splitFn (encPair enc encBits) (encPair encBits encBits) :=
    computableInPolyTime_splitAlternatingBlocks ps
      ((ComputableInPolyTime.encoding_length enc).comp (.fst _ _)) (.snd _ _)
  let W : α × List Bool → Bool := fun x =>
    let s := splitFn x
    V₁ (x.1, s.1) && V₂ (x.1, s.2)
  have hW : ComputableInPolyTimeWithOracle O W (encPair enc encBits) encBool :=
    ((hV₁.preprocess ((ComputableInPolyTime.fst _ _).prod hsplit.fst')).prod
      (hV₂.preprocess ((ComputableInPolyTime.fst _ _).prod hsplit.snd'))).map
      ComputableInPolyTime.bool_and
  refine ⟨ps.map fun pq => pq.1 + pq.2, W, by simp [hlen], hW, fun a => ?_⟩
  have hspec := alternation_splitAlternatingBlocks
    (ps.map fun pq => (pq.1.eval (enc a).length, pq.2.eval (enc a).length)) false
    (fun w => V₁ (a, w) = true) (fun w => V₂ (a, w) = true)
  simp only [List.map_map, Function.comp_def, Polynomial.eval_add] at hspec ⊢
  rw [Set.mem_inter_iff, hL₁ a, hL₂ a]
  rw [← hfst, ← hsnd, List.map_map, List.map_map]
  simpa only [W, splitFn, Bool.and_eq_true, Function.comp_def] using hspec.symm

theorem union_mem_SigmaPWithOracle {O : Set (List Bool)} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : L₁ ∈ SigmaPWithOracle O k enc) (h₂ : L₂ ∈ SigmaPWithOracle O k enc) :
    L₁ ∪ L₂ ∈ SigmaPWithOracle O k enc := by
  rw [← compl_mem_PiPWithOracle_iff, Set.compl_union]
  exact inter_mem_PiPWithOracle (compl_mem_PiPWithOracle_iff.mpr h₁)
    (compl_mem_PiPWithOracle_iff.mpr h₂)

/-- `Σ_k^O` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_SigmaPWithOracle {O : Set (List Bool)} {k : ℕ}
    {L : Set α} {L' : Set β} (h : PolyTimeReducible enc encB L L')
    (hL' : L' ∈ SigmaPWithOracle O k encB) : L ∈ SigmaPWithOracle O k enc := by
  obtain ⟨f, hf, hred⟩ := h
  obtain ⟨ps, V, hlen, hV, hL'⟩ := hL'
  obtain ⟨q, hq⟩ := hf.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  refine ⟨ps.map (·.comp q),
    fun x => V (f x.1, truncateBlocks ps (encB (f x.1)).length (q.eval (enc x.1).length) x.2),
    by simp [hlen], ?_, fun a => ?_⟩
  · have hN : ComputableInPolyTime (fun x : α × List Bool => (encB (f x.1)).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.encoding_length encB).comp hf).comp (.fst _ _)
    have hM : ComputableInPolyTime (fun x : α × List Bool => q.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval q).comp
        (ComputableInPolyTime.encoding_length enc)).comp (.fst _ _)
    exact hV.preprocess ((hf.comp (.fst _ _)).prod
      (computableInPolyTime_truncateBlocks ps hN hM (.snd _ _)))
  · rw [hred a, hL' (f a)]
    simpa only [List.map_map, Function.comp_def, Polynomial.eval_comp] using
      (alternation_truncateBlocks (ps := ps) (hq a) (q := true)
        (P := fun w => V (f a, w) = true)).symm

theorem PolyTimeReducible.mem_PiPWithOracle {O : Set (List Bool)} {k : ℕ}
    {L : Set α} {L' : Set β} (h : PolyTimeReducible enc encB L L')
    (hL' : L' ∈ PiPWithOracle O k encB) : L ∈ PiPWithOracle O k enc := by
  rw [← compl_mem_SigmaPWithOracle_iff] at hL' ⊢
  obtain ⟨f, hf, hred⟩ := h
  exact PolyTimeReducible.mem_SigmaPWithOracle
    ⟨f, hf, fun a => not_congr (hred a)⟩ hL'

/-- Oracle substitution for `Σ_k`: if `O₁ ∈ P^{O₂}`, then `Σ_k^{O₁} ⊆ Σ_k^{O₂}`. -/
theorem SigmaPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (k : ℕ) (enc : α ↪ List Bool) :
    SigmaPWithOracle O₁ k enc ⊆ SigmaPWithOracle O₂ k enc :=
  fun _ ⟨ps, V, hlen, hV, hL⟩ => ⟨ps, V, hlen, hV.of_mem_PWithOracle hO₁, hL⟩

/-! ### Projection, quantifier merging, and relativized PH collapse -/

private theorem exists_length_add_iff {a b : ℕ} {P : List Bool → Prop} :
    (∃ w : List Bool, w.length = a + b ∧ P w) ↔
      ∃ u : List Bool, u.length = a ∧ ∃ v : List Bool, v.length = b ∧ P (u ++ v) :=
  ⟨fun ⟨w, hw, hP⟩ =>
    ⟨w.take a, by simp [hw], w.drop a, by simp [hw], by rwa [List.take_append_drop]⟩,
   fun ⟨u, hu, v, hv, hP⟩ => ⟨u ++ v, by simp [hu, hv], hP⟩⟩

/-- `Σ_k^O` (`k ≥ 1`) is closed under polynomially bounded existential quantification. -/
theorem mem_SigmaPWithOracle_of_exists {O : Set (List Bool)} {k : ℕ} (hk : 1 ≤ k)
    {B : Set (α × List Bool)} (hB : B ∈ SigmaPWithOracle O k (encPair enc encBits))
    (p : Polynomial ℕ) :
    {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B} ∈
      SigmaPWithOracle O k enc := by
  obtain ⟨rs, V', hrs, hV', hB'⟩ := hB
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one
    (show rs.length = (k - 1) + 1 by omega)
  let L : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  have hL (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
      (encPair enc encBits (a, w)).length = L.eval (enc a).length := by
    simp only [length_encPair, encBits_apply, hw, L, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine ⟨(p + r.comp L) :: rs.map (·.comp L),
    fun x => V' ((x.1, x.2.take (p.eval (enc x.1).length)), x.2.drop (p.eval (enc x.1).length)),
    by simp only [List.length_cons, List.length_map]; omega, ?_, fun a => ?_⟩
  · have hn : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval p).comp
        (ComputableInPolyTime.encoding_length enc)).comp (.fst _ _)
    exact hV'.preprocess (((ComputableInPolyTime.fst _ _).prod
      (.bitsTakeWithInput (.snd _ _) hn)).prod (.bitsDropWithInput (.snd _ _) hn))
  · simp only [Set.mem_ofPred_eq, List.map_cons, alternation_true_cons, Polynomial.eval_add,
      Polynomial.eval_comp, List.map_map, Function.comp_def, exists_length_add_iff]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have hmem := hB' (a, w)
    simp only [List.map_cons, alternation_true_cons, hL a w hw] at hmem
    rw [hmem]
    exact exists_congr fun _ => and_congr_right fun _ => alternation_congr fun _ => by
      simp [hw, List.append_assoc]

/-- `Π_k^O` (`k ≥ 1`) is closed under polynomially bounded universal quantification. -/
theorem mem_PiPWithOracle_of_forall {O : Set (List Bool)} {k : ℕ} (hk : 1 ≤ k)
    {B : Set (α × List Bool)} (hB : B ∈ PiPWithOracle O k (encPair enc encBits))
    (p : Polynomial ℕ) :
    {a | ∀ w : List Bool, w.length = p.eval (enc a).length → (a, w) ∈ B} ∈
      PiPWithOracle O k enc := by
  rw [← compl_mem_SigmaPWithOracle_iff]
  have hc := mem_SigmaPWithOracle_of_exists hk (compl_mem_SigmaPWithOracle_iff.mpr hB) p
  convert hc using 1
  ext a
  simp

/-- `∃` in front of `Π_k^O` lies in `Σ_{k+1}^O` (for all `k ≥ 0`). -/
theorem mem_SigmaPWithOracle_succ_of_exists_PiPWithOracle {O : Set (List Bool)} {k : ℕ}
    {B : Set (α × List Bool)} (hB : B ∈ PiPWithOracle O k (encPair enc encBits))
    (p : Polynomial ℕ) :
    {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B} ∈
      SigmaPWithOracle O (k + 1) enc :=
  mem_SigmaPWithOracle_of_exists (Nat.succ_pos k)
    (PiPWithOracle_subset_SigmaPWithOracle_succ O k _ hB) p

/-- Peeling the first existential block from `Σ_{k+1}^O` yields a `Π_k^O` problem on pairs. -/
theorem exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ {O : Set (List Bool)} {k : ℕ}
    {A : Set α} (hA : A ∈ SigmaPWithOracle O (k + 1) enc) :
    ∃ (p : Polynomial ℕ) (B : Set (α × List Bool)),
      B ∈ PiPWithOracle O k (encPair enc encBits) ∧
        ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B := by
  obtain ⟨ps, V, hlen, hV, hA⟩ := hA
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  let B : Set (α × List Bool) :=
    {x | Alternation false (ps.map fun q => q.eval (enc x.1).length)
      fun v => V (x.1, x.2 ++ v) = true}
  refine ⟨p, B, ⟨ps, fun x =>
    V (x.1.1, x.1.2 ++ truncateBlocks ps (enc x.1.1).length (encPair enc encBits x.1).length x.2),
    by simp_all, ?_, fun x => ?_⟩, fun a => ?_⟩
  · have hN : ComputableInPolyTime (fun x : (α × List Bool) × List Bool => (enc x.1.1).length)
        (encPair (encPair enc encBits) encBits) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp ((ComputableInPolyTime.fst _ _).fst')
    have hM : ComputableInPolyTime
        (fun x : (α × List Bool) × List Bool => (encPair enc encBits x.1).length)
        (encPair (encPair enc encBits) encBits) encUnary :=
      (ComputableInPolyTime.encoding_length (encPair enc encBits)).comp (.fst _ _)
    have htr := computableInPolyTime_truncateBlocks ps hN hM (.snd _ _)
    exact hV.preprocess
      (((ComputableInPolyTime.fst _ _).fst').prod
        (((ComputableInPolyTime.fst _ _).snd').bitsAppend htr))
  · have hle : (enc x.1).length ≤ (encPair enc encBits x).length := by
      simp only [length_encPair]; omega
    simpa only [B, Set.mem_ofPred_eq] using
      (alternation_truncateBlocks (ps := ps) hle (q := false)
        (P := fun v => V (x.1, x.2 ++ v) = true)).symm
  · simpa only [B, Set.mem_ofPred_eq, List.map_cons, alternation_true_cons] using hA a

/-- Every `Σ_k^O` problem on `enc` is the preimage along `enc` of a raw-word `Σ_k^O` language. -/
theorem exists_mem_SigmaPWithOracle_encBits_preimage {O : Set (List Bool)} {k : ℕ} {L : Set α}
    (hL : L ∈ SigmaPWithOracle O k enc) :
    ∃ B ∈ SigmaPWithOracle O k encBits, enc ⁻¹' B = L := by
  obtain ⟨ps, V, hlen, hV, hL⟩ := hL
  obtain ⟨W, hW, hWV⟩ := hV.exists_bool_extension
  let W' : List Bool × List Bool → Bool := fun x => W (encPair encBits encBits x)
  have hW' : ComputableInPolyTimeWithOracle O W' (encPair encBits encBits) encBool :=
    hW.preprocess (ComputableInPolyTime.of_eq fun _ => rfl)
  let B : Set (List Bool) :=
    {u | Alternation true (ps.map fun p => p.eval u.length) fun w => W' (u, w) = true}
  refine ⟨B, ⟨ps, W', hlen, hW', fun _ => Iff.rfl⟩, Set.ext fun a => ?_⟩
  simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, hL a]
  exact alternation_congr fun w => by
    have h1 := hWV (a, w)
    have h2 : encPair enc encBits (a, w) = encPair encBits encBits (enc a, w) := by
      simp [encPair_apply, encBits_apply]
    simp only [W', ← h2, h1]

theorem exists_mem_PiPWithOracle_encBits_preimage {O : Set (List Bool)} {k : ℕ} {L : Set α}
    (hL : L ∈ PiPWithOracle O k enc) :
    ∃ B ∈ PiPWithOracle O k encBits, enc ⁻¹' B = L := by
  obtain ⟨B, hB, hpre⟩ := exists_mem_SigmaPWithOracle_encBits_preimage
    (compl_mem_SigmaPWithOracle_iff.mpr hL)
  refine ⟨Bᶜ, compl_mem_PiPWithOracle_iff.mpr hB, ?_⟩
  rw [Set.preimage_compl, hpre, compl_compl]

/-- **Relativized PH collapse**: if `Σ_k^B = Σ_{k+1}^B` on `encBits`, then `Σ_m^B ⊆ Σ_k^B` for
every `m` and every encoding `enc`. -/
theorem SigmaPWithOracle_subset_of_eq_succ {B : Set (List Bool)} {k : ℕ}
    (heq : SigmaPWithOracle B k encBits = SigmaPWithOracle B (k + 1) encBits)
    (m : ℕ) (enc : α ↪ List Bool) :
    SigmaPWithOracle B m enc ⊆ SigmaPWithOracle B k enc := by
  cases k with
  | zero =>
    have hPNP : PWithOracle B encBits = NPWithOracle B encBits := by
      rw [← SigmaPWithOracle_zero, ← SigmaPWithOracle_one]; exact heq
    intro L hL
    rw [SigmaPWithOracle_zero]
    exact PHWithOracle_subset_PWithOracle_of_eq_NPWithOracle hPNP (Set.mem_iUnion.mpr ⟨m, hL⟩)
  | succ k' =>
    set k := k' + 1
    have hPiSub : ∀ {γ : Type} (encG : γ ↪ List Bool),
        PiPWithOracle B k encG ⊆ SigmaPWithOracle B k encG := by
      intro γ encG L hL
      obtain ⟨L', hL', rfl⟩ := exists_mem_PiPWithOracle_encBits_preimage hL
      have hL'S : L' ∈ SigmaPWithOracle B k encBits :=
        heq.symm ▸ PiPWithOracle_subset_SigmaPWithOracle_succ B k encBits hL'
      exact PolyTimeReducible.mem_SigmaPWithOracle ⟨encG, .id', fun _ => Iff.rfl⟩ hL'S
    have hstep : ∀ (j : ℕ) {γ : Type} (encG : γ ↪ List Bool),
        SigmaPWithOracle B (k + j) encG ⊆ SigmaPWithOracle B k encG := by
      intro j
      induction j with
      | zero => intro γ encG; exact Set.Subset.rfl
      | succ j ih =>
        intro γ encG L hL
        have hL' : L ∈ SigmaPWithOracle B (k + 1) encG := by
          obtain ⟨p, L₁, hL₁, hiff⟩ := exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ
            (show L ∈ SigmaPWithOracle B ((k + j) + 1) encG by rwa [Nat.add_assoc])
          have hL₁c : L₁ᶜ ∈ SigmaPWithOracle B k (encPair encG encBits) :=
            ih (encPair encG encBits) (compl_mem_SigmaPWithOracle_iff.mpr hL₁)
          have hL₁Pi : L₁ ∈ PiPWithOracle B k (encPair encG encBits) :=
            compl_mem_SigmaPWithOracle_iff.mp hL₁c
          have hmem := mem_SigmaPWithOracle_succ_of_exists_PiPWithOracle hL₁Pi p
          convert hmem using 1
          exact Set.ext hiff
        obtain ⟨p, L₁, hL₁, hiff⟩ := exists_mem_PiPWithOracle_of_mem_SigmaPWithOracle_succ hL'
        have hmem := mem_SigmaPWithOracle_of_exists (Nat.succ_pos k') (hPiSub _ hL₁) p
        convert hmem using 1
        exact Set.ext hiff
    rcases le_total m k with hle | hle
    · exact SigmaPWithOracle_mono hle
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hstep j enc

/-- Every `Σ_k^O` problem admits a verifier whose `k` certificate blocks all share a single
positive polynomial length bound `p` (`∀ n, 1 ≤ p.eval n`). -/
theorem exists_pos_uniform_of_mem_SigmaPWithOracle {O : Set (List Bool)} {k : ℕ} {L : Set α}
    (hL : L ∈ SigmaPWithOracle O k enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      (∀ n, 1 ≤ p.eval n) ∧
      ComputableInPolyTimeWithOracle O V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ L ↔ Alternation true (List.replicate k (p.eval (enc a).length))
        fun w => V (a, w) = true := by
  obtain ⟨ps, V, hlen, hV, hL⟩ := hL
  let p : Polynomial ℕ := ps.sum + 1
  have hpPos : ∀ n, 1 ≤ p.eval n := fun n => by
    simp only [p, Polynomial.eval_add, Polynomial.eval_one]; omega
  have hle : ∀ q ∈ ps, ∀ n, q.eval n ≤ p.eval n := by
    intro q hq n
    have h1 : q.eval n ≤ ps.sum.eval n := by
      clear p hpPos hlen hV hL
      induction ps with
      | nil => cases hq
      | cons r rs ih =>
        simp only [List.sum_cons, Polynomial.eval_add]
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · have := ih hq'; omega
    simp only [p, Polynomial.eval_add, Polynomial.eval_one]; omega
  refine ⟨p, fun x => V (x.1, trimUniformBlocks ps (enc x.1).length (p.eval (enc x.1).length) x.2),
    hpPos, ?_, fun a => ?_⟩
  · have hN : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
    have hM : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp hN
    exact hV.preprocess
      ((ComputableInPolyTime.fst _ _).prod
        (computableInPolyTime_trimUniformBlocks ps hN hM (.snd _ _)))
  · rw [hL a, ← hlen]
    exact (alternation_trimUniformBlocks (ps := ps) (n := (enc a).length)
      (M := p.eval (enc a).length) (fun q hq => hle q hq _) (q := true)
      (P := fun w => V (a, w) = true)).symm

end CslibFrontier.Complexity.PH
