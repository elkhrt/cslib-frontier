module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.ManyOne
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Optimal Relativized Proof Systems and Canonical Disjoint NP-Pairs

This module develops the theory of relativized Cook–Reckhow proof systems, optimal and p-optimal
proof systems, downward closure of optimality under relativized polynomial-time many-one
reductions, and Razborov's canonical disjoint NP-pair construction relative to an arbitrary oracle.

## Main definitions

* `CslibFrontier.Computability.Complexity.ProofSystem.coNPWithOracle`: relativized `coNP`.
* `CslibFrontier.Computability.Complexity.ProofSystem.PolyTimeReducibleWithOracle`: relativized
  polynomial-time many-one reducibility (`≤_m^{p,O}`).
* `CslibFrontier.Computability.Complexity.ProofSystem.coNPCompleteWithOracle`: relativized
  `coNP`-completeness.
* `CslibFrontier.Computability.Complexity.ProofSystem.DisjNPWithOracle`,
  `CslibFrontier.Computability.Complexity.ProofSystem.PromiseReducibleWithOracle`,
  `CslibFrontier.Computability.Complexity.ProofSystem.DisjNPCompleteWithOracle`,
  `CslibFrontier.Computability.Complexity.ProofSystem.HasCompleteDisjNPWithOracle`: relativized
  disjoint `NP`-pairs and promise many-one completeness.
* `CslibFrontier.Computability.Complexity.ProofSystem.ProofSystemWithOracle`: relativized
  Cook–Reckhow proof systems, simulation (`Simulates`), p-simulation (`PSimulates`), optimality
  (`IsOptimal`), and p-optimality (`IsPOptimal`).
* `CslibFrontier.Computability.Complexity.ProofSystem.HasOptimalProofSystem`,
  `CslibFrontier.Computability.Complexity.ProofSystem.HasPOptimalProofSystem`,
  `CslibFrontier.Computability.Complexity.ProofSystem.HasOptimalPPSWithOracle`,
  `CslibFrontier.Computability.Complexity.ProofSystem.HasPOptimalPPSWithOracle`: existence of
  optimal and p-optimal proof systems.
* `CslibFrontier.Computability.Complexity.ProofSystem.canonicalPair`: the canonical disjoint
  `NP^O`-pair associated with a relativized proof system.

## Main results

* `CslibFrontier.Computability.Complexity.ProofSystem.hasPOptimalProofSystem_of_reducible`,
  `CslibFrontier.Computability.Complexity.ProofSystem.hasOptimalProofSystem_of_reducible`:
  optimal and p-optimal proof systems transfer downward along relativized polynomial-time
  many-one reductions.
* `CslibFrontier.Computability.Complexity.ProofSystem.forall_coNPWithOracle_hasPOptimal`,
  `CslibFrontier.Computability.Complexity.ProofSystem.forall_coNPWithOracle_hasOptimal`:
  if a `coNP^O`-complete set has an optimal (resp. p-optimal) proof system, then every nonempty
  decodable set in `coNP^O` does.
* `CslibFrontier.Computability.Complexity.ProofSystem.canonicalPair_disjNPComplete`,
  `CslibFrontier.Computability.Complexity.ProofSystem.hasCompleteDisjNPWithOracle_of_hasOptimalPPS`:
  the canonical pair of an optimal proof system for a `coNP^O`-complete set is complete for
  `DisjNP^O`.
-/

public section

namespace CslibFrontier.Computability.Complexity.ProofSystem

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Probability

/-! ### Relativized `coNP`, reductions, and disjoint `NP`-pairs -/

/-- Relativized `coNP`: languages whose complement is in `NPWithOracle O enc`. -/
@[expose] def coNPWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle O enc}

/-- Membership in `coNPWithOracle`. -/
theorem mem_coNPWithOracle {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ coNPWithOracle O enc ↔ Lᶜ ∈ NPWithOracle O enc := Iff.rfl

/-- Relativized polynomial-time many-one reducibility (`A ≤_m^{p,O} B`). -/
@[expose] def PolyTimeReducibleWithOracle (O : Set (List Bool)) {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTimeWithOracle O f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- Relativized `coNP`-completeness (`≤_m^{p,O}`-complete for `coNP^O`). -/
@[expose] def coNPCompleteWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (B : Set β) : Prop :=
  CompleteUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B)
    (coNPWithOracle O) encB B

/-- Relativized disjoint `NP`-pairs (`DisjNP^O`) over `α` with encoding `enc`. -/
@[expose] def DisjNPWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {P | P.yes ∈ NPWithOracle O enc ∧ P.no ∈ NPWithOracle O enc}

/-- Relativized polynomial-time many-one reducibility between disjoint NP-pairs. -/
@[expose] def PromiseReducibleWithOracle (O : Set (List Bool)) {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInPolyTimeWithOracle O f encA encB ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

/-- Relativized promise many-one completeness for `DisjNP^O`. -/
@[expose] def DisjNPCompleteWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (Y : PromiseProblem β) : Prop :=
  Y ∈ DisjNPWithOracle O encB ∧
    ∀ X : PromiseProblem (List Bool),
      X ∈ DisjNPWithOracle O encBits → PromiseReducibleWithOracle O encBits encB X Y

/-- Existence of a complete disjoint `NP^O`-pair over binary strings. -/
@[expose] def HasCompleteDisjNPWithOracle (O : Set (List Bool)) : Prop :=
  ∃ P : PromiseProblem (List Bool), DisjNPCompleteWithOracle O encBits P

/-! ### Relativized Cook–Reckhow proof systems and optimality -/

/-- A relativized Cook–Reckhow proof system for `L` relative to oracle `O`:
a function in `FP^O` from binary strings onto `L`. -/
structure ProofSystemWithOracle (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (L : Set α) where
  /-- The member of `L` proved by a word. -/
  toFun : List Bool → α
  /-- Computing the proved member is polynomial-time relative to `O`. -/
  computable : ComputableInPolyTimeWithOracle O toFun encBits enc
  /-- The range of `toFun` is exactly `L`. -/
  range_eq : Set.range toFun = L

namespace ProofSystemWithOracle

variable {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- Every word proves a member of `L`. -/
theorem mem (P : ProofSystemWithOracle O enc L) (π : List Bool) : P.toFun π ∈ L :=
  P.range_eq.subset ⟨π, rfl⟩

/-- Every member of `L` has a proof. -/
theorem exists_eq (P : ProofSystemWithOracle O enc L) {a : α} (ha : a ∈ L) :
    ∃ π, P.toFun π = a :=
  P.range_eq.symm.subset ha

/-- `Q` simulates `P`: proofs in `P` translate to proofs in `Q` of at most polynomially larger
length. -/
@[expose] def Simulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π, ∃ π', Q.toFun π' = P.toFun π ∧ π'.length ≤ p.eval π.length

/-- `Q` `P^O`-simulates `P`: a function in `FP^O` translates every proof for `P` into a proof for
`Q` of the same member. -/
@[expose] def PSimulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ t : List Bool → List Bool, ComputableInPolyTimeWithOracle O t encBits encBits ∧
    ∀ π, Q.toFun (t π) = P.toFun π

/-- `P^O`-simulation implies simulation. -/
theorem PSimulates.simulates {P Q : ProofSystemWithOracle O enc L} (h : Q.PSimulates P) :
    Q.Simulates P := by
  obtain ⟨t, ht, htQP⟩ := h
  obtain ⟨c, d, hle⟩ := ht.polyBounded_length.exists_le
  exact ⟨.C c * (.X + 1) ^ d, fun π => ⟨t π, htQP π, by simpa using hle π⟩⟩

/-- `Q` is an optimal proof system for `L` relative to `O`. -/
@[expose] def IsOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.Simulates P

/-- `Q` is a `P^O`-optimal proof system for `L` relative to `O`. -/
@[expose] def IsPOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.PSimulates P

/-- Every `P^O`-optimal proof system is optimal. -/
theorem IsPOptimal.isOptimal {Q : ProofSystemWithOracle O enc L} (h : Q.IsPOptimal) :
    Q.IsOptimal :=
  fun P => (h P).simulates

end ProofSystemWithOracle

/-- `L` has an optimal proof system relative to `O`. -/
@[expose] def HasOptimalProofSystem (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsOptimal

/-- `L` has a `P^O`-optimal proof system relative to `O`. -/
@[expose] def HasPOptimalProofSystem (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsPOptimal

/-- Existence of an optimal propositional proof system relative to `O`: some `≤_m^{p,O}`-complete
set in `coNP^O` has an optimal proof system relative to `O`. -/
@[expose] def HasOptimalPPSWithOracle (O : Set (List Bool)) : Prop :=
  ∃ A : Set (List Bool), coNPCompleteWithOracle O encBits A ∧ HasOptimalProofSystem O encBits A

/-- Existence of a `P^O`-optimal propositional proof system relative to `O`: some
`≤_m^{p,O}`-complete set in `coNP^O` has a `P^O`-optimal proof system relative to `O`. -/
@[expose] def HasPOptimalPPSWithOracle (O : Set (List Bool)) : Prop :=
  ∃ A : Set (List Bool), coNPCompleteWithOracle O encBits A ∧ HasPOptimalProofSystem O encBits A

/-- Having a `P^O`-optimal propositional proof system implies having an optimal one. -/
theorem HasPOptimalPPSWithOracle.hasOptimal {O : Set (List Bool)}
    (h : HasPOptimalPPSWithOracle O) : HasOptimalPPSWithOracle O :=
  let ⟨A, hA, Q, hQ⟩ := h
  ⟨A, hA, Q, hQ.isOptimal⟩

/-! ### Relativized polynomial-time combinators -/

private theorem oracle_const {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (b : β) :
    ComputableInPolyTimeWithOracle O (fun _ : α => b) encA encB :=
  (ComputableInPolyTime.const b).computableInPolyTimeWithOracle O

private theorem oracle_ite {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTimeWithOracle O c encA encBool)
    (hf : ComputableInPolyTimeWithOracle O f encA encB)
    (hg : ComputableInPolyTimeWithOracle O g encA encB) :
    ComputableInPolyTimeWithOracle O (fun a => if c a then f a else g a) encA encB := by
  have hsel : ComputableInPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2)
      (encPair encBool (encPair encB encB)) encB :=
    (ComputableInPolyTime.fst encBool _).ite'
      ((ComputableInPolyTime.fst encB encB).comp (ComputableInPolyTime.snd encBool _))
      ((ComputableInPolyTime.snd encB encB).comp (ComputableInPolyTime.snd encBool _))
  exact (hc.prod (hf.prod hg)).map hsel

private theorem oracle_decide_eq {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} [DecidableEq β] {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB)
    (hg : ComputableInPolyTimeWithOracle O g encA encB) :
    ComputableInPolyTimeWithOracle O (fun a => decide (f a = g a)) encA encBool :=
  (hf.prod hg).map (ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst encB encB) (ComputableInPolyTime.snd encB encB))

private theorem oracle_bool_and {O : Set (List Bool)} {α : Type} {encA : α ↪ List Bool}
    {f g : α → Bool}
    (hf : ComputableInPolyTimeWithOracle O f encA encBool)
    (hg : ComputableInPolyTimeWithOracle O g encA encBool) :
    ComputableInPolyTimeWithOracle O (fun a => f a && g a) encA encBool :=
  (hf.prod hg).map (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.fst encBool encBool) (ComputableInPolyTime.snd encBool encBool))

private theorem oracle_of_eq {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTimeWithOracle O g encA encB := by
  have heq : f = g := funext h
  rwa [← heq]

private theorem mem_NPWithOracle_of_bounded_witness {O : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {L : Set α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encPair enc encBits) encBool)
    (hL : ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval (enc a).length ∧ V (a, w) = true) :
    L ∈ NPWithOracle O enc := by
  let q : Polynomial ℕ := Polynomial.C 2 * p + Polynomial.C 2
  have hq : ∀ n, q.eval n = 2 * p.eval n + 2 := fun n => by
    simp [q, Polynomial.eval_add, Polynomial.eval_mul]
  let V' : α × List Bool → Bool := fun au =>
    decide ((unframe au.2).length ≤ p.eval (enc au.1).length) && V (au.1, unframe au.2)
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair enc encBits) encBool := by
    have hunf : ComputableInPolyTime (fun au : α × List Bool => unframe au.2)
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd enc encBits)
    have hle : ComputableInPolyTime
        (fun au : α × List Bool => decide ((unframe au.2).length ≤ p.eval (enc au.1).length))
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hunf).prod
          ((ComputableInPolyTime.unary_eval p).comp
            ((ComputableInPolyTime.encoding_length enc).comp
              (ComputableInPolyTime.fst enc encBits))))
    exact oracle_bool_and (hle.computableInPolyTimeWithOracle O)
      (hV.preprocess ((ComputableInPolyTime.fst enc encBits).prod hunf))
  refine ⟨q, V', hV', fun a => ?_⟩
  rw [hL a]
  constructor
  · rintro ⟨w, hw, hVw⟩
    have hfl : (frame w).length = 2 * w.length + 1 := by
      simp [frame, List.length_flatMap]
      omega
    have hle_q : (frame w).length ≤ q.eval (enc a).length := by
      rw [hfl, hq]
      omega
    refine ⟨frame w ++ List.replicate (q.eval (enc a).length - (frame w).length) false, by
      simp only [List.length_append, List.length_replicate]; omega, ?_⟩
    simp [V', unframe_frame_append, hw, hVw]
  · rintro ⟨u, -, hVu⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVu
    exact ⟨unframe u, hVu.1, hVu.2⟩

/-! ### Downward closure of optimal and `P^O`-optimal proof systems -/

section DownwardClosure

variable {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {A : Set α} {B : Set β}

private noncomputable def pullbackProofSystem (D : Decoder encB)
    (g : ProofSystemWithOracle O encA A) {r : β → α}
    (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hmem : ∀ b, b ∈ B ↔ r b ∈ A) {b₀ : β} (hb₀ : b₀ ∈ B) :
    ProofSystemWithOracle O encB B where
  toFun z :=
    let _ := Classical.decEq α
    if g.toFun (dropFrame z) = r (D.decode (unframe z)) then D.decode (unframe z) else b₀
  computable := by
    classical
    obtain ⟨_, _, hD⟩ := D.computable
    have hb : ComputableInPolyTime (fun z => D.decode (unframe z)) encBits encB :=
      hD.computableInPolyTime.comp ComputableInPolyTime.unframe
    have hgy : ComputableInPolyTimeWithOracle O (fun z => g.toFun (dropFrame z)) encBits encA :=
      g.computable.preprocess ComputableInPolyTime.dropFrame
    have hrb : ComputableInPolyTimeWithOracle O (fun z => r (D.decode (unframe z))) encBits encA :=
      hr.preprocess hb
    exact oracle_of_eq (oracle_ite (oracle_decide_eq hgy hrb)
      (hb.computableInPolyTimeWithOracle O) (oracle_const b₀)) fun z => by simp
  range_eq := by
    classical
    refine Set.Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨z, rfl⟩
      dsimp only
      split_ifs with h
      · exact (hmem _).mpr (h ▸ g.mem (dropFrame z))
      · exact hb₀
    · obtain ⟨y, hy⟩ := g.exists_eq ((hmem b).mp hb)
      refine ⟨frame (encB b) ++ y, ?_⟩
      simp [unframe_frame_append, dropFrame_frame_append, D.decode_enc, hy]

private def taggedProofSystem (g : ProofSystemWithOracle O encA A)
    (f : ProofSystemWithOracle O encB B) {r : β → α}
    (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hmem : ∀ b, b ∈ B ↔ r b ∈ A) :
    ProofSystemWithOracle O encA A where
  toFun z :=
    match z with
    | false :: w => r (f.toFun w)
    | true :: w => g.toFun w
    | [] => g.toFun []
  computable := by
    have hnil : ComputableInPolyTimeWithOracle O (fun z : List Bool => decide (z = []))
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => decide (z = []))
        encBits encBool).computableInPolyTimeWithOracle O
    have hhead : ComputableInPolyTimeWithOracle O (fun z : List Bool => z.headD true)
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => z.headD true)
        encBits encBool).computableInPolyTimeWithOracle O
    have htail : ComputableInPolyTime (fun z : List Bool => z.tail) encBits encBits := by fun_prop
    have hrf : ComputableInPolyTimeWithOracle O (fun z : List Bool => r (f.toFun z.tail))
        encBits encA :=
      (hr.comp f.computable).preprocess htail
    have hg : ComputableInPolyTimeWithOracle O (fun z : List Bool => g.toFun z.tail)
        encBits encA :=
      g.computable.preprocess htail
    refine oracle_of_eq (oracle_ite hnil (oracle_const (g.toFun []))
      (oracle_ite hhead hg hrf)) fun z => ?_
    cases z with
    | nil => simp
    | cons b w => cases b <;> simp
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨z, rfl⟩
      cases z with
      | nil => exact g.mem []
      | cons b w =>
        cases b
        · exact (hmem _).mp (f.mem w)
        · exact g.mem w
    · obtain ⟨y, hy⟩ := g.exists_eq ha
      exact ⟨true :: y, hy⟩

/-- Downward closure of `P^O`-optimal proof systems under relativized polynomial-time many-one
reductions. -/
theorem hasPOptimalProofSystem_of_reducible (D : Decoder encB)
    (hA : HasPOptimalProofSystem O encA A) (hB : B.Nonempty)
    (hBA : PolyTimeReducibleWithOracle O encB encA B A) :
    HasPOptimalProofSystem O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨r, hr, hmem⟩ := hBA
  refine ⟨pullbackProofSystem D g hr hmem hb₀, fun f => ?_⟩
  let f' := taggedProofSystem g f hr hmem
  obtain ⟨t, ht, htf'⟩ := hg f'
  have hcons : ComputableInPolyTime (fun w : List Bool => false :: w) encBits encBits := by fun_prop
  have hframe : ComputableInPolyTimeWithOracle O (fun w => frame (encB (f.toFun w)))
      encBits encBits :=
    f.computable.map (ComputableInPolyTime.frame.comp (ComputableInPolyTime.of_eq fun _ => rfl))
  have htB : ComputableInPolyTimeWithOracle O
      (fun w => frame (encB (f.toFun w)) ++ t (false :: w)) encBits encBits :=
    (hframe.prod (ht.preprocess hcons)).map (g := fun q : List Bool × List Bool => q.1 ++ q.2)
      (by fun_prop)
  refine ⟨fun w => frame (encB (f.toFun w)) ++ t (false :: w), htB, fun w => ?_⟩
  have hgt : g.toFun (t (false :: w)) = r (f.toFun w) := htf' (false :: w)
  simp [pullbackProofSystem, unframe_frame_append, dropFrame_frame_append, D.decode_enc, hgt]

/-- Downward closure of optimal proof systems under relativized polynomial-time many-one
reductions. -/
theorem hasOptimalProofSystem_of_reducible (D : Decoder encB)
    (hA : HasOptimalProofSystem O encA A) (hB : B.Nonempty)
    (hBA : PolyTimeReducibleWithOracle O encB encA B A) :
    HasOptimalProofSystem O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨r, hr, hmem⟩ := hBA
  refine ⟨pullbackProofSystem D g hr hmem hb₀, fun f => ?_⟩
  let f' := taggedProofSystem g f hr hmem
  obtain ⟨p, hp⟩ := hg f'
  obtain ⟨c, d, hflen⟩ := f.computable.polyBounded_length.exists_le
  let q : Polynomial ℕ :=
    Polynomial.C (2 * c) * (Polynomial.X + 1) ^ d + Polynomial.C 1 + p.comp (Polynomial.X + 1)
  refine ⟨q, fun w => ?_⟩
  obtain ⟨y, hy, hylen⟩ := hp (false :: w)
  have hgt : g.toFun y = r (f.toFun w) := hy
  refine ⟨frame (encB (f.toFun w)) ++ y, ?_, ?_⟩
  · simp [pullbackProofSystem, unframe_frame_append, dropFrame_frame_append, D.decode_enc, hgt]
  · have hfl : (frame (encB (f.toFun w))).length = 2 * (encB (f.toFun w)).length + 1 := by
      simp [frame, List.length_flatMap]
      omega
    have hfb := hflen w
    simp only [encBits_apply] at hfb
    have h2c : 2 * (c * (w.length + 1) ^ d) = 2 * c * (w.length + 1) ^ d := by ring
    simp only [List.length_append, hfl, q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_comp]
    simp only [List.length_cons] at hylen
    omega

/-- If some `coNP^O`-complete set has a `P^O`-optimal proof system, then every nonempty set in
`coNP^O` with a polynomial-time decoder has a `P^O`-optimal proof system. -/
theorem forall_coNPWithOracle_hasPOptimal {O : Set (List Bool)}
    (h : HasPOptimalPPSWithOracle O) {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    {B : Set β} (hBne : B.Nonempty) (hB : B ∈ coNPWithOracle O encB) :
    HasPOptimalProofSystem O encB B := by
  obtain ⟨A, hAcomp, hAopt⟩ := h
  exact hasPOptimalProofSystem_of_reducible D hAopt hBne (hAcomp.2 encB B hB)

/-- If some `coNP^O`-complete set has an optimal proof system, then every nonempty set in `coNP^O`
with a polynomial-time decoder has an optimal proof system. -/
theorem forall_coNPWithOracle_hasOptimal {O : Set (List Bool)}
    (h : HasOptimalPPSWithOracle O) {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    {B : Set β} (hBne : B.Nonempty) (hB : B ∈ coNPWithOracle O encB) :
    HasOptimalProofSystem O encB B := by
  obtain ⟨A, hAcomp, hAopt⟩ := h
  exact hasOptimalProofSystem_of_reducible D hAopt hBne (hAcomp.2 encB B hB)

end DownwardClosure

/-! ### Canonical disjoint `NP`-pairs of proof systems -/

section CanonicalPair

variable {O : Set (List Bool)} {A : Set (List Bool)}

/-- The canonical disjoint `NP^O`-pair of a relativized proof system `f` for `A`:
* `yes`: encoded pairs `(x, 1^m)` where `x` has an `f`-proof of length at most `m`;
* `no`: encoded pairs `(x, 1^m)` where `x ∉ A`. -/
def canonicalPair (f : ProofSystemWithOracle O encBits A) : PromiseProblem (List Bool) where
  yes := {z | ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) ∧
    ∃ w : List Bool, w.length ≤ m ∧ f.toFun w = x}
  no := {z | ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) ∧ x ∉ A}
  disjoint := by
    rw [Set.disjoint_left]
    rintro z ⟨x, m, rfl, w, -, rfl⟩ ⟨x', m', heq, hx'⟩
    have hpair := (encPair encBits encUnary).injective heq
    have hx : f.toFun w = x' := congrArg Prod.fst hpair
    exact hx' (hx ▸ f.mem w)

private def isPairBitsUnary (z : List Bool) : Bool :=
  decide (encPair encBits encUnary (unframe z, (dropFrame z).length) = z)

private theorem isPairBitsUnary_iff (z : List Bool) :
    isPairBitsUnary z = true ↔
      ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) := by
  unfold isPairBitsUnary
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨unframe z, (dropFrame z).length, h.symm⟩
  · rintro ⟨x, m, rfl⟩
    simp [encPair_apply, unframe_frame_append, dropFrame_frame_append, encUnary_apply]

private theorem computableInPolyTime_isPairBitsUnary :
    ComputableInPolyTime isPairBitsUnary encBits encBool := by
  unfold isPairBitsUnary
  have henc : ComputableInPolyTime
      (fun z : List Bool => encPair encBits encUnary (unframe z, (dropFrame z).length))
      encBits encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (encPair encBits encUnary) (encPair encBits encUnary) encBits).comp
        (ComputableInPolyTime.unframe.prod
          (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame))
  exact ComputableInPolyTime.decide_eq' henc ComputableInPolyTime.id'

/-- When `A ∈ coNP^O`, the canonical pair of any proof system for `A` belongs to `DisjNP^O`. -/
theorem canonicalPair_mem_DisjNPWithOracle (hA : A ∈ coNPWithOracle O encBits)
    (f : ProofSystemWithOracle O encBits A) :
    canonicalPair f ∈ DisjNPWithOracle O encBits := by
  constructor
  · refine mem_NPWithOracle_of_bounded_witness (p := Polynomial.X)
      (V := fun zw => isPairBitsUnary zw.1 &&
        decide (zw.2.length ≤ (dropFrame zw.1).length) &&
        decide (f.toFun zw.2 = unframe zw.1)) ?_ fun z => ?_
    · have h1 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          isPairBitsUnary zw.1) (encPair encBits encBits) encBool :=
        (computableInPolyTime_isPairBitsUnary.comp
          (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O
      have h2 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (zw.2.length ≤ (dropFrame zw.1).length)) (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)).prod
            (ComputableInPolyTime.length_bits.comp
              (ComputableInPolyTime.dropFrame.comp
                (ComputableInPolyTime.fst encBits encBits))))).computableInPolyTimeWithOracle O
      have h3 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (f.toFun zw.2 = unframe zw.1)) (encPair encBits encBits) encBool :=
        oracle_decide_eq (f.computable.preprocess (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unframe.comp
            (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O)
      exact oracle_bool_and (oracle_bool_and h1 h2) h3
    · simp only [canonicalPair, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
        encBits_apply, Polynomial.eval_X]
      constructor
      · rintro ⟨x, m, rfl, w, hwm, hfw⟩
        have hvalid : isPairBitsUnary (encPair encBits encUnary (x, m)) = true :=
          (isPairBitsUnary_iff _).mpr ⟨x, m, rfl⟩
        have hdrop : (dropFrame (encPair encBits encUnary (x, m))).length = m := by
          simp [encPair_apply, dropFrame_frame_append, encUnary_apply]
        have hunf : unframe (encPair encBits encUnary (x, m)) = x := by
          simp [encPair_apply, unframe_frame_append]
        have hml : m ≤ (encPair encBits encUnary (x, m)).length := by
          simp [encPair_apply, encUnary_apply]
        exact ⟨w, hwm.trans hml, ⟨hvalid, by rwa [hdrop]⟩, by rwa [hunf]⟩
      · rintro ⟨w, -, ⟨hvalid, hwm⟩, hfw⟩
        obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
        simp only [encPair_apply, encBits_apply, encUnary_apply, dropFrame_frame_append,
          unframe_frame_append, List.length_replicate] at hwm hfw
        exact ⟨x, m, rfl, w, hwm, hfw⟩
  · obtain ⟨pA, VA, hVA, hLA⟩ := mem_coNPWithOracle.mp hA
    have hset : (canonicalPair f).no = {z | isPairBitsUnary z = true ∧ unframe z ∈ Aᶜ} := by
      ext z
      simp only [canonicalPair, Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · rintro ⟨x, m, rfl, hx⟩
        refine ⟨(isPairBitsUnary_iff _).mpr ⟨x, m, rfl⟩, ?_⟩
        simpa [encPair_apply, unframe_frame_append] using hx
      · rintro ⟨hvalid, hmem⟩
        obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
        simp only [encPair_apply, encBits_apply, unframe_frame_append] at hmem
        exact ⟨x, m, rfl, hmem⟩
    rw [hset]
    refine mem_NPWithOracle_of_bounded_witness (p := pA)
      (V := fun zw => isPairBitsUnary zw.1 &&
        decide (zw.2.length = pA.eval (unframe zw.1).length) && VA (unframe zw.1, zw.2)) ?_
      fun z => ?_
    · have h1 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          isPairBitsUnary zw.1) (encPair encBits encBits) encBool :=
        (computableInPolyTime_isPairBitsUnary.comp
          (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O
      have hunf : ComputableInPolyTime (fun zw : List Bool × List Bool => unframe zw.1)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encBits)
      have h2 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (zw.2.length = pA.eval (unframe zw.1).length))
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unary_eval pA).comp
            (ComputableInPolyTime.length_bits.comp hunf))).computableInPolyTimeWithOracle O
      exact oracle_bool_and (oracle_bool_and h1 h2)
        (hVA.preprocess (hunf.prod (ComputableInPolyTime.snd encBits encBits)))
    · simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, encBits_apply]
      constructor
      · rintro ⟨hvalid, hAc⟩
        obtain ⟨w, hw, hVw⟩ := (hLA (unframe z)).mp hAc
        have hunf_le : (unframe z).length ≤ z.length := by
          obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
          have hfl : (frame x).length = 2 * x.length + 1 := by
            simp [frame, List.length_flatMap]; omega
          simp only [encPair_apply, encBits_apply, unframe_frame_append, List.length_append, hfl]
          omega
        exact ⟨w, hw.le.trans (pA.eval_mono hunf_le), ⟨hvalid, hw⟩, hVw⟩
      · rintro ⟨w, -, ⟨hvalid, hw⟩, hVw⟩
        exact ⟨hvalid, (hLA (unframe z)).mpr ⟨w, hw, hVw⟩⟩

/-- If a `coNP^O`-complete set `A` has an optimal proof system `f`, then its canonical pair
`canonicalPair f` is complete for `DisjNP^O`. -/
theorem canonicalPair_disjNPComplete (hAcomp : coNPCompleteWithOracle O encBits A)
    {f : ProofSystemWithOracle O encBits A} (hf : f.IsOptimal) :
    DisjNPCompleteWithOracle O encBits (canonicalPair f) := by
  refine ⟨canonicalPair_mem_DisjNPWithOracle hAcomp.1 f, fun P hP => ?_⟩
  obtain ⟨hPyes, hPno⟩ := hP
  have hPno_coNP : P.noᶜ ∈ coNPWithOracle O encBits := by
    rw [mem_coNPWithOracle, compl_compl]
    exact hPno
  obtain ⟨r, hr, hrmem⟩ := hAcomp.2 encBits P.noᶜ hPno_coNP
  obtain ⟨pX, VX, hVX, hLX⟩ := hPyes
  let gFun : List Bool → List Bool := fun z =>
    match z with
    | false :: u =>
      if decide ((dropFrame u).length = pX.eval (unframe u).length) &&
          VX (unframe u, dropFrame u) then
        r (unframe u)
      else
        f.toFun []
    | true :: w => f.toFun w
    | [] => f.toFun []
  have hgComp : ComputableInPolyTimeWithOracle O gFun encBits encBits := by
    have hnil : ComputableInPolyTimeWithOracle O (fun z : List Bool => decide (z = []))
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => decide (z = []))
        encBits encBool).computableInPolyTimeWithOracle O
    have hhead : ComputableInPolyTimeWithOracle O (fun z : List Bool => z.headD true)
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => z.headD true)
        encBits encBool).computableInPolyTimeWithOracle O
    have htail : ComputableInPolyTime (fun z : List Bool => z.tail) encBits encBits := by fun_prop
    have hunf : ComputableInPolyTime (fun z : List Bool => unframe z.tail) encBits encBits :=
      ComputableInPolyTime.unframe.comp htail
    have hdrop : ComputableInPolyTime (fun z : List Bool => dropFrame z.tail) encBits encBits :=
      ComputableInPolyTime.dropFrame.comp htail
    have hlen : ComputableInPolyTimeWithOracle O
        (fun z : List Bool => decide ((dropFrame z.tail).length = pX.eval (unframe z.tail).length))
        encBits encBool :=
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hdrop)
        ((ComputableInPolyTime.unary_eval pX).comp
          (ComputableInPolyTime.length_bits.comp hunf))).computableInPolyTimeWithOracle O
    have hcond := oracle_bool_and hlen (hVX.preprocess (hunf.prod hdrop))
    have hfalseBranch := oracle_ite hcond (hr.preprocess hunf) (oracle_const (f.toFun []))
    have htrueBranch := f.computable.preprocess htail
    refine oracle_of_eq (oracle_ite hnil (oracle_const (f.toFun []))
      (oracle_ite hhead htrueBranch hfalseBranch)) fun z => ?_
    cases z with
    | nil => simp [gFun]
    | cons b u =>
      cases b
      · by_cases h1 : (dropFrame u).length = pX.eval (unframe u).length <;> simp [gFun, h1]
      · simp [gFun]
  have hgRange : Set.range gFun = A := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨z, rfl⟩
      cases z with
      | nil => exact f.mem []
      | cons b u =>
        cases b
        · dsimp only [gFun]
          split_ifs with h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hx : unframe u ∈ P.yes := (hLX (unframe u)).mpr ⟨dropFrame u, h.1, h.2⟩
            have hnotno : unframe u ∈ P.noᶜ := Set.disjoint_left.mp P.disjoint hx
            exact (hrmem (unframe u)).mp hnotno
          · exact f.mem []
        · exact f.mem u
    · obtain ⟨w, hw⟩ := f.exists_eq ha
      exact ⟨true :: w, hw⟩
  let g : ProofSystemWithOracle O encBits A := ⟨gFun, hgComp, hgRange⟩
  obtain ⟨q, hq⟩ := hf g
  let mPoly : Polynomial ℕ := q.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + pX)
  have hmComp : ComputableInPolyTime (fun x : List Bool => mPoly.eval x.length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_eval mPoly).comp ComputableInPolyTime.length_bits
  have hredComp : ComputableInPolyTimeWithOracle O
      (fun x : List Bool => encPair encBits encUnary (r x, mPoly.eval x.length))
      encBits encBits :=
    (hr.prod (hmComp.computableInPolyTimeWithOracle O)).map
      (ComputableInPolyTime.of_eq fun _ => rfl)
  refine ⟨fun x => encPair encBits encUnary (r x, mPoly.eval x.length), hredComp, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hVw⟩ := (hLX x).mp hx
    simp only [encBits_apply] at hw
    let z : List Bool := false :: (frame x ++ w)
    have hgz : g.toFun z = r x := by
      simp [g, gFun, z, unframe_frame_append, dropFrame_frame_append, hw, hVw]
    obtain ⟨π, hπeq, hπlen⟩ := hq z
    refine ⟨r x, mPoly.eval x.length, rfl, π, ?_, hπeq.trans hgz⟩
    have hzlen : z.length = 2 * x.length + 2 + pX.eval x.length := by
      have hfl : (frame x).length = 2 * x.length + 1 := by
        simp [frame, List.length_flatMap]; omega
      simp only [z, List.length_cons, List.length_append, hfl, hw]
      omega
    have hmeval : mPoly.eval x.length = q.eval z.length := by
      rw [hzlen]
      simp [mPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul]
    exact hmeval ▸ hπlen
  · intro x hx
    refine ⟨r x, mPoly.eval x.length, rfl, ?_⟩
    intro hrA
    have hnotno : x ∈ P.noᶜ := (hrmem x).mpr hrA
    exact hnotno hx

/-- The existence of an optimal propositional proof system relative to `O` implies the existence
of a complete disjoint `NP^O`-pair. -/
theorem hasCompleteDisjNPWithOracle_of_hasOptimalPPS {O : Set (List Bool)}
    (h : HasOptimalPPSWithOracle O) : HasCompleteDisjNPWithOracle O :=
  let ⟨_, hAcomp, f, hf⟩ := h
  ⟨canonicalPair f, canonicalPair_disjNPComplete hAcomp hf⟩

end CanonicalPair

end CslibFrontier.Computability.Complexity.ProofSystem
