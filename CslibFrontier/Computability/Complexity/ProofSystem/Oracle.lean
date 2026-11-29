module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Relativized Proof Systems, Optimality, and Disjoint NP-Pairs

This module develops relativized Cook–Reckhow proof systems, simulation and P-simulation
preorders, optimality and P-optimality, closure of optimal and P-optimal proof systems under
relativized polynomial-time many-one reductions, and relativized disjoint NP-pairs together with
pair many-one reducibility.

## Main definitions

* `CslibFrontier.Complexity.coNPWithOracle`: complements of languages in `NPWithOracle`.
* `CslibFrontier.Complexity.PolyTimeReducibleWithOracle`,
  `CslibFrontier.Complexity.PolyTimeHardWithOracle`,
  `CslibFrontier.Complexity.PolyTimeCompleteWithOracle`: relativized polynomial-time many-one
  reducibility, hardness, and completeness.
* `CslibFrontier.Complexity.DisjNPWithOracle`, `CslibFrontier.Complexity.PairReducibleWithOracle`,
  `CslibFrontier.Complexity.LangReducibleToPairWithOracle`,
  `CslibFrontier.Complexity.PairHardForNPInterCoNPWithOracle`,
  `CslibFrontier.Complexity.DisjNPHardWithOracle`,
  `CslibFrontier.Complexity.DisjNPCompleteWithOracle`: relativized disjoint NP-pairs and pair
  many-one reducibility.
* `CslibFrontier.Complexity.ProofSystemWithOracle`: total polynomial-time oracle-computable proof
  systems onto a target set, with `Simulates`, `PSimulates`, `IsOptimal`, `IsPOptimal`, and
  `ofVerifier`.
* `CslibFrontier.Complexity.HasOptimalProofSystemWithOracle`,
  `CslibFrontier.Complexity.HasPOptimalProofSystemWithOracle`: existence of optimal and P-optimal
  proof systems relative to an oracle.

## Main results

* `CslibFrontier.Complexity.hasPOptimalProofSystemWithOracle_of_reducible`,
  `CslibFrontier.Complexity.hasOptimalProofSystemWithOracle_of_reducible`: closure of P-optimal
  and optimal proof systems under relativized polynomial-time many-one reductions.
* `CslibFrontier.Complexity.forall_hasPOptimal_of_npComplete`,
  `CslibFrontier.Complexity.forall_hasOptimal_of_npComplete`: if an `NP^O`-complete language has a
  P-optimal (respectively, optimal) proof system, then every nonempty language in `NP^O` has one.
* `CslibFrontier.Complexity.not_exists_disjNPComplete_of_not_hard`,
  `CslibFrontier.Complexity.not_exists_npInterCoNPComplete_of_not_hard`: absence of a disjoint
  `NP^O`-pair hard for `NP^O ∩ coNP^O` rules out both complete disjoint `NP^O`-pairs and complete
  `NP^O ∩ coNP^O` languages.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Relativized coNP and many-one reductions -/

/-- Complements of languages in `NPWithOracle O enc`. -/
def coNPWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle O enc}

theorem mem_coNPWithOracle {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ coNPWithOracle O enc ↔ Lᶜ ∈ NPWithOracle O enc := Iff.rfl

/-- Relativized polynomial-time many-one reducibility `A ≤_m^{p,O} B`. -/
def PolyTimeReducibleWithOracle (O : Set (List Bool)) {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ManyOneReducibleBy (ComputableInPolyTimeWithOracle O · encA encB) A B

theorem polyTimeReducibleWithOracle_iff {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β} :
    PolyTimeReducibleWithOracle O encA encB A B ↔
      ∃ f : α → β, ComputableInPolyTimeWithOracle O f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B :=
  Iff.rfl

theorem polyTimeReducibleWithOracle_refl (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (A : Set α) :
    PolyTimeReducibleWithOracle O enc enc A A :=
  ⟨id, ComputableInPolyTime.id'.computableInPolyTimeWithOracle O, fun _ => Iff.rfl⟩

theorem PolyTimeReducibleWithOracle.trans {O : Set (List Bool)} {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyTimeReducibleWithOracle O encA encB A B)
    (hBC : PolyTimeReducibleWithOracle O encB encC B C) :
    PolyTimeReducibleWithOracle O encA encC A C := by
  obtain ⟨f, hf, hfAB⟩ := hAB
  obtain ⟨g, hg, hgBC⟩ := hBC
  exact ⟨fun a => g (f a), hg.comp hf, fun a => (hfAB a).trans (hgBC (f a))⟩

/-- `B` is `≤_m^{p,O}`-hard for a class `𝒞` of binary languages. -/
def PolyTimeHardWithOracle (O : Set (List Bool)) (𝒞 : Set (Set (List Bool)))
    (B : Set (List Bool)) : Prop :=
  ∀ A ∈ 𝒞, PolyTimeReducibleWithOracle O encBits encBits A B

/-- `B` is `≤_m^{p,O}`-complete for a class `𝒞` of binary languages. -/
def PolyTimeCompleteWithOracle (O : Set (List Bool)) (𝒞 : Set (Set (List Bool)))
    (B : Set (List Bool)) : Prop :=
  B ∈ 𝒞 ∧ PolyTimeHardWithOracle O 𝒞 B

theorem polyTimeHardWithOracle_iff {O : Set (List Bool)} {𝒞 : Set (Set (List Bool))}
    {B : Set (List Bool)} :
    PolyTimeHardWithOracle O 𝒞 B ↔ ∀ A ∈ 𝒞, PolyTimeReducibleWithOracle O encBits encBits A B :=
  Iff.rfl

theorem polyTimeCompleteWithOracle_iff {O : Set (List Bool)} {𝒞 : Set (Set (List Bool))}
    {B : Set (List Bool)} :
    PolyTimeCompleteWithOracle O 𝒞 B ↔ B ∈ 𝒞 ∧ PolyTimeHardWithOracle O 𝒞 B :=
  Iff.rfl

/-! ### Disjoint `NP^O`-pairs and pair reducibility -/

/-- The class `DisjNP^O` of disjoint `NP^O`-pairs over binary strings. -/
def DisjNPWithOracle (O : Set (List Bool)) : Set (Set (List Bool) × Set (List Bool)) :=
  {P | P.1 ∈ NPWithOracle O encBits ∧ P.2 ∈ NPWithOracle O encBits ∧ Disjoint P.1 P.2}

/-- Relativized polynomial-time many-one reducibility between disjoint pairs. -/
def PairReducibleWithOracle (O : Set (List Bool))
    (P' P : Set (List Bool) × Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool,
    ComputableInPolyTimeWithOracle O f encBits encBits ∧
      (∀ x ∈ P'.1, f x ∈ P.1) ∧ (∀ x ∈ P'.2, f x ∈ P.2)

/-- Reduction of a language `A'` to a disjoint pair `P`: `(A', A'ᶜ)` reduces to `P`. -/
def LangReducibleToPairWithOracle (O : Set (List Bool)) (A' : Set (List Bool))
    (P : Set (List Bool) × Set (List Bool)) : Prop :=
  PairReducibleWithOracle O (A', A'ᶜ) P

/-- A pair `P` is `≤_m^{p,O}`-hard for `NP^O ∩ coNP^O`. -/
def PairHardForNPInterCoNPWithOracle (O : Set (List Bool))
    (P : Set (List Bool) × Set (List Bool)) : Prop :=
  ∀ A' ∈ NPWithOracle O encBits ∩ coNPWithOracle O encBits,
    LangReducibleToPairWithOracle O A' P

/-- A pair `P` is `≤_m^{pp,O}`-hard for `DisjNP^O`. -/
def DisjNPHardWithOracle (O : Set (List Bool))
    (P : Set (List Bool) × Set (List Bool)) : Prop :=
  ∀ P' ∈ DisjNPWithOracle O, PairReducibleWithOracle O P' P

/-- A pair `P` is `≤_m^{pp,O}`-complete for `DisjNP^O`. -/
def DisjNPCompleteWithOracle (O : Set (List Bool))
    (P : Set (List Bool) × Set (List Bool)) : Prop :=
  P ∈ DisjNPWithOracle O ∧ DisjNPHardWithOracle O P

theorem mem_disjNPWithOracle {O : Set (List Bool)} {P : Set (List Bool) × Set (List Bool)} :
    P ∈ DisjNPWithOracle O ↔
      P.1 ∈ NPWithOracle O encBits ∧ P.2 ∈ NPWithOracle O encBits ∧ Disjoint P.1 P.2 :=
  Iff.rfl

theorem pairReducibleWithOracle_iff {O : Set (List Bool)}
    {P' P : Set (List Bool) × Set (List Bool)} :
    PairReducibleWithOracle O P' P ↔
      ∃ f : List Bool → List Bool,
        ComputableInPolyTimeWithOracle O f encBits encBits ∧
          (∀ x ∈ P'.1, f x ∈ P.1) ∧ (∀ x ∈ P'.2, f x ∈ P.2) :=
  Iff.rfl

theorem langReducibleToPairWithOracle_iff {O : Set (List Bool)} {A' : Set (List Bool)}
    {P : Set (List Bool) × Set (List Bool)} :
    LangReducibleToPairWithOracle O A' P ↔ PairReducibleWithOracle O (A', A'ᶜ) P :=
  Iff.rfl

theorem pairHardForNPInterCoNPWithOracle_iff {O : Set (List Bool)}
    {P : Set (List Bool) × Set (List Bool)} :
    PairHardForNPInterCoNPWithOracle O P ↔
      ∀ A' ∈ NPWithOracle O encBits ∩ coNPWithOracle O encBits,
        LangReducibleToPairWithOracle O A' P :=
  Iff.rfl

/-- If `DisjNP^O` contains no pair `≤_m^{p,O}`-hard for `NP^O ∩ coNP^O`, then `DisjNP^O` contains
no `≤_m^{pp,O}`-complete pair. -/
theorem not_exists_disjNPComplete_of_not_hard {O : Set (List Bool)}
    (h : ¬∃ P ∈ DisjNPWithOracle O, PairHardForNPInterCoNPWithOracle O P) :
    ¬∃ P, DisjNPCompleteWithOracle O P := by
  rintro ⟨P, hP_mem, hP_hard⟩
  refine h ⟨P, hP_mem, fun A' hA' => ?_⟩
  exact hP_hard (A', A'ᶜ) ⟨hA'.1, hA'.2, disjoint_compl_right⟩

/-- If `DisjNP^O` contains no pair `≤_m^{p,O}`-hard for `NP^O ∩ coNP^O`, then `NP^O ∩ coNP^O`
contains no `≤_m^{p,O}`-complete language. -/
theorem not_exists_npInterCoNPComplete_of_not_hard {O : Set (List Bool)}
    (h : ¬∃ P ∈ DisjNPWithOracle O, PairHardForNPInterCoNPWithOracle O P) :
    ¬∃ L, PolyTimeCompleteWithOracle O (NPWithOracle O encBits ∩ coNPWithOracle O encBits) L := by
  rintro ⟨L, hL_mem, hL_hard⟩
  refine h ⟨(L, Lᶜ), ⟨hL_mem.1, hL_mem.2, disjoint_compl_right⟩, fun A' hA' => ?_⟩
  obtain ⟨f, hf, hred⟩ := hL_hard A' hA'
  exact ⟨f, hf, fun x hx => (hred x).mp hx, fun x hx => fun hfx => hx ((hred x).mpr hfx)⟩

/-! ### Relativized Cook–Reckhow proof systems -/

/-- A total proof system for `L` relative to an oracle `O`: a function `List Bool → α` computable
in polynomial time with oracle `O` whose range equals `L`. -/
structure ProofSystemWithOracle (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (L : Set α) where
  /-- The proved member of `L` for each proof string. -/
  toFun : List Bool → α
  /-- Polynomial-time computability relative to `O`. -/
  computable : ComputableInPolyTimeWithOracle O toFun encBits enc
  /-- Exact range equals `L`. -/
  range_eq : Set.range toFun = L

namespace ProofSystemWithOracle

variable {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α}

instance : CoeFun (ProofSystemWithOracle O enc L) fun _ => List Bool → α := ⟨toFun⟩

/-- Soundness: every proof string proves a member of `L`. -/
theorem mem (P : ProofSystemWithOracle O enc L) (π : List Bool) : P π ∈ L :=
  P.range_eq.subset ⟨π, rfl⟩

/-- Completeness: every member of `L` admits a proof string. -/
theorem exists_eq (P : ProofSystemWithOracle O enc L) {a : α} (ha : a ∈ L) : ∃ π, P π = a :=
  P.range_eq.symm.subset ha

/-- Any language admitting a total proof system is nonempty. -/
theorem nonempty (P : ProofSystemWithOracle O enc L) : L.Nonempty := ⟨P [], P.mem []⟩

/-- `Q` simulates `P` when every proof for `P` translates to a proof for `Q` of the same element
with at most polynomially bounded length. -/
def Simulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π, ∃ π', Q π' = P π ∧ π'.length ≤ p.eval π.length

/-- `Q` `P^O`-simulates `P` when there is a translator in `FP^O` mapping every `P`-proof to a
`Q`-proof of the same element. -/
def PSimulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ t : List Bool → List Bool,
    ComputableInPolyTimeWithOracle O t encBits encBits ∧ ∀ π, Q (t π) = P π

theorem pSimulates_iff {Q P : ProofSystemWithOracle O enc L} :
    Q.PSimulates P ↔
      ∃ t : List Bool → List Bool,
        ComputableInPolyTimeWithOracle O t encBits encBits ∧ ∀ π, Q (t π) = P π :=
  Iff.rfl

/-- `P^O`-simulation is equivalent to having an `FP^O` translator with an explicit polynomial
output-length bound. -/
theorem pSimulates_iff_exists_poly (Q P : ProofSystemWithOracle O enc L) :
    Q.PSimulates P ↔
      ∃ (t : List Bool → List Bool) (p : Polynomial ℕ),
        ComputableInPolyTimeWithOracle O t encBits encBits ∧
          ∀ π, (t π).length ≤ p.eval π.length ∧ Q (t π) = P π := by
  constructor
  · rintro ⟨t, ht, hQt⟩
    obtain ⟨c, d, hlen⟩ := ht.polyBounded_length.exists_le
    refine ⟨t, Polynomial.C c * (Polynomial.X + 1) ^ d, ht, fun π => ⟨?_, hQt π⟩⟩
    simpa [encBits] using hlen π
  · rintro ⟨t, _, ht, htp⟩
    exact ⟨t, ht, fun π => (htp π).2⟩

/-- `P^O`-simulation implies simulation. -/
theorem PSimulates.simulates {Q P : ProofSystemWithOracle O enc L} (h : Q.PSimulates P) :
    Q.Simulates P := by
  obtain ⟨t, p, -, htp⟩ := (pSimulates_iff_exists_poly Q P).mp h
  exact ⟨p, fun π => ⟨t π, (htp π).2, (htp π).1⟩⟩

/-- Reflexivity of `PSimulates`. -/
theorem PSimulates.refl (P : ProofSystemWithOracle O enc L) : P.PSimulates P :=
  ⟨id, ComputableInPolyTime.id'.computableInPolyTimeWithOracle O, fun _ => rfl⟩

/-- Transitivity of `PSimulates`. -/
theorem PSimulates.trans {R Q P : ProofSystemWithOracle O enc L}
    (hRQ : R.PSimulates Q) (hQP : Q.PSimulates P) : R.PSimulates P := by
  obtain ⟨t₁, ht₁, h1⟩ := hRQ
  obtain ⟨t₂, ht₂, h2⟩ := hQP
  exact ⟨fun π => t₁ (t₂ π), ht₁.comp ht₂, fun π => (h1 (t₂ π)).trans (h2 π)⟩

/-- `Q` is an optimal proof system for `L` relative to `O`. -/
def IsOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.Simulates P

/-- `Q` is a `P^O`-optimal proof system for `L`. -/
def IsPOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.PSimulates P

theorem isPOptimal_iff {Q : ProofSystemWithOracle O enc L} :
    Q.IsPOptimal ↔ ∀ P : ProofSystemWithOracle O enc L, Q.PSimulates P := Iff.rfl

theorem IsPOptimal.isOptimal {Q : ProofSystemWithOracle O enc L} (h : Q.IsPOptimal) :
    Q.IsOptimal := fun P => (h P).simulates

/-- Construct a proof system relative to `O` from an `NP^O` verifier and a fixed witness `a₀ ∈ L`.
-/
def ofVerifier (D : Decoder enc) {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encPair enc encBits) encBool)
    (hVL : IsVerifier enc p V L) {a₀ : α} (ha₀ : a₀ ∈ L) : ProofSystemWithOracle O enc L where
  toFun π :=
    let x := D.decode (unframe π)
    let w := dropFrame π
    if V (x, w) && decide (w.length = p.eval (enc x).length) then x else a₀
  computable := by
    obtain ⟨_, _, hD⟩ := D.computable
    have hx : ComputableInPolyTime (fun π => D.decode (unframe π)) encBits enc :=
      hD.computableInPolyTime.comp ComputableInPolyTime.unframe
    have hw : ComputableInPolyTime dropFrame encBits encBits := ComputableInPolyTime.dropFrame
    have hVxw : ComputableInPolyTimeWithOracle O
        (fun π => V (D.decode (unframe π), dropFrame π)) encBits encBool :=
      hV.preprocess (hx.prod hw)
    have hlen : ComputableInPolyTime
        (fun π => decide ((dropFrame π).length = p.eval (enc (D.decode (unframe π))).length))
        encBits encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hw)
        ((ComputableInPolyTime.unary_eval p).comp
          ((ComputableInPolyTime.encoding_length enc).comp hx))
    have hboth : ComputableInPolyTimeWithOracle O
        (fun π => (V (D.decode (unframe π), dropFrame π),
          (decide ((dropFrame π).length = p.eval (enc (D.decode (unframe π))).length),
            D.decode (unframe π))))
        encBits (encPair encBool (encPair encBool enc)) :=
      hVxw.prod ((hlen.prod hx).computableInPolyTimeWithOracle O)
    refine hboth.map (g := fun t : Bool × Bool × α => if t.1 && t.2.1 then t.2.2 else a₀) ?_
    exact ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const a₀)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact (hVL _).2 ⟨dropFrame π, hc.2, hc.1⟩
      · exact ha₀
    · obtain ⟨w, hw, hVw⟩ := (hVL a).1 ha
      refine ⟨frame (enc a) ++ w, ?_⟩
      dsimp only
      rw [unframe_frame_append, D.decode_enc, dropFrame_frame_append, hVw, hw]
      simp

end ProofSystemWithOracle

/-- `L` admits an optimal proof system relative to `O`. -/
def HasOptimalProofSystemWithOracle (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsOptimal

/-- `L` admits a `P^O`-optimal proof system. -/
def HasPOptimalProofSystemWithOracle (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsPOptimal

theorem hasPOptimalProofSystemWithOracle_iff {O : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {L : Set α} :
    HasPOptimalProofSystemWithOracle O enc L ↔ ∃ Q : ProofSystemWithOracle O enc L, Q.IsPOptimal :=
  Iff.rfl

/-! ### Closure of optimal and P-optimal proof systems under many-one reductions -/

private def combineProofSystem {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {r : β → α} (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hBA : ∀ b, b ∈ B ↔ r b ∈ A)
    (g : ProofSystemWithOracle O encA A) (f : ProofSystemWithOracle O encB B) :
    ProofSystemWithOracle O encA A where
  toFun u :=
    match u with
    | [] => g []
    | false :: v => r (f v)
    | true :: v => g v
  computable := by
    have hrf : ComputableInPolyTimeWithOracle O (fun u : List Bool => r (f u.tail))
        encBits encA :=
      (hr.comp f.computable).preprocess ComputableInPolyTime.bitsTail
    have hgv : ComputableInPolyTimeWithOracle O (fun u : List Bool => g u.tail)
        encBits encA :=
      g.computable.preprocess ComputableInPolyTime.bitsTail
    have hpair : ComputableInPolyTimeWithOracle O
        (fun u : List Bool => (r (f u.tail), g u.tail)) encBits (encPair encA encA) :=
      hrf.prod hgv
    have hfn : (fun u : List Bool =>
        match u with
        | [] => g []
        | false :: v => r (f v)
        | true :: v => g v) =
        (fun u : List Bool =>
          match u with
          | [] => g []
          | false :: _ => (r (f u.tail), g u.tail).1
          | true :: _ => (r (f u.tail), g u.tail).2) := by
      funext u
      rcases u with _ | ⟨_ | _, _⟩ <;> rfl
    rw [hfn]
    refine hpair.map_with (g := fun u p =>
      match u with
      | [] => g []
      | false :: _ => p.1
      | true :: _ => p.2) ?_
    have hisEmpty : ComputableInPolyTime (fun x : List Bool × (α × α) => x.1.isEmpty)
        (encPair encBits (encPair encA encA)) encBool :=
      ComputableInPolyTime.bitsIsEmpty.comp (ComputableInPolyTime.fst _ _)
    have hhead : ComputableInPolyTime (fun x : List Bool × (α × α) => x.1.headD false)
        (encPair encBits (encPair encA encA)) encBool :=
      (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.fst _ _)
    refine (ComputableInPolyTime.ite hisEmpty (ComputableInPolyTime.const (g []))
      (ComputableInPolyTime.ite hhead
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))).of_enc_eq
      fun x => ?_
    rcases x with ⟨_ | ⟨_ | _, _⟩, _, _⟩ <;> rfl
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨u, rfl⟩
      rcases u with _ | ⟨_ | _, v⟩
      · exact g.mem []
      · exact (hBA (f v)).mp (f.mem v)
      · exact g.mem v
    · obtain ⟨v, hv⟩ := g.exists_eq ha
      exact ⟨true :: v, hv⟩

private def pullbackProofSystem {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (DB : Decoder encB) {r : β → α}
    (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hBA : ∀ b, b ∈ B ↔ r b ∈ A)
    (g : ProofSystemWithOracle O encA A) {b₀ : β} (hb₀ : b₀ ∈ B) :
    ProofSystemWithOracle O encB B where
  toFun π :=
    let x := DB.decode (unframe π)
    let w := dropFrame π
    if decide (encA (g w) = encA (r x)) then x else b₀
  computable := by
    obtain ⟨_, _, hD⟩ := DB.computable
    have hx : ComputableInPolyTime (fun π => DB.decode (unframe π)) encBits encB :=
      hD.computableInPolyTime.comp ComputableInPolyTime.unframe
    have hw : ComputableInPolyTime dropFrame encBits encBits := ComputableInPolyTime.dropFrame
    have hgw : ComputableInPolyTimeWithOracle O (fun π => g (dropFrame π)) encBits encA :=
      g.computable.preprocess hw
    have hrx : ComputableInPolyTimeWithOracle O
        (fun π => r (DB.decode (unframe π))) encBits encA :=
      hr.preprocess hx
    have htriple : ComputableInPolyTimeWithOracle O
        (fun π => ((g (dropFrame π), r (DB.decode (unframe π))), DB.decode (unframe π)))
        encBits (encPair (encPair encA encA) encB) :=
      (hgw.prod hrx).prod (hx.computableInPolyTimeWithOracle O)
    refine htriple.map (g := fun t : (α × α) × β =>
      if decide (encA t.1.1 = encA t.1.2) then t.2 else b₀) ?_
    have heq : ComputableInPolyTime
        (fun t : (α × α) × β => decide (encA t.1.1 = encA t.1.2))
        (encPair (encPair encA encA) encB) encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime encA encA encBits).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime encA encA encBits).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.ite heq (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const b₀)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · have heq : g (dropFrame π) = r (DB.decode (unframe π)) :=
          encA.injective (of_decide_eq_true h)
        exact (hBA _).mpr (heq ▸ g.mem _)
      · exact hb₀
    · obtain ⟨w, hw⟩ := g.exists_eq ((hBA b).mp hb)
      refine ⟨frame (encB b) ++ w, ?_⟩
      dsimp only
      rw [unframe_frame_append, DB.decode_enc, dropFrame_frame_append, hw]
      simp

/-- Closure of `P^O`-optimal proof systems under `≤_m^{p,O}`-reductions: if `A` has a
`P^O`-optimal proof system and `B ≤_m^{p,O} A` (with `B` nonempty and decodable encoding), then
`B` has a `P^O`-optimal proof system. -/
theorem hasPOptimalProofSystemWithOracle_of_reducible {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (DB : Decoder encB)
    {A : Set α} {B : Set β} (hBne : B.Nonempty)
    (hA : HasPOptimalProofSystemWithOracle O encA A)
    (hred : PolyTimeReducibleWithOracle O encB encA B A) :
    HasPOptimalProofSystemWithOracle O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨r, hr, hBA⟩ := hred
  obtain ⟨b₀, hb₀⟩ := hBne
  refine ⟨pullbackProofSystem DB hr hBA g hb₀, fun f => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hg (combineProofSystem hr hBA g f)
  refine ⟨fun v => frame (encB (f v)) ++ t (false :: v), ?_, fun v => ?_⟩
  · have hfv : ComputableInPolyTimeWithOracle O (fun v => frame (encB (f v))) encBits encBits :=
      f.computable.map (ComputableInPolyTime.frame.comp (ComputableInPolyTime.of_eq fun _ => rfl))
    have htv : ComputableInPolyTimeWithOracle O (fun v => t (false :: v)) encBits encBits :=
      ht.preprocess (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false])
        ComputableInPolyTime.id')
    exact (hfv.prod htv).map (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
  · change (if decide (encA (g (dropFrame (frame (encB (f v)) ++ t (false :: v)))) =
        encA (r (DB.decode (unframe (frame (encB (f v)) ++ t (false :: v)))))) then _ else _) = f v
    rw [unframe_frame_append, DB.decode_enc, dropFrame_frame_append]
    have hgv : g (t (false :: v)) = r (f v) := hgt (false :: v)
    rw [hgv]
    simp

/-- Closure of optimal proof systems under `≤_m^{p,O}`-reductions: if `A` has an optimal proof
system relative to `O` and `B ≤_m^{p,O} A` (with `B` nonempty and decodable encoding), then `B`
has an optimal proof system relative to `O`. -/
theorem hasOptimalProofSystemWithOracle_of_reducible {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (DB : Decoder encB)
    {A : Set α} {B : Set β} (hBne : B.Nonempty)
    (hA : HasOptimalProofSystemWithOracle O encA A)
    (hred : PolyTimeReducibleWithOracle O encB encA B A) :
    HasOptimalProofSystemWithOracle O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨r, hr, hBA⟩ := hred
  obtain ⟨b₀, hb₀⟩ := hBne
  refine ⟨pullbackProofSystem DB hr hBA g hb₀, fun f => ?_⟩
  obtain ⟨p, hp⟩ := hg (combineProofSystem hr hBA g f)
  obtain ⟨c, d, hflen⟩ := f.computable.polyBounded_length.exists_le
  refine ⟨Polynomial.C (2 * c) * (Polynomial.X + 1) ^ d + 1 + p.comp (Polynomial.X + 1),
    fun v => ?_⟩
  obtain ⟨w, hgw, hwlen⟩ := hp (false :: v)
  refine ⟨frame (encB (f v)) ++ w, ?_, ?_⟩
  · change (if decide (encA (g (dropFrame (frame (encB (f v)) ++ w))) =
        encA (r (DB.decode (unframe (frame (encB (f v)) ++ w))))) then _ else _) = f v
    rw [unframe_frame_append, DB.decode_enc, dropFrame_frame_append]
    have hgv : g w = r (f v) := hgw
    rw [hgv]
    simp
  · rw [List.length_append, length_frame]
    have hf1 : (encB (f v)).length ≤ c * (v.length + 1) ^ d := by
      simpa [encBits] using hflen v
    have hw1 : w.length ≤ p.eval (v.length + 1) := by
      simpa [List.length_cons] using hwlen
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    nlinarith

/-- If an `NP^O`-complete language has a `P^O`-optimal proof system, then every nonempty language
in `NP^O` has a `P^O`-optimal proof system. -/
theorem forall_hasPOptimal_of_npComplete {O : Set (List Bool)} {A : Set (List Bool)}
    (hcomp : PolyTimeCompleteWithOracle O (NPWithOracle O encBits) A)
    (hA : HasPOptimalProofSystemWithOracle O encBits A) :
    ∀ L ∈ NPWithOracle O encBits, L.Nonempty → HasPOptimalProofSystemWithOracle O encBits L :=
  fun L hL hLne => hasPOptimalProofSystemWithOracle_of_reducible Decoder.bits hLne hA (hcomp.2 L hL)

/-- If an `NP^O`-complete language has an optimal proof system relative to `O`, then every nonempty
language in `NP^O` has an optimal proof system relative to `O`. -/
theorem forall_hasOptimal_of_npComplete {O : Set (List Bool)} {A : Set (List Bool)}
    (hcomp : PolyTimeCompleteWithOracle O (NPWithOracle O encBits) A)
    (hA : HasOptimalProofSystemWithOracle O encBits A) :
    ∀ L ∈ NPWithOracle O encBits, L.Nonempty → HasOptimalProofSystemWithOracle O encBits L :=
  fun L hL hLne => hasOptimalProofSystemWithOracle_of_reducible Decoder.bits hLne hA (hcomp.2 L hL)

end CslibFrontier.Complexity
