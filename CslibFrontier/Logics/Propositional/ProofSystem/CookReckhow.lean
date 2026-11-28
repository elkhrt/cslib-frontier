/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Problems.Tautology
public import CslibFrontier.Logics.Propositional.Pigeonhole
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.ProofSystem.Exhaustive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Cook–Reckhow propositional proof systems and NP vs coNP

Abstract propositional proof systems formalize proof checking independently of any particular
deductive calculus. Building on the general functional proof-system framework
`Cslib.Complexity.ProofSystem` (polynomial-time computable functions from binary proof words onto a
target language) and the `coNP`-complete language `Cslib.Complexity.TAUTOLOGY` of quantifier-free
Boolean tautologies encoded by `Cslib.Complexity.encQBF`, this module develops:

1. **Total decoding of Boolean formulas and encoding invariance**: a total polynomial-time decoder
   `Cslib.Complexity.qbfDecoder` for `encQBF`, together with the equivalence between the
   fixed-alphabet bitstring formulations (`NP encBits = coNP encBits`, `P encBits = NP encBits`)
   and the encoding-polymorphic class equalities.
2. **Verifier-based proof systems and p-equivalence with functional proof systems**:
   `Cslib.Complexity.VerifierProofSystem` models a proof system as a polynomial-time binary
   predicate `check : α × List Bool → Bool` that is sound and complete for `L`. Bidirectional
   translations `ProofSystem.toVerifier` and `VerifierProofSystem.toProofSystem` preserve
   simulation, p-simulation, and polynomial boundedness, and form mutual inverses up to
   p-equivalence (`ProofSystem.toVerifier_toProofSystem_pEquiv`,
   `ProofSystem.toProofSystem_toVerifier_pEquiv`).
3. **Order-theoretic structure of p-simulation and optimality**: simulation and p-simulation
   equivalences (`ProofSystem.SimEquiv`, `ProofSystem.PEquiv`), disjoint combination
   `ProofSystem.join` acting as a binary supremum (join) under both `Simulates` and `PSimulates`,
   pushforward transport `ProofSystem.map` along surjective polynomial-time maps, and optimal /
   p-optimal proof systems (`ProofSystem.IsOptimal`, `ProofSystem.IsPOptimal`), including the fact
   that every polynomially bounded proof system is optimal.
4. **Propositional proof systems and the Cook–Reckhow characterization of `NP = coNP`**:
   specializing to `TAUTOLOGY` (`Cslib.Logic.PL.ProofSystem.PropositionalProofSystem`), proving
   non-vacuity and concrete tautology / non-tautology witnesses (including the negated pigeonhole
   principle family `negPigeonholeQBF m n`, which lies in `TAUTOLOGY` iff `n < m`), unconditional
   existence of propositional proof systems via exhaustive search, and the full Cook–Reckhow
   equivalences:
   - `NP = coNP` iff there exists a polynomially bounded propositional proof system for `TAUTOLOGY`
     (in both functional and verifier formulations, and for both encoding-polymorphic and
     fixed-alphabet `encBits` class equalities);
   - fixed-system dichotomy and universal `coNP` characterization;
   - equivalence between polynomial boundedness for `TAUTOLOGY` proof systems and `UNSAT`
     refutation systems;
   - collapse of the existence question to any optimal propositional proof system;
   - superpolynomial lower bounds against all propositional proof systems imply `P ≠ NP`
     (`TAUTOLOGY ∉ P encQBF`, `SAT ∉ P encCNF`, and `P encBits ≠ NP encBits`).

## Main definitions

* `Cslib.Complexity.qbfDecoder`: total polynomial-time decoder for `Cslib.Complexity.encQBF`.
* `Cslib.Complexity.VerifierProofSystem`: verifier-based (relational) proof systems, with
  `PolynomiallyBounded`, `Simulates`, `PSimulates`, `PEquiv`, and `toProofSystem`.
* `Cslib.Complexity.ProofSystem.SimEquiv`, `Cslib.Complexity.ProofSystem.PEquiv`:
  mutual simulation and mutual p-simulation equivalences.
* `Cslib.Complexity.ProofSystem.join`: disjoint union of two proof systems (binary join in the
  simulation and p-simulation preorders).
* `Cslib.Complexity.ProofSystem.map`: pushforward of a proof system along a surjective
  polynomial-time map.
* `Cslib.Complexity.ProofSystem.IsOptimal`, `Cslib.Complexity.ProofSystem.IsPOptimal`:
  optimal and p-optimal proof systems.
* `Cslib.Logic.PL.ProofSystem.PropositionalProofSystem`,
  `Cslib.Logic.PL.ProofSystem.PropositionalVerifierProofSystem`: proof systems for `TAUTOLOGY`.
* `Cslib.Logic.PL.ProofSystem.negPigeonholeQBF`: negated pigeonhole principle formulas in `QBF ℕ`.

## Main results

* `Cslib.Complexity.ProofSystem.toVerifier_toProofSystem_pEquiv`,
  `Cslib.Complexity.ProofSystem.toProofSystem_toVerifier_pEquiv`: functional and
  verifier-based proof systems coincide up to p-equivalence.
* `Cslib.Complexity.ProofSystem.psimulates_join_iff`,
  `Cslib.Complexity.ProofSystem.simulates_join_iff`: `join` is the least upper bound under
  p-simulation and simulation.
* `Cslib.Complexity.ProofSystem.PolynomiallyBounded.isOptimal`: every polynomially bounded proof
  system is optimal.
* `Cslib.Logic.PL.ProofSystem.negPigeonholeQBF_mem_TAUTOLOGY_iff`: `¬PHP^m_n ∈ TAUTOLOGY ↔ n < m`.
* `Cslib.Logic.PL.ProofSystem.nonempty_propositionalProofSystem`: `TAUTOLOGY` unconditionally
  admits a propositional proof system.
* `Cslib.Logic.PL.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY`,
  `Cslib.Logic.PL.ProofSystem.NP_encBits_eq_coNP_encBits_iff_exists_polynomiallyBounded_TAUTOLOGY`,
  `Cslib.Logic.PL.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded_verifier_TAUTOLOGY`:
  the Cook–Reckhow equivalence for propositional tautologies.
* `Cslib.Logic.PL.ProofSystem.optimal_TAUTOLOGY_polynomiallyBounded_iff_NP_eq_coNP`: an optimal
  propositional proof system is polynomially bounded iff `NP = coNP`.
* `Cslib.Logic.PL.ProofSystem.P_ne_NP_of_not_exists_polynomiallyBounded_TAUTOLOGY`: superpolynomial
  proof-size lower bounds for all propositional proof systems imply `P ≠ NP`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Total decoder for Boolean formulas and encoding invariance -/

/-- Total polynomial-time decoder for `encQBF`, inverting `encQBF` on valid formula encodings and
mapping malformed words to `QBF.bot`. -/
noncomputable def qbfDecoder : Decoder encQBF where
  decode := TQBF.decodeQBF
  decode_enc := TQBF.decodeQBF_encQBF
  computable := TQBF.decodeQBF_pt.exists_degree

/-- The empty word encodes no formula, so `qbfDecoder` maps it to `QBF.bot`. -/
theorem qbfDecoder_decode_nil : qbfDecoder.decode [] = QBF.bot := by
  change TQBF.decodeQBF [] = QBF.bot
  unfold TQBF.decodeQBF
  split_ifs with h
  · obtain ⟨φ, hφ⟩ := h
    have hlen := three_mul_length_tokens_le φ
    have hpos : 0 < φ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil φ)
    rw [hφ] at hlen
    simp only [List.length_nil] at hlen
    omega
  · rfl

/-- If `P = NP` at a given encoding, then `NP = coNP` at that encoding since `P` is closed under
complement. -/
theorem NP_eq_coNP_of_P_eq_NP {α : Type} {enc : α ↪ List Bool} (h : P enc = NP enc) :
    NP enc = coNP enc := by
  refine Set.Subset.antisymm (fun A hA => P_subset_coNP (h ▸ hA)) (fun A hA => ?_)
  have hAc : Aᶜ ∈ P enc := h ▸ hA
  have hAcc : Aᶜᶜ ∈ P enc := compl_mem_P hAc
  rw [compl_compl] at hAcc
  exact h ▸ hAcc

/-- `NP = coNP` on binary words (`encBits`) holds if and only if `NP = coNP` for every instance
type and encoding. -/
theorem NP_encBits_eq_coNP_encBits_iff :
    NP encBits = coNP encBits ↔ ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC := by
  refine ⟨fun h => ?_, fun h => h encBits⟩
  rw [NP_eq_coNP_iff_coNP_subset_NP]
  have himg : encCNF '' SAT ∈ coNP encBits := h ▸ image_SAT_mem_NP
  have hred : PolyTimeReducible encCNF encBits UNSAT (encCNF '' SAT)ᶜ :=
    ⟨encCNF, ComputableInPolyTime.of_eq fun _ => rfl, fun φ => by
      simp only [mem_UNSAT, Set.mem_compl_iff, encCNF.injective.mem_set_image, mem_SAT]⟩
  have hUNSAT : UNSAT ∈ NP encCNF := hred.mem_NP himg
  intro γ encC A hA
  exact (CookLevin.UNSAT_coNPComplete.2 encC A hA).mem_NP hUNSAT

/-- `P = NP` on binary words (`encBits`) holds if and only if `P = NP` for every instance type and
encoding. -/
theorem P_encBits_eq_NP_encBits_iff :
    P encBits = NP encBits ↔ ∀ {γ : Type} (encC : γ ↪ List Bool), P encC = NP encC := by
  refine ⟨fun h => ?_, fun h => h encBits⟩
  have himg : encCNF '' SAT ∈ P encBits := h ▸ image_SAT_mem_NP
  have hred : PolyTimeReducible encCNF encBits SAT (encCNF '' SAT) :=
    ⟨encCNF, ComputableInPolyTime.of_eq fun _ => rfl, fun φ =>
      encCNF.injective.mem_set_image.symm⟩
  exact fun {γ} encC => CookLevin.SAT_npComplete.mem_P_iff.mp (hred.mem_P himg) encC

/-! ### Verifier-based proof systems -/

/-- A **verifier-based proof system** for `L : Set α` encoded by `enc : α ↪ List Bool`: a
polynomial-time binary predicate `check (a, π)` deciding whether the word `π` is a valid proof of
`a`, which is sound (only members of `L` have accepted proofs) and complete (every member of `L`
has an accepted proof). -/
structure VerifierProofSystem {α : Type} (enc : α ↪ List Bool) (L : Set α) where
  /-- The polynomial-time proof-verification predicate on `(statement, proof)` pairs. -/
  check : α × List Bool → Bool
  /-- Verification runs in time polynomial in the encoded statement and proof. -/
  computable : ComputableInPolyTime check (encPair enc encBits) encBool
  /-- Soundness: an accepted proof certifies membership in `L`. -/
  sound : ∀ a π, check (a, π) = true → a ∈ L
  /-- Completeness: every member of `L` admits an accepted proof. -/
  complete : ∀ a ∈ L, ∃ π, check (a, π) = true

namespace VerifierProofSystem

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- A verifier-based proof system `V` is **polynomially bounded** when every `a ∈ L` has an
accepted proof of length at most `p (enc a).length` for a fixed polynomial `p`. -/
@[expose] def PolynomiallyBounded (V : VerifierProofSystem enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ a ∈ L, ∃ π, V.check (a, π) = true ∧ π.length ≤ p.eval (enc a).length

/-- `W` **simulates** `V` when every `V`-proof `π` of `a` can be replaced by a `W`-proof of `a` of
length polynomially bounded in `(enc a).length + π.length`. -/
@[expose] def Simulates (W V : VerifierProofSystem enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ a π, V.check (a, π) = true →
    ∃ π', W.check (a, π') = true ∧ π'.length ≤ p.eval ((enc a).length + π.length)

/-- `W` **p-simulates** `V` when a polynomial-time translator maps each valid `(a, π)` pair for `V`
to a valid `W`-proof of `a`. -/
@[expose] def PSimulates (W V : VerifierProofSystem enc L) : Prop :=
  ∃ t : α × List Bool → List Bool, ComputableInPolyTime t (encPair enc encBits) encBits ∧
    ∀ a π, V.check (a, π) = true → W.check (a, t (a, π)) = true

/-- Mutual p-simulation equivalence of verifier-based proof systems. -/
@[expose] def PEquiv (V W : VerifierProofSystem enc L) : Prop :=
  V.PSimulates W ∧ W.PSimulates V

namespace Simulates

variable {U V W : VerifierProofSystem enc L}

/-- Every verifier-based proof system simulates itself. -/
@[refl]
theorem refl : V.Simulates V :=
  ⟨.X, fun _ π hπ => ⟨π, hπ, by simp⟩⟩

/-- Simulation of verifier-based proof systems is transitive. -/
@[trans]
theorem trans (hWV : W.Simulates V) (hVU : V.Simulates U) : W.Simulates U := by
  obtain ⟨q, hq⟩ := hWV
  obtain ⟨p, hp⟩ := hVU
  refine ⟨q.comp (.X + p), fun a π hπ => ?_⟩
  obtain ⟨π', hπ', hlen'⟩ := hp a π hπ
  obtain ⟨π'', hπ'', hlen''⟩ := hq a π' hπ'
  refine ⟨π'', hπ'', ?_⟩
  rw [Polynomial.eval_comp]
  refine hlen''.trans (q.eval_mono ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  omega

end Simulates

namespace PSimulates

variable {U V W : VerifierProofSystem enc L}

/-- Every verifier-based proof system p-simulates itself. -/
@[refl]
theorem refl : V.PSimulates V :=
  ⟨Prod.snd, snd enc encBits, fun _ _ h => h⟩

/-- p-simulation of verifier-based proof systems is transitive. -/
@[trans]
theorem trans (hWV : W.PSimulates V) (hVU : V.PSimulates U) : W.PSimulates U := by
  obtain ⟨t₂, ht₂, h₂⟩ := hWV
  obtain ⟨t₁, ht₁, h₁⟩ := hVU
  exact ⟨fun x => t₂ (x.1, t₁ x), ht₂.comp ((fst enc encBits).prod ht₁),
    fun a π hπ => h₂ a (t₁ (a, π)) (h₁ a π hπ)⟩

/-- p-simulation of verifier-based proof systems implies simulation. -/
theorem simulates (h : W.PSimulates V) : W.Simulates V := by
  obtain ⟨t, ht, hWV⟩ := h
  obtain ⟨p, hp⟩ := ht.polyBounded_length.exists_polynomial
  refine ⟨p.comp (2 * .X + 1), fun a π hπ => ⟨t (a, π), hWV a π hπ, ?_⟩⟩
  have hlen := hp (a, π)
  simp only [encBits_apply, length_encPair] at hlen
  rw [Polynomial.eval_comp]
  refine hlen.trans (p.eval_mono ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

end PSimulates

/-- Simulation preserves polynomial boundedness of verifier-based proof systems. -/
theorem PolynomiallyBounded.of_simulates {V W : VerifierProofSystem enc L}
    (hV : V.PolynomiallyBounded) (hWV : W.Simulates V) : W.PolynomiallyBounded := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨q, hq⟩ := hWV
  refine ⟨q.comp (.X + p), fun a ha => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hp a ha
  obtain ⟨π', hπ', hlen'⟩ := hq a π hπ
  refine ⟨π', hπ', ?_⟩
  rw [Polynomial.eval_comp]
  refine hlen'.trans (q.eval_mono ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  omega

namespace PEquiv

variable {U V W : VerifierProofSystem enc L}

@[refl] theorem refl : V.PEquiv V := ⟨.refl, .refl⟩
@[symm] theorem symm (h : V.PEquiv W) : W.PEquiv V := ⟨h.2, h.1⟩
@[trans] theorem trans (h₁ : U.PEquiv V) (h₂ : V.PEquiv W) : U.PEquiv W :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- p-equivalent verifier-based proof systems are polynomially bounded simultaneously. -/
theorem polynomiallyBounded_iff (h : V.PEquiv W) :
    V.PolynomiallyBounded ↔ W.PolynomiallyBounded :=
  ⟨fun hV => hV.of_simulates h.2.simulates, fun hW => hW.of_simulates h.1.simulates⟩

end PEquiv

/-- Convert a verifier-based proof system into a functional `ProofSystem` using a total decoder
`D : Decoder enc` and a fixed default member `a₀ ∈ L`: a word `w` decodes to `(a, π)` via
`unframe` and `dropFrame`, proves `a` if `V.check (a, π) = true`, and proves `a₀` otherwise. -/
def toProofSystem (V : VerifierProofSystem enc L) (D : Decoder enc) {a₀ : α} (ha₀ : a₀ ∈ L) :
    ProofSystem enc L where
  toFun w := if V.check (D.decode (unframe w), dropFrame w) then D.decode (unframe w) else a₀
  computable := by
    have hi : ComputableInPolyTime (fun w => D.decode (unframe w)) encBits enc :=
      D.computableInPolyTime.comp unframe
    have hacc : ComputableInPolyTime (fun w => V.check (D.decode (unframe w), dropFrame w))
        encBits encBool := V.computable.comp (hi.prod dropFrame)
    exact hacc.ite' hi (const a₀)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨w, rfl⟩
      dsimp only
      split_ifs with h
      · exact V.sound _ _ h
      · exact ha₀
    · obtain ⟨π, hπ⟩ := V.complete a ha
      refine ⟨frame (enc a) ++ π, ?_⟩
      simp only [unframe_frame_append, D.decode_enc, dropFrame_frame_append, hπ, ↓reduceIte]

/-- On a framed encoded statement followed by an accepted proof, `toProofSystem` outputs that
statement. -/
theorem toProofSystem_frame_append (V : VerifierProofSystem enc L) (D : Decoder enc) {a₀ : α}
    (ha₀ : a₀ ∈ L) {a : α} {π : List Bool} (hπ : V.check (a, π) = true) :
    V.toProofSystem D ha₀ (frame (enc a) ++ π) = a := by
  change (if V.check (D.decode (unframe _), dropFrame _) then _ else _) = a
  simp only [unframe_frame_append, D.decode_enc, dropFrame_frame_append, hπ, ↓reduceIte]

/-- A word whose decoded first frame lies outside `L` maps to the default member `a₀`. -/
theorem toProofSystem_eq_default_of_notMem (V : VerifierProofSystem enc L) (D : Decoder enc)
    {a₀ : α} (ha₀ : a₀ ∈ L) {w : List Bool} (h : D.decode (unframe w) ∉ L) :
    V.toProofSystem D ha₀ w = a₀ := by
  change (if V.check (D.decode (unframe w), dropFrame w) then _ else _) = a₀
  exact ite_eq_right fun hacc => h (V.sound _ _ hacc)

/-- Converting a polynomially bounded verifier-based proof system to a functional `ProofSystem`
preserves polynomial boundedness. -/
theorem PolynomiallyBounded.toProofSystem {V : VerifierProofSystem enc L} (D : Decoder enc)
    {a₀ : α} (ha₀ : a₀ ∈ L) (hV : V.PolynomiallyBounded) :
    (V.toProofSystem D ha₀).PolynomiallyBounded := by
  obtain ⟨p, hp⟩ := hV
  refine ⟨2 * .X + 1 + p, fun a ha => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hp a ha
  refine ⟨frame (enc a) ++ π, V.toProofSystem_frame_append D ha₀ hπ, ?_⟩
  simp only [List.length_append, length_frame, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- Converting verifier-based proof systems into functional proof systems preserves p-simulation. -/
theorem PSimulates.toProofSystem {V W : VerifierProofSystem enc L} (D : Decoder enc) {a₀ : α}
    (ha₀ : a₀ ∈ L) (hWV : W.PSimulates V) :
    (W.toProofSystem D ha₀).PSimulates (V.toProofSystem D ha₀) := by
  obtain ⟨t, ht, hcheck⟩ := hWV
  obtain ⟨π₀, hπ₀⟩ := W.complete a₀ ha₀
  let dec : List Bool → α := fun w => D.decode (unframe w)
  have hdec : ComputableInPolyTime dec encBits enc := D.computableInPolyTime.comp unframe
  have hcond : ComputableInPolyTime (fun w => V.check (dec w, dropFrame w)) encBits encBool :=
    V.computable.comp (hdec.prod dropFrame)
  have hbranch : ComputableInPolyTime
      (fun w => frame (enc (dec w)) ++ t (dec w, dropFrame w)) encBits encBits :=
    bitsAppend ((bitsFrame enc).comp hdec) (ht.comp (hdec.prod dropFrame))
  refine ⟨fun w => if V.check (dec w, dropFrame w) then
      frame (enc (dec w)) ++ t (dec w, dropFrame w) else frame (enc a₀) ++ π₀,
    hcond.ite' hbranch (const (frame (enc a₀) ++ π₀)), fun w => ?_⟩
  change (W.toProofSystem D ha₀) (if V.check (dec w, dropFrame w) then
      frame (enc (dec w)) ++ t (dec w, dropFrame w) else frame (enc a₀) ++ π₀) =
    (if V.check (dec w, dropFrame w) then dec w else a₀)
  split_ifs with h
  · exact W.toProofSystem_frame_append D ha₀ (hcheck _ _ h)
  · exact W.toProofSystem_frame_append D ha₀ hπ₀

end VerifierProofSystem

/-! ### Order-theoretic structure, join, pushforward, optimality, and equivalence -/

namespace ProofSystem

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- Convert a functional `ProofSystem` into a `VerifierProofSystem` checking `enc (P π) = enc a`
(equivalently `P π = a`). -/
def toVerifier (P : ProofSystem enc L) : VerifierProofSystem enc L where
  check x := decide (enc (P x.2) = enc x.1)
  computable :=
    decide_eq' (encoding_comp (P.computable.comp (snd enc encBits)))
      (encoding_comp (fst enc encBits))
  sound a π h := by
    have heq : P π = a := enc.injective (of_decide_eq_true h)
    exact heq ▸ P.mem π
  complete a ha := by
    obtain ⟨π, hπ⟩ := P.exists_eq ha
    exact ⟨π, decide_eq_true (congrArg enc hπ)⟩

/-- `P.toVerifier` accepts `(a, π)` if and only if `P π = a`. -/
@[simp]
theorem toVerifier_check_eq_true_iff (P : ProofSystem enc L) (a : α) (π : List Bool) :
    P.toVerifier.check (a, π) = true ↔ P π = a := by
  change decide (enc (P π) = enc a) = true ↔ P π = a
  rw [decide_eq_true_iff, enc.injective.eq_iff]

/-- A functional proof system is polynomially bounded iff its induced verifier proof system is. -/
theorem toVerifier_polynomiallyBounded_iff (P : ProofSystem enc L) :
    P.toVerifier.PolynomiallyBounded ↔ P.PolynomiallyBounded := by
  simp only [VerifierProofSystem.PolynomiallyBounded, PolynomiallyBounded,
    toVerifier_check_eq_true_iff]

/-- Passing to verifier proof systems preserves p-simulation. -/
theorem PSimulates.toVerifier {P Q : ProofSystem enc L} (h : Q.PSimulates P) :
    Q.toVerifier.PSimulates P.toVerifier := by
  obtain ⟨t, ht, hQP⟩ := h
  refine ⟨fun x => t x.2, ht.comp (snd enc encBits), fun a π hπ => ?_⟩
  rw [toVerifier_check_eq_true_iff] at hπ ⊢
  exact (hQP π).trans hπ

/-- Passing to verifier proof systems preserves simulation. -/
theorem Simulates.toVerifier {P Q : ProofSystem enc L} (h : Q.Simulates P) :
    Q.toVerifier.Simulates P.toVerifier := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun a π hπ => ?_⟩
  rw [toVerifier_check_eq_true_iff] at hπ
  obtain ⟨π', hπ', hlen⟩ := hp π
  refine ⟨π', (toVerifier_check_eq_true_iff Q a π').mpr (hπ'.trans hπ), ?_⟩
  exact hlen.trans (p.eval_mono (Nat.le_add_left _ _))

/-- Mutual simulation equivalence of functional proof systems. -/
@[expose] def SimEquiv (P Q : ProofSystem enc L) : Prop :=
  P.Simulates Q ∧ Q.Simulates P

/-- Mutual p-simulation equivalence of functional proof systems. -/
@[expose] def PEquiv (P Q : ProofSystem enc L) : Prop :=
  P.PSimulates Q ∧ Q.PSimulates P

namespace SimEquiv

variable {P Q R : ProofSystem enc L}

@[refl] theorem refl : P.SimEquiv P := ⟨.refl, .refl⟩
@[symm] theorem symm (h : P.SimEquiv Q) : Q.SimEquiv P := ⟨h.2, h.1⟩
@[trans] theorem trans (h₁ : P.SimEquiv Q) (h₂ : Q.SimEquiv R) : P.SimEquiv R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Simulation-equivalent proof systems are polynomially bounded simultaneously. -/
theorem polynomiallyBounded_iff (h : P.SimEquiv Q) :
    P.PolynomiallyBounded ↔ Q.PolynomiallyBounded :=
  ⟨fun hP => hP.of_simulates h.2, fun hQ => hQ.of_simulates h.1⟩

end SimEquiv

namespace PEquiv

variable {P Q R : ProofSystem enc L}

@[refl] theorem refl : P.PEquiv P := ⟨.refl, .refl⟩
@[symm] theorem symm (h : P.PEquiv Q) : Q.PEquiv P := ⟨h.2, h.1⟩
@[trans] theorem trans (h₁ : P.PEquiv Q) (h₂ : Q.PEquiv R) : P.PEquiv R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- p-equivalence implies simulation equivalence. -/
theorem simEquiv (h : P.PEquiv Q) : P.SimEquiv Q := ⟨h.1.simulates, h.2.simulates⟩

/-- p-equivalent proof systems are polynomially bounded simultaneously. -/
theorem polynomiallyBounded_iff (h : P.PEquiv Q) :
    P.PolynomiallyBounded ↔ Q.PolynomiallyBounded :=
  h.simEquiv.polynomiallyBounded_iff

end PEquiv

/-- **Round-trip equivalence (functional → verifier → functional)**: every functional proof system
`P` is p-equivalent to `P.toVerifier.toProofSystem D ha₀`. -/
theorem toVerifier_toProofSystem_pEquiv (P : ProofSystem enc L) (D : Decoder enc) {a₀ : α}
    (ha₀ : a₀ ∈ L) : (P.toVerifier.toProofSystem D ha₀).PEquiv P := by
  constructor
  · refine ⟨fun π => frame (enc (P π)) ++ π,
      bitsAppend ((bitsFrame enc).comp P.computable) id', fun π => ?_⟩
    exact P.toVerifier.toProofSystem_frame_append D ha₀
      ((toVerifier_check_eq_true_iff P (P π) π).mpr rfl)
  · obtain ⟨π₀, hπ₀⟩ := P.exists_eq ha₀
    let dec : List Bool → α := fun w => D.decode (unframe w)
    have hdec : ComputableInPolyTime dec encBits enc := D.computableInPolyTime.comp unframe
    have hcond : ComputableInPolyTime (fun w => P.toVerifier.check (dec w, dropFrame w))
        encBits encBool := P.toVerifier.computable.comp (hdec.prod dropFrame)
    refine ⟨fun w => if P.toVerifier.check (dec w, dropFrame w) then dropFrame w else π₀,
      hcond.ite' dropFrame (const π₀), fun w => ?_⟩
    change P (if P.toVerifier.check (dec w, dropFrame w) then dropFrame w else π₀) =
      (if P.toVerifier.check (dec w, dropFrame w) then dec w else a₀)
    split_ifs with h
    · exact (toVerifier_check_eq_true_iff P (dec w) (dropFrame w)).mp h
    · exact hπ₀

/-- **Round-trip equivalence (verifier → functional → verifier)**: every verifier-based proof system
`V` is p-equivalent to `(V.toProofSystem D ha₀).toVerifier`. -/
theorem toProofSystem_toVerifier_pEquiv (V : VerifierProofSystem enc L) (D : Decoder enc) {a₀ : α}
    (ha₀ : a₀ ∈ L) : (V.toProofSystem D ha₀).toVerifier.PEquiv V := by
  constructor
  · refine ⟨fun x => frame (enc x.1) ++ x.2,
      bitsAppend ((bitsFrame enc).comp (fst enc encBits)) (snd enc encBits), fun a π hπ => ?_⟩
    rw [toVerifier_check_eq_true_iff]
    exact V.toProofSystem_frame_append D ha₀ hπ
  · obtain ⟨π₀, hπ₀⟩ := V.complete a₀ ha₀
    let dec : α × List Bool → α := fun x => D.decode (unframe x.2)
    have hdec : ComputableInPolyTime dec (encPair enc encBits) enc :=
      D.computableInPolyTime.comp (unframe.comp (snd enc encBits))
    have hdrop : ComputableInPolyTime (fun x : α × List Bool => dropFrame x.2)
        (encPair enc encBits) encBits := dropFrame.comp (snd enc encBits)
    have hcond : ComputableInPolyTime (fun x : α × List Bool => V.check (dec x, dropFrame x.2))
        (encPair enc encBits) encBool := V.computable.comp (hdec.prod hdrop)
    refine ⟨fun x => if V.check (dec x, dropFrame x.2) then dropFrame x.2 else π₀,
      hcond.ite' hdrop (const π₀), fun a w hw => ?_⟩
    rw [toVerifier_check_eq_true_iff] at hw
    change (if V.check (dec (a, w), dropFrame w) then dec (a, w) else a₀) = a at hw
    dsimp only
    split_ifs with h
    · simp only [h, ↓reduceIte] at hw
      exact hw ▸ h
    · simp only [h] at hw
      exact hw ▸ hπ₀

/-- **Exact equivalence of polynomial boundedness** between verifier-based and functional proof
systems for any nonempty decodable language. -/
theorem exists_polynomiallyBounded_verifier_iff (D : Decoder enc) (hne : L.Nonempty) :
    (∃ V : VerifierProofSystem enc L, V.PolynomiallyBounded) ↔
      ∃ P : ProofSystem enc L, P.PolynomiallyBounded := by
  refine ⟨fun ⟨V, hV⟩ => ?_, fun ⟨P, hP⟩ =>
    ⟨P.toVerifier, (toVerifier_polynomiallyBounded_iff P).mpr hP⟩⟩
  obtain ⟨a₀, ha₀⟩ := hne
  exact ⟨V.toProofSystem D ha₀, hV.toProofSystem D ha₀⟩

/-! ### Binary join of proof systems -/

/-- The **disjoint union (join)** `P.join Q` of two proof systems for the same language: words
prefixed by `false` are checked by `P`, words prefixed by `true` are checked by `Q`, and the empty
word maps to `P []`. -/
def join (P Q : ProofSystem enc L) : ProofSystem enc L where
  toFun w := if w.isEmpty then P [] else if w.headD false then Q w.tail else P w.tail
  computable := by
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
      headD (encA := encBool) (encL := encBits) false
    have htail : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits :=
      tail (encA := encBool) (encL := encBits)
    exact bitsIsEmpty.ite' (const (P []))
      (hhead.ite' (Q.computable.comp htail) (P.computable.comp htail))
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨w, rfl⟩
      dsimp only
      split_ifs
      · exact P.mem []
      · exact Q.mem w.tail
      · exact P.mem w.tail
    · obtain ⟨π, hπ⟩ := P.exists_eq ha
      exact ⟨false :: π, hπ⟩

@[simp] theorem join_nil (P Q : ProofSystem enc L) : P.join Q [] = P [] := by rfl
@[simp] theorem join_cons_false (P Q : ProofSystem enc L) (π : List Bool) :
    P.join Q (false :: π) = P π := by rfl
@[simp] theorem join_cons_true (P Q : ProofSystem enc L) (π : List Bool) :
    P.join Q (true :: π) = Q π := by rfl

/-- `P.join Q` p-simulates `P`. -/
theorem join_psimulates_left (P Q : ProofSystem enc L) : (P.join Q).PSimulates P :=
  ⟨fun π => false :: π, bitsAppend (const [false]) id', fun _ => rfl⟩

/-- `P.join Q` p-simulates `Q`. -/
theorem join_psimulates_right (P Q : ProofSystem enc L) : (P.join Q).PSimulates Q :=
  ⟨fun π => true :: π, bitsAppend (const [true]) id', fun _ => rfl⟩

/-- **Universal property of `join` under p-simulation**: `R` p-simulates `P.join Q` if and only if
`R` p-simulates both `P` and `Q`. -/
theorem psimulates_join_iff {P Q R : ProofSystem enc L} :
    R.PSimulates (P.join Q) ↔ R.PSimulates P ∧ R.PSimulates Q := by
  refine ⟨fun h => ⟨h.trans (join_psimulates_left P Q), h.trans (join_psimulates_right P Q)⟩,
    fun ⟨⟨tP, htP, hP⟩, ⟨tQ, htQ, hQ⟩⟩ => ?_⟩
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    headD (encA := encBool) (encL := encBits) false
  have htail : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits :=
    tail (encA := encBool) (encL := encBits)
  refine ⟨fun w => if w.isEmpty then tP [] else if w.headD false then tQ w.tail else tP w.tail,
    bitsIsEmpty.ite' (const (tP [])) (hhead.ite' (htQ.comp htail) (htP.comp htail)), fun w => ?_⟩
  cases w with
  | nil => exact hP []
  | cons b π =>
    cases b
    · exact hP π
    · exact hQ π

/-- **Universal property of `join` under simulation**: `R` simulates `P.join Q` if and only if `R`
simulates both `P` and `Q`. -/
theorem simulates_join_iff {P Q R : ProofSystem enc L} :
    R.Simulates (P.join Q) ↔ R.Simulates P ∧ R.Simulates Q := by
  refine ⟨fun h => ⟨h.trans (join_psimulates_left P Q).simulates,
      h.trans (join_psimulates_right P Q).simulates⟩,
    fun ⟨⟨pP, hP⟩, ⟨pQ, hQ⟩⟩ => ?_⟩
  refine ⟨pP + pQ, fun w => ?_⟩
  cases w with
  | nil =>
    obtain ⟨π', hπ', hlen⟩ := hP []
    refine ⟨π', hπ', ?_⟩
    simp only [List.length_nil] at hlen ⊢
    simp only [Polynomial.eval_add]
    omega
  | cons b π =>
    cases b
    · obtain ⟨π', hπ', hlen⟩ := hP π
      refine ⟨π', hπ', ?_⟩
      simp only [List.length_cons, Polynomial.eval_add]
      have hmono := pP.eval_mono (Nat.le_add_right π.length 1)
      omega
    · obtain ⟨π', hπ', hlen⟩ := hQ π
      refine ⟨π', hπ', ?_⟩
      simp only [List.length_cons, Polynomial.eval_add]
      have hmono := pQ.eval_mono (Nat.le_add_right π.length 1)
      omega

/-- Commutativity of `join` up to p-equivalence. -/
theorem join_comm_pEquiv (P Q : ProofSystem enc L) : (P.join Q).PEquiv (Q.join P) :=
  ⟨psimulates_join_iff.mpr ⟨join_psimulates_right P Q, join_psimulates_left P Q⟩,
    psimulates_join_iff.mpr ⟨join_psimulates_right Q P, join_psimulates_left Q P⟩⟩

/-! ### Pushforward transport of proof systems -/

/-- Push forward a proof system `P` for `L` along a polynomial-time map `f : α → β` surjecting `L`
onto `M`. -/
def map {β : Type} {encB : β ↪ List Bool} {M : Set β} (P : ProofSystem enc L) (f : α → β)
    (hf : ComputableInPolyTime f enc encB) (hfL : f '' L = M) : ProofSystem encB M where
  toFun π := f (P π)
  computable := hf.comp P.computable
  range_eq := by
    change Set.range (f ∘ P.toFun) = M
    rw [Set.range_comp, P.range_eq, hfL]

@[simp]
theorem map_apply {β : Type} {encB : β ↪ List Bool} {M : Set β} (P : ProofSystem enc L)
    (f : α → β) (hf : ComputableInPolyTime f enc encB) (hfL : f '' L = M) (π : List Bool) :
    P.map f hf hfL π = f (P π) := by rfl

/-- Pushforward preserves p-simulation. -/
theorem PSimulates.map {β : Type} {encB : β ↪ List Bool} {M : Set β} {P Q : ProofSystem enc L}
    (h : Q.PSimulates P) (f : α → β) (hf : ComputableInPolyTime f enc encB) (hfL : f '' L = M) :
    (Q.map f hf hfL).PSimulates (P.map f hf hfL) := by
  obtain ⟨t, ht, hQP⟩ := h
  exact ⟨t, ht, fun π => congrArg f (hQP π)⟩

/-- Pushforward preserves simulation. -/
theorem Simulates.map {β : Type} {encB : β ↪ List Bool} {M : Set β} {P Q : ProofSystem enc L}
    (h : Q.Simulates P) (f : α → β) (hf : ComputableInPolyTime f enc encB) (hfL : f '' L = M) :
    (Q.map f hf hfL).Simulates (P.map f hf hfL) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun π => ?_⟩
  obtain ⟨π', hπ', hlen⟩ := hp π
  exact ⟨π', congrArg f hπ', hlen⟩

/-- Pushforward preserves polynomial boundedness whenever every target element `b ∈ M` admits a
preimage `a ∈ L` of encoding length polynomially bounded in `(encB b).length`. -/
theorem PolynomiallyBounded.map {β : Type} {encB : β ↪ List Bool} {M : Set β}
    {P : ProofSystem enc L} (hP : P.PolynomiallyBounded) (f : α → β)
    (hf : ComputableInPolyTime f enc encB) (hfL : f '' L = M)
    (hpre : ∃ q : Polynomial ℕ, ∀ b ∈ M, ∃ a ∈ L, f a = b ∧
      (enc a).length ≤ q.eval (encB b).length) :
    (P.map f hf hfL).PolynomiallyBounded := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hpre
  refine ⟨p.comp q, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl, hlenA⟩ := hq b hb
  obtain ⟨π, hπ, hlenπ⟩ := hp a ha
  refine ⟨π, congrArg f hπ, ?_⟩
  rw [Polynomial.eval_comp]
  exact hlenπ.trans (p.eval_mono hlenA)

/-! ### Optimal and p-optimal proof systems -/

/-- `P` is an **optimal** proof system for `L` when it simulates every proof system for `L`. -/
@[expose] def IsOptimal (P : ProofSystem enc L) : Prop :=
  ∀ Q : ProofSystem enc L, P.Simulates Q

/-- `P` is a **p-optimal** proof system for `L` when it p-simulates every proof system for `L`. -/
@[expose] def IsPOptimal (P : ProofSystem enc L) : Prop :=
  ∀ Q : ProofSystem enc L, P.PSimulates Q

/-- Every p-optimal proof system is optimal. -/
theorem IsPOptimal.isOptimal {P : ProofSystem enc L} (h : P.IsPOptimal) : P.IsOptimal :=
  fun Q => (h Q).simulates

/-- **Every polynomially bounded proof system is optimal**: for any competing system `Q`,
computing `Q π` bounds `(enc (Q π)).length` polynomially in `π.length`, and `P` admits a proof of
`Q π` of length polynomial in `(enc (Q π)).length`. -/
theorem PolynomiallyBounded.isOptimal {P : ProofSystem enc L} (hP : P.PolynomiallyBounded) :
    P.IsOptimal := by
  obtain ⟨p, hp⟩ := hP
  intro Q
  obtain ⟨q, hq⟩ := Q.computable.polyBounded_length.exists_polynomial
  refine ⟨p.comp q, fun π => ?_⟩
  obtain ⟨π', hπ', hlen'⟩ := hp (Q π) (Q.mem π)
  refine ⟨π', hπ', ?_⟩
  rw [Polynomial.eval_comp]
  exact hlen'.trans (p.eval_mono (hq π))

/-- Simulation upward-closes optimality. -/
theorem IsOptimal.of_simulates {P Q : ProofSystem enc L} (hP : P.IsOptimal) (hQP : Q.Simulates P) :
    Q.IsOptimal := fun R => hQP.trans (hP R)

/-- p-simulation upward-closes p-optimality. -/
theorem IsPOptimal.of_psimulates {P Q : ProofSystem enc L} (hP : P.IsPOptimal)
    (hQP : Q.PSimulates P) : Q.IsPOptimal := fun R => hQP.trans (hP R)

/-- Any two optimal proof systems for the same language are simulation-equivalent. -/
theorem IsOptimal.simEquiv {P Q : ProofSystem enc L} (hP : P.IsOptimal) (hQ : Q.IsOptimal) :
    P.SimEquiv Q := ⟨hP Q, hQ P⟩

/-- Any two p-optimal proof systems for the same language are p-equivalent. -/
theorem IsPOptimal.pEquiv {P Q : ProofSystem enc L} (hP : P.IsPOptimal) (hQ : Q.IsPOptimal) :
    P.PEquiv Q := ⟨hP Q, hQ P⟩

/-- An optimal proof system `P` is polynomially bounded if and only if some proof system for `L`
is polynomially bounded. -/
theorem IsOptimal.polynomiallyBounded_iff_exists {P : ProofSystem enc L} (hP : P.IsOptimal) :
    P.PolynomiallyBounded ↔ ∃ Q : ProofSystem enc L, Q.PolynomiallyBounded :=
  ⟨fun h => ⟨P, h⟩, fun ⟨Q, hQ⟩ => hQ.of_simulates (hP Q)⟩

/-- Concrete non-vacuity witness: the identity proof system on `Set.univ` of binary words, where
every word proves itself. -/
def univProofSystem : ProofSystem encBits Set.univ where
  toFun := id
  computable := id'
  range_eq := Set.range_id

/-- `univProofSystem` is p-optimal for `Set.univ` (translating any `Q`-proof `π` to `Q π`). -/
theorem univProofSystem_isPOptimal : univProofSystem.IsPOptimal :=
  fun Q => ⟨Q.toFun, Q.computable, fun _ => by rfl⟩

/-- `univProofSystem` is polynomially bounded. -/
theorem univProofSystem_polynomiallyBounded : univProofSystem.PolynomiallyBounded :=
  ⟨.X, fun a _ => ⟨a, by rfl, by simp [encBits]⟩⟩

end ProofSystem

end Cslib.Complexity

/-! ### Propositional proof systems for `TAUTOLOGY` and the Cook–Reckhow theorem -/

namespace Cslib.Logic.PL.ProofSystem

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- An abstract **propositional proof system**: a Cook–Reckhow proof system for the language
`TAUTOLOGY` of quantifier-free Boolean tautologies encoded by `encQBF`. -/
abbrev PropositionalProofSystem : Type :=
  Cslib.Complexity.ProofSystem Cslib.Complexity.encQBF Cslib.Complexity.TAUTOLOGY

/-- A verifier-based propositional proof system for `TAUTOLOGY`. -/
abbrev PropositionalVerifierProofSystem : Type :=
  Cslib.Complexity.VerifierProofSystem Cslib.Complexity.encQBF Cslib.Complexity.TAUTOLOGY

/-! #### Concrete tautologies, model boundaries, and the pigeonhole family -/

/-- The constant `⊤` is a propositional tautology. -/
theorem top_mem_TAUTOLOGY : QBF.top ∈ TAUTOLOGY :=
  mem_TAUTOLOGY.mpr ⟨QBF.quantifierFree_top, fun _ => rfl⟩

/-- `TAUTOLOGY` is nonempty. -/
theorem TAUTOLOGY_nonempty : TAUTOLOGY.Nonempty :=
  ⟨QBF.top, top_mem_TAUTOLOGY⟩

/-- The constant `⊥` is not a tautology. -/
theorem bot_notMem_TAUTOLOGY : QBF.bot ∉ TAUTOLOGY := fun h => by
  have := (mem_TAUTOLOGY.mp h).2 fun _ => false
  simp at this

/-- A bare propositional variable is not a tautology. -/
theorem var_notMem_TAUTOLOGY (v : ℕ) : QBF.var v ∉ TAUTOLOGY := fun h => by
  have := (mem_TAUTOLOGY.mp h).2 fun _ => false
  simp at this

/-- Every instance `x_v ∨ ¬x_v` of the law of excluded middle is a tautology. -/
theorem excludedMiddle_mem_TAUTOLOGY (v : ℕ) : (QBF.var v).or (QBF.var v).not ∈ TAUTOLOGY := by
  refine mem_TAUTOLOGY.mpr ⟨by simp, fun σ => ?_⟩
  cases h : σ v <;> simp [h]

/-- Universally quantified formulas lie outside `TAUTOLOGY` (which admits only quantifier-free
Boolean formulas). -/
theorem all_notMem_TAUTOLOGY (v : ℕ) (φ : QBF ℕ) : QBF.all v φ ∉ TAUTOLOGY := fun h =>
  QBF.not_quantifierFree_all v φ (mem_TAUTOLOGY.mp h).1

/-- Existentially quantified formulas lie outside `TAUTOLOGY`. -/
theorem ex_notMem_TAUTOLOGY (v : ℕ) (φ : QBF ℕ) : QBF.ex v φ ∉ TAUTOLOGY := fun h =>
  QBF.not_quantifierFree_ex v φ (mem_TAUTOLOGY.mp h).1

/-- Injective flattening `Fin m × Fin n → ℕ` sending `(i, j)` to `i * n + j`. -/
private theorem finProdIndex_injective (m n : ℕ) :
    Function.Injective (fun p : Fin m × Fin n => p.1.val * n + p.2.val) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
      have h2 : i₁.val * n + j₁.val < (i₁.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j₁.isLt _
      omega
    · have h1 : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hlt
      have h2 : i₂.val * n + j₂.val < (i₂.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j₂.isLt _
      omega
  have hj : j₁.val = j₂.val := by
    rw [hi] at h
    exact Nat.add_left_cancel h
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- The **negated pigeonhole principle formula** `¬PHP^m_n` over natural-number variables: the
negation of the CNF pigeonhole formula `CNF.pigeonhole m n` relabeled injectively into `ℕ` and
embedded as a quantifier-free Boolean formula. -/
@[expose] def negPigeonholeQBF (m n : ℕ) : QBF ℕ :=
  (QBF.ofCNF ((CNF.pigeonhole m n).relabel fun p => p.1.val * n + p.2.val)).not

/-- **Pigeonhole tautology characterization**: `negPigeonholeQBF m n` is a propositional tautology
if and only if there are strictly more pigeons than holes (`n < m`). -/
theorem negPigeonholeQBF_mem_TAUTOLOGY_iff (m n : ℕ) :
    negPigeonholeQBF m n ∈ TAUTOLOGY ↔ n < m := by
  rw [negPigeonholeQBF, not_ofCNF_mem_TAUTOLOGY_iff, mem_UNSAT,
    CNF.satisfiable_relabel (finProdIndex_injective m n), CNF.satisfiable_pigeonhole_iff, not_le]

/-- Concrete pigeonhole tautology witness: `¬PHP²₁ ∈ TAUTOLOGY`. -/
theorem negPigeonholeQBF_two_one_mem_TAUTOLOGY : negPigeonholeQBF 2 1 ∈ TAUTOLOGY :=
  (negPigeonholeQBF_mem_TAUTOLOGY_iff 2 1).mpr (by omega)

/-- Concrete pigeonhole non-tautology boundary witness: `¬PHP¹₁ ∉ TAUTOLOGY`. -/
theorem negPigeonholeQBF_one_one_notMem_TAUTOLOGY : negPigeonholeQBF 1 1 ∉ TAUTOLOGY :=
  fun h => by have := (negPigeonholeQBF_mem_TAUTOLOGY_iff 1 1).mp h; omega

/-! #### Unconditional existence of propositional proof systems -/

/-- **Unconditional existence of a propositional proof system**: because `TAUTOLOGY` is nonempty,
decodable (`qbfDecoder`), and in `coNP`, exhaustive verification over all falsifying assignments
yields a sound and complete propositional proof system (with exponentially long proofs in
general). -/
theorem nonempty_propositionalProofSystem : Nonempty PropositionalProofSystem :=
  Cslib.Complexity.ProofSystem.nonempty_of_mem_coNP qbfDecoder TAUTOLOGY_mem_coNP
    TAUTOLOGY_nonempty

/-- `TAUTOLOGY` unconditionally admits a verifier-based propositional proof system. -/
theorem nonempty_propositionalVerifierProofSystem : Nonempty PropositionalVerifierProofSystem :=
  let ⟨P⟩ := nonempty_propositionalProofSystem
  ⟨P.toVerifier⟩

/-! #### The Cook–Reckhow equivalence for propositional tautologies -/

/-- `TAUTOLOGY` admits a polynomially bounded propositional proof system if and only if
`TAUTOLOGY ∈ NP encQBF`. -/
theorem exists_polynomiallyBounded_TAUTOLOGY_iff_mem_NP :
    (∃ P : PropositionalProofSystem, P.PolynomiallyBounded) ↔ TAUTOLOGY ∈ NP encQBF :=
  Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_iff_mem_NP qbfDecoder TAUTOLOGY_nonempty

/-- **The Cook–Reckhow theorem for propositional tautologies**: `NP = coNP` (across all instance
types and encodings) if and only if there exists a polynomially bounded propositional proof system
for `TAUTOLOGY`. -/
theorem NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY :
    (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∃ P : PropositionalProofSystem, P.PolynomiallyBounded := by
  rw [NP_eq_coNP_iff_coNP_subset_NP]
  exact Cslib.Complexity.ProofSystem.coNP_subset_NP_iff_exists_polynomiallyBounded
    TAUTOLOGY_coNPComplete qbfDecoder TAUTOLOGY_nonempty

/-- **The Cook–Reckhow theorem on binary strings**: `NP encBits = coNP encBits` if and only if
there exists a polynomially bounded propositional proof system for `TAUTOLOGY`. -/
theorem NP_encBits_eq_coNP_encBits_iff_exists_polynomiallyBounded_TAUTOLOGY :
    NP encBits = coNP encBits ↔ ∃ P : PropositionalProofSystem, P.PolynomiallyBounded :=
  NP_encBits_eq_coNP_encBits_iff.trans NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY

/-- **The Cook–Reckhow theorem for verifier-based propositional proof systems**: `NP = coNP` if
and only if `TAUTOLOGY` admits a polynomially bounded verifier-based proof system. -/
theorem NP_eq_coNP_iff_exists_polynomiallyBounded_verifier_TAUTOLOGY :
    (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∃ V : PropositionalVerifierProofSystem, V.PolynomiallyBounded :=
  NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY.trans
    (Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_verifier_iff
      qbfDecoder TAUTOLOGY_nonempty).symm

/-- **Fixed-system dichotomy for propositional tautologies**: there exists a propositional proof
system `P` for `TAUTOLOGY` that is polynomially bounded if and only if `NP = coNP`. -/
theorem exists_fixed_propositionalProofSystem_iff_NP_eq_coNP :
    ∃ P : PropositionalProofSystem,
      (P.PolynomiallyBounded ↔ ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) := by
  obtain ⟨P, hP⟩ :=
    Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_iff_coNP_subset_NP
      TAUTOLOGY_coNPComplete qbfDecoder TAUTOLOGY_nonempty
  exact ⟨P, hP.trans NP_eq_coNP_iff_coNP_subset_NP.symm⟩

/-- **Universal `coNP` characterization**: `NP = coNP` if and only if every nonempty decodable
language in `coNP` admits a polynomially bounded proof system. -/
theorem NP_eq_coNP_iff_forall_coNP_exists_polynomiallyBounded :
    (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∀ {α : Type} {enc : α ↪ List Bool} (_ : Decoder enc) {L : Set α},
        L ∈ coNP enc → L.Nonempty →
          ∃ P : Cslib.Complexity.ProofSystem enc L, P.PolynomiallyBounded := by
  refine ⟨fun hEq α enc D L hL hne => ?_, fun hAll => ?_⟩
  · exact (Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_iff_mem_NP D hne).mpr
      ((hEq enc).symm ▸ hL)
  · exact NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY.mpr
      (hAll qbfDecoder TAUTOLOGY_mem_coNP TAUTOLOGY_nonempty)

/-- **Equivalence between tautology proof systems and CNF refutation systems**: `TAUTOLOGY` admits
a polynomially bounded propositional proof system if and only if `UNSAT` admits a polynomially
bounded refutation system. -/
theorem exists_polynomiallyBounded_TAUTOLOGY_iff_UNSAT :
    (∃ P : PropositionalProofSystem, P.PolynomiallyBounded) ↔
      ∃ P : Cslib.Complexity.ProofSystem encCNF UNSAT, P.PolynomiallyBounded :=
  NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY.symm.trans
    Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded

/-- **Optimality reduction**: if `P` is an optimal propositional proof system for `TAUTOLOGY`, then
`P` is polynomially bounded if and only if `NP = coNP`. -/
theorem optimal_TAUTOLOGY_polynomiallyBounded_iff_NP_eq_coNP
    {P : PropositionalProofSystem} (hP : P.IsOptimal) :
    P.PolynomiallyBounded ↔ ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  hP.polynomiallyBounded_iff_exists.trans NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY.symm

/-! #### Consequences for `P` vs `NP` -/

/-- Superpolynomial proof-size lower bounds against all propositional proof systems imply
`TAUTOLOGY ∉ P encQBF`. -/
theorem TAUTOLOGY_notMem_P_of_not_exists_polynomiallyBounded
    (h : ¬ ∃ P : PropositionalProofSystem, P.PolynomiallyBounded) :
    TAUTOLOGY ∉ P encQBF := fun hP =>
  h (exists_polynomiallyBounded_TAUTOLOGY_iff_mem_NP.mpr (P_subset_NP hP))

/-- Superpolynomial proof-size lower bounds against all propositional proof systems imply
`SAT ∉ P encCNF`. -/
theorem SAT_notMem_P_of_not_exists_polynomiallyBounded
    (h : ¬ ∃ P : PropositionalProofSystem, P.PolynomiallyBounded) :
    SAT ∉ P encCNF := fun hSAT =>
  h (NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY.mp
    fun encC => NP_eq_coNP_of_P_eq_NP (CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT encC))

/-- **Cook–Reckhow program implication for `P ≠ NP`**: if no propositional proof system for
`TAUTOLOGY` is polynomially bounded, then `P encBits ≠ NP encBits`. -/
theorem P_ne_NP_of_not_exists_polynomiallyBounded_TAUTOLOGY
    (h : ¬ ∃ P : PropositionalProofSystem, P.PolynomiallyBounded) :
    P encBits ≠ NP encBits := fun hEq =>
  h (NP_encBits_eq_coNP_encBits_iff_exists_polynomiallyBounded_TAUTOLOGY.mp
    (NP_eq_coNP_of_P_eq_NP hEq))

end Cslib.Logic.PL.ProofSystem
