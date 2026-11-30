module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Identity-Based-Encryption-Authenticated Diffie–Hellman Key Exchange

This module formalizes a two-party Diffie–Hellman key exchange over a `PrimeOrderGroupFamily`
whose ephemeral public shares are encrypted under the recipients' identities using identity-based
encryption (`Cslib.Crypto.IBE`), together with:

* Honest ideal-sampling (`ibeDHKeyExchange`) and fair-coin `sampleExp` (`ibeDHKeyExchangeProb`)
  executions and unconditional correctness (`ibeDHKeyExchange_correct`,
  `ibeDHKeyExchangeProb_correct`).
* Composition with a symmetric `Cipher` (`ibeDH_symmetric_channel_correct`).
* Forward-secrecy execution (`ibeDHForwardKeyExchangeProb`) exposing the long-term IBE public and
  private keys `(mpk, skA, skB)` in the eavesdropper's transcript, with a uniform strict PPT
  reduction (`ibeDHForwardToDH`) to `PrimeOrderGroupFamily.DDH.dhKeyExchangeProb_eavSecure` proving
  both forward secrecy (`ibeDHForwardKeyExchangeProb_eavSecure`) and passive eavesdropper security
  (`ibeDHKeyExchangeProb_eavSecure`) under `DDH`.

## Main definitions

* `Cslib.Crypto.IBEDHTranscript`, `Cslib.Crypto.encIBEDHTranscript`, `Cslib.Crypto.IBEDHKey`:
  transcript and session key family for IBE-authenticated Diffie–Hellman.
* `Cslib.Crypto.ibeDHExecution`, `Cslib.Crypto.ibeDHExecutionProb`,
  `Cslib.Crypto.ibeDHKeyExchange`, `Cslib.Crypto.ibeDHKeyExchangeProb`: ideal-sampling and
  fair-coin protocol executions.
* `Cslib.Crypto.DHWithMPK`, `Cslib.Crypto.encDHWithMPK`: auxiliary input triple for polynomial-time
  IBE encryption of group shares.
* `Cslib.Crypto.IBEDHForwardTranscript`, `Cslib.Crypto.encIBEDHForwardTranscript`,
  `Cslib.Crypto.ibeDHForwardKeyExchangeProb`, `Cslib.Crypto.ibeDHForwardToDH`: forward-secrecy
  transcript, protocol, and reduction to unencrypted Diffie–Hellman.

## Main results

* `Cslib.Crypto.ibeDHKeyExchange_correct`, `Cslib.Crypto.ibeDHKeyExchangeProb_correct`: honest
  correctness when the underlying IBE schemes are correct and key setup is consistent.
* `Cslib.Crypto.ibeDH_symmetric_channel_correct`: symmetric encryption/decryption consistency over
  any correct `KeyExchange` and `Cipher`.
* `Cslib.Crypto.ibeDHForwardKeyExchangeProb_eavSecure`: under `DDH`, session keys remain
  indistinguishable from uniform even when long-term IBE keys `(mpk, skA, skB)` are compromised
  after the session.
* `Cslib.Crypto.ibeDHKeyExchangeProb_eavSecure`: passive eavesdropper security under `DDH`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Protocol Transcripts and Executions -/

/-- Transcript of an IBE-authenticated Diffie–Hellman key negotiation: DH group parameters,
initiator identity, first ciphertext `Enc_{idA}(yB, idB)`, and reply ciphertext `Enc_{idB}(yA)`. -/
structure IBEDHTranscript (F : PrimeOrderGroupFamily) (ID C₁ C₂ : Type) where
  /-- Public DH group parameters. -/
  groupParameters : F.Desc
  /-- Initiator identity `idA`. -/
  headId : ID
  /-- First encrypted message `Enc_{idA}(yB, idB)`. -/
  nodeToHead : C₁
  /-- Encrypted reply `Enc_{idB}(yA)`. -/
  headToNode : C₂

/-- Encoding of `IBEDHTranscript F ID C₁ C₂`. -/
enc_structure encIBEDHTranscript (F : PrimeOrderGroupFamily) (ID : Type) (C₁ : Type) (C₂ : Type)
    (encID : ID ↪ List Bool) (encC₁ : C₁ ↪ List Bool) (encC₂ : C₂ ↪ List Bool) :
    IBEDHTranscript F ID C₁ C₂ where
  groupParameters : F.encDesc,
  headId : encID,
  nodeToHead : encC₁,
  headToNode : encC₂

/-- Session key family for `IBEDHTranscript`. -/
abbrev IBEDHKey (F : PrimeOrderGroupFamily) {ID C₁ C₂ : Type}
    (t : IBEDHTranscript F ID C₁ C₂) : Type :=
  F.Carrier t.groupParameters

/-- Encoding of `IBEDHKey`. -/
@[expose] def encIBEDHKey (F : PrimeOrderGroupFamily) {ID C₁ C₂ : Type}
    (t : IBEDHTranscript F ID C₁ C₂) : IBEDHKey F t ↪ List Bool :=
  ⟨F.encode t.groupParameters, F.encode_injective _⟩

/-- Uniform ideal session key for `IBEDHTranscript`. -/
@[expose] noncomputable def ibeDHIdealKey (F : PrimeOrderGroupFamily) {ID C₁ C₂ : Type}
    (t : IBEDHTranscript F ID C₁ C₂) : PMF (IBEDHKey F t) :=
  (PMF.uniformOfFintype (ZMod (F.order t.groupParameters))).map
    fun z => z • F.generator t.groupParameters

/-- Ideal-sampling execution of IBE-authenticated Diffie–Hellman key exchange. -/
@[expose] noncomputable def ibeDHExecution (F : PrimeOrderGroupFamily) (d : F.Desc)
    {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : IBE MPK MSK ID SK (F.Carrier d) C₂)
    (mpk : MPK) (idA idB : ID) (skA skB : SK) :
    PMF (KeyExchange.Outcome (IBEDHTranscript F ID C₁ C₂) (IBEDHKey F)) := do
  let xA ← PMF.uniformOfFintype (ZMod (F.order d))
  let xB ← PMF.uniformOfFintype (ZMod (F.order d))
  let yA := xA • F.generator d
  let yB := xB • F.generator d
  let c₁ ← ProbComp.eval (E₁.encrypt mpk idA (yB, idB))
  let dec₁ := E₁.decrypt skA c₁
  let c₂ ← ProbComp.eval (E₂.encrypt mpk idB yA)
  let dec₂ := E₂.decrypt skB c₂
  let kA := match dec₁ with
    | some (yB', idB') => if idB' = idB then xA • yB' else 0
    | none => 0
  let kB := match dec₂ with
    | some yA' => xB • yA'
    | none => 0
  return {
    transcript := ⟨d, idA, c₁, c₂⟩
    aliceKey := kA
    bobKey := kB }

/-- Fair-coin `sampleExp` execution of IBE-authenticated Diffie–Hellman key exchange. -/
@[expose] noncomputable def ibeDHExecutionProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : IBE MPK MSK ID SK (F.Carrier d) C₂)
    (mpk : MPK) (idA idB : ID) (skA skB : SK) :
    PMF (KeyExchange.Outcome (IBEDHTranscript F ID C₁ C₂) (IBEDHKey F)) := do
  let xA ← ProbComp.eval (F.sampleExp n d)
  let xB ← ProbComp.eval (F.sampleExp n d)
  let yA := (xA : ZMod (F.order d)) • F.generator d
  let yB := (xB : ZMod (F.order d)) • F.generator d
  let c₁ ← ProbComp.eval (E₁.encrypt mpk idA (yB, idB))
  let dec₁ := E₁.decrypt skA c₁
  let c₂ ← ProbComp.eval (E₂.encrypt mpk idB yA)
  let dec₂ := E₂.decrypt skB c₂
  let kA := match dec₁ with
    | some (yB', idB') => if idB' = idB then (xA : ZMod (F.order d)) • yB' else 0
    | none => 0
  let kB := match dec₂ with
    | some yA' => (xB : ZMod (F.order d)) • yA'
    | none => 0
  return {
    transcript := ⟨d, idA, c₁, c₂⟩
    aliceKey := kA
    bobKey := kB }

/-- Full `KeyExchange` protocol wrapping `ibeDHExecution`. -/
@[expose] noncomputable def ibeDHKeyExchange (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → PMF (MPK × SK × SK)) (idA idB : ID) :
    KeyExchange (IBEDHTranscript F ID C₁ C₂) (IBEDHKey F) where
  execute n := do
    let d ← setup n
    let ⟨mpk, skA, skB⟩ ← keySetup d
    ibeDHExecution F d (E₁ d) (E₂ d) mpk idA idB skA skB

/-- Fair-coin `KeyExchange` protocol wrapping `ibeDHExecutionProb`. -/
@[expose] noncomputable def ibeDHKeyExchangeProb (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → PMF (MPK × SK × SK)) (idA idB : ID) :
    KeyExchange (IBEDHTranscript F ID C₁ C₂) (IBEDHKey F) where
  execute n := do
    let d ← setup n
    let ⟨mpk, skA, skB⟩ ← keySetup d
    ibeDHExecutionProb F n d (E₁ d) (E₂ d) mpk idA idB skA skB

/-- Correctness of `ibeDHKeyExchange` when the underlying IBE schemes are correct and key setup
produces consistent keys. -/
theorem ibeDHKeyExchange_correct (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → PMF (MPK × SK × SK)) (idA idB : ID)
    (hE₁ : ∀ d, (E₁ d).Correct) (hE₂ : ∀ d, (E₂ d).Correct)
    (hkeys : ∀ d triple, triple ∈ (keySetup d).support →
      ∃ msk₁ msk₂,
        (triple.1, msk₁) ∈ (ProbComp.eval (E₁ d).setup).support ∧
        triple.2.1 ∈ (ProbComp.eval ((E₁ d).keyGen msk₁ idA)).support ∧
        (triple.1, msk₂) ∈ (ProbComp.eval (E₂ d).setup).support ∧
        triple.2.2 ∈ (ProbComp.eval ((E₂ d).keyGen msk₂ idB)).support) :
    (ibeDHKeyExchange F setup E₁ E₂ keySetup idA idB).Correct := by
  intro n outcome hout
  simp only [ibeDHKeyExchange, ibeDHExecution, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
  rcases hout with ⟨d, -, ⟨mpk, skA, skB⟩, htriple, xA, -, xB, -, c₁, hc₁, c₂, hc₂, rfl⟩
  obtain ⟨msk₁, msk₂, hsetup₁, hskA, hsetup₂, hskB⟩ := hkeys d (mpk, skA, skB) htriple
  have hdec₁ := hE₁ d (mpk, msk₁) hsetup₁ idA (xB • F.generator d, idB) skA hskA c₁ hc₁
  have hdec₂ := hE₂ d (mpk, msk₂) hsetup₂ idB (xA • F.generator d) skB hskB c₂ hc₂
  dsimp only
  rw [hdec₁, hdec₂]
  simp only [↓reduceIte, smul_smul, mul_comm xB xA]

/-- Correctness of fair-coin `ibeDHKeyExchangeProb`. -/
theorem ibeDHKeyExchangeProb_correct (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → PMF (MPK × SK × SK)) (idA idB : ID)
    (hE₁ : ∀ d, (E₁ d).Correct) (hE₂ : ∀ d, (E₂ d).Correct)
    (hkeys : ∀ d triple, triple ∈ (keySetup d).support →
      ∃ msk₁ msk₂,
        (triple.1, msk₁) ∈ (ProbComp.eval (E₁ d).setup).support ∧
        triple.2.1 ∈ (ProbComp.eval ((E₁ d).keyGen msk₁ idA)).support ∧
        (triple.1, msk₂) ∈ (ProbComp.eval (E₂ d).setup).support ∧
        triple.2.2 ∈ (ProbComp.eval ((E₂ d).keyGen msk₂ idB)).support) :
    (ibeDHKeyExchangeProb F setup E₁ E₂ keySetup idA idB).Correct := by
  intro n outcome hout
  simp only [ibeDHKeyExchangeProb, ibeDHExecutionProb, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
  rcases hout with ⟨d, -, ⟨mpk, skA, skB⟩, htriple, xA, -, xB, -, c₁, hc₁, c₂, hc₂, rfl⟩
  obtain ⟨msk₁, msk₂, hsetup₁, hskA, hsetup₂, hskB⟩ := hkeys d (mpk, skA, skB) htriple
  have hdec₁ := hE₁ d (mpk, msk₁) hsetup₁ idA
    ((xB : ZMod (F.order d)) • F.generator d, idB) skA hskA c₁ hc₁
  have hdec₂ := hE₂ d (mpk, msk₂) hsetup₂ idB
    ((xA : ZMod (F.order d)) • F.generator d) skB hskB c₂ hc₂
  dsimp only
  rw [hdec₁, hdec₂]
  simp only [↓reduceIte, smul_smul, mul_comm (xB : ZMod (F.order d)) (xA : ZMod (F.order d))]

/-- Composing any correct `KeyExchange` with a correct symmetric `Cipher` preserves decryption. -/
theorem ibeDH_symmetric_channel_correct {T : Type} {K : T → Type} {M C : Type}
    (ke : KeyExchange T K) (hke : ke.Correct)
    (cipher : (t : T) → Cipher (K t) M C) (hcipher : ∀ t, (cipher t).Correct)
    (n : ℕ) (outcome : KeyExchange.Outcome T K) (hout : outcome ∈ (ke.execute n).support)
    (m : M) (ct : C) (hct : ct ∈ (ProbComp.eval ((cipher outcome.transcript).encrypt
      outcome.aliceKey m)).support) :
    (cipher outcome.transcript).decrypt outcome.bobKey ct = some m := by
  rw [← hke n outcome hout]
  exact hcipher outcome.transcript outcome.aliceKey m ct hct

/-! ### Forward Secrecy and Passive Eavesdropper Security under DDH -/

/-- Auxiliary triple `(d, share, mpk)` for stating polynomial-time computability of IBE encryption
of Diffie–Hellman public shares. -/
structure DHWithMPK (F : PrimeOrderGroupFamily) (MPK : Type) where
  /-- Public DH group parameters. -/
  groupParameters : F.Desc
  /-- Public DH share `y ∈ F.Carrier groupParameters`. -/
  share : F.Carrier groupParameters
  /-- Long-term IBE master public key. -/
  mpk : MPK

/-- Encoding of `DHWithMPK F MPK`. -/
enc_structure encDHWithMPK (F : PrimeOrderGroupFamily) (MPK : Type) (encMPK : MPK ↪ List Bool) :
    DHWithMPK F MPK where
  groupParameters : F.encDesc,
  share : (F.encode groupParameters) using (F.encode_injective groupParameters),
  mpk : encMPK

/-- Transcript augmented with the long-term IBE keys `(mpk, skA, skB)` for forward-secrecy
analysis against post-session long-term key compromise. -/
structure IBEDHForwardTranscript (F : PrimeOrderGroupFamily) (MPK ID SK C₁ C₂ : Type) where
  /-- Public DH group parameters. -/
  groupParameters : F.Desc
  /-- Initiator identity `idA`. -/
  senderId : ID
  /-- Long-term master public key. -/
  mpk : MPK
  /-- Long-term secret key of party `A`. -/
  skA : SK
  /-- Long-term secret key of party `B`. -/
  skB : SK
  /-- First encrypted message `c₁`. -/
  msgOne : C₁
  /-- Encrypted reply `c₂`. -/
  msgTwo : C₂

/-- Encoding of `IBEDHForwardTranscript F MPK ID SK C₁ C₂`. -/
enc_structure encIBEDHForwardTranscript (F : PrimeOrderGroupFamily) (MPK : Type) (ID : Type)
    (SK : Type) (C₁ : Type) (C₂ : Type)
    (encMPK : MPK ↪ List Bool) (encID : ID ↪ List Bool) (encSK : SK ↪ List Bool)
    (encC₁ : C₁ ↪ List Bool) (encC₂ : C₂ ↪ List Bool) :
    IBEDHForwardTranscript F MPK ID SK C₁ C₂ where
  groupParameters : F.encDesc,
  senderId : encID,
  mpk : encMPK,
  skA : encSK,
  skB : encSK,
  msgOne : encC₁,
  msgTwo : encC₂

/-- Session key family indexed by `IBEDHForwardTranscript`. -/
abbrev IBEDHForwardKey (F : PrimeOrderGroupFamily) {MPK ID SK C₁ C₂ : Type}
    (t : IBEDHForwardTranscript F MPK ID SK C₁ C₂) : Type :=
  F.Carrier t.groupParameters

/-- Encoding of `IBEDHForwardKey`. -/
@[expose] def encIBEDHForwardKey (F : PrimeOrderGroupFamily) {MPK ID SK C₁ C₂ : Type}
    (t : IBEDHForwardTranscript F MPK ID SK C₁ C₂) : IBEDHForwardKey F t ↪ List Bool :=
  ⟨F.encode t.groupParameters, F.encode_injective _⟩

/-- Uniform ideal session key for `IBEDHForwardTranscript`. -/
@[expose] noncomputable def ibeDHForwardIdealKey (F : PrimeOrderGroupFamily)
    {MPK ID SK C₁ C₂ : Type} (t : IBEDHForwardTranscript F MPK ID SK C₁ C₂) :
    PMF (IBEDHForwardKey F t) :=
  (PMF.uniformOfFintype (ZMod (F.order t.groupParameters))).map
    fun z => z • F.generator t.groupParameters

/-- Fair-coin execution exposing the augmented forward-secrecy transcript `(mpk, skA, skB)`. -/
@[expose] noncomputable def ibeDHForwardKeyExchangeProb (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID) :
    KeyExchange (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F) where
  execute n := do
    let d ← setup n
    let ⟨mpk, skA, skB⟩ ← ProbComp.eval (keySetup d)
    let xA ← ProbComp.eval (F.sampleExp n d)
    let xB ← ProbComp.eval (F.sampleExp n d)
    let yA := (xA : ZMod (F.order d)) • F.generator d
    let yB := (xB : ZMod (F.order d)) • F.generator d
    let c₁ ← ProbComp.eval ((E₁ d).encrypt mpk idA (yB, idB))
    let dec₁ := (E₁ d).decrypt skA c₁
    let c₂ ← ProbComp.eval ((E₂ d).encrypt mpk idB yA)
    let dec₂ := (E₂ d).decrypt skB c₂
    let kA := match dec₁ with
      | some (yB', idB') => if idB' = idB then (xA : ZMod (F.order d)) • yB' else 0
      | none => 0
    let kB := match dec₂ with
      | some yA' => (xB : ZMod (F.order d)) • yA'
      | none => 0
    return {
      transcript := ⟨d, idA, mpk, skA, skB, c₁, c₂⟩
      aliceKey := kA
      bobKey := kB }

/-- Reduction from forward-secrecy eavesdropping on `ibeDHForwardKeyExchangeProb` to passive
eavesdropping on `F.dhKeyExchangeProb`. -/
@[expose] def ibeDHForwardToDH (F : PrimeOrderGroupFamily) {MPK MSK ID SK C₁ C₂ : Type}
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (A : KeyExchange.Eavesdropper (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F)) :
    KeyExchange.Eavesdropper F.DHTranscript F.DHKey :=
  fun n view => do
    let d := view.transcript.groupParameters
    let ⟨mpk, skA, skB⟩ ← keySetup d
    let c₁ ← (E₁ d).encrypt mpk idA (view.transcript.bobShare, idB)
    let c₂ ← (E₂ d).encrypt mpk idB view.transcript.aliceShare
    A n ⟨⟨d, idA, mpk, skA, skB, c₁, c₂⟩, view.key⟩

/-- `ibeDHForwardToDH` preserves uniform strict PPT. -/
theorem isPPT_ibeDHForwardToDH (F : PrimeOrderGroupFamily) {MPK MSK ID SK C₁ C₂ : Type}
    (encMPK : MPK ↪ List Bool) (encID : ID ↪ List Bool) (encSK : SK ↪ List Bool)
    (encC₁ : C₁ ↪ List Bool) (encC₂ : C₂ ↪ List Bool)
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (hSetup : IsPPTOn F.encDesc (encPair encMPK (encPair encSK encSK)) keySetup)
    (hEnc₁ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₁ fun x =>
      (E₁ x.groupParameters).encrypt x.mpk idA (x.share, idB))
    (hEnc₂ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₂ fun x =>
      (E₂ x.groupParameters).encrypt x.mpk idB x.share)
    {A : KeyExchange.Eavesdropper (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F)}
    (hA : A.IsPPT (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
      (encIBEDHForwardKey F)) :
    (ibeDHForwardToDH F E₁ E₂ keySetup idA idB A).IsPPT F.encDHTranscript F.encDHKey := by
  let encIn := KeyExchange.encEavInput F.encDHTranscript F.encDHKey
  let encKeys := encPair encMPK (encPair encSK encSK)
  have htr : ComputableInPolyTime (fun x : ℕ × KeyExchange.View F.DHTranscript F.DHKey =>
      x.2.transcript) encIn F.encDHTranscript :=
    (KeyExchange.encView_transcript_polyTime F.encDHTranscript F.encDHKey
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun x : ℕ × KeyExchange.View F.DHTranscript F.DHKey =>
      x.2.transcript.groupParameters) encIn F.encDesc :=
    (PrimeOrderGroupFamily.encDHTranscript_groupParameters_polyTime F htr).of_enc_eq fun _ => rfl
  have hS : IsPPTOn encIn encKeys (fun x => keySetup x.2.transcript.groupParameters) :=
    hSetup.preprocess hd
  refine hS.bind_with ?_
  let encP1 := encPair encIn encKeys
  have hp1_fst : ComputableInPolyTime Prod.fst encP1 encIn := ComputableInPolyTime.fst _ _
  have hp1_snd : ComputableInPolyTime Prod.snd encP1 encKeys := ComputableInPolyTime.snd _ _
  have htr1 := htr.comp hp1_fst
  have hd1 : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK) =>
        p.1.2.transcript.groupParameters) encP1 F.encDesc :=
    (PrimeOrderGroupFamily.encDHTranscript_groupParameters_polyTime F htr1).of_enc_eq fun _ => rfl
  have hbob1 : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK) =>
        F.encode p.1.2.transcript.groupParameters p.1.2.transcript.bobShare) encP1 encBits :=
    PrimeOrderGroupFamily.encDHTranscript_bobShare_polyTime F htr1
  have hmpk1 : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK) => p.2.1)
      encP1 encMPK :=
    (ComputableInPolyTime.fst _ _).comp hp1_snd
  have harg1 : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK) =>
        (⟨p.1.2.transcript.groupParameters, p.1.2.transcript.bobShare, p.2.1⟩ : DHWithMPK F MPK))
      encP1 (encDHWithMPK F MPK encMPK) :=
    encDHWithMPK_mk_polyTime F MPK encMPK hd1 hbob1 hmpk1
  refine (hEnc₁.preprocess harg1).bind_with ?_
  let encP2 := encPair encP1 encC₁
  have hp2_fst : ComputableInPolyTime Prod.fst encP2 encP1 := ComputableInPolyTime.fst _ _
  have htr2 := htr1.comp hp2_fst
  have hd2 : ComputableInPolyTime
      (fun p : ((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁ =>
        p.1.1.2.transcript.groupParameters) encP2 F.encDesc :=
    (PrimeOrderGroupFamily.encDHTranscript_groupParameters_polyTime F htr2).of_enc_eq fun _ => rfl
  have halice2 : ComputableInPolyTime
      (fun p : ((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁ =>
        F.encode p.1.1.2.transcript.groupParameters p.1.1.2.transcript.aliceShare) encP2 encBits :=
    PrimeOrderGroupFamily.encDHTranscript_aliceShare_polyTime F htr2
  have harg2 : ComputableInPolyTime
      (fun p : ((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁ =>
        (⟨p.1.1.2.transcript.groupParameters, p.1.1.2.transcript.aliceShare, p.1.2.1⟩ :
          DHWithMPK F MPK))
      encP2 (encDHWithMPK F MPK encMPK) :=
    encDHWithMPK_mk_polyTime F MPK encMPK hd2 halice2 (hmpk1.comp hp2_fst)
  refine (hEnc₂.preprocess harg2).bind_with ?_
  let encP3 := encPair encP2 encC₂
  have hp3_fst : ComputableInPolyTime Prod.fst encP3 encP2 := ComputableInPolyTime.fst _ _
  have hp3_snd : ComputableInPolyTime Prod.snd encP3 encC₂ := ComputableInPolyTime.snd _ _
  have hp3_in : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.1) encP3 encIn :=
    hp1_fst.comp (hp2_fst.comp hp3_fst)
  have hp3_keys : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.2) encP3 encKeys :=
    hp1_snd.comp (hp2_fst.comp hp3_fst)
  have hn3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.1.1) encP3 encUnary :=
    (ComputableInPolyTime.fst _ _).comp hp3_in
  have htr3 := htr2.comp hp3_fst
  have hd3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.1.2.transcript.groupParameters) encP3 F.encDesc :=
    (PrimeOrderGroupFamily.encDHTranscript_groupParameters_polyTime F htr3).of_enc_eq fun _ => rfl
  have hmpk3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.2.1) encP3 encMPK :=
    (ComputableInPolyTime.fst _ _).comp hp3_keys
  have hskA3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.2.2.1) encP3 encSK :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp3_keys)
  have hskB3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.1.2.2.2) encP3 encSK :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp3_keys)
  have hc1_3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        p.1.2) encP3 encC₁ :=
    (ComputableInPolyTime.snd _ _).comp hp3_fst
  have hftr3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        (⟨p.1.1.1.2.transcript.groupParameters, idA, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          p.1.2, p.2⟩ : IBEDHForwardTranscript F MPK ID SK C₁ C₂))
      encP3 (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂) :=
    encIBEDHForwardTranscript_mk_polyTime F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂
      hd3 (ComputableInPolyTime.const idA) hmpk3 hskA3 hskB3 hc1_3 hp3_snd
  have hkey3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        F.encode p.1.1.1.2.transcript.groupParameters p.1.1.1.2.key) encP3 encBits :=
    KeyExchange.encView_key_polyTime F.encDHTranscript F.encDHKey
      ((ComputableInPolyTime.snd _ _).comp hp3_in)
  have hview3 : ComputableInPolyTime
      (fun p : (((ℕ × KeyExchange.View F.DHTranscript F.DHKey) × (MPK × SK × SK)) × C₁) × C₂ =>
        (⟨⟨p.1.1.1.2.transcript.groupParameters, idA, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          p.1.2, p.2⟩, p.1.1.1.2.key⟩ :
          KeyExchange.View (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F)))
      encP3 (KeyExchange.encView
        (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
        (encIBEDHForwardKey F)) :=
    KeyExchange.encView_mk_polyTime
      (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
      (encIBEDHForwardKey F) hftr3 hkey3
  exact hA.preprocess (hn3.prod hview3)

/-- Exact equality of real eavesdropping games between `ibeDHForwardKeyExchangeProb` and
`F.dhKeyExchangeProb` under `ibeDHForwardToDH`. -/
theorem realGame_ibeDHForwardKeyExchangeProb (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (hE₁ : ∀ d, (E₁ d).Correct)
    (hkeys : ∀ d triple, triple ∈ (ProbComp.eval (keySetup d)).support →
      ∃ msk₁, (triple.1, msk₁) ∈ (ProbComp.eval (E₁ d).setup).support ∧
        triple.2.1 ∈ (ProbComp.eval ((E₁ d).keyGen msk₁ idA)).support)
    (A : KeyExchange.Eavesdropper (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F))
    (n : ℕ) :
    (ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB).realGame A n =
      (F.dhKeyExchangeProb setup).realGame (ibeDHForwardToDH F E₁ E₂ keySetup idA idB A) n := by
  simp only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
    ibeDHForwardKeyExchangeProb, PrimeOrderGroupFamily.dhKeyExchangeProb,
    PrimeOrderGroupFamily.dhExecutionProb, ibeDHForwardToDH, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.bind_comm (ProbComp.eval (keySetup d))]
  refine congrArg _ (funext fun xA => ?_)
  rw [PMF.bind_comm (ProbComp.eval (keySetup d))]
  refine congrArg _ (funext fun xB => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨mpk, skA, skB⟩ htriple => ?_
  obtain ⟨msk₁, hsetup₁, hskA⟩ := hkeys d (mpk, skA, skB) htriple
  refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
  have hdec₁ := hE₁ d (mpk, msk₁) hsetup₁ idA ((xB : ZMod (F.order d)) • F.generator d, idB)
    skA hskA c₁ hc₁
  simp only [hdec₁, ↓reduceIte]

/-- Exact equality of ideal eavesdropping games between `ibeDHForwardKeyExchangeProb` and
`F.dhKeyExchangeProb` under `ibeDHForwardToDH`. -/
theorem idealGame_ibeDHForwardKeyExchangeProb (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (A : KeyExchange.Eavesdropper (IBEDHForwardTranscript F MPK ID SK C₁ C₂) (IBEDHForwardKey F))
    (n : ℕ) :
    (ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB).idealGame
      (fun _ => ibeDHForwardIdealKey F) A n =
      (F.dhKeyExchangeProb setup).idealGame (fun _ => F.dhIdealKey)
        (ibeDHForwardToDH F E₁ E₂ keySetup idA idB A) n := by
  simp only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
    ibeDHForwardKeyExchangeProb, PrimeOrderGroupFamily.dhKeyExchangeProb,
    PrimeOrderGroupFamily.dhExecutionProb, ibeDHForwardToDH, ibeDHForwardIdealKey,
    PrimeOrderGroupFamily.dhIdealKey, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.bind_comm (ProbComp.eval (keySetup d))]
  refine congrArg _ (funext fun xA => ?_)
  rw [PMF.bind_comm (ProbComp.eval (keySetup d))]
  refine congrArg _ (funext fun xB => ?_)
  symm
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine congrArg _ (funext fun ⟨mpk, skA, skB⟩ => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine congrArg _ (funext fun c₁ => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]

/-- Forward secrecy under `DDH`: even an adversary given the compromised long-term IBE keys
`(mpk, skA, skB)` after the session cannot distinguish the negotiated session key from uniform. -/
theorem ibeDHForwardKeyExchangeProb_eavSecure (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (encMPK : MPK ↪ List Bool) (encID : ID ↪ List Bool) (encSK : SK ↪ List Bool)
    (encC₁ : C₁ ↪ List Bool) (encC₂ : C₂ ↪ List Bool)
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (hE₁ : ∀ d, (E₁ d).Correct)
    (hkeys : ∀ d triple, triple ∈ (ProbComp.eval (keySetup d)).support →
      ∃ msk₁, (triple.1, msk₁) ∈ (ProbComp.eval (E₁ d).setup).support ∧
        triple.2.1 ∈ (ProbComp.eval ((E₁ d).keyGen msk₁ idA)).support)
    (hSetup : IsPPTOn F.encDesc (encPair encMPK (encPair encSK encSK)) keySetup)
    (hEnc₁ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₁ fun x =>
      (E₁ x.groupParameters).encrypt x.mpk idA (x.share, idB))
    (hEnc₂ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₂ fun x =>
      (E₂ x.groupParameters).encrypt x.mpk idB x.share)
    (hDDH : F.DDH setup) :
    (ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB).EavSecure
      (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
      (encIBEDHForwardKey F) (fun _ => ibeDHForwardIdealKey F) := by
  intro A hA
  have hsec := hDDH.dhKeyExchangeProb_eavSecure
    (ibeDHForwardToDH F E₁ E₂ keySetup idA idB A)
    (isPPT_ibeDHForwardToDH F encMPK encID encSK encC₁ encC₂ E₁ E₂ keySetup idA idB
      hSetup hEnc₁ hEnc₂ hA)
  simpa only [realGame_ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB hE₁ hkeys A,
    idealGame_ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB A] using hsec

/-- Passive eavesdropper security of `ibeDHKeyExchangeProb` under `DDH`. -/
theorem ibeDHKeyExchangeProb_eavSecure (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {MPK MSK ID SK C₁ C₂ : Type} [DecidableEq ID]
    (encMPK : MPK ↪ List Bool) (encID : ID ↪ List Bool) (encSK : SK ↪ List Bool)
    (encC₁ : C₁ ↪ List Bool) (encC₂ : C₂ ↪ List Bool)
    (E₁ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d × ID) C₁)
    (E₂ : (d : F.Desc) → IBE MPK MSK ID SK (F.Carrier d) C₂)
    (keySetup : (d : F.Desc) → ProbComp (MPK × SK × SK)) (idA idB : ID)
    (hE₁ : ∀ d, (E₁ d).Correct)
    (hkeys : ∀ d triple, triple ∈ (ProbComp.eval (keySetup d)).support →
      ∃ msk₁, (triple.1, msk₁) ∈ (ProbComp.eval (E₁ d).setup).support ∧
        triple.2.1 ∈ (ProbComp.eval ((E₁ d).keyGen msk₁ idA)).support)
    (hSetup : IsPPTOn F.encDesc (encPair encMPK (encPair encSK encSK)) keySetup)
    (hEnc₁ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₁ fun x =>
      (E₁ x.groupParameters).encrypt x.mpk idA (x.share, idB))
    (hEnc₂ : IsPPTOn (encDHWithMPK F MPK encMPK) encC₂ fun x =>
      (E₂ x.groupParameters).encrypt x.mpk idB x.share)
    (hDDH : F.DDH setup) :
    (ibeDHKeyExchangeProb F setup E₁ E₂ (fun d => ProbComp.eval (keySetup d)) idA idB).EavSecure
      (encIBEDHTranscript F ID C₁ C₂ encID encC₁ encC₂) (encIBEDHKey F)
      (fun _ => ibeDHIdealKey F) := by
  intro A hA
  let A' : KeyExchange.Eavesdropper (IBEDHForwardTranscript F MPK ID SK C₁ C₂)
      (IBEDHForwardKey F) :=
    fun n view => A n ⟨⟨view.transcript.groupParameters, view.transcript.senderId,
      view.transcript.msgOne, view.transcript.msgTwo⟩, view.key⟩
  have hA' : A'.IsPPT
      (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
      (encIBEDHForwardKey F) := by
    let encFwdIn := KeyExchange.encEavInput
      (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
      (encIBEDHForwardKey F)
    have hn : ComputableInPolyTime
        (fun x : ℕ × KeyExchange.View (IBEDHForwardTranscript F MPK ID SK C₁ C₂)
          (IBEDHForwardKey F) => x.1) encFwdIn encUnary := ComputableInPolyTime.fst _ _
    have htr : ComputableInPolyTime
        (fun x : ℕ × KeyExchange.View (IBEDHForwardTranscript F MPK ID SK C₁ C₂)
          (IBEDHForwardKey F) => x.2.transcript)
        encFwdIn (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂) :=
      (KeyExchange.encView_transcript_polyTime
        (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
        (encIBEDHForwardKey F)
        (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
    have hd : ComputableInPolyTime
        (fun x : ℕ × KeyExchange.View (IBEDHForwardTranscript F MPK ID SK C₁ C₂)
          (IBEDHForwardKey F) => x.2.transcript.groupParameters) encFwdIn F.encDesc :=
      (encIBEDHForwardTranscript_groupParameters_polyTime F MPK ID SK C₁ C₂
        encMPK encID encSK encC₁ encC₂ htr).of_enc_eq fun _ => rfl
    have hid := encIBEDHForwardTranscript_senderId_polyTime F MPK ID SK C₁ C₂
      encMPK encID encSK encC₁ encC₂ htr
    have hc1 := encIBEDHForwardTranscript_msgOne_polyTime F MPK ID SK C₁ C₂
      encMPK encID encSK encC₁ encC₂ htr
    have hc2 := encIBEDHForwardTranscript_msgTwo_polyTime F MPK ID SK C₁ C₂
      encMPK encID encSK encC₁ encC₂ htr
    have htr' := encIBEDHTranscript_mk_polyTime F ID C₁ C₂ encID encC₁ encC₂ hd hid hc1 hc2
    have hkey : ComputableInPolyTime
        (fun x : ℕ × KeyExchange.View (IBEDHForwardTranscript F MPK ID SK C₁ C₂)
          (IBEDHForwardKey F) => F.encode x.2.transcript.groupParameters x.2.key)
        encFwdIn encBits :=
      KeyExchange.encView_key_polyTime
        (encIBEDHForwardTranscript F MPK ID SK C₁ C₂ encMPK encID encSK encC₁ encC₂)
        (encIBEDHForwardKey F) (ComputableInPolyTime.snd _ _)
    have hview := KeyExchange.encView_mk_polyTime
      (encIBEDHTranscript F ID C₁ C₂ encID encC₁ encC₂) (encIBEDHKey F) htr' hkey
    exact hA.preprocess (hn.prod hview)
  have hsec := ibeDHForwardKeyExchangeProb_eavSecure F setup encMPK encID encSK encC₁ encC₂
    E₁ E₂ keySetup idA idB hE₁ hkeys hSetup hEnc₁ hEnc₂ hDDH A' hA'
  have hreal (n : ℕ) :
      (ibeDHKeyExchangeProb F setup E₁ E₂ (fun d => ProbComp.eval (keySetup d)) idA idB).realGame
        A n =
      (ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB).realGame A' n := by
    simp only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
      ibeDHKeyExchangeProb, ibeDHExecutionProb, ibeDHForwardKeyExchangeProb, A',
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun d => congrArg _ (funext fun ⟨mpk, skA, skB⟩ =>
      congrArg _ (funext fun xA => congrArg _ (funext fun xB =>
        congrArg _ (funext fun c₁ => congrArg _ (funext fun c₂ => ?_))))))
    cases (E₁ d).decrypt skA c₁ <;> rfl
  have hideal (n : ℕ) :
      (ibeDHKeyExchangeProb F setup E₁ E₂ (fun d => ProbComp.eval (keySetup d)) idA idB).idealGame
        (fun _ => ibeDHIdealKey F) A n =
      (ibeDHForwardKeyExchangeProb F setup E₁ E₂ keySetup idA idB).idealGame
        (fun _ => ibeDHForwardIdealKey F) A' n := by
    simp only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      ibeDHKeyExchangeProb, ibeDHExecutionProb, ibeDHForwardKeyExchangeProb,
      ibeDHIdealKey, ibeDHForwardIdealKey, A',
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  simpa only [hreal, hideal] using hsec

end Cslib.Crypto
