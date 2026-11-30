module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.LawfulXor.Equiv

/-!
# Basic Boneh–Franklin Identity-Based Encryption

This module formalizes Basic Boneh–Franklin identity-based encryption (`BasicIdent`) over a
prime-order pairing group family (`Cslib.Crypto.PairingGroupFamily`) using `Cslib.Crypto.IBE`:

* Unconditional correctness for unit-group scalar sampling `s, r ∈ (ZMod q)ˣ`
  (`bonehFranklinIBE_correct`), uniform `ZMod q` scalar sampling
  (`bonehFranklinIBEUniform_correct`), and fixed-width bit-list encryption
  (`bonehFranklinWordIBE_correct`).
* Private-key extraction security under the co-Computational Diffie–Hellman assumption
  (`bfKeyExtractGame`, `bfKeyExtract_secure_of_coCDH`).
* Concrete selective-ID IND-sID-CPA security in the random-oracle model reduced to Decision BDH
  (`bfSelectiveROMGame`, `bfSelectiveToDBDH`, `bfSelectiveROMAdvantage_le_dbdh_add`) via lazy
  presampling and `IdenticalUntilBad` game hopping, with explicit `2 * (Q₁ + Q₂) / q` hash-query
  loss.

## Main definitions

* `Cslib.Crypto.bonehFranklinIBE`, `Cslib.Crypto.bonehFranklinIBEUniform`,
  `Cslib.Crypto.bonehFranklinWordIBE`: Basic Boneh–Franklin IBE schemes.
* `Cslib.Crypto.bfKeyExtractGame`: private-key extraction game.
* `Cslib.Crypto.BFOracleQuery`, `Cslib.Crypto.BFSelectiveAdversary`,
  `Cslib.Crypto.bfSelectiveROMGame`, `Cslib.Crypto.bfSelectiveToDBDH`: selective-ID random-oracle
  experiment and Decision BDH reduction.

## Main results

* `Cslib.Crypto.bonehFranklin_pairing_identity`: core pairing identity for decryption.
* `Cslib.Crypto.bonehFranklinIBE_correct`, `Cslib.Crypto.bonehFranklinIBEUniform_correct`,
  `Cslib.Crypto.bonehFranklinWordIBE_correct`: unconditional IBE correctness.
* `Cslib.Crypto.bfKeyExtract_secure_of_coCDH`: private-key extraction security under co-CDH.
* `Cslib.Crypto.bfSelectiveROMAdvantage_le_dbdh_add`: concrete selective-ID random-oracle security
  bound under Decision BDH.
-/

public section

namespace Cslib.Crypto

open Cslib (ProbComp OracleComp)
open Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Core Pairing Identity and Basic Boneh–Franklin IBE Construction -/

/-- Core bilinearity identity underlying Boneh–Franklin decryption:
`e(s • Q_id, r • g₁) = r • e(Q_id, s • g₁)`. -/
theorem bonehFranklin_pairing_identity (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s r : ZMod (P.G₀.order d)) (qId : P.G₀.Carrier d) :
    P.pair d (s • qId) (r • P.G₁.generator d) =
      r • P.pair d qId (s • P.G₁.generator d) := by
  rw [P.pair_smul_smul, LinearMap.map_smul, smul_smul, mul_comm s r]

/-- Basic Boneh–Franklin IBE scheme over a pairing group family `P` at group
parameters `d`, sampling master secret `s ∈ (ZMod q)ˣ` and encryption randomness `r ∈ (ZMod q)ˣ`,
with hash functions `H₁ : ID → G₀` and `H₂ : GT → BitVec len`. -/
@[expose] noncomputable def bonehFranklinIBE (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    IBE (P.G₁.Carrier d) (ZMod (P.G₀.order d)) ID (P.G₀.Carrier d)
      (BitVec len) (P.G₁.Carrier d × BitVec len) where
  setup := do
    let s ← $ᵗ (ZMod (P.G₀.order d))ˣ
    return ((s : ZMod (P.G₀.order d)) • P.G₁.generator d, (s : ZMod (P.G₀.order d)))
  keyGen msk id := pure (msk • H₁ id)
  encrypt mpk id m := do
    let r ← $ᵗ (ZMod (P.G₀.order d))ˣ
    let gId := P.pair d (H₁ id) mpk
    return ((r : ZMod (P.G₀.order d)) • P.G₁.generator d,
      m ^^^ H₂ ((r : ZMod (P.G₀.order d)) • gId))
  decrypt sk ct := some (ct.2 ^^^ H₂ (P.pair d sk ct.1))

/-- Decrypting an explicit Boneh–Franklin ciphertext `(r • g₁, m ^^^ H₂(r • e(H₁(id), s • g₁)))`
with private key `s • H₁(id)` recovers `some m`. -/
theorem bonehFranklinIBE_decrypt_encrypt (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len)
    (s r : ZMod (P.G₀.order d)) (id : ID) (m : BitVec len) :
    (bonehFranklinIBE P d len H₁ H₂).decrypt (s • H₁ id)
      (r • P.G₁.generator d, m ^^^ H₂ (r • P.pair d (H₁ id) (s • P.G₁.generator d))) = some m := by
  dsimp only [bonehFranklinIBE]
  rw [bonehFranklin_pairing_identity, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- **Correctness of Basic Boneh–Franklin IBE**: decrypting any supported
ciphertext with the extracted private key recovers the plaintext identically. -/
theorem bonehFranklinIBE_correct (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    (bonehFranklinIBE P d len H₁ H₂).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [bonehFranklinIBE, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct
  rcases hkeys with ⟨s, -, rfl⟩
  rcases hct with ⟨r, -, rfl⟩
  subst hsk
  exact bonehFranklinIBE_decrypt_encrypt P d len H₁ H₂ s r id m

/-- Specialization of `bonehFranklinIBE_correct` to symmetric pairing groups `P.G₁ = P.G₀.self`
(). -/
theorem bonehFranklinIBE_symmetric_correct (P : PairingGroupFamily) (_hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d)
    (H₂ : P.GT.Carrier d → BitVec len) :
    (bonehFranklinIBE P d len H₁ H₂).Correct :=
  bonehFranklinIBE_correct P d len H₁ H₂

/-- Basic Boneh–Franklin IBE sampling `s` and `r` uniformly on all of `ZMod q`. -/
@[expose] noncomputable def bonehFranklinIBEUniform (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    IBE (P.G₁.Carrier d) (ZMod (P.G₀.order d)) ID (P.G₀.Carrier d)
      (BitVec len) (P.G₁.Carrier d × BitVec len) where
  setup := do
    let s ← $ᵗ ZMod (P.G₀.order d)
    return (s • P.G₁.generator d, s)
  keyGen msk id := pure (msk • H₁ id)
  encrypt mpk id m := do
    let r ← $ᵗ ZMod (P.G₀.order d)
    let gId := P.pair d (H₁ id) mpk
    return (r • P.G₁.generator d, m ^^^ H₂ (r • gId))
  decrypt sk ct := some (ct.2 ^^^ H₂ (P.pair d sk ct.1))

/-- **Correctness of uniform-scalar Boneh–Franklin IBE**. -/
theorem bonehFranklinIBEUniform_correct (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    (bonehFranklinIBEUniform P d len H₁ H₂).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [bonehFranklinIBEUniform, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct
  rcases hkeys with ⟨s, -, rfl⟩
  rcases hct with ⟨r, -, rfl⟩
  subst hsk
  dsimp only [bonehFranklinIBEUniform]
  rw [bonehFranklin_pairing_identity, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Fixed-width bit-list (`List Bool`) Boneh–Franklin IBE using `Cslib.BitString.listXor`. -/
@[expose] noncomputable def bonehFranklinWordIBE (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → List Bool) :
    IBE (P.G₁.Carrier d) (ZMod (P.G₀.order d)) ID (P.G₀.Carrier d)
      (List Bool) (P.G₁.Carrier d × List Bool) where
  setup := do
    let s ← $ᵗ (ZMod (P.G₀.order d))ˣ
    return ((s : ZMod (P.G₀.order d)) • P.G₁.generator d, (s : ZMod (P.G₀.order d)))
  keyGen msk id := pure (msk • H₁ id)
  encrypt mpk id m := do
    let r ← $ᵗ (ZMod (P.G₀.order d))ˣ
    let gId := P.pair d (H₁ id) mpk
    let mask := H₂ ((r : ZMod (P.G₀.order d)) • gId)
    return ((r : ZMod (P.G₀.order d)) • P.G₁.generator d,
      Cslib.BitString.listXor len [mask, m])
  decrypt sk ct :=
    some (Cslib.BitString.listXor len [H₂ (P.pair d sk ct.1), ct.2])

/-- **Correctness of `bonehFranklinWordIBE`** on every `len`-bit plaintext word `m`. -/
theorem bonehFranklinWordIBE_correct (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → List Bool) :
    ∀ keys ∈ (ProbComp.eval (bonehFranklinWordIBE P d len H₁ H₂).setup).support,
      ∀ id m, m.length = len →
        ∀ sk ∈ (ProbComp.eval ((bonehFranklinWordIBE P d len H₁ H₂).keyGen keys.2 id)).support,
          ∀ ct ∈ (ProbComp.eval ((bonehFranklinWordIBE P d len H₁ H₂).encrypt keys.1 id m)).support,
            (bonehFranklinWordIBE P d len H₁ H₂).decrypt sk ct = some m := by
  intro keys hkeys id m hm sk hsk ct hct
  simp only [bonehFranklinWordIBE, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct
  rcases hkeys with ⟨s, -, rfl⟩
  rcases hct with ⟨r, -, rfl⟩
  subst hsk
  dsimp only [bonehFranklinWordIBE]
  rw [bonehFranklin_pairing_identity,
    Cslib.BitString.listXor_pair_self_left_of_length _ hm]

/-! ### Private-Key Extraction Hardness under Co-CDH -/

/-- Private-key extraction game for Boneh–Franklin IBE: given
master public key `s • g₁` (together with `s • g₀` in symmetric/co-CDH form) and identity hash
`Q_id = b • g₀`, the adversary must compute the private key `K_id = (s * b) • g₀`. -/
@[expose] noncomputable def bfKeyExtractGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.G₀.CoCDHAdversary P.G₁) (n : ℕ) : Game :=
  P.G₀.coCdhGame P.G₁ setup adversary n

/-- **Private-key extraction security under Co-CDH**: if `P.G₀.CoCDH P.G₁ setup` holds, no
uniform strict PPT adversary can extract a target node's Boneh–Franklin private key. -/
theorem bfKeyExtract_secure_of_coCDH {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (hCoCDH : P.G₀.CoCDH P.G₁ setup) :
    ∀ adversary : P.G₀.CoCDHAdversary P.G₁, adversary.IsPPT →
      Negligible fun n => Game.succProbability (bfKeyExtractGame P setup adversary n) :=
  hCoCDH

/-! ### Selective-ID Random-Oracle Security of Boneh–Franklin `BasicIdent` under Decision BDH -/

section SelectiveROM

/-- Oracle queries available to a selective-ID random-oracle Boneh–Franklin adversary:
`h1 id` queries `H₁(id) ∈ G₀`, `extract id` queries `K_id` (returning `none` on the challenge
identity), and `h2 w` queries `H₂(w) ∈ BitVec len`. -/
inductive BFOracleQuery (ID GT : Type) where
  /-- Hash an identity `id` into `G₀`. -/
  | h1 (id : ID)
  /-- Extract the private key for `id` (refused on the challenge identity). -/
  | extract (id : ID)
  /-- Hash a target-group element `w ∈ GT` into a `len`-bit mask. -/
  | h2 (w : GT)
  deriving DecidableEq

/-- Response type for `BFOracleQuery`. -/
@[expose] def BFOracleResp (G₀ : Type) (len : ℕ) {ID GT : Type} :
    BFOracleQuery ID GT → Type
  | .h1 _ => G₀
  | .extract _ => Option G₀
  | .h2 _ => BitVec len

/-- A selective-ID adversary against Boneh–Franklin `BasicIdent` in the random-oracle model:
it commits to `target : ID`, makes adaptive `H₁`/`Extract`/`H₂` queries in `choose` to output
`(m₀, m₁, state)`, receives the challenge ciphertext `(U*, V*)`, and outputs a guess bit in
`guess`. -/
structure BFSelectiveAdversary (ID G₀ G₁ GT State : Type) (len : ℕ) where
  /-- The challenge identity committed to before seeing the master public key. -/
  target : ID
  /-- Phase 1: given `mpk`, query `H₁`, `Extract`, `H₂` and output `(m₀, m₁, state)`. -/
  choose : G₁ → OracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT))
    (BitVec len × BitVec len × State)
  /-- Phase 2: given `state` and challenge ciphertext `(U*, V*)`, query oracles and guess. -/
  guess : State → (G₁ × BitVec len) →
    OracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT)) Bool

/-- Indicator counting only `H₂` queries (`1` for `.h2 _`, `0` for `.h1 _` and `.extract _`). -/
@[expose] def isH2Query {ID GT : Type} : BFOracleQuery ID GT → ℕ
  | .h1 _ => 0
  | .extract _ => 0
  | .h2 _ => 1

/-- Worst-case `H₂` query budget for an oracle program. -/
@[expose] def h2QueryBound {ID G₀ GT α : Type} {len : ℕ}
    (prog : OracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT)) α) (bound : ℕ) : Prop :=
  OracleComp.IsCostBounded isH2Query prog bound

/-- State of the real Boneh–Franklin ROM handler: lazy `H₁` and `H₂` caches. -/
@[ext] structure BFRealState (ID G₀ GT : Type) (len : ℕ) where
  /-- Lazy cache for `H₁ : ID → G₀`. -/
  h1Cache : Cache (fun _ : ID => G₀)
  /-- Lazy cache for `H₂ : GT → BitVec len`. -/
  h2Cache : Cache (fun _ : GT => BitVec len)

/-- Initial empty ROM state. -/
@[expose] def BFRealState.empty (ID G₀ GT : Type) (len : ℕ) : BFRealState ID G₀ GT len where
  h1Cache := fun _ => none
  h2Cache := fun _ => none

/-- Real ROM oracle handler for Boneh–Franklin `BasicIdent`: `H₁` maps identities uniformly into
`G₀`, `Extract` returns `s • H₁(id)` for `id ≠ target` and `none` for `id = target`, and `H₂`
maps `GT` uniformly into `BitVec len`. -/
@[expose] noncomputable def bfRealHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h1 id =>
      (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
        id st.h1Cache).map fun ⟨v, c1'⟩ => (v, ⟨c1', st.h2Cache⟩)
    | .extract id =>
      if id = target then
        PMF.pure (none, st)
      else
        (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
          id st.h1Cache).map fun ⟨v, c1'⟩ => (some (s • v), ⟨c1', st.h2Cache⟩)
    | .h2 w =>
      (answer (fun _ => PMF.uniformOfFintype (BitVec len)) w st.h2Cache).map
        fun ⟨v, c2'⟩ => (v, ⟨st.h1Cache, c2'⟩)

/-- Real selective-ID ROM IND-sID-CPA experiment for Boneh–Franklin `BasicIdent` at fixed group
parameters `d` and challenge bit `bit`. -/
@[expose] noncomputable def bfSelectiveROMGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) : Game := do
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let mpk := s • P.G₁.generator d
  let out₁ ← (OracleComp.interpret (bfRealHandler P d len A.target s) (A.choose mpk)).run
    (BFRealState.empty ID (P.G₀.Carrier d) (P.GT.Carrier d) len)
  let qStar ← answer
    (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
    A.target out₁.2.h1Cache
  let gStar := P.pair d qStar.1 mpk
  let mask ← answer (fun _ => PMF.uniformOfFintype (BitVec len)) (r • gStar) out₁.2.h2Cache
  let ct := (r • P.G₁.generator d, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1)
  let out₂ ← (OracleComp.interpret (bfRealHandler P d len A.target s)
    (A.guess out₁.1.2.2 ct)).run ⟨qStar.2, mask.2⟩
  return out₂.1

/-- State of the DBDH reduction's simulated ROM handler: exponent cache `tCache : ID → Option
(ZMod q)` for `id ≠ target`, lazy `H₂` cache, and a log of `GT` points queried to `H₂`. -/
@[ext] structure BFSimState (ID GT : Type) (q len : ℕ) where
  /-- Cached exponents `t` for `id ≠ target`, representing `H₁(id) = t • g₀`. -/
  tCache : Cache (fun _ : ID => ZMod q)
  /-- Lazy cache for `H₂ : GT → BitVec len`. -/
  h2Cache : Cache (fun _ : GT => BitVec len)
  /-- Log of `GT` points queried to `H₂` (used for the identical-until-bad proof). -/
  h2Log : List GT

/-- Initial empty simulation state. -/
@[expose] def BFSimState.empty (ID GT : Type) (q len : ℕ) : BFSimState ID GT q len where
  tCache := fun _ => none
  h2Cache := fun _ => none
  h2Log := []

/-- Simulated ROM oracle handler used in the Decision BDH reduction: given `(u₀ = α • g₀, v₀ =
β • g₀)`, answers `H₁(target) = v₀`, `H₁(id) = t • g₀` for `id ≠ target`, and `Extract(id) =
some (t • u₀) = some (α • (t • g₀))`. -/
@[expose] noncomputable def bfSimHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h1 id =>
      if id = target then
        PMF.pure (v₀, st)
      else
        (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
          fun ⟨t, tc'⟩ => (t • P.G₀.generator d, ⟨tc', st.h2Cache, st.h2Log⟩)
    | .extract id =>
      if id = target then
        PMF.pure (none, st)
      else
        (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
          fun ⟨t, tc'⟩ => (some (t • u₀), ⟨tc', st.h2Cache, st.h2Log⟩)
    | .h2 w =>
      (answer (fun _ => PMF.uniformOfFintype (BitVec len)) w st.h2Cache).map
        fun ⟨v, c2'⟩ => (v, ⟨st.tCache, c2', w :: st.h2Log⟩)

/-- Fixed-group Decision BDH distinguisher derived from a selective-ID Boneh–Franklin ROM adversary
`A` at challenge bit `bit`. -/
@[expose] noncomputable def bfSelectiveToDBDH (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) : PMF Bool := do
  let out₁ ← (OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (A.choose u₁)).run
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)
  let mask ← answer (fun _ => PMF.uniformOfFintype (BitVec len)) z out₁.2.h2Cache
  let ct := (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1)
  let out₂ ← (OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
    (A.guess out₁.1.2.2 ct)).run ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩
  return out₂.1

/-! #### State-simulation bridge: Real ROM game = Real DBDH world of `bfSelectiveToDBDH` -/

/-- State projection mapping simulation state `(tCache, h2Cache, h2Log)` (with fixed target hash
`v₀`) to real ROM state `(h1Cache, h2Cache)` where `h1Cache target = some v₀`. -/
private def projectSimState (P : PairingGroupFamily) (d : P.G₀.Desc) {ID : Type} [DecidableEq ID]
    (len : ℕ) (target : ID) (v₀ : P.G₀.Carrier d)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len where
  h1Cache := fun id => if id = target then some v₀ else (st.tCache id).map (· • P.G₀.generator d)
  h2Cache := st.h2Cache

private theorem bfSimHandler_map_project (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (a : ZMod (P.G₀.order d)) (v₀ : P.G₀.Carrier d)
    (q : BFOracleQuery ID (P.GT.Carrier d))
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    (bfSimHandler P d len target (a • P.G₀.generator d) v₀ q st).map
        (fun out => (out.1, projectSimState P d len target v₀ out.2)) =
      bfRealHandler P d len target a q (projectSimState P d len target v₀ st) := by
  cases q with
  | h1 id =>
    by_cases hid : id = target
    · subst hid
      simp [bfSimHandler, bfRealHandler, projectSimState, answer]
    · simp only [bfSimHandler, bfRealHandler, projectSimState, hid, ↓reduceIte, answer]
      cases htc : st.tCache id with
      | some t => simp
      | none =>
        simp only [Option.map_none, PMF.map_comp, Function.comp_def]
        congr 1
        funext t
        refine Prod.ext rfl (BFRealState.ext (funext fun id' => ?_) rfl)
        by_cases h1 : id' = target
        · simp [h1, Ne.symm hid]
        · by_cases h2 : id' = id
          · subst h2
            simp [hid]
          · simp [h1, h2, Function.update_of_ne]
  | extract id =>
    by_cases hid : id = target
    · subst hid
      simp [bfSimHandler, bfRealHandler, projectSimState]
    · simp only [bfSimHandler, bfRealHandler, projectSimState, hid, ↓reduceIte, answer]
      cases htc : st.tCache id with
      | some t => simp [smul_smul, mul_comm t a]
      | none =>
        simp only [Option.map_none, PMF.map_comp, Function.comp_def]
        congr 1
        funext t
        refine Prod.ext (by rw [smul_smul, smul_smul, mul_comm t a])
          (BFRealState.ext (funext fun id' => ?_) rfl)
        by_cases h1 : id' = target
        · simp [h1, Ne.symm hid]
        · by_cases h2 : id' = id
          · subst h2
            simp [hid]
          · simp [h1, h2, Function.update_of_ne]
  | h2 w =>
    simp only [bfSimHandler, bfRealHandler, projectSimState, answer]
    cases hc2 : st.h2Cache w with
    | some v => simp
    | none => simp [PMF.map_comp, Function.comp_def]

/-- Once `h1Cache target = some v`, every transition of `bfRealHandler` preserves it. -/
private theorem bfRealHandler_preserves_h1 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (prog : OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) (v : P.G₀.Carrier d)
    (hv : st.h1Cache target = some v) :
    ∀ out ∈ ((OracleComp.interpret (bfRealHandler P d len target s) prog).run st).support,
      out.2.h1Cache target = some v := by
  rintro ⟨res, s'⟩ hout
  refine OracleComp.run_interpret_invariant (bfRealHandler P d len target s)
    (fun state => state.h1Cache target = some v) ?_ prog st hv res s' hout
  intro q' st' hst' ans next hnext
  cases q' with
  | h1 id' =>
    simp only [bfRealHandler, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨⟨_, c1'⟩, hc1', heq⟩
    cases heq
    by_cases h' : id' = target
    · subst h'
      simp only [answer, hst', PMF.mem_support_pure_iff] at hc1'
      cases hc1'; exact hst'
    · simp only [answer] at hc1'
      cases hlook : st'.h1Cache id' with
      | some _ =>
        simp only [hlook, PMF.mem_support_pure_iff] at hc1'
        cases hc1'; exact hst'
      | none =>
        simp only [hlook, PMF.mem_support_map_iff] at hc1'
        rcases hc1' with ⟨_, -, heq2⟩
        cases heq2
        simp [Function.update_of_ne (Ne.symm h'), hst']
  | extract id' =>
    by_cases h' : id' = target
    · subst h'
      simp only [bfRealHandler, ↓reduceIte, PMF.mem_support_pure_iff] at hnext
      cases hnext; exact hst'
    · simp only [bfRealHandler, h', ↓reduceIte, PMF.mem_support_map_iff] at hnext
      rcases hnext with ⟨⟨_, c1'⟩, hc1', heq⟩
      cases heq
      simp only [answer] at hc1'
      cases hlook : st'.h1Cache id' with
      | some _ =>
        simp only [hlook, PMF.mem_support_pure_iff] at hc1'
        cases hc1'; exact hst'
      | none =>
        simp only [hlook, PMF.mem_support_map_iff] at hc1'
        rcases hc1' with ⟨_, -, heq2⟩
        cases heq2
        simp [Function.update_of_ne (Ne.symm h'), hst']
  | h2 w =>
    simp only [bfRealHandler, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨⟨_, _⟩, _, heq⟩
    cases heq
    exact hst'

/-- Single-key presampling law for `bfRealHandler` on `H₁(target)`. -/
private theorem bfRealHandler_presample_target (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (prog : OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len)
    (ht : st.h1Cache target = none) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
      (OracleComp.interpret (bfRealHandler P d len target s) prog).run
        ⟨Function.update st.h1Cache target (some (b • P.G₀.generator d)), st.h2Cache⟩) =
      ((OracleComp.interpret (bfRealHandler P d len target s) prog).run st).bind fun out =>
        (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
          target out.2.h1Cache).map fun ⟨_, c1'⟩ => (out.1, ⟨c1', out.2.h2Cache⟩) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind, answer, ht,
      PMF.map_comp, Function.comp_def]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, PMF.monad_bind_eq_bind]
    cases q with
    | h1 id =>
      by_cases hid : id = target
      · subst hid
        simp only [bfRealHandler, answer_of_some _ _ _ _ (Function.update_self ..),
          answer_of_none _ _ _ ht, PMF.pure_map, PMF.pure_bind, PMF.map_comp, PMF.bind_map,
          PMF.bind_bind, Function.comp_def]
        refine congrArg _ (funext fun b => ?_)
        have hkeep :
            ((OracleComp.interpret (bfRealHandler P d len id s) (cont (b • P.G₀.generator d))).run
              ⟨Function.update st.h1Cache id (some (b • P.G₀.generator d)), st.h2Cache⟩).bind
              (fun out => (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
                (· • P.G₀.generator d)) id out.2.h1Cache).map
                fun ⟨_, c1'⟩ => (out.1, ⟨c1', out.2.h2Cache⟩)) =
            (OracleComp.interpret (bfRealHandler P d len id s) (cont (b • P.G₀.generator d))).run
              ⟨Function.update st.h1Cache id (some (b • P.G₀.generator d)), st.h2Cache⟩ := by
          have hpres := bfRealHandler_preserves_h1 P d len id s (cont (b • P.G₀.generator d))
            ⟨Function.update st.h1Cache id (some (b • P.G₀.generator d)), st.h2Cache⟩
            (b • P.G₀.generator d) (Function.update_self ..)
          calc _ = ((OracleComp.interpret (bfRealHandler P d len id s)
                (cont (b • P.G₀.generator d))).run
                ⟨Function.update st.h1Cache id (some (b • P.G₀.generator d)), st.h2Cache⟩).bind
                PMF.pure := by
                refine PMF.bind_congr_on_support _ _ _ fun out hout => ?_
                simp [answer, hpres out hout]
            _ = _ := PMF.bind_pure _
        exact hkeep.symm
      · simp only [bfRealHandler]
        cases hlook : st.h1Cache id with
        | some v =>
          simp only [answer, Function.update_of_ne hid, hlook, PMF.pure_map, PMF.pure_bind]
          exact ih v st ht
        | none =>
          simp only [answer, Function.update_of_ne hid, hlook, PMF.map_comp, Function.comp_def,
            PMF.bind_map, PMF.bind_bind]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun t => ?_)
          have hupd :
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b =>
                (OracleComp.interpret (bfRealHandler P d len target s)
                  (cont (t • P.G₀.generator d))).run
                  ⟨Function.update (Function.update st.h1Cache target (some (b • P.G₀.generator d)))
                    id (some (t • P.G₀.generator d)), st.h2Cache⟩) =
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b =>
                (OracleComp.interpret (bfRealHandler P d len target s)
                  (cont (t • P.G₀.generator d))).run
                  ⟨Function.update (Function.update st.h1Cache id (some (t • P.G₀.generator d)))
                    target (some (b • P.G₀.generator d)), st.h2Cache⟩) := by
            refine congrArg _ (funext fun b => ?_)
            rw [Function.update_comm (Ne.symm hid)]
          rw [hupd]
          have ht' : (⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)),
              st.h2Cache⟩ : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len).h1Cache target =
              none := by
            dsimp only
            rw [Function.update_of_ne (Ne.symm hid), ht]
          simpa only [answer, PMF.map_comp, Function.comp_def] using ih (t • P.G₀.generator d)
            ⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)), st.h2Cache⟩ ht'
    | extract id =>
      by_cases hid : id = target
      · subst hid
        simp only [bfRealHandler, ↓reduceIte, PMF.pure_bind]
        exact ih none st ht
      · simp only [bfRealHandler, hid, ↓reduceIte]
        cases hlook : st.h1Cache id with
        | some v =>
          simp only [answer, Function.update_of_ne hid, hlook, PMF.pure_map, PMF.pure_bind]
          exact ih (some (s • v)) st ht
        | none =>
          simp only [answer, Function.update_of_ne hid, hlook, PMF.map_comp, Function.comp_def,
            PMF.bind_map, PMF.bind_bind]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun t => ?_)
          have hupd :
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b =>
                (OracleComp.interpret (bfRealHandler P d len target s)
                  (cont (some (s • (t • P.G₀.generator d))))).run
                  ⟨Function.update (Function.update st.h1Cache target (some (b • P.G₀.generator d)))
                    id (some (t • P.G₀.generator d)), st.h2Cache⟩) =
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b =>
                (OracleComp.interpret (bfRealHandler P d len target s)
                  (cont (some (s • (t • P.G₀.generator d))))).run
                  ⟨Function.update (Function.update st.h1Cache id (some (t • P.G₀.generator d)))
                    target (some (b • P.G₀.generator d)), st.h2Cache⟩) := by
            refine congrArg _ (funext fun b => ?_)
            rw [Function.update_comm (Ne.symm hid)]
          rw [hupd]
          have ht' : (⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)),
              st.h2Cache⟩ : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len).h1Cache target =
              none := by
            dsimp only
            rw [Function.update_of_ne (Ne.symm hid), ht]
          simpa only [answer, PMF.map_comp, Function.comp_def] using
            ih (some (s • (t • P.G₀.generator d)))
              ⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)), st.h2Cache⟩ ht'
    | h2 w =>
      simp only [bfRealHandler]
      cases hlook : st.h2Cache w with
      | some v =>
        simp only [answer_of_some _ _ _ _ hlook, PMF.pure_map, PMF.pure_bind]
        exact ih v st ht
      | none =>
        simp only [answer_of_none _ _ _ hlook, PMF.map_comp, Function.comp_def, PMF.bind_map,
          PMF.bind_bind]
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun v => ?_)
        exact ih v ⟨st.h1Cache, Function.update st.h2Cache w (some v)⟩ ht

/-- The real DBDH world of `bfSelectiveToDBDH` equals `bfSelectiveROMGame` identically. -/
theorem eval_dbdhReal_bfSelectiveToDBDH (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
          bfSelectiveToDBDH P d len A bit
            (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
            (c • P.G₁.generator d) ((a * b * c) • P.GT.generator d)) =
      bfSelectiveROMGame P d len A bit := by
  simp only [bfSelectiveToDBDH, bfSelectiveROMGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun c => ?_)
  have hstep (b : ZMod (P.G₀.order d)) :
      ((OracleComp.interpret (bfSimHandler P d len A.target (a • P.G₀.generator d)
          (b • P.G₀.generator d)) (A.choose (a • P.G₁.generator d))).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).bind
        (fun out₁ =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len))
              ((a * b * c) • P.GT.generator d) out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (bfSimHandler P d len A.target (a • P.G₀.generator d)
                (b • P.G₀.generator d))
                (A.guess out₁.1.2.2 (c • P.G₁.generator d,
                  (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
                ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩).bind fun out₂ =>
              PMF.pure out₂.1) =
      ((OracleComp.interpret (bfRealHandler P d len A.target a)
          (A.choose (a • P.G₁.generator d))).run
          ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
            fun _ => none⟩).bind
        (fun out₁ =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len))
              ((a * b * c) • P.GT.generator d) out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (bfRealHandler P d len A.target a)
                (A.guess out₁.1.2.2 (c • P.G₁.generator d,
                  (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
                ⟨out₁.2.h1Cache, mask.2⟩).bind fun out₂ =>
              PMF.pure out₂.1) := by
    have h1 := OracleComp.run_interpret_map_state
      (bfSimHandler P d len A.target (a • P.G₀.generator d) (b • P.G₀.generator d))
      (bfRealHandler P d len A.target a)
      (projectSimState P d len A.target (b • P.G₀.generator d))
      (bfSimHandler_map_project P d len A.target a (b • P.G₀.generator d))
      (A.choose (a • P.G₁.generator d))
      (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)
    have hinit : projectSimState P d len A.target (b • P.G₀.generator d)
        (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len) =
        ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
          fun _ => none⟩ := by
      refine BFRealState.ext (funext fun id' => ?_) rfl
      by_cases h : id' = A.target <;> simp [projectSimState, BFSimState.empty, h]
    rw [hinit] at h1
    rw [← h1, PMF.bind_map]
    refine congrArg _ (funext fun out₁ => ?_)
    refine congrArg _ (funext fun mask => ?_)
    have h2 := OracleComp.run_interpret_map_state
      (bfSimHandler P d len A.target (a • P.G₀.generator d) (b • P.G₀.generator d))
      (bfRealHandler P d len A.target a)
      (projectSimState P d len A.target (b • P.G₀.generator d))
      (bfSimHandler_map_project P d len A.target a (b • P.G₀.generator d))
      (A.guess out₁.1.2.2 (c • P.G₁.generator d,
        (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))
      ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩
    have h2proj : projectSimState P d len A.target (b • P.G₀.generator d)
        ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩ =
        ⟨(projectSimState P d len A.target (b • P.G₀.generator d) out₁.2).h1Cache, mask.2⟩ := rfl
    rw [h2proj] at h2
    rw [← h2, PMF.bind_map]
    rfl
  simp_rw [hstep]
  have hpre := bfRealHandler_presample_target P d len A.target a
    (A.choose (a • P.G₁.generator d)) (BFRealState.empty ID (P.G₀.Carrier d) (P.GT.Carrier d) len)
    rfl
  have hbind :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        ((OracleComp.interpret (bfRealHandler P d len A.target a)
            (A.choose (a • P.G₁.generator d))).run
            ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
              fun _ => none⟩).bind fun out₁ =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len))
              ((a * b * c) • P.GT.generator d) out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (bfRealHandler P d len A.target a)
                (A.guess out₁.1.2.2 (c • P.G₁.generator d,
                  (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
                ⟨out₁.2.h1Cache, mask.2⟩).bind fun out₂ =>
              PMF.pure out₂.1) =
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        ((OracleComp.interpret (bfRealHandler P d len A.target a)
            (A.choose (a • P.G₁.generator d))).run
            ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
              fun _ => none⟩)).bind fun out₁ =>
        (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
            A.target out₁.2.h1Cache).bind fun qStar =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len))
              (c • P.pair d qStar.1 (a • P.G₁.generator d)) out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (bfRealHandler P d len A.target a)
                (A.guess out₁.1.2.2 (c • P.G₁.generator d,
                  (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
                ⟨qStar.2, mask.2⟩).bind fun out₂ =>
              PMF.pure out₂.1 := by
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun b => ?_)
    refine PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
    have hmem := bfRealHandler_preserves_h1 P d len A.target a (A.choose (a • P.G₁.generator d))
      ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)), fun _ => none⟩
      (b • P.G₀.generator d) (by simp) out₁ hout₁
    simp only [answer_of_some _ _ _ _ hmem, PMF.pure_bind, P.pair_smul_generator_smul_generator,
      smul_smul]
    have hmul : c * (b * a) = a * b * c := by ring
    rw [hmul]
  dsimp only [BFRealState.empty] at hpre
  rw [hbind, hpre, PMF.bind_bind]
  refine congrArg _ (funext fun out₁ => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  cases hlook : out₁.2.h1Cache A.target with
  | some qv => simp [answer_of_some _ _ _ _ hlook]
  | none =>
    simp only [answer_of_none _ _ _ hlook, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun qv => ?_)
    simp only [answer_of_some _ _ _ _ (Function.update_self ..), PMF.pure_bind]

/-! #### Random DBDH world: Identical-Until-Bad + One-Time Pad Invariance -/

/-- Idealized random-DBDH game that masks the challenge plaintext with an independent uniform
`u : BitVec len`, completely ignoring `z = δ • gT` during `H₂` queries. -/
private noncomputable def bfIdealRandomGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) : PMF (Bool × List (P.GT.Carrier d)) := do
  let out₁ ← (OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (A.choose u₁)).run
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)
  let u ← PMF.uniformOfFintype (BitVec len)
  let ct := (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ u)
  let out₂ ← (OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
    (A.guess out₁.1.2.2 ct)).run out₁.2
  return (out₂.1, out₂.2.h2Log)

/-- In `bfIdealRandomGame`, the `bit = false` and `bit = true` distributions are identical
because XOR with an independent uniform `u : BitVec len` is a bijection. -/
private theorem bfIdealRandomGame_false_eq_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d) :
    bfIdealRandomGame P d len A false u₀ u₁ v₀ w₁ =
      bfIdealRandomGame P d len A true u₀ u₁ v₀ w₁ := by
  simp only [bfIdealRandomGame, Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun out₁ => ?_)
  have hmask (m : BitVec len) :
      ((PMF.uniformOfFintype (BitVec len)).bind fun u =>
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
          (A.guess out₁.1.2.2 (w₁, m ^^^ u))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log)) =
      ((PMF.uniformOfFintype (BitVec len)).bind fun v =>
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
          (A.guess out₁.1.2.2 (w₁, v))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log)) := by
    simpa only [Equiv.xor_apply, BitVec.xor_comm] using
      PMF.uniformOfFintype_bind_equiv (Equiv.xor m) (fun v =>
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
          (A.guess out₁.1.2.2 (w₁, v))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log))
  exact (hmask out₁.1.1).trans (hmask out₁.1.2.1).symm

/-- Length of `h2Log` grows by at most the `isH2Query` query cost of an oracle program. -/
private theorem bfSimHandler_h2Log_length_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d)
    (prog : OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (bound : ℕ) (hbound : h2QueryBound prog bound)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (out : α × BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (hout :
      out ∈ ((OracleComp.interpret (bfSimHandler P d len target u₀ v₀) prog).run st).support) :
    out.2.h2Log.length ≤ st.h2Log.length + bound := by
  induction hbound generalizing st with
  | pure a n =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hout
    cases hout
    dsimp only
    omega
  | liftBind q cont n _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨step, hstep, hcont⟩
    have hstepLen : step.2.h2Log.length ≤ st.h2Log.length + isH2Query q := by
      cases q with
      | h1 id =>
        by_cases hid : id = target
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
          cases hstep
          simp [isH2Query]
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨⟨_, _⟩, _, heq⟩
          cases heq
          simp [isH2Query]
      | extract id =>
        by_cases hid : id = target
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
          cases hstep
          simp [isH2Query]
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨⟨_, _⟩, _, heq⟩
          cases heq
          simp [isH2Query]
      | h2 w =>
        simp only [bfSimHandler, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨⟨_, _⟩, _, heq⟩
        cases heq
        simp [isH2Query]
    have hrest := ih step.1 step.2 hcont
    omega

/-- Preprogrammed `H₂` handler: identical to `bfSimHandler` except `H₂(z)` always returns `u`. -/
private noncomputable def bfSimHandlerProg (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len)
    (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h2 w =>
      if w = z then
        PMF.pure (u, ⟨st.tCache, Function.update st.h2Cache z (some u), w :: st.h2Log⟩)
      else
        bfSimHandler P d len target u₀ v₀ (.h2 w) st
    | q => bfSimHandler P d len target u₀ v₀ q st

private theorem bfSimHandler_untilBad (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len) :
    OracleComp.IdenticalUntilBad
      (bfSimHandlerProg P d len target u₀ v₀ z u)
      (bfSimHandler P d len target u₀ v₀)
      (fun st => z ∈ st.h2Log) where
  agree q st _ a st' hgood' := by
    cases q with
    | h1 _ => rfl
    | extract _ => rfl
    | h2 w =>
      by_cases hw : w = z
      · subst hw
        have hzero (h : (q : BFOracleQuery ID (P.GT.Carrier d)) →
            StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
              (BFOracleResp (P.G₀.Carrier d) len q))
            (hmem : ∀ x ∈ (h (.h2 w) st).support, w ∈ x.2.h2Log) :
            h (.h2 w) st (a, st') = 0 := by
          by_contra hnz
          exact hgood' (hmem (a, st') ((PMF.mem_support_iff _ _).mpr hnz))
        rw [hzero (bfSimHandlerProg P d len target u₀ v₀ w u) (by
            intro x hx
            simp only [bfSimHandlerProg, ↓reduceIte, PMF.mem_support_pure_iff] at hx
            cases hx
            exact List.mem_cons_self),
          hzero (bfSimHandler P d len target u₀ v₀) (by
            intro x hx
            simp only [bfSimHandler, PMF.mem_support_map_iff] at hx
            rcases hx with ⟨⟨_, _⟩, _, heq⟩
            cases heq
            exact List.mem_cons_self)]
      · simp [bfSimHandlerProg, hw]
  absorb_first q st hst x hx := by
    cases q with
    | h1 id =>
      by_cases hid : id = target
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        exact hx ▸ hst
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, heq⟩
        exact heq ▸ hst
    | extract id =>
      by_cases hid : id = target
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        exact hx ▸ hst
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, heq⟩
        exact heq ▸ hst
    | h2 w =>
      by_cases hw : w = z
      · simp only [bfSimHandlerProg, hw, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        cases hx
        exact List.mem_cons_of_mem _ hst
      · simp only [bfSimHandlerProg, hw, ↓reduceIte, bfSimHandler, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, heq⟩
        cases heq
        exact List.mem_cons_of_mem _ hst
  absorb_second q st hst x hx := by
    cases q with
    | h1 id =>
      by_cases hid : id = target
      · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        exact hx ▸ hst
      · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, heq⟩
        exact heq ▸ hst
    | extract id =>
      by_cases hid : id = target
      · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        exact hx ▸ hst
      · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, heq⟩
        exact heq ▸ hst
    | h2 w =>
      simp only [bfSimHandler, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, _⟩, _, heq⟩
      cases heq
      exact List.mem_cons_of_mem _ hst

/-- State-map equivalence: running `bfSimHandlerProg` and updating `h2Cache z := some u` at the end
is identical to running `bfSimHandler` from an already-updated state `h2Cache z := some u`. -/
private theorem bfSimHandlerProg_map_update (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len)
    (prog : OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    ((OracleComp.interpret (bfSimHandlerProg P d len target u₀ v₀ z u) prog).run st).map
        (fun out => (out.1, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
          out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
      (OracleComp.interpret (bfSimHandler P d len target u₀ v₀) prog).run
        ⟨st.tCache, Function.update st.h2Cache z (some u), st.h2Log⟩ :=
  OracleComp.run_interpret_map_state
    (bfSimHandlerProg P d len target u₀ v₀ z u)
    (bfSimHandler P d len target u₀ v₀)
    (fun s => ⟨s.tCache, Function.update s.h2Cache z (some u), s.h2Log⟩)
    (fun q' st' => by
      cases q' with
      | h1 id' =>
        by_cases hid' : id' = target
        · simp [bfSimHandlerProg, bfSimHandler, hid']
        · simp only [bfSimHandlerProg, bfSimHandler, hid', ↓reduceIte, answer]
          cases htc' : st'.tCache id' with
          | some _ => simp
          | none => simp [PMF.map_comp, Function.comp_def]
      | extract id' =>
        by_cases hid' : id' = target
        · simp [bfSimHandlerProg, bfSimHandler, hid']
        · simp only [bfSimHandlerProg, bfSimHandler, hid', ↓reduceIte, answer]
          cases htc' : st'.tCache id' with
          | some _ => simp
          | none => simp [PMF.map_comp, Function.comp_def]
      | h2 w' =>
        by_cases hw' : w' = z
        · subst hw'
          simp [bfSimHandlerProg, bfSimHandler, answer, Function.update_self]
        · simp only [bfSimHandlerProg, bfSimHandler, hw', ↓reduceIte, answer,
            Function.update_of_ne hw']
          cases hc' : st'.h2Cache w' with
          | some _ => simp
          | none =>
            simp only [PMF.map_comp, Function.comp_def]
            congr 1
            funext v'
            refine Prod.ext rfl (BFSimState.ext rfl ?_ rfl)
            exact Function.update_comm hw' _ _ _)
    prog st

/-- Replacing lazy `H₂(z)` by pre-sampled `u ← BitVec len` in `bfSelectiveToDBDH` leaves the
game law unchanged. -/
private theorem bfSimHandler_presample_h2 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d)
    (prog : OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (hz : st.h2Cache z = none) :
    ((PMF.uniformOfFintype (BitVec len)).bind fun u =>
      ((OracleComp.interpret (bfSimHandlerProg P d len target u₀ v₀ z u) prog).run st).map
        fun out => (out.1, u, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
          out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
    ((OracleComp.interpret (bfSimHandler P d len target u₀ v₀) prog).run st).bind fun out =>
      (answer (fun _ => PMF.uniformOfFintype (BitVec len)) z out.2.h2Cache).map
        fun ⟨u, c2'⟩ => (out.1, u, (⟨out.2.tCache, c2', out.2.h2Log⟩ :
          BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.pure_map, answer_of_none _ _ _ hz, PMF.map_comp, Function.comp_def]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, PMF.monad_bind_eq_bind, PMF.map_bind]
    cases q with
    | h1 id =>
      by_cases hid : id = target
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.pure_bind]
        exact ih v₀ st hz
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte]
        cases htc : st.tCache id with
        | some t =>
          simp only [answer_of_some _ _ _ _ htc, PMF.pure_map, PMF.pure_bind]
          exact ih (t • P.G₀.generator d) st hz
        | none =>
          simp only [answer_of_none _ _ _ htc, PMF.map_comp, Function.comp_def, PMF.bind_map,
            PMF.bind_bind]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun t => ?_)
          exact ih (t • P.G₀.generator d)
            ⟨Function.update st.tCache id (some t), st.h2Cache, st.h2Log⟩ hz
    | extract id =>
      by_cases hid : id = target
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte, PMF.pure_bind]
        exact ih none st hz
      · simp only [bfSimHandlerProg, bfSimHandler, hid, ↓reduceIte]
        cases htc : st.tCache id with
        | some t =>
          simp only [answer_of_some _ _ _ _ htc, PMF.pure_map, PMF.pure_bind]
          exact ih (some (t • u₀)) st hz
        | none =>
          simp only [answer_of_none _ _ _ htc, PMF.map_comp, Function.comp_def, PMF.bind_map,
            PMF.bind_bind]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun t => ?_)
          exact ih (some (t • u₀))
            ⟨Function.update st.tCache id (some t), st.h2Cache, st.h2Log⟩ hz
    | h2 w =>
      by_cases hw : w = z
      · subst hw
        simp only [bfSimHandlerProg, bfSimHandler, ↓reduceIte, answer_of_none _ _ _ hz,
          PMF.pure_bind, PMF.map_comp, Function.comp_def, PMF.bind_map, PMF.bind_bind]
        refine congrArg _ (funext fun u => ?_)
        have hmap := bfSimHandlerProg_map_update P d len target u₀ v₀ w u (cont u)
          ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩
        have hupd_idem :
            Function.update (Function.update st.h2Cache w (some u)) w (some u) =
              Function.update st.h2Cache w (some u) := Function.update_idem ..
        rw [hupd_idem] at hmap
        have hpres :
            ∀ out ∈ ((OracleComp.interpret (bfSimHandler P d len target u₀ v₀) (cont u)).run
                ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩).support,
              out.2.h2Cache w = some u := by
          rintro ⟨res, s'⟩ hout
          refine OracleComp.run_interpret_invariant (bfSimHandler P d len target u₀ v₀)
            (fun s => s.h2Cache w = some u) ?_ (cont u)
            ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩
            (Function.update_self ..) res s' hout
          intro q' st' hst' ans next hnext
          cases q' with
          | h1 id' =>
            by_cases hid' : id' = target
            · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_pure_iff] at hnext
              cases hnext; exact hst'
            · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_map_iff] at hnext
              rcases hnext with ⟨⟨_, _⟩, _, heq⟩
              cases heq; exact hst'
          | extract id' =>
            by_cases hid' : id' = target
            · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_pure_iff] at hnext
              cases hnext; exact hst'
            · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_map_iff] at hnext
              rcases hnext with ⟨⟨_, _⟩, _, heq⟩
              cases heq; exact hst'
          | h2 w' =>
            simp only [bfSimHandler, PMF.mem_support_map_iff] at hnext
            rcases hnext with ⟨⟨_, c2'⟩, hc2', heq⟩
            cases heq
            by_cases hw' : w' = w
            · subst hw'
              simp only [answer, hst', PMF.mem_support_pure_iff] at hc2'
              cases hc2'; exact hst'
            · simp only [answer] at hc2'
              cases hlook' : st'.h2Cache w' with
              | some _ =>
                simp only [hlook', PMF.mem_support_pure_iff] at hc2'
                cases hc2'; exact hst'
              | none =>
                simp only [hlook', PMF.mem_support_map_iff] at hc2'
                rcases hc2' with ⟨_, -, heq2⟩
                cases heq2
                simp [Function.update_of_ne (Ne.symm hw'), hst']
        have hrhs :
            ((OracleComp.interpret (bfSimHandler P d len target u₀ v₀) (cont u)).run
                ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩).bind
              (fun out => (answer (fun _ => PMF.uniformOfFintype (BitVec len)) w out.2.h2Cache).map
                fun ⟨u', c2'⟩ => (out.1, u', (⟨out.2.tCache, c2', out.2.h2Log⟩ :
                  BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
            ((OracleComp.interpret (bfSimHandler P d len target u₀ v₀) (cont u)).run
                ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩).map
              fun out => (out.1, u, out.2) := by
          refine PMF.bind_congr_on_support _ _ _ fun out hout => ?_
          simp [answer_of_some _ _ _ _ (hpres out hout)]
        rw [hrhs, ← hmap, PMF.map_comp]
        rfl
      · simp only [bfSimHandlerProg, bfSimHandler, hw, ↓reduceIte]
        cases hlook : st.h2Cache w with
        | some v =>
          simp only [answer_of_some _ _ _ _ hlook, PMF.pure_map, PMF.pure_bind]
          exact ih v ⟨st.tCache, st.h2Cache, w :: st.h2Log⟩ hz
        | none =>
          simp only [answer_of_none _ _ _ hlook, PMF.map_comp, Function.comp_def, PMF.bind_map,
            PMF.bind_bind]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun v => ?_)
          have hz' : (⟨st.tCache, Function.update st.h2Cache w (some v), w :: st.h2Log⟩ :
              BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len).h2Cache z = none := by
            dsimp only
            rw [Function.update_of_ne (Ne.symm hw), hz]
          exact ih v ⟨st.tCache, Function.update st.h2Cache w (some v), w :: st.h2Log⟩ hz'

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  calc μ.toOuterMeasure s ≤ μ.toOuterMeasure Set.univ :=
        μ.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

/-- Distance between `bfSelectiveToDBDH` at a fixed `z` and `bfIdealRandomGame` is bounded by the
probability that `bfIdealRandomGame` logs `z` as an `H₂` query. -/
private theorem advantage_bfSelectiveToDBDH_ideal_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) :
    (Game.advantage
      (bfSelectiveToDBDH P d len A bit u₀ u₁ v₀ w₁ z)
      ((bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁).map Prod.fst) : ℝ) ≤
    ((bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁).toOuterMeasure {p | z ∈ p.2}).toReal := by
  let combined (u : BitVec len) :
      OracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) Bool :=
    A.choose u₁ >>= fun out₁ =>
      A.guess out₁.2.2 (w₁, (if bit then out₁.2.1 else out₁.1) ^^^ u)
  have hideal :
      bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁ =
      (PMF.uniformOfFintype (BitVec len)).bind fun u =>
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (combined u)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).map
          fun out => (out.1, out.2.h2Log) := by
    simp only [bfIdealRandomGame, combined, OracleComp.run_interpret_bind, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind]
    rw [PMF.bind_comm]
    rfl
  have hreal :
      bfSelectiveToDBDH P d len A bit u₀ u₁ v₀ w₁ z =
      (PMF.uniformOfFintype (BitVec len)).bind fun u =>
        ((OracleComp.interpret (bfSimHandlerProg P d len A.target u₀ v₀ z u) (combined u)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).map Prod.fst := by
    simp only [bfSelectiveToDBDH, combined, OracleComp.run_interpret_bind, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind]
    have hpre := bfSimHandler_presample_h2 P d len A.target u₀ v₀ z (A.choose u₁)
      (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len) rfl
    have hstep :
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (A.choose u₁)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).bind (fun out₁ =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len)) z out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
              (A.guess out₁.1.2.2 (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
              ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩).bind fun out₂ => PMF.pure out₂.1) =
        (((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (A.choose u₁)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).bind fun out₁ =>
          (answer (fun _ => PMF.uniformOfFintype (BitVec len)) z out₁.2.h2Cache).map
            fun ⟨u, c2'⟩ => (out₁.1, u, (⟨out₁.2.tCache, c2', out₁.2.h2Log⟩ :
              BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))).bind
          fun ⟨res₁, u, st₁⟩ =>
            ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀)
              (A.guess res₁.2.2 (w₁, (if bit then res₁.2.1 else res₁.1) ^^^ u))).run st₁).map
              Prod.fst := by
      simp only [PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
    rw [hstep, ← hpre, PMF.bind_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.bind_map]
    refine congrArg _ (funext fun out₁ => ?_)
    have hmap := bfSimHandlerProg_map_update P d len A.target u₀ v₀ z u
      (A.guess out₁.1.2.2 (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ u)) out₁.2
    dsimp only [Function.comp_def]
    rw [← hmap, PMF.map_comp]
    rfl
  rw [hreal, hideal, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hbad_eq :
      (((PMF.uniformOfFintype (BitVec len)).bind fun u =>
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (combined u)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).map
          fun out => (out.1, out.2.h2Log)).toOuterMeasure {p | z ∈ p.2}).toReal =
      ∑ u : BitVec len,
        ((PMF.uniformOfFintype (BitVec len)) u).toReal *
          (((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (combined u)).run
            (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).toOuterMeasure
              {out | z ∈ out.2.h2Log}).toReal := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hterm (u : BitVec len) :
        (((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (combined u)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).map
          fun out => (out.1, out.2.h2Log)).toOuterMeasure {p | z ∈ p.2} =
        ((OracleComp.interpret (bfSimHandler P d len A.target u₀ v₀) (combined u)).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).toOuterMeasure
            {out | z ∈ out.2.h2Log} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    simp_rw [hterm]
    rw [ENNReal.tsum_toReal_eq (fun u => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _))), tsum_fintype]
    exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
  rw [hbad_eq, Game.coe_advantage]
  simp only [Game.coe_succProbability, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)),
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)), tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hub := (bfSimHandler_untilBad P d len A.target u₀ v₀ z u).abs_sub_le (combined u)
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len) (fun out => PMF.pure out.1) true
  rw [(bfSimHandler_untilBad P d len A.target u₀ v₀ z u).bad_eq (combined u)
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)] at hub
  simpa only [PMF.map, Function.comp_def] using hub

/-- **Selective-ID Random-Oracle Security of Basic Boneh–Franklin IBE under Decision BDH**
(Section II.B & IV.A, ): for any selective-ID adversary `A` making at most
`Q₁` queries to `H₂` in `choose` and `Q₂` queries to `H₂` in `guess`, the IND-sID-CPA advantage
is bounded by the sum of the two Decision BDH distinguishing advantages of `bfSelectiveToDBDH`
plus `2 * (Q₁ + Q₂) / q`. -/
theorem bfSelectiveROMAdvantage_le_dbdh_add (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len Q₁ Q₂ : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (hQ₁ : ∀ mpk, h2QueryBound (A.choose mpk) Q₁)
    (hQ₂ : ∀ st ct, h2QueryBound (A.guess st ct) Q₂) :
    (Game.advantage (bfSelectiveROMGame P d len A false)
      (bfSelectiveROMGame P d len A true) : ℝ) ≤
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            bfSelectiveToDBDH P d len A false
              (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
              (c • P.G₁.generator d) ((a * b * c) • P.GT.generator d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e =>
              bfSelectiveToDBDH P d len A false
                (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
                (c • P.G₁.generator d) (e • P.GT.generator d)) : ℝ) +
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            bfSelectiveToDBDH P d len A true
              (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
              (c • P.G₁.generator d) ((a * b * c) • P.GT.generator d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e =>
              bfSelectiveToDBDH P d len A true
                (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
                (c • P.G₁.generator d) (e • P.GT.generator d)) : ℝ) +
    2 * ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
  let real (b : Bool) : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
          bfSelectiveToDBDH P d len A b
            (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
            (c • P.G₁.generator d) ((a * b₀ * c) • P.GT.generator d)
  let rand (b : Bool) : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e =>
            bfSelectiveToDBDH P d len A b
              (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
              (c • P.G₁.generator d) (e • P.GT.generator d)
  let ideal (b : Bool) : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
          (bfIdealRandomGame P d len A b
            (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
            (c • P.G₁.generator d)).map Prod.fst
  have hideal_eq : ideal false = ideal true := by
    simp only [ideal]
    congr 1 with a : 1; congr 1 with b₀ : 1; congr 1 with c : 1
    rw [bfIdealRandomGame_false_eq_true]
  have hrand_ideal (b : Bool) :
      (Game.advantage (rand b) (ideal b) : ℝ) ≤
        ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
    have hinner (a b₀ c : ZMod (P.G₀.order d)) :
        (Game.advantage
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e =>
            bfSelectiveToDBDH P d len A b
              (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
              (c • P.G₁.generator d) (e • P.GT.generator d))
          ((bfIdealRandomGame P d len A b
            (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
            (c • P.G₁.generator d)).map Prod.fst) : ℝ) ≤
        ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
      let μ := bfIdealRandomGame P d len A b
        (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
        (c • P.G₁.generator d)
      have havg :
          (Game.advantage
            ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e =>
              bfSelectiveToDBDH P d len A b
                (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
                (c • P.G₁.generator d) (e • P.GT.generator d))
            (μ.map Prod.fst) : ℝ) ≤
          ∑ e : ZMod (P.G₀.order d),
            (PMF.uniformOfFintype (ZMod (P.G₀.order d)) e).toReal *
              (μ.toOuterMeasure {p | e • P.GT.generator d ∈ p.2}).toReal := by
        rw [(PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (μ.map Prod.fst)).symm,
          Game.coe_advantage]
        simp only [Game.coe_succProbability, PMF.bind_apply]
        rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
          ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)), tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact advantage_bfSelectiveToDBDH_ideal_le P d len A b
          (a • P.G₀.generator d) (a • P.G₁.generator d) (b₀ • P.G₀.generator d)
          (c • P.G₁.generator d) (e • P.GT.generator d)
      refine havg.trans ?_
      have hlen : ∀ p ∈ μ.support, p.2.length ≤ Q₁ + Q₂ := by
        intro p hp
        simp only [μ, bfIdealRandomGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
        rcases hp with ⟨out₁, hout₁, u, -, out₂, hout₂, rfl⟩
        have h1 := bfSimHandler_h2Log_length_le P d len A.target
          (a • P.G₀.generator d) (b₀ • P.G₀.generator d) _ Q₁ (hQ₁ _) _ _ hout₁
        have h2 := bfSimHandler_h2Log_length_le P d len A.target
          (a • P.G₀.generator d) (b₀ • P.G₀.generator d) _ Q₂ (hQ₂ _ _) _ _ hout₂
        simp only [BFSimState.empty, List.length_nil, zero_add] at h1
        dsimp only
        omega
      have hcard_hit (log : List (P.GT.Carrier d)) (hlog : log.length ≤ Q₁ + Q₂) :
          (Finset.univ.filter fun e : ZMod (P.G₀.order d) =>
            e • P.GT.generator d ∈ log).card ≤ Q₁ + Q₂ := by
        have hsub : (Finset.univ.filter fun e : ZMod (P.G₀.order d) =>
            e • P.GT.generator d ∈ log).image (· • P.GT.generator d) ⊆ log.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
        have hle1 : (Finset.univ.filter fun e : ZMod (P.G₀.order d) =>
            e • P.GT.generator d ∈ log).card ≤ log.toFinset.card := by
          rw [← Finset.card_image_of_injective _ (P.GT.toFamily.smul_generator_injective d)]
          exact Finset.card_le_card hsub
        exact hle1.trans ((List.toFinset_card_le log).trans hlog)
      have hsum_enn :
          ∑' e : ZMod (P.G₀.order d),
            PMF.uniformOfFintype (ZMod (P.G₀.order d)) e *
              μ.toOuterMeasure {p | e • P.GT.generator d ∈ p.2} ≤
          ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) := by
        have hexp (e : ZMod (P.G₀.order d)) :
            μ.toOuterMeasure {p | e • P.GT.generator d ∈ p.2} =
              ∑' p, if e • P.GT.generator d ∈ p.2 then μ p else 0 := by
          rw [PMF.toOuterMeasure_apply]
          congr 1; funext p; simp [Set.indicator_apply]
        simp_rw [hexp, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        calc ∑' p, ∑' e : ZMod (P.G₀.order d),
              PMF.uniformOfFintype (ZMod (P.G₀.order d)) e *
                (if e • P.GT.generator d ∈ p.2 then μ p else 0)
            ≤ ∑' p, μ p * (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) := by
              refine tsum_le_tsum fun p => ?_
              by_cases hp : p ∈ μ.support
              · have h1 :
                    ∑' e : ZMod (P.G₀.order d),
                      PMF.uniformOfFintype (ZMod (P.G₀.order d)) e *
                        (if e • P.GT.generator d ∈ p.2 then μ p else 0) =
                    μ p * ((Finset.univ.filter fun e : ZMod (P.G₀.order d) =>
                      e • P.GT.generator d ∈ p.2).card : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
                  rw [tsum_fintype]
                  simp only [PMF.uniformOfFintype_apply, ZMod.card, mul_ite, mul_zero,
                    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
                  ring
                rw [h1, div_eq_mul_inv, mul_assoc]
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit p.2 (hlen p hp))
                    zero_le) zero_le
              · have h0 : μ p = 0 := by rwa [PMF.mem_support_iff, not_not] at hp
                simp [h0]
          _ = ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hreal_sum := ENNReal.toReal_mono
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
          (by exact_mod_cast (P.G₀.prime_order d).ne_zero))
        hsum_enn
      rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _))),
        tsum_fintype] at hreal_sum
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast] at hreal_sum
      exact hreal_sum
    have hnn : Game.advantage (rand b) (ideal b) ≤
        ⟨((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ), by positivity⟩ := by
      refine Game.advantage_bind_le_nnreal _ _ _ fun a =>
        Game.advantage_bind_le_nnreal _ _ _ fun b₀ =>
          Game.advantage_bind_le_nnreal _ _ _ fun c => ?_
      exact_mod_cast hinner a b₀ c
    exact_mod_cast hnn
  rw [← eval_dbdhReal_bfSelectiveToDBDH P d len A false,
    ← eval_dbdhReal_bfSelectiveToDBDH P d len A true]
  change (Game.advantage (real false) (real true) : ℝ) ≤
    (Game.advantage (real false) (rand false) : ℝ) +
    (Game.advantage (real true) (rand true) : ℝ) +
    2 * ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ)
  have ht1 : (Game.advantage (real false) (real true) : ℝ) ≤
      (Game.advantage (real false) (rand false) : ℝ) +
      (Game.advantage (rand false) (real true) : ℝ) := by
    exact_mod_cast Game.advantage_triangle (real false) (rand false) (real true)
  have ht2 : (Game.advantage (rand false) (real true) : ℝ) ≤
      (Game.advantage (rand false) (ideal false) : ℝ) +
      (Game.advantage (ideal true) (real true) : ℝ) := by
    rw [← hideal_eq]
    exact_mod_cast Game.advantage_triangle (rand false) (ideal false) (real true)
  have ht3 : (Game.advantage (ideal true) (real true) : ℝ) ≤
      (Game.advantage (rand true) (ideal true) : ℝ) +
      (Game.advantage (real true) (rand true) : ℝ) := by
    rw [Game.advantage_comm (rand true) (ideal true),
      Game.advantage_comm (real true) (rand true)]
    exact_mod_cast Game.advantage_triangle (ideal true) (rand true) (real true)
  have hb0 := hrand_ideal false
  have hb1 := hrand_ideal true
  have h2 : 2 * ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) =
      ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) + ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
    ring
  linarith

end SelectiveROM

end Cslib.Crypto
