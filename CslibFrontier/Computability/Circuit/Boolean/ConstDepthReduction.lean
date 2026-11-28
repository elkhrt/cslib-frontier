module

public import Mathlib.Computability.Language
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Circuit Complexity Classes and Constant-Depth Oracle Reductions

Fixed-width binary alphabet encodings, constant-depth circuit complexity classes
(`AC0`, `ACC0`, `TC0`, `NC1`), and constant-depth oracle reductions via polynomial-size,
constant-depth unbounded fan-in Boolean circuits with polynomial-arity oracle gates.

## Main definitions

* `AlphabetEncoding`, `boolEncoding`, `canonicalEncoding`, `encodeWord`, `encodeLang`
* `InAC0`, `InACC0`, `InTC0`, `InNC1`, `UnboundedOracleOp`, `unboundedOracleSignature`,
  `unboundedOracleInterp`, `CDReducesBool`, `CDReduces`, `CDEquiv`, `TC0Poly`, `InTC0Poly`
* `unboundedDNF`, `validEncodingCircuit`

## Main results

* `CDReducesBool.refl`, `CDReducesBool.trans`, `CDReducesBool.mem_constDepth`
* `CDReduces.of_localMap`, `CDReduces.of_localMap_guarded`, `CDReduces.of_uniformHom`,
  `CDReduces.of_encoding_change`, `inAC0_iff_of_encoding`, `inACC0_iff_of_encoding`
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Fixed-width binary encodings of finite alphabets -/

/-- A fixed-width injective binary encoding of an alphabet `α`. -/
structure AlphabetEncoding (α : Type*) where
  /-- Bit-width $k \ge 1$ of each encoded letter. -/
  width : ℕ
  /-- The encoding width is positive. -/
  pos : 0 < width
  /-- Encoding of a single letter as a bit-string of length `width`. -/
  encode : α → BitString width
  /-- Distinct letters have distinct bit-string encodings. -/
  injective : Function.Injective encode

/-- The trivial width-1 encoding of `Bool`. -/
@[expose] def boolEncoding : AlphabetEncoding Bool where
  width := 1
  pos := Nat.one_pos
  encode b := fun _ => b
  injective _ _ h := congrFun h 0

/-- Canonical fixed-width binary encoding of any finite alphabet `α` using
$\lceil \log_2 |\alpha| \rceil + 1$ bits per letter. -/
noncomputable def canonicalEncoding (α : Type*) [Fintype α] : AlphabetEncoding α where
  width := Nat.clog 2 (Fintype.card α) + 1
  pos := Nat.succ_pos _
  encode a i := (Fintype.equivFin α a).val.testBit i.val
  injective a b h := by
    apply (Fintype.equivFin α).injective
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < Nat.clog 2 (Fintype.card α) + 1
    · exact congrFun h ⟨k, hk⟩
    · have hpow : Fintype.card α ≤ 2 ^ (Nat.clog 2 (Fintype.card α) + 1) :=
        (Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have ha : (Fintype.equivFin α a).val < 2 ^ k :=
        lt_of_lt_of_le (lt_of_lt_of_le (Fintype.equivFin α a).isLt hpow)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hb : (Fintype.equivFin α b).val < 2 ^ k :=
        lt_of_lt_of_le (lt_of_lt_of_le (Fintype.equivFin α b).isLt hpow)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

/-- Binary encoding of a word $w \in \alpha^*$ by concatenating the fixed-width encodings of its
letters. -/
def encodeWord {α : Type*} (E : AlphabetEncoding α) (w : List α) : List Bool :=
  w.flatMap (fun a => List.ofFn (E.encode a))

@[simp]
theorem encodeWord_nil {α : Type*} (E : AlphabetEncoding α) : encodeWord E [] = [] := by
  unfold encodeWord; rfl

@[simp]
theorem encodeWord_cons {α : Type*} (E : AlphabetEncoding α) (a : α) (w : List α) :
    encodeWord E (a :: w) = List.ofFn (E.encode a) ++ encodeWord E w := by
  unfold encodeWord; rfl

@[simp]
theorem encodeWord_append {α : Type*} (E : AlphabetEncoding α) (u v : List α) :
    encodeWord E (u ++ v) = encodeWord E u ++ encodeWord E v := by
  simp [encodeWord, List.flatMap_append]

@[simp]
theorem encodeWord_length {α : Type*} (E : AlphabetEncoding α) (w : List α) :
    (encodeWord E w).length = w.length * E.width := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- `encodeWord E` is injective on `List α`. -/
theorem encodeWord_injective {α : Type*} (E : AlphabetEncoding α) :
    Function.Injective (encodeWord E) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have := congrArg List.length h
      simp [encodeWord_length] at this
      have := E.pos; omega
  | cons a u ih =>
    cases v with
    | nil =>
      have := congrArg List.length h
      simp [encodeWord_length] at this
      have := E.pos; omega
    | cons b v =>
      simp only [encodeWord_cons] at h
      have hlen : (List.ofFn (E.encode a)).length = (List.ofFn (E.encode b)).length := by simp
      have ⟨h1, h2⟩ := List.append_inj h hlen
      have hab : a = b := E.injective (List.ofFn_injective h1)
      rw [hab, ih h2]

/-- On `Bool` with `boolEncoding`, `encodeWord` is the identity. -/
@[simp]
theorem encodeWord_boolEncoding (w : List Bool) : encodeWord boolEncoding w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [encodeWord_cons, ih]; rfl

/-- Binary-encoded language associated to `L : Language α` under `E : AlphabetEncoding α`. -/
@[expose] def encodeLang {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Language Bool :=
  { x | ∃ w ∈ L, encodeWord E w = x }

/-- Characterization of membership in `encodeLang E L`. -/
theorem mem_encodeLang_iff {α : Type*} {E : AlphabetEncoding α} {L : Language α}
    {x : List Bool} : x ∈ encodeLang E L ↔ ∃ w ∈ L, encodeWord E w = x := Iff.rfl

@[simp]
theorem encodeWord_mem_encodeLang {α : Type*} (E : AlphabetEncoding α) {L : Language α}
    {w : List α} : encodeWord E w ∈ encodeLang E L ↔ w ∈ L :=
  ⟨fun ⟨_, hu, h⟩ => encodeWord_injective E h ▸ hu, fun h => ⟨w, h, rfl⟩⟩

@[simp]
theorem encodeLang_boolEncoding (L : Language Bool) : encodeLang boolEncoding L = L := by
  ext x
  simp [mem_encodeLang_iff]

/-- The `n`-th bit of `encodeWord E (List.ofFn w)` (at index `i * E.width + j`) is
`E.encode (w i) j`. -/
theorem encodeWord_ofFn_getElem {α : Type*} (E : AlphabetEncoding α) {r : ℕ} (w : Fin r → α)
    (i : Fin r) (j : Fin E.width)
    (h : i.val * E.width + j.val < (encodeWord E (List.ofFn w)).length) :
    (encodeWord E (List.ofFn w))[i.val * E.width + j.val] = E.encode (w i) j := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    revert h
    refine Fin.cases ?_ ?_ i
    · intro h
      simp only [List.ofFn_succ, encodeWord_cons, Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem_append_left (by simp [j.isLt]), List.getElem_ofFn]
    · intro i' h
      simp only [List.ofFn_succ, encodeWord_cons]
      have hge : (List.ofFn (E.encode (w 0))).length ≤ i'.succ.val * E.width + j.val := by
        simp only [List.length_ofFn, Fin.val_succ, Nat.add_mul, one_mul]
        omega
      rw [List.getElem_append_right hge]
      have hidx : i'.succ.val * E.width + j.val - (List.ofFn (E.encode (w 0))).length =
          i'.val * E.width + j.val := by
        simp only [List.length_ofFn, Fin.val_succ, Nat.add_mul, one_mul]
        omega
      have hlt' : i'.val * E.width + j.val <
          (encodeWord E (List.ofFn (fun k => w k.succ))).length := by
        simp only [encodeWord_length, List.length_ofFn]
        have := i'.isLt
        calc i'.val * E.width + j.val < i'.val * E.width + E.width := Nat.add_lt_add_left j.isLt _
          _ = (i'.val + 1) * E.width := by ring
          _ ≤ r * E.width := Nat.mul_le_mul_right _ this
      simpa only [hidx] using ih (fun k => w k.succ) i' hlt'

/-- Complexity class membership for languages over arbitrary alphabets via fixed-width binary
encoding `E`. -/
@[expose] def InAC0 {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Prop :=
  encodeLang E L ∈ AC0

/-- Membership in $\mathsf{ACC}^0$ via binary encoding `E`. -/
@[expose] def InACC0 {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Prop :=
  encodeLang E L ∈ ACC0

/-- Membership in $\mathsf{TC}^0$ (`Cslib.Circuits.Boolean.TC0`) via binary encoding `E`. -/
@[expose] def InTC0 {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Prop :=
  encodeLang E L ∈ TC0

/-- Membership in $\mathsf{NC}^1$ (`Cslib.Circuits.Boolean.NC 1`) via binary encoding `E`. -/
@[expose] def InNC1 {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Prop :=
  encodeLang E L ∈ NC 1

/-! ### Constant-depth oracle circuits and $\le_{\mathrm{cd}}$ reductions -/

/-- Operations of an unbounded fan-in Boolean oracle circuit: unbounded AND/OR/NOT gates together
with oracle query gates of arbitrary arity `q`. -/
inductive UnboundedOracleOp : Type
  /-- Standard unbounded fan-in Boolean gate (`not`, `and m`, `or m`). -/
  | base (op : Unbounded.Op)
  /-- Oracle query gate of arity `q`. -/
  | query (q : ℕ)
  deriving DecidableEq

/-- Arity of an `UnboundedOracleOp`. -/
abbrev UnboundedOracleOp.arity : UnboundedOracleOp → ℕ
  | .base op => op.arity
  | .query q => q

/-- Oracle query arity: `0` for Boolean gates and `q` for `.query q`. -/
@[expose] def UnboundedOracleOp.queryArity : UnboundedOracleOp → ℕ
  | .base _ => 0
  | .query q => q

/-- Signature of unbounded fan-in circuits with oracle gates. -/
abbrev unboundedOracleSignature : Signature :=
  ⟨UnboundedOracleOp, UnboundedOracleOp.arity⟩

/-- Interpretation of `unboundedOracleSignature` relative to an oracle language
`B : Language Bool`. -/
@[expose] noncomputable def unboundedOracleInterp (B : Language Bool) :
    Interpretation unboundedOracleSignature Bool
  | .base op, x => Unbounded.interpretation op x
  | .query q, x => B.slice q x

@[simp]
theorem unboundedOracleInterp_base (B : Language Bool) (op : Unbounded.Op)
    (x : Fin op.arity → Bool) :
    unboundedOracleInterp B (.base op) x = Unbounded.interpretation op x := rfl

@[simp]
theorem unboundedOracleInterp_query (B : Language Bool) (q : ℕ) (x : Fin q → Bool) :
    unboundedOracleInterp B (.query q) x = B.slice q x := rfl

/-- Embedding of `Unbounded.signature` into `unboundedOracleSignature`. -/
@[expose] def toUnboundedOracle : Unbounded.signature.Hom unboundedOracleSignature :=
  ⟨UnboundedOracleOp.base, fun _ => rfl⟩

/-- `toUnboundedOracle` preserves Boolean semantics relative to any oracle `B`. -/
instance instPreservesToUnboundedOracle (B : Language Bool) :
    toUnboundedOracle.Preserves Unbounded.interpretation (unboundedOracleInterp B) :=
  ⟨fun _ _ => rfl⟩

/-- Weight function marking oracle gates whose arity exceeds `r`. -/
@[expose] def overQueryArity (r : ℕ) (op : UnboundedOracleOp) : ℕ :=
  if op.queryArity ≤ r then 0 else 1

/-- Every oracle query gate in circuit `C` has arity at most `r`. -/
@[expose] def OracleArityAtMost {n m : ℕ} (C : Circuit unboundedOracleSignature n m)
    (r : ℕ) : Prop :=
  C.program.cost (overQueryArity r) = 0

theorem oracleArityAtMost_iff {n m : ℕ} (C : Circuit unboundedOracleSignature n m) (r : ℕ) :
    OracleArityAtMost C r ↔ ∀ k, (C.program.lines k).op.queryArity ≤ r := by
  unfold OracleArityAtMost
  rw [Program.cost_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h k
    have hk := h k (Finset.mem_univ k)
    unfold overQueryArity at hk
    by_contra hgt
    simp [hgt] at hk
  · intro h k _
    simp [overQueryArity, h k]

theorem oracleArityAtMost_mono {n m : ℕ} {C : Circuit unboundedOracleSignature n m} {r₁ r₂ : ℕ}
    (h : OracleArityAtMost C r₁) (hle : r₁ ≤ r₂) : OracleArityAtMost C r₂ := by
  rw [oracleArityAtMost_iff] at h ⊢
  exact fun k => (h k).trans hle

theorem oracleArityAtMost_mapOp {n m : ℕ} (C : Circuit Unbounded.signature n m) (r : ℕ) :
    OracleArityAtMost (C.mapOp toUnboundedOracle) r := by
  change (C.program.mapOp toUnboundedOracle).cost (overQueryArity r) = 0
  rw [Program.cost_mapOp]
  have : (overQueryArity r ∘ toUnboundedOracle) = fun _ => 0 := by
    funext op
    change (if 0 ≤ r then 0 else 1) = 0
    simp
  rw [this, Program.cost_const, Nat.zero_mul]

theorem oracleArityAtMost_oneGate_query {n : ℕ} (q : ℕ) (args : Fin q → Fin n) {r : ℕ}
    (hqr : q ≤ r) :
    OracleArityAtMost (Circuit.oneGate (σ := unboundedOracleSignature) (.query q) args) r := by
  unfold OracleArityAtMost
  rw [Circuit.cost_program_oneGate]
  simp [overQueryArity, UnboundedOracleOp.queryArity, hqr]

theorem oracleArityAtMost_comp {n k m : ℕ} {D : Circuit unboundedOracleSignature k m}
    {C : Circuit unboundedOracleSignature n k} {r : ℕ}
    (hD : OracleArityAtMost D r) (hC : OracleArityAtMost C r) :
    OracleArityAtMost (D.comp C) r := by
  unfold OracleArityAtMost at *
  rw [Circuit.cost_program_comp, hC, hD]

theorem oracleArityAtMost_append {n m p : ℕ} {C : Circuit unboundedOracleSignature n m}
    {D : Circuit unboundedOracleSignature n p} {r : ℕ}
    (hC : OracleArityAtMost C r) (hD : OracleArityAtMost D r) :
    OracleArityAtMost (C.append D) r := by
  unfold OracleArityAtMost at *
  rw [Circuit.cost_program_append, hC, hD]

theorem oracleArityAtMost_pi {n m : ℕ} {cs : Fin m → Circuit unboundedOracleSignature n 1} {r : ℕ}
    (h : ∀ j, OracleArityAtMost (cs j) r) :
    OracleArityAtMost (Circuit.pi cs) r := by
  unfold OracleArityAtMost at *
  rw [Circuit.cost_program_pi]
  exact Finset.sum_eq_zero fun j _ => h j

/-- Constant-depth reduction $A \le_{\mathrm{cd}} B$ on binary languages
: `A` is decided by a polynomial-size, constant-depth unbounded fan-in circuit family
with `B`-oracle gates of polynomially bounded arity.
-/
@[expose] def CDReducesBool (A B : Language Bool) : Prop :=
  ∃ (d : ℕ) (s r : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded r ∧
    ∀ n, ∃ C : Circuit unboundedOracleSignature n 1,
      C.Computes (unboundedOracleInterp B) (single (A.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ OracleArityAtMost C (r n)

/-- Constant-depth equivalence on binary languages. -/
@[expose] def CDEquivBool (A B : Language Bool) : Prop :=
  CDReducesBool A B ∧ CDReducesBool B A

/-- Constant-depth reduction $L_1 \le_{\mathrm{cd}} L_2$ on arbitrary alphabets relative to
fixed-width binary encodings `E₁`, `E₂`. -/
@[expose] def CDReduces {α β : Type*} (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    (L₁ : Language α) (L₂ : Language β) : Prop :=
  CDReducesBool (encodeLang E₁ L₁) (encodeLang E₂ L₂)

/-- Constant-depth equivalence $L_1 \equiv_{\mathrm{cd}} L_2$ relative to encodings `E₁`, `E₂`. -/
@[expose] def CDEquiv {α β : Type*} (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    (L₁ : Language α) (L₂ : Language β) : Prop :=
  CDReduces E₁ E₂ L₁ L₂ ∧ CDReduces E₂ E₁ L₂ L₁

/-- Polynomial-fan-in $\mathsf{TC}^0$: binary languages constant-depth reducible to `majority`. -/
@[expose] def TC0Poly : Set (Language Bool) :=
  { L | CDReducesBool L (Language.ofSlices majority) }

/-- Membership in `TC0Poly` via binary encoding `E`. -/
@[expose] def InTC0Poly {α : Type*} (E : AlphabetEncoding α) (L : Language α) : Prop :=
  encodeLang E L ∈ TC0Poly

/-- Reflexivity of constant-depth reductions: $A \le_{\mathrm{cd}} A$. -/
theorem CDReducesBool.refl (A : Language Bool) : CDReducesBool A A := by
  refine ⟨1, fun _ => 1, fun n => n, by fun_prop, by fun_prop, fun n => ?_⟩
  refine ⟨Circuit.oneGate (σ := unboundedOracleSignature) (.query n) id, ?_,
    (Circuit.depth_oneGate _ _).le, le_rfl, oracleArityAtMost_oneGate_query n id le_rfl⟩
  intro x; funext j; rfl

/-- Every language in $\mathsf{AC}^0$ constant-depth reduces to any oracle language `B`. -/
theorem CDReducesBool.of_mem_AC0 {A B : Language Bool} (hA : A ∈ AC0) :
    CDReducesBool A B := by
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hA
  refine ⟨d, s, fun _ => 0, hs, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ⟨C.mapOp toUnboundedOracle, hCc.mapOp, by simpa using hCd, by simpa using hCs,
    oracleArityAtMost_mapOp C 0⟩

/-- Inlining lemma: if $A \le_{\mathrm{cd}} B$ and $B \in \mathrm{ConstDepth}(I)$ for any basis
`I` extending `Unbounded`, then $A \in \mathrm{ConstDepth}(I)$. -/
theorem CDReducesBool.mem_constDepth {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.signature.Hom σ) [φ.Preserves Unbounded.interpretation I]
    {A B : Language Bool} (hred : CDReducesBool A B) (hB : B ∈ ConstDepth I) :
    A ∈ ConstDepth I := by
  obtain ⟨d₁, s₁, r₁, hs₁, hr₁, hC⟩ := hred
  obtain ⟨d₂, s₂, hs₂, hD⟩ := ConstDepth.mem_iff.1 hB
  obtain ⟨c₂, e₂, hce₂⟩ := polynomiallyBounded_iff_le.1 hs₂
  refine ConstDepth.mem_iff.2 ⟨d₁ * max 1 d₂, fun n => s₁ n * max 1 (c₂ * (r₁ n + 1) ^ e₂),
    by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs, hCr⟩ := hC n
  choose D hDc hDd hDs using hD
  let impl : ∀ op : unboundedOracleSignature.Op, Circuit σ op.arity 1
    | .base op => (Circuit.oneGate (σ := Unbounded.signature) op id).mapOp φ
    | .query q => D q
  have himpl : ∀ op, (impl op).Computes I (single (unboundedOracleInterp B op)) := by
    intro op x; funext j
    cases op with
    | base op =>
      simp only [impl, Circuit.eval_mapOp (I := Unbounded.interpretation),
        Circuit.eval_oneGate, single_apply, unboundedOracleInterp_base]; rfl
    | query q => exact congrFun (hDc q x) j
  refine ⟨C.simulate impl, fun x => (congrFun (C.eval_simulate impl himpl) x).trans (hCc x),
    ?_, ?_⟩
  · have hdepth_op : ∀ op, (impl op).depth ≤ max 1 d₂ := by
      intro op
      cases op with
      | base op => simp [impl]
      | query q => exact (hDd q).trans (le_max_right 1 d₂)
    calc (C.simulate impl).depth ≤ C.depthWith (fun op => (impl op).depth) :=
          C.depth_simulate_le impl
      _ ≤ C.depthWith (fun _ => max 1 d₂) := C.depthWith_mono hdepth_op
      _ ≤ max 1 d₂ * C.depth := C.depthWith_le_mul_depth fun _ => le_rfl
      _ ≤ max 1 d₂ * d₁ := Nat.mul_le_mul_left _ hCd
      _ = d₁ * max 1 d₂ := Nat.mul_comm _ _
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hfan := (oracleArityAtMost_iff C (r₁ n)).1 hCr
    calc ∑ k, (impl (C.program.lines k).op).size
        ≤ ∑ _k : Fin C.size, max 1 (c₂ * (r₁ n + 1) ^ e₂) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hfan k
          cases hop : (C.program.lines k).op with
          | base op => exact le_max_left 1 _
          | query q =>
            rw [hop, UnboundedOracleOp.queryArity] at hk
            have hq : (D q).size ≤ c₂ * (r₁ n + 1) ^ e₂ :=
              (hDs q).trans ((hce₂ q).trans
                (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) e₂)))
            exact hq.trans (le_max_right 1 _)
      _ = C.size * max 1 (c₂ * (r₁ n + 1) ^ e₂) := by simp
      _ ≤ s₁ n * max 1 (c₂ * (r₁ n + 1) ^ e₂) := Nat.mul_le_mul_right _ hCs

theorem CDReducesBool.mem_AC0 {A B : Language Bool} (h : CDReducesBool A B) (hB : B ∈ AC0) :
    A ∈ AC0 :=
  h.mem_constDepth (Signature.Hom.id _) hB

theorem CDReducesBool.mem_AC0Mod {q : ℕ} {A B : Language Bool} (h : CDReducesBool A B)
    (hB : B ∈ AC0Mod q) : A ∈ AC0Mod q :=
  h.mem_constDepth Unbounded.toExt hB

theorem CDReducesBool.mem_ACC0 {A B : Language Bool} (h : CDReducesBool A B) (hB : B ∈ ACC0) :
    A ∈ ACC0 := by
  rw [mem_ACC0_iff] at hB ⊢
  obtain ⟨q, hq, hBq⟩ := hB
  exact ⟨q, hq, h.mem_AC0Mod hBq⟩

theorem CDReducesBool.mem_TC0 {A B : Language Bool} (h : CDReducesBool A B) (hB : B ∈ TC0) :
    A ∈ TC0 :=
  h.mem_constDepth Unbounded.toExt hB

/-- `TC0Poly ⊆ TC0`: every language constant-depth reducible to `majority` lies in `TC0`. -/
theorem TC0Poly_subset_TC0 : TC0Poly ⊆ TC0 :=
  fun _ h => h.mem_TC0 majority_mem_TC0

/-- Transitivity of constant-depth reductions: $A \le_{\mathrm{cd}} B \le_{\mathrm{cd}} C \implies
A \le_{\mathrm{cd}} C$. -/
theorem CDReducesBool.trans {A B C : Language Bool}
    (hAB : CDReducesBool A B) (hBC : CDReducesBool B C) : CDReducesBool A C := by
  obtain ⟨d₁, s₁, r₁, hs₁, hr₁, hC₁⟩ := hAB
  obtain ⟨d₂, s₂, r₂, hs₂, hr₂, hC₂⟩ := hBC
  obtain ⟨cs₂, es₂, hcs₂⟩ := polynomiallyBounded_iff_le.1 hs₂
  obtain ⟨cr₂, er₂, hcr₂⟩ := polynomiallyBounded_iff_le.1 hr₂
  refine ⟨d₁ * max 1 d₂,
    fun n => s₁ n * max 1 (cs₂ * (r₁ n + 1) ^ es₂),
    fun n => cr₂ * (r₁ n + 1) ^ er₂,
    by fun_prop, by fun_prop, fun n => ?_⟩
  obtain ⟨C₁, hC₁c, hC₁d, hC₁s, hC₁r⟩ := hC₁ n
  choose D hDc hDd hDs hDr using hC₂
  let impl : ∀ op : unboundedOracleSignature.Op, Circuit unboundedOracleSignature op.arity 1
    | .base op => Circuit.oneGate (.base op) id
    | .query q => D q
  have himpl : ∀ op,
      (impl op).Computes (unboundedOracleInterp C) (single (unboundedOracleInterp B op)) := by
    intro op x; funext j
    cases op with
    | base op => rfl
    | query q => exact congrFun (hDc q x) j
  refine ⟨C₁.simulate impl, fun x => (congrFun (C₁.eval_simulate impl himpl) x).trans (hC₁c x),
    ?_, ?_, ?_⟩
  · have hdepth_op : ∀ op, (impl op).depth ≤ max 1 d₂ := by
      intro op
      cases op with
      | base op => simp [impl]
      | query q => exact (hDd q).trans (le_max_right 1 d₂)
    calc (C₁.simulate impl).depth ≤ C₁.depthWith (fun op => (impl op).depth) :=
          C₁.depth_simulate_le impl
      _ ≤ C₁.depthWith (fun _ => max 1 d₂) := C₁.depthWith_mono hdepth_op
      _ ≤ max 1 d₂ * C₁.depth := C₁.depthWith_le_mul_depth fun _ => le_rfl
      _ ≤ max 1 d₂ * d₁ := Nat.mul_le_mul_left _ hC₁d
      _ = d₁ * max 1 d₂ := Nat.mul_comm _ _
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hfan := (oracleArityAtMost_iff C₁ (r₁ n)).1 hC₁r
    calc ∑ k, (impl (C₁.program.lines k).op).size
        ≤ ∑ _k : Fin C₁.size, max 1 (cs₂ * (r₁ n + 1) ^ es₂) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hfan k
          cases hop : (C₁.program.lines k).op with
          | base op => exact le_max_left 1 _
          | query q =>
            rw [hop, UnboundedOracleOp.queryArity] at hk
            have hpow := Nat.mul_le_mul_left cs₂
              (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) es₂)
            exact ((hDs q).trans ((hcs₂ q).trans hpow)).trans (le_max_right 1 _)
      _ = C₁.size * max 1 (cs₂ * (r₁ n + 1) ^ es₂) := by simp
      _ ≤ s₁ n * max 1 (cs₂ * (r₁ n + 1) ^ es₂) := Nat.mul_le_mul_right _ hC₁s
  · unfold OracleArityAtMost
    rw [Circuit.cost_program_simulate, Program.cost_eq_sum]
    have hfan := (oracleArityAtMost_iff C₁ (r₁ n)).1 hC₁r
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hfan k
    cases hop : (C₁.program.lines k).op with
    | base op =>
      change (Circuit.oneGate (σ := unboundedOracleSignature) (.base op) id).program.cost _ = 0
      rw [Circuit.cost_program_oneGate]
      simp [overQueryArity, UnboundedOracleOp.queryArity]
    | query q =>
      rw [hop, UnboundedOracleOp.queryArity] at hk
      have hq : r₂ q ≤ cr₂ * (r₁ n + 1) ^ er₂ :=
        (hcr₂ q).trans
          (Nat.mul_le_mul_left cr₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) er₂))
      exact oracleArityAtMost_mono (hDr q) hq

/-- Boolean closure of `CDReducesBool · B`: complement. -/
theorem CDReducesBool.compl {A B : Language Bool} (h : CDReducesBool A B) :
    CDReducesBool Aᶜ B := by
  obtain ⟨d, s, r, hs, hr, hC⟩ := h
  refine ⟨d + 1, fun n => s n + 1, r, by fun_prop, hr, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs, hCr⟩ := hC n
  refine ⟨Unbounded.notCircuit toUnboundedOracle C, fun x => ?_, ?_, ?_, ?_⟩
  · funext j
    rw [Unbounded.eval_notCircuit, congrFun (hCc x) 0, single_apply, single_apply,
      Language.slice_compl]
  · exact (Unbounded.depth_notCircuit_le C).trans (Nat.add_le_add_right hCd 1)
  · rw [Unbounded.size_notCircuit]; exact Nat.add_le_add_right hCs 1
  · exact oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _) hCr

/-- Boolean closure of `CDReducesBool · B`: intersection. -/
theorem CDReducesBool.inf {A₁ A₂ B : Language Bool}
    (h₁ : CDReducesBool A₁ B) (h₂ : CDReducesBool A₂ B) : CDReducesBool (A₁ ⊓ A₂) B := by
  obtain ⟨d₁, s₁, r₁, hs₁, hr₁, hC₁⟩ := h₁
  obtain ⟨d₂, s₂, r₂, hs₂, hr₂, hC₂⟩ := h₂
  refine ⟨max d₁ d₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (r₁ n) (r₂ n),
    by fun_prop, by fun_prop, fun n => ?_⟩
  obtain ⟨C₁, hC₁c, hC₁d, hC₁s, hC₁r⟩ := hC₁ n
  obtain ⟨C₂, hC₂c, hC₂d, hC₂s, hC₂r⟩ := hC₂ n
  refine ⟨Unbounded.binCircuit toUnboundedOracle (.and 2) rfl C₁ C₂, fun x => ?_, ?_, ?_, ?_⟩
  · funext j
    rw [Unbounded.eval_binCircuit_and, congrFun (hC₁c x) 0, congrFun (hC₂c x) 0,
      single_apply, single_apply, single_apply, Language.slice_inf]
  · exact (Unbounded.depth_binCircuit_le _ rfl C₁ C₂).trans
      (Nat.add_le_add_right (max_le_max hC₁d hC₂d) 1)
  · rw [Unbounded.size_binCircuit]; dsimp only; omega
  · exact oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
      (oracleArityAtMost_append (oracleArityAtMost_mono hC₁r (le_max_left _ _))
        (oracleArityAtMost_mono hC₂r (le_max_right _ _)))

/-- Boolean closure of `CDReducesBool · B`: union. -/
theorem CDReducesBool.sup {A₁ A₂ B : Language Bool}
    (h₁ : CDReducesBool A₁ B) (h₂ : CDReducesBool A₂ B) : CDReducesBool (A₁ ⊔ A₂) B := by
  have h := (h₁.compl.inf h₂.compl).compl
  rwa [show (A₁ᶜ ⊓ A₂ᶜ)ᶜ = A₁ ⊔ A₂ by simp [compl_inf]] at h

/-- Constant-depth many-one reduction via a polynomial-size constant-depth unbounded circuit family
computing output length `m n` bits fed into a single oracle query of arity `m n`. -/
theorem CDReducesBool.of_unbounded_manyOne {A B : Language Bool} {d : ℕ} {s m : ℕ → ℕ}
    (hs : PolynomiallyBounded s) (hm : PolynomiallyBounded m)
    (hF : ∀ n, ∃ F : Circuit Unbounded.signature n (m n),
      F.depth ≤ d ∧ F.size ≤ s n ∧
      ∀ x : BitString n, A.slice n x = B.slice (m n) (F.eval Unbounded.interpretation x)) :
    CDReducesBool A B := by
  refine ⟨d + 1, fun n => s n + 1, m, by fun_prop, hm, fun n => ?_⟩
  obtain ⟨F, hFd, hFs, hFc⟩ := hF n
  let Q : Circuit unboundedOracleSignature (m n) 1 :=
    Circuit.oneGate (σ := unboundedOracleSignature) (.query (m n)) id
  refine ⟨Q.comp (F.mapOp toUnboundedOracle), fun x => ?_, ?_, ?_, ?_⟩
  · funext j
    rw [Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact (hFc x).symm
  · exact (Circuit.depth_comp_le _ _).trans (by
      rw [Circuit.depth_oneGate, Circuit.depth_mapOp]; omega)
  · rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp]; dsimp only; omega
  · exact oracleArityAtMost_comp (oracleArityAtMost_oneGate_query (m n) id le_rfl)
      (oracleArityAtMost_mapOp F (m n))

/-- Projection/substitution reduction: feeding each of `m n` oracle inputs from an input bit or a
Boolean constant gives a constant-depth reduction. -/
theorem CDReducesBool.of_substitution {A B : Language Bool} {m : ℕ → ℕ}
    (hm : PolynomiallyBounded m)
    (hρ : ∀ n, ∃ ρ : Fin (m n) → Fin n ⊕ Bool,
      ∀ x : BitString n, A.slice n x = B.slice (m n) (fun j => (ρ j).elim x id)) :
    CDReducesBool A B := by
  refine CDReducesBool.of_unbounded_manyOne (d := 1) (s := fun n => m n) (by fun_prop) hm
    fun n => ?_
  obtain ⟨ρ, hρ⟩ := hρ n
  let bits : Fin (m n) → Circuit Unbounded.signature n 1 := fun j =>
    match ρ j with
    | .inl i => Circuit.wiring Unbounded.signature (fun _ => i)
    | .inr b => Unbounded.constCircuit (Signature.Hom.id _) b
  refine ⟨Circuit.pi bits, ?_, ?_, fun x => ?_⟩
  · exact Circuit.depth_pi_le bits fun j => by
      dsimp only [bits]; cases ρ j
      · exact (Circuit.depth_wiring (σ := Unbounded.signature) _).le.trans (Nat.zero_le 1)
      · exact Unbounded.depth_constCircuit_le _
  · rw [Circuit.size_pi]
    calc ∑ j : Fin (m n), (bits j).size ≤ ∑ _j : Fin (m n), 1 :=
          Finset.sum_le_sum fun j _ => by
            dsimp only [bits]; cases ρ j
            · exact Nat.zero_le 1
            · rw [Unbounded.size_constCircuit]
      _ = m n := by simp
  · rw [hρ x]
    congr 1
    funext j
    rw [Circuit.eval_pi]
    dsimp only [bits]
    cases h : ρ j with
    | inl i => rfl
    | inr b =>
      exact (Unbounded.eval_constCircuit (φ := Signature.Hom.id _) (I := Unbounded.interpretation)
        b x 0).symm

/-! ### Local DNF formulas and local-block $\mathsf{AC}^0$ reductions -/

/-- A literal formula over `Unbounded.signature`: `input i` if `b = true`, `¬ input i` if
`b = false`. -/
def unboundedLit {n : ℕ} (i : Fin n) (b : Bool) : Formula Unbounded.signature n :=
  if b then .input i else .gate .not (fun _ => .input i)

theorem eval_unboundedLit {n : ℕ} (i : Fin n) (b : Bool) (x : BitString n) :
    (unboundedLit i b).eval Unbounded.interpretation x = (x i == b) := by
  cases b <;> cases h : x i <;> simp [unboundedLit, h]

theorem depth_unboundedLit_le {n : ℕ} (i : Fin n) (b : Bool) :
    (unboundedLit i b).depth ≤ 1 := by
  cases b <;> simp [unboundedLit, Formula.depth]

theorem size_unboundedLit_le {n : ℕ} (i : Fin n) (b : Bool) :
    (unboundedLit i b).size ≤ 1 := by
  cases b <;> simp [unboundedLit, Formula.size]

/-- Depth-3 DNF formula over `Unbounded.signature` computing any `k`-bit function `f` applied to
selected wires `sel : Fin k → Fin n`. -/
noncomputable def unboundedDNF {n k : ℕ} (f : BitString k → Bool) (sel : Fin k → Fin n) :
    Formula Unbounded.signature n :=
  let e : Fin (2 ^ k) ≃ BitString k :=
    ((Fintype.equivFin (BitString k)).trans (finCongr (by simp))).symm
  .gate (.or (2 ^ k)) fun idx =>
    if f (e idx) then
      .gate (.and k) fun j => unboundedLit (sel j) (e idx j)
    else
      .gate (.or 0) Fin.elim0

theorem eval_unboundedDNF {n k : ℕ} (f : BitString k → Bool) (sel : Fin k → Fin n)
    (x : BitString n) :
    (unboundedDNF f sel).eval Unbounded.interpretation x = f (fun j => x (sel j)) := by
  classical
  let e : Fin (2 ^ k) ≃ BitString k :=
    ((Fintype.equivFin (BitString k)).trans (finCongr (by simp))).symm
  rw [Bool.eq_iff_iff]
  change decide (∃ idx : Fin (2 ^ k),
      (if f (e idx) then
        Formula.gate (Unbounded.Op.and k) (fun j => unboundedLit (sel j) (e idx j))
      else Formula.gate (Unbounded.Op.or 0) Fin.elim0).eval Unbounded.interpretation x = true) =
    true ↔ f (fun j => x (sel j)) = true
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨idx, hidx⟩
    by_cases hf : f (e idx) = true
    · simp only [hf, ↓reduceIte, Formula.eval_gate, Unbounded.interpretation_and,
        decide_eq_true_iff, eval_unboundedLit, beq_iff_eq] at hidx
      have heq : (fun j => x (sel j)) = e idx := funext hidx
      rwa [heq]
    · simp [hf] at hidx
  · intro hf
    refine ⟨e.symm (fun j => x (sel j)), ?_⟩
    simp [hf, eval_unboundedLit]

theorem depth_unboundedDNF_le {n k : ℕ} (f : BitString k → Bool) (sel : Fin k → Fin n) :
    (unboundedDNF f sel).depth ≤ 3 := by
  let e : Fin (2 ^ k) ≃ BitString k :=
    ((Fintype.equivFin (BitString k)).trans (finCongr (by simp))).symm
  change (Formula.gate (σ := Unbounded.signature) (.or (2 ^ k)) fun idx =>
      if f (e idx) then .gate (.and k) fun j => unboundedLit (sel j) (e idx j)
      else .gate (.or 0) Fin.elim0).depth ≤ 3
  rw [Formula.depth]
  have h1 : ∀ idx : Fin (2 ^ k), (if f (e idx) then
        Formula.gate (σ := Unbounded.signature) (.and k) (fun j => unboundedLit (sel j) (e idx j))
      else Formula.gate (σ := Unbounded.signature) (.or 0) Fin.elim0).depth ≤ 2 := by
    intro idx
    split_ifs
    · rw [Formula.depth]
      exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_unboundedLit_le _ _) 1
    · simp [Formula.depth]
  exact Nat.add_le_add_right (Finset.sup_le fun idx _ => h1 idx) 1

theorem size_unboundedDNF_le {n k : ℕ} (f : BitString k → Bool) (sel : Fin k → Fin n) :
    (unboundedDNF f sel).size ≤ 2 ^ k * (k + 1) + 1 := by
  let e : Fin (2 ^ k) ≃ BitString k :=
    ((Fintype.equivFin (BitString k)).trans (finCongr (by simp))).symm
  change (Formula.gate (σ := Unbounded.signature) (.or (2 ^ k)) fun idx =>
      if f (e idx) then .gate (.and k) fun j => unboundedLit (sel j) (e idx j)
      else .gate (.or 0) Fin.elim0).size ≤ 2 ^ k * (k + 1) + 1
  rw [Formula.size]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ idx : Fin (2 ^ k),
        (if f (e idx) then
          Formula.gate (σ := Unbounded.signature) (.and k) (fun j => unboundedLit (sel j) (e idx j))
        else Formula.gate (σ := Unbounded.signature) (.or 0) Fin.elim0).size
      ≤ ∑ _idx : Fin (2 ^ k), (k + 1) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        split_ifs
        · rw [Formula.size]
          refine Nat.add_le_add_right ?_ 1
          calc ∑ j : Fin k, (unboundedLit (sel j) (e idx j)).size ≤ ∑ _j : Fin k, 1 :=
                Finset.sum_le_sum fun j _ => size_unboundedLit_le _ _
            _ = k := by simp
        · simp [Formula.size]
    _ = 2 ^ k * (k + 1) := by simp

open Classical in
/-- Constant-depth circuit testing whether `x : BitString (r * E.width)` is a valid encoding
`encodeWord E w` of some word `w : List α` of length `r`. -/
noncomputable def validEncodingCircuit {α : Type*} (E : AlphabetEncoding α) (r : ℕ) :
    Circuit Unbounded.signature (r * E.width) 1 :=
  let isCode : BitString E.width → Bool := fun v => decide (∃ a : α, E.encode a = v)
  let blockCheck : Fin r → Formula Unbounded.signature (r * E.width) := fun i =>
    unboundedDNF isCode (fun j => ⟨i.val * E.width + j.val, by
      calc i.val * E.width + j.val < i.val * E.width + E.width := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * E.width := by ring
        _ ≤ r * E.width := Nat.mul_le_mul_right _ i.isLt⟩)
  (Formula.gate (σ := Unbounded.signature) (.and r) blockCheck).toCircuit

theorem eval_validEncodingCircuit {α : Type*} (E : AlphabetEncoding α) (r : ℕ)
    (x : BitString (r * E.width)) :
    (validEncodingCircuit E r).eval Unbounded.interpretation x 0 = true ↔
      ∃ w : Fin r → α, List.ofFn x = encodeWord E (List.ofFn w) := by
  classical
  unfold validEncodingCircuit
  rw [Formula.eval_toCircuit]
  simp only [Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
    eval_unboundedDNF]
  constructor
  · intro h
    choose w hw using h
    refine ⟨w, List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_⟩
    simp only [List.length_ofFn] at ht₁
    have hpos := E.pos
    let i : Fin r := ⟨t / E.width, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin E.width := ⟨t % E.width, Nat.mod_lt t hpos⟩
    have ht_eq : i.val * E.width + j.val = t := by
      simpa [i, j, Nat.mul_comm] using Nat.div_add_mod t E.width
    have hget := encodeWord_ofFn_getElem E w i j (by simpa [ht_eq] using ht₂)
    have hx_eq : x ⟨t, ht₁⟩ = x ⟨i.val * E.width + j.val, by omega⟩ :=
      congrArg x (Fin.ext ht_eq.symm)
    rw [List.getElem_ofFn, hx_eq, ← congrFun (hw i) j]
    simpa only [ht_eq] using hget.symm
  · rintro ⟨w, hw⟩ i
    refine ⟨w i, funext fun j => ?_⟩
    have hlt : i.val * E.width + j.val < r * E.width := by
      calc i.val * E.width + j.val < i.val * E.width + E.width := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * E.width := by ring
        _ ≤ r * E.width := Nat.mul_le_mul_right _ i.isLt
    have h1 := congrArg (fun l : List Bool => l[i.val * E.width + j.val]?) hw
    rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt]),
      List.getElem_ofFn, encodeWord_ofFn_getElem E w i j (by simp [hlt])] at h1
    exact (Option.some.inj h1).symm

theorem depth_validEncodingCircuit_le {α : Type*} (E : AlphabetEncoding α) (r : ℕ) :
    (validEncodingCircuit E r).depth ≤ 4 := by
  unfold validEncodingCircuit
  refine (Formula.depth_toCircuit_le _).trans ?_
  rw [Formula.depth]
  exact Nat.add_le_add_right (Finset.sup_le fun _ _ => depth_unboundedDNF_le _ _) 1

theorem size_validEncodingCircuit_le {α : Type*} (E : AlphabetEncoding α) (r : ℕ) :
    (validEncodingCircuit E r).size ≤ r * (2 ^ E.width * (E.width + 1) + 1) + 1 := by
  unfold validEncodingCircuit
  rw [Formula.size_toCircuit, Formula.size]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ i : Fin r, (unboundedDNF (n := r * E.width) (k := E.width) _ _).size
      ≤ ∑ _i : Fin r, (2 ^ E.width * (E.width + 1) + 1) :=
        Finset.sum_le_sum fun i _ => size_unboundedDNF_le _ _
    _ = r * (2 ^ E.width * (E.width + 1) + 1) := by simp

/-- General guarded local-block $\mathsf{AC}^0$ reduction between languages over arbitrary
alphabets: for each word length `r`, either `¬ P r` (so `L₁` has no words of length `r`) or every
output letter `j < M r` is either a constant `b : β` or `f (w i)` for a single input letter `w i`,
with `PolynomiallyBounded M`. -/
theorem CDReduces.of_localMap_guarded {α β : Type*}
    (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    {L₁ : Language α} {L₂ : Language β}
    (P : ℕ → Prop) (M : ℕ → ℕ) (hM : PolynomiallyBounded M)
    (hnone : ∀ r, ¬ P r → ∀ w : Fin r → α, List.ofFn w ∉ L₁)
    (hgen : ∀ r, P r → ∃ gen : Fin (M r) → (Fin r × (α → β)) ⊕ β,
      ∀ w : Fin r → α,
        List.ofFn w ∈ L₁ ↔
          List.ofFn (fun j => (gen j).elim (fun p => p.2 (w p.1)) id) ∈ L₂) :
    CDReduces E₁ E₂ L₁ L₂ := by
  classical
  obtain ⟨cM, eM, hMc⟩ := polynomiallyBounded_iff_le.1 hM
  let K₁ := 2 ^ E₁.width * (E₁.width + 1) + 1
  refine ⟨6, fun n => n * K₁ + cM * (n + 1) ^ eM * E₂.width * K₁ + 4,
    fun n => cM * (n + 1) ^ eM * E₂.width, by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases hdiv : E₁.width ∣ n ∧ P (n / E₁.width)
  · obtain ⟨⟨r, hr⟩, hPr⟩ := hdiv
    have hr_eq : n / E₁.width = r := by rw [hr, Nat.mul_div_cancel_left r E₁.pos]
    have hPr' : P r := hr_eq ▸ hPr
    have hr_le : r ≤ n := by
      have := E₁.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    have hmul : r * E₁.width = n := by rw [hr, Nat.mul_comm]
    obtain ⟨gen, hgen_spec⟩ := hgen r hPr'
    -- Reindex along `r * E₁.width = n`
    let validC : Circuit unboundedOracleSignature n 1 :=
      ((validEncodingCircuit E₁ r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    -- Build output bit circuits for `M r * E₂.width` bits
    let outBit : Fin (M r * E₂.width) → Circuit Unbounded.signature n 1 := fun pos =>
      let j : Fin (M r) := ⟨pos.val / E₂.width,
        Nat.div_lt_of_lt_mul (Nat.mul_comm (M r) E₂.width ▸ pos.isLt)⟩
      let b : Fin E₂.width := ⟨pos.val % E₂.width, Nat.mod_lt pos.val E₂.pos⟩
      match gen j with
      | .inr c => Unbounded.constCircuit (Signature.Hom.id _) (E₂.encode c b)
      | .inl (i, f) =>
        let fn : BitString E₁.width → Bool := fun v =>
          if h : ∃ a : α, E₁.encode a = v then E₂.encode (f (Classical.choose h)) b else false
        (unboundedDNF fn (fun t => ⟨i.val * E₁.width + t.val, by
          have : i.val * E₁.width + t.val < r * E₁.width := by
            calc i.val * E₁.width + t.val < i.val * E₁.width + E₁.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (i.val + 1) * E₁.width := by ring
              _ ≤ r * E₁.width := Nat.mul_le_mul_right _ i.isLt
          omega⟩)).toCircuit
    let mapC : Circuit unboundedOracleSignature n (M r * E₂.width) :=
      (Circuit.pi outBit).mapOp toUnboundedOracle
    let queryC : Circuit unboundedOracleSignature n 1 :=
      (Circuit.oneGate (σ := unboundedOracleSignature) (.query (M r * E₂.width)) id).comp mapC
    let fullC : Circuit unboundedOracleSignature n 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC queryC
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply]
      rw [Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Language.slice_eq_true_iff,
        mem_encodeLang_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang E₂ L₂)) x 0 = true ↔
          ∃ w : Fin r → α, List.ofFn x = encodeWord E₁ (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp]
        rw [eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
        · refine List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_
          have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]),
            List.getElem?_eq_getElem ht₂] at h1
          simpa using (Option.some.inj h1)
        · refine List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_
          have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem ht₂] at h1
          simpa using (Option.some.inj h1)
      have hquery : ∀ w : Fin r → α, List.ofFn x = encodeWord E₁ (List.ofFn w) →
          (queryC.eval (unboundedOracleInterp (encodeLang E₂ L₂)) x 0 = true ↔
            List.ofFn (fun j => (gen j).elim (fun p => p.2 (w p.1)) id) ∈ L₂) := by
        intro w hw
        simp only [queryC, mapC, Circuit.eval_comp, Circuit.eval_oneGate,
          unboundedOracleInterp_query, Language.slice_eq_true_iff,
          Circuit.eval_mapOp (I := Unbounded.interpretation)]
        have hbits : List.ofFn ((Circuit.pi outBit).eval Unbounded.interpretation x) =
            encodeWord E₂ (List.ofFn (fun j => (gen j).elim (fun p => p.2 (w p.1)) id)) := by
          refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
          simp only [List.length_ofFn] at ht₁
          let j : Fin (M r) := ⟨t / E₂.width,
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht₁)⟩
          let b : Fin E₂.width := ⟨t % E₂.width, Nat.mod_lt t E₂.pos⟩
          have ht_eq : j.val * E₂.width + b.val = t := by
            simpa [j, b, Nat.mul_comm] using Nat.div_add_mod t E₂.width
          rw [List.getElem_ofFn]
          simp only [Circuit.eval_pi]
          have hget := encodeWord_ofFn_getElem E₂
            (fun j => (gen j).elim (fun p => p.2 (w p.1)) id) j b (by simpa [ht_eq] using ht₂)
          rw [show (encodeWord E₂ _)[t] = E₂.encode ((gen j).elim (fun p => p.2 (w p.1)) id) b by
            simpa only [ht_eq] using hget]
          dsimp only [outBit]
          have hj_eq : (⟨t / E₂.width, _⟩ : Fin (M r)) = j := rfl
          have hb_eq : (⟨t % E₂.width, _⟩ : Fin E₂.width) = b := rfl
          cases hgj : gen j with
          | inr c =>
            exact Unbounded.eval_constCircuit (E₂.encode c b) x 0
          | inl p =>
            rcases p with ⟨i, f⟩
            rw [Formula.eval_toCircuit, eval_unboundedDNF]
            have hlt_i : ∀ t' : Fin E₁.width, i.val * E₁.width + t'.val < n := fun t' => by
              have : i.val * E₁.width + t'.val < r * E₁.width := by
                calc i.val * E₁.width + t'.val < i.val * E₁.width + E₁.width :=
                      Nat.add_lt_add_left t'.isLt _
                  _ = (i.val + 1) * E₁.width := by ring
                  _ ≤ r * E₁.width := Nat.mul_le_mul_right _ i.isLt
              omega
            have hblock : (fun t' : Fin E₁.width =>
                x ⟨i.val * E₁.width + t'.val, hlt_i t'⟩) = E₁.encode (w i) := by
              funext t'
              have hlt' := hlt_i t'
              have h1 := congrArg (fun l : List Bool => l[i.val * E₁.width + t'.val]?) hw
              rw [List.getElem?_eq_getElem (by simp [hlt']),
                List.getElem?_eq_getElem (by simp [hmul, hlt']),
                List.getElem_ofFn, encodeWord_ofFn_getElem E₁ w i t' (by simp [hmul, hlt'])] at h1
              exact Option.some.inj h1
            have hex : ∃ a : α, E₁.encode a =
                (fun t' : Fin E₁.width => x ⟨i.val * E₁.width + t'.val, hlt_i t'⟩) :=
              ⟨w i, hblock.symm⟩
            simp only [hex, ↓reduceDIte]
            have hch : Classical.choose hex = w i :=
              E₁.injective ((Classical.choose_spec hex).trans hblock)
            rw [hch]; rfl
        simp only [id_eq]
        rw [hbits, encodeWord_mem_encodeLang]
      constructor
      · rintro ⟨hv, hq⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hgen_spec w).mpr ((hquery w hw).mp hq), hw.symm⟩
      · rintro ⟨u, huL, huenc⟩
        have hulen : u.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right E₁.pos this
        let w : Fin r → α := fun i => u[i.val]'(by omega)
        have huw : List.ofFn w = u :=
          List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
        have hw : List.ofFn x = encodeWord E₁ (List.ofFn w) := by rw [huw, huenc]
        exact ⟨hvalid.mpr ⟨w, hw⟩, (hquery w hw).mpr ((hgen_spec w).mp (huw.symm ▸ huL))⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC queryC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le E₁ r)
      have hq : queryC.depth ≤ 4 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_oneGate]
        simp only [mapC, Circuit.depth_mapOp]
        have hpi : (Circuit.pi outBit).depth ≤ 3 := Circuit.depth_pi_le outBit fun pos => by
          dsimp only [outBit]
          cases gen _ with
          | inr c => exact (Unbounded.depth_constCircuit_le _).trans (by decide)
          | inl p => exact (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * K₁ + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le E₁ r
      have hq : queryC.size ≤ M r * E₂.width * K₁ + 1 := by
        simp only [queryC, mapC, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp,
          Circuit.size_pi]
        refine Nat.add_le_add_right ?_ 1
        calc ∑ pos : Fin (M r * E₂.width), (outBit pos).size
            ≤ ∑ _pos : Fin (M r * E₂.width), K₁ := Finset.sum_le_sum fun pos _ => by
              dsimp only [outBit]
              cases gen _ with
              | inr c =>
                rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _
              | inl p =>
                rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _
          _ = M r * E₂.width * K₁ := by simp
      have hMle : M r ≤ cM * (n + 1) ^ eM :=
        (hMc r).trans
          (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (Nat.add_le_add_right hr_le 1) eM))
      have h1 : r * K₁ ≤ n * K₁ := Nat.mul_le_mul_right K₁ hr_le
      have h2 : M r * E₂.width * K₁ ≤ cM * (n + 1) ^ eM * E₂.width * K₁ :=
        Nat.mul_le_mul_right K₁ (Nat.mul_le_mul_right E₂.width hMle)
      dsimp only; omega
    · have hMle : M r ≤ cM * (n + 1) ^ eM :=
        (hMc r).trans
          (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (Nat.add_le_add_right hr_le 1) eM))
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      exact oracleArityAtMost_comp
        (oracleArityAtMost_oneGate_query _ _ (Nat.mul_le_mul_right E₂.width hMle))
        (oracleArityAtMost_mapOp _ _)
  · -- `¬ (E₁.width ∣ n ∧ P (n / E₁.width))`: no word of bit-length `n` lies in `encodeLang E₁ L₁`
    refine ⟨Unbounded.constCircuit toUnboundedOracle false, fun x => ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
      symm; rw [Bool.eq_false_iff]; intro hmem
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
      obtain ⟨w, hwL, hwenc⟩ := hmem
      have hlen : w.length * E₁.width = n := by
        have := congrArg List.length hwenc; simpa [encodeWord_length] using this
      have hdvd : E₁.width ∣ n := ⟨w.length, by rw [← hlen, Nat.mul_comm]⟩
      have hdiv_eq : n / E₁.width = w.length := by
        rw [← hlen, Nat.mul_div_cancel _ E₁.pos]
      have hnotP : ¬ P w.length := fun hP => hdiv ⟨hdvd, hdiv_eq.symm ▸ hP⟩
      let wf : Fin w.length → α := fun i => w[i.val]
      have hwf : List.ofFn wf = w := List.ext_getElem (by simp) fun t _ _ => by simp [wf]
      exact hnone w.length hnotP wf (hwf.symm ▸ hwL)
    · exact (Unbounded.depth_constCircuit_le false).trans (by decide)
    · rw [Unbounded.size_constCircuit]; dsimp only; omega
    · exact oracleArityAtMost_mapOp _ _

/-- Unguarded local-block $\mathsf{AC}^0$ reduction. -/
theorem CDReduces.of_localMap {α β : Type*}
    (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    {L₁ : Language α} {L₂ : Language β}
    (M : ℕ → ℕ) (hM : PolynomiallyBounded M)
    (hgen : ∀ r, ∃ gen : Fin (M r) → (Fin r × (α → β)) ⊕ β,
      ∀ w : Fin r → α,
        List.ofFn w ∈ L₁ ↔
          List.ofFn (fun j => (gen j).elim (fun p => p.2 (w p.1)) id) ∈ L₂) :
    CDReduces E₁ E₂ L₁ L₂ :=
  CDReduces.of_localMap_guarded E₁ E₂ (fun _ => True) M hM
    (fun _ h => absurd trivial h) (fun r _ => hgen r)

/-- Encoding independence of $\le_{\mathrm{cd}}$: any language over `α` reduces to itself across
any two fixed-width binary encodings `E₁`, `E₂`. -/
theorem CDReduces.of_encoding_change {α : Type*}
    (E₁ E₂ : AlphabetEncoding α) (L : Language α) :
    CDReduces E₁ E₂ L L :=
  CDReduces.of_localMap E₁ E₂ id (by fun_prop) fun r =>
    ⟨fun i => .inl (i, id), fun w => by simp⟩

/-- Encoding independence of $\mathsf{AC}^0$ over finite alphabets. -/
theorem inAC0_iff_of_encoding {α : Type*} (E₁ E₂ : AlphabetEncoding α) (L : Language α) :
    InAC0 E₁ L ↔ InAC0 E₂ L :=
  ⟨fun h => (CDReduces.of_encoding_change E₂ E₁ L).mem_AC0 h,
   fun h => (CDReduces.of_encoding_change E₁ E₂ L).mem_AC0 h⟩

/-- Encoding independence of $\mathsf{ACC}^0$ over finite alphabets. -/
theorem inACC0_iff_of_encoding {α : Type*} (E₁ E₂ : AlphabetEncoding α) (L : Language α) :
    InACC0 E₁ L ↔ InACC0 E₂ L :=
  ⟨fun h => (CDReduces.of_encoding_change E₂ E₁ L).mem_ACC0 h,
   fun h => (CDReduces.of_encoding_change E₁ E₂ L).mem_ACC0 h⟩

/-- Encoding independence of $\mathsf{TC}^0$ over finite alphabets. -/
theorem inTC0_iff_of_encoding {α : Type*} (E₁ E₂ : AlphabetEncoding α) (L : Language α) :
    InTC0 E₁ L ↔ InTC0 E₂ L :=
  ⟨fun h => (CDReduces.of_encoding_change E₂ E₁ L).mem_TC0 h,
   fun h => (CDReduces.of_encoding_change E₁ E₂ L).mem_TC0 h⟩

/-- Encoding independence of `TC0Poly` over finite alphabets. -/
theorem inTC0Poly_iff_of_encoding {α : Type*} (E₁ E₂ : AlphabetEncoding α) (L : Language α) :
    InTC0Poly E₁ L ↔ InTC0Poly E₂ L :=
  ⟨fun h => (CDReduces.of_encoding_change E₂ E₁ L).trans h,
   fun h => (CDReduces.of_encoding_change E₁ E₂ L).trans h⟩

/-- Uniform-length homomorphic reduction with fixed prefix `p` and suffix `s`: if `∀ a, (h a).length
= c` and `w ∈ L₁ ↔ p ++ w.flatMap h ++ s ∈ L₂`, then `L₁ ≤_cd L₂`. -/
theorem CDReduces.of_uniformHom {α β : Type*}
    (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    {L₁ : Language α} {L₂ : Language β}
    (p s : List β) (c : ℕ) (h : α → List β) (hc : ∀ a, (h a).length = c)
    (hspec : ∀ w : List α, w ∈ L₁ ↔ p ++ w.flatMap h ++ s ∈ L₂) :
    CDReduces E₁ E₂ L₁ L₂ := by
  refine CDReduces.of_localMap E₁ E₂ (fun r => p.length + r * c + s.length) (by fun_prop)
    fun r => ?_
  let gen : Fin (p.length + r * c + s.length) → (Fin r × (α → β)) ⊕ β := fun j =>
    if hj1 : j.val < p.length then
      .inr p[j.val]
    else if hj2 : j.val < p.length + r * c then
      let off := j.val - p.length
      have hcpos : 0 < c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hzero : p.length + r * c = p.length := by rw [hc0, Nat.mul_zero, Nat.add_zero]
        omega
      let i : Fin r := ⟨off / c, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let k : ℕ := off % c
      have hk : k < c := Nat.mod_lt off hcpos
      .inl (i, fun a => (h a)[k]'(by rw [hc a]; exact hk))
    else
      .inr (s[j.val - (p.length + r * c)]'(by omega))
  refine ⟨gen, fun w => ?_⟩
  rw [hspec (List.ofFn w)]
  have hflat_len : ((List.ofFn w).flatMap h).length = r * c := by
    have : ∀ l : List α, (l.flatMap h).length = l.length * c := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, hc a, ih, Nat.succ_mul, Nat.add_comm]
    simpa using this (List.ofFn w)
  have hflat_get : ∀ (l : List α) (i : ℕ) (k : ℕ) (hi : i < l.length) (hk : k < c)
      (hidx : i * c + k < (l.flatMap h).length),
      (l.flatMap h)[i * c + k] = (h l[i])[k]'(by rw [hc]; exact hk) := by
    intro l
    induction l with
    | nil => intro i _ hi; cases hi
    | cons a l ih =>
      intro i k hi hk hidx
      simp only [List.flatMap_cons]
      cases i with
      | zero =>
        simp only [zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hc]; exact hk)]
      | succ i =>
        have hge : (h a).length ≤ (i + 1) * c + k := by
          rw [hc, Nat.add_mul, one_mul]; omega
        rw [List.getElem_append_right hge]
        have hsub : (i + 1) * c + k - (h a).length = i * c + k := by
          rw [hc, Nat.add_mul, one_mul]; omega
        have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
        have hidx' : i * c + k < (l.flatMap h).length := by
          simp only [List.flatMap_cons, List.length_append, hc, Nat.add_mul, one_mul] at hidx
          omega
        simpa only [hsub, List.getElem_cons_succ] using ih i k hi' hk hidx'
  suffices hlist :
      List.ofFn (fun j => (gen j).elim (fun q => q.2 (w q.1)) id) =
        p ++ (List.ofFn w).flatMap h ++ s by rw [hlist]
  refine List.ext_getElem (by simp [hflat_len, Nat.add_assoc]) fun t ht₁ ht₂ => ?_
  rw [List.getElem_ofFn]
  simp only [List.length_ofFn] at ht₁
  dsimp only [gen]
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp [hflat_len]; omega),
      List.getElem_append_left h1]; rfl
  · rw [List.getElem_append_left (by simp [hflat_len]; omega),
      List.getElem_append_right (by omega)]
    have hcpos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hzero : p.length + r * c = p.length := by rw [hc0, Nat.mul_zero, Nat.add_zero]
      omega
    have hoff : (t - p.length) / c * c + (t - p.length) % c = t - p.length := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (t - p.length) c
    have hi : (t - p.length) / c < (List.ofFn w).length := by
      rw [List.length_ofFn]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hidx : (t - p.length) / c * c + (t - p.length) % c < ((List.ofFn w).flatMap h).length := by
      rw [hoff, hflat_len]; omega
    have hg := hflat_get (List.ofFn w) ((t - p.length) / c) ((t - p.length) % c)
      hi (Nat.mod_lt _ hcpos) hidx
    simpa [hoff] using hg.symm
  · rw [List.getElem_append_right (by simp [hflat_len]; omega)]
    simp only [List.length_append, hflat_len]; rfl

end CslibFrontier.Computability.Circuit.Boolean
