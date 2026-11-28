module

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Prenex CNF Quantified Boolean Formulas, Game Semantics, and Strategies

This module develops prenex conjunctive normal form quantified Boolean formulas (`PCNF`), their
injective bit-string encoding and total polynomial-degree decoder, prefix well-formedness and
precedence order, two-player evaluation game semantics, equivalence with quantifier evaluation
(`QBF.eval`), and Herbrand countermodel and Skolem winning strategy characterizations, under
standard Lean axioms.

## Main definitions

* `CslibFrontier.Logic.PL.PrenexCNF.PCNF`, `CslibFrontier.Logic.PL.PrenexCNF.encQPrefix`,
  `CslibFrontier.Logic.PL.PrenexCNF.encPCNF`, `CslibFrontier.Logic.PL.PrenexCNF.pcnfDecoder`:
  prenex CNF quantified Boolean formulas, injective bit-string encoding, and total decoder.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.vars`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.existVars`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.univVars`: quantified variable lists.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.WellFormed`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.wellFormedB`: prefix alternation, nonemptiness,
  distinctness, and closedness of a `PCNF`.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.Precedes`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.blockOf`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.precedesB`: quantifier prefix precedence relation.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.toQBF`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.EvalGame`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.IsTrue`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.IsFalse`: conversion to `Cslib.Logic.PL.QBF` and
  two-player evaluation game semantics.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.IsHerbrandStrategy`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.IsSkolemStrategy`: universal countermodel and existential
  winning strategies.

## Main results

* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.WellFormed.disjoint_exist_univ`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.WellFormed.precedes_or_precedes`: basic structural
  properties of well-formed prefixes.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.isTrue_iff_toQBF_eval`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.isFalse_iff_not_isTrue`: equivalence of two-player game
  semantics with `QBF.eval` and game determinacy.
* `CslibFrontier.Logic.PL.PrenexCNF.PCNF.isFalse_iff_exists_herbrandStrategy`,
  `CslibFrontier.Logic.PL.PrenexCNF.PCNF.isTrue_iff_exists_skolemStrategy`: Herbrand countermodel
  and Skolem strategy characterizations for well-formed prenex CNF QBFs.
-/

public section

namespace CslibFrontier.Logic.PL.PrenexCNF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding length bounds -/

/-- The binary encoding of `n : ℕ` has length at most `n`. -/
theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ n := by
  change n.bits.length ≤ n
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h0 : b = false ∧ m = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · rw [Nat.bits_append_bit m b (fun hm ↦ by
          cases b with
          | false => exact (h0 ⟨rfl, hm⟩).elim
          | true => rfl),
        List.length_cons, Nat.bit_val]
      cases b with
      | false =>
        have hm : m ≠ 0 := fun hm ↦ h0 ⟨rfl, hm⟩
        simp only [Bool.toNat_false]
        omega
      | true =>
        simp only [Bool.toNat_true]
        omega

/-- Sublists have no larger `encList` bit-length. -/
theorem length_encList_of_sublist {α : Type*} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => rfl
  | cons a _ ih =>
    simp only [encList_cons, List.length_append, length_frame]
    omega
  | cons_cons a _ ih =>
    simp only [encList_cons, List.length_append, length_frame]
    omega

/-- Filtering a list never increases its `encList` bit-length. -/
theorem length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool) (l : List α) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length :=
  length_encList_of_sublist enc List.filter_sublist

/-- Restricting a propositional CNF formula by any partial assignment `ρ` never increases its
`encCNF` bit-length. -/
theorem length_encCNF_restrictBy_le (φ : CNF ℕ) (ρ : ℕ → Option Bool) :
    (encCNF (φ.restrictBy ρ)).length ≤ (encCNF φ).length := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [CNF.restrictBy, List.filter_cons]
    split_ifs
    · change (encList (encClause encNat) ((c.filter fun l ↦ decide (ρ l.1 = none)) ::
          CNF.restrictBy φ ρ)).length ≤ (encList (encClause encNat) (c :: φ)).length
      simp only [encList_cons, List.length_append, length_frame]
      have hc : (encClause encNat (c.filter fun l ↦ decide (ρ l.1 = none))).length ≤
          (encClause encNat c).length :=
        length_encList_filter_le (encPair encNat encBool) _ c
      have ih' : (encList (encClause encNat) (CNF.restrictBy φ ρ)).length ≤
          (encList (encClause encNat) φ).length := ih
      omega
    · exact ih.trans (by
        change (encList _ φ).length ≤ (encList _ (c :: φ)).length
        simp only [encList_cons, List.length_append, length_frame]
        omega)

/-- Encoding length bound for a clause over `ℕ` whose variables are bounded by `M`. -/
theorem length_encClause_le {c : Clause ℕ} {M : ℕ} (hM : ∀ l ∈ c, l.1 ≤ M) :
    (encClause encNat c).length ≤ c.length * (4 * M + 9) := by
  have h := length_encList_le (encPair encNat encBool) c (b := 2 * M + 4) fun l hl ↦ by
    have h1 : (encNat l.1).length ≤ M := (length_encNat_le l.1).trans (hM l hl)
    have h2 : (encBool l.2).length = 1 := rfl
    simp only [length_encPair, h2]
    omega
  simpa only [show 2 * (2 * M + 4) + 1 = 4 * M + 9 by omega] using h

/-- Encoding length bound for a `CNF ℕ` with clauses of length at most `W` and variables bounded by
`M`. -/
theorem length_encCNF_le {φ : CNF ℕ} {W M : ℕ} (hW : ∀ c ∈ φ, c.length ≤ W)
    (hM : ∀ c ∈ φ, ∀ l ∈ c, l.1 ≤ M) :
    (encCNF φ).length ≤ φ.length * (2 * (W * (4 * M + 9)) + 1) := by
  refine length_encList_le (encClause encNat) φ fun c hc ↦ ?_
  exact (length_encClause_le (hM c hc)).trans (Nat.mul_le_mul_right _ (hW c hc))

/-! ### Prenex CNF quantified Boolean formulas (`PCNF`) -/

/-- A quantified Boolean formula in prenex conjunctive normal form (`Φ = Q. φ`): a list `qprefix`
of quantifier blocks `(q, Z)` (`q = true` for `∃`, `q = false` for `∀`, and `Z : List ℕ` the block
of quantified variables) paired with a propositional CNF matrix `matrix : CNF ℕ`. -/
@[ext]
structure PCNF where
  /-- Quantifier prefix `(Q₁, Z₁), …, (Qₘ, Zₘ)`, with `true` denoting `∃` and `false` denoting
  `∀`. -/
  qprefix : List (Bool × List ℕ)
  /-- Conjunctive normal form matrix `φ`. -/
  matrix : CNF ℕ
  deriving DecidableEq

/-- Encoding of a quantifier prefix `List (Bool × List ℕ)` as a framed list of `(Bool, List ℕ)`
pairs with binary variable indices. -/
abbrev encQPrefix : List (Bool × List ℕ) ↪ List Bool :=
  encList (encPair encBool (encList encNat))

/-- Empty prefix encodes to the empty bit string. -/
@[simp]
theorem encQPrefix_nil : encQPrefix [] = [] := rfl

/-- Prefix encoding distributes over `cons`. -/
@[simp]
theorem encQPrefix_cons (b : Bool × List ℕ) (qs : List (Bool × List ℕ)) :
    encQPrefix (b :: qs) =
      frame (encPair encBool (encList encNat) b) ++ encQPrefix qs :=
  encList_cons b qs

/-- Prefix encoding distributes over `append`. -/
theorem encQPrefix_append (qs₁ qs₂ : List (Bool × List ℕ)) :
    encQPrefix (qs₁ ++ qs₂) = encQPrefix qs₁ ++ encQPrefix qs₂ :=
  encList_append _ qs₁ qs₂

/-- Injective bit-string encoding of `PCNF` as `encPair encQPrefix encCNF`. -/
def encPCNF : PCNF ↪ List Bool :=
  (⟨fun Φ ↦ (Φ.qprefix, Φ.matrix), fun x y h ↦ by cases x; cases y; simp_all⟩ :
    PCNF ↪ List (Bool × List ℕ) × CNF ℕ).trans (encPair encQPrefix encCNF)

/-- Bit-length of an encoded `PCNF`. -/
theorem length_encPCNF (Φ : PCNF) :
    (encPCNF Φ).length = 2 * (encQPrefix Φ.qprefix).length + 1 + (encCNF Φ.matrix).length := by
  dsimp only [encPCNF, Function.Embedding.trans_apply]
  exact length_encPair (Φ.qprefix, Φ.matrix)

/-- Reading `PCNF.qprefix` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pcnf_qprefix {γ : Type} {encIn : γ ↪ List Bool} {f : γ → PCNF}
    (hf : ComputableInPolyTime f encIn encPCNF) :
    ComputableInPolyTime (fun x ↦ (f x).qprefix) encIn encQPrefix := by
  have hproj : ComputableInPolyTime PCNF.qprefix encPCNF encQPrefix :=
    (fst encQPrefix encCNF).comp (of_eq (f := fun Φ : PCNF ↦ (Φ.qprefix, Φ.matrix))
      (encIn := encPCNF) (encOut := encPair encQPrefix encCNF) fun _ ↦ rfl)
  exact hproj.comp hf

/-- Reading `PCNF.matrix` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pcnf_matrix {γ : Type} {encIn : γ ↪ List Bool} {f : γ → PCNF}
    (hf : ComputableInPolyTime f encIn encPCNF) :
    ComputableInPolyTime (fun x ↦ (f x).matrix) encIn encCNF := by
  have hproj : ComputableInPolyTime PCNF.matrix encPCNF encCNF :=
    (snd encQPrefix encCNF).comp (of_eq (f := fun Φ : PCNF ↦ (Φ.qprefix, Φ.matrix))
      (encIn := encPCNF) (encOut := encPair encQPrefix encCNF) fun _ ↦ rfl)
  exact hproj.comp hf

/-- Constructing a `PCNF` from its prefix and matrix is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pcnf_mk {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → List (Bool × List ℕ)} {m : γ → CNF ℕ}
    (hq : ComputableInPolyTime q encIn encQPrefix)
    (hm : ComputableInPolyTime m encIn encCNF) :
    ComputableInPolyTime (fun x ↦ PCNF.mk (q x) (m x)) encIn encPCNF :=
  (hq.prod hm).of_enc_eq fun _ ↦ rfl

/-- Total polynomial-degree decoder for `encPCNF`. -/
def pcnfDecoder : Decoder encPCNF :=
  ((Decoder.list (Decoder.bool.pair (Decoder.list Decoder.nat))).pair cnfDecoder).map
    (fun p ↦ PCNF.mk p.1 p.2) (fun Φ ↦ (Φ.qprefix, Φ.matrix))
    (fun Φ ↦ by cases Φ; rfl) (fun _ ↦ rfl)

/-- Polynomial-time bound on `length_encPCNF` for formulas with bounded prefix and matrix sizes. -/
theorem length_encPCNF_le {Φ : PCNF} {B W M : ℕ}
    (hB : ∀ b ∈ Φ.qprefix, b.2.length ≤ B)
    (hBM : ∀ b ∈ Φ.qprefix, ∀ v ∈ b.2, v ≤ M)
    (hW : ∀ c ∈ Φ.matrix, c.length ≤ W)
    (hCM : ∀ c ∈ Φ.matrix, ∀ l ∈ c, l.1 ≤ M) :
    (encPCNF Φ).length ≤
      2 * (Φ.qprefix.length * (2 * (3 + B * (2 * M + 1)) + 1)) + 1 +
        Φ.matrix.length * (2 * (W * (4 * M + 9)) + 1) := by
  rw [length_encPCNF]
  have hqp : (encQPrefix Φ.qprefix).length ≤
      Φ.qprefix.length * (2 * (3 + B * (2 * M + 1)) + 1) := by
    refine length_encList_le (encPair encBool (encList encNat)) Φ.qprefix fun b hb ↦ ?_
    have hbl : (encList encNat b.2).length ≤ B * (2 * M + 1) :=
      (length_encList_le encNat b.2 fun v hv ↦
        (length_encNat_le v).trans (hBM b hb v hv)).trans
        (Nat.mul_le_mul_right _ (hB b hb))
    have hbool : (encBool b.1).length = 1 := rfl
    simp only [length_encPair, hbool]
    omega
  have hmat := length_encCNF_le hW hCM
  omega

namespace PCNF

/-- All quantified variables of `Φ`, in prefix order. -/
@[expose]
def vars (Φ : PCNF) : List ℕ :=
  Φ.qprefix.flatMap Prod.snd

/-- All existentially quantified variables of `Φ` (blocks with `q = true`). -/
@[expose]
def existVars (Φ : PCNF) : List ℕ :=
  (Φ.qprefix.filter Prod.fst).flatMap Prod.snd

/-- All universally quantified variables of `Φ` (blocks with `q = false`). -/
@[expose]
def univVars (Φ : PCNF) : List ℕ :=
  (Φ.qprefix.filter fun b ↦ !b.1).flatMap Prod.snd

/-- `vars` on a literal `PCNF.mk`. -/
@[simp]
theorem vars_mk (qs : List (Bool × List ℕ)) (φ : CNF ℕ) :
    (PCNF.mk qs φ).vars = qs.flatMap Prod.snd := rfl

/-- `existVars` on a literal `PCNF.mk`. -/
@[simp]
theorem existVars_mk (qs : List (Bool × List ℕ)) (φ : CNF ℕ) :
    (PCNF.mk qs φ).existVars = (qs.filter Prod.fst).flatMap Prod.snd := rfl

/-- `univVars` on a literal `PCNF.mk`. -/
@[simp]
theorem univVars_mk (qs : List (Bool × List ℕ)) (φ : CNF ℕ) :
    (PCNF.mk qs φ).univVars = (qs.filter fun b ↦ !b.1).flatMap Prod.snd := rfl

/-- Compute `Φ.vars` from a known prefix equality. -/
theorem vars_of_qprefix_eq {Φ : PCNF} {qs : List (Bool × List ℕ)} (h : Φ.qprefix = qs) :
    Φ.vars = qs.flatMap Prod.snd := by
  simp [vars, h]

/-- Compute `Φ.existVars` from a known prefix equality. -/
theorem existVars_of_qprefix_eq {Φ : PCNF} {qs : List (Bool × List ℕ)} (h : Φ.qprefix = qs) :
    Φ.existVars = (qs.filter Prod.fst).flatMap Prod.snd := by
  simp [existVars, h]

/-- Compute `Φ.univVars` from a known prefix equality. -/
theorem univVars_of_qprefix_eq {Φ : PCNF} {qs : List (Bool × List ℕ)} (h : Φ.qprefix = qs) :
    Φ.univVars = (qs.filter fun b ↦ !b.1).flatMap Prod.snd := by
  simp [univVars, h]

/-- Existential variables are no more numerous than all quantified variables. -/
theorem length_existVars_le_vars (Φ : PCNF) : Φ.existVars.length ≤ Φ.vars.length := by
  simp only [existVars, vars]
  induction Φ.qprefix with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    split_ifs <;> simp only [List.flatMap_cons, List.length_append] <;> omega

/-- Universal variables are no more numerous than all quantified variables. -/
theorem length_univVars_le_vars (Φ : PCNF) : Φ.univVars.length ≤ Φ.vars.length := by
  simp only [univVars, vars]
  induction Φ.qprefix with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    split_ifs <;> simp only [List.flatMap_cons, List.length_append] <;> omega

/-- Empty prefix yields empty `vars`. -/
theorem vars_eq_nil_of_qprefix_nil {Φ : PCNF} (h : Φ.qprefix = []) : Φ.vars = [] := by
  simp [vars, h]

/-- Empty prefix yields empty `existVars`. -/
theorem existVars_eq_nil_of_qprefix_nil {Φ : PCNF} (h : Φ.qprefix = []) : Φ.existVars = [] := by
  simp [existVars, h]

/-- Empty prefix yields empty `univVars`. -/
theorem univVars_eq_nil_of_qprefix_nil {Φ : PCNF} (h : Φ.qprefix = []) : Φ.univVars = [] := by
  simp [univVars, h]

/-- Membership in `Φ.vars`. -/
theorem mem_vars_iff {Φ : PCNF} {v : ℕ} :
    v ∈ Φ.vars ↔ ∃ b ∈ Φ.qprefix, v ∈ b.2 := by
  simp [vars]

/-- Membership in `Φ.existVars`. -/
theorem mem_existVars_iff {Φ : PCNF} {v : ℕ} :
    v ∈ Φ.existVars ↔ ∃ Z, (true, Z) ∈ Φ.qprefix ∧ v ∈ Z := by
  simp only [existVars, List.mem_flatMap, List.mem_filter, Prod.exists, Bool.exists_bool]
  grind

/-- Membership in `Φ.univVars`. -/
theorem mem_univVars_iff {Φ : PCNF} {v : ℕ} :
    v ∈ Φ.univVars ↔ ∃ Z, (false, Z) ∈ Φ.qprefix ∧ v ∈ Z := by
  simp only [univVars, List.mem_flatMap, List.mem_filter, Prod.exists, Bool.exists_bool]
  grind

/-- Every variable in `Φ.vars` lies in `Φ.existVars` or `Φ.univVars`. -/
theorem mem_vars_iff_exist_or_univ {Φ : PCNF} {v : ℕ} :
    v ∈ Φ.vars ↔ v ∈ Φ.existVars ∨ v ∈ Φ.univVars := by
  rw [mem_vars_iff, mem_existVars_iff, mem_univVars_iff]
  constructor
  · rintro ⟨⟨_ | _, Z⟩, hb, hv⟩
    · exact Or.inr ⟨Z, hb, hv⟩
    · exact Or.inl ⟨Z, hb, hv⟩
  · rintro (⟨Z, hb, hv⟩ | ⟨Z, hb, hv⟩)
    · exact ⟨(true, Z), hb, hv⟩
    · exact ⟨(false, Z), hb, hv⟩

/-- Every existential variable belongs to `Φ.vars`. -/
theorem mem_vars_of_mem_existVars {Φ : PCNF} {v : ℕ} (h : v ∈ Φ.existVars) : v ∈ Φ.vars :=
  mem_vars_iff_exist_or_univ.2 (Or.inl h)

/-- Every universal variable belongs to `Φ.vars`. -/
theorem mem_vars_of_mem_univVars {Φ : PCNF} {v : ℕ} (h : v ∈ Φ.univVars) : v ∈ Φ.vars :=
  mem_vars_iff_exist_or_univ.2 (Or.inr h)

/-- Boolean check that adjacent blocks in a quantifier prefix have opposite polarities. -/
@[expose]
def isAlternatingB : List (Bool × List ℕ) → Bool
  | [] => true
  | [_] => true
  | b₁ :: b₂ :: rest => (b₁.1 != b₂.1) && isAlternatingB (b₂ :: rest)

/-- Boolean check that a `List ℕ` has no duplicate elements. -/
@[expose]
def nodupNatB (l : List ℕ) : Bool :=
  l.zipIdx.all fun p ↦ decide (l.idxOf p.1 = p.2)

/-- `nodupNatB` holds on the empty list. -/
@[simp]
theorem nodupNatB_nil : nodupNatB [] = true := rfl

/-- `nodupNatB l = true` if and only if `l.Nodup`. -/
theorem nodupNatB_eq_true_iff (l : List ℕ) : nodupNatB l = true ↔ l.Nodup := by
  simp only [nodupNatB, List.all_eq_true, List.mem_zipIdx_iff_getElem?,
    decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    have hi' := h (l[i], i) (List.getElem?_eq_getElem hi)
    have hj' := h (l[j], j) (List.getElem?_eq_getElem hj)
    simp only [heq] at hi'
    exact Fin.ext (hi'.symm.trans hj')
  · rintro hinj ⟨x, i⟩ hget
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 hget
    dsimp only at hi hx ⊢
    subst hx
    have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
    have heq : l[l.idxOf l[i]] = l[i] := List.getElem_idxOf hlt
    exact congrArg Fin.val (hinj (a₁ := ⟨l.idxOf l[i], hlt⟩) (a₂ := ⟨i, hi⟩) heq)

/-- `isAlternatingB qs = true` if and only if adjacent blocks have distinct quantifier tags. -/
theorem isAlternatingB_eq_true_iff :
    ∀ qs : List (Bool × List ℕ),
      isAlternatingB qs = true ↔ qs.IsChain (fun b₁ b₂ ↦ b₁.1 ≠ b₂.1)
  | [] => by simp [isAlternatingB]
  | [_] => by simp [isAlternatingB]
  | b₁ :: b₂ :: rest => by
    rw [isAlternatingB, Bool.and_eq_true, bne_iff_ne, isAlternatingB_eq_true_iff (b₂ :: rest),
      List.isChain_cons_cons]

/-- A p-CNF QBF `Φ` is well-formed if: (1) adjacent quantifier blocks strictly alternate between
`∃` and `∀`, (2) every block is nonempty, (3) quantified variables are pairwise distinct across and
within all blocks (`Φ.vars.Nodup`), and (4) every variable occurring in `Φ.matrix` is quantified in
`Φ.vars`. -/
@[expose]
def WellFormed (Φ : PCNF) : Prop :=
  Φ.qprefix.IsChain (fun b₁ b₂ ↦ b₁.1 ≠ b₂.1) ∧
    (∀ b ∈ Φ.qprefix, b.2 ≠ []) ∧
    Φ.vars.Nodup ∧
    ∀ v ∈ Φ.matrix.vars, v ∈ Φ.vars

/-- Boolean decision procedure for `PCNF.WellFormed`. -/
@[expose]
def wellFormedB (Φ : PCNF) : Bool :=
  isAlternatingB Φ.qprefix &&
    Φ.qprefix.all (fun b ↦ !b.2.isEmpty) &&
    nodupNatB Φ.vars &&
    Φ.matrix.vars.all (fun v ↦ decide (v ∈ Φ.vars))

/-- `wellFormedB Φ = true` if and only if `Φ.WellFormed`. -/
theorem wellFormedB_eq_true_iff (Φ : PCNF) : Φ.wellFormedB = true ↔ Φ.WellFormed := by
  simp only [wellFormedB, WellFormed, Bool.and_eq_true, isAlternatingB_eq_true_iff,
    List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, nodupNatB_eq_true_iff,
    decide_eq_true_eq, and_assoc]

/-- Decidability of `PCNF.WellFormed`. -/
instance instDecidableWellFormed (Φ : PCNF) : Decidable Φ.WellFormed :=
  decidable_of_iff (Φ.wellFormedB = true) (wellFormedB_eq_true_iff Φ)

/-- In a well-formed `PCNF`, existential and universal variable sets are disjoint. -/
theorem WellFormed.disjoint_exist_univ {Φ : PCNF} (hwf : Φ.WellFormed) {v : ℕ}
    (he : v ∈ Φ.existVars) (hu : v ∈ Φ.univVars) : False := by
  obtain ⟨Ze, hZe, hve⟩ := mem_existVars_iff.1 he
  obtain ⟨Zu, hZu, hvu⟩ := mem_univVars_iff.1 hu
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hZe
  obtain ⟨j, hj, huj⟩ := List.getElem_of_mem hZu
  have hne : i ≠ j := by
    rintro rfl
    rw [hei] at huj
    cases huj
  have hnd : Φ.qprefix.Pairwise fun b₁ b₂ ↦ b₁.2.Disjoint b₂.2 :=
    (List.nodup_flatMap.1 hwf.2.2.1).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd := List.pairwise_iff_getElem.1 hnd i j hi hj hlt
    rw [hei, huj] at hd
    exact hd hve hvu
  · have hd := List.pairwise_iff_getElem.1 hnd j i hj hi hlt
    rw [hei, huj] at hd
    exact hd hvu hve

/-- In a well-formed `PCNF`, two blocks sharing a variable have the same index. -/
theorem WellFormed.block_index_unique {Φ : PCNF} (hwf : Φ.WellFormed) {i j : ℕ}
    (hi : i < Φ.qprefix.length) (hj : j < Φ.qprefix.length) {v : ℕ}
    (hvi : v ∈ (Φ.qprefix[i]).2) (hvj : v ∈ (Φ.qprefix[j]).2) : i = j := by
  by_contra hne
  have hnd : Φ.qprefix.Pairwise fun b₁ b₂ ↦ b₁.2.Disjoint b₂.2 :=
    (List.nodup_flatMap.1 hwf.2.2.1).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact List.pairwise_iff_getElem.1 hnd i j hi hj hlt hvi hvj
  · exact List.pairwise_iff_getElem.1 hnd j i hj hi hlt hvj hvi

/-- `PCNF.vars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vars :
    ComputableInPolyTime PCNF.vars encPCNF (encList encNat) := by
  unfold PCNF.vars
  fun_prop

/-- `PCNF.existVars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_existVars :
    ComputableInPolyTime PCNF.existVars encPCNF (encList encNat) := by
  unfold PCNF.existVars
  fun_prop

/-- `PCNF.univVars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_univVars :
    ComputableInPolyTime PCNF.univVars encPCNF (encList encNat) := by
  unfold PCNF.univVars
  fun_prop

/-- `nodupNatB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nodupNatB :
    ComputableInPolyTime nodupNatB (encList encNat) encBool := by
  have hzip : ComputableInPolyTime (fun l : List ℕ ↦ l.zipIdx)
      (encList encNat) (encList (encPair encNat encUnary)) := zipIdx encNat
  have htest : ComputableInPolyTime
      (fun q : List ℕ × (ℕ × ℕ) ↦ decide (q.1.idxOf q.2.1 = q.2.2))
      (encPair (encList encNat) (encPair encNat encUnary)) encBool :=
    decide_eq' (idxOfWithInput (fst _ _) (snd _ _).fst') (snd _ _).snd'
  exact allWith htest id' hzip

/-- `isAlternatingB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isAlternatingB :
    ComputableInPolyTime isAlternatingB encQPrefix encBool := by
  have heq (qs : List (Bool × List ℕ)) :
      isAlternatingB qs = (qs.zip qs.tail).all (fun p ↦ p.1.1 != p.2.1) := by
    induction qs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        simp only [isAlternatingB, List.tail_cons, List.zip_cons_cons, List.all_cons, ih]
  rw [funext heq]
  have hzip : ComputableInPolyTime (fun qs : List (Bool × List ℕ) ↦ qs.zip qs.tail)
      encQPrefix (encList (encPair (encPair encBool (encList encNat))
        (encPair encBool (encList encNat)))) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : (Bool × List ℕ) × (Bool × List ℕ) ↦ p.1.1 != p.2.1)
      (encPair (encPair encBool (encList encNat)) (encPair encBool (encList encNat)))
      encBool := by
    have h1 : ComputableInPolyTime
        (fun p : (Bool × List ℕ) × (Bool × List ℕ) ↦ decide (p.1.1 = p.2.1))
        (encPair (encPair encBool (encList encNat)) (encPair encBool (encList encNat)))
        encBool := decide_eq' (fst _ _).fst' (snd _ _).fst'
    exact (bool_not.comp h1).of_enc_eq fun p ↦ by
      rcases p with ⟨⟨b1, _⟩, ⟨b2, _⟩⟩
      cases b1 <;> cases b2 <;> rfl
  exact allWith (htest.comp (snd encBool _)) (const true) hzip

/-- `PCNF.wellFormedB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedB :
    ComputableInPolyTime PCNF.wellFormedB encPCNF encBool := by
  unfold PCNF.wellFormedB
  have halt : ComputableInPolyTime (fun Φ : PCNF ↦ isAlternatingB Φ.qprefix) encPCNF encBool :=
    by fun_prop
  have hne : ComputableInPolyTime
      (fun Φ : PCNF ↦ Φ.qprefix.all fun b ↦ !b.2.isEmpty) encPCNF encBool :=
    allWith (bool_not.comp ((listIsEmpty' encNat).comp (snd encBool _).snd')) (const true)
      (computableInPolyTime_pcnf_qprefix id')
  have hnd : ComputableInPolyTime (fun Φ : PCNF ↦ nodupNatB Φ.vars) encPCNF encBool :=
    by fun_prop
  have hmv : ComputableInPolyTime (fun Φ : PCNF ↦ Φ.matrix.vars) encPCNF (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp (computableInPolyTime_pcnf_matrix id')
  have hmem : ComputableInPolyTime
      (fun q : PCNF × ℕ ↦ decide (q.2 ∈ q.1.vars)) (encPair encPCNF encNat) encBool := by
    fun_prop
  have hall : ComputableInPolyTime
      (fun Φ : PCNF ↦ Φ.matrix.vars.all fun v ↦ decide (v ∈ Φ.vars)) encPCNF encBool :=
    allWith hmem id' hmv
  exact bool_and' (bool_and' (bool_and' halt hne) hnd) hall

/-! ### Prefix block indices and precedence order -/

/-- Variable `v` strictly precedes `w` in the quantifier prefix of `Φ` (`v ≺_Φ w`) if `v` appears
in block `i` and `w` appears in block `j` with `i < j`. -/
@[expose]
def Precedes (Φ : PCNF) (v w : ℕ) : Prop :=
  ∃ (i j : ℕ) (hi : i < Φ.qprefix.length) (hj : j < Φ.qprefix.length),
    i < j ∧ v ∈ (Φ.qprefix[i]).2 ∧ w ∈ (Φ.qprefix[j]).2

/-- The index of the first prefix block of `Φ` containing `v`, or `none` if `v ∉ Φ.vars`. -/
@[expose]
def blockOf (Φ : PCNF) (v : ℕ) : Option ℕ :=
  (Φ.qprefix.zipIdx.find? fun p ↦ decide (v ∈ p.1.2)).map Prod.snd

/-- In a well-formed `PCNF`, `blockOf Φ v = some i` iff `i < Φ.qprefix.length` and
`v ∈ (Φ.qprefix[i]).2`. -/
theorem WellFormed.blockOf_eq_some_iff {Φ : PCNF} (hwf : Φ.WellFormed) {v i : ℕ} :
    Φ.blockOf v = some i ↔ ∃ hi : i < Φ.qprefix.length, v ∈ (Φ.qprefix[i]).2 := by
  simp only [blockOf, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨⟨b, i'⟩, ⟨hv, xs, ys, heq, _⟩, rfl⟩
    simp only [decide_eq_true_eq] at hv
    have hmem : (b, i') ∈ Φ.qprefix.zipIdx := by rw [heq]; simp
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨hi, hbi⟩ := hmem
    dsimp only at hi hbi; subst hbi
    exact ⟨hi, hv⟩
  · rintro ⟨hi, hv⟩
    refine ⟨(Φ.qprefix[i], i), ⟨by simp [hv], (Φ.qprefix.zipIdx).take i,
      (Φ.qprefix.zipIdx).drop (i + 1), ?_, ?_⟩, rfl⟩
    · have hi' : i < Φ.qprefix.zipIdx.length := by simpa using hi
      have hdrop : Φ.qprefix.zipIdx.drop i =
          (Φ.qprefix[i], i) :: Φ.qprefix.zipIdx.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi']
        simp
      rw [← hdrop, List.take_append_drop]
    · intro p hp
      have hmem : p ∈ Φ.qprefix.zipIdx := List.mem_of_mem_take hp
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
      obtain ⟨hj, hpeq⟩ := hmem
      have hne : p.2 ≠ i := by
        have hlt : p.2 < i := by
          obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
          rw [List.getElem_take, List.getElem_zipIdx, Nat.zero_add] at hkp
          have hki : k < i := by rw [List.length_take] at hk; omega
          rw [← hkp]
          exact hki
        omega
      have hnv : v ∉ p.1.2 := fun hvj ↦ by
        rw [← hpeq] at hvj
        exact hne (hwf.block_index_unique hj hi hvj hv)
      simp [hnv]

/-- Boolean decision function for `Φ.Precedes v w`. -/
@[expose]
def precedesB (Φ : PCNF) (v w : ℕ) : Bool :=
  Φ.qprefix.zipIdx.any fun p ↦
    decide (v ∈ p.1.2) && Φ.qprefix.zipIdx.any fun q ↦ decide (p.2 < q.2) && decide (w ∈ q.1.2)

/-- `precedesB Φ v w = true` if and only if `Φ.Precedes v w`. -/
theorem precedesB_eq_true_iff (Φ : PCNF) (v w : ℕ) :
    Φ.precedesB v w = true ↔ Φ.Precedes v w := by
  simp only [precedesB, Precedes, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨⟨bi, i⟩, ⟨hi, hbi⟩, hvi, ⟨bj, j⟩, ⟨hj, hbj⟩, hij, hwj⟩
    dsimp only at hi hbi hvi hj hbj hij hwj
    exact ⟨i, j, hi, hj, hij, hbi ▸ hvi, hbj ▸ hwj⟩
  · rintro ⟨i, j, hi, hj, hij, hvi, hwj⟩
    exact ⟨(Φ.qprefix[i], i), ⟨hi, rfl⟩, hvi, (Φ.qprefix[j], j), ⟨hj, rfl⟩, hij, hwj⟩

/-- Decidability of `PCNF.Precedes`. -/
instance instDecidablePrecedes (Φ : PCNF) (v w : ℕ) : Decidable (Φ.Precedes v w) :=
  decidable_of_iff (Φ.precedesB v w = true) (precedesB_eq_true_iff Φ v w)

/-- `PCNF.precedesB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_precedesB :
    ComputableInPolyTime (fun x : (PCNF × ℕ) × ℕ ↦ x.1.1.precedesB x.1.2 x.2)
      (encPair (encPair encPCNF encNat) encNat) encBool := by
  unfold PCNF.precedesB
  let encB := encPair encBool (encList encNat)
  let encBI := encPair encB encUnary
  let encX := encPair (encPair encPCNF encNat) encNat
  have hzip : ComputableInPolyTime (fun x : (PCNF × ℕ) × ℕ ↦ x.1.1.qprefix.zipIdx)
      encX (encList encBI) :=
    (zipIdx encB).comp (computableInPolyTime_pcnf_qprefix (fst _ _).fst')
  have hinnerTest : ComputableInPolyTime
      (fun r : (((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ)) × ((Bool × List ℕ) × ℕ) ↦
        decide (r.1.2.2 < r.2.2) && decide (r.1.1.2 ∈ r.2.1.2))
      (encPair (encPair encX encBI) encBI) encBool := by
    have hlt : ComputableInPolyTime
        (fun r : (((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ)) × ((Bool × List ℕ) × ℕ) ↦
          decide (r.1.2.2 < r.2.2))
        (encPair (encPair encX encBI) encBI) encBool :=
      unary_lt.comp ((fst _ _).snd'.snd'.prod (snd _ _).snd')
    have hwm : ComputableInPolyTime
        (fun r : (((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ)) × ((Bool × List ℕ) × ℕ) ↦
          decide (r.1.1.2 ∈ r.2.1.2))
        (encPair (encPair encX encBI) encBI) encBool := by fun_prop
    exact bool_and' hlt hwm
  have hinner : ComputableInPolyTime
      (fun q : ((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ) ↦
        q.1.1.1.qprefix.zipIdx.any fun r ↦ decide (q.2.2 < r.2) && decide (q.1.2 ∈ r.1.2))
      (encPair encX encBI) encBool :=
    anyWith hinnerTest id' (hzip.comp (fst _ _))
  have houterTest : ComputableInPolyTime
      (fun q : ((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ) ↦
        decide (q.1.1.2 ∈ q.2.1.2) &&
          q.1.1.1.qprefix.zipIdx.any fun r ↦ decide (q.2.2 < r.2) && decide (q.1.2 ∈ r.1.2))
      (encPair encX encBI) encBool := by
    have hvm : ComputableInPolyTime
        (fun q : ((PCNF × ℕ) × ℕ) × ((Bool × List ℕ) × ℕ) ↦ decide (q.1.1.2 ∈ q.2.1.2))
        (encPair encX encBI) encBool := by fun_prop
    exact bool_and' hvm hinner
  exact anyWith houterTest id' hzip

/-- `PCNF.blockOf` (encoded in unary) is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_blockOf :
    ComputableInPolyTime (fun p : PCNF × ℕ ↦ p.1.blockOf p.2)
      (encPair encPCNF encNat) (encOption encUnary) := by
  unfold PCNF.blockOf
  let encB := encPair encBool (encList encNat)
  let encBI := encPair encB encUnary
  have hzip : ComputableInPolyTime (fun p : PCNF × ℕ ↦ p.1.qprefix.zipIdx)
      (encPair encPCNF encNat) (encList encBI) :=
    (zipIdx encB).comp (computableInPolyTime_pcnf_qprefix (fst _ _))
  have htest : ComputableInPolyTime
      (fun q : (PCNF × ℕ) × ((Bool × List ℕ) × ℕ) ↦ decide (q.1.2 ∈ q.2.1.2))
      (encPair (encPair encPCNF encNat) encBI) encBool := by fun_prop
  have hfind := findWith htest id' hzip
  exact optionMapWithInput hfind ((snd encB encUnary).comp (snd _ _))

/-- In a well-formed `PCNF`, `Precedes` is characterized by `blockOf` inequality. -/
theorem WellFormed.precedes_iff_blockOf {Φ : PCNF} (hwf : Φ.WellFormed) {v w : ℕ} :
    Φ.Precedes v w ↔ ∃ i j, Φ.blockOf v = some i ∧ Φ.blockOf w = some j ∧ i < j := by
  simp only [hwf.blockOf_eq_some_iff, Precedes]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hvi, hwj⟩
    exact ⟨i, j, ⟨hi, hvi⟩, ⟨hj, hwj⟩, hij⟩
  · rintro ⟨i, j, ⟨hi, hvi⟩, ⟨hj, hwj⟩, hij⟩
    exact ⟨i, j, hi, hj, hij, hvi, hwj⟩

/-- In a well-formed `PCNF`, `Precedes` is irreflexive. -/
theorem Precedes.irrefl {Φ : PCNF} (hwf : Φ.WellFormed) {v : ℕ} (h : Φ.Precedes v v) : False := by
  obtain ⟨i, j, hi, hj, hlt⟩ := hwf.precedes_iff_blockOf.1 h
  rw [hi] at hj
  cases hj
  exact Nat.lt_irrefl i hlt

/-- In a well-formed `PCNF`, `Precedes` is transitive. -/
theorem Precedes.trans {Φ : PCNF} (hwf : Φ.WellFormed) {u v w : ℕ}
    (h₁ : Φ.Precedes u v) (h₂ : Φ.Precedes v w) : Φ.Precedes u w := by
  obtain ⟨i, j, hi, hj, hij⟩ := hwf.precedes_iff_blockOf.1 h₁
  obtain ⟨j', k, hj', hk, hjk⟩ := hwf.precedes_iff_blockOf.1 h₂
  rw [hj] at hj'
  cases hj'
  exact hwf.precedes_iff_blockOf.2 ⟨i, k, hi, hk, hij.trans hjk⟩

/-- In a well-formed `PCNF`, `Precedes` is asymmetric. -/
theorem Precedes.asymm {Φ : PCNF} (hwf : Φ.WellFormed) {v w : ℕ}
    (h : Φ.Precedes v w) : ¬ Φ.Precedes w v :=
  fun h' ↦ (h.trans hwf h').irrefl hwf

/-- In a well-formed `PCNF`, an existential variable `x` and a universal variable `u` always lie in
distinct blocks, so either `Φ.Precedes x u` or `Φ.Precedes u x`. -/
theorem WellFormed.precedes_or_precedes {Φ : PCNF} (_hwf : Φ.WellFormed) {x u : ℕ}
    (hx : x ∈ Φ.existVars) (hu : u ∈ Φ.univVars) :
    Φ.Precedes x u ∨ Φ.Precedes u x := by
  obtain ⟨Zx, hZx, hvx⟩ := mem_existVars_iff.1 hx
  obtain ⟨Zu, hZu, hvu⟩ := mem_univVars_iff.1 hu
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hZx
  obtain ⟨j, hj, huj⟩ := List.getElem_of_mem hZu
  have hne : i ≠ j := by
    rintro rfl
    rw [hei] at huj
    cases huj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl ⟨i, j, hi, hj, hlt, by simpa [hei] using hvx, by simpa [huj] using hvu⟩
  · exact Or.inr ⟨j, i, hj, hi, hlt, by simpa [huj] using hvu, by simpa [hei] using hvx⟩

/-! ### Conversion to `QBF ℕ`, two-player evaluation game, and strategies -/

/-- Convert a quantifier prefix and CNF matrix into a `Cslib.Logic.PL.QBF ℕ` formula. -/
@[expose]
def prefixToQBF : List (Bool × List ℕ) → CNF ℕ → QBF ℕ
  | [], φ => QBF.ofCNF φ
  | (true, Z) :: rest, φ => QBF.exs Z (prefixToQBF rest φ)
  | (false, Z) :: rest, φ => QBF.alls Z (prefixToQBF rest φ)

/-- The canonical `Cslib.Logic.PL.QBF ℕ` formula represented by `Φ`. -/
@[expose]
def toQBF (Φ : PCNF) : QBF ℕ :=
  prefixToQBF Φ.qprefix Φ.matrix

/-- Free variables of `prefixToQBF`. -/
theorem freeVars_prefixToQBF : ∀ (qs : List (Bool × List ℕ)) (φ : CNF ℕ),
    (prefixToQBF qs φ).freeVars = (QBF.ofCNF φ).freeVars \ (qs.flatMap Prod.snd).toFinset
  | [], φ => by simp [prefixToQBF]
  | (true, Z) :: rest, φ => by
    simp only [prefixToQBF, QBF.freeVars_exs, freeVars_prefixToQBF rest φ, List.flatMap_cons,
      List.toFinset_append]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  | (false, Z) :: rest, φ => by
    simp only [prefixToQBF, QBF.freeVars_alls, freeVars_prefixToQBF rest φ, List.flatMap_cons,
      List.toFinset_append]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto

/-- Every well-formed `PCNF` translates to a closed `QBF ℕ`. -/
theorem WellFormed.closed_toQBF {Φ : PCNF} (hwf : Φ.WellFormed) : Φ.toQBF.Closed := by
  refine Finset.eq_empty_of_forall_notMem fun v hv ↦ ?_
  rw [toQBF, freeVars_prefixToQBF, Finset.mem_sdiff, QBF.mem_freeVars_ofCNF, List.mem_toFinset]
    at hv
  exact hv.2 (hwf.2.2.2 v hv.1)

/-- Two-player evaluation game on a quantifier prefix `qs` and matrix `φ` from current assignment
`σ`: `player = true` asserts that the existential player has a winning strategy (making `φ` evaluate
to `true`), while `player = false` asserts that the universal player has a winning strategy (making
`φ` evaluate to `false`). -/
@[expose]
def EvalGame : List (Bool × List ℕ) → CNF ℕ → Bool → (ℕ → Bool) → Prop
  | [], φ, player, σ => φ.eval σ = player
  | (q, Z) :: rest, φ, player, σ =>
    if q = player then
      ∃ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) ∧ EvalGame rest φ player α
    else
      ∀ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) → EvalGame rest φ player α

/-- `Φ` is true if the existential player has a winning strategy in the two-player evaluation game
on `Φ`. -/
@[expose]
def IsTrue (Φ : PCNF) : Prop :=
  EvalGame Φ.qprefix Φ.matrix true (fun _ ↦ false)

/-- `Φ` is false if the universal player has a winning strategy in the two-player evaluation game
on `Φ`. -/
@[expose]
def IsFalse (Φ : PCNF) : Prop :=
  EvalGame Φ.qprefix Φ.matrix false (fun _ ↦ false)

/-- Base case of `EvalGame` on an empty quantifier prefix. -/
@[simp]
theorem evalGame_nil (φ : CNF ℕ) (player : Bool) (σ : ℕ → Bool) :
    EvalGame [] φ player σ = (φ.eval σ = player) := rfl

/-- Step equation for `EvalGame` on a cons block. -/
theorem evalGame_cons (q : Bool) (Z : List ℕ) (rest : List (Bool × List ℕ)) (φ : CNF ℕ)
    (player : Bool) (σ : ℕ → Bool) :
    EvalGame ((q, Z) :: rest) φ player σ =
      if q = player then
        ∃ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) ∧ EvalGame rest φ player α
      else
        ∀ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) → EvalGame rest φ player α := rfl

/-- Existential-turn step for `EvalGame` (when block polarity matches `player`). -/
theorem evalGame_cons_self (q : Bool) (Z : List ℕ) (rest : List (Bool × List ℕ)) (φ : CNF ℕ)
    (σ : ℕ → Bool) :
    EvalGame ((q, Z) :: rest) φ q σ ↔
      ∃ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) ∧ EvalGame rest φ q α := by
  simp [evalGame_cons]

/-- Opponent-turn step for `EvalGame` (when block polarity differs from `player`). -/
theorem evalGame_cons_ne {q player : Bool} (hne : q ≠ player) (Z : List ℕ)
    (rest : List (Bool × List ℕ)) (φ : CNF ℕ) (σ : ℕ → Bool) :
    EvalGame ((q, Z) :: rest) φ player σ ↔
      ∀ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) → EvalGame rest φ player α := by
  simp [evalGame_cons, hne]

/-- Characterization of `PCNF.IsFalse` via `EvalGame`. -/
theorem isFalse_iff_evalGame (Φ : PCNF) :
    Φ.IsFalse ↔ EvalGame Φ.qprefix Φ.matrix false (fun _ ↦ false) := Iff.rfl

/-- `PCNF.IsFalse` on an empty prefix reduces to matrix falsity. -/
theorem isFalse_iff_eval_false_of_qprefix_nil {Φ : PCNF} (h : Φ.qprefix = []) :
    Φ.IsFalse ↔ Φ.matrix.eval (fun _ ↦ false) = false := by
  rw [isFalse_iff_evalGame, h, evalGame_nil]

private theorem eval_exs_iff_agree (Z : List ℕ) (ψ : QBF ℕ) (σ : ℕ → Bool) :
    (QBF.exs Z ψ).eval σ = true ↔
      ∃ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) ∧ ψ.eval α = true := by
  induction Z generalizing σ with
  | nil =>
    refine ⟨fun h ↦ ⟨σ, fun _ _ ↦ rfl, h⟩, fun ⟨α, hα, h⟩ ↦ ?_⟩
    have heq : α = σ := funext fun v ↦ hα v (by simp)
    dsimp only [QBF.exs, List.foldr_nil]
    rwa [← heq]
  | cons x Z ih =>
    change (QBF.ex x (QBF.exs Z ψ)).eval σ = true ↔ _
    simp only [QBF.eval_ex_eq_true_iff, ih]
    constructor
    · rintro ⟨b, α, hα, hψ⟩
      refine ⟨α, fun v hv ↦ ?_, hψ⟩
      simp only [List.mem_cons, not_or] at hv
      rw [hα v hv.2, Function.update_of_ne hv.1]
    · rintro ⟨α, hα, hψ⟩
      refine ⟨α x, α, fun v hv ↦ ?_, hψ⟩
      by_cases hvx : v = x
      · subst hvx; simp
      · rw [Function.update_of_ne hvx, hα v (by simp [hvx, hv])]

private theorem eval_alls_iff_agree (Z : List ℕ) (ψ : QBF ℕ) (σ : ℕ → Bool) :
    (QBF.alls Z ψ).eval σ = true ↔
      ∀ α : ℕ → Bool, (∀ v, v ∉ Z → α v = σ v) → ψ.eval α = true := by
  induction Z generalizing σ with
  | nil =>
    refine ⟨fun h α hα ↦ ?_, fun h ↦ h σ fun _ _ ↦ rfl⟩
    have heq : α = σ := funext fun v ↦ hα v (by simp)
    dsimp only [QBF.alls, List.foldr_nil] at h
    rwa [heq]
  | cons x Z ih =>
    change (QBF.all x (QBF.alls Z ψ)).eval σ = true ↔ _
    simp only [QBF.eval_all_eq_true_iff, ih]
    constructor
    · intro h α hα
      refine h (α x) α fun v hv ↦ ?_
      by_cases hvx : v = x
      · subst hvx; simp
      · rw [Function.update_of_ne hvx, hα v (by simp [hvx, hv])]
    · intro h b α hα
      refine h α fun v hv ↦ ?_
      simp only [List.mem_cons, not_or] at hv
      rw [hα v hv.2, Function.update_of_ne hv.1]

/-- Equivalence of the existential evaluation game with `prefixToQBF.eval = true`. -/
theorem evalGame_true_iff (qs : List (Bool × List ℕ)) (φ : CNF ℕ) (σ : ℕ → Bool) :
    EvalGame qs φ true σ ↔ (prefixToQBF qs φ).eval σ = true := by
  induction qs generalizing σ with
  | nil => simp [EvalGame, prefixToQBF, QBF.eval_ofCNF]
  | cons b qs ih =>
    rcases b with ⟨_ | _, Z⟩
    · simp only [EvalGame, Bool.false_eq_true, ↓reduceIte, prefixToQBF, eval_alls_iff_agree, ih]
    · simp only [EvalGame, ↓reduceIte, prefixToQBF, eval_exs_iff_agree, ih]

/-- Determinacy of the finite two-player QBF evaluation game: the universal player wins if and only
if the existential player does not win. -/
theorem evalGame_false_iff_not_true (qs : List (Bool × List ℕ)) (φ : CNF ℕ) (σ : ℕ → Bool) :
    EvalGame qs φ false σ ↔ ¬ EvalGame qs φ true σ := by
  induction qs generalizing σ with
  | nil => simp [EvalGame]
  | cons b qs ih =>
    rcases b with ⟨_ | _, Z⟩
    · simp only [EvalGame, ↓reduceIte, Bool.false_eq_true, ih]
      push Not
      rfl
    · simp only [EvalGame, Bool.true_eq_false, ↓reduceIte, ih]
      push Not
      rfl

/-- `Φ.IsTrue` holds if and only if `(Φ.toQBF).eval (fun _ ↦ false) = true`. -/
theorem isTrue_iff_toQBF_eval (Φ : PCNF) :
    Φ.IsTrue ↔ Φ.toQBF.eval (fun _ ↦ false) = true :=
  evalGame_true_iff Φ.qprefix Φ.matrix (fun _ ↦ false)

/-- Game determinacy: `Φ.IsFalse` holds if and only if `¬ Φ.IsTrue`. -/
theorem isFalse_iff_not_isTrue (Φ : PCNF) : Φ.IsFalse ↔ ¬ Φ.IsTrue :=
  evalGame_false_iff_not_true Φ.qprefix Φ.matrix (fun _ ↦ false)

/-- `Φ.IsFalse` holds if and only if `(Φ.toQBF).eval (fun _ ↦ false) = false`. -/
theorem isFalse_iff_toQBF_eval (Φ : PCNF) :
    Φ.IsFalse ↔ Φ.toQBF.eval (fun _ ↦ false) = false := by
  rw [isFalse_iff_not_isTrue, isTrue_iff_toQBF_eval, Bool.not_eq_true]

/-- Evaluation game depends only on variables neither in `qs` nor outside `φ.vars`. -/
theorem evalGame_congr {qs : List (Bool × List ℕ)} {φ : CNF ℕ} {p : Bool} {σ₁ σ₂ : ℕ → Bool}
    (h : ∀ v ∈ φ.vars, v ∉ qs.flatMap Prod.snd → σ₁ v = σ₂ v) :
    EvalGame qs φ p σ₁ ↔ EvalGame qs φ p σ₂ := by
  induction qs generalizing σ₁ σ₂ with
  | nil =>
    simp only [EvalGame, CNF.eval_congr fun v hv ↦ h v hv (by simp)]
  | cons b qs ih =>
    rcases b with ⟨q, Z⟩
    have step : ∀ α₁ : ℕ → Bool, (∀ v, v ∉ Z → α₁ v = σ₁ v) →
        ∃ α₂ : ℕ → Bool, (∀ v, v ∉ Z → α₂ v = σ₂ v) ∧
          (EvalGame qs φ p α₁ ↔ EvalGame qs φ p α₂) := by
      intro α₁ hα₁
      refine ⟨fun v ↦ if v ∈ Z then α₁ v else σ₂ v, fun v hv ↦ by simp [hv], ih fun v hv hqs ↦ ?_⟩
      by_cases hvZ : v ∈ Z
      · simp [hvZ]
      · simp only [hvZ, ↓reduceIte, hα₁ v hvZ]
        exact h v hv (by simp [hvZ, hqs])
    have step' : ∀ α₂ : ℕ → Bool, (∀ v, v ∉ Z → α₂ v = σ₂ v) →
        ∃ α₁ : ℕ → Bool, (∀ v, v ∉ Z → α₁ v = σ₁ v) ∧
          (EvalGame qs φ p α₁ ↔ EvalGame qs φ p α₂) := by
      intro α₂ hα₂
      refine ⟨fun v ↦ if v ∈ Z then α₂ v else σ₁ v, fun v hv ↦ by simp [hv], ih fun v hv hqs ↦ ?_⟩
      by_cases hvZ : v ∈ Z
      · simp [hvZ]
      · simp only [hvZ, ↓reduceIte, hα₂ v hvZ]
        exact h v hv (by simp [hvZ, hqs])
    simp only [EvalGame]
    split_ifs
    · constructor
      · rintro ⟨α₁, hα₁, hg⟩
        obtain ⟨α₂, hα₂, heq⟩ := step α₁ hα₁
        exact ⟨α₂, hα₂, heq.1 hg⟩
      · rintro ⟨α₂, hα₂, hg⟩
        obtain ⟨α₁, hα₁, heq⟩ := step' α₂ hα₂
        exact ⟨α₁, hα₁, heq.2 hg⟩
    · constructor
      · intro hg α₂ hα₂
        obtain ⟨α₁, hα₁, heq⟩ := step' α₂ hα₂
        exact heq.1 (hg α₁ hα₁)
      · intro hg α₁ hα₁
        obtain ⟨α₂, hα₂, heq⟩ := step α₁ hα₁
        exact heq.2 (hg α₂ hα₂)

/-- A Herbrand countermodel for `Φ`: a family of Boolean strategy functions
`S u : (ℕ → Bool) → Bool` such that each `S u` (`u ∈ Φ.univVars`) depends only on existential
variables `x` with `Φ.Precedes x u`, and overriding any assignment `α` on `Φ.univVars` with
`u ↦ S u α` falsifies `Φ.matrix`. -/
@[expose]
def IsHerbrandStrategy (Φ : PCNF) (S : ℕ → (ℕ → Bool) → Bool) : Prop :=
  (∀ u ∈ Φ.univVars, ∀ α β : ℕ → Bool,
    (∀ x ∈ Φ.existVars, Φ.Precedes x u → α x = β x) → S u α = S u β) ∧
  ∀ α : ℕ → Bool, Φ.matrix.eval (fun v ↦ if v ∈ Φ.univVars then S v α else α v) = false

/-- A Skolem winning strategy for `Φ`: a family of Boolean strategy functions
`S x : (ℕ → Bool) → Bool` such that each `S x` (`x ∈ Φ.existVars`) depends only on universal
variables `u` with `Φ.Precedes u x`, and overriding any assignment `β` on `Φ.existVars` with
`x ↦ S x β` satisfies `Φ.matrix`. -/
@[expose]
def IsSkolemStrategy (Φ : PCNF) (S : ℕ → (ℕ → Bool) → Bool) : Prop :=
  (∀ x ∈ Φ.existVars, ∀ α β : ℕ → Bool,
    (∀ u ∈ Φ.univVars, Φ.Precedes u x → α u = β u) → S x α = S x β) ∧
  ∀ β : ℕ → Bool, Φ.matrix.eval (fun v ↦ if v ∈ Φ.existVars then S v β else β v) = true

private theorem evalGame_strategy_aux (player : Bool) :
    ∀ (qs : List (Bool × List ℕ)) (φ : CNF ℕ) (σ : ℕ → Bool),
      (qs.flatMap Prod.snd).Nodup →
      (EvalGame qs φ player σ ↔
        ∃ S : ℕ → (ℕ → Bool) → Bool,
          (∀ u ∈ (qs.filter fun b ↦ b.1 == player).flatMap Prod.snd, ∀ α β : ℕ → Bool,
            (∀ x, (∃ (i j : ℕ) (hi : i < qs.length) (hj : j < qs.length),
              i < j ∧ (qs[i]).1 = !player ∧ x ∈ (qs[i]).2 ∧ u ∈ (qs[j]).2) → α x = β x) →
            S u α = S u β) ∧
          ∀ α : ℕ → Bool, (∀ v, v ∉ qs.flatMap Prod.snd → α v = σ v) →
            φ.eval (fun v ↦
              if v ∈ (qs.filter fun b ↦ b.1 == player).flatMap Prod.snd then S v α else α v) =
              player)
  | [], φ, σ, _ => by
    simp only [EvalGame, List.filter_nil, List.flatMap_nil, List.not_mem_nil, ↓reduceIte,
      IsEmpty.forall_iff, implies_true, true_and]
    refine ⟨fun h ↦ ⟨fun _ _ ↦ false, fun α hα ↦ ?_⟩, fun ⟨_, h⟩ ↦ h σ fun _ _ ↦ rfl⟩
    have heq : α = σ := funext fun v ↦ hα v (by simp)
    rwa [heq]
  | (q, Z) :: rest, φ, σ, hnd => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨hndZ, hndRest, hdisj⟩ := hnd
    have hdisj' : ∀ v ∈ Z, v ∉ rest.flatMap Prod.snd := fun v hv hvr ↦ hdisj v hv v hvr rfl
    let P_rest := (rest.filter fun b ↦ b.1 == player).flatMap Prod.snd
    by_cases hqp : q = player
    · subst hqp
      have hP : (((q, Z) :: rest).filter fun b ↦ b.1 == q).flatMap Prod.snd = Z ++ P_rest := by
        simp [P_rest]
      simp only [EvalGame, ↓reduceIte, hP]
      constructor
      · rintro ⟨α₀, hα₀, hg⟩
        obtain ⟨S', hdep', hwin'⟩ := (evalGame_strategy_aux q rest φ α₀ hndRest).1 hg
        refine ⟨fun v α ↦ if v ∈ Z then α₀ v else S' v (fun w ↦ if w ∈ Z then α₀ w else α w),
          fun u hu α β hαβ ↦ ?_, fun α hα ↦ ?_⟩
        · rcases List.mem_append.1 hu with huZ | huR
          · simp [huZ]
          · have huZ : u ∉ Z := fun h ↦ hdisj' u h (by
              obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 huR
              exact List.mem_flatMap.2 ⟨b, (List.mem_filter.1 hb).1, hub⟩)
            simp only [huZ, ↓reduceIte]
            refine hdep' u huR _ _ fun x hx ↦ ?_
            obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
            have hxZ : x ∉ Z :=
              fun h ↦ hdisj' x h (List.mem_flatMap.2 ⟨rest[i], List.getElem_mem hi, hxi⟩)
            simp only [hxZ, ↓reduceIte]
            exact hαβ x ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
              Nat.succ_lt_succ hij, hqi, hxi, huj⟩
        · let α' : ℕ → Bool := fun w ↦ if w ∈ Z then α₀ w else α w
          have hα' : ∀ v, v ∉ rest.flatMap Prod.snd → α' v = α₀ v := by
            intro v hvr
            dsimp only [α']
            by_cases hvZ : v ∈ Z
            · simp [hvZ]
            · simp only [hvZ, ↓reduceIte, hα v (by simp [hvZ, hvr]), hα₀ v hvZ]
          convert hwin' α' hα' using 2
          funext v
          by_cases hvZ : v ∈ Z
          · have hvP : v ∉ P_rest := fun h ↦ hdisj' v hvZ (by
              obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 h
              exact List.mem_flatMap.2 ⟨b, (List.mem_filter.1 hb).1, hvb⟩)
            simp [hvZ, hvP, α', P_rest]
          · simp only [hvZ, List.mem_append, false_or, ↓reduceIte, P_rest, α']
      · rintro ⟨S, hdep, hwin⟩
        let α₀ : ℕ → Bool := fun v ↦ if v ∈ Z then S v σ else σ v
        refine ⟨α₀, fun v hv ↦ by simp [α₀, hv], (evalGame_strategy_aux q rest φ α₀ hndRest).2 ?_⟩
        refine ⟨S, fun u hu α β hαβ ↦ hdep u (List.mem_append_right Z hu) α β fun x hx ↦ ?_,
          fun α hα ↦ ?_⟩
        · obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
          cases i with
          | zero => simp at hqi
          | succ i =>
            cases j with
            | zero => omega
            | succ j =>
              exact hαβ x ⟨i, j, Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
                Nat.lt_of_succ_lt_succ hij, hqi, hxi, huj⟩
        · have hασ : ∀ v, v ∉ ((q, Z) :: rest).flatMap Prod.snd → α v = σ v := by
            intro v hv
            simp only [List.flatMap_cons, List.mem_append, not_or] at hv
            rw [hα v hv.2]
            simp [α₀, hv.1]
          convert hwin α hασ using 2
          funext v
          by_cases hvZ : v ∈ Z
          · have hvR : v ∉ rest.flatMap Prod.snd := hdisj' v hvZ
            have hvP : v ∉ P_rest := fun h ↦ hvR (by
              obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 h
              exact List.mem_flatMap.2 ⟨b, (List.mem_filter.1 hb).1, hvb⟩)
            have hS : S v α = S v σ := hdep v (List.mem_append_left _ hvZ) α σ fun x hx ↦ by
              obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
              cases j with
              | zero => omega
              | succ j =>
                have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
                exact absurd (List.mem_flatMap.2 ⟨rest[j], List.getElem_mem hj', huj⟩) hvR
            simp [hvZ, hvP, hα v hvR, α₀, hS, P_rest]
          · simp only [hvZ, List.mem_append, false_or, P_rest]
    · have hq' : q = !player := by cases q <;> cases player <;> simp_all
      subst hq'
      have hP : (((!player, Z) :: rest).filter fun b ↦ b.1 == player).flatMap Prod.snd = P_rest :=
        by simp [P_rest]
      simp only [EvalGame, hqp, ↓reduceIte, hP]
      constructor
      · intro hall
        let fixZ (α : ℕ → Bool) : ℕ → Bool := fun v ↦
          if v ∈ Z then α v else σ v
        have hfix (α : ℕ → Bool) : ∀ v, v ∉ Z → fixZ α v = σ v := fun v hv ↦ by simp [fixZ, hv]
        have hex (γ : ℕ → Bool) :=
          (evalGame_strategy_aux player rest φ (fixZ γ) hndRest).1 (hall (fixZ γ) (hfix γ))
        choose S_fam hS_dep hS_win using hex
        refine ⟨fun u α ↦ S_fam (fixZ α) u α, fun u hu α β hαβ ↦ ?_, fun α hα ↦ ?_⟩
        · have hfixEq : fixZ α = fixZ β := by
            funext x
            dsimp only [fixZ]
            by_cases hxZ : x ∈ Z
            · simp only [hxZ, ↓reduceIte]
              obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
              obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem (List.mem_filter.1 hb).1
              exact hαβ x ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj,
                Nat.zero_lt_succ j, rfl, hxZ, by simpa [hbj] using hub⟩
            · simp [hxZ]
          dsimp only
          rw [hfixEq]
          refine hS_dep (fixZ β) u hu α β fun x hx ↦ ?_
          obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
          exact hαβ x ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
            Nat.succ_lt_succ hij, hqi, hxi, huj⟩
        · refine hS_win (fixZ α) α fun v hvr ↦ ?_
          dsimp only [fixZ]
          by_cases hvZ : v ∈ Z
          · simp [hvZ]
          · simp only [hvZ, ↓reduceIte, hα v (by simp [hvZ, hvr])]
      · rintro ⟨S, hdep, hwin⟩ α₀ hα₀
        refine (evalGame_strategy_aux player rest φ α₀ hndRest).2
          ⟨fun u α ↦ S u (fun w ↦ if w ∈ Z then α₀ w else α w),
            fun u hu α β hαβ ↦ ?_, fun α hα ↦ ?_⟩
        · refine hdep u hu _ _ fun x hx ↦ ?_
          by_cases hxZ : x ∈ Z
          · simp [hxZ]
          · simp only [hxZ, ↓reduceIte]
            obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
            cases i with
            | zero => exact absurd hxi hxZ
            | succ i =>
              cases j with
              | zero => omega
              | succ j =>
                exact hαβ x ⟨i, j, Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
                  Nat.lt_of_succ_lt_succ hij, hqi, hxi, huj⟩
        · have heq : (fun w ↦ if w ∈ Z then α₀ w else α w) = α := by
            funext w
            by_cases hwZ : w ∈ Z
            · simp only [hwZ, ↓reduceIte, hα w (hdisj' w hwZ)]
            · simp [hwZ]
          simp only [heq]
          refine hwin α fun v hv ↦ ?_
          simp only [List.flatMap_cons, List.mem_append, not_or] at hv
          rw [hα v hv.2, hα₀ v hv.1]

/-- A well-formed `PCNF` is false if and only if it admits a Herbrand countermodel. -/
theorem isFalse_iff_exists_herbrandStrategy {Φ : PCNF} (hwf : Φ.WellFormed) :
    Φ.IsFalse ↔ ∃ S, Φ.IsHerbrandStrategy S := by
  rw [IsFalse, evalGame_strategy_aux false Φ.qprefix Φ.matrix (fun _ ↦ false) hwf.2.2.1]
  have hfilt : (Φ.qprefix.filter fun b ↦ b.1 == false).flatMap Prod.snd = Φ.univVars := by
    simp [PCNF.univVars]
  simp only [hfilt, Bool.not_false]
  constructor
  · rintro ⟨S, hdep, hwin⟩
    refine ⟨S, fun u hu α β hαβ ↦ hdep u hu α β fun x hx ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨i, j, hi, hj, hij, hqi, hxi, huj⟩ := hx
      have hxe : x ∈ Φ.existVars := mem_existVars_iff.2 ⟨(Φ.qprefix[i]).2, by
        have hmem := List.getElem_mem hi
        rcases h : Φ.qprefix[i] with ⟨qi, Zi⟩
        simp only [h] at hqi hxi hmem
        subst hqi
        exact hmem, hxi⟩
      exact hαβ x hxe ⟨i, j, hi, hj, hij, hxi, huj⟩
    · let α' : ℕ → Bool := fun v ↦ if v ∈ Φ.vars then α v else false
      have h1 := hwin α' (fun v hv ↦ by simp [α', vars, hv])
      rw [← h1]
      refine CNF.eval_congr fun v hvm ↦ ?_
      have hvv : v ∈ Φ.vars := hwf.2.2.2 v hvm
      by_cases hvu : v ∈ Φ.univVars
      · simp only [hvu, ↓reduceIte]
        exact hdep v hvu α α' fun x hx ↦ by
          obtain ⟨i, _, hi, _, _, _, hxi, _⟩ := hx
          have hxv : x ∈ Φ.vars := mem_vars_iff.2 ⟨Φ.qprefix[i], List.getElem_mem hi, hxi⟩
          simp [α', hxv]
      · simp [hvu, α', hvv]
  · rintro ⟨S, hdep, hwin⟩
    refine ⟨S, fun u hu α β hαβ ↦ hdep u hu α β fun x hxe hprec ↦ ?_, fun α _ ↦ hwin α⟩
    obtain ⟨i, j, hi, hj, hij, hxi, huj⟩ := hprec
    obtain ⟨Zx, hZx, hvx⟩ := mem_existVars_iff.1 hxe
    obtain ⟨i', hi', hei'⟩ := List.getElem_of_mem hZx
    have hii' : i = i' := hwf.block_index_unique hi hi' hxi (by simpa [hei'] using hvx)
    subst hii'
    exact hαβ x ⟨i, j, hi, hj, hij, by simp [hei'], hxi, huj⟩

/-- A well-formed `PCNF` is true if and only if it admits a Skolem winning strategy. -/
theorem isTrue_iff_exists_skolemStrategy {Φ : PCNF} (hwf : Φ.WellFormed) :
    Φ.IsTrue ↔ ∃ S, Φ.IsSkolemStrategy S := by
  rw [IsTrue, evalGame_strategy_aux true Φ.qprefix Φ.matrix (fun _ ↦ false) hwf.2.2.1]
  have hfilt : (Φ.qprefix.filter fun b ↦ b.1 == true).flatMap Prod.snd = Φ.existVars := by
    simp [PCNF.existVars]
  simp only [hfilt, Bool.not_true]
  constructor
  · rintro ⟨S, hdep, hwin⟩
    refine ⟨S, fun x hx α β hαβ ↦ hdep x hx α β fun u hu ↦ ?_, fun β ↦ ?_⟩
    · obtain ⟨i, j, hi, hj, hij, hqi, hui, hxj⟩ := hu
      have huu : u ∈ Φ.univVars := mem_univVars_iff.2 ⟨(Φ.qprefix[i]).2, by
        have hmem := List.getElem_mem hi
        rcases h : Φ.qprefix[i] with ⟨qi, Zi⟩
        simp only [h] at hqi hui hmem
        subst hqi
        exact hmem, hui⟩
      exact hαβ u huu ⟨i, j, hi, hj, hij, hui, hxj⟩
    · let β' : ℕ → Bool := fun v ↦ if v ∈ Φ.vars then β v else false
      have h1 := hwin β' (fun v hv ↦ by simp [β', vars, hv])
      rw [← h1]
      refine CNF.eval_congr fun v hvm ↦ ?_
      have hvv : v ∈ Φ.vars := hwf.2.2.2 v hvm
      by_cases hve : v ∈ Φ.existVars
      · simp only [hve, ↓reduceIte]
        exact hdep v hve β β' fun u hu ↦ by
          obtain ⟨i, _, hi, _, _, _, hui, _⟩ := hu
          have huv : u ∈ Φ.vars := mem_vars_iff.2 ⟨Φ.qprefix[i], List.getElem_mem hi, hui⟩
          simp [β', huv]
      · simp [hve, β', hvv]
  · rintro ⟨S, hdep, hwin⟩
    refine ⟨S, fun x hx α β hαβ ↦ hdep x hx α β fun u huu hprec ↦ ?_, fun β _ ↦ hwin β⟩
    obtain ⟨i, j, hi, hj, hij, hui, hxj⟩ := hprec
    obtain ⟨Zu, hZu, hvu⟩ := mem_univVars_iff.1 huu
    obtain ⟨i', hi', hei'⟩ := List.getElem_of_mem hZu
    have hii' : i = i' := hwf.block_index_unique hi hi' hui (by simpa [hei'] using hvu)
    subst hii'
    exact hαβ u ⟨i, j, hi, hj, hij, by simp [hei'], hui, hxj⟩

end PCNF

end CslibFrontier.Logic.PL.PrenexCNF
