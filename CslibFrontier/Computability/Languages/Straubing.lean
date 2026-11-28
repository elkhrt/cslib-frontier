module

public import CslibFrontier.Computability.Languages.Schutzenberger
public import CslibFrontier.Logics.FirstOrder.WordFO
import CslibFrontier.Logics.SecondOrder.WordMSO.StarFree
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Straubing's Theorem: Quasi-Aperiodic Monoid Morphisms in `FO[+]`

Proves Straubing's theorem: every formal language recognized by a quasi-aperiodic monoid
morphism `h : FreeMonoid α →* M` into a finite monoid `M` is definable in first-order logic
with addition (`FO[+]`, via `FO[<, MOD]`) and consequently lies in `InAC0 E` for every alphabet
encoding `E`.
-/

public section

namespace CslibFrontier.Computability.Languages
open CslibFrontier.Computability.Circuit.Boolean CslibFrontier.Logics.FirstOrder

open Cslib.Language Cslib.Logic.WordMSO WordFOFormula

/-- A monoid morphism `h : FreeMonoid α →* M` is **quasi-aperiodic** if for every `k : ℕ`, every
group contained in `h(α^k)` is trivial (`IsAperiodicSubset`). -/
@[expose] def IsQuasiAperiodicMonoidHom {α M : Type*} [Monoid M] (h : FreeMonoid α →* M) : Prop :=
  ∀ k : ℕ, IsAperiodicSubset { m : M | ∃ w : List α, w.length = k ∧ h (FreeMonoid.ofList w) = m }

/-- Setwise product in `Finset M` used to find a stability index `d ≥ 1`. -/
private def finsetMul {M : Type*} [Monoid M] [DecidableEq M] (A B : Finset M) : Finset M :=
  A.biUnion fun a => B.image (a * ·)

private theorem mem_finsetMul {M : Type*} [Monoid M] [DecidableEq M] {A B : Finset M} {x : M} :
    x ∈ finsetMul A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp [finsetMul]

/-- Wrapper equipping `Finset M` with setwise monoid multiplication. -/
@[ext]
private structure FinsetMonoid (M : Type*) where
  val : Finset M

private instance {M : Type*} [Monoid M] [DecidableEq M] : Monoid (FinsetMonoid M) where
  mul A B := ⟨finsetMul A.val B.val⟩
  one := ⟨{1}⟩
  mul_assoc A B C := by
    cases A with | mk a =>
    cases B with | mk b =>
    cases C with | mk c =>
    apply FinsetMonoid.ext; ext x
    change x ∈ finsetMul (finsetMul a b) c ↔ x ∈ finsetMul a (finsetMul b c)
    simp only [mem_finsetMul]
    constructor
    · rintro ⟨ab, ⟨a', ha, b', hb, rfl⟩, c', hc, rfl⟩
      exact ⟨a', ha, b' * c', ⟨b', hb, c', hc, rfl⟩, (mul_assoc a' b' c').symm⟩
    · rintro ⟨a', ha, bc, ⟨b', hb, c', hc, rfl⟩, rfl⟩
      exact ⟨a' * b', ⟨a', ha, b', hb, rfl⟩, c', hc, mul_assoc a' b' c'⟩
  one_mul A := by
    cases A with | mk a =>
    apply FinsetMonoid.ext; ext x
    change x ∈ finsetMul {1} a ↔ x ∈ a
    simp [mem_finsetMul]
  mul_one A := by
    cases A with | mk a =>
    apply FinsetMonoid.ext; ext x
    change x ∈ finsetMul a {1} ↔ x ∈ a
    simp [mem_finsetMul]

private instance {M : Type*} [Finite M] : Finite (FinsetMonoid M) :=
  Finite.of_injective FinsetMonoid.val fun a b h => by cases a; cases b; cases h; rfl

/-- Translate a `WordMSO.Formula (Fin d → α) m n` (with `IsFO`, `n = 0`) into a `WordFOFormula α m`
(`IsFOPlus`) acting on block-starting positions `0, d, 2d, ..., (q-1)d` of a word `w : List α` of
length `d * q + r` (`0 ≤ r < d`). -/
private def translateBlockFO {α : Type*} (d r : ℕ) :
    {m n : ℕ} → Cslib.Logic.WordMSO.Formula (Fin d → α) m n → WordFOFormula α m
  | m, _, .letter blk x =>
    listAnd ((List.finRange d).map fun j : Fin d =>
      .ex (and (addConst0 j.val x.castSucc (Fin.last m)) (.letter (blk j) (Fin.last m))))
  | _, _, .lt x y => ltOfAdd x y
  | _, _, .mem _ _ => .falsum
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (translateBlockFO d r φ) (translateBlockFO d r ψ)
  | m, _, .ex φ =>
    .ex (and (and (modOfAdd d 0 (Fin.last m))
      (.ex (addConst0 (d - 1 + r) (Fin.last m).castSucc (Fin.last (m + 1)))))
      (translateBlockFO d r φ))
  | _, _, .exSet _ => .falsum

private theorem isFOPlus_translateBlockFO {α : Type*} (d r : ℕ) {m n : ℕ}
    (φ : Cslib.Logic.WordMSO.Formula (Fin d → α) m n) (hφ : φ.IsFO) (hn : n = 0) :
    (translateBlockFO d r φ).IsFOPlus := by
  induction φ with
  | letter blk x =>
    refine isFOPlus_listAnd fun ψ hψ => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
    exact isFOPlus_and (isFOPlus_addConst0 j.val _ _) trivial
  | lt x y => exact isFOPlus_ltOfAdd x y
  | mem _ j => subst hn; exact j.elim0
  | falsum => exact trivial
  | imp _ _ ih1 ih2 =>
    rw [Cslib.Logic.WordMSO.Formula.isFO_imp] at hφ
    exact ⟨ih1 hφ.1 hn, ih2 hφ.2 hn⟩
  | ex _ ih =>
    rw [Cslib.Logic.WordMSO.Formula.isFO_ex] at hφ
    exact isFOPlus_and (isFOPlus_and (isFOPlus_modOfAdd d 0 _) (isFOPlus_addConst0 _ _ _))
      (ih hφ hn)
  | exSet _ => exact absurd hφ (Cslib.Logic.WordMSO.Formula.not_isFO_exSet _)

private theorem realize_translateBlockFO {α : Type*} {d r q m n : ℕ} (hd : 0 < d) (_hr : r < d)
    (w : Fin (d * q + r) → α)
    (W : Fin q → (Fin d → α))
    (hW : ∀ (p : Fin q) (j : Fin d),
      W p j = w ⟨d * p.val + j.val, by
        have h1 : d * p.val + j.val < d * p.val + d := Nat.add_lt_add_left j.isLt _
        have h2 : d * p.val + d ≤ d * q := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d p.isLt
        omega⟩)
    (φ : Cslib.Logic.WordMSO.Formula (Fin d → α) m n) (hφ : φ.IsFO) (hn : n = 0)
    (v : Fin m → Fin q) (s : Fin n → Set (Fin q)) :
    (translateBlockFO d r φ).Realize w (fun _ _ => False)
      (fun k => ⟨d * (v k).val, by
        have h1 : d * (v k).val < d * q := Nat.mul_lt_mul_of_pos_left (v k).isLt hd
        omega⟩) ↔
      φ.Realize W v s := by
  induction φ with
  | letter blk x =>
    simp only [translateBlockFO, realize_listAnd, List.mem_map, List.mem_finRange, true_and,
      Cslib.Logic.WordMSO.Formula.realize_letter]
    constructor
    · intro h
      funext j
      have hj := h _ ⟨j, rfl⟩
      simp only [Realize, realize_and, realize_addConst0, Fin.snoc_last, Fin.snoc_castSucc] at hj
      obtain ⟨i, hi_eq, hi_let⟩ := hj
      rw [hW (v x) j]
      have hlt : d * (v x).val + j.val < d * q + r := by
        have h2 : d * (v x).val + d ≤ d * q := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d (v x).isLt
        have := j.isLt; omega
      have hfin : (⟨d * (v x).val + j.val, hlt⟩ : Fin (d * q + r)) = i := Fin.ext hi_eq.symm
      rw [hfin]; exact hi_let
    · rintro hEq _ ⟨j, rfl⟩
      simp only [Realize, realize_and, realize_addConst0, Fin.snoc_last, Fin.snoc_castSucc]
      have hlt : d * (v x).val + j.val < d * q + r := by
        have h2 : d * (v x).val + d ≤ d * q := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d (v x).isLt
        have := j.isLt; omega
      refine ⟨⟨d * (v x).val + j.val, hlt⟩, rfl, ?_⟩
      rw [← hW (v x) j, hEq]
  | lt x y =>
    simp only [translateBlockFO, realize_ltOfAdd, Cslib.Logic.WordMSO.Formula.realize_lt,
      Fin.lt_def]
    exact Nat.mul_lt_mul_left hd
  | mem _ j => subst hn; exact j.elim0
  | falsum => rfl
  | imp _ _ ih1 ih2 =>
    rw [Cslib.Logic.WordMSO.Formula.isFO_imp] at hφ
    simp only [translateBlockFO, Realize, Cslib.Logic.WordMSO.Formula.realize_imp,
      ih1 hφ.1 hn v s, ih2 hφ.2 hn v s]
  | ex φ ih =>
    rw [Cslib.Logic.WordMSO.Formula.isFO_ex] at hφ
    simp only [translateBlockFO, Realize, realize_and, realize_modOfAdd hd, realize_addConst0,
      Fin.snoc_last, Fin.snoc_castSucc, Cslib.Logic.WordMSO.Formula.realize_ex]
    constructor
    · rintro ⟨i, ⟨⟨hmod, ⟨k, hk⟩⟩, hphi⟩⟩
      have hdiv_eq : d * (i.val / d) = i.val := by
        have := Nat.div_add_mod i.val d; omega
      have hp_lt : i.val / d < q := by
        have hklt : k.val < d * q + r := k.isLt
        have hmul : d * (i.val / d + 1) = i.val + d := by rw [Nat.mul_add, mul_one, hdiv_eq]
        have hle : d * (i.val / d + 1) ≤ d * q := by omega
        have := Nat.le_of_mul_le_mul_left hle hd
        omega
      let p : Fin q := ⟨i.val / d, hp_lt⟩
      let vp : Fin (_ + 1) → Fin q := Fin.snoc v p
      refine ⟨p, (ih hφ hn vp s).mp ?_⟩
      have hfn : (fun t => (⟨d * (vp t).val, by
            have := Nat.mul_lt_mul_of_pos_left (vp t).isLt hd; omega⟩ : Fin (d * q + r))) =
          Fin.snoc (fun k => ⟨d * (v k).val, by
            have := Nat.mul_lt_mul_of_pos_left (v k).isLt hd; omega⟩) i := by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp [vp, p, hdiv_eq]
        · intro j; simp [vp]
      rwa [hfn]
    · rintro ⟨p, hphi⟩
      have hi_lt : d * p.val < d * q + r := by
        have := Nat.mul_lt_mul_of_pos_left p.isLt hd; omega
      let i : Fin (d * q + r) := ⟨d * p.val, hi_lt⟩
      have hk_lt : i.val + (d - 1 + r) < d * q + r := by
        have h1 : d * p.val + d ≤ d * q := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d p.isLt
        dsimp only [i]; omega
      let vp : Fin (_ + 1) → Fin q := Fin.snoc v p
      let vi : Fin (_ + 1) → Fin (d * q + r) :=
        Fin.snoc (fun k => ⟨d * (v k).val, by
          have := Nat.mul_lt_mul_of_pos_left (v k).isLt hd; omega⟩) i
      refine ⟨i, ⟨⟨by simp [i], ⟨⟨i.val + (d - 1 + r), hk_lt⟩, rfl⟩⟩, ?_⟩⟩
      have hfn : vi = fun t => ⟨d * (vp t).val, by
            have := Nat.mul_lt_mul_of_pos_left (vp t).isLt hd; omega⟩ := by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp [vi, vp, i]
        · intro j; simp [vi, vp]
      change (translateBlockFO d r φ).Realize w (fun _ _ => False) vi
      rw [hfn]
      exact (ih hφ hn vp s).mpr hphi
  | exSet _ => exact absurd hφ (Cslib.Logic.WordMSO.Formula.not_isFO_exSet _)

/-- Helper: a finite semigroup with no nontrivial group subset is aperiodic. -/
private theorem isAperiodicSemigroup_of_no_nontrivial_group {S : Type*} [Semigroup S] [Finite S]
    (hno : IsAperiodicSubset (Set.univ : Set S)) : IsAperiodicSemigroup S := by
  let : Monoid (Option S) :=
    { one := none
      mul := fun a b =>
        match a, b with
        | none, y => y
        | x, none => x
        | some x, some y => some (x * y)
      one_mul := fun a => by cases a <;> rfl
      mul_one := fun a => by cases a <;> rfl
      mul_assoc := fun a b c => by
        cases a <;> cases b <;> cases c <;> try rfl
        exact congrArg some (mul_assoc _ _ _) }
  have hApOpt : IsAperiodicMonoid (Option S) := by
    rw [isAperiodicMonoid_iff_no_nontrivial_group]
    intro G hG
    by_cases hnone : none ∈ G
    · intro x hx y hy
      obtain ⟨e, he, _, hid, hinv⟩ := hG
      have he_none : e = none := (hid none hnone).2
      subst he_none
      have h1 : ∀ z ∈ G, z = none := by
        intro z hz
        obtain ⟨u, _, hzu, _⟩ := hinv z hz
        cases z with
        | none => rfl
        | some sz =>
          cases u with
          | none => cases hzu
          | some su => cases hzu
      exact (h1 x hx).trans (h1 y hy).symm
    · let GS : Set S := { s : S | some s ∈ G }
      have hGS_grp : IsGroupSubset GS := by
        obtain ⟨e, he, hmul, hid, hinv⟩ := hG
        cases e with
        | none => exact absurd he hnone
        | some se =>
          refine ⟨se, he, fun x hx y hy => hmul (some x) hx (some y) hy, ?_, ?_⟩
          · intro x hx
            have h1 := hid (some x) hx
            exact ⟨Option.some.inj h1.1, Option.some.inj h1.2⟩
          · intro x hx
            obtain ⟨z, hz, hz1, hz2⟩ := hinv (some x) hx
            cases z with
            | none => exact absurd hz hnone
            | some sz => exact ⟨sz, hz, Option.some.inj hz1, Option.some.inj hz2⟩
      have hsub := hno GS (Set.subset_univ _) hGS_grp
      intro x hx y hy
      cases x with
      | none => exact absurd hx hnone
      | some sx =>
        cases y with
        | none => exact absurd hy hnone
        | some sy => exact congrArg some (hsub hx hy)
  obtain ⟨n, hn⟩ := hApOpt
  have hpow : ∀ (s : S) (k : ℕ), (some s : Option S) ^ (k + 1) = some (spow s k) := by
    intro s k
    induction k with
    | zero => simp [spow_zero]
    | succ k ih => rw [pow_succ, ih, spow_succ]; rfl
  refine ⟨n, fun s => ?_⟩
  have h1 := hn (some s)
  have h2 := congrArg (· * some s) h1
  rw [← pow_succ, ← pow_succ, hpow s (n + 1), hpow s n] at h2
  exact Option.some.inj h2

/-- **Straubing's Theorem**: Every language recognized by a quasi-aperiodic monoid morphism
`h : FreeMonoid α →* M` into a finite monoid `M` is definable in $\mathrm{FO}_\Sigma[+]$ (via
$\mathrm{FO}_\Sigma[<, \mathrm{MOD}]$). -/
theorem quasiAperiodic_monoid_isFOPlus {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (h : FreeMonoid α →* M) (hqa : IsQuasiAperiodicMonoidHom h) (F : Set M) :
    InFOPlus (({ w : List α | h (FreeMonoid.ofList w) ∈ F } : Set (List α)) :
      _root_.Language α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype M := Fintype.ofFinite M
  let S1 : FinsetMonoid M := ⟨Finset.univ.image fun a : α => h (FreeMonoid.of a)⟩
  let d : ℕ := monoidOmega (FinsetMonoid M)
  have hd : 0 < d := monoidOmega_pos (FinsetMonoid M)
  have hSd_idem : S1 ^ d * S1 ^ d = S1 ^ d := pow_monoidOmega_mul_self S1
  have hpow_spec : ∀ k : ℕ, ∀ m : M,
      m ∈ (S1 ^ k).val ↔ ∃ w : List α, w.length = k ∧ h (FreeMonoid.ofList w) = m := by
    intro k
    induction k with
    | zero =>
      intro m
      change m ∈ ({1} : Finset M) ↔ _
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], rfl, map_one h⟩
      · rintro ⟨w, hlen, rfl⟩
        rw [List.eq_nil_of_length_eq_zero hlen]; exact map_one h
    | succ k ih =>
      intro m
      rw [pow_succ']
      change m ∈ finsetMul S1.val (S1 ^ k).val ↔ _
      simp only [mem_finsetMul, S1, Finset.mem_image, Finset.mem_univ, true_and, ih]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, b, ⟨u, hulen, rfl⟩, rfl⟩
        exact ⟨a :: u, by simp [hulen],
          map_mul h (FreeMonoid.of a) (FreeMonoid.ofList u)⟩
      · rintro ⟨w, hwlen, rfl⟩
        cases w with
        | nil => simp at hwlen
        | cons a u =>
          exact ⟨h (FreeMonoid.of a), ⟨a, rfl⟩, h (FreeMonoid.ofList u),
            ⟨u, by simpa using hwlen, rfl⟩,
            (map_mul h (FreeMonoid.of a) (FreeMonoid.ofList u)).symm⟩
  let Sd := { m : M // m ∈ (S1 ^ d).val }
  let : Semigroup Sd :=
    { mul := fun x y => ⟨x.1 * y.1, by
        have : x.1 * y.1 ∈ (S1 ^ d * S1 ^ d).val :=
          mem_finsetMul.mpr ⟨x.1, x.2, y.1, y.2, rfl⟩
        rwa [hSd_idem] at this⟩
      mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1) }
  have hSd_ap : IsAperiodicSemigroup Sd := by
    refine isAperiodicSemigroup_of_no_nontrivial_group fun G _ hG => ?_
    let GM : Set M := Subtype.val '' G
    have hGM_sub : GM ⊆ { m : M | ∃ w : List α, w.length = d ∧
        h (FreeMonoid.ofList w) = m } := by
      rintro m ⟨s, _, rfl⟩
      exact (hpow_spec d s.1).mp s.2
    have hGM_grp : IsGroupSubset GM := by
      obtain ⟨e, he, hmul, hid, hinv⟩ := hG
      refine ⟨e.1, ⟨e, he, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨s₁, h₁, rfl⟩ _ ⟨s₂, h₂, rfl⟩
        exact ⟨s₁ * s₂, hmul s₁ h₁ s₂ h₂, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        have h1 := hid s hs
        exact ⟨congrArg Subtype.val h1.1, congrArg Subtype.val h1.2⟩
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨z, hz, hz1, hz2⟩ := hinv s hs
        exact ⟨z.1, ⟨z, hz, rfl⟩, congrArg Subtype.val hz1, congrArg Subtype.val hz2⟩
    have hsub := hqa d GM hGM_sub hGM_grp
    intro x hx y hy
    exact Subtype.ext (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  let fBlk : (Fin d → α) → Sd := fun blk =>
    ⟨h (FreeMonoid.ofList (List.ofFn blk)),
      (hpow_spec d _).mpr ⟨List.ofFn blk, List.length_ofFn, rfl⟩⟩
  have hBlkFO : ∀ s : Sd, ∃ φ : Cslib.Logic.WordMSO.Sentence (Fin d → α),
      φ.IsFO ∧ φ.language =
        (({ W : List (Fin d → α) | evalOpt fBlk W = some s } : Set _) : _root_.Language _) :=
    fun s => (aperiodic_semigroup_evalOpt_isStarFree hSd_ap fBlk s).foDefinable
  choose φBlk hφBlk_fo hφBlk_lang using hBlkFO
  let ShortIdx := { p : Σ r : Fin d, (Fin r.val → α) //
    h (FreeMonoid.ofList (List.ofFn p.2)) ∈ F }
  let LongIdx := { p : (Σ r : Fin d, (Fin r.val → α)) × Sd //
    p.2.1 * h (FreeMonoid.ofList (List.ofFn p.1.2)) ∈ F }
  let LongLang (p : LongIdx) : _root_.Language α :=
    { w : List α | ∃ q : ℕ, 0 < q ∧ ∃ hlen : w.length = d * q + p.1.1.1.val,
      (∀ j : Fin p.1.1.1.val, w[d * q + j.val]'(by omega) = p.1.1.2 j) ∧
      evalOpt fBlk (List.ofFn fun i : Fin q => fun j : Fin d =>
        w[d * i.val + j.val]'(by
          have h1 : d * i.val + d ≤ d * q := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d i.isLt
          have := j.isLt; omega)) = some p.1.2 }
  have hcast_real : ∀ {n₁ n₂ : ℕ} (heqN : n₁ = n₂) (u₁ : Fin n₁ → α) (u₂ : Fin n₂ → α),
      (∀ i : Fin n₁, u₁ i = u₂ (Fin.cast heqN i)) →
      ∀ (ψ : WordFOFormula α 0),
        ψ.Realize u₁ (fun _ _ => False) Fin.elim0 ↔
        ψ.Realize u₂ (fun _ _ => False) Fin.elim0 := by
    rintro n₁ _ rfl u₁ u₂ hu ψ
    have : u₁ = u₂ := funext fun i => hu i
    rw [this]
  have hcast_mso : ∀ {n₁ n₂ : ℕ} (heqN : n₁ = n₂) (u₁ : Fin n₁ → (Fin d → α))
      (u₂ : Fin n₂ → (Fin d → α)),
      (∀ i : Fin n₁, u₁ i = u₂ (Fin.cast heqN i)) →
      ∀ (ψ : Cslib.Logic.WordMSO.Sentence (Fin d → α)),
        ψ.Realize u₁ Fin.elim0 Fin.elim0 ↔ ψ.Realize u₂ Fin.elim0 Fin.elim0 := by
    rintro n₁ _ rfl u₁ u₂ hu ψ
    have : u₁ = u₂ := funext fun i => hu i
    rw [this]
  have hshort : ∀ p : ShortIdx, InFOPlus ({List.ofFn p.1.2} : _root_.Language α) := by
    intro ⟨⟨r, rem⟩, _⟩
    let ψ : WordFOFormula α 0 :=
      and (lenEq r.val)
        (listAnd ((List.finRange r.val).map fun j : Fin r.val =>
          .ex (and (const0 j.val (Fin.last 0)) (.letter (rem j) (Fin.last 0)))))
    have hψ : ψ.IsFOPlus :=
      isFOPlus_and (isFOPlus_lenEq r.val) (isFOPlus_listAnd fun θ hθ => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hθ
        exact isFOPlus_and (isFOPlus_const0 j.val _) trivial)
    refine ⟨ψ, hψ, ?_⟩
    ext w
    change ψ.Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) Fin.elim0 ↔
      w = List.ofFn rem
    simp only [ψ, realize_and, realize_lenEq, realize_listAnd, List.mem_map, List.mem_finRange,
      true_and]
    constructor
    · rintro ⟨hlen, hlets⟩
      refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun i hi₁ hi₂ => ?_
      have hj := hlets _ ⟨⟨i, by omega⟩, rfl⟩
      simp only [Realize, realize_and, realize_const0, Fin.snoc_last] at hj
      obtain ⟨k, hk_eq, hk_let⟩ := hj
      rw [List.getElem_ofFn]
      simpa [hk_eq] using hk_let
    · rintro rfl
      refine ⟨List.length_ofFn, ?_⟩
      rintro _ ⟨j, rfl⟩
      simp only [Realize, realize_and, realize_const0, Fin.snoc_last]
      exact ⟨⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩, rfl, by simp⟩
  have hlong : ∀ p : LongIdx, InFOPlus (LongLang p) := by
    intro ⟨⟨⟨r, rem⟩, s⟩, _⟩
    let condLenRem : WordFOFormula α 0 :=
      .ex (and (modOfAdd d 0 (Fin.last 0))
        (.ex (and (and (lastOfAdd (Fin.last 1))
          (addConst0 (d - 1 + r.val) (Fin.last 0).castSucc (Fin.last 1)))
          (listAnd ((List.finRange r.val).map fun j : Fin r.val =>
            .ex (and (addConst0 (d + j.val) (Fin.last 0).castSucc.castSucc (Fin.last 2))
              (.letter (rem j) (Fin.last 2))))))))
    let ψ : WordFOFormula α 0 := and condLenRem (translateBlockFO d r.val (φBlk s))
    have hψ : ψ.IsFOPlus := by
      refine isFOPlus_and ?_ (isFOPlus_translateBlockFO d r.val (φBlk s) (hφBlk_fo s) rfl)
      refine isFOPlus_and (isFOPlus_modOfAdd d 0 _) ?_
      refine isFOPlus_and (isFOPlus_and (isFOPlus_lastOfAdd _) (isFOPlus_addConst0 _ _ _)) ?_
      refine isFOPlus_listAnd fun θ hθ => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hθ
      exact isFOPlus_and (isFOPlus_addConst0 _ _ _) trivial
    refine ⟨ψ, hψ, ?_⟩
    ext w
    change ψ.Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) Fin.elim0 ↔ _
    simp only [ψ, condLenRem, realize_and, Realize, realize_modOfAdd hd, realize_lastOfAdd,
      realize_addConst0, realize_listAnd, List.mem_map, List.mem_finRange, true_and,
      Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨⟨b, hbmod, y, ⟨hylast, hyb⟩, hrem⟩, htr⟩
      have hbdiv : d * (b.val / d) = b.val := by have := Nat.div_add_mod b.val d; omega
      let q := b.val / d + 1
      have hlen : w.length = d * q + r.val := by
        have : d * q = b.val + d := by dsimp only [q]; rw [Nat.mul_add, mul_one, hbdiv]
        omega
      refine ⟨q, Nat.succ_pos _, hlen, ?_, ?_⟩
      · intro j
        have hj := hrem _ ⟨j, rfl⟩
        simp only [Realize, realize_and, realize_addConst0, Fin.snoc_last, Fin.snoc_castSucc] at hj
        obtain ⟨k, hk_eq, hk_let⟩ := hj
        have hk_idx : k.val = d * q + j.val := by
          have : d * q = b.val + d := by dsimp only [q]; rw [Nat.mul_add, mul_one, hbdiv]
          omega
        simpa [hk_idx] using hk_let
      · let w' : Fin (d * q + r.val) → α := fun i => w[i.val]'(by omega)
        let W : Fin q → (Fin d → α) := fun i j =>
          w[d * i.val + j.val]'(by
            have h1 : d * i.val + d ≤ d * q := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d i.isLt
            have := j.isLt; omega)
        have htr' : (translateBlockFO d r.val (φBlk s)).Realize w' (fun _ _ => False)
            Fin.elim0 :=
          (hcast_real hlen (fun i => w[i]) w' (fun _ => rfl) _).mp htr
        have hrealW : (φBlk s).Realize W Fin.elim0 Fin.elim0 :=
          (realize_translateBlockFO hd r.isLt w' W (fun _ _ => rfl) (φBlk s)
            (hφBlk_fo s) rfl Fin.elim0 Fin.elim0).mp (by convert htr' using 1)
        have hmem : List.ofFn W ∈ (φBlk s).language := by
          change (φBlk s).Realize (fun i : Fin (List.ofFn W).length => (List.ofFn W)[i])
            Fin.elim0 Fin.elim0
          exact (hcast_mso List.length_ofFn (fun i => (List.ofFn W)[i]) W
            (fun i => by change (List.ofFn W)[i.val] = _; rw [List.getElem_ofFn]; rfl)
            (φBlk s)).mpr hrealW
        rw [hφBlk_lang s] at hmem
        exact hmem
    · rintro ⟨q, hqpos, hlen, hrem, heval⟩
      dsimp only at hlen
      have hdm : d * (q - 1) + d = d * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
      let b_val : ℕ := d * (q - 1)
      have hb_lt : b_val < w.length := by dsimp only [b_val]; omega
      let y_val : ℕ := w.length - 1
      have hy_lt : y_val < w.length := by
        have : 1 ≤ d * q := Nat.mul_pos hd hqpos
        dsimp only [y_val]; omega
      have hyb : y_val = b_val + (d - 1 + r.val) := by dsimp only [b_val, y_val]; omega
      refine ⟨⟨⟨b_val, hb_lt⟩, by simp [b_val], ⟨y_val, hy_lt⟩,
        ⟨by dsimp only [y_val]; omega, hyb⟩, ?_⟩, ?_⟩
      · rintro _ ⟨j, rfl⟩
        simp only [Realize, realize_and, realize_addConst0, Fin.snoc_last, Fin.snoc_castSucc]
        have hk_eq : b_val + (d + j.val) = d * q + j.val := by dsimp only [b_val]; omega
        refine ⟨⟨d * q + j.val, by omega⟩, hk_eq.symm, hrem j⟩
      · let w' : Fin (d * q + r.val) → α := fun i => w[i.val]'(by omega)
        let W : Fin q → (Fin d → α) := fun i j =>
          w[d * i.val + j.val]'(by
            have h1 : d * i.val + d ≤ d * q := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d i.isLt
            have := j.isLt; omega)
        have hmem : List.ofFn W ∈ (φBlk s).language := by
          rw [hφBlk_lang s]; exact heval
        have hrealW : (φBlk s).Realize W Fin.elim0 Fin.elim0 :=
          (hcast_mso List.length_ofFn (fun i => (List.ofFn W)[i]) W
            (fun i => by change (List.ofFn W)[i.val] = _; rw [List.getElem_ofFn]; rfl)
            (φBlk s)).mp hmem
        have htr' := (realize_translateBlockFO hd r.isLt w' W (fun _ _ => rfl) (φBlk s)
          (hφBlk_fo s) rfl Fin.elim0 Fin.elim0).mpr hrealW
        have htr'' : (translateBlockFO d r.val (φBlk s)).Realize w' (fun _ _ => False)
            Fin.elim0 := by
          convert htr' using 1
        exact (hcast_real hlen (fun i => w[i]) w' (fun _ => rfl) _).mpr htr''
  let Lshort : _root_.Language α := ⨆ p : ShortIdx, ({List.ofFn p.1.2} : _root_.Language α)
  let Llong : _root_.Language α := ⨆ p : LongIdx, LongLang p
  have hU : InFOPlus (Lshort + Llong) :=
    (InFOPlus.iSup hshort).union (InFOPlus.iSup hlong)
  have heval_blocks : ∀ (q : ℕ) (w : List α) (hlen : w.length = d * q + w.length % d),
      ∀ (hq : 0 < q),
      let r := w.length % d
      let W : Fin q → (Fin d → α) := fun i j =>
        w[d * i.val + j.val]'(by
          have h1 : d * i.val + d ≤ d * q := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d i.isLt
          have := j.isLt; omega)
      let rem : Fin r → α := fun j => w[d * q + j.val]'(by omega)
      ∃ s : Sd, evalOpt fBlk (List.ofFn W) = some s ∧
        h (FreeMonoid.ofList w) = s.1 * h (FreeMonoid.ofList (List.ofFn rem)) := by
    intro q w hlen hq r W rem
    have hne : evalOpt fBlk (List.ofFn W) ≠ none := by
      rw [ne_eq, evalOpt_eq_none_iff]
      intro h0
      have := congrArg List.length h0
      rw [List.length_ofFn, List.length_nil] at this; omega
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨s, hs, ?_⟩
    have hsplit_w : w = (List.ofFn W).flatMap List.ofFn ++ List.ofFn rem := by
      have hlen_flat : ((List.ofFn W).flatMap List.ofFn).length = d * q := by
        rw [List.length_flatMap, List.map_ofFn]
        simp only [Function.comp_def, List.length_ofFn, List.ofFn_const, List.sum_replicate,
          smul_eq_mul, mul_comm]
      refine List.ext_getElem (by rw [List.length_append, hlen_flat, List.length_ofFn]; exact hlen)
        fun t ht₁ ht₂ => ?_
      by_cases htd : t < d * q
      · rw [List.getElem_append_left (by omega)]
        have hget : ∀ (k : ℕ) (f : Fin k → (Fin d → α)) (idx : ℕ) (hidx : idx < d * k)
            (hidx' : idx < ((List.ofFn f).flatMap List.ofFn).length),
            ((List.ofFn f).flatMap List.ofFn)[idx]'hidx' =
              f ⟨idx / d, Nat.div_lt_of_lt_mul hidx⟩
                ⟨idx % d, Nat.mod_lt idx hd⟩ := by
          intro k
          induction k with
          | zero => intro _ _ h; simp at h
          | succ k ih =>
            intro f idx hidx hidx'
            simp only [List.ofFn_succ, List.flatMap_cons]
            by_cases hlt : idx < d
            · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
              have hdiv0 : idx / d = 0 := Nat.div_eq_of_lt hlt
              have hmod : idx % d = idx := Nat.mod_eq_of_lt hlt
              simp [hdiv0, hmod]
            · rw [List.getElem_append_right (by simp; omega)]
              have hidx2 : idx - d < d * k := by rw [Nat.mul_succ] at hidx; omega
              have hidx2' : idx - d <
                  ((List.ofFn fun i : Fin k => f i.succ).flatMap List.ofFn).length := by
                rw [List.length_flatMap, List.map_ofFn]
                simp only [Function.comp_def, List.length_ofFn, List.ofFn_const,
                  List.sum_replicate, smul_eq_mul]
                rw [mul_comm]; exact hidx2
              have hrec := ih (fun i : Fin k => f i.succ) (idx - d) hidx2 hidx2'
              simp only [List.length_ofFn]
              rw [hrec]
              congr 1
              · apply Fin.ext; simp only [Fin.val_succ]
                have := Nat.div_eq_sub_div hd (not_lt.mp hlt)
                omega
              · apply Fin.ext; dsimp only
                rw [Nat.mod_eq_sub_mod (not_lt.mp hlt)]
        rw [hget q W t htd _]
        dsimp only [W]
        congr 1
        exact (Nat.div_add_mod t d).symm
      · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
        simp only [rem, hlen_flat]
        congr 1; omega
    have hflat_eval : ∀ (l : List (Fin d → α)) (t : Sd),
        evalOpt fBlk l = some t → h (FreeMonoid.ofList (l.flatMap List.ofFn)) = t.1 := by
      intro l
      induction l with
      | nil =>
        intro _ ht
        rw [(evalOpt_eq_none_iff fBlk).mpr rfl] at ht
        cases ht
      | cons blk blks ih =>
        intro t ht
        rw [List.flatMap_cons, FreeMonoid.ofList_append, map_mul]
        rw [evalOpt_cons] at ht
        cases hrest : evalOpt fBlk blks with
        | none =>
          rw [hrest, Option.some.injEq] at ht
          have hnil : blks = [] := (evalOpt_eq_none_iff fBlk).mp hrest
          subst hnil; subst ht; simp [fBlk]
        | some s' =>
          rw [hrest, Option.some.injEq] at ht
          subst ht
          rw [ih s' hrest]; rfl
    rw [hsplit_w, FreeMonoid.ofList_append, map_mul, hflat_eval (List.ofFn W) s hs]
  let Ltot : _root_.Language α := { w : List α | h (FreeMonoid.ofList w) ∈ F }
  have heq : Lshort + Llong = Ltot := by
    ext w
    change (w ∈ Lshort ∨ w ∈ Llong) ↔ h (FreeMonoid.ofList w) ∈ F
    simp only [Lshort, Llong, Language.mem_iSup]
    constructor
    · rintro (⟨⟨⟨r, rem⟩, hF⟩, hw⟩ | ⟨⟨⟨⟨r, rem⟩, s⟩, hF⟩, hw⟩)
      · change w = List.ofFn rem at hw; subst hw; exact hF
      · obtain ⟨q, hqpos, hlen, hrem, heval⟩ := hw
        have hmod : w.length % d = r.val := by
          rw [hlen, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        have hlen' : w.length = d * q + w.length % d := by rw [hmod]; exact hlen
        obtain ⟨s', hs', hval⟩ := heval_blocks q w hlen' hqpos
        have hss' : s' = s := Option.some.inj (hs'.symm.trans heval)
        subst hss'
        have hrem_eq : List.ofFn (fun j : Fin (w.length % d) => w[d * q + j.val]'(by omega)) =
            List.ofFn rem := by
          refine List.ext_getElem (by simp [hmod]) fun i hi₁ hi₂ => ?_
          simp only [List.getElem_ofFn]
          exact hrem ⟨i, by rw [List.length_ofFn, hmod] at hi₁; exact hi₁⟩
        rw [hval, hrem_eq]; exact hF
    · intro hF
      let q := w.length / d
      let r : Fin d := ⟨w.length % d, Nat.mod_lt w.length hd⟩
      have hlen : w.length = d * q + r.val := (Nat.div_add_mod w.length d).symm
      by_cases hq0 : q = 0
      · left
        have hwr : w.length = r.val := by rw [hlen, hq0]; simp
        let rem : Fin r.val → α := fun j => w[j.val]'(by omega)
        have hwrem : w = List.ofFn rem := by
          refine List.ext_getElem (by simp [hwr]) fun i hi₁ hi₂ => by simp [rem]
        refine ⟨⟨⟨r, rem⟩, by rwa [← hwrem]⟩, ?_⟩
        exact hwrem
      · right
        have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        obtain ⟨s, hs, hval⟩ := heval_blocks q w hlen hqpos
        let rem : Fin r.val → α := fun j => w[d * q + j.val]'(by omega)
        refine ⟨⟨(⟨r, rem⟩, s), ?_⟩, ?_⟩
        · rw [← hval]; exact hF
        · exact ⟨q, hqpos, hlen, fun _ => rfl, hs⟩
  change InFOPlus Ltot
  rw [← heq]
  exact hU

/-- **Corollary of Straubing's Theorem**: every language recognized by a quasi-aperiodic morphism
into a finite monoid lies in `InAC0 E` for every alphabet encoding `E`. -/
theorem quasiAperiodic_monoid_inAC0 {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (E : AlphabetEncoding α) (h : FreeMonoid α →* M) (hqa : IsQuasiAperiodicMonoidHom h)
    (F : Set M) :
    InAC0 E (({ w : List α | h (FreeMonoid.ofList w) ∈ F } : Set (List α)) : _root_.Language α) :=
  (quasiAperiodic_monoid_isFOPlus h hqa F).inAC0 E

end CslibFrontier.Computability.Languages
