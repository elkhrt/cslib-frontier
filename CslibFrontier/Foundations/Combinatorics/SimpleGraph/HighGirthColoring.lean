module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# High-Girth Graphs Without 3-Colorings

Proves by the probabilistic deletion method over finite uniform random graphs that for every
target girth bound `m : ℕ`, there exists a finite simple graph whose girth strictly exceeds `m`
and which admits no proper 3-coloring.

## Main results

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.exists_highGirth_not_threeColorable`:
  for every `m : ℕ`, there exists a finite simple graph `G` on `Fin n` with `(m : ℕ∞) < G.egirth`
  and `¬G.Colorable 3`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

/-- Finite Bernoulli weight `p^|A| * (1 - p)^|F \ A|` over subsets `A ⊆ F`. -/
private noncomputable def bernWeight {α : Type*} [DecidableEq α] (p : ℝ) (F A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (F \ A).card

private theorem bernWeight_nonneg {α : Type*} [DecidableEq α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F A : Finset α) : 0 ≤ bernWeight p F A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem sum_bernWeight_powerset {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, bernWeight p F A = 1 := by
  induction F using Finset.induction_on with
  | empty => simp [bernWeight]
  | @insert x F hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ F.powerset, bernWeight p (insert x F) A =
          (1 - p) * ∑ A ∈ F.powerset, bernWeight p F A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        have hsdiff : insert x F \ A = insert x (F \ A) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl fun h => Or.inr ⟨h, h2⟩,
            fun h => h.elim (fun hy => ⟨Or.inl hy, hy ▸ hxA⟩) fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        have hcard : (insert x F \ A).card = (F \ A).card + 1 := by
          rw [hsdiff, Finset.card_insert_of_notMem (by simp [hx])]
        simp only [bernWeight, hcard, pow_succ]; ring
      have h2 : ∑ A ∈ F.powerset.image (insert x), bernWeight p (insert x F) A =
          p * ∑ A ∈ F.powerset, bernWeight p F A := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hsdiff : insert x F \ insert x A = F \ A := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyF, hny⟩
              · exact (hny (Or.inl rfl)).elim
              · exact ⟨hyF, fun hyA => hny (Or.inr hyA)⟩
            · rintro ⟨hyF, hyA⟩
              exact ⟨Or.inr hyF, fun h => h.elim (fun heq => hx (heq ▸ hyF)) hyA⟩
          simp only [bernWeight, Finset.card_insert_of_notMem hxA, hsdiff, pow_succ]; ring
        · intro A hA B hB hAB
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun S => S.erase x) hAB
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA'
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

private theorem sum_bernWeight_filter_subset {α : Type*} [DecidableEq α] (p : ℝ)
    {F E : Finset α} (hEF : E ⊆ F) :
    ∑ A ∈ F.powerset.filter (fun A => E ⊆ A), bernWeight p F A = p ^ E.card := by
  let F' : Finset α := F \ E
  have hbij : (F.powerset.filter fun A => E ⊆ A) = F'.powerset.image (fun B => E ∪ B) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAF, hEA⟩
      refine ⟨A \ E, fun x hx => ?_, Finset.union_sdiff_of_subset hEA⟩
      have hx' := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hAF hx'.1, hx'.2⟩
    · rintro ⟨B, hBF', rfl⟩
      exact ⟨Finset.union_subset hEF (hBF'.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hbij, Finset.sum_image]
  · have hstep : ∑ B ∈ F'.powerset, bernWeight p F (E ∪ B) =
        p ^ E.card * ∑ B ∈ F'.powerset, bernWeight p F' B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hdisj : Disjoint E B :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB) Finset.disjoint_sdiff
      have hsdiff : F \ (E ∪ B) = F' \ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, F']; tauto
      simp only [bernWeight, Finset.card_union_of_disjoint hdisj, hsdiff, pow_add]; ring
    rw [hstep, sum_bernWeight_powerset, mul_one]
  · intro B₁ hB₁ B₂ hB₂ heq
    have hd1 : Disjoint E B₁ :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB₁) Finset.disjoint_sdiff
    have hd2 : Disjoint E B₂ :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB₂) Finset.disjoint_sdiff
    have h1 := congrArg (fun S => S \ E) heq
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h1

private theorem sum_bernWeight_filter_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F E : Finset α} (hEF : E ⊆ F) :
    ∑ A ∈ F.powerset.filter (fun A => Disjoint E A), bernWeight p F A = (1 - p) ^ E.card := by
  let F' : Finset α := F \ E
  have hbij : (F.powerset.filter fun A => Disjoint E A) = F'.powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.disjoint_left, F', Finset.subset_iff,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hAF, hdisj⟩ x hx; exact ⟨hAF hx, fun hxE => hdisj hxE hx⟩
    · intro h; exact ⟨fun x hx => (h hx).1, fun x hxE hxA => (h hxA).2 hxE⟩
  rw [hbij]
  have hstep : ∑ A ∈ F'.powerset, bernWeight p F A =
      (1 - p) ^ E.card * ∑ A ∈ F'.powerset, bernWeight p F' A := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAF' : A ⊆ F' := Finset.mem_powerset.mp hA
    have hsdiff : F \ A = E ∪ (F' \ A) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union, F']
      constructor
      · rintro ⟨hxF, hxA⟩
        by_cases hxE : x ∈ E
        · exact Or.inl hxE
        · exact Or.inr ⟨⟨hxF, hxE⟩, hxA⟩
      · rintro (hxE | ⟨⟨hxF, _⟩, hxA⟩)
        · exact ⟨hEF hxE, fun hxA => (Finset.mem_sdiff.mp (hAF' hxA)).2 hxE⟩
        · exact ⟨hxF, hxA⟩
    have hdisj : Disjoint E (F' \ A) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
    simp only [bernWeight, hsdiff, Finset.card_union_of_disjoint hdisj, pow_add]; ring
  rw [hstep, sum_bernWeight_powerset, mul_one]

/-- for every `m : ℕ`, there exists a finite
graph `G : SimpleGraph (Fin n)` with `(m : ℕ∞) < G.egirth` and `¬G.Colorable 3`. -/
theorem exists_highGirth_not_threeColorable (m : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (m : ℕ∞) < G.egirth ∧ ¬G.Colorable 3 := by
  classical
  let m' : ℕ := max m 3
  let B : ℕ := 6 * (m' + 4)
  let n : ℕ := B ^ (2 * m' + 1)
  let a : ℕ := n / 6
  have hB_ge : 24 ≤ B := by omega
  have hB_m : 4 * m' < B := by omega
  have hn_eq_6a : n = 6 * a := by
    have h6B : 6 ∣ B := ⟨m' + 4, rfl⟩
    have h6n : 6 ∣ n := dvd_pow h6B (by omega)
    exact (Nat.mul_div_cancel' h6n).symm
  have hn_pos : 0 < n := Nat.pow_pos (by omega : 0 < B)
  have hn_ge : 24 ^ 3 ≤ n := by
    have h1 : 24 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB_ge 3
    have h2 : B ^ 3 ≤ B ^ (2 * m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h1.trans h2
  have ha_ge : 100 ≤ a := by omega
  let p : ℝ := ((B ^ 2 : ℕ) : ℝ) / (n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn_pos)]
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < B) (by omega : 2 ≤ 2 * m' + 1))
  let F : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬e.IsDiag
  let graphOf (A : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
    { Adj := fun x y => s(x, y) ∈ A ∧ x ≠ y
      symm := ⟨fun x y ⟨h, hne⟩ => ⟨Sym2.eq_swap ▸ h, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩ }
  let cycEdges (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin n) : Finset (Sym2 (Fin n)) :=
    Finset.univ.image fun i : Fin ℓ =>
      s(v i, v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)
  let cycTuples (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : Finset (Fin ℓ → Fin n) :=
    Finset.univ.filter fun v => Function.Injective v
  let cycIn (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (A : Finset (Sym2 (Fin n))) : Finset (Fin ℓ → Fin n) :=
    (cycTuples ℓ hℓ).filter fun v => cycEdges ℓ hℓ v ⊆ A
  let cycCount (A : Finset (Sym2 (Fin n))) : ℕ :=
    ∑ ℓ ∈ Finset.Icc 3 m', if hℓ : 3 ≤ ℓ then (cycIn ℓ hℓ A).card else 0
  let pairEdges (I : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    F.filter fun e => ∀ x ∈ e, x ∈ I
  let indepSets (A : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard a).filter fun I => Disjoint (pairEdges I) A
  have hcyc_edge_card : ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin n),
      Function.Injective v → (cycEdges ℓ hℓ v).card = ℓ ∧ cycEdges ℓ hℓ v ⊆ F := by
    intro ℓ hℓ v hv
    constructor
    · dsimp only [cycEdges]
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv h1
      · have heq1 : i.1 = (j.1 + 1) % ℓ := congrArg Fin.val (hv h1)
        have heq2 : (i.1 + 1) % ℓ = j.1 := congrArg Fin.val (hv h2)
        have hi := i.2; have hj := j.2
        have hmod : (i.1 + 2) % ℓ = i.1 := by
          rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod, heq2, ← heq1]
        have h2mod : (i.1 + 2) % ℓ = if i.1 + 2 < ℓ then i.1 + 2 else i.1 + 2 - ℓ := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2mod] at hmod
        split_ifs at hmod <;> omega
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Sym2.mk_isDiag_iff]
      intro heq
      have h1 : i.1 = (i.1 + 1) % ℓ := congrArg Fin.val (hv heq)
      have hi := i.2
      have hmod : (i.1 + 1) % ℓ = if i.1 + 1 < ℓ then i.1 + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : i.1 + 1 = ℓ := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at h1
      split_ifs at h1 <;> omega
  have hE_cyc : ∑ A ∈ F.powerset, bernWeight p F A * (cycCount A : ℝ) < (n : ℝ) / 4 := by
    have hswap : ∑ A ∈ F.powerset, bernWeight p F A * (cycCount A : ℝ) =
        ∑ ℓ ∈ Finset.Icc 3 m', if hℓ : 3 ≤ ℓ then
          ∑ v ∈ cycTuples ℓ hℓ, ∑ A ∈ F.powerset.filter (fun A => cycEdges ℓ hℓ v ⊆ A),
            bernWeight p F A else 0 := by
      simp only [cycCount, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs with hℓ
      · simp only [Finset.card_eq_sum_ones, cycIn, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
      · simp
    rw [hswap]
    have hterm : ∀ ℓ ∈ Finset.Icc 3 m',
        (if hℓ : 3 ≤ ℓ then
          ∑ v ∈ cycTuples ℓ hℓ, ∑ A ∈ F.powerset.filter (fun A => cycEdges ℓ hℓ v ⊆ A),
            bernWeight p F A else 0) ≤ ((B ^ 2 : ℕ) : ℝ) ^ ℓ := by
      intro ℓ hℓmem
      have hℓ : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
      simp only [hℓ, ↓reduceDIte]
      have heach : ∀ v ∈ cycTuples ℓ hℓ,
          ∑ A ∈ F.powerset.filter (fun A => cycEdges ℓ hℓ v ⊆ A), bernWeight p F A = p ^ ℓ := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        have ⟨hcard, hsub⟩ := hcyc_edge_card ℓ hℓ v hv'
        rw [sum_bernWeight_filter_subset p hsub, hcard]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (cycTuples ℓ hℓ).card ≤ n ^ ℓ := by
        calc (cycTuples ℓ hℓ).card ≤ (Finset.univ : Finset (Fin ℓ → Fin n)).card :=
              Finset.card_filter_le _ _
          _ = n ^ ℓ := by simp
      calc ((cycTuples ℓ hℓ).card : ℝ) * p ^ ℓ ≤ ((n ^ ℓ : ℕ) : ℝ) * p ^ ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg hp0 _)
        _ = (n * p) ^ ℓ := by rw [Nat.cast_pow, mul_pow]
        _ = ((B ^ 2 : ℕ) : ℝ) ^ ℓ := by
            congr 1; dsimp only [p]; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne']
    have hsum_le : ∑ ℓ ∈ Finset.Icc 3 m',
        (if hℓ : 3 ≤ ℓ then
          ∑ v ∈ cycTuples ℓ hℓ, ∑ A ∈ F.powerset.filter (fun A => cycEdges ℓ hℓ v ⊆ A),
            bernWeight p F A else 0) ≤
        ∑ _ℓ ∈ Finset.Icc 3 m', ((B ^ 2 : ℕ) : ℝ) ^ m' := by
      refine Finset.sum_le_sum fun ℓ hℓmem => (hterm ℓ hℓmem).trans ?_
      have hℓle : ℓ ≤ m' := (Finset.mem_Icc.mp hℓmem).2
      have hBsq1 : 1 ≤ B ^ 2 := by nlinarith
      exact pow_le_pow_right₀ (by exact_mod_cast hBsq1) hℓle
    refine lt_of_le_of_lt hsum_le ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_Icc : (Finset.Icc 3 m').card ≤ m' := by rw [Nat.card_Icc]; omega
    have h1 : ((Finset.Icc 3 m').card : ℝ) * ((B ^ 2 : ℕ) : ℝ) ^ m' ≤
        (m' : ℝ) * (B : ℝ) ^ (2 * m') := by
      have heq : ((B ^ 2 : ℕ) : ℝ) ^ m' = (B : ℝ) ^ (2 * m') := by
        rw [Nat.cast_pow, ← pow_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Icc) (by positivity)
    have h2 : (m' : ℝ) * (B : ℝ) ^ (2 * m') < (n : ℝ) / 4 := by
      have hnR : (n : ℝ) = (B : ℝ) * (B : ℝ) ^ (2 * m') := by
        dsimp only [n]; rw [Nat.cast_pow, pow_succ']
      rw [hnR]
      have hBpos : (0 : ℝ) < (B : ℝ) ^ (2 * m') := by positivity
      have h4m : (4 : ℝ) * (m' : ℝ) < (B : ℝ) := by exact_mod_cast hB_m
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hpair_card : ∀ I : Finset (Fin n), I.card = a → a * (a - 1) / 2 ≤ (pairEdges I).card := by
    intro I hIa
    have hcard2 : (I.powersetCard 2).card = a.choose 2 := by rw [Finset.card_powersetCard, hIa]
    rw [Nat.choose_two_right] at hcard2
    rw [← hcard2]
    refine Finset.card_le_card_of_injOn (fun S =>
      if h : S.card = 2 then s((Finset.card_eq_two.mp h).choose,
        (Finset.card_eq_two.mp h).choose_spec.choose) else s(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)) ?_ ?_
    · intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      simp only [hS'.2, ↓reduceDIte]
      generalize_proofs hp
      have hxy := hp.choose_spec.choose_spec
      have hsub_S : ({hp.choose, hp.choose_spec.choose} : Finset (Fin n)) ⊆ S := hxy.2.symm.subset
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun z hz => ?_⟩
      · rw [Sym2.mk_isDiag_iff]; exact hxy.1
      · rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hS'.1 (hsub_S (Finset.mem_insert_self _ _))
        · exact hS'.1 (hsub_S (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_powersetCard.mp hS₁).2
      have h2 := (Finset.mem_powersetCard.mp hS₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      have hs1 := (Finset.card_eq_two.mp h1).choose_spec.choose_spec.2
      have hs2 := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hs1.trans ((congrArg₂ (fun u v => ({u, v} : Finset (Fin n))) hx hy).trans hs2.symm)
      · exact hs1.trans ((Finset.pair_comm _ _).trans
          ((congrArg₂ (fun u v => ({u, v} : Finset (Fin n))) hy hx).trans hs2.symm))
  have hE_indep : ∑ A ∈ F.powerset, bernWeight p F A * ((indepSets A).card : ℝ) < 1 / 2 := by
    have hswap : ∑ A ∈ F.powerset, bernWeight p F A * ((indepSets A).card : ℝ) =
        ∑ I ∈ Finset.univ.powersetCard a,
          ∑ A ∈ F.powerset.filter (fun A => Disjoint (pairEdges I) A), bernWeight p F A := by
      simp only [Finset.card_eq_sum_ones, indepSets, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
    rw [hswap]
    have heach : ∀ I ∈ Finset.univ.powersetCard a,
        ∑ A ∈ F.powerset.filter (fun A => Disjoint (pairEdges I) A), bernWeight p F A ≤
        Real.exp (-((n : ℝ) * 2)) := by
      intro I hI
      have hIa : I.card = a := (Finset.mem_powersetCard.mp hI).2
      rw [sum_bernWeight_filter_disjoint p (Finset.filter_subset _ F)]
      have h1p : 1 - p ≤ Real.exp (-p) := by
        have := Real.add_one_le_exp (-p); linarith
      have hpow : (1 - p) ^ (pairEdges I).card ≤ (Real.exp (-p)) ^ (pairEdges I).card :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1p _
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hpc : a * (a - 1) / 2 ≤ (pairEdges I).card := hpair_card I hIa
      have hna : n * n ≤ 80 * (a * (a - 1) / 2) := by
        have ha1 : a = (a - 1) + 1 := by omega
        have h1 : 2 * (a * (a - 1) / 2) + 1 ≥ a * (a - 1) := by omega
        nlinarith [ha_ge, hn_eq_6a, ha1, h1]
      have hpcR : (n : ℝ) * (n : ℝ) ≤ 80 * ((pairEdges I).card : ℝ) := by exact_mod_cast
        (hna.trans (Nat.mul_le_mul_left 80 hpc))
      have hBsq : (160 : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) := by
        have : 160 ≤ B ^ 2 := by nlinarith
        exact_mod_cast this
      have hp_eq : p * (n : ℝ) = ((B ^ 2 : ℕ) : ℝ) := by
        dsimp only [p]; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne']
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    have hsum_le : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∑ A ∈ F.powerset.filter (fun A => Disjoint (pairEdges I) A), bernWeight p F A ≤
        (((Finset.univ : Finset (Fin n)).powersetCard a).card : ℝ) *
          Real.exp (-((n : ℝ) * 2)) := by
      calc _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Real.exp (-((n : ℝ) * 2)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    refine lt_of_le_of_lt hsum_le ?_
    have hcard_le : ((Finset.univ : Finset (Fin n)).powersetCard a).card ≤ 2 ^ n := by
      calc ((Finset.univ : Finset (Fin n)).powersetCard a).card
          ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
            Finset.card_le_card fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
        _ = 2 ^ n := by simp
    have h2_le_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hprod : (((Finset.univ : Finset (Fin n)).powersetCard a).card : ℝ) *
        Real.exp (-((n : ℝ) * 2)) ≤ Real.exp (-(n : ℝ)) := by
      calc (((Finset.univ : Finset (Fin n)).powersetCard a).card : ℝ) * Real.exp (-((n : ℝ) * 2))
          ≤ (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.exp_pos _).le
        _ ≤ Real.exp (n : ℝ) * Real.exp (-((n : ℝ) * 2)) :=
            mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
        _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    refine lt_of_le_of_lt hprod ?_
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (2 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 < n + 1)
    have h2 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
    linarith
  let φ (A : Finset (Sym2 (Fin n))) : ℝ :=
    (2 / (n : ℝ)) * (cycCount A : ℝ) + ((indepSets A).card : ℝ)
  have hE_φ : ∑ A ∈ F.powerset, bernWeight p F A * φ A < 1 := by
    have hsplit : ∑ A ∈ F.powerset, bernWeight p F A * φ A =
        (2 / (n : ℝ)) * (∑ A ∈ F.powerset, bernWeight p F A * (cycCount A : ℝ)) +
        ∑ A ∈ F.powerset, bernWeight p F A * ((indepSets A).card : ℝ) := by
      simp only [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun A _ => by ring
    rw [hsplit]
    have h1 : (2 / (n : ℝ)) * (∑ A ∈ F.powerset, bernWeight p F A * (cycCount A : ℝ)) < 1 / 2 := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have := mul_lt_mul_of_pos_left hE_cyc (show (0 : ℝ) < 2 / (n : ℝ) by positivity)
      calc _ < (2 / (n : ℝ)) * ((n : ℝ) / 4) := this
        _ = 1 / 2 := by field_simp [hnR.ne']; ring
    linarith
  have hex_A : ∃ A ∈ F.powerset, φ A < 1 := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ ∑ A ∈ F.powerset, bernWeight p F A * φ A := by
      rw [← sum_bernWeight_powerset p F]
      refine Finset.sum_le_sum fun A hA => ?_
      have hw := bernWeight_nonneg hp0 hp1 F A
      nlinarith [hall A hA]
    linarith
  obtain ⟨A, _, hφA⟩ := hex_A
  have hind0 : (indepSets A).card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((indepSets A).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have h0 : (0 : ℝ) ≤ (2 / (n : ℝ)) * (cycCount A : ℝ) := by positivity
    dsimp only [φ] at hφA
    linarith
  have hcyc_lt : 2 * cycCount A < n := by
    have h1 : ((indepSets A).card : ℝ) = 0 := by exact_mod_cast hind0
    dsimp only [φ] at hφA
    rw [h1, add_zero] at hφA
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h2 : (2 : ℝ) * (cycCount A : ℝ) < (n : ℝ) := by
      have := mul_lt_mul_of_pos_right hφA hnR
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hnR.ne', one_mul] at this
    exact_mod_cast h2
  let U : Finset (Fin n) :=
    (Finset.Icc 3 m').biUnion fun ℓ =>
      if hℓ : 3 ≤ ℓ then (cycIn ℓ hℓ A).image (fun v => v ⟨0, by omega⟩) else ∅
  have hU_card : U.card ≤ cycCount A := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ℓ _ => ?_)
    split_ifs with hℓ
    · exact Finset.card_image_le
    · simp
  let S : Finset (Fin n) := Finset.univ \ U
  have hS_card : 3 * a < S.card := by
    have h1 : S.card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let G : SimpleGraph (Fin S.card) :=
    ((graphOf A).induce (S : Set (Fin n))).comap eS.symm
  refine ⟨S.card, G, ?_, ?_⟩
  · have hle : ((m' + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
      rw [SimpleGraph.le_egirth]
      intro u w hw
      by_contra hlt
      push Not at hlt
      have hlen_le : w.length ≤ m' := by
        have : w.length < m' + 1 := by exact_mod_cast hlt
        omega
      have h3 : 3 ≤ w.length := hw.three_le_length
      let v : Fin w.length → Fin n := fun i => (eS.symm (w.getVert i.1)).1
      have hv_inj : Function.Injective v := by
        intro i j hij
        have heq_sub : eS.symm (w.getVert i.1) = eS.symm (w.getVert j.1) := Subtype.ext hij
        have heq_w : w.getVert i.1 = w.getVert j.1 := eS.symm.injective heq_sub
        have hnodup : w.support.tail.Nodup := hw.support_nodup
        have hnodup_init : w.support.dropLast.Nodup := by
          have hdl_len : w.support.dropLast.length = w.length := by
            rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
          have hu_last : w.support.tail.get ⟨w.length - 1, by
              rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩ = u := by
            rw [List.get_eq_getElem, List.getElem_tail]
            have hidx : w.length - 1 + 1 = w.support.length - 1 := by
              rw [SimpleGraph.Walk.length_support]; omega
            have hlast := SimpleGraph.Walk.getLast_support w
            rw [List.getLast_eq_getElem] at hlast
            convert hlast using 2
          rw [List.nodup_iff_injective_get]
          intro p q hpq
          by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0
          · exact Fin.ext (by omega)
          · exfalso
            have hp_val : w.support.dropLast.get p = u := by
              rw [List.get_eq_getElem, List.getElem_dropLast]
              simp only [hp0]
              rw [← SimpleGraph.Walk.getVert_eq_support_getElem w (Nat.zero_le _),
                SimpleGraph.Walk.getVert_zero]
            have hq_val : w.support.dropLast.get q =
                w.support.tail.get ⟨q.1 - 1, by
                  rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩ := by
              rw [List.get_eq_getElem, List.getElem_dropLast, List.get_eq_getElem,
                List.getElem_tail]
              congr 1; dsimp only; omega
            have hne := List.nodup_iff_injective_get.mp hnodup
              (a₁ := ⟨q.1 - 1, by
                rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨w.length - 1, by
                rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
              (by rw [← hq_val, ← hpq, hp_val, hu_last])
            have : q.1 - 1 = w.length - 1 := congrArg Fin.val hne
            have := q.2; omega
          · exfalso
            have hq_val : w.support.dropLast.get q = u := by
              rw [List.get_eq_getElem, List.getElem_dropLast]
              simp only [hq0]
              rw [← SimpleGraph.Walk.getVert_eq_support_getElem w (Nat.zero_le _),
                SimpleGraph.Walk.getVert_zero]
            have hp_val : w.support.dropLast.get p =
                w.support.tail.get ⟨p.1 - 1, by
                  rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩ := by
              rw [List.get_eq_getElem, List.getElem_dropLast, List.get_eq_getElem,
                List.getElem_tail]
              congr 1; dsimp only; omega
            have hne := List.nodup_iff_injective_get.mp hnodup
              (a₁ := ⟨p.1 - 1, by
                rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨w.length - 1, by
                rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
              (by rw [← hp_val, hpq, hq_val, hu_last])
            have : p.1 - 1 = w.length - 1 := congrArg Fin.val hne
            have := p.2; omega
          · have hp_val : w.support.dropLast.get p =
                w.support.tail.get ⟨p.1 - 1, by
                  rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩ := by
              rw [List.get_eq_getElem, List.getElem_dropLast, List.get_eq_getElem,
                List.getElem_tail]
              congr 1; dsimp only; omega
            have hq_val : w.support.dropLast.get q =
                w.support.tail.get ⟨q.1 - 1, by
                  rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩ := by
              rw [List.get_eq_getElem, List.getElem_dropLast, List.get_eq_getElem,
                List.getElem_tail]
              congr 1; dsimp only; omega
            have heq' := List.nodup_iff_injective_get.mp hnodup
              (hp_val.symm.trans (hpq.trans hq_val))
            have : p.1 - 1 = q.1 - 1 := congrArg Fin.val heq'
            exact Fin.ext (by omega)
        have hdl_len : w.support.dropLast.length = w.length := by
          rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
        have heq_dl : w.support.dropLast.get ⟨i.1, by omega⟩ =
            w.support.dropLast.get ⟨j.1, by omega⟩ := by
          rw [List.get_eq_getElem, List.getElem_dropLast, List.get_eq_getElem,
            List.getElem_dropLast,
            ← SimpleGraph.Walk.getVert_eq_support_getElem w (Nat.le_of_lt i.2),
            ← SimpleGraph.Walk.getVert_eq_support_getElem w (Nat.le_of_lt j.2)]
          exact heq_w
        exact Fin.ext
          (congrArg (fun x : Fin w.support.dropLast.length => x.val)
            (List.nodup_iff_injective_get.mp hnodup_init heq_dl))
      have hv_in : v ∈ cycIn w.length h3 A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_inj⟩, ?_⟩
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        have hadj_G : G.Adj (w.getVert i.1) (w.getVert ((i.1 + 1) % w.length)) := by
          by_cases hlast : i.1 + 1 < w.length
          · rw [Nat.mod_eq_of_lt hlast]
            exact w.adj_getVert_succ i.2
          · have heq1 : i.1 + 1 = w.length := by omega
            rw [heq1, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
            have hadj := w.adj_getVert_succ i.2
            rwa [heq1, SimpleGraph.Walk.getVert_length] at hadj
        exact hadj_G.1
      have hv0_U : v ⟨0, by omega⟩ ∈ U := by
        rw [Finset.mem_biUnion]
        refine ⟨w.length, Finset.mem_Icc.mpr ⟨h3, hlen_le⟩, ?_⟩
        simp only [h3, ↓reduceDIte]
        exact Finset.mem_image.mpr ⟨v, hv_in, rfl⟩
      have hv0_S : v ⟨0, by omega⟩ ∈ S := (eS.symm (w.getVert 0)).2
      exact (Finset.mem_sdiff.mp hv0_S).2 hv0_U
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : m < m' + 1)) hle
  · rintro ⟨c⟩
    let cls (col : Fin 3) : Finset (Fin n) :=
      S.filter fun x => ∃ hx : x ∈ S, c (eS ⟨x, hx⟩) = col
    have hsum : ∑ col : Fin 3, (cls col).card = S.card := by
      have hbi : (Finset.univ : Finset (Fin 3)).biUnion cls = S := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
        exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨c (eS ⟨x, hx⟩), hx, hx, rfl⟩⟩
      rw [← hbi, Finset.card_biUnion]
      intro col₁ _ col₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hx₂
        exact hne (h1.symm.trans h2)
    have hex_col : ∃ col : Fin 3, a ≤ (cls col).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ col : Fin 3, (cls col).card ≤ ∑ _col : Fin 3, a :=
        Finset.sum_le_sum fun col _ => (hall col).le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨col, hcol⟩ := hex_col
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcol
    have hI_mem : I ∈ indepSets A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro e heI heA
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_ne : x ≠ y := by
          have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp heI).1).2
          rwa [Sym2.mk_isDiag_iff] at hnd
        have hxI : x ∈ I := (Finset.mem_filter.mp heI).2 x (Sym2.mem_mk_left x y)
        have hyI : y ∈ I := (Finset.mem_filter.mp heI).2 y (Sym2.mem_mk_right x y)
        obtain ⟨hxS, _, hcx⟩ := Finset.mem_filter.mp (hIsub hxI)
        obtain ⟨hyS, _, hcy⟩ := Finset.mem_filter.mp (hIsub hyI)
        have hadjG : G.Adj (eS ⟨x, hxS⟩) (eS ⟨y, hyS⟩) := by
          change (graphOf A).Adj (eS.symm (eS ⟨x, hxS⟩)).1 (eS.symm (eS ⟨y, hyS⟩)).1
          rw [eS.symm_apply_apply, eS.symm_apply_apply]
          exact ⟨heA, hxy_ne⟩
        exact c.valid hadjG (hcx.trans hcy.symm)
    have hpos : 0 < (indepSets A).card := Finset.card_pos.mpr ⟨I, hI_mem⟩
    omega

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
