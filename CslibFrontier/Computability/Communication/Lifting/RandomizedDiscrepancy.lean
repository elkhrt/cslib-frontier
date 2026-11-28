module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.RandomizedDiscrepancySafe
import CslibFrontier.Computability.Communication.Protocol.Alternating
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Query-to-Communication Lifting for Symmetric Low-Discrepancy Gadgets

This module proves an unconditional randomized query-to-communication lifting theorem for any
symmetric Boolean gadget `g : Fin m → Fin m → Bool` of small uniform discrepancy and bounded
preimage size, simulating public-coin communication protocols by randomized decision trees via
alternating density-partition rounds.

## Main results

* `randomized_discrepancy_lifting`: for any symmetric low-discrepancy gadget `g` satisfying
  `DiscSimParams` and a uniform preimage upper bound, and any nonempty output type `O`,
  `R_{1/3}(f) · (log₂(m / τ_hi) - 1) ≤ 5000 · c` whenever `R^{cc}_{1/3}(f ∘ g^n) ≤ c`.
-/

public section
namespace CslibFrontier.Computability.Communication.Lifting

open CslibFrontier.Computability.QueryComplexity

open Cslib Cslib.BitString Cslib.Communication Cslib.Communication.Lifting
open Convexity Finset Probability
open scoped BigOperators NNReal ENNReal

section AlternatingLifting

variable {n m : ℕ} {O : Type*}

/-- Helper: summing `badDiscPairs` over disjoint Alice pieces is bounded by the whole set. -/
private theorem sum_badDiscPairs_alice_le {g : Fin m → Fin m → Bool}
    {p : Protocol (Fin n → Fin m) (Fin n → Fin m) O} {f : (Fin n → Bool) → O}
    {Y : Finset (Fin n → Fin m)} {z : Fin n → Bool} :
    ∀ {L : List (Piece n m)} {Xb : Finset (Fin n → Fin m)},
      (∀ pc ∈ L, pc.P ⊆ Xb) → L.Pairwise (fun a b => Disjoint a.P b.P) →
      (L.map fun pc => (badDiscPairs g p f pc.P Y z : ℝ)).sum ≤ (badDiscPairs g p f Xb Y z : ℝ)
  | [], _, _, _ => by simp
  | pc :: L', Xb, hsub, hdisj => by
    classical
    rw [List.pairwise_cons] at hdisj
    have hdisj_pc : Disjoint
        ((pc.P ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z)
        (((Xb \ pc.P) ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧
          p.run xy.1 xy.2 ≠ f z) := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
        (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have hL'_sub : ∀ pc' ∈ L', pc'.P ⊆ Xb \ pc.P := fun pc' hpc' x hx =>
      Finset.mem_sdiff.mpr ⟨hsub pc' (List.mem_cons_of_mem _ hpc') hx,
        Finset.disjoint_right.mp (hdisj.1 pc' hpc') hx⟩
    have hih := sum_badDiscPairs_alice_le (g := g) (p := p) (f := f) (Y := Y) (z := z)
      hL'_sub hdisj.2
    have hunion :
        ((pc.P ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) ∪
        (((Xb \ pc.P) ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) ⊆
        ((Xb ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) := by
      intro xy hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_product] at h1 ⊢
        exact ⟨⟨hsub pc List.mem_cons_self h1.1.1, h1.1.2⟩, h1.2⟩
      · rw [Finset.mem_filter, Finset.mem_product] at h2 ⊢
        exact ⟨⟨(Finset.mem_sdiff.mp h2.1.1).1, h2.1.2⟩, h2.2⟩
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj_pc] at hcard
    have hcardR : (badDiscPairs g p f pc.P Y z : ℝ) + (badDiscPairs g p f (Xb \ pc.P) Y z : ℝ) ≤
        (badDiscPairs g p f Xb Y z : ℝ) := by
      unfold badDiscPairs
      exact_mod_cast hcard
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Helper: summing `badDiscPairs` over disjoint Bob pieces is bounded by the whole set. -/
private theorem sum_badDiscPairs_bob_le {g : Fin m → Fin m → Bool}
    {p : Protocol (Fin n → Fin m) (Fin n → Fin m) O} {f : (Fin n → Bool) → O}
    {X : Finset (Fin n → Fin m)} {z : Fin n → Bool} :
    ∀ {L : List (Piece n m)} {Yb : Finset (Fin n → Fin m)},
      (∀ pc ∈ L, pc.P ⊆ Yb) → L.Pairwise (fun a b => Disjoint a.P b.P) →
      (L.map fun pc => (badDiscPairs g p f X pc.P z : ℝ)).sum ≤ (badDiscPairs g p f X Yb z : ℝ)
  | [], _, _, _ => by simp
  | pc :: L', Yb, hsub, hdisj => by
    classical
    rw [List.pairwise_cons] at hdisj
    have hdisj_pc : Disjoint
        ((X ×ˢ pc.P).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z)
        ((X ×ˢ (Yb \ pc.P)).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧
          p.run xy.1 xy.2 ≠ f z) := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).2
        (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    have hL'_sub : ∀ pc' ∈ L', pc'.P ⊆ Yb \ pc.P := fun pc' hpc' y hy =>
      Finset.mem_sdiff.mpr ⟨hsub pc' (List.mem_cons_of_mem _ hpc') hy,
        Finset.disjoint_right.mp (hdisj.1 pc' hpc') hy⟩
    have hih := sum_badDiscPairs_bob_le (g := g) (p := p) (f := f) (X := X) (z := z)
      hL'_sub hdisj.2
    have hunion :
        ((X ×ˢ pc.P).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) ∪
        ((X ×ˢ (Yb \ pc.P)).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) ⊆
        ((X ×ˢ Yb).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z) := by
      intro xy hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_product] at h1 ⊢
        exact ⟨⟨h1.1.1, hsub pc List.mem_cons_self h1.1.2⟩, h1.2⟩
      · rw [Finset.mem_filter, Finset.mem_product] at h2 ⊢
        exact ⟨⟨h2.1.1, (Finset.mem_sdiff.mp h2.1.2).1⟩, h2.2⟩
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj_pc] at hcard
    have hcardR : (badDiscPairs g p f X pc.P z : ℝ) + (badDiscPairs g p f X (Yb \ pc.P) z : ℝ) ≤
        (badDiscPairs g p f X Yb z : ℝ) := by
      unfold badDiscPairs
      exact_mod_cast hcard
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Helper: scaling a mapped list sum by a constant `c`. -/
private theorem mul_sum_map {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map fun a => c * f a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [mul_add, ih]

/-- Helper: pointwise bound on a mapped list sum. -/
private theorem sum_map_le_sum_map {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Induction 1 (Wrong output mass bound for alternating low-discrepancy simulation)**:
`((1 - δ) * (1 - η))^(p.depth + 1) * (#X * #Y * 2^#Fᶜ * errorProb) ≤ 2^n * badDiscPairs`. -/
private theorem simDiscProtocol_errorProb_bound [NeZero m] [Inhabited O]
    {g : Fin m → Fin m → Bool} (hg : ∀ a c, g a c = g c a)
    {τ_hi σ η δ u q : ℝ} {r : ℕ} (hP : DiscSimParams n g τ_hi σ η δ u q r)
    (f : (Fin n → Bool) → O) :
    ∀ (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O) (turn : Bool)
      (F FA FB : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool),
      Protocol.Alternates turn p → DiscInv g τ_hi σ turn F FA FB X Y z →
      ((1 - δ) * (1 - η)) ^ (p.depth + 1) *
        ((#X : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
          (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p turn F X Y).errorProb f z) ≤
        (2 : ℝ) ^ n * (badDiscPairs g p f X Y z : ℝ)
  | .output o, turn, F, FA, FB, X, Y, z, _, hI => by
    classical
    have hγ0 : 0 ≤ (1 - δ) * (1 - η) := by nlinarith [hP.hδ1, hP.hη1]
    by_cases ho : o = f z
    · have herr0 : (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.output o) turn F X Y).errorProb f z =
          0 := by
        rw [simDiscProtocol_output, RandomizedDecisionTree.errorProb_eq_sum]
        simp [StdSimplex.weights_single, Finsupp.sum_single_index, ho]
      rw [herr0]; simp only [mul_zero]; positivity
    · have herr1 : (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.output o) turn F X Y).errorProb f z =
          1 := by
        rw [simDiscProtocol_output, RandomizedDecisionTree.errorProb_eq_sum]
        simp [StdSimplex.weights_single, Finsupp.sum_single_index, ho]
      rw [herr1, mul_one, Protocol.depth_output, zero_add, pow_one]
      have h2n : (2 : ℝ) ^ #F * (2 : ℝ) ^ #Fᶜ = (2 : ℝ) ^ n := by
        rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin]
      cases turn with
      | true =>
        let Xg := X.filter (IsSafeBalanced g σ η F Y)
        have hgood : (1 - δ) * (#X : ℝ) ≤ #Xg :=
          card_not_isSafeBalanced_le g hI.X_dense hI.Y_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
            hI.X_nonempty hI.Y_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
            hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
        have hbad_ge : ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ) ≤
            (badDiscPairs g (.output o) f X Y z : ℝ) := by
          have hsub : (Xg.sigma fun x => gadgetFiber g Y F x z).image (fun p => (p.1, p.2)) ⊆
              (X ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧
                (Protocol.output o).run xy.1 xy.2 ≠ f z := by
            intro xy hxy
            obtain ⟨⟨x, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hxy
            rw [Finset.mem_sigma] at hmem
            have hxX : x ∈ X := (Finset.mem_filter.mp hmem.1).1
            have hyY : y ∈ Y := gadgetFiber_subset _ _ _ _ _ hmem.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_, by simpa using ho⟩
            funext i
            by_cases hi : i ∈ F
            · exact (mem_gadgetFiber.mp hmem.2).2 i hi
            · exact hI.agree x hxX y hyY i hi
          have hinj : Set.InjOn (fun p : Σ _ : Fin n → Fin m, Fin n → Fin m => (p.1, p.2))
              ↑(Xg.sigma fun x => gadgetFiber g Y F x z) := by
            intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            cases a; cases b; simp_all
          have hcard : ∑ x ∈ Xg, #(gadgetFiber g Y F x z) ≤
              badDiscPairs g (.output o) f X Y z := by
            unfold badDiscPairs
            calc ∑ x ∈ Xg, #(gadgetFiber g Y F x z)
                = (Xg.sigma fun x => gadgetFiber g Y F x z).card := (Finset.card_sigma _ _).symm
              _ = ((Xg.sigma fun x => gadgetFiber g Y F x z).image
                    fun p => (p.1, p.2)).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ _ := Finset.card_le_card hsub
          exact_mod_cast hcard
        have hsum_lb : (1 - δ) * (1 - η) * ((#X : ℝ) * #Y) ≤
            (2 : ℝ) ^ #F * ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ) := by
          have h1ηY : 0 ≤ (1 - η) * (#Y : ℝ) :=
            mul_nonneg (by linarith [hP.hη1]) (Nat.cast_nonneg _)
          calc (1 - δ) * (1 - η) * ((#X : ℝ) * #Y)
              = ((1 - δ) * #X) * ((1 - η) * #Y) := by ring
            _ ≤ (#Xg : ℝ) * ((1 - η) * #Y) := mul_le_mul_of_nonneg_right hgood h1ηY
            _ = ∑ _x ∈ Xg, ((1 - η) * #Y) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ Xg, ((2 : ℝ) ^ #F * (#(gadgetFiber g Y F x z) : ℝ)) :=
                Finset.sum_le_sum fun x hx =>
                  ((Finset.mem_filter.mp hx).2.card_fiber_bounds hI.Y_nonempty subset_rfl z).1
            _ = (2 : ℝ) ^ #F * ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ) :=
                (Finset.mul_sum _ _ _).symm
        calc (1 - δ) * (1 - η) * ((#X : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ)
            = ((1 - δ) * (1 - η) * ((#X : ℝ) * #Y)) * (2 : ℝ) ^ #Fᶜ := by ring
          _ ≤ ((2 : ℝ) ^ #F * ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ)) * (2 : ℝ) ^ #Fᶜ :=
              mul_le_mul_of_nonneg_right hsum_lb (by positivity)
          _ = ((2 : ℝ) ^ #F * (2 : ℝ) ^ #Fᶜ) * ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ) := by ring
          _ = (2 : ℝ) ^ n * ∑ x ∈ Xg, (#(gadgetFiber g Y F x z) : ℝ) := by rw [h2n]
          _ ≤ (2 : ℝ) ^ n * (badDiscPairs g (.output o) f X Y z : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_ge (by positivity)
      | false =>
        let Yg := Y.filter (IsSafeBalanced g σ η F X)
        have hgood : (1 - δ) * (#Y : ℝ) ≤ #Yg :=
          card_not_isSafeBalanced_le g hI.Y_dense hI.X_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
            hI.Y_nonempty hI.X_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
            hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
        have hbad_ge : ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ) ≤
            (badDiscPairs g (.output o) f X Y z : ℝ) := by
          have hsub : (Yg.sigma fun y => gadgetFiber g X F y z).image (fun p => (p.2, p.1)) ⊆
              (X ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧
                (Protocol.output o).run xy.1 xy.2 ≠ f z := by
            intro xy hxy
            obtain ⟨⟨y, x⟩, hmem, rfl⟩ := Finset.mem_image.mp hxy
            rw [Finset.mem_sigma] at hmem
            have hyY : y ∈ Y := (Finset.mem_filter.mp hmem.1).1
            have hxX : x ∈ X := gadgetFiber_subset _ _ _ _ _ hmem.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_, by simpa using ho⟩
            funext i
            by_cases hi : i ∈ F
            · rw [gadgetVec_apply, hg]; exact (mem_gadgetFiber.mp hmem.2).2 i hi
            · exact hI.agree x hxX y hyY i hi
          have hinj : Set.InjOn (fun p : Σ _ : Fin n → Fin m, Fin n → Fin m => (p.2, p.1))
              ↑(Yg.sigma fun y => gadgetFiber g X F y z) := by
            intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            cases a; cases b; simp_all
          have hcard : ∑ y ∈ Yg, #(gadgetFiber g X F y z) ≤
              badDiscPairs g (.output o) f X Y z := by
            unfold badDiscPairs
            calc ∑ y ∈ Yg, #(gadgetFiber g X F y z)
                = (Yg.sigma fun y => gadgetFiber g X F y z).card := (Finset.card_sigma _ _).symm
              _ = ((Yg.sigma fun y => gadgetFiber g X F y z).image
                    fun p => (p.2, p.1)).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ _ := Finset.card_le_card hsub
          exact_mod_cast hcard
        have hsum_lb : (1 - δ) * (1 - η) * ((#X : ℝ) * #Y) ≤
            (2 : ℝ) ^ #F * ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ) := by
          have h1ηX : 0 ≤ (1 - η) * (#X : ℝ) :=
            mul_nonneg (by linarith [hP.hη1]) (Nat.cast_nonneg _)
          calc (1 - δ) * (1 - η) * ((#X : ℝ) * #Y)
              = ((1 - δ) * #Y) * ((1 - η) * #X) := by ring
            _ ≤ (#Yg : ℝ) * ((1 - η) * #X) := mul_le_mul_of_nonneg_right hgood h1ηX
            _ = ∑ _y ∈ Yg, ((1 - η) * #X) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ Yg, ((2 : ℝ) ^ #F * (#(gadgetFiber g X F y z) : ℝ)) :=
                Finset.sum_le_sum fun y hy =>
                  ((Finset.mem_filter.mp hy).2.card_fiber_bounds hI.X_nonempty subset_rfl z).1
            _ = (2 : ℝ) ^ #F * ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ) :=
                (Finset.mul_sum _ _ _).symm
        calc (1 - δ) * (1 - η) * ((#X : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ)
            = ((1 - δ) * (1 - η) * ((#X : ℝ) * #Y)) * (2 : ℝ) ^ #Fᶜ := by ring
          _ ≤ ((2 : ℝ) ^ #F * ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ)) * (2 : ℝ) ^ #Fᶜ :=
              mul_le_mul_of_nonneg_right hsum_lb (by positivity)
          _ = ((2 : ℝ) ^ #F * (2 : ℝ) ^ #Fᶜ) * ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ) := by ring
          _ = (2 : ℝ) ^ n * ∑ y ∈ Yg, (#(gadgetFiber g X F y z) : ℝ) := by rw [h2n]
          _ ≤ (2 : ℝ) ^ n * (badDiscPairs g (.output o) f X Y z : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_ge (by positivity)
  | .alice send p₀ p₁, true, F, FA, FB, X, Y, z, halt, hI => by
    classical
    obtain ⟨_, halt0, halt1⟩ := halt
    have hγ0 : 0 ≤ (1 - δ) * (1 - η) := by nlinarith [hP.hδ1, hP.hη1]
    have hγ1 : (1 - δ) * (1 - η) ≤ 1 := by nlinarith [hP.hδ0, hP.hη0, hP.hδ1, hP.hη1]
    let Xg := X.filter (IsSafeBalanced g σ η F Y)
    have hgood : (1 - δ) * (#X : ℝ) ≤ #Xg :=
      card_not_isSafeBalanced_le g hI.X_dense hI.Y_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
        hI.X_nonempty hI.Y_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
        hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
    have hXpos : (0 : ℝ) < #X := by exact_mod_cast hI.X_nonempty.card_pos
    have hXg_pos : (0 : ℝ) < #Xg := by nlinarith [hP.hδ1]
    have hXg_ne : Xg.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXg_pos)
    let X₀ := Xg.filter fun x => send x = false
    let X₁ := Xg.filter fun x => send x = true
    have hbranch : ∀ (Xb : Finset (Fin n → Fin m))
        (pb : Protocol (Fin n → Fin m) (Fin n → Fin m) O),
        Xb ⊆ Xg → Protocol.Alternates false pb →
        pb.depth + 1 ≤ (Protocol.alice send p₀ p₁).depth →
        (∀ F' FA' FB' X' Y' z', Protocol.Alternates false pb →
          DiscInv g τ_hi σ false F' FA' FB' X' Y' z' →
          ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
            ((#X' : ℝ) * #Y' * (2 : ℝ) ^ #F'ᶜ *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false F' X' Y').errorProb f z') ≤
            (2 : ℝ) ^ n * (badDiscPairs g pb f X' Y' z' : ℝ)) →
        ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
          ((#Xb : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
            (simDiscBranch τ_hi hP.hτ_hi0 F Xb fun q β =>
              simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
                (gadgetFiber g Y q.I q.α β)).errorProb f z) ≤
          (2 : ℝ) ^ n * (badDiscPairs g pb f Xb Y z : ℝ) := by
      intro Xb pb hXbsub hpb_alt hpb hih_pb
      by_cases hXb : Xb.Nonempty
      · let hpart := exists_fullPartition hP.hτ_hi0 F Xb
        let L := hpart.choose
        have hL : FullPartition τ_hi F Xb L := hpart.choose_spec
        have herr_eq := simDiscBranch_errorProb τ_hi hP.hτ_hi0 F Xb hXb
          (fun q β => simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
            (gadgetFiber g Y q.I q.α β)) f z (fun pc => by
              rw [gadgetFiber_congr_beta g Y pc.I pc.α (β₂ := z) (fun i hi => by simp [hi])])
        have hpiece_le : ∀ pc ∈ L,
            ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
              ((#pc.P : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
                (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                  (gadgetFiber g Y pc.I pc.α z)).errorProb f z) ≤
            (2 : ℝ) ^ n * (badDiscPairs g pb f pc.P Y z : ℝ) := by
          intro pc hpc
          obtain ⟨hI', hY'lb⟩ := hI.alice_child hXbsub hL hpc
          have hIsub := hL.I_subset pc hpc
          have hcompl : #(F \ pc.I)ᶜ = #Fᶜ + #pc.I := by
            have h1 : #(F \ pc.I) = #F - #pc.I := Finset.card_sdiff_of_subset hIsub
            have h2 : #pc.I ≤ #F := Finset.card_le_card hIsub
            have h3 : #F ≤ n := (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
            simp only [Finset.card_compl, Fintype.card_fin]; omega
          have hY'pow : (1 - η) * ((#Y : ℝ) * (2 : ℝ) ^ #Fᶜ) ≤
              (#(gadgetFiber g Y pc.I pc.α z) : ℝ) * (2 : ℝ) ^ #(F \ pc.I)ᶜ := by
            rw [hcompl, pow_add]
            calc (1 - η) * ((#Y : ℝ) * (2 : ℝ) ^ #Fᶜ)
                = ((1 - η) * #Y) * (2 : ℝ) ^ #Fᶜ := by ring
              _ ≤ ((2 : ℝ) ^ #pc.I * #(gadgetFiber g Y pc.I pc.α z)) * (2 : ℝ) ^ #Fᶜ :=
                  mul_le_mul_of_nonneg_right hY'lb (by positivity)
              _ = _ := by ring
          have hγ_le : ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth ≤
              ((1 - δ) * (1 - η)) ^ (pb.depth + 1) :=
            pow_le_pow_of_le_one hγ0 hγ1 hpb
          have ih := hih_pb (F \ pc.I) (FA ∪ pc.I) FB pc.P (gadgetFiber g Y pc.I pc.α z) z
            hpb_alt hI'
          have hbad_mono : badDiscPairs g pb f pc.P (gadgetFiber g Y pc.I pc.α z) z ≤
              badDiscPairs g pb f pc.P Y z := by
            unfold badDiscPairs
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product subset_rfl (gadgetFiber_subset _ _ _ _ _)))
          have herr_nn : 0 ≤ (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
              (gadgetFiber g Y pc.I pc.α z)).errorProb f z :=
            RandomizedDecisionTree.errorProb_nonneg
          have h1η : 0 ≤ 1 - η := by linarith [hP.hη1]
          calc ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
                ((#pc.P : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                    (gadgetFiber g Y pc.I pc.α z)).errorProb f z)
              = ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth *
                ((#pc.P : ℝ) * ((1 - η) * ((#Y : ℝ) * (2 : ℝ) ^ #Fᶜ)) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                    (gadgetFiber g Y pc.I pc.α z)).errorProb f z) := by ring
            _ ≤ ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
                ((#pc.P : ℝ) * (#(gadgetFiber g Y pc.I pc.α z) * (2 : ℝ) ^ #(F \ pc.I)ᶜ) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                    (gadgetFiber g Y pc.I pc.α z)).errorProb f z) := by
                refine mul_le_mul hγ_le ?_ (by positivity) (pow_nonneg hγ0 _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hY'pow (Nat.cast_nonneg _)) herr_nn
            _ = ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
                ((#pc.P : ℝ) * #(gadgetFiber g Y pc.I pc.α z) * (2 : ℝ) ^ #(F \ pc.I)ᶜ *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                    (gadgetFiber g Y pc.I pc.α z)).errorProb f z) := by ring
            _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f pc.P (gadgetFiber g Y pc.I pc.α z) z : ℝ) := ih
            _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f pc.P Y z : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbad_mono) (by positivity)
        have hbad_sum := sum_badDiscPairs_alice_le (g := g) (p := pb) (f := f) (Y := Y) (z := z)
          hL.subset hL.pairwise
        calc ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
              ((#Xb : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
                (simDiscBranch τ_hi hP.hτ_hi0 F Xb fun q β =>
                  simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
                    (gadgetFiber g Y q.I q.α β)).errorProb f z)
            = (((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
                #Y * (2 : ℝ) ^ #Fᶜ) *
              ((#Xb : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F Xb fun q β =>
                simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
                  (gadgetFiber g Y q.I q.α β)).errorProb f z) := by ring
          _ = (L.map fun pc =>
                (((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
                  #Y * (2 : ℝ) ^ #Fᶜ) *
                ((#pc.P : ℝ) * (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
                  (gadgetFiber g Y pc.I pc.α z)).errorProb f z)).sum := by
              rw [herr_eq, mul_sum_map]
          _ ≤ (L.map fun pc => (2 : ℝ) ^ n * (badDiscPairs g pb f pc.P Y z : ℝ)).sum :=
              sum_map_le_sum_map fun pc hpc => by
                have h := hpiece_le pc hpc; linarith
          _ = (2 : ℝ) ^ n * (L.map fun pc => (badDiscPairs g pb f pc.P Y z : ℝ)).sum :=
              (mul_sum_map _ _ _).symm
          _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f Xb Y z : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_sum (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hXb]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]; positivity
    have hmix : (#Xg : ℝ) *
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb f z =
        (#X₀ : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F X₀ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ false (F \ q.I) q.P
            (gadgetFiber g Y q.I q.α β)).errorProb f z +
        (#X₁ : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F X₁ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ false (F \ q.I) q.P
            (gadgetFiber g Y q.I q.α β)).errorProb f z := by
      have hXg_ne' : (X.filter (IsSafeBalanced g σ η F Y)).Nonempty := hXg_ne
      exact simDiscProtocol_errorProb_alice g τ_hi σ η hP.hτ_hi0 send p₀ p₁ F X Y hXg_ne' f z
    have h0 := hbranch X₀ p₀ (Finset.filter_subset _ _) halt0 (by simp [Protocol.depth_alice])
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_errorProb_bound hg hP f p₀ false F' FA' FB' X' Y' z' ha hi)
    have h1 := hbranch X₁ p₁ (Finset.filter_subset _ _) halt1 (by simp [Protocol.depth_alice])
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_errorProb_bound hg hP f p₁ false F' FA' FB' X' Y' z' ha hi)
    have hbad_le : (badDiscPairs g p₀ f X₀ Y z : ℝ) + (badDiscPairs g p₁ f X₁ Y z : ℝ) ≤
        (badDiscPairs g (.alice send p₀ p₁) f X Y z : ℝ) := by
      have hnat : badDiscPairs g p₀ f X₀ Y z + badDiscPairs g p₁ f X₁ Y z ≤
          badDiscPairs g (.alice send p₀ p₁) f X Y z := by
        unfold badDiscPairs
        have hdisj : Disjoint
            ((X₀ ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p₀.run xy.1 xy.2 ≠ f z)
            ((X₁ ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p₁.run xy.1 xy.2 ≠ f z) := by
          rw [Finset.disjoint_left]
          intro xy h1 h2
          have hf := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
          have ht := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
          simp_all
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card fun xy hxy => ?_
        rcases Finset.mem_union.mp hxy with h1 | h2
        · rw [Finset.mem_filter, Finset.mem_product] at h1 ⊢
          have hx0 := Finset.mem_filter.mp h1.1.1
          refine ⟨⟨(Finset.mem_filter.mp hx0.1).1, h1.1.2⟩, h1.2.1, ?_⟩
          simpa [Protocol.run, hx0.2] using h1.2.2
        · rw [Finset.mem_filter, Finset.mem_product] at h2 ⊢
          have hx1 := Finset.mem_filter.mp h2.1.1
          refine ⟨⟨(Finset.mem_filter.mp hx1.1).1, h2.1.2⟩, h2.2.1, ?_⟩
          simpa [Protocol.run, hx1.2] using h2.2.2
      exact_mod_cast hnat
    have herr_nn : 0 ≤
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb f z :=
      RandomizedDecisionTree.errorProb_nonneg
    calc ((1 - δ) * (1 - η)) ^ ((Protocol.alice send p₀ p₁).depth + 1) *
          ((#X : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb f z)
        = ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
          (((1 - δ) * #X) * #Y * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb f z)
              := by
          rw [pow_succ]; ring
      _ ≤ ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
          ((#Xg : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb f z)
              := by
          have h1η : 0 ≤ 1 - η := by linarith [hP.hη1]
          gcongr
      _ ≤ (2 : ℝ) ^ n * ((badDiscPairs g p₀ f X₀ Y z : ℝ) + (badDiscPairs g p₁ f X₁ Y z : ℝ)) := by
          have hrew : ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
              ((#Xg : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
                (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁)
                  true F X Y).errorProb f z) =
              ((1 - δ) * (1 - η)) ^ (Protocol.alice send p₀ p₁).depth * (1 - η) *
                #Y * (2 : ℝ) ^ #Fᶜ * ((#Xg : ℝ) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).errorProb
                    f z) := by ring
          rw [hrew, hmix]; linarith [h0, h1]
      _ ≤ (2 : ℝ) ^ n * (badDiscPairs g (.alice send p₀ p₁) f X Y z : ℝ) :=
          mul_le_mul_of_nonneg_left hbad_le (by positivity)
  | .bob send p₀ p₁, false, F, FA, FB, X, Y, z, halt, hI => by
    classical
    obtain ⟨_, halt0, halt1⟩ := halt
    have hγ0 : 0 ≤ (1 - δ) * (1 - η) := by nlinarith [hP.hδ1, hP.hη1]
    have hγ1 : (1 - δ) * (1 - η) ≤ 1 := by nlinarith [hP.hδ0, hP.hη0, hP.hδ1, hP.hη1]
    let Yg := Y.filter (IsSafeBalanced g σ η F X)
    have hgood : (1 - δ) * (#Y : ℝ) ≤ #Yg :=
      card_not_isSafeBalanced_le g hI.Y_dense hI.X_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
        hI.Y_nonempty hI.X_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
        hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
    have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hI.Y_nonempty.card_pos
    have hYg_pos : (0 : ℝ) < #Yg := by nlinarith [hP.hδ1]
    have hYg_ne : Yg.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYg_pos)
    let Y₀ := Yg.filter fun y => send y = false
    let Y₁ := Yg.filter fun y => send y = true
    have hbranch : ∀ (Yb : Finset (Fin n → Fin m))
        (pb : Protocol (Fin n → Fin m) (Fin n → Fin m) O),
        Yb ⊆ Yg → Protocol.Alternates true pb →
        pb.depth + 1 ≤ (Protocol.bob send p₀ p₁).depth →
        (∀ F' FA' FB' X' Y' z', Protocol.Alternates true pb →
          DiscInv g τ_hi σ true F' FA' FB' X' Y' z' →
          ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
            ((#X' : ℝ) * #Y' * (2 : ℝ) ^ #F'ᶜ *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true F' X' Y').errorProb f z') ≤
            (2 : ℝ) ^ n * (badDiscPairs g pb f X' Y' z' : ℝ)) →
        ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
          ((#X : ℝ) * #Yb * (2 : ℝ) ^ #Fᶜ *
            (simDiscBranch τ_hi hP.hτ_hi0 F Yb fun q β =>
              simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
                (gadgetFiber g X q.I q.α β) q.P).errorProb f z) ≤
          (2 : ℝ) ^ n * (badDiscPairs g pb f X Yb z : ℝ) := by
      intro Yb pb hYbsub hpb_alt hpb hih_pb
      by_cases hYb : Yb.Nonempty
      · let hpart := exists_fullPartition hP.hτ_hi0 F Yb
        let L := hpart.choose
        have hL : FullPartition τ_hi F Yb L := hpart.choose_spec
        have herr_eq := simDiscBranch_errorProb τ_hi hP.hτ_hi0 F Yb hYb
          (fun q β => simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
            (gadgetFiber g X q.I q.α β) q.P) f z (fun pc => by
              rw [gadgetFiber_congr_beta g X pc.I pc.α (β₂ := z) (fun i hi => by simp [hi])])
        have hpiece_le : ∀ pc ∈ L,
            ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
              ((#X : ℝ) * #pc.P * (2 : ℝ) ^ #Fᶜ *
                (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                  (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z) ≤
            (2 : ℝ) ^ n * (badDiscPairs g pb f X pc.P z : ℝ) := by
          intro pc hpc
          obtain ⟨hI', hX'lb⟩ := hI.bob_child hg hYbsub hL hpc
          have hIsub := hL.I_subset pc hpc
          have hcompl : #(F \ pc.I)ᶜ = #Fᶜ + #pc.I := by
            have h1 : #(F \ pc.I) = #F - #pc.I := Finset.card_sdiff_of_subset hIsub
            have h2 : #pc.I ≤ #F := Finset.card_le_card hIsub
            have h3 : #F ≤ n := (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
            simp only [Finset.card_compl, Fintype.card_fin]; omega
          have hX'pow : (1 - η) * ((#X : ℝ) * (2 : ℝ) ^ #Fᶜ) ≤
              (#(gadgetFiber g X pc.I pc.α z) : ℝ) * (2 : ℝ) ^ #(F \ pc.I)ᶜ := by
            rw [hcompl, pow_add]
            calc (1 - η) * ((#X : ℝ) * (2 : ℝ) ^ #Fᶜ)
                = ((1 - η) * #X) * (2 : ℝ) ^ #Fᶜ := by ring
              _ ≤ ((2 : ℝ) ^ #pc.I * #(gadgetFiber g X pc.I pc.α z)) * (2 : ℝ) ^ #Fᶜ :=
                  mul_le_mul_of_nonneg_right hX'lb (by positivity)
              _ = _ := by ring
          have hγ_le : ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth ≤
              ((1 - δ) * (1 - η)) ^ (pb.depth + 1) :=
            pow_le_pow_of_le_one hγ0 hγ1 hpb
          have ih := hih_pb (F \ pc.I) FA (FB ∪ pc.I) (gadgetFiber g X pc.I pc.α z) pc.P z
            hpb_alt hI'
          have hbad_mono : badDiscPairs g pb f (gadgetFiber g X pc.I pc.α z) pc.P z ≤
              badDiscPairs g pb f X pc.P z := by
            unfold badDiscPairs
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product (gadgetFiber_subset _ _ _ _ _) subset_rfl))
          have herr_nn : 0 ≤ (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
              (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z :=
            RandomizedDecisionTree.errorProb_nonneg
          have h1η : 0 ≤ 1 - η := by linarith [hP.hη1]
          calc ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
                ((#X : ℝ) * #pc.P * (2 : ℝ) ^ #Fᶜ *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                    (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z)
              = ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth *
                ((#pc.P : ℝ) * ((1 - η) * ((#X : ℝ) * (2 : ℝ) ^ #Fᶜ)) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                    (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z) := by ring
            _ ≤ ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
                ((#pc.P : ℝ) * (#(gadgetFiber g X pc.I pc.α z) * (2 : ℝ) ^ #(F \ pc.I)ᶜ) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                    (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z) := by
                refine mul_le_mul hγ_le ?_ (by positivity) (pow_nonneg hγ0 _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hX'pow (Nat.cast_nonneg _)) herr_nn
            _ = ((1 - δ) * (1 - η)) ^ (pb.depth + 1) *
                ((#(gadgetFiber g X pc.I pc.α z) : ℝ) * #pc.P * (2 : ℝ) ^ #(F \ pc.I)ᶜ *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                    (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z) := by ring
            _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f (gadgetFiber g X pc.I pc.α z) pc.P z : ℝ) := ih
            _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f X pc.P z : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbad_mono) (by positivity)
        have hbad_sum := sum_badDiscPairs_bob_le (g := g) (p := pb) (f := f) (X := X) (z := z)
          hL.subset hL.pairwise
        calc ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
              ((#X : ℝ) * #Yb * (2 : ℝ) ^ #Fᶜ *
                (simDiscBranch τ_hi hP.hτ_hi0 F Yb fun q β =>
                  simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
                    (gadgetFiber g X q.I q.α β) q.P).errorProb f z)
            = (((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
                #X * (2 : ℝ) ^ #Fᶜ) *
              ((#Yb : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F Yb fun q β =>
                simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
                  (gadgetFiber g X q.I q.α β) q.P).errorProb f z) := by ring
          _ = (L.map fun pc =>
                (((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
                  #X * (2 : ℝ) ^ #Fᶜ) *
                ((#pc.P : ℝ) * (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
                  (gadgetFiber g X pc.I pc.α z) pc.P).errorProb f z)).sum := by
              rw [herr_eq, mul_sum_map]
          _ ≤ (L.map fun pc => (2 : ℝ) ^ n * (badDiscPairs g pb f X pc.P z : ℝ)).sum :=
              sum_map_le_sum_map fun pc hpc => by
                have h := hpiece_le pc hpc; linarith
          _ = (2 : ℝ) ^ n * (L.map fun pc => (badDiscPairs g pb f X pc.P z : ℝ)).sum :=
              (mul_sum_map _ _ _).symm
          _ ≤ (2 : ℝ) ^ n * (badDiscPairs g pb f X Yb z : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_sum (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYb]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]; positivity
    have hmix : (#Yg : ℝ) *
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb f z =
        (#Y₀ : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F Y₀ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ true (F \ q.I)
            (gadgetFiber g X q.I q.α β) q.P).errorProb f z +
        (#Y₁ : ℝ) * (simDiscBranch τ_hi hP.hτ_hi0 F Y₁ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ true (F \ q.I)
            (gadgetFiber g X q.I q.α β) q.P).errorProb f z := by
      have hYg_ne' : (Y.filter (IsSafeBalanced g σ η F X)).Nonempty := hYg_ne
      exact simDiscProtocol_errorProb_bob g τ_hi σ η hP.hτ_hi0 send p₀ p₁ F X Y hYg_ne' f z
    have h0 := hbranch Y₀ p₀ (Finset.filter_subset _ _) halt0 (by simp [Protocol.depth_bob])
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_errorProb_bound hg hP f p₀ true F' FA' FB' X' Y' z' ha hi)
    have h1 := hbranch Y₁ p₁ (Finset.filter_subset _ _) halt1 (by simp [Protocol.depth_bob])
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_errorProb_bound hg hP f p₁ true F' FA' FB' X' Y' z' ha hi)
    have hbad_le : (badDiscPairs g p₀ f X Y₀ z : ℝ) + (badDiscPairs g p₁ f X Y₁ z : ℝ) ≤
        (badDiscPairs g (.bob send p₀ p₁) f X Y z : ℝ) := by
      have hnat : badDiscPairs g p₀ f X Y₀ z + badDiscPairs g p₁ f X Y₁ z ≤
          badDiscPairs g (.bob send p₀ p₁) f X Y z := by
        unfold badDiscPairs
        have hdisj : Disjoint
            ((X ×ˢ Y₀).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p₀.run xy.1 xy.2 ≠ f z)
            ((X ×ˢ Y₁).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p₁.run xy.1 xy.2 ≠ f z) := by
          rw [Finset.disjoint_left]
          intro xy h1 h2
          have hf := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).2
          have ht := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).2
          simp_all
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card fun xy hxy => ?_
        rcases Finset.mem_union.mp hxy with h1 | h2
        · rw [Finset.mem_filter, Finset.mem_product] at h1 ⊢
          have hy0 := Finset.mem_filter.mp h1.1.2
          refine ⟨⟨h1.1.1, (Finset.mem_filter.mp hy0.1).1⟩, h1.2.1, ?_⟩
          simpa [Protocol.run, hy0.2] using h1.2.2
        · rw [Finset.mem_filter, Finset.mem_product] at h2 ⊢
          have hy1 := Finset.mem_filter.mp h2.1.2
          refine ⟨⟨h2.1.1, (Finset.mem_filter.mp hy1.1).1⟩, h2.2.1, ?_⟩
          simpa [Protocol.run, hy1.2] using h2.2.2
      exact_mod_cast hnat
    have herr_nn : 0 ≤
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb f z :=
      RandomizedDecisionTree.errorProb_nonneg
    calc ((1 - δ) * (1 - η)) ^ ((Protocol.bob send p₀ p₁).depth + 1) *
          ((#X : ℝ) * #Y * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb f z)
        = ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
          (#X * ((1 - δ) * #Y) * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb f z)
              := by
          rw [pow_succ]; ring
      _ ≤ ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
          (#X * #Yg * (2 : ℝ) ^ #Fᶜ *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb f z)
              := by
          have h1η : 0 ≤ 1 - η := by linarith [hP.hη1]
          gcongr
      _ ≤ (2 : ℝ) ^ n * ((badDiscPairs g p₀ f X Y₀ z : ℝ) + (badDiscPairs g p₁ f X Y₁ z : ℝ)) := by
          have hrew : ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
              (#X * #Yg * (2 : ℝ) ^ #Fᶜ *
                (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁)
                  false F X Y).errorProb f z) =
              ((1 - δ) * (1 - η)) ^ (Protocol.bob send p₀ p₁).depth * (1 - η) *
                #X * (2 : ℝ) ^ #Fᶜ * ((#Yg : ℝ) *
                  (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).errorProb
                    f z) := by ring
          rw [hrew, hmix]; linarith [h0, h1]
      _ ≤ (2 : ℝ) ^ n * (badDiscPairs g (.bob send p₀ p₁) f X Y z : ℝ) :=
          mul_le_mul_of_nonneg_left hbad_le (by positivity)
  | .bob _ _ _, true, _, _, _, _, _, _, halt, _ => Bool.noConfusion halt.1
  | .alice _ _ _, false, _, _, _, _, _, _, halt, _ => Bool.noConfusion halt.1

/-- Helper: Alice-turn step of the expected query-cost potential induction. -/
private theorem disc_expectedCost_alice_step [NeZero m] [Inhabited O]
    {g : Fin m → Fin m → Bool}
    {τ_hi σ η δ u q : ℝ} {r : ℕ} (hP : DiscSimParams n g τ_hi σ η δ u q r)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F FA FB : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool)
    (halt0 : Protocol.Alternates false p₀) (halt1 : Protocol.Alternates false p₁)
    (hI : DiscInv g τ_hi σ true F FA FB X Y z)
    (hih0 : ∀ F' FA' FB' X' Y' z', Protocol.Alternates false p₀ →
      DiscInv g τ_hi σ false F' FA' FB' X' Y' z' →
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ false F' X' Y').expectedCost z' *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
        5 * (p₀.depth : ℝ) + discPotential m F' X' Y')
    (hih1 : ∀ F' FA' FB' X' Y' z', Protocol.Alternates false p₁ →
      DiscInv g τ_hi σ false F' FA' FB' X' Y' z' →
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ false F' X' Y').expectedCost z' *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
        5 * (p₁.depth : ℝ) + discPotential m F' X' Y') :
    (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
      5 * ((Protocol.alice send p₀ p₁).depth : ℝ) + discPotential m F X Y := by
  classical
  have hm_pos : (0 : ℝ) < m := lt_trans hP.hτ_hi0 hP.hτ_hi_lt
  have hlog_div : Real.logb 2 ((m : ℝ) / τ_hi) = Real.logb 2 m - Real.logb 2 τ_hi :=
    Real.logb_div hm_pos.ne' hP.hτ_hi0.ne'
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / τ_hi) - 1 := by linarith [hP.hlog_gt]
  let Xg := X.filter (IsSafeBalanced g σ η F Y)
  have hgood : (1 - δ) * (#X : ℝ) ≤ #Xg :=
    card_not_isSafeBalanced_le g hI.X_dense hI.Y_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
      hI.X_nonempty hI.Y_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
      hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hI.X_nonempty.card_pos
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hI.Y_nonempty.card_pos
  have hXg_pos : (0 : ℝ) < #Xg := by nlinarith [hP.hδ1]
  have hXg_ne : Xg.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXg_pos)
  let X₀ := Xg.filter fun x => send x = false
  let X₁ := Xg.filter fun x => send x = true
  have hpartXg : (#X₀ : ℝ) + #X₁ = #Xg := by
    have := Finset.card_filter_add_card_filter_not (s := Xg) (fun x => send x = false)
    exact_mod_cast (by simpa [X₀, X₁, Bool.not_eq_false] using this : #X₀ + #X₁ = #Xg)
  have hbranch : ∀ (Xb : Finset (Fin n → Fin m))
      (pb : Protocol (Fin n → Fin m) (Fin n → Fin m) O),
      Xb ⊆ Xg → Protocol.Alternates false pb →
      pb.depth + 1 ≤ (Protocol.alice send p₀ p₁).depth →
      (∀ F' FA' FB' X' Y' z', Protocol.Alternates false pb →
        DiscInv g τ_hi σ false F' FA' FB' X' Y' z' →
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false F' X' Y').expectedCost z' *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
          5 * (pb.depth : ℝ) + discPotential m F' X' Y') →
      (#Xb : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Xb fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
        (#Xb : ℝ) * (5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y + Real.logb 2 ((#X : ℝ) / #Xg) +
          Real.logb 2 ((#Xg : ℝ) / #Xb)) := by
    intro Xb pb hXbsub hpb_alt hpb hih_pb
    by_cases hXb : Xb.Nonempty
    · have hXbpos : (0 : ℝ) < #Xb := by exact_mod_cast hXb.card_pos
      let hpart := exists_fullPartition hP.hτ_hi0 F Xb
      let L := hpart.choose
      have hL : FullPartition τ_hi F Xb L := hpart.choose_spec
      have hcost_eq := simDiscBranch_expectedCost τ_hi hP.hτ_hi0 F Xb hXb
        (fun q β => simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)) z (fun pc => by
            rw [gadgetFiber_congr_beta g Y pc.I pc.α (β₂ := z) (fun i hi => by simp [hi])])
      have hpiece_le : ∀ pc ∈ L,
          (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
            (gadgetFiber g Y pc.I pc.α z)).expectedCost z) *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
          5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 +
            discPotential m F X Y + Real.logb 2 ((#X : ℝ) / #Xg) +
            Real.logb 2 ((#Xg : ℝ) / #Xb) +
            (Real.logb 2 ((#Xb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi) := by
        intro pc hpc
        obtain ⟨hI', hY'lb⟩ := hI.alice_child hXbsub hL hpc
        have hPne := hL.nonempty pc hpc
        have hIsub := hL.I_subset pc hpc
        have hPpos : (0 : ℝ) < #pc.P := by exact_mod_cast hPne.card_pos
        have hY'pos : (0 : ℝ) < #(gadgetFiber g Y pc.I pc.α z) := by
          exact_mod_cast hI'.Y_nonempty.card_pos
        have ih := hih_pb (F \ pc.I) (FA ∪ pc.I) FB pc.P (gadgetFiber g Y pc.I pc.α z) z
          hpb_alt hI'
        have hpd : (pb.depth : ℝ) ≤ (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : pb.depth ≤ (Protocol.alice send p₀ p₁).depth - 1)
        have hYratio : Real.logb 2 (#Y : ℝ) - Real.logb 2 (#(gadgetFiber g Y pc.I pc.α z) : ℝ) ≤
            (#pc.I : ℝ) + 1 := by
          rw [← Real.logb_div hYpos.ne' hY'pos.ne']
          have hle2 : (#Y : ℝ) / (#(gadgetFiber g Y pc.I pc.α z) : ℝ) ≤
              (2 : ℝ) ^ (#pc.I + 1) := by
            rw [div_le_iff₀ hY'pos, pow_succ]
            have : (1 / 2 : ℝ) * #Y ≤ (1 - η) * #Y := by nlinarith [hP.hη1]
            linarith
          have hlog := Real.logb_le_logb_of_le one_lt_two (div_pos hYpos hY'pos) hle2
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
            Nat.cast_one] at hlog
          exact hlog
        have hlog_chain :
            Real.logb 2 ((#X : ℝ) / #Xg) + Real.logb 2 ((#Xg : ℝ) / #Xb) +
              Real.logb 2 ((#Xb : ℝ) / #pc.P) =
                Real.logb 2 (#X : ℝ) - Real.logb 2 (#pc.P : ℝ) := by
          rw [Real.logb_div hXpos.ne' hXg_pos.ne', Real.logb_div hXg_pos.ne' hXbpos.ne',
            Real.logb_div hXbpos.ne' hPpos.ne']
          ring
        have hI_term : (#pc.I : ℝ) * (Real.logb 2 ((m : ℝ) / τ_hi) - 1) =
            (#pc.I : ℝ) * Real.logb 2 m - (#pc.I : ℝ) * Real.logb 2 τ_hi - (#pc.I : ℝ) := by
          rw [hlog_div]; ring
        have hpot_diff := discPotential_sdiff_sub hIsub X Y pc.P (gadgetFiber g Y pc.I pc.α z)
        rw [add_mul, hI_term]
        linarith
      have hent := hL.entropy_bound
      set K : ℝ := 5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 +
        discPotential m F X Y + Real.logb 2 ((#X : ℝ) / #Xg) + Real.logb 2 ((#Xg : ℝ) / #Xb)
      have hlist_add : ∀ L' : List (Piece n m),
          (L'.map fun pc => (#pc.P : ℝ) * (K +
            (Real.logb 2 ((#Xb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi))).sum =
          (L'.map fun pc => (#pc.P : ℝ)).sum * K +
          (L'.map fun pc => (#pc.P : ℝ) *
            (Real.logb 2 ((#Xb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi)).sum := by
        intro L'; induction L' with
        | nil => simp
        | cons pc L' ih =>
          rw [List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, ih]
          ring
      have htot : (L.map fun pc => (#pc.P : ℝ) *
            (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
              (gadgetFiber g Y pc.I pc.α z)).expectedCost z) *
              (Real.logb 2 ((m : ℝ) / τ_hi) - 1))).sum ≤
          (#Xb : ℝ) * K + (#Xb : ℝ) / Real.log 2 := by
        calc _ ≤ (L.map fun pc => (#pc.P : ℝ) * (K +
              (Real.logb 2 ((#Xb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi))).sum :=
              sum_map_le_sum_map fun pc hpc =>
                mul_le_mul_of_nonneg_left (hpiece_le pc hpc) (Nat.cast_nonneg _)
          _ = (L.map fun pc => (#pc.P : ℝ)).sum * K +
              (L.map fun pc => (#pc.P : ℝ) *
                (Real.logb 2 ((#Xb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi)).sum :=
              hlist_add L
          _ ≤ (#Xb : ℝ) * K + (#Xb : ℝ) / Real.log 2 := by rw [hL.sum_card]; linarith
      have h2 : (#Xb : ℝ) / Real.log 2 ≤ 2 * (#Xb : ℝ) := by
        have := one_div_log_two_le_two
        have hdiv : (#Xb : ℝ) / Real.log 2 = (#Xb : ℝ) * (1 / Real.log 2) := by ring
        rw [hdiv]; nlinarith
      have hlhs_rew : (#Xb : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Xb fun q β =>
            simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ q.I) q.P
              (gadgetFiber g Y q.I q.α β)).expectedCost z *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) =
          (L.map fun pc => (#pc.P : ℝ) *
            (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb false (F \ pc.I) pc.P
              (gadgetFiber g Y pc.I pc.α z)).expectedCost z) *
              (Real.logb 2 ((m : ℝ) / τ_hi) - 1))).sum := by
        rw [← mul_assoc, hcost_eq, mul_comm _ (Real.logb 2 ((m : ℝ) / τ_hi) - 1), mul_sum_map]
        congr 1; apply List.map_congr_left; intro pc _; ring
      rw [hlhs_rew]; dsimp only [K] at htot; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hXb]; simp
  have hmix :
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).expectedCost z =
      (#X₀ : ℝ) / #Xg * (simDiscBranch τ_hi hP.hτ_hi0 F X₀ fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).expectedCost z +
      (#X₁ : ℝ) / #Xg * (simDiscBranch τ_hi hP.hτ_hi0 F X₁ fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).expectedCost z := by
    have hXg_ne' : (X.filter (IsSafeBalanced g σ η F Y)).Nonempty := hXg_ne
    exact simDiscProtocol_expectedCost_alice g τ_hi σ η hP.hτ_hi0 send p₀ p₁ F X Y hXg_ne' z
  have h0 := hbranch X₀ p₀ (Finset.filter_subset _ _) halt0 (by simp [Protocol.depth_alice]) hih0
  have h1 := hbranch X₁ p₁ (Finset.filter_subset _ _) halt1 (by simp [Protocol.depth_alice]) hih1
  have hgood_log : Real.logb 2 ((#X : ℝ) / #Xg) ≤ 1 := by
    have hratio : (#X : ℝ) / #Xg ≤ 2 := by rw [div_le_iff₀ hXg_pos]; nlinarith [hgood, hP.hδ1]
    exact (Real.logb_le_logb_of_le one_lt_two (div_pos hXpos hXg_pos) hratio).trans_eq
      (Real.logb_self_eq_one one_lt_two)
  have hbin := binary_entropy_le_one (Nat.cast_nonneg X₀.card) (Nat.cast_nonneg X₁.card)
    (by linarith : (0 : ℝ) < #X₀ + #X₁)
  rw [hpartXg] at hbin
  have hbin_mul : (#X₀ : ℝ) * Real.logb 2 ((#Xg : ℝ) / #X₀) +
      (#X₁ : ℝ) * Real.logb 2 ((#Xg : ℝ) / #X₁) ≤ #Xg := by
    have := mul_le_mul_of_nonneg_left hbin hXg_pos.le
    have hl : (#Xg : ℝ) * ((#X₀ : ℝ) / #Xg * Real.logb 2 ((#Xg : ℝ) / #X₀) +
        (#X₁ : ℝ) / #Xg * Real.logb 2 ((#Xg : ℝ) / #X₁)) =
        (#X₀ : ℝ) * Real.logb 2 ((#Xg : ℝ) / #X₀) +
        (#X₁ : ℝ) * Real.logb 2 ((#Xg : ℝ) / #X₁) := by field_simp
    linarith
  have hd_cast : (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 =
      (Protocol.alice send p₀ p₁).depth := by
    have hdpos : 1 ≤ (Protocol.alice send p₀ p₁).depth := by simp [Protocol.depth_alice]
    exact_mod_cast Nat.sub_add_cancel hdpos
  have hmul_tot : (#Xg : ℝ) *
      ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
      (#Xg : ℝ) * (5 * ((Protocol.alice send p₀ p₁).depth : ℝ) + discPotential m F X Y) := by
    have hlhs : (#Xg : ℝ) *
        ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.alice send p₀ p₁) true F X Y).expectedCost z *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) =
        (#X₀ : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F X₀ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ false (F \ q.I) q.P
            (gadgetFiber g Y q.I q.α β)).expectedCost z * (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) +
        (#X₁ : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F X₁ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ false (F \ q.I) q.P
            (gadgetFiber g Y q.I q.α β)).expectedCost z * (Real.logb 2 ((m : ℝ) / τ_hi) -
              1)) := by
      rw [hmix]; field_simp
    have hstep1 : (#X₀ : ℝ) * Real.logb 2 ((#X : ℝ) / #Xg) +
        (#X₁ : ℝ) * Real.logb 2 ((#X : ℝ) / #Xg) ≤ #Xg := by
      have : (#X₀ : ℝ) * Real.logb 2 ((#X : ℝ) / #Xg) +
          (#X₁ : ℝ) * Real.logb 2 ((#X : ℝ) / #Xg) =
          (#Xg : ℝ) * Real.logb 2 ((#X : ℝ) / #Xg) := by rw [← hpartXg]; ring
      rw [this]; nlinarith
    have hsum_d : (#X₀ : ℝ) * (5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) +
        (#X₁ : ℝ) * (5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) =
        (#Xg : ℝ) * (5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) := by rw [← add_mul, hpartXg]
    have h5 : (#Xg : ℝ) * (5 * (((Protocol.alice send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) + #Xg + #Xg =
        (#Xg : ℝ) * (5 * ((Protocol.alice send p₀ p₁).depth : ℝ) + discPotential m F X Y) := by
      rw [← hd_cast]; ring
    linarith [hlhs, h0, h1, hbin_mul, hstep1, hsum_d, h5]
  exact le_of_mul_le_mul_left hmul_tot hXg_pos

/-- Helper: Bob-turn step of the expected query-cost potential induction. -/
private theorem disc_expectedCost_bob_step [NeZero m] [Inhabited O]
    {g : Fin m → Fin m → Bool} (hg : ∀ a c, g a c = g c a)
    {τ_hi σ η δ u q : ℝ} {r : ℕ} (hP : DiscSimParams n g τ_hi σ η δ u q r)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F FA FB : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool)
    (halt0 : Protocol.Alternates true p₀) (halt1 : Protocol.Alternates true p₁)
    (hI : DiscInv g τ_hi σ false F FA FB X Y z)
    (hih0 : ∀ F' FA' FB' X' Y' z', Protocol.Alternates true p₀ →
      DiscInv g τ_hi σ true F' FA' FB' X' Y' z' →
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ true F' X' Y').expectedCost z' *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
        5 * (p₀.depth : ℝ) + discPotential m F' X' Y')
    (hih1 : ∀ F' FA' FB' X' Y' z', Protocol.Alternates true p₁ →
      DiscInv g τ_hi σ true F' FA' FB' X' Y' z' →
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ true F' X' Y').expectedCost z' *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
        5 * (p₁.depth : ℝ) + discPotential m F' X' Y') :
    (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
      5 * ((Protocol.bob send p₀ p₁).depth : ℝ) + discPotential m F X Y := by
  classical
  have hm_pos : (0 : ℝ) < m := lt_trans hP.hτ_hi0 hP.hτ_hi_lt
  have hlog_div : Real.logb 2 ((m : ℝ) / τ_hi) = Real.logb 2 m - Real.logb 2 τ_hi :=
    Real.logb_div hm_pos.ne' hP.hτ_hi0.ne'
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / τ_hi) - 1 := by linarith [hP.hlog_gt]
  let Yg := Y.filter (IsSafeBalanced g σ η F X)
  have hgood : (1 - δ) * (#Y : ℝ) ≤ #Yg :=
    card_not_isSafeBalanced_le g hI.Y_dense hI.X_dense hP.hσ0 hP.hτ_hi0 hP.hσ0
      hI.Y_nonempty hI.X_nonempty hP.hn hP.hr hP.hη0 hP.hη1 hP.hδ0 hP.hδ1
      hP.hgap hP.hratio hP.hu hP.hsize hP.hq hP.hweight hP.hdisc
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hI.X_nonempty.card_pos
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hI.Y_nonempty.card_pos
  have hYg_pos : (0 : ℝ) < #Yg := by nlinarith [hP.hδ1]
  have hYg_ne : Yg.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYg_pos)
  let Y₀ := Yg.filter fun y => send y = false
  let Y₁ := Yg.filter fun y => send y = true
  have hpartYg : (#Y₀ : ℝ) + #Y₁ = #Yg := by
    have := Finset.card_filter_add_card_filter_not (s := Yg) (fun y => send y = false)
    exact_mod_cast (by simpa [Y₀, Y₁, Bool.not_eq_false] using this : #Y₀ + #Y₁ = #Yg)
  have hbranch : ∀ (Yb : Finset (Fin n → Fin m))
      (pb : Protocol (Fin n → Fin m) (Fin n → Fin m) O),
      Yb ⊆ Yg → Protocol.Alternates true pb →
      pb.depth + 1 ≤ (Protocol.bob send p₀ p₁).depth →
      (∀ F' FA' FB' X' Y' z', Protocol.Alternates true pb →
        DiscInv g τ_hi σ true F' FA' FB' X' Y' z' →
        (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true F' X' Y').expectedCost z' *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
          5 * (pb.depth : ℝ) + discPotential m F' X' Y') →
      (#Yb : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Yb fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
        (#Yb : ℝ) * (5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y + Real.logb 2 ((#Y : ℝ) / #Yg) +
          Real.logb 2 ((#Yg : ℝ) / #Yb)) := by
    intro Yb pb hYbsub hpb_alt hpb hih_pb
    by_cases hYb : Yb.Nonempty
    · have hYbpos : (0 : ℝ) < #Yb := by exact_mod_cast hYb.card_pos
      let hpart := exists_fullPartition hP.hτ_hi0 F Yb
      let L := hpart.choose
      have hL : FullPartition τ_hi F Yb L := hpart.choose_spec
      have hcost_eq := simDiscBranch_expectedCost τ_hi hP.hτ_hi0 F Yb hYb
        (fun q β => simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P) z (fun pc => by
            rw [gadgetFiber_congr_beta g X pc.I pc.α (β₂ := z) (fun i hi => by simp [hi])])
      have hpiece_le : ∀ pc ∈ L,
          (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
            (gadgetFiber g X pc.I pc.α z) pc.P).expectedCost z) *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
          5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 +
            discPotential m F X Y + Real.logb 2 ((#Y : ℝ) / #Yg) +
            Real.logb 2 ((#Yg : ℝ) / #Yb) +
            (Real.logb 2 ((#Yb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi) := by
        intro pc hpc
        obtain ⟨hI', hX'lb⟩ := hI.bob_child hg hYbsub hL hpc
        have hPne := hL.nonempty pc hpc
        have hIsub := hL.I_subset pc hpc
        have hPpos : (0 : ℝ) < #pc.P := by exact_mod_cast hPne.card_pos
        have hX'pos : (0 : ℝ) < #(gadgetFiber g X pc.I pc.α z) := by
          exact_mod_cast hI'.X_nonempty.card_pos
        have ih := hih_pb (F \ pc.I) FA (FB ∪ pc.I) (gadgetFiber g X pc.I pc.α z) pc.P z
          hpb_alt hI'
        have hpd : (pb.depth : ℝ) ≤ (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : pb.depth ≤ (Protocol.bob send p₀ p₁).depth - 1)
        have hXratio : Real.logb 2 (#X : ℝ) - Real.logb 2 (#(gadgetFiber g X pc.I pc.α z) : ℝ) ≤
            (#pc.I : ℝ) + 1 := by
          rw [← Real.logb_div hXpos.ne' hX'pos.ne']
          have hle2 : (#X : ℝ) / (#(gadgetFiber g X pc.I pc.α z) : ℝ) ≤
              (2 : ℝ) ^ (#pc.I + 1) := by
            rw [div_le_iff₀ hX'pos, pow_succ]
            have : (1 / 2 : ℝ) * #X ≤ (1 - η) * #X := by nlinarith [hP.hη1]
            linarith
          have hlog := Real.logb_le_logb_of_le one_lt_two (div_pos hXpos hX'pos) hle2
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
            Nat.cast_one] at hlog
          exact hlog
        have hlog_chain :
            Real.logb 2 ((#Y : ℝ) / #Yg) + Real.logb 2 ((#Yg : ℝ) / #Yb) +
              Real.logb 2 ((#Yb : ℝ) / #pc.P) =
                Real.logb 2 (#Y : ℝ) - Real.logb 2 (#pc.P : ℝ) := by
          rw [Real.logb_div hYpos.ne' hYg_pos.ne', Real.logb_div hYg_pos.ne' hYbpos.ne',
            Real.logb_div hYbpos.ne' hPpos.ne']
          ring
        have hI_term : (#pc.I : ℝ) * (Real.logb 2 ((m : ℝ) / τ_hi) - 1) =
            (#pc.I : ℝ) * Real.logb 2 m - (#pc.I : ℝ) * Real.logb 2 τ_hi - (#pc.I : ℝ) := by
          rw [hlog_div]; ring
        have hpot_diff := discPotential_sdiff_sub hIsub X Y (gadgetFiber g X pc.I pc.α z) pc.P
        rw [add_mul, hI_term]
        linarith
      have hent := hL.entropy_bound
      set K : ℝ := 5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 +
        discPotential m F X Y + Real.logb 2 ((#Y : ℝ) / #Yg) + Real.logb 2 ((#Yg : ℝ) / #Yb)
      have hlist_add : ∀ L' : List (Piece n m),
          (L'.map fun pc => (#pc.P : ℝ) * (K +
            (Real.logb 2 ((#Yb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi))).sum =
          (L'.map fun pc => (#pc.P : ℝ)).sum * K +
          (L'.map fun pc => (#pc.P : ℝ) *
            (Real.logb 2 ((#Yb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi)).sum := by
        intro L'; induction L' with
        | nil => simp
        | cons pc L' ih =>
          rw [List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, ih]
          ring
      have htot : (L.map fun pc => (#pc.P : ℝ) *
            (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
              (gadgetFiber g X pc.I pc.α z) pc.P).expectedCost z) *
              (Real.logb 2 ((m : ℝ) / τ_hi) - 1))).sum ≤
          (#Yb : ℝ) * K + (#Yb : ℝ) / Real.log 2 := by
        calc _ ≤ (L.map fun pc => (#pc.P : ℝ) * (K +
              (Real.logb 2 ((#Yb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi))).sum :=
              sum_map_le_sum_map fun pc hpc =>
                mul_le_mul_of_nonneg_left (hpiece_le pc hpc) (Nat.cast_nonneg _)
          _ = (L.map fun pc => (#pc.P : ℝ)).sum * K +
              (L.map fun pc => (#pc.P : ℝ) *
                (Real.logb 2 ((#Yb : ℝ) / #pc.P) - (#pc.I : ℝ) * Real.logb 2 τ_hi)).sum :=
              hlist_add L
          _ ≤ (#Yb : ℝ) * K + (#Yb : ℝ) / Real.log 2 := by rw [hL.sum_card]; linarith
      have h2 : (#Yb : ℝ) / Real.log 2 ≤ 2 * (#Yb : ℝ) := by
        have := one_div_log_two_le_two
        have hdiv : (#Yb : ℝ) / Real.log 2 = (#Yb : ℝ) * (1 / Real.log 2) := by ring
        rw [hdiv]; nlinarith
      have hlhs_rew : (#Yb : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Yb fun q β =>
            simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ q.I)
              (gadgetFiber g X q.I q.α β) q.P).expectedCost z *
            (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) =
          (L.map fun pc => (#pc.P : ℝ) *
            (((#pc.I : ℝ) + (simDiscProtocol g τ_hi σ η hP.hτ_hi0 pb true (F \ pc.I)
              (gadgetFiber g X pc.I pc.α z) pc.P).expectedCost z) *
              (Real.logb 2 ((m : ℝ) / τ_hi) - 1))).sum := by
        rw [← mul_assoc, hcost_eq, mul_comm _ (Real.logb 2 ((m : ℝ) / τ_hi) - 1), mul_sum_map]
        congr 1; apply List.map_congr_left; intro pc _; ring
      rw [hlhs_rew]; dsimp only [K] at htot; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hYb]; simp
  have hmix :
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).expectedCost z =
      (#Y₀ : ℝ) / #Yg * (simDiscBranch τ_hi hP.hτ_hi0 F Y₀ fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).expectedCost z +
      (#Y₁ : ℝ) / #Yg * (simDiscBranch τ_hi hP.hτ_hi0 F Y₁ fun q β =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).expectedCost z := by
    have hYg_ne' : (Y.filter (IsSafeBalanced g σ η F X)).Nonempty := hYg_ne
    exact simDiscProtocol_expectedCost_bob g τ_hi σ η hP.hτ_hi0 send p₀ p₁ F X Y hYg_ne' z
  have h0 := hbranch Y₀ p₀ (Finset.filter_subset _ _) halt0 (by simp [Protocol.depth_bob]) hih0
  have h1 := hbranch Y₁ p₁ (Finset.filter_subset _ _) halt1 (by simp [Protocol.depth_bob]) hih1
  have hgood_log : Real.logb 2 ((#Y : ℝ) / #Yg) ≤ 1 := by
    have hratio : (#Y : ℝ) / #Yg ≤ 2 := by rw [div_le_iff₀ hYg_pos]; nlinarith [hgood, hP.hδ1]
    exact (Real.logb_le_logb_of_le one_lt_two (div_pos hYpos hYg_pos) hratio).trans_eq
      (Real.logb_self_eq_one one_lt_two)
  have hbin := binary_entropy_le_one (Nat.cast_nonneg Y₀.card) (Nat.cast_nonneg Y₁.card)
    (by linarith : (0 : ℝ) < #Y₀ + #Y₁)
  rw [hpartYg] at hbin
  have hbin_mul : (#Y₀ : ℝ) * Real.logb 2 ((#Yg : ℝ) / #Y₀) +
      (#Y₁ : ℝ) * Real.logb 2 ((#Yg : ℝ) / #Y₁) ≤ #Yg := by
    have := mul_le_mul_of_nonneg_left hbin hYg_pos.le
    have hl : (#Yg : ℝ) * ((#Y₀ : ℝ) / #Yg * Real.logb 2 ((#Yg : ℝ) / #Y₀) +
        (#Y₁ : ℝ) / #Yg * Real.logb 2 ((#Yg : ℝ) / #Y₁)) =
        (#Y₀ : ℝ) * Real.logb 2 ((#Yg : ℝ) / #Y₀) +
        (#Y₁ : ℝ) * Real.logb 2 ((#Yg : ℝ) / #Y₁) := by field_simp
    linarith
  have hd_cast : (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 1 =
      (Protocol.bob send p₀ p₁).depth := by
    have hdpos : 1 ≤ (Protocol.bob send p₀ p₁).depth := by simp [Protocol.depth_bob]
    exact_mod_cast Nat.sub_add_cancel hdpos
  have hmul_tot : (#Yg : ℝ) *
      ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).expectedCost z *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) ≤
      (#Yg : ℝ) * (5 * ((Protocol.bob send p₀ p₁).depth : ℝ) + discPotential m F X Y) := by
    have hlhs : (#Yg : ℝ) *
        ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.bob send p₀ p₁) false F X Y).expectedCost z *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) =
        (#Y₀ : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Y₀ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₀ true (F \ q.I)
            (gadgetFiber g X q.I q.α β) q.P).expectedCost z * (Real.logb 2 ((m : ℝ) / τ_hi) -
              1)) +
        (#Y₁ : ℝ) * ((simDiscBranch τ_hi hP.hτ_hi0 F Y₁ fun q β =>
          simDiscProtocol g τ_hi σ η hP.hτ_hi0 p₁ true (F \ q.I)
            (gadgetFiber g X q.I q.α β) q.P).expectedCost z * (Real.logb 2 ((m : ℝ) / τ_hi) -
              1)) := by
      rw [hmix]; field_simp
    have hstep1 : (#Y₀ : ℝ) * Real.logb 2 ((#Y : ℝ) / #Yg) +
        (#Y₁ : ℝ) * Real.logb 2 ((#Y : ℝ) / #Yg) ≤ #Yg := by
      have : (#Y₀ : ℝ) * Real.logb 2 ((#Y : ℝ) / #Yg) +
          (#Y₁ : ℝ) * Real.logb 2 ((#Y : ℝ) / #Yg) =
          (#Yg : ℝ) * Real.logb 2 ((#Y : ℝ) / #Yg) := by rw [← hpartYg]; ring
      rw [this]; nlinarith
    have hsum_d : (#Y₀ : ℝ) * (5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) +
        (#Y₁ : ℝ) * (5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) =
        (#Yg : ℝ) * (5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) := by rw [← add_mul, hpartYg]
    have h5 : (#Yg : ℝ) * (5 * (((Protocol.bob send p₀ p₁).depth - 1 : ℕ) : ℝ) + 3 +
          discPotential m F X Y) + #Yg + #Yg =
        (#Yg : ℝ) * (5 * ((Protocol.bob send p₀ p₁).depth : ℝ) + discPotential m F X Y) := by
      rw [← hd_cast]; ring
    linarith [hlhs, h0, h1, hbin_mul, hstep1, hsum_d, h5]
  exact le_of_mul_le_mul_left hmul_tot hYg_pos

/-- **Induction 2 (Expected query-cost potential bound for alternating simulation)**:
`expectedCost * (log₂(m / τ_hi) - 1) ≤ 5 * p.depth + discPotential m F X Y`. -/
private theorem simDiscProtocol_expectedCost_bound [NeZero m] [Inhabited O]
    {g : Fin m → Fin m → Bool} (hg : ∀ a c, g a c = g c a)
    {τ_hi σ η δ u q : ℝ} {r : ℕ} (hP : DiscSimParams n g τ_hi σ η δ u q r) :
    ∀ (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O) (turn : Bool)
      (F FA FB : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool),
      Protocol.Alternates turn p → DiscInv g τ_hi σ turn F FA FB X Y z →
      (simDiscProtocol g τ_hi σ η hP.hτ_hi0 p turn F X Y).expectedCost z *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤
        5 * (p.depth : ℝ) + discPotential m F X Y
  | .output o, turn, F, FA, FB, X, Y, z, _, hI => by
    have h0 : (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (.output o) turn F X Y).expectedCost z = 0 := by
      rw [simDiscProtocol_output, RandomizedDecisionTree.expectedCost_eq_sum]
      simp [StdSimplex.weights_single, Finsupp.sum_single_index]
    rw [h0, zero_mul, Protocol.depth_output]
    simpa using discPotential_nonneg hI
  | .alice send p₀ p₁, true, F, FA, FB, X, Y, z, halt, hI =>
    disc_expectedCost_alice_step hP send p₀ p₁ F FA FB X Y z halt.2.1 halt.2.2 hI
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_expectedCost_bound hg hP p₀ false F' FA' FB' X' Y' z' ha hi)
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_expectedCost_bound hg hP p₁ false F' FA' FB' X' Y' z' ha hi)
  | .bob send p₀ p₁, false, F, FA, FB, X, Y, z, halt, hI =>
    disc_expectedCost_bob_step hg hP send p₀ p₁ F FA FB X Y z halt.2.1 halt.2.2 hI
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_expectedCost_bound hg hP p₀ true F' FA' FB' X' Y' z' ha hi)
      (fun F' FA' FB' X' Y' z' ha hi =>
        simDiscProtocol_expectedCost_bound hg hP p₁ true F' FA' FB' X' Y' z' ha hi)
  | .bob _ _ _, true, _, _, _, _, _, _, halt, _ => Bool.noConfusion halt.1
  | .alice _ _ _, false, _, _, _, _, _, _, halt, _ => Bool.noConfusion halt.1

/-- **Randomized Query-to-Communication Lifting Theorem for Symmetric Low-Discrepancy Gadgets**:
for any symmetric gadget `g : Fin m → Fin m → Bool` satisfying `DiscSimParams` at communication
bound `c`, with `((1 - δ)(1 - η))^(100c + 1) ≥ 9/10` and every preimage `g^n⁻¹(z)` of size at
most `2 · (m^2 / 2)^n` and nonempty,
`R_{1/3}(f) · (log₂(m / τ_hi) - 1) ≤ 5000 · c`. -/
theorem randomized_discrepancy_lifting [NeZero m] [Inhabited O]
    {g : Fin m → Fin m → Bool} (hg : ∀ a c, g a c = g c a)
    {τ_hi σ η δ u q : ℝ} {r c : ℕ}
    (hP : DiscSimParams n g τ_hi σ η δ u q r)
    (hγ_pow : (9 / 10 : ℝ) ≤ ((1 - δ) * (1 - η)) ^ (100 * c + 1))
    (hpre_ne : ∀ z : Fin n → Bool, ∃ x y : Fin n → Fin m, gadgetVec g x y = z)
    (hpre_ub : ∀ z : Fin n → Bool,
      ((Finset.univ.filter fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z).card : ℝ) * (2 : ℝ) ^ n ≤
        2 * ((m : ℝ) ^ n * (m : ℝ) ^ n))
    (f : (Fin n → Bool) → O)
    (hcc : PublicCoin.ecomplexityFun (1 / 3) (fun x y => f (gadgetVec g x y)) ≤ c) :
    (QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f : ℝ) *
        (Real.logb 2 ((m : ℝ) / τ_hi) - 1) ≤ 5000 * (c : ℝ) := by
  classical
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / τ_hi) - 1 := by linarith [hP.hlog_gt]
  by_cases hc0 : c = 0
  · subst hc0
    obtain ⟨μ, hsol, hdep⟩ := PublicCoin.ecomplexity_le_iff.mp hcc
    have hrun_const : ∀ p ∈ μ.support, ∃ o, ∀ x y, p.run x y = o := by
      intro p hp
      have hpd0 : p.depth = 0 := by
        have : (p.depth : ℕ∞) ≤ 0 := (PublicCoin.depth_le_depth hp).trans hdep
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
      cases p with
      | output o => exact ⟨o, fun _ _ => rfl⟩
      | alice _ _ _ => simp [Protocol.depth_alice] at hpd0
      | bob _ _ _ => simp [Protocol.depth_bob] at hpd0
    have hconst : ∀ z : Fin n → Bool, f z = f (fun _ => false) := by
      intro z
      obtain ⟨x₀, y₀, hxy₀⟩ := hpre_ne (fun _ => false)
      obtain ⟨x₁, y₁, hxy₁⟩ := hpre_ne z
      by_contra hne
      let S₀ : Set (Protocol (Fin n → Fin m) (Fin n → Fin m) O) :=
        {p | ¬f (gadgetVec g x₀ y₀) = p.run x₀ y₀}
      let S₁ : Set (Protocol (Fin n → Fin m) (Fin n → Fin m) O) :=
        {p | ¬f (gadgetVec g x₁ y₁) = p.run x₁ y₁}
      have hcov : ∀ p ∈ μ.support, p ∈ S₀ ∨ p ∈ S₁ := by
        intro p hp
        obtain ⟨o, ho⟩ := hrun_const p hp
        by_cases h0 : f (fun _ => false) = o
        · right; change ¬f (gadgetVec g x₁ y₁) = p.run x₁ y₁; rw [ho, hxy₁, ← h0]; exact hne
        · left; change ¬f (gadgetVec g x₀ y₀) = p.run x₀ y₀; rw [ho, hxy₀]; exact h0
      have h1 : (1 : ℝ≥0∞) ≤ μ.toOuterMeasure S₀ + μ.toOuterMeasure S₁ := by
        calc (1 : ℝ≥0∞) = ∑' p, μ p := μ.tsum_coe.symm
          _ ≤ ∑' p, (S₀.indicator μ p + S₁.indicator μ p) := by
              refine tsum_le_tsum fun p => ?_
              by_cases hp : p ∈ μ.support
              · rcases hcov p hp with h0 | h1
                · simp only [Set.indicator_of_mem h0]; exact le_self_add
                · simp only [Set.indicator_of_mem h1]; exact le_add_self
              · have hp0 : μ p = 0 := by simpa [PMF.mem_support_iff] using hp
                rw [hp0]; exact bot_le
          _ = (∑' p, S₀.indicator μ p) + (∑' p, S₁.indicator μ p) := tsum_add
          _ = μ.toOuterMeasure S₀ + μ.toOuterMeasure S₁ := by
              rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      have hne_top : ∀ S : Set (Protocol (Fin n → Fin m) (Fin n → Fin m) O),
          μ.toOuterMeasure S ≠ ⊤ := fun S => by
        rw [PMF.toOuterMeasure_apply]
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∑' p, S.indicator μ p ≤ ∑' p, μ p :=
              tsum_le_tsum fun p => Set.indicator_le_self _ _ _
          _ = 1 := μ.tsum_coe
      have hne0 := hne_top S₀
      have hne1 := hne_top S₁
      have h1R : (1 : ℝ) ≤ (μ.toOuterMeasure S₀).toReal + (μ.toOuterMeasure S₁).toReal := by
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne0, hne1⟩) h1
        simpa [ENNReal.toReal_add hne0 hne1] using h
      have he0 : (μ.toOuterMeasure S₀).toReal ≤ 1 / 3 := by
        simpa [PublicCoin.errorProb, PMF.errorProb, S₀] using hsol x₀ trivial y₀ trivial
      have he1 : (μ.toOuterMeasure S₁).toReal ≤ 1 / 3 := by
        simpa [PublicCoin.errorProb, PMF.errorProb, S₁] using hsol x₁ trivial y₁ trivial
      linarith
    have hrc0 : QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f = 0 := by
      have hdt : (DecisionTree.leaf (f (fun _ => false)) : DecisionTree (Fin n) O).Computes f :=
        fun z => (hconst z).symm
      have hle : QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f ≤
          RandomizedDecisionTree.depth (StdSimplex.single (.leaf (f (fun _ => false))) :
            RandomizedDecisionTree (Fin n) O) :=
        QueryComplexity.randomizedComplexity_le_depth
          (RandomizedDecisionTree.computes_single hdt (NNReal.coe_nonneg _))
      exact Nat.le_zero.mp (by simpa using hle)
    rw [hrc0]
    simp
  · have hamp := publicCoin_amplify_one_third_to_one_fifteenth hcc
    obtain ⟨μ, hsol, hdep⟩ := PublicCoin.ecomplexity_le_iff.mp hamp
    obtain ⟨ν, hν_supp, hν_le⟩ := exists_finset_simplex_of_pmf μ (δ := 1 / 100)
      (by norm_num) (by norm_num)
    let simO : RandomizedDecisionTree (Fin n) O :=
      simplexBind ν fun p =>
        simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
          Finset.univ Finset.univ Finset.univ
    have hroot_inv : ∀ z : Fin n → Bool,
        DiscInv g τ_hi σ true (Finset.univ : Finset (Fin n)) ∅ ∅ Finset.univ Finset.univ z := by
      intro z
      refine ⟨Finset.univ_nonempty, Finset.univ_nonempty,
        isDense_univ hP.hσ0.le (hP.hστ.trans hP.hτ_hi_lt.le) Finset.univ,
        isDense_univ hP.hτ_hi0.le hP.hτ_hi_lt.le Finset.univ,
        Finset.disjoint_empty_left ∅, by simp,
        fun _ _ _ _ i hi => absurd hi (Finset.notMem_empty i),
        fun _ _ _ _ i hi => absurd hi (Finset.notMem_empty i),
        fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi⟩
    have hcost_all : ∀ z : Fin n → Bool,
        simO.expectedCost z ≤ 500 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1) := by
      intro z
      rw [RandomizedDecisionTree.expectedCost_eq_sum, sum_simplexBind]
      refine StdSimplex.sum_mul_le_of_forall_le fun p hp => ?_
      rw [← RandomizedDecisionTree.expectedCost_eq_sum]
      have hpd : p.depth ≤ 50 * c := by
        exact_mod_cast (PublicCoin.depth_le_depth (hν_supp p hp)).trans hdep
      have hpd_alt : (p.alternate true).depth ≤ 100 * c :=
        (Protocol.depth_alternate_le p true).trans (by omega)
      have hb := simDiscProtocol_expectedCost_bound hg hP (p.alternate true) true
        Finset.univ ∅ ∅ Finset.univ Finset.univ z (Protocol.alternates_alternate p true)
          (hroot_inv z)
      have hpot0 : discPotential m (Finset.univ : Finset (Fin n)) Finset.univ Finset.univ = 0 :=
        discPotential_univ m
      rw [hpot0, add_zero] at hb
      have hpdR : ((p.alternate true).depth : ℝ) ≤ 100 * (c : ℝ) := by exact_mod_cast hpd_alt
      rw [le_div_iff₀ hlog_pos]
      linarith
    have herr_all : simO.Computes (1 / 6) f := by
      intro z
      rw [RandomizedDecisionTree.errorProb_eq_sum, sum_simplexBind]
      let U := Finset.univ.filter fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z
      have hU_le : (#U : ℝ) * (2 : ℝ) ^ n ≤ 2 * ((m : ℝ) ^ n * (m : ℝ) ^ n) := hpre_ub z
      have hmn_pos : (0 : ℝ) < (m : ℝ) ^ n * (m : ℝ) ^ n := by
        have hmpos : (0 : ℝ) < m := lt_trans hP.hτ_hi0 hP.hτ_hi_lt
        positivity
      have hper : ∀ p ∈ ν.weights.support,
          (9 / 10 : ℝ) * ((m : ℝ) ^ n * (m : ℝ) ^ n) *
            (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
              Finset.univ Finset.univ Finset.univ).errorProb f z ≤
            (2 : ℝ) ^ n * (badDiscPairs g p f Finset.univ Finset.univ z : ℝ) := by
        intro p hp
        have hpd : p.depth ≤ 50 * c := by
          exact_mod_cast (PublicCoin.depth_le_depth (hν_supp p hp)).trans hdep
        have hpd_alt : (p.alternate true).depth ≤ 100 * c :=
          (Protocol.depth_alternate_le p true).trans (by omega)
        have hb := simDiscProtocol_errorProb_bound hg hP f (p.alternate true) true
          Finset.univ ∅ ∅ Finset.univ Finset.univ z
          (Protocol.alternates_alternate p true) (hroot_inv z)
        have hcardX : (#(Finset.univ : Finset (Fin n → Fin m)) : ℝ) = (m : ℝ) ^ n := by
          simp [Finset.card_univ, Fintype.card_fin]
        rw [hcardX, Finset.compl_univ, Finset.card_empty, pow_zero, mul_one] at hb
        have hγ0 : 0 ≤ (1 - δ) * (1 - η) := by nlinarith [hP.hδ1, hP.hη1]
        have hγ1 : (1 - δ) * (1 - η) ≤ 1 := by nlinarith [hP.hδ0, hP.hη0, hP.hδ1, hP.hη1]
        have hγ_le : (9 / 10 : ℝ) ≤ ((1 - δ) * (1 - η)) ^ ((p.alternate true).depth + 1) :=
          hγ_pow.trans (pow_le_pow_of_le_one hγ0 hγ1 (by omega))
        have hbad_eq : badDiscPairs g (p.alternate true) f Finset.univ Finset.univ z =
            badDiscPairs g p f Finset.univ Finset.univ z :=
          badDiscPairs_congr_run (fun x y => Protocol.run_alternate p true x y) f _ _ z
        rw [hbad_eq] at hb
        have herr_nn : 0 ≤ (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
            Finset.univ Finset.univ Finset.univ).errorProb f z :=
          RandomizedDecisionTree.errorProb_nonneg
        calc (9 / 10 : ℝ) * ((m : ℝ) ^ n * (m : ℝ) ^ n) *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
                Finset.univ Finset.univ Finset.univ).errorProb f z
            = (9 / 10 : ℝ) * (((m : ℝ) ^ n * (m : ℝ) ^ n) *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
                Finset.univ Finset.univ Finset.univ).errorProb f z) := by ring
          _ ≤ ((1 - δ) * (1 - η)) ^ ((p.alternate true).depth + 1) *
              (((m : ℝ) ^ n * (m : ℝ) ^ n) *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
                Finset.univ Finset.univ Finset.univ).errorProb f z) := by gcongr
          _ ≤ (2 : ℝ) ^ n * (badDiscPairs g p f Finset.univ Finset.univ z : ℝ) := hb
      have hsum_bad : (ν.weights.sum fun p w =>
          w * (badDiscPairs g p f Finset.univ Finset.univ z : ℝ)) ≤
          (1 / 15 : ℝ) / (99 / 100 : ℝ) * #U := by
        have hbad_eq : ∀ p : Protocol (Fin n → Fin m) (Fin n → Fin m) O,
            (badDiscPairs g p f Finset.univ Finset.univ z : ℝ) =
              ∑ xy ∈ U, if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0 := fun p =>
          (badDiscPairs_univ_eq_sum p f z).trans
            (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
        simp_rw [hbad_eq, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hper_xy : ∀ xy ∈ U,
            (∑ p ∈ ν.weights.support, ν.weights p *
              if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) ≤
              (1 / 15 : ℝ) / (99 / 100 : ℝ) := by
          intro xy hxy
          have hxy_z : gadgetVec g xy.1 xy.2 = z := (Finset.mem_filter.mp hxy).2
          have herr_μ := hsol xy.1 trivial xy.2 trivial
          have hν_le' : ∀ p, ν.weights p ≤ (μ p).toReal / (99 / 100 : ℝ) := fun p => by
            have h := hν_le p
            rwa [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num] at h
          have hsub_le : (∑ p ∈ ν.weights.support, ν.weights p *
              if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) ≤
              (∑ p ∈ ν.weights.support, ((μ p).toReal / (99 / 100 : ℝ)) *
                if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (hν_le' p) (by split_ifs <;> norm_num)
          have hpmf_le : (∑ p ∈ ν.weights.support, (μ p).toReal *
              if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) ≤
              μ.errorProb (fun x y o => f (gadgetVec g x y) = o) xy.1 xy.2 := by
            rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_apply]
            have htsum : (∑ p ∈ ν.weights.support,
                ({p : Protocol (Fin n → Fin m) (Fin n → Fin m) O |
                  ¬f (gadgetVec g xy.1 xy.2) = p.run xy.1 xy.2}).indicator μ p) ≤
                ∑' p, ({p : Protocol (Fin n → Fin m) (Fin n → Fin m) O |
                  ¬f (gadgetVec g xy.1 xy.2) = p.run xy.1 xy.2}).indicator μ p :=
              sum_le_tsum ν.weights.support
            have hne_top : (∑' p, ({p : Protocol (Fin n → Fin m) (Fin n → Fin m) O |
                  ¬f (gadgetVec g xy.1 xy.2) = p.run xy.1 xy.2}).indicator μ p) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc ∑' p, _ ≤ ∑' p, μ p :=
                    tsum_le_tsum fun p => Set.indicator_le_self _ _ _
                _ = 1 := μ.tsum_coe
            have htr := ENNReal.toReal_mono hne_top htsum
            rw [ENNReal.toReal_sum fun p _ => ne_top_of_le_ne_top (μ.apply_ne_top p)
              (Set.indicator_le_self _ _ _)] at htr
            refine le_trans (le_of_eq ?_) htr
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hxy_z]
            by_cases h : p.run xy.1 xy.2 = f z
            · simp [Set.indicator, h]
            · simp [Set.indicator, h, Ne.symm h]
          have hdiv_step : (∑ p ∈ ν.weights.support, ν.weights p *
              if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) ≤
              (∑ p ∈ ν.weights.support, (μ p).toReal *
                if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0) / (99 / 100 : ℝ) := by
            rw [Finset.sum_div]
            refine hsub_le.trans (le_of_eq (Finset.sum_congr rfl fun p _ => by ring))
          exact hdiv_step.trans
            (div_le_div_of_nonneg_right (hpmf_le.trans herr_μ) (by norm_num))
        calc _ ≤ ∑ _xy ∈ U, ((1 / 15 : ℝ) / (99 / 100 : ℝ)) := Finset.sum_le_sum hper_xy
          _ = (1 / 15 : ℝ) / (99 / 100 : ℝ) * #U := by simp [mul_comm]
      have hmul_sum : (9 / 10 : ℝ) * ((m : ℝ) ^ n * (m : ℝ) ^ n) *
          (ν.weights.sum fun p w => w *
            ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
              Finset.univ Finset.univ Finset.univ).weights.sum
              fun t u => u * if t.eval z = f z then (0 : ℝ) else 1)) ≤
          (1 / 15 : ℝ) / (99 / 100 : ℝ) * (2 * ((m : ℝ) ^ n * (m : ℝ) ^ n)) := by
        calc _ = ν.weights.sum fun p w => w * ((9 / 10 : ℝ) * ((m : ℝ) ^ n * (m : ℝ) ^ n) *
              (simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
                Finset.univ Finset.univ Finset.univ).errorProb f z) := by
              simp_rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ ν.weights.sum fun p w =>
              w * ((2 : ℝ) ^ n * (badDiscPairs g p f Finset.univ Finset.univ z : ℝ)) :=
              Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp)
                (ν.weights_nonneg p)
          _ = (2 : ℝ) ^ n * (ν.weights.sum fun p w =>
              w * (badDiscPairs g p f Finset.univ Finset.univ z : ℝ)) := by
              rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ (2 : ℝ) ^ n * ((1 / 15 : ℝ) / (99 / 100 : ℝ) * #U) :=
              mul_le_mul_of_nonneg_left hsum_bad (by positivity)
          _ = (1 / 15 : ℝ) / (99 / 100 : ℝ) * ((#U : ℝ) * (2 : ℝ) ^ n) := by ring
          _ ≤ (1 / 15 : ℝ) / (99 / 100 : ℝ) * (2 * ((m : ℝ) ^ n * (m : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left hU_le (by norm_num)
      have hdiv_mn : (9 / 10 : ℝ) *
          (ν.weights.sum fun p w => w *
            ((simDiscProtocol g τ_hi σ η hP.hτ_hi0 (p.alternate true) true
              Finset.univ Finset.univ Finset.univ).weights.sum
              fun t u => u * if t.eval z = f z then (0 : ℝ) else 1)) ≤
          2 * ((1 / 15 : ℝ) / (99 / 100 : ℝ)) :=
        le_of_mul_le_mul_right (by linarith) hmn_pos
      linarith
    let d : ℕ := Nat.floor (5000 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1))
    have hd_le : (d : ℝ) ≤ 5000 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1) :=
      Nat.floor_le (by positivity)
    have hd_gt : 5000 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1) < (d : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have herr_trunc : (1 / 6 : ℝ) +
        (500 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) / ((d : ℝ) + 1) ≤
        ((⟨1 / 3, by norm_num⟩ : ℝ≥0) : ℝ) := by
      have h10 : (500 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) / ((d : ℝ) + 1) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]
        have h10eq : 5000 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1) =
            10 * (500 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) := by ring
        linarith
      change (1 / 6 : ℝ) + _ ≤ 1 / 3
      linarith
    have hrc := randomizedComplexity_le_of_expectedCost herr_all hcost_all herr_trunc
    have hrcR : (QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f : ℝ) ≤ d := by
      exact_mod_cast hrc
    calc (QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f : ℝ) *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1)
        ≤ (d : ℝ) * (Real.logb 2 ((m : ℝ) / τ_hi) - 1) :=
          mul_le_mul_of_nonneg_right hrcR hlog_pos.le
      _ ≤ (5000 * (c : ℝ) / (Real.logb 2 ((m : ℝ) / τ_hi) - 1)) *
          (Real.logb 2 ((m : ℝ) / τ_hi) - 1) := mul_le_mul_of_nonneg_right hd_le hlog_pos.le
      _ = 5000 * (c : ℝ) := div_mul_cancel₀ _ hlog_pos.ne'

end AlternatingLifting

end CslibFrontier.Computability.Communication.Lifting
