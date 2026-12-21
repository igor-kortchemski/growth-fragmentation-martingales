/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.Generations

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.C67

open N5
open N6 (initialSize)

private def jumpPredecessors (f : Path) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | negJump f t < negJump f s ∨ (negJump f s = negJump f t ∧ t < s)}

private theorem negJump_eventTime_eq {α β x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < l) :
    negJump (cellProcess α x y l) (eventTime α x y s) =
      negJump (cellProcess β x y l) (eventTime β x y s) := by
  rw [negJump_eventTime hy hx hs0 hs, negJump_eventTime hy hx hs0 hs]

private theorem predecessors_eventTime_encard {α β x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < l)
    (hj : signedJump y s < 0) :
    (jumpPredecessors (cellProcess α x y l) (eventTime α x y s)).encard =
      (jumpPredecessors (cellProcess β x y l) (eventTime β x y s)).encard := by
  let D (a : ℝ) := jumpPredecessors (cellProcess a x y l) (eventTime a x y s)
  let A (a : ℝ) : Set ℝ≥0 := {r | 0 < r ∧ (r : ℝ≥0∞) < l ∧ eventTime a x y r ∈ D a}
  have hcount (a : ℝ) : (A a).encard = (D a).encard := by
    let f : A a → D a := fun r => ⟨eventTime a x y r, r.2.2.2⟩
    apply Set.encard_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro r v heq
      exact Subtype.ext ((eventTime_strictMono hy hx).injective (congrArg Subtype.val heq))
    · intro t
      have hpos := (negJump_eventTime_pos_iff (α := a) hy hx hs0 hs).mpr hj
      have htpos : 0 < negJump (cellProcess a x y l) t := by
        rcases t.2 with ht | ⟨he, _⟩
        · exact hpos.trans ht
        · exact he.symm ▸ hpos
      have ht0 : 0 < t.val := by
        by_contra! h
        have hzero : t.val = 0 := le_antisymm h bot_le
        simp only [hzero, N6.negJump_zero, lt_irrefl] at htpos
      obtain ⟨r, hr0, hr, _, he⟩ := exists_eventTime_of_negJump_pos hy hx ht0 htpos
      have hm : r ∈ A a := ⟨hr0, hr, he.symm ▸ t.2⟩
      exact ⟨⟨r, hm⟩, Subtype.ext he⟩
  have hsets : A α = A β := by
    ext r
    change (0 < r ∧ (r : ℝ≥0∞) < l ∧ eventTime α x y r ∈ D α) ↔
      (0 < r ∧ (r : ℝ≥0∞) < l ∧ eventTime β x y r ∈ D β)
    by_cases hr0 : 0 < r
    · by_cases hr : (r : ℝ≥0∞) < l
      · simp only [hr0, hr, true_and, D, jumpPredecessors, mem_ofPred_eq,
          negJump_eventTime_eq (α := α) (β := β) hy hx hr0 hr,
          negJump_eventTime_eq (α := α) (β := β) hy hx hs0 hs,
          (eventTime_strictMono (α := α) hy hx).lt_iff_lt,
          (eventTime_strictMono (α := β) hy hx).lt_iff_lt]
      · simp [hr]
    · simp [hr0]
  exact (hcount α).symm.trans ((congrArg Set.encard hsets).trans (hcount β))

private theorem exists_rank_transfer {α β x : ℝ} {y : Path} {l : ℝ≥0∞} {j : ℕ}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0}
    (ht : IsRankedNegJump (cellProcess α x y l) j t) :
    ∃ r, IsRankedNegJump (cellProcess β x y l) j r ∧
      negJump (cellProcess α x y l) t = negJump (cellProcess β x y l) r := by
  have ht0 : 0 < t := by
    by_contra! h
    have hz : t = 0 := le_antisymm h bot_le
    have hp := ht.1
    simp only [hz, N6.negJump_zero, lt_irrefl] at hp
  obtain ⟨s, hs0, hs, hj, rfl⟩ := exists_eventTime_of_negJump_pos hy hx ht0 ht.1
  have hcard := predecessors_eventTime_encard (α := α) (β := β) hy hx hs0 hs hj
  refine ⟨eventTime β x y s, ⟨(negJump_eventTime_pos_iff hy hx hs0 hs).mpr hj, ?_⟩,
    negJump_eventTime_eq hy hx hs0 hs⟩
  exact hcard.symm.trans ht.2

/-- Lamperti's clock preserves the ranked daughter sizes, including the time
order among ties. -/
theorem negJumpSize_index_eq {α β x : ℝ} {y : Path} {l : ℝ≥0∞} (hy : IsCadlag y) (j : ℕ) :
    negJumpSize (cellProcess α x y l) j = negJumpSize (cellProcess β x y l) j := by
  classical
  by_cases hx : 0 < x
  · by_cases h : ∃ t, IsRankedNegJump (cellProcess α x y l) j t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨r, hr, he⟩ := exists_rank_transfer (β := β) hy hx ht
      simpa only [N6.negJumpSize_of_rank ht, N6.negJumpSize_of_rank hr] using he
    · have h' : ¬∃ r, IsRankedNegJump (cellProcess β x y l) j r := by
        rintro ⟨r, hr⟩
        obtain ⟨t, ht, _⟩ := exists_rank_transfer (β := α) hy hx hr
        exact h ⟨t, ht⟩
      simp only [negJumpSize, ite_eq_right h, ite_eq_right h']
  · have hz (a : ℝ) : cellProcess a x y l = 0 := by ext t; simp [cellProcess, hx]
    rw [hz α, hz β]

theorem initialSize_index_eq {α β x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) :
    initialSize α x y l u = initialSize β x y l u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    have hcell (a : ℝ) : cell a x y l u = cellProcess a (initialSize a x y l u) (y u) (l u) := by
      cases u <;> rfl
    change negJumpSize (cell α x y l u) j = negJumpSize (cell β x y l u) j
    rw [hcell α, hcell β, ih]
    exact negJumpSize_index_eq (hy u) j

theorem ae_genLimit_index_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α β x q : ℝ) :
    (fun w => genLimit α x (ξ w) (ζ w) q) =ᵐ[μ] fun w => genLimit β x (ξ w) (ζ w) q := by
  have hgen (a : ℝ) := ae_all_iff.mpr (N19.ae_genSum_eq_genBirthSum h a x q)
  filter_upwards [hgen α, hgen β] with w hα hβ
  unfold genLimit genMartingale
  congr 1
  funext n
  rw [hα (n + 1), hβ (n + 1)]
  unfold N19.genBirthSum
  apply tsum_congr
  intro u
  unfold N19.birthWeight
  rw [initialSize_index_eq (fun v => (h.isDriver v).cadlag w)]

end GrowthFragmentationMartingales.C67
