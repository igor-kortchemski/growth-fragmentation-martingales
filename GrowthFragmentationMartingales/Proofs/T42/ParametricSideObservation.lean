/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- All cell paths depend measurably on the starting mass and the driver
samples jointly. -/
theorem measurable_cellArray_param {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α : ℝ) :
    Measurable (fun p : ℝ × Ω => cell α p.1 (ξ p.2) (ζ p.2)) := by
  have he (p : ℝ × Ω) (u : Ulam) :
      cell α p.1 (ξ p.2) (ζ p.2) u =
        cellProcess α (N6.initialSize α p.1 (ξ p.2) (ζ p.2) u) (ξ p.2 u) (ζ p.2 u) := by
    cases u <;> rfl
  have hy (u : Ulam) : Measurable (fun p : ℝ × Ω => N4.driverPath (h.isDriver u) p.2) :=
    (N4.measurable_driverPath (h.isDriver u)).comp measurable_snd
  have hζ (u : Ulam) : Measurable (fun p : ℝ × Ω => ζ p.2 u) :=
    (h.isDriver u).measurable_lifetime.comp measurable_snd
  have hz (u : Ulam) : Measurable (fun p : ℝ × Ω => N6.initialSize α p.1 (ξ p.2) (ζ p.2) u) := by
    induction u with
    | nil => exact measurable_fst
    | cons j u ih =>
      simp only [N6.initialSize, he _ u]
      exact (N6.measurable_ranked_cellProcess ih (hy u) (hζ u) α j).2
  apply Measurable.of_eval
  intro u
  apply Measurable.of_eval
  intro t
  change Measurable (fun p : ℝ × Ω => cell α p.1 (ξ p.2) (ζ p.2) u t)
  simp only [he]
  exact N6.measurable_cellProcess_eval (hz u) (hy u) (hζ u) measurable_const α

/-- Given any initial mass as an input, the continuation test can use one
measurable observation of segments and side populations. -/
theorem exists_taggedSegmentSide_param {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α : ℝ) :
    ∃ A : ℝ × (Ω × (ℕ → ℕ)) → ((ℕ → TagSegment) × ((ℕ × ℕ) → ((ℝ≥0 → Measure ℝ) × ℝ))),
      Measurable A ∧ ∀ x w ℓ, (∀ n, birthTime α x (ξ w) (ζ w) (leafAncestor ℓ n) ≠ ⊤) →
      A (x, w, ℓ) = (taggedSegment α x (ξ w) (ζ w) ℓ, fun l =>
        (sideFamily α x (ξ w) (ζ w) ℓ l.1 l.2,
          labelJumpSize α x (ξ w) (ζ w) ℓ l.1 l.2)) := by
  obtain ⟨B, hB, hBe⟩ := exists_taggedSegment_observation α
  choose D hD hDe using fun l : ℕ × ℕ => exists_sideFamily_observation α l.1 l.2
  let W (p : ℝ × (Ω × (ℕ → ℕ))) : TaggedCells := (cell α p.1 (ξ p.2.1) (ζ p.2.1), p.2.2)
  have hW : Measurable W :=
    ((measurable_cellArray_param h α).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd
  refine ⟨fun p => (B (W p), fun l => D l (W p)),
    (hB.comp hW).prodMk (Measurable.of_eval fun l => (hD l).comp hW), ?_⟩
  intro x w ℓ ht
  exact Prod.ext (hBe x (ξ w) (ζ w) ℓ (fun u => (h.isDriver u).cadlag w))
    (funext fun l => hDe l x (ξ w) (ζ w) ℓ (fun u => (h.isDriver u).cadlag w) (ht (l.1 + 1)))

end GrowthFragmentationMartingales.N21
