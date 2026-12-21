/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SegmentKernel
public import Mathlib.Probability.Kernel.Composition.Prod

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace GrowthFragmentationMartingales.N21

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private noncomputable def revealSelected (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    (p : ℝ × (Ω × ℕ)) : TagSegment :=
  birthSegment α p.1 (N4.driverPath hξ p.2.1, ζ p.2.1) p.2.2

private theorem measurable_revealSelected (hξ : IsDriver c ξ ζ μ) (α : ℝ) :
    Measurable (revealSelected hξ α) := by
  let input (p : ℝ × (Ω × ℕ)) : (ℝ × N6.KilledDriver) × ℕ :=
    ((p.1, (N4.driverPath hξ p.2.1, ζ p.2.1)), p.2.2)
  have hd : Measurable (fun v : Ω => (N4.driverPath hξ v, ζ v)) :=
    (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hi : Measurable input :=
    (measurable_fst.prodMk (hd.comp measurable_snd.fst)).prodMk measurable_snd.snd
  let segment (p : (ℝ × N6.KilledDriver) × ℕ) := birthSegment α p.1.1 p.1.2 p.2
  have hs : Measurable segment := measurable_birthSegment α
  change Measurable (segment ∘ input)
  exact hs.comp hi

/-- The probability transition on physical segments, given the mass at the
start of the segment. -/
noncomputable def segmentTransition (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {w : ℝ} (hw : c.IsRoot w) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) : Kernel ℝ TagSegment :=
  let := N20.isMarkovKernel_daughterSelectionKernel hξ α hw hneg
  (Kernel.id ×ₖ N20.daughterSelectionKernel hξ α w).map (revealSelected hξ α)

theorem isMarkovKernel_segmentTransition (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {w : ℝ} (hw : c.IsRoot w) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsMarkovKernel (segmentTransition hξ α hw hneg) := by
  let := N20.isMarkovKernel_daughterSelectionKernel hξ α hw hneg
  unfold segmentTransition
  exact Kernel.IsMarkovKernel.map _ (measurable_revealSelected hξ α)

theorem lintegral_segmentTransition (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {w : ℝ} (hw : c.IsRoot w) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s, F s ∂segmentTransition hξ α hw hneg x) =
      ∫⁻ p, F (birthSegment α x (N4.driverPath hξ p.1, ζ p.1) p.2)
        ∂N20.daughterSelectionKernel hξ α w x := by
  let := N20.isMarkovKernel_daughterSelectionKernel hξ α hw hneg
  unfold segmentTransition
  rw [Kernel.lintegral_map _ (measurable_revealSelected hξ α) x hF]
  exact Kernel.lintegral_id_prod (hF.comp (measurable_revealSelected hξ α)) _ _

end GrowthFragmentationMartingales.N21
