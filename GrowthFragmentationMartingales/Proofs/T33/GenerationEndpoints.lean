/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.WeightedGeneration

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

open N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Generation zero consists of the root cell alone. -/
theorem weightedGeneration_zero (hξ : IsCellDriving c ξ ζ μ) (α w x : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    weightedGeneration hξ α w x t 0 f =
      ∫⁻ v, if 0 < cellProcess α x (ξ v []) (ζ v []) t then
        relativePower x w (cellProcess α x (ξ v []) (ζ v []) t) *
          f (cellProcess α x (ξ v []) (ζ v []) t) else 0 ∂μ := by
  have hm : Measurable (fun z => relativePower x w z * f z) :=
    (measurable_relativePower x w).mul hf
  unfold weightedGeneration
  apply lintegral_congr
  intro v
  rw [generationIntegral_eq_tsum α x t 0 hm, tsum_eq_single ([] : Ulam)]
  · simp [drivingArray, cellAt, birthTime, cell]
    rfl
  · intro u hu
    simp [hu]

/-- Summing the weighted contributions of all generations recovers the weighted population
integral, including when that integral is infinite. -/
theorem tsum_weightedGeneration (hξ : IsCellDriving c ξ ζ μ) (α w x : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∑' n, weightedGeneration hξ α w x t n f) =
      ∫⁻ v, ∑' u : Ulam, if 0 < cellAt α x (ξ v) (ζ v) u t then
        relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
        else 0 ∂μ := by
  have hm : Measurable (fun z => relativePower x w z * f z) :=
    (measurable_relativePower x w).mul hf
  have hD := measurable_drivingArray hξ
  have h (n : ℕ) : Measurable (fun v =>
      generationIntegral α x t n (fun z => relativePower x w z * f z) (drivingArray hξ v)) :=
    measurable_generationIntegral measurable_const measurable_const hD α n hm
  unfold weightedGeneration
  rw [← lintegral_tsum (fun n => (h n).aemeasurable)]
  apply lintegral_congr
  intro v
  simp_rw [generationIntegral_eq_tsum α x t _ hm]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  rw [tsum_eq_single u.length]
  · simp [drivingArray]
    rfl
  · intro n hn
    simp [Ne.symm hn]

end GrowthFragmentationMartingales.N13
