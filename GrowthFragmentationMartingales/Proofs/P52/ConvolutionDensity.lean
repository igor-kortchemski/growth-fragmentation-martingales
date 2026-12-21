/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ConvolutionMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

/-- The nonnegative logarithmic Beta kernel extended by zero to nonpositive inputs. -/
noncomputable def logWeight (a b : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (betaLogKernel a b t))

theorem measurable_logWeight (a b : ℝ) : Measurable (logWeight a b) := by
  apply Measurable.indicator _ measurableSet_Ioi
  unfold betaLogKernel
  fun_prop

private theorem betaLogMeasure_eq (a b : ℝ) :
    betaLogMeasure a b = volume.withDensity (logWeight a b) := by
  rw [betaLogMeasure, logWeight, withDensity_indicator measurableSet_Ioi]

/-- Tonelli's formula for the bilateral convolution density of the two logarithmic Beta kernels. -/
theorem hyperConvolution_eq_density {β γ h : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    hyperConvolution β γ h = (volume : Measure ℝ).withDensity
      (fun y => ∫⁻ t, logWeight γ (1 - γ) t * logWeight (β + h) (1 - h) (t - y)) := by
  let L := logWeight γ (1 - γ)
  let R := logWeight (β + h) (1 - h)
  have hL : Measurable L := measurable_logWeight _ _
  have hR : Measurable R := measurable_logWeight _ _
  let _ := finite_betaLogMeasure hγ.1 (sub_pos.mpr hγ.2)
  let _ := finite_betaLogMeasure (add_pos hβ hh.1) (sub_pos.mpr hh.2)
  have hsub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  ext s hs
  rw [hyperConvolution, Measure.map_apply hsub hs, withDensity_apply _ hs]
  let g (y : ℝ) := s.indicator (fun _ => (1 : ℝ≥0∞)) y
  have hg : Measurable g := measurable_const.indicator hs
  have hG : Measurable (fun p : ℝ × ℝ => g (p.1 - p.2)) := hg.comp hsub
  have htest :
      (∫⁻ p, g (p.1 - p.2) ∂(betaLogMeasure γ (1 - γ)).prod (betaLogMeasure (β + h) (1 - h))) =
        ((betaLogMeasure γ (1 - γ)).prod (betaLogMeasure (β + h) (1 - h)))
          ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s) := by
    unfold g
    rw [lintegral_indicator_const_comp hsub hs, one_mul]
  rw [← htest]
  rw [lintegral_prod _ hG.aemeasurable, betaLogMeasure_eq γ, betaLogMeasure_eq (β + h)]
  change (∫⁻ t, ∫⁻ u, g (t - u) ∂volume.withDensity R ∂volume.withDensity L) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hL (hG.lintegral_prod_right')]
  have hchange (t : ℝ) : (∫⁻ u, g (t - u) ∂volume.withDensity R) =
      ∫⁻ y, R (t - y) * g y := by
    have hg' : Measurable (fun u : ℝ => g (t - u)) := hg.comp (measurable_const.sub measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hR hg']
    have hm : Measurable (fun y => R (t - y) * g y) :=
      (hR.comp (measurable_const.sub measurable_id)).mul hg
    have hmp := ((volume : Measure ℝ).measurePreserving_sub_left t).lintegral_comp hm
    change (∫⁻ u, R (t - (t - u)) * g (t - u) ∂(volume : Measure ℝ)) =
      (∫⁻ y, R (t - y) * g y ∂(volume : Measure ℝ)) at hmp
    simp only [sub_sub_cancel] at hmp
    simpa only [Pi.mul_apply] using hmp
  have hreorder :
      (∫⁻ t, L t * ∫⁻ y, R (t - y) * g y) = ∫⁻ t, ∫⁻ y, L t * (R (t - y) * g y) := by
    apply lintegral_congr
    intro t
    have hm : Measurable (fun y => R (t - y) * g y) :=
      (hR.comp (measurable_const.sub measurable_id)).mul hg
    rw [lintegral_const_mul _ hm]
  simp only [Pi.mul_apply, hchange, hreorder]
  rw [lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := volume)
    ((hL.comp measurable_fst).mul ((hR.comp hsub).mul (hg.comp measurable_snd))).aemeasurable]
  have he (y : ℝ) : (∫⁻ t, L t * (R (t - y) * g y)) =
      g y * ∫⁻ t, L t * R (t - y) := by
    have hm : Measurable (fun t => L t * R (t - y)) :=
      hL.mul (hR.comp (measurable_id.sub_const y))
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro t
    ac_rfl
  simp only [he]
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s <;> simp [g, hy, L, R]

end GrowthFragmentationMartingales.P52
