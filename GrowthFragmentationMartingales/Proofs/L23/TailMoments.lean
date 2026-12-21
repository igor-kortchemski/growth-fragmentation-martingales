/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.IntegratedDefect

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N22 (expWeight weightedLogTail)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W V : Ω → ℝ≥0∞}

/-- On the log scale multiplying the variable by `exp a` shifts the threshold
by `a` and multiplies the weighted tail by `exp (r * a)`. -/
theorem tendsto_weightedLogTail_map_scale (hW : AEMeasurable W μ) (hV : AEMeasurable V μ)
    {r a C : ℝ} (he : V =ᵐ[μ] fun w => expWeight a * W w)
    (hlim : Tendsto (fun t => (weightedLogTail (μ.map W) r t).toReal) atTop (𝓝 C)) :
    Tendsto (fun t => (weightedLogTail (μ.map V) r t).toReal) atTop
      (𝓝 (Real.exp (r * a) * C)) := by
  have ht : Tendsto (fun t : ℝ => t - a) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  refine ((hlim.comp ht).const_mul (Real.exp (r * a))).congr fun t => ?_
  have hA0 : expWeight a ≠ 0 := by simp [expWeight, Real.exp_pos]
  have hAt : expWeight a ≠ ⊤ := ENNReal.ofReal_ne_top
  have heA : expWeight a * expWeight (t - a) = expWeight t := by
    simp only [expWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_sub_cancel]
  have hm : μ {w | expWeight t < V w} = μ {w | expWeight (t - a) < W w} := by
    apply measure_congr
    filter_upwards [he] with w hw
    apply propext
    rw [hw, ← heA, ENNReal.mul_lt_mul_iff_right hA0 hAt]
  simp only [Function.comp_apply, weightedLogTail, ENNReal.toReal_mul, expWeight,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [← mul_assoc, ← Real.exp_add]
  have hh : r * a + r * (t - a) = r * t := by ring
  rw [hh]
  congr 2
  rw [Measure.map_apply_of_aemeasurable hW measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hV measurableSet_Ioi]
  exact hm.symm

/-- Conversion from a weighted logarithmic tail limit to the survival ratio
for positive real thresholds. -/
theorem tendsto_survival_ratio_of_map (hW : AEMeasurable W μ) {r C : ℝ}
    (h : Tendsto (fun t => (weightedLogTail (μ.map W) r t).toReal) atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => (μ {w | ENNReal.ofReal t < W w}).toReal / t ^ (-r)) atTop (𝓝 C) := by
  refine (h.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change (weightedLogTail (μ.map W) r (Real.log t)).toReal = _
  rw [weightedLogTail, ENNReal.toReal_mul, expWeight, expWeight, Real.exp_log ht,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm r (Real.log t), ← Real.rpow_def_of_pos ht,
    Real.rpow_neg ht.le, div_inv_eq_mul, mul_comm, Measure.map_apply_of_aemeasurable hW measurableSet_Ioi]
  rfl

/-- A positive asymptotic constant forces divergence of the critical moment. -/
theorem lintegral_rpow_eq_top_of_positive_logTail {D : Measure ℝ≥0∞} [IsFiniteMeasure D]
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hlim : Tendsto (fun t => (weightedLogTail D r t).toReal) atTop (𝓝 C)) :
    (∫⁻ y, y ^ r ∂D) = ⊤ := by
  by_contra hf
  have hfin : ∀ᵐ y ∂D, y ≠ ⊤ := by
    filter_upwards [ae_lt_top (measurable_id.pow_const r) hf] with y hy hy'
    change y ^ r < ⊤ at hy
    rw [hy', ENNReal.top_rpow_of_pos hr] at hy
    exact (lt_irrefl _ hy)
  have he (t : ℝ) : weightedLogTail D r t = ∫⁻ y, logTailIndicator r t y ∂D :=
    (lintegral_logTailIndicator_eq_mul_measure (μ := D) (Y := id) measurable_id.aemeasurable).symm
  have htail : (∫⁻ t, weightedLogTail D r t) ≠ ⊤ := by
    simp_rw [he]
    rw [lintegral_lintegral_swap (measurable_logTailIndicator r).aemeasurable,
      lintegral_congr_ae (hfin.mono fun y hy => lintegral_logTailIndicator hr hy)]
    simp only [div_eq_mul_inv]
    have hm : Measurable (fun y : ℝ≥0∞ => y ^ r) := measurable_id.pow_const r
    rw [lintegral_mul_const _ hm]
    exact ENNReal.mul_ne_top hf (ENNReal.inv_ne_top.mpr (by simp [hr]))
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hlim.eventually (Ioi_mem_nhds (half_lt_self hC)))
  have hh : (∫⁻ t in Ioi a, ENNReal.ofReal (C / 2)) ≤ ∫⁻ t, weightedLogTail D r t := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    exact (ENNReal.ofReal_le_ofReal (show C / 2 ≤ _ from (ha t ht.le).le)).trans
      ENNReal.ofReal_toReal_le
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi,
    ENNReal.mul_top (by simp [div_pos hC (by norm_num : (0 : ℝ) < 2)])] at hh
  exact htail (top_le_iff.mp hh)

end GrowthFragmentationMartingales.N19
