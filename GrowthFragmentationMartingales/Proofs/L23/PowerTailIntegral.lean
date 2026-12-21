/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N19

open N22 (expWeight)

open Classical in
/-- The weighted indicator that the log threshold lies below the value. -/
@[expose] noncomputable def logTailIndicator (r t : ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  if expWeight t < z then expWeight (r * t) else 0

theorem measurable_logTailIndicator (r : ℝ) :
    Measurable (fun x : ℝ × ℝ≥0∞ => logTailIndicator r x.1 x.2) := by
  classical
  unfold logTailIndicator
  have he : Measurable expWeight := by unfold expWeight; fun_prop
  exact ((he.comp (measurable_const.mul measurable_fst)).ite
    (measurableSet_lt (he.comp measurable_fst) measurable_snd) measurable_const)

theorem logTailIndicator_mono (r t : ℝ) : Monotone (logTailIndicator r t) := by
  intro a b hab
  by_cases ha : expWeight t < a
  · simp [logTailIndicator, ha, ha.trans_le hab]
  · simp [logTailIndicator, ha]

/-- The layer-cake identity in logarithmic coordinates for a finite nonnegative value. -/
theorem lintegral_logTailIndicator {r : ℝ} (hr : 0 < r) {z : ℝ≥0∞} (hz : z ≠ ⊤) :
    (∫⁻ t : ℝ, logTailIndicator r t z) = z ^ r / ENNReal.ofReal r := by
  by_cases hz0 : z = 0
  · simp [logTailIndicator, hz0, ENNReal.zero_rpow_of_pos hr]
  have hpos := ENNReal.toReal_pos hz0 hz
  have he (t : ℝ) : expWeight t < z ↔ t < Real.log z.toReal := by
    calc
      expWeight t < z ↔ ENNReal.ofReal (Real.exp t) < ENNReal.ofReal z.toReal := by
        rw [expWeight, ENNReal.ofReal_toReal hz]
      _ ↔ Real.exp t < z.toReal := ENNReal.ofReal_lt_ofReal_iff hpos
      _ ↔ t < Real.log z.toReal := by rw [Real.lt_log_iff_exp_lt hpos]
  have hi (t : ℝ) : logTailIndicator r t z =
      (Iio (Real.log z.toReal)).indicator (fun u => expWeight (r * u)) t := by
    by_cases ht : t < Real.log z.toReal
    · simp [logTailIndicator, ht, (he t).mpr ht]
    · simp [logTailIndicator, ht, mt (he t).mp ht]
  simp_rw [hi]
  rw [lintegral_indicator measurableSet_Iio, restrict_Iio_eq_restrict_Iic]
  unfold expWeight
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Iic hr _) (ae_of_all _ fun _ => Real.exp_nonneg _),
    integral_exp_mul_Iic hr]
  conv_rhs => rw [← ENNReal.ofReal_toReal hz, ENNReal.ofReal_rpow_of_pos hpos,
    Real.rpow_def_of_pos hpos, ← ENNReal.ofReal_div_of_pos hr, mul_comm (Real.log z.toReal) r]

/-- Integrate a difference through the log threshold before integrating over the
underlying random variable. The common subtracted log tail must be finite at every
threshold and have finite log integral almost surely. -/
theorem lintegral_logTail_defect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {r : ℝ} (hr : 0 < r) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (hZfin : ∀ᵐ w ∂μ, Z w ≠ ⊤)
    {f : ℝ → Ω → ℝ≥0∞} (hf : Measurable (fun x : ℝ × Ω => f x.1 x.2))
    (hle : ∀ t w, logTailIndicator r t (Z w) ≤ f t w)
    (hfin : ∀ t, (∫⁻ w, logTailIndicator r t (Z w) ∂μ) ≠ ⊤) :
    (∫⁻ t : ℝ, ((∫⁻ w, f t w ∂μ) - ∫⁻ w, logTailIndicator r t (Z w) ∂μ)) =
      ∫⁻ w, ((∫⁻ t : ℝ, f t w) - Z w ^ r / ENNReal.ofReal r) ∂μ := by
  have hg : Measurable (fun x : ℝ × Ω => logTailIndicator r x.1 (Z x.2)) :=
    (measurable_logTailIndicator r).comp (measurable_fst.prodMk (hZ.comp measurable_snd))
  have hs (t : ℝ) :
      ((∫⁻ w, f t w ∂μ) - ∫⁻ w, logTailIndicator r t (Z w) ∂μ) =
        ∫⁻ w, (f t w - logTailIndicator r t (Z w)) ∂μ :=
    (lintegral_sub (hg.comp (measurable_const.prodMk measurable_id)) (hfin t)
      (ae_of_all _ (hle t))).symm
  simp_rw [hs]
  rw [lintegral_lintegral_swap (hf.sub hg).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hZfin] with w hw
  have hg' : Measurable (fun t => logTailIndicator r t (Z w)) :=
    hg.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_sub (μ := volume) hg'
    (by rw [lintegral_logTailIndicator hr hw, div_eq_mul_inv]
        exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hr.le hw).ne (by simp [hr]))
    (ae_of_all _ fun t => hle t w), lintegral_logTailIndicator hr hw]

end GrowthFragmentationMartingales.N19
