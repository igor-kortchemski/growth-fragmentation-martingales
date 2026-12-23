/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Proofs.P22.LevyMoments
public import GrowthFragmentationMartingales.Proofs.Shift.Measures

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N13

open N2Shift

/-- The image of the mother's negative jumps under `jumpMap`, weighted by `e^{w z}` in the
image coordinate `z` (the daughter's relative size raised to the power `w`). -/
noncomputable def daughterLevy (c : Characteristics) (w : ℝ) : Measure ℝ :=
  ((c.levy.restrict (Iio 0)).map jumpMap).withDensity
    (fun z => ENNReal.ofReal (Real.exp (w * z)))

/-- The daughter mark integral in terms of the original mother jump. -/
theorem lintegral_daughterLevy (c : Characteristics) (w : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂daughterLevy c w) =
      ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ w) * F (jumpMap y) ∂c.levy := by
  have hw : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (w * z))) := by fun_prop
  rw [daughterLevy, lintegral_withDensity_eq_lintegral_mul _ hw hF,
    lintegral_map (hw.mul hF) measurable_jumpMap]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
  simp only [Pi.mul_apply, exp_mul_jumpMap hy]

/-- The marked Lévy measure has the exponential moments used in `IsMarkedDriver`. -/
theorem lintegral_daughterLevy_exp (c : Characteristics) (w q : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂daughterLevy c w) =
      c.daughterIntegral (q + w) := by
  rw [lintegral_daughterLevy c w (by fun_prop), Characteristics.daughterIntegral]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
  rw [exp_mul_jumpMap hy, ← ENNReal.ofReal_mul (Real.rpow_nonneg (one_sub_exp_pos hy).le _),
    ← Real.rpow_add (one_sub_exp_pos hy), add_comm w q]

theorem daughterLevy_univ (c : Characteristics) (w : ℝ) :
    daughterLevy c w univ = c.daughterIntegral w := by
  simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul, zero_add]
    using lintegral_daughterLevy_exp c w 0

/-- The root equation determines the rate of the switches. -/
theorem daughterLevy_rate {c : Characteristics} {w : ℝ} (hroot : c.IsRoot w) :
    daughterLevy c w univ = ENNReal.ofReal (-(c.Psi w).toReal) := by
  obtain ⟨_, hfin, he⟩ := N5.root_negativeMoment hroot
  rw [daughterLevy_univ, show c.daughterIntegral w = negativeMoment c w from rfl, he,
    neg_neg, ENNReal.ofReal_toReal hfin]

/-- At a root, negative jumps give a strictly positive and finite switch rate. -/
theorem daughterLevy_rate_pos_lt_top {c : Characteristics} {w : ℝ} (hroot : c.IsRoot w)
    (hneg : c.levy (Iio 0) ≠ 0) :
    0 < daughterLevy c w univ ∧ daughterLevy c w univ < ⊤ := by
  rw [daughterLevy_rate hroot]
  exact ⟨ENNReal.ofReal_pos.mpr (neg_pos.mpr (N5.root_psi_toReal_neg hroot hneg)),
    ENNReal.ofReal_lt_top⟩

theorem tiltedLevy_eq_add_daughterLevy (c : Characteristics) (w : ℝ) :
    tiltedLevy c w =
      c.levy.withDensity (fun z => ENNReal.ofReal (Real.exp (w * z))) + daughterLevy c w := by
  rw [tiltedLevy, withDensity_add_measure]
  rfl

end GrowthFragmentationMartingales.N13
