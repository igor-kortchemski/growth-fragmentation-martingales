/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Identity

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

open N2Shift

/-- The exponentially tilted mother driver with killing removed. -/
noncomputable def esscherCharacteristics (c : Characteristics) (w : ℝ)
    (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + w) ≠ ⊤) : Characteristics where
  sigmaSq := c.sigmaSq
  drift := c.drift + c.sigmaSq * w - cutoffDrift c w
  levy := c.levy.withDensity (tiltWeight w)
  killing := 0
  levy_zero := by
    rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr c.levy_zero]
    simp
  lintegral_min_sq_lt_top := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltWeight w) (by fun_prop)]
    exact original_weighted_min_lt_top c hw hfin
  exists_exp_moment := by
    obtain ⟨r, hr, hR⟩ := hexp
    refine ⟨r, hr, ?_⟩
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (measurable_tiltWeight w)
      _ measurableSet_Ioi (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change (∫⁻ y in Ioi 1, tiltWeight w y * ENNReal.ofReal (Real.exp (r * y)) ∂c.levy) < ⊤
    rw [original_weighted_exp_eq c hw hr]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hR, measure_Ioi_one_lt_top c⟩

/-- The mother Esscher exponent on its finite domain. -/
theorem esscherCharacteristics_psi {c : Characteristics} {w q : ℝ} (hw : 0 < w)
    (hfin : c.kappa w ≠ ⊤) (hexp) (hq : 0 ≤ q) (hQ : c.Psi (q + w) ≠ ⊤) :
    let a := esscherCharacteristics c w hw hfin hexp
    a.Psi q ≠ ⊤ ∧ (a.Psi q).toReal = (c.Psi (q + w)).toReal - (c.Psi w).toReal := by
  let a := esscherCharacteristics c w hw hfin hexp
  have ha : largeMoment a q = weightedLargeMoment c w q := by
    unfold largeMoment weightedLargeMoment
    change (∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1)
      ∂c.levy.withDensity (tiltWeight w)) = _
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (measurable_tiltWeight w)
      _ measurableSet_Ioi (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  have hL := (psi_ne_top_iff c (q + w)).mp hQ
  have hwL := largeMoment_ne_top_of_kappa_ne_top hfin
  have hsum := weightedLargeMoment_eq c w q hq hw.le
  have haL : largeMoment a q ≠ ⊤ := by
    rw [ha]
    exact ne_top_of_le_ne_top hL (hsum ▸ le_self_add)
  refine ⟨(psi_ne_top_iff a q).mpr haL, ?_⟩
  have htail : (largeMoment c (q + w)).toReal =
      (largeMoment a q).toReal + (largeMoment c w).toReal := by
    rw [hsum, ← ha, ENNReal.toReal_add haL hwL]
  have hsmall : (∫ y in Iic 1, smallIntegrand q y ∂a.levy) =
      (∫ y in Iic 1, smallIntegrand (q + w) y ∂c.levy) -
      (∫ y in Iic 1, smallIntegrand w y ∂c.levy) + q * cutoffDrift c w := by
    change (∫ y in Iic 1, smallIntegrand q y ∂c.levy.withDensity (tiltWeight w)) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_tiltWeight w)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iic]
    simp only [smul_eq_mul, tiltWeight_toReal]
    exact weightedSmallIntegral_eq c hw hq
  rw [psi_toReal a q haL, psi_toReal c (q + w) hL, psi_toReal c w hwL, hsmall, htail]
  change -(0 : ℝ) + c.sigmaSq * q ^ 2 / 2 +
    (c.drift + c.sigmaSq * w - cutoffDrift c w) * q + _ + _ = _
  ring

end GrowthFragmentationMartingales.N13
