/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Order.Monotone

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

private theorem toReal_le_of_le_add_mul_rpow {X A B : ℝ≥0∞}
    (hX : X ≠ ⊤) (hA : A ≠ ⊤) (hB : B ≠ ⊤) {p : ℝ} (hp : 1 < p)
    (h : X ≤ A + B * X ^ (1 - p⁻¹)) :
    X.toReal ≤ max (2 * A.toReal) ((2 * B.toReal) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hA, ENNReal.mul_ne_top hB (ENNReal.rpow_lt_top_of_nonneg hθ hX).ne⟩) h
  rw [ENNReal.toReal_add hA (ENNReal.mul_ne_top hB (ENNReal.rpow_lt_top_of_nonneg hθ hX).ne),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  by_contra! hbad
  have h₁ := (le_max_left _ _).trans_lt hbad
  have h₂ := (le_max_right _ _).trans_lt hbad
  have hX0 : 0 < X.toReal := by linarith [A.toReal_nonneg]
  have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ (2 * B.toReal) ^ p) h₂
    (inv_pos.mpr hp0)
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * B.toReal), mul_inv_cancel₀ hp0.ne',
    Real.rpow_one] at hroot
  have hmul := mul_lt_mul_of_pos_right hroot (Real.rpow_pos_of_pos hX0 (1 - p⁻¹))
  rw [← Real.rpow_add hX0, show p⁻¹ + (1 - p⁻¹) = 1 by ring, Real.rpow_one] at hmul
  linarith

/-- A uniform capped estimate with a lower-power cross term gives the full moment. -/
theorem lintegral_rpow_lt_top_of_capped_estimates {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y Z : Ω → ℝ≥0∞}
    (hY : Measurable Y) (hZ : Measurable Z) {p : ℝ} (hp : 1 < p)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hZm : (∫⁻ w, Z w ^ p ∂μ) ≠ ⊤)
    (hcap : ∀ K : ℝ≥0, (∫⁻ w, min (Y w) K ^ p ∂μ) ≤
      A + B * ∫⁻ w, min (Y w) K ^ (p - 1) * Z w ∂μ) :
    (∫⁻ w, Y w ^ p ∂μ) < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  let D := B * (∫⁻ w, Z w ^ p ∂μ) ^ p⁻¹
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hB
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp0.le) hZm).ne
  let M := ENNReal.ofReal (max (2 * A.toReal) ((2 * D.toReal) ^ p))
  have hbound (K : ℝ≥0) : (∫⁻ w, min (Y w) K ^ p ∂μ) ≤ M := by
    let V (w : Ω) : ℝ≥0∞ := min (Y w) K
    have hm : Measurable V := hY.min measurable_const
    have hfin : (∫⁻ w, V w ^ p ∂μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun w =>
        ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top).ne
        (measure_ne_top μ _)
    have hpoint (w : Ω) :
        (V w ^ p) ^ (1 - p⁻¹) * (Z w ^ p) ^ p⁻¹ = V w ^ (p - 1) * Z w := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne',
        ENNReal.rpow_one, mul_sub, mul_one, mul_inv_cancel₀ hp0.ne']
    have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hm.pow_const p).aemeasurable
      (hZ.pow_const p).aemeasurable hθ (inv_nonneg.mpr hp0.le) (sub_add_cancel 1 p⁻¹)
    simp_rw [hpoint] at hh
    have hh' : (∫⁻ w, V w ^ p ∂μ) ≤ A + D * (∫⁻ w, V w ^ p ∂μ) ^ (1 - p⁻¹) := by
      refine (hcap K).trans ?_
      dsimp [D]
      rw [mul_right_comm B, mul_assoc]
      gcongr
    have hb := toReal_le_of_le_add_mul_rpow hfin hA hD hp hh'
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hb
  have hsup (w : Ω) : Y w ^ p = ⨆ n : ℕ, (min (Y w) (n : ℝ≥0∞)) ^ p := by
    let f (z : ℝ≥0∞) := (min (Y w) z) ^ p
    have hm : Monotone f := fun _ _ hab => ENNReal.rpow_le_rpow (min_le_min_left _ hab) hp0.le
    have hc : Continuous f := ENNReal.continuous_rpow_const.comp (continuous_const.min continuous_id)
    have hbot : f ⊥ = ⊥ := by simp [f, ENNReal.zero_rpow_of_pos hp0]
    simpa only [f, ENNReal.iSup_natCast, min_eq_left le_top] using
      (Monotone.map_iSup_of_continuousAt (g := fun n : ℕ => (n : ℝ≥0∞)) hc.continuousAt hm hbot)
  simp_rw [hsup]
  rw [lintegral_iSup (fun _ => (hY.min measurable_const).pow_const _) (fun _ _ hnm w =>
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hnm)) hp0.le)]
  have hh (n : ℕ) : (∫⁻ w, min (Y w) (n : ℝ≥0∞) ^ p ∂μ) ≤ M := by
    exact_mod_cast hbound (n : ℝ≥0)
  exact (iSup_le hh).trans_lt ENNReal.ofReal_lt_top

end GrowthFragmentationMartingales.N19
