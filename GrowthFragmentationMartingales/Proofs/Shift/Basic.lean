/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Sections23
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Elementary functions and moment formulas for the shifted characteristics. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N2Shift

/-- The map sending a negative jump to the logarithm of its power transform. -/
noncomputable def jumpMap (y : ℝ) : ℝ := Real.log (1 - Real.exp y)

/-- The weighted tail used in the extended-real definition of `Psi`. -/
noncomputable def largeMoment (c : Characteristics) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy

/-- The negative-jump moment added to `Psi` in `kappa`. -/
noncomputable def negativeMoment (c : Characteristics) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy

/-- The integrand in the bounded part of `Psi`. -/
noncomputable def smallIntegrand (q y : ℝ) : ℝ :=
  Real.exp (q * y) - 1 + q * (1 - Real.exp y)

/-- The finite part of the drift after exponential tilting. -/
noncomputable def compensationDrift (c : Characteristics) (ω : ℝ) : ℝ :=
  ∫ y in Iio 0, Real.exp y * (1 - Real.exp y) ^ ω ∂c.levy

/-- The finite cutoff contribution to the drift after exponential tilting. -/
noncomputable def cutoffDrift (c : Characteristics) (ω : ℝ) : ℝ :=
  ∫ y in Iic 1, (1 - Real.exp y) * (Real.exp (ω * y) - 1) ∂c.levy

/-- The drift of the shifted characteristics. -/
noncomputable def shiftedDrift (c : Characteristics) (ω : ℝ) : ℝ :=
  c.drift + c.sigmaSq * ω - cutoffDrift c ω - compensationDrift c ω

lemma measurable_jumpMap : Measurable jumpMap := by
  unfold jumpMap
  fun_prop

lemma measurable_smallIntegrand (q : ℝ) : Measurable (smallIntegrand q) := by
  unfold smallIntegrand
  fun_prop

lemma one_sub_exp_pos {y : ℝ} (hy : y < 0) : 0 < 1 - Real.exp y := by
  have := Real.exp_lt_one_iff.mpr hy
  linarith

lemma one_sub_exp_nonneg {y : ℝ} (hy : y ≤ 0) : 0 ≤ 1 - Real.exp y := by
  have := Real.exp_le_one_iff.mpr hy
  linarith

lemma one_sub_exp_le_one {y : ℝ} (_hy : y ≤ 0) : 1 - Real.exp y ≤ 1 := by
  have := (Real.exp_pos y).le
  linarith

lemma jumpMap_neg {y : ℝ} (hy : y < 0) : jumpMap y < 0 := by
  apply Real.log_neg (one_sub_exp_pos hy)
  have := Real.exp_pos y
  linarith

lemma exp_mul_jumpMap {y : ℝ} (hy : y < 0) (q : ℝ) :
    Real.exp (q * jumpMap y) = (1 - Real.exp y) ^ q := by
  rw [Real.rpow_def_of_pos (one_sub_exp_pos hy)]
  unfold jumpMap
  rw [mul_comm]

lemma weight_jumpMap {y : ℝ} (hy : y < 0) (ω : ℝ) :
    (ENNReal.ofReal (Real.exp (ω * jumpMap y))).toReal = (1 - Real.exp y) ^ ω := by
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, exp_mul_jumpMap hy]

lemma exp_jumpMap {y : ℝ} (hy : y < 0) : Real.exp (jumpMap y) = 1 - Real.exp y := by
  exact Real.exp_log (one_sub_exp_pos hy)

lemma largeMoment_def (c : Characteristics) (q : ℝ) :
    ((largeMoment c q : ℝ≥0∞) : EReal) =
      ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy : ℝ≥0∞) : EReal) := rfl

lemma negativeMoment_def (c : Characteristics) (q : ℝ) :
    ((negativeMoment c q : ℝ≥0∞) : EReal) =
      ((∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy : ℝ≥0∞) : EReal) := rfl

lemma kappa_ne_top_iff (c : Characteristics) (q : ℝ) :
    c.kappa q ≠ ⊤ ↔ largeMoment c q ≠ ⊤ ∧ negativeMoment c q ≠ ⊤ := by
  rw [Characteristics.kappa, EReal.add_ne_top_iff_ne_top₂
    (by
      unfold Characteristics.Psi
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩)
    (EReal.coe_ennreal_ne_bot _)]
  change c.Psi q ≠ ⊤ ∧ ((negativeMoment c q : ℝ≥0∞) : EReal) ≠ ⊤ ↔ _
  rw [Characteristics.Psi, EReal.add_ne_top_iff_ne_top_right
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  simp only [largeMoment, negativeMoment, ne_eq, EReal.coe_ennreal_eq_top_iff]

lemma largeMoment_ne_top_of_kappa_ne_top {c : Characteristics} {q : ℝ}
    (hq : c.kappa q ≠ ⊤) : largeMoment c q ≠ ⊤ := ((kappa_ne_top_iff c q).mp hq).1

lemma negativeMoment_ne_top_of_kappa_ne_top {c : Characteristics} {q : ℝ}
    (hq : c.kappa q ≠ ⊤) : negativeMoment c q ≠ ⊤ := ((kappa_ne_top_iff c q).mp hq).2

lemma negativeMoment_antitone {c : Characteristics} {q r : ℝ} (hqr : q ≤ r) :
    negativeMoment c r ≤ negativeMoment c q := by
  unfold negativeMoment
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_exponent_ge (one_sub_exp_pos hy)
    (one_sub_exp_le_one hy.le) hqr

lemma negativeMoment_ne_top_of_kappa_ne_top_of_le {c : Characteristics} {q r : ℝ}
    (hq : c.kappa q ≠ ⊤) (hqr : q ≤ r) : negativeMoment c r ≠ ⊤ :=
  ne_top_of_le_ne_top (negativeMoment_ne_top_of_kappa_ne_top hq) (negativeMoment_antitone hqr)

end GrowthFragmentationMartingales.N2Shift
