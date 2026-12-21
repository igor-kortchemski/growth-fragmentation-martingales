/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRenewal
public import GrowthFragmentationMartingales.Proofs.S42.EntranceAssembly
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.Area.Nonexplosion
public import GrowthFragmentationMartingales.Proofs.Area.TerminalLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

open N6 N26 N28

/-- Homogeneous population power of a canonical array. -/
noncomputable def reflectionMass (q x : ℝ) (t : ℝ≥0) (D : DrivingArray) : ℝ≥0∞ :=
  popSum 0 x (fun u => (D u).1.1) (fun u => (D u).2) q t

theorem measurable_reflectionMass (q : ℝ) :
    Measurable (fun p : ℝ × ℝ≥0 × DrivingArray => reflectionMass q p.1 p.2.1 p.2.2) :=
  measurable_popSum_array 0 q

/-- The factor by which a homogeneous initial size scales population power.
Zero size gives zero power. -/
noncomputable def reflectionPower (q x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (x ^ q) else 0

theorem measurable_reflectionPower (q : ℝ) : Measurable (reflectionPower q) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

theorem reflectionMass_scale (q x : ℝ) (t : ℝ≥0) (D : DrivingArray) :
    reflectionMass q x t D = reflectionPower q x * reflectionMass q 1 t D := by
  classical
  by_cases hx : 0 < x
  · rw [reflectionPower, ite_eq_left hx, reflectionMass, reflectionMass, popSum, popSum,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    have hh := cellAt_scale 0 hx 1 (fun u => (D u).1.1) (fun u => (D u).2) u t
    simp only [mul_one, Real.rpow_zero, Real.toNNReal_one, one_mul] at hh
    rw [hh]
    by_cases hz : 0 < cellAt 0 1 (fun u => (D u).1.1) (fun u => (D u).2) u t
    · rw [ite_eq_left hz, ite_eq_left (mul_pos hx hz), Real.mul_rpow hx.le hz.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    · rw [ite_eq_right hz, ite_eq_right (fun h => hz ((mul_pos_iff_of_pos_left hx).mp h)), mul_zero]
  · rw [reflectionPower, ite_eq_right hx, zero_mul, reflectionMass]
    exact popSum_eq_zero_of_nonpos (not_lt.mp hx) _ _ _ _

/-- The power of a population measure ignores generation labels. -/
noncomputable def measurePopulationPower (q : ℝ) (P : Measure (ℝ × ℕ)) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (v.1 ^ q) ∂P

private theorem measurable_populationPowerTest (q : ℝ) :
    Measurable (fun v : ℝ × ℕ => ENNReal.ofReal (v.1 ^ q)) := by fun_prop

theorem measurable_measurePopulationPower (q : ℝ) : Measurable (measurePopulationPower q) :=
  Measure.measurable_lintegral (measurable_populationPowerTest q)

theorem measurePopulationPower_add (q : ℝ) (P Q : Measure (ℝ × ℕ)) :
    measurePopulationPower q (P + Q) = measurePopulationPower q P + measurePopulationPower q Q :=
  lintegral_add_measure _ _ _

theorem measurePopulationPower_sum (q : ℝ) {I : Type*} (P : I → Measure (ℝ × ℕ)) :
    measurePopulationPower q (Measure.sum P) = ∑' i, measurePopulationPower q (P i) :=
  lintegral_sum_measure _ P

theorem measurePopulationPower_enrichedPop (q x : ℝ) (t : ℝ≥0) (D : DrivingArray) :
    measurePopulationPower q (enrichedPop 0 x (fun u => (D u).1.1) (fun u => (D u).2) t) =
      reflectionMass q x t D := by
  classical
  rw [enrichedPop, measurePopulationPower_sum, reflectionMass, popSum]
  apply tsum_congr
  intro u
  split_ifs
  · exact lintegral_dirac' _ (measurable_populationPowerTest q)
  · exact lintegral_zero_measure _

theorem measurePopulationPower_rootAtom (q z : ℝ) :
    measurePopulationPower q (rootAtom z) = reflectionPower q z := by
  classical
  rw [rootAtom, reflectionPower]
  split_ifs
  · exact lintegral_dirac' _ (measurable_populationPowerTest q)
  · exact lintegral_zero_measure _

/-- The branch at a specified age contributes its rescaled unit power, or
zero before birth. -/
theorem measurePopulationPower_daughterContribution (q z : ℝ) (b : ℝ≥0∞)
    (D : DrivingArray) (t : ℝ≥0) :
    measurePopulationPower q (daughterContribution 0 b z D t) =
      (if b ≤ (t : ℝ≥0∞) then reflectionPower q z else 0) *
        reflectionMass q 1 (t - b.toNNReal) D := by
  classical
  by_cases h : b ≤ (t : ℝ≥0∞)
  · have hs : Measurable (shiftGen 1) :=
      measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => n + 1)).comp measurable_snd)
    rw [daughterContribution, ite_eq_left h, ite_eq_left h, measurePopulationPower,
      lintegral_map (measurable_populationPowerTest q) hs]
    exact (measurePopulationPower_enrichedPop q z _ D).trans (reflectionMass_scale q z _ D)
  · rw [daughterContribution, ite_eq_right h, ite_eq_right h, zero_mul]
    exact lintegral_zero_measure _

/-- Mean-one unit mass under the canonical array law. -/
theorem lintegral_reflectionMass_one {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (ha : c.IsAdmissible p) (hq : c.IsLowerRoot q p)
    (t : ℝ≥0) : ∫⁻ D, reflectionMass q 1 t D ∂μ.map (drivingArray h) = 1 := by
  have hh : Measurable (reflectionMass q 1 t) := (measurable_reflectionMass q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_map hh (measurable_drivingArray h)]
  change (∫⁻ w, popSum 0 1 (ξ w) (ζ w) q t ∂μ) = 1
  simpa only [Real.one_rpow, ENNReal.ofReal_one] using
    lintegral_popSum_lower_eq h ha hq (x := 1) zero_lt_one (α := 0) le_rfl t

end GrowthFragmentationMartingales.C67
