/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.PopulationRealization
public import GrowthFragmentationMartingales.Proofs.P52.Roots

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

open N2Shift

/-- An unrestricted pair of realizations of the cumulant has the same
symmetrized Lévy measure, Gaussian variance and compensated drift after
the lower-root shift. -/
theorem symmetric_data_eq_of_kappaTheta {θ : ℝ} (hθ : 1 / 2 < θ)
    {c₁ c₂ : Characteristics}
    (h₁ : ∀ q ∈ Ioo θ (2 * θ + 1), c₁.kappa q = (kappaTheta θ q : EReal))
    (h₂ : ∀ q ∈ Ioo θ (2 * θ + 1), c₂.kappa q = (kappaTheta θ q : EReal)) :
    baseLevy c₁ = baseLevy c₂ ∧ c₁.sigmaSq = c₂.sigmaSq ∧
      shiftedDrift c₁ (θ + 1 / 2) = shiftedDrift c₂ (θ + 1 / 2) := by
  let w := θ + 1 / 2
  have hw : w ∈ Ioo θ (2 * θ + 1) := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith
  let r := (2 * θ + 1 - w) / 2
  have hr : 0 < r := by dsimp [r]; linarith [hw.2]
  have hwr : r + w ∈ Ioo θ (2 * θ + 1) := by
    constructor
    · linarith [hw.1]
    · dsimp [r]
      linarith [hw.2]
  have he {c : Characteristics}
      (hc : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) :
      ∃ s > 0, largeMoment c (s + w) ≠ ⊤ := by
    refine ⟨r, hr, largeMoment_ne_top_of_kappa_ne_top ?_⟩
    rw [hc _ hwr]
    exact EReal.coe_ne_top _
  have hroot {c : Characteristics}
      (hc : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) :
      c.kappa w ≤ 0 := (P52.roots_of_kappaTheta hθ hc).2.2.2.1.le
  obtain ⟨d₁, hσ₁, hl₁, hb₁, hd₁⟩ := T51.exists_shifted_characteristics c₁ hw₀ (hroot h₁) (he h₁)
  obtain ⟨d₂, hσ₂, hl₂, hb₂, hd₂⟩ := T51.exists_shifted_characteristics c₂ hw₀ (hroot h₂) (he h₂)
  have heq := eq_shift_of_common_cumulant hw h₁ h₂
    (fun q hq => by simpa only [add_comm] using hd₁ q hq)
    (fun q hq => by simpa only [add_comm] using hd₂ q hq)
  exact ⟨(T51.expTiltedLevy_eq_baseLevy hl₁).symm.trans
      (heq ▸ T51.expTiltedLevy_eq_baseLevy hl₂),
    hσ₁.symm.trans (heq ▸ hσ₂), hb₁.symm.trans (heq ▸ hb₂)⟩

/-- The ordered presentation of the unordered pair, with the smaller ratio
first. -/
noncomputable def splitRatios (y : ℝ) : ℝ × ℝ :=
  (min (Real.exp y) (1 - Real.exp y), max (Real.exp y) (1 - Real.exp y))

private theorem measurable_splitRatios : Measurable splitRatios := by
  unfold splitRatios
  fun_prop

theorem splitRatios_jumpMap {y : ℝ} (hy : y < 0) : splitRatios (jumpMap y) = splitRatios y := by
  simp only [splitRatios, exp_jumpMap hy, sub_sub_cancel, min_comm, max_comm]

private theorem map_splitRatios_baseLevy (c : Characteristics) :
    ((baseLevy c).restrict (Iio 0)).map splitRatios =
      2 • (c.levy.restrict (Iio 0)).map splitRatios := by
  have hi : (imageLevy c).restrict (Iio 0) = imageLevy c := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iio).mpr
    filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with _ hy
    exact jumpMap_neg hy
  rw [baseLevy, Measure.restrict_add, hi, Measure.map_add _ _ measurable_splitRatios,
    imageLevy, Measure.map_map measurable_splitRatios measurable_jumpMap, two_nsmul]
  congr 1
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
  exact splitRatios_jumpMap hy

/-- The common cumulant determines the intensity of unordered splits, even
when neither original driving Lévy measure is supported above the midpoint. -/
theorem map_splitRatios_eq_of_kappaTheta {θ : ℝ} (hθ : 1 / 2 < θ)
    {c₁ c₂ : Characteristics}
    (h₁ : ∀ q ∈ Ioo θ (2 * θ + 1), c₁.kappa q = (kappaTheta θ q : EReal))
    (h₂ : ∀ q ∈ Ioo θ (2 * θ + 1), c₂.kappa q = (kappaTheta θ q : EReal)) :
    (c₁.levy.restrict (Iio 0)).map splitRatios = (c₂.levy.restrict (Iio 0)).map splitRatios := by
  have hbase := (symmetric_data_eq_of_kappaTheta hθ h₁ h₂).1
  have h := (map_splitRatios_baseLevy c₁).symm.trans (hbase ▸ map_splitRatios_baseLevy c₂)
  ext S hS
  have he := congrArg (fun μ : Measure (ℝ × ℝ) => μ S) h
  simp only [two_nsmul, Measure.add_apply] at he
  rw [← mul_two, ← mul_two] at he
  exact (ENNReal.mul_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp he

end GrowthFragmentationMartingales.C67
