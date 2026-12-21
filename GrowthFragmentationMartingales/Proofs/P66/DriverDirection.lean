/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ShiftedLevyMeasure
public import GrowthFragmentationMartingales.Proofs.P66.PackageCutoff
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Main

public section

open MeasureTheory Set Filter SelfSimilarMarkovChains
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- The locally largest and lower-shift Laplace exponents have negative
values at arguments inside the finite cumulant window. -/
theorem largest_lower_Psi_neg {θ : ℝ} (hθ : 1 / 2 < θ) {cL cm : Characteristics}
    (hL : IsKappaThetaCell θ cL) (hm : cm.IsShiftOf cL (θ + 1 / 2)) :
    cL.Psi (θ + 1) < 0 ∧ cm.Psi (1 / 2) < 0 := by
  have harg : θ + 1 ∈ Ioo θ (2 * θ + 1) := ⟨by linarith, by linarith⟩
  have hk : cL.kappa (θ + 1) < 0 := by
    rw [hL.2.2 _ harg, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    unfold kappaTheta
    rw [show θ + 1 - θ = 1 by ring, show 1 + 2 * θ - (θ + 1) = θ by ring,
      mul_one, Real.cos_pi, Real.Gamma_one, mul_one]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
      (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨lt_of_le_of_lt ?_ hk, ?_⟩
  · unfold Characteristics.kappa
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  · rw [hm _ (by norm_num), show 1 / 2 + (θ + 1 / 2) = θ + 1 by ring]
    exact hk

/-- An upper-shift driver, accelerated at the peeling clock speed, drifts
to positive infinity. -/
theorem upper_driver_not_driftsToBot {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cp ξ ζ μ) :
    ¬ DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) μ := by
  obtain ⟨hr, _⟩ := P52.roots_of_kappaTheta hq.2.2.2.1 hL.2.2
  have hkill := N13.killing_eq_zero_of_shift hr.2.2.1 hp
  have hzero : cp.Psi 0 = 0 := by rw [hp 0 le_rfl, zero_add, hr.2.2.1]
  obtain ⟨d, hd, hder⟩ := hr.2.2.2
  have hder' : HasDerivWithinAt (fun z => (cp.Psi z).toReal) d (Ici 0) 0 := by
    have hs : HasDerivAt (fun z : ℝ => z + (θ + 3 / 2)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).add_const _
    have hder₀ : HasDerivAt cL.kappaReal d ((fun z : ℝ => z + (θ + 3 / 2)) 0) := by
      simpa only [zero_add] using hder
    have hh := hder₀.comp 0 hs
    rw [mul_one] at hh
    apply hh.hasDerivWithinAt.congr
    · intro z hz
      rw [hp z hz]
      rfl
    · simp [Characteristics.kappaReal, hzero, hr.2.2.1]
  have htop := driver_tendsto_atTop cp hkill hzero ⟨d, hd, hder'⟩ μ ξ ζ hξ
  have hclock : Tendsto (fun t : ℝ≥0 => (cq c θ).toNNReal * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (Real.toNNReal_pos.mpr (cq_pos hq))).mpr tendsto_id
  intro hbot
  have hfalse : ∀ᵐ w ∂μ, False := by
    filter_upwards [htop, hbot] with w hw hb
    have hh := hw.2.comp hclock
    have h₁ := tendsto_atTop.mp hh (1 : ℝ)
    have h₀ := tendsto_atBot.mp hb (0 : ℝ)
    obtain ⟨t, ht, ht'⟩ := (h₁.and h₀).exists
    exact (not_le_of_gt zero_lt_one) (ht.trans ht')
  have := hξ.isProbabilityMeasure
  exact (NeZero.ne μ) (by simpa using hfalse)

/-- A negative value of the driver's Laplace exponent implies drift to
negative infinity after the positive deterministic time acceleration. -/
theorem driver_driftsToBot_of_Psi_neg {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {ch : Characteristics}
    (hσ : ch.sigmaSq = 0) (hk : ch.killing = 0)
    (hl : perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    {r : ℝ} (hr : 0 < r) (hneg : ch.Psi r < 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver ch ξ ζ μ) :
    DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) μ := by
  have := hξ.isProbabilityMeasure
  have ha := cq_pos hq
  have ha' := (ENNReal.ofReal_pos.mpr ha).ne'
  have hatom (y : ℝ) : ch.levy {y} = 0 := by
    have hh := perimeterJumpMeasure_singleton rule c θ y
    rw [hl, Measure.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha'
  have hPi := isLevyMeasure_smul (a := cq c θ) (hatom (-1)) (hatom 1)
  have he := accelerated_exp_moment (a := cq c θ) hr.le (ne_top_of_lt hneg) (hatom 1)
  have hlevy := isLevy_accelerate_of_charExponent hq hξ
    (charExponent_eq_of_packageDrift hσ ha.le)
  have hn : (ch.Psi r).toReal < 0 := by
    rw [← EReal.coe_toReal (ne_top_of_lt hneg) (N2Shift.psi_ne_bot ch r), ← EReal.coe_zero] at hneg
    exact EReal.coe_lt_coe_iff.mp hneg
  exact hlevy.driftsToBot_of_laplaceExponent_neg hPi hr he (by
    rw [laplaceExponent_eq_of_packageDrift hσ hk ha.le hr.le (ne_top_of_lt hneg)]
    exact mul_neg_of_pos_of_neg ha hn)

end GrowthFragmentationMartingales.P66
