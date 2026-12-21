/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.AbsorptionTail
public import GrowthFragmentationMartingales.Proofs.P66.Lamperti
public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

open SelfSimilarMarkovChains

/-- A negative Laplace exponent for an absorbed perimeter driver gives
finite Lamperti lifetime, in addition to drift to minus infinity. -/
theorem ae_finite_driver_absorption {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : P66.PerimeterRule) {ch : Characteristics}
    (hσ : ch.sigmaSq = 0) (hk : ch.killing = 0)
    (hl : P66.perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    {r : ℝ} (hr : 0 < r) (hneg : ch.Psi r < 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver ch ξ ζ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (ξ w) atTop atBot ∧
      SelfSimilarMarkovChains.lifetime β (ξ w) ≠ ⊤ := by
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  have ha := P66.cq_pos hq
  have ha' : 0 < a := Real.toNNReal_pos.mpr ha
  have hscale : (ENNReal.ofReal (cq c θ)) ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hatom (z : ℝ) : ch.levy {z} = 0 := by
    have H := P66.perimeterJumpMeasure_singleton rule c θ z
    rw [hl,Measure.smul_apply,smul_eq_mul] at H
    exact (mul_eq_zero.mp H).resolve_left hscale
  have hPi := P66.isLevyMeasure_smul (a := cq c θ) (hatom (-1)) (hatom 1)
  have he := P66.accelerated_exp_moment (a := cq c θ) hr.le (ne_top_of_lt hneg) (hatom 1)
  have hlevy := P66.isLevy_accelerate_of_charExponent hq hξ
    (P66.charExponent_eq_of_packageDrift hσ ha.le)
  have hn : (ch.Psi r).toReal < 0 := by
    have H := hneg
    rw [← EReal.coe_toReal (ne_top_of_lt hneg) (N2Shift.psi_ne_bot ch r),← EReal.coe_zero] at H
    exact EReal.coe_lt_coe_iff.mp H
  have hnegative : laplaceExponent 0 (P66.packageDrift (cq c θ) ch)
      (ENNReal.ofReal (cq c θ) • ch.levy) r < 0 := by
    rw [P66.laplaceExponent_eq_of_packageDrift hσ hk ha.le hr.le (ne_top_of_lt hneg)]
    exact mul_neg_of_pos_of_neg ha hn
  have hfin := hlevy.lifetime_ne_top hPi hr he hnegative hβ
  have hbot := hlevy.driftsToBot_of_laplaceExponent_neg hPi hr he hnegative
  have hc : Tendsto (fun t : ℝ≥0 => t / a) atTop atTop := by
    simpa only [div_eq_mul_inv,mul_comm,id_eq] using
      (tendsto_const_mul_atTop_of_pos (α := ℝ≥0) (inv_pos.mpr ha')).mpr tendsto_id
  filter_upwards [hfin,hbot,DriverLLN.ae_lifetime_eq_top ch ξ ζ μ hξ hk] with w hw hd hz
  have hdecay : Tendsto (ξ w) atTop atBot := by
    change Tendsto (fun t => ξ w (a*t)) atTop atBot at hd
    simpa only [Function.comp_def,mul_div_cancel₀ _ ha'.ne'] using hd.comp hc
  refine ⟨hz,hdecay,fun hlife => ?_⟩
  let L := SelfSimilarMarkovChains.lifetime β (fun t => ξ w (a*t))
  have hL : L ≠ ⊤ := hw
  have hzero : SelfSimilarMarkovChains.lamperti β (fun t => ξ w (a*t)) L.toNNReal = 0 := by
    unfold SelfSimilarMarkovChains.lamperti
    rw [ite_eq_right]
    simpa only [L,ENNReal.coe_toNNReal hL] using (lt_irrefl L)
  rw [PlanarMapsGrowthFragmentations.D61.lamperti_accelerate ha' (hξ.cadlag w)] at hzero
  have hpos : 0 < SelfSimilarMarkovChains.lamperti β (ξ w) (a * L.toNNReal) := by
    unfold SelfSimilarMarkovChains.lamperti
    rw [ite_eq_left (hlife ▸ ENNReal.coe_lt_top)]
    exact Real.exp_pos _
  exact hpos.ne' hzero

end GrowthFragmentationMartingales.T68
