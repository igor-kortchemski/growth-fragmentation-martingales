/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.AbsorptionTail
public import GrowthFragmentationMartingales.Proofs.P66.Lamperti
public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox

public import GrowthFragmentationMartingales.Proofs.P66.DriverDirection

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

open SelfSimilarMarkovChains

/-- Both positive-index Lamperti lifetimes of the upper shift are
infinite. In the dilute range these include the peeling and height clocks. -/
theorem ae_upper_driver_lifetime_top {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cp ξ ζ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ w ∂μ, ζ w = ⊤ ∧ SelfSimilarMarkovChains.lifetime β (ξ w) = ⊤ := by
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  have ha := P66.cq_pos hq
  have ha' : 0 < a := Real.toNNReal_pos.mpr ha
  have hθ : θ ∈ Ioo (1/2 : ℝ) (3/2) := ⟨hq.2.2.2.1,hq.2.2.2.2.1⟩
  obtain ⟨⟨hσ,hk,_,_⟩,_⟩ := P66.kappaTheta_shifts_data hθ hL hp hm
  obtain ⟨hl,_,_⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hatom (z : ℝ) : cp.levy {z} = 0 := by
    have H := P66.perimeterJumpMeasure_singleton .infinite c θ z
    rw [hl,Measure.smul_apply,smul_eq_mul] at H
    exact (mul_eq_zero.mp H).resolve_left (ENNReal.ofReal_pos.mpr ha).ne'
  let jumpLaw := ENNReal.ofReal (cq c θ) • cp.levy
  have hPi : IsLevyMeasure jumpLaw := P66.isLevyMeasure_smul (hatom (-1)) (hatom 1)
  have hlevy := P66.isLevy_accelerate_of_charExponent hq hξ
    (P66.charExponent_eq_of_packageDrift hσ ha.le)
  have htop := hlevy.lifetime_top_of_not_driftsToBot hPi hβ
    (P66.upper_driver_not_driftsToBot hq hL hp hξ)
  filter_upwards [htop,DriverLLN.ae_lifetime_eq_top cp ξ ζ μ hξ hk] with w hw hz
  refine ⟨hz,?_⟩
  by_contra hn
  let t := (SelfSimilarMarkovChains.lifetime β (ξ w)).toNNReal / a
  have hzero : SelfSimilarMarkovChains.lamperti β (ξ w) (a * t) = 0 := by
    unfold SelfSimilarMarkovChains.lamperti
    rw [ite_eq_right]
    rw [show a*t = (SelfSimilarMarkovChains.lifetime β (ξ w)).toNNReal by
      dsimp only [t]; exact mul_div_cancel₀ _ ha'.ne',
      ENNReal.coe_toNNReal hn]
    exact lt_irrefl _
  change PlanarMapsGrowthFragmentations.lamperti β (ξ w) (a * t) = 0 at hzero
  rw [← PlanarMapsGrowthFragmentations.D61.lamperti_accelerate ha' (hξ.cadlag w)] at hzero
  have hp' : 0 < SelfSimilarMarkovChains.lamperti β (fun t => ξ w (a*t)) t := by
    unfold SelfSimilarMarkovChains.lamperti
    rw [ite_eq_left (hw ▸ ENNReal.coe_lt_top)]
    exact Real.exp_pos _
  exact hp'.ne' hzero

end GrowthFragmentationMartingales.T68
