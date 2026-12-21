/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Termination
public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionBound
public import Mathlib.Probability.Martingale.Convergence

public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P64

/-- Under the finite law an exhaustive exploration has a cycle value tending to zero. -/
theorem ae_cycleMart_tendsto_zero (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (q : ℕ → ℝ≥0) (γ : ℝ) (ℓ : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, Tendsto (fun n => A.cycleMart q γ n m) atTop (𝓝 0) := by
  filter_upwards [ae_finiteDart_boltzmannLaw q ℓ] with m hm
  let : Finite m.Dart := hm
  exact tendsto_const_nhds.congr' (eventuallyEq_cycleMart_zero A hA q γ m).symm

/-- At time zero the sole hole has the original perimeter. -/
theorem cycleMart_zero_of_perimeter (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ)
    {m : BMap} {ℓ : ℕ} (hm : m.perimeter = 2 * ℓ) :
    A.cycleMart q γ 0 m = fUp q γ ℓ := by
  change ([m.boundary].map (fun c => fUp q γ (c.length / 2))).sum = _
  rw [List.map_singleton, List.sum_singleton, length_boundary, hm, Nat.mul_div_cancel_left _ (by decide)]

/-- The finite Boltzmann measure is normalized for a positive perimeter. -/
theorem isProbabilityMeasure_boltzmannLaw {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (boltzmannLaw q ℓ) := by
  constructor
  rw [boltzmannLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv,
    ENNReal.tsum_mul_right, ← P63.partWfull_eq_tsum q hℓ]
  exact ENNReal.mul_inv_cancel (P63.partWfull_pos hq hℓ).ne' (P63.partWfull_ne_top hq hℓ)

/-- A positive initial cycle value is incompatible with uniform integrability of an
exhaustive cycle martingale. -/
theorem not_uniformIntegrable_cycleMart_of_martingale {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (hM : Martingale (A.cycleMart q γ) A.filtration (boltzmannLaw q ℓ)) :
    ¬ UniformIntegrable (A.cycleMart q γ) 1 (boltzmannLaw q ℓ) := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
  intro hui
  have hz : A.filtration.limitProcess (A.cycleMart q γ) μ =ᵐ[μ] 0 := by
    filter_upwards [hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui,
      ae_cycleMart_tendsto_zero A hA q γ ℓ] with _ hl hz
    exact tendsto_nhds_unique hl hz
  have h0 : A.cycleMart q γ 0 =ᵐ[μ] 0 :=
    (hM.ae_eq_condExp_limitProcess hui 0).trans <|
      (condExp_congr_ae hz).trans (Filter.EventuallyEq.of_eq condExp_zero)
  have he : ∫ m, A.cycleMart q γ 0 m ∂μ = ∫ m, (fUp q γ ℓ) ∂μ := by
    apply integral_congr_ae
    exact (ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun _ h =>
      cycleMart_zero_of_perimeter A q γ h.2
  have hpos : 0 < fUp q γ ℓ := by
    unfold fUp
    have hg : 0 < γ := hq.2.2.1
    have hw := ENNReal.toReal_pos (P63.partWfull_pos hq hℓ).ne' (P63.partWfull_ne_top hq hℓ)
    exact div_pos (P63.hUp_pos hℓ) (by positivity)
  rw [integral_congr_ae h0] at he
  exact hpos.ne' (by simpa using he.symm)

end GrowthFragmentationMartingales.P64
