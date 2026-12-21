/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.Oscillation
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Interpolation

/-!
# Drivers with positive mean drift to `+∞`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales

open DriverLLN

/-- A driver with zero killing rate and positive right derivative of its Laplace exponent at zero
has infinite lifetime and drifts to `+∞` almost surely. -/
theorem driver_tendsto_atTop (c : Characteristics) (hkill : c.killing = 0) (hzero : c.Psi 0 = 0)
    (hd : ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → Path) (ζ : Ω → ℝ≥0∞),
      IsDriver c η ζ μ → ∀ᵐ ω ∂μ, ζ ω = ⊤ ∧ Tendsto (η ω) atTop atTop := by
  obtain ⟨d, hd, hder⟩ := hd
  obtain ⟨r, hr, hfin⟩ := exists_psi_ne_top_Ioo_of_deriv c hd.ne' hzero hder
  let a : ℝ := r / 2
  have ha : 0 < a := half_pos hr
  have hfa : c.Psi a ≠ ⊤ := hfin a ⟨ha, half_lt_self hr⟩
  have hfin' : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  intro Ω _ μ η ζ h
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hmoment := integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfa hder hfin' 1
  have hmean : (∫ ω, η ω 1 ∂μ) = d := by simpa using hmoment.2
  have hnat := tendsto_nat_div c η ζ μ h hkill hmoment.1 hr hfin
  rw [hmean] at hnat
  have hosc := ae_tendsto_blockOscillation_div c η μ h hkill hzero ha hfa hder hfin' hr hfin
  filter_upwards [ae_lifetime_eq_top c η ζ μ h hkill, hnat, hosc] with ω hlife hnat' hosc'
  refine ⟨hlife, tendsto_atTop_of_nat_div_of_block_div hd ?_ hnat' hosc'⟩
  exact abs_increment_le_blockOscillation c η μ h ω

end GrowthFragmentationMartingales
