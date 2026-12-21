/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.StableScale

public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.LaplaceExpansion
open BGW.Analysis.RegularVariation

namespace GrowthFragmentationMartingales.C67

/-- The coefficient of the centered mobile walk's Laplace expansion. -/
@[expose] noncomputable def offspringLaplaceCoeff (c a : ℝ) : ℝ :=
  (2 * c / Real.sqrt Real.pi / a) * (-Real.Gamma (1 - a))

theorem offspringLaplaceCoeff_pos {c a : ℝ} (hc : 0 < c) (ha₁ : 1 < a) (ha₂ : a < 2) :
    0 < offspringLaplaceCoeff c a := by
  unfold offspringLaplaceCoeff
  exact mul_pos (by positivity) (negGamma_eq ha₁ ha₂).2.2

private theorem isRegVaryAtTop_of_equiv_rpow {T : ℝ → ℝ} {a K : ℝ} (hK : 0 < K)
    (hT : T ~[atTop] fun x => K * x ^ a) : IsRegVaryAtTop T a := by
  intro b hb
  have hp : ∀ᶠ x : ℝ in atTop, K * x ^ a ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (mul_pos hK (Real.rpow_pos_of_pos hx _)).ne'
  have h := (isEquivalent_iff_tendsto_one hp).mp hT
  have ht := ((h.comp (tendsto_id.const_mul_atTop hb)).div h one_ne_zero).const_mul (b ^ a)
  rw [div_self one_ne_zero, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_ne one_ne_zero] with x hx hne
  change b ^ a * (T (b * x) / (K * (b * x) ^ a) / (T x / (K * x ^ a))) =
    T (b * x) / T x
  have hxpow := (Real.rpow_pos_of_pos hx a).ne'
  have hbpow := (Real.rpow_pos_of_pos hb a).ne'
  have hTx : T x ≠ 0 := fun hz => hne (by simp [hz])
  rw [Real.mul_rpow hb.le hx.le]
  field_simp

/-- The mobile walk transform near zero, with the coefficient from the weight
tail. -/
theorem tendsto_offspringLaplace_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    let a := θ + 1 / 2
    let ν := BGW.StableTrees.stepLaw (P61.mobileOffspring q γ hq)
    Tendsto (fun u : ℝ => (centeredLaplace ν u - 1) / u ^ a) (𝓝[>] 0)
      (𝓝 (offspringLaplaceCoeff c a)) := by
  intro a ν
  let μ := P61.mobileOffspring q γ hq
  have hcrit := P61.mobileOffspring_critical hq
  let := isProbabilityMeasure_stepLaw μ
  have ha₁ : 1 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have ha₂ : a < 2 := by dsimp [a]; linarith [hq.2.2.2.2.1]
  let K := 2 * c / Real.sqrt Real.pi / a
  have hK : 0 < K := by have := hq.2.1; dsimp [K]; positivity
  have htail := P61.mobileOffspring_stepTail hq
  have hreg := isRegVaryAtTop_of_equiv_rpow hK htail
  have hL := centeredLaplace_expansion ν (stepLaw_lt_neg_one μ) (integrable_stepLaw hcrit)
    ha₁ ha₂ hreg
  have htailLim : Tendsto (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)} / x ^ (-a))
      atTop (𝓝 K) := by
    have hp : ∀ᶠ x : ℝ in atTop, K * x ^ (-a) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (mul_pos hK (Real.rpow_pos_of_pos hx _)).ne'
    have h := ((isEquivalent_iff_tendsto_one hp).mp htail).const_mul K
    rw [mul_one] at h
    apply h.congr
    intro x
    change K * (ν.real {z : ℤ | x < (z : ℝ)} / (K * x ^ (-a))) =
      ν.real {z : ℤ | x < (z : ℝ)} / x ^ (-a)
    rw [← mul_div_assoc, mul_div_mul_left _ _ hK.ne']
  have htailZero : Tendsto (fun u : ℝ => ν.real {z : ℤ | 1 / u < (z : ℝ)} / u ^ a)
      (𝓝[>] 0) (𝓝 K) := by
    refine (htailLim.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change ν.real {z : ℤ | u⁻¹ < (z : ℝ)} / (u⁻¹) ^ (-a) =
      ν.real {z : ℤ | 1 / u < (z : ℝ)} / u ^ a
    rw [one_div, Real.inv_rpow (le_of_lt (show 0 < u from hu)),
      Real.rpow_neg (le_of_lt (show 0 < u from hu)), inv_inv]
  rw [offspringLaplaceCoeff, mul_comm]
  apply (hL.mul htailZero).congr'
  filter_upwards [htailZero.eventually_ne hK.ne'] with u hu
  have ht : ν.real {z : ℤ | 1 / u < (z : ℝ)} ≠ 0 :=
    fun hz => hu (by rw [hz, zero_div])
  change (centeredLaplace ν u - 1) / ν.real {z : ℤ | 1 / u < (z : ℝ)} *
    (ν.real {z : ℤ | 1 / u < (z : ℝ)} / u ^ a) = (centeredLaplace ν u - 1) / u ^ a
  field_simp

end GrowthFragmentationMartingales.C67
