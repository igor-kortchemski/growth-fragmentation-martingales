/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.DiskVolume
public import GrowthFragmentationMartingales.Proofs.WeightClassNondegenerate
public import BGW.Probability.LaplaceContinuity

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open BGW.StableTrees.Attraction (negGamma_eq)

namespace GrowthFragmentationMartingales.C67

/-- The area normalizer `b_q` in `eq:volumeconv`. -/
noncomputable def diskVolumeScale (c γ θ : ℝ) : ℝ :=
  2 * γ * Real.cos ((1 + θ) * Real.pi) / (c * Real.sqrt Real.pi)

private theorem cos_theta_pos {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ < 3 / 2) :
    0 < Real.cos ((1 + θ) * Real.pi) := by
  rw [show (1 + θ) * Real.pi = (θ - 1) * Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hθ₁) Real.pi_pos]
  · nlinarith [mul_pos (sub_pos.mpr hθ₂) Real.pi_pos]

theorem diskVolumeScale_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    0 < diskVolumeScale c γ θ := by
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have hcos := cos_theta_pos hq.2.2.2.1 hq.2.2.2.2.1
  unfold diskVolumeScale
  positivity

theorem mobileOffspring_leafMass_eq_scale {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    let a := θ + 1 / 2
    (P61.mobileOffspring q γ hq 0).toReal =
      diskVolumeScale c γ θ * (offspringLaplaceCoeff c a * Real.Gamma (1 + a)) := by
  intro a
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have ha₁ : 1 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have ha₂ : a < 2 := by dsimp [a]; linarith [hq.2.2.2.2.1]
  have ha : a ≠ 0 := by linarith
  have hcos := cos_theta_pos hq.2.2.2.1 hq.2.2.2.2.1
  have hsin : Real.sin (Real.pi * -a) = Real.cos ((1 + θ) * Real.pi) := by
    rw [show Real.pi * -a = -(Real.pi / 2 + θ * Real.pi) by dsimp [a]; ring,
      Real.sin_neg, add_comm, Real.sin_add_pi_div_two,
      show (1 + θ) * Real.pi = θ * Real.pi + Real.pi by ring, Real.cos_add_pi]
  have hG := Real.Gamma_mul_Gamma_one_sub (-a)
  rw [sub_neg_eq_add, hsin] at hG
  change (ENNReal.ofReal (4 * γ)).toReal = _
  rw [ENNReal.toReal_ofReal (by positivity), offspringLaplaceCoeff,
    (negGamma_eq ha₁ ha₂).1, diskVolumeScale]
  rw [show 2 * c / Real.sqrt Real.pi / a * (a * Real.Gamma (-a)) *
      Real.Gamma (1 + a) = (2 * c / Real.sqrt Real.pi) *
      (Real.Gamma (-a) * Real.Gamma (1 + a)) by field_simp, hG]
  field_simp [hc.ne', hcos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- Pointed volume law at the normalization of Corollary 6.7 (`cor:area`). -/
noncomputable def normalizedPointedVolume {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) : ProbabilityMeasure ℝ :=
  let : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    (weightClassNondegenerate_proof q c γ θ hq (n + 1) (Nat.succ_pos n)).2.2.2.2
  ⟨(pointedBoltzmannLaw q (n + 1)).map
    (fun p => (Nat.card p.map.Vertex : ℝ) /
      (diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2))),
    inferInstance⟩

/-- The full pointed disk volume converges weakly to the stable probability
law appearing in Corollary 6.7 (`cor:area`). -/
theorem tendsto_normalizedPointedVolume {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ρ : Measure ℝ}
    (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) :
    let := hρ.1
    Tendsto (normalizedPointedVolume hq) atTop (𝓝 (⟨ρ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro
  let a := θ + 1 / 2
  let d := diskVolumeScale c γ θ
  let K := offspringLaplaceCoeff c a
  have hd : 0 < d := diskVolumeScale_pos hq
  have ha : 0 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have hK : 0 < K := offspringLaplaceCoeff_pos hq.2.1
    (by dsimp [a]; linarith [hq.2.2.2.1]) (by dsimp [a]; linarith [hq.2.2.2.2.1])
  have hg : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by positivity)
  have hβ : 0 < 1 / a := one_div_pos.mpr ha
  have haInv : 1 / (1 / a) = a := by rw [one_div_div, div_one]
  let Λ (z : ℝ) := -((Real.Gamma (1 + a) * z) ^ (1 / a))
  have hL (z : ℝ) (hz : 0 < z) :
      Tendsto (fun n => ∫ x, Real.exp (-z * x) ∂(normalizedPointedVolume hq n : Measure ℝ))
        atTop (𝓝 (Real.exp (Λ z))) := by
    have hc := tendsto_pointedVolume_laplace hq (div_pos hz hd)
    have hcoeff : (z / d * (P61.mobileOffspring q γ hq 0).toReal / K) =
        Real.Gamma (1 + a) * z := by
      rw [mobileOffspring_leafMass_eq_scale hq]
      change z / d * (d * (K * Real.Gamma (1 + a))) / K = _
      field_simp [hd.ne', hK.ne']
    change Tendsto _ atTop (𝓝 (Real.exp (-((z / d *
      (P61.mobileOffspring q γ hq 0).toReal / K) ^ (1 / a))))) at hc
    rw [hcoeff] at hc
    apply hc.congr
    intro n
    let V (p : PMap) := (Nat.card p.map.Vertex : ℝ) / (d * ((n : ℝ) + 1) ^ a)
    let m := pointedBoltzmannLaw q (n + 1)
    have hm : IsProbabilityMeasure m :=
      (weightClassNondegenerate_proof q c γ θ hq (n + 1) (Nat.succ_pos n)).2.2.2.2
    have hV : Measurable V := fun _ _ => trivial
    have hV₀ (p : PMap) : 0 ≤ V p := by unfold V; positivity
    have hi : Integrable (fun p => Real.exp (-z * V p)) m :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (hV₀ p))
    have hterm (p : PMap) : -(z / d) / ((n : ℝ) + 1) ^ a * Nat.card p.map.Vertex =
        -z * V p := by unfold V; ring
    change (∫⁻ p, ENNReal.ofReal (Real.exp (-(z / d) / ((n : ℝ) + 1) ^ a *
        Nat.card p.map.Vertex)) ∂m).toReal = ∫ x, Real.exp (-z * x) ∂m.map V
    simp_rw [hterm]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.exp_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _),
      integral_map hV.aemeasurable (by fun_prop)]
  have hiρ (z : ℝ) (hz : 0 < z) : Integrable (fun x => Real.exp (-z * x)) ρ := by
    have h := hρ.2.2 z hz.le
    by_contra hn
    simp only [neg_mul] at hn
    rw [integral_undef hn] at h
    exact (Real.exp_ne_zero _) h.symm
  have hΛ0 : Λ 0 = 0 := by
    change -((Real.Gamma (1 + a) * 0) ^ (1 / a)) = 0
    rw [mul_zero, Real.zero_rpow hβ.ne', neg_zero]
  have hcont : Continuous fun z => Real.exp (Λ z) :=
    Real.continuous_exp.comp (((continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr hβ.le)).neg)
  exact BGW.Probability.tendsto_of_exponential_laplace_limit_of_laplace_eq Λ hΛ0
    hcont.continuousWithinAt _ hL hiρ fun z hz => by
      have he := hρ.2.2 z hz.le
      change (∫ x, Real.exp (-(z * x)) ∂ρ) =
        Real.exp (-((Real.Gamma (1 + 1 / (1 / a)) * z) ^ (1 / a))) at he
      simpa only [neg_mul, haInv, Λ] using he

end GrowthFragmentationMartingales.C67
