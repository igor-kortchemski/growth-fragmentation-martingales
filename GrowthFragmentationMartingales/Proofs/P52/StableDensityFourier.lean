/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableDensityTriple
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

@[expose] noncomputable def stableBranchFourier (θ u : ℝ) : ℂ :=
  ∫ y, fourierJump u y ∂stableBranch θ

theorem levyExponent_stableDensityTriple_eq {θ h : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    levyExponent (stableDensityTriple θ h) u =
      Complex.I * stableDensityDrift θ h * u +
      (stableIntensityPlus θ h : ℂ) * stableBranchFourier θ u +
        (stableIntensityMinus θ h : ℂ) * stableBranchFourier θ (-u) := by
  let M := stableBranch θ
  let R := M.map (fun x => -x)
  have hi (v : ℝ) : Integrable (fourierJump v) M :=
    integrable_fourierJump (integrable_stableBranch_minSq hθ hθ₂) v
  have hir : Integrable (fourierJump u) R := by
    apply (integrable_map_measure (measurable_fourierJump u).aestronglyMeasurable measurable_neg.aemeasurable).mpr
    change Integrable (fun y : ℝ => fourierJump u (-y)) M
    simpa only [fourierJump_neg] using hi (-u)
  have hIr : (∫ y, fourierJump u y ∂R) = ∫ y, fourierJump (-u) y ∂M := by
    rw [integral_map measurable_neg.aemeasurable (measurable_fourierJump u).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fourierJump_neg u)
  obtain ⟨hp, hm⟩ := stableIntensity_nonneg hθ hh hg
  simp only [levyExponent, stableDensityTriple, NNReal.coe_zero, Complex.ofReal_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, neg_zero, zero_add]
  change Complex.I * stableDensityDrift θ h * u +
    (∫ y, fourierJump u y ∂(ENNReal.ofReal (stableIntensityPlus θ h) • M +
      ENNReal.ofReal (stableIntensityMinus θ h) • R)) = _
  rw [integral_add_measure ((hi u).smul_measure ENNReal.ofReal_ne_top)
    (hir.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, hIr,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hm]
  simp only [Complex.real_smul, stableBranchFourier, M]
  ring

theorem continuousAt_stableBranchFourier_one (u : ℝ) :
    ContinuousAt (fun θ => stableBranchFourier θ u) 1 := by
  let F (θ y : ℝ) := (y ^ (-1 - θ) : ℝ) • fourierJump u y
  let B (y : ℝ) := (2 + 3 * u ^ 2) * (if y ≤ 1 then y ^ (-1 / 2 : ℝ) else y ^ (-3 / 2 : ℝ))
  have he (θ : ℝ) : stableBranchFourier θ u = ∫ y in Ioi (0 : ℝ), F θ y :=
    integral_stableBranch _
  simp_rw [ContinuousAt, he]
  have hi : IntegrableOn B (Ioi 0) := by
    have h₀ : IntegrableOn (fun y : ℝ => y ^ (-1 / 2 : ℝ)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    have h₁ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one
    apply Integrable.const_mul
    change IntegrableOn _ (Ioi (0 : ℝ))
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨h₀.congr_fun (fun _ hy => (ite_eq_left hy.2).symm) measurableSet_Ioc,
      h₁.congr_fun (fun _ hy => (ite_eq_right (not_le_of_gt hy)).symm) measurableSet_Ioi⟩
  refine tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall fun θ =>
    (((measurable_id.pow_const _).smul (measurable_fourierJump u)).aestronglyMeasurable)) ?_ hi ?_
  · filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3 / 2 by norm_num)]
      with θ hθ
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    rw [show ‖F θ y‖ = y ^ (-1 - θ) * ‖fourierJump u y‖ by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]]
    refine (mul_le_mul_of_nonneg_left (norm_fourierJump_le u y) (Real.rpow_nonneg hy'.le _)).trans ?_
    dsimp only [B]
    rw [← mul_assoc, mul_comm (y ^ (-1 - θ)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : y ≤ 1
    · have hsq : y ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_right hsq, ite_eq_left h]
      rw [← Real.rpow_two, ← Real.rpow_add hy']
      exact Real.rpow_le_rpow_of_exponent_ge hy' h (by linarith [hθ.2])
    · have hsq : 1 ≤ y ^ 2 := by nlinarith
      rw [min_eq_left hsq, mul_one, ite_eq_right h]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith [hθ.1])
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    exact (((Real.continuous_const_rpow hy'.ne').comp
      (continuous_const.sub continuous_id)).continuousAt.tendsto.smul tendsto_const_nhds)

theorem tendsto_stableDensityDrift_at_one (h : ℝ) :
    Tendsto (fun θ => stableDensityDrift θ h) (𝓝[>] 1) (𝓝 (Real.cos (Real.pi * h))) := by
  have hd : ContinuousAt KappaTheta.densityConstant 1 := by
    unfold KappaTheta.densityConstant
    apply ContinuousAt.div_const
    have hg : ContinuousAt Real.Gamma (1 + 1) :=
      (Real.differentiableAt_Gamma (fun n hn => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
    have ha : ContinuousAt (fun x : ℝ => x + 1) 1 := by fun_prop
    exact hg.comp (f := fun x : ℝ => x + 1) ha
  have he : KappaTheta.densityConstant 1 = 1 / Real.pi := by
    unfold KappaTheta.densityConstant
    norm_num [Real.Gamma_add_one]
  let g (θ : ℝ) := Real.sin (Real.pi * (θ - h))
  have h₁ : g 1 = Real.sin (Real.pi * h) := by
    unfold g
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have hD : HasDerivAt g (-Real.pi * Real.cos (Real.pi * h)) 1 := by
    have hh := (((hasDerivAt_id (1 : ℝ)).sub_const h).const_mul Real.pi).sin
    change HasDerivAt g (Real.cos (Real.pi * (1 - h)) * (Real.pi * 1)) 1 at hh
    rw [mul_sub, mul_one, Real.cos_pi_sub] at hh
    convert hh using 1
    ring
  have hs := (hasDerivAt_iff_tendsto_slope.mp hD).neg.mono_left
    (nhdsWithin_mono _ (fun x hx => (show (1 : ℝ) < x from hx).ne'))
  have hl := (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))).mul hs
  rw [he, show 1 / Real.pi * -(-Real.pi * Real.cos (Real.pi * h)) = Real.cos (Real.pi * h) by
    field_simp [Real.pi_ne_zero]] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : 1 < θ := hθ
  rw [show stableDensityDrift θ h =
      KappaTheta.densityConstant θ * (-(slope g 1 θ)) by
    rw [stableDensityDrift, ite_eq_right hθ'.ne', slope_def_field, h₁]
    unfold stableIntensityMinus stableIntensityPlus g
    ring]

/-- At index one the two stable branch coefficients agree. The stable Fourier symbol
is obtained by continuity of the closed-unit compensated jump integrals and drift. -/
theorem levyExponent_stableDensityTriple_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    levyExponent (stableDensityTriple 1 h) u =
      -((|u| ^ (1 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * 1 * (1 / 2 - (1 - h) / 1) * SignType.sign u)) := by
  let R (θ : ℝ) : ℂ := -((|u| ^ θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) * SignType.sign u))
  have hev : ∀ᶠ θ in 𝓝[>] (1 : ℝ), θ ∈ Ioo (1 : ℝ) (min 2 (1 + h)) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (by linarith [hh.1]))
  have hR : Tendsto R (𝓝[>] (1 : ℝ)) (𝓝 (R 1)) := by
    have hpow : ContinuousAt (fun θ : ℝ => |u| ^ θ) 1 :=
      Real.continuousAt_const_rpow' one_ne_zero
    have hc : ContinuousAt (fun θ : ℝ => (θ : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    have hn : (↑(1 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hdiv : ContinuousAt (fun θ : ℝ => ((θ : ℂ) - h) / (θ : ℂ)) 1 :=
      (hc.sub continuousAt_const).div hc hn
    have hp : ContinuousAt (fun θ : ℝ => (Real.pi : ℂ) * (θ : ℂ) *
        (1 / 2 - ((θ : ℂ) - h) / (θ : ℂ)) * SignType.sign u) 1 :=
      (((hc.const_mul _).mul (continuousAt_const.sub hdiv)).mul_const _)
    exact ((Complex.continuous_ofReal.continuousAt.comp hpow).neg.mul
      (Complex.continuous_exp.continuousAt.comp (hp.const_mul _))).continuousWithinAt.tendsto
  have hGamma : ContinuousAt KappaTheta.densityConstant 1 := by
    unfold KappaTheta.densityConstant
    apply ContinuousAt.div_const
    have hg : ContinuousAt Real.Gamma (1 + 1) :=
      (Real.differentiableAt_Gamma (fun n hn => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
    have ha : ContinuousAt (fun x : ℝ => x + 1) 1 := by fun_prop
    exact hg.comp (f := fun x : ℝ => x + 1) ha
  have hplus : ContinuousAt (fun θ => stableIntensityPlus θ h) 1 := by
    unfold stableIntensityPlus
    exact hGamma.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  have hminus : ContinuousAt (fun θ => stableIntensityMinus θ h) 1 := by
    unfold stableIntensityMinus
    exact hGamma.mul continuousAt_const
  have hL : Tendsto (fun θ => levyExponent (stableDensityTriple θ h) u) (𝓝[>] (1 : ℝ))
      (𝓝 (levyExponent (stableDensityTriple 1 h) u)) := by
    rw [levyExponent_stableDensityTriple_eq zero_lt_one one_lt_two ⟨hh.1.le, hh.2.le⟩
      ⟨by linarith [hh.2], by linarith [hh.1]⟩, stableDensityDrift, ite_eq_left rfl]
    have hDr := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_stableDensityDrift_at_one h)).const_mul Complex.I |>.mul_const (u : ℂ)
    have hP := (Complex.continuous_ofReal.continuousAt.tendsto.comp hplus.tendsto).mul
      (continuousAt_stableBranchFourier_one u).tendsto
    have hM := (Complex.continuous_ofReal.continuousAt.tendsto.comp hminus.tendsto).mul
      (continuousAt_stableBranchFourier_one (-u)).tendsto
    refine ((hDr.add (hP.mono_left nhdsWithin_le_nhds)).add
      (hM.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [hev] with θ hθ
    rw [levyExponent_stableDensityTriple_eq (by linarith [hθ.1])
      (hθ.2.trans_le (min_le_left _ _)) ⟨hh.1.le, hh.2.le⟩
      ⟨by linarith [hθ.1, hh.2], by linarith [hθ.2.trans_le (min_le_right _ _)]⟩]
    rfl
  have hR' : Tendsto (fun θ => levyExponent (stableDensityTriple θ h) u) (𝓝[>] (1 : ℝ)) (𝓝 (R 1)) := by
    refine hR.congr' ?_
    filter_upwards [hev] with θ hθ
    have hθ₂ := hθ.2.trans_le (min_le_left _ _)
    have hg : θ - h ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hθ.1, hh.2], by linarith [hθ.2.trans_le (min_le_right _ _)]⟩
    rw [stableDensityTriple_eq_supercritical hθ.1 hθ₂ ⟨hh.1.le, hh.2.le⟩ hg,
      levyExponent_stableTripleSupercritical hθ.1 hθ₂ ⟨hh.1.le, hh.2.le⟩ hg]
  exact tendsto_nhds_unique hL hR'

end GrowthFragmentationMartingales.P52
