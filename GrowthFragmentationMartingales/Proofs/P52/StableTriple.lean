/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.WeightedBeta
public import GrowthFragmentationMartingales.Proofs.Stable.Phase
public import BGW.StableTrees.StableConvolution

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.StableTrees BGW.Probability.Stable BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

@[expose] noncomputable def fourierJump (u y : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * y) - 1 -
    (Icc (-1 : ℝ) 1).indicator (fun z => Complex.I * u * z) y

theorem measurable_fourierJump (u : ℝ) : Measurable (fourierJump u) := by
  unfold fourierJump
  exact (by fun_prop : Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
    ((by fun_prop : Measurable (fun z : ℝ => Complex.I * u * z)).indicator measurableSet_Icc)

theorem fourierJump_neg (u y : ℝ) : fourierJump u (-y) = fourierJump (-u) y := by
  have he : Complex.I * (u : ℂ) * (↑(-y) : ℂ) = Complex.I * (↑(-u) : ℂ) * y := by
    push_cast
    ring
  have hm : -y ∈ Icc (-1 : ℝ) 1 ↔ y ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold fourierJump
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hy, indicator_of_mem (hm.mpr hy), he]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hm.mp hy), he]

theorem norm_fourierJump_le (u y : ℝ) :
    ‖fourierJump u y‖ ≤ (2 + 3 * u ^ 2) * min 1 (y ^ 2) := by
  have hexp : ‖Complex.exp (Complex.I * u * y)‖ = 1 := by rw [Complex.norm_exp]; simp
  have hb : ‖Complex.exp (Complex.I * u * y) - 1‖ ≤ 2 := by
    simpa only [hexp, norm_one, one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * u * y)) (1 : ℂ)
  have hz : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ ^ 2 = u ^ 2 * y ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hy' : y ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ y + 1 by linarith [hy.1])
        (show 0 ≤ 1 - y by linarith [hy.2])]
    rw [fourierJump, indicator_of_mem hy, min_eq_right hy']
    by_cases hsmall : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (by rw [hz]; nlinarith [sq_nonneg y])
    · calc
        _ ≤ ‖Complex.exp (Complex.I * u * y) - 1‖ + ‖Complex.I * (u : ℂ) * (y : ℂ)‖ :=
          norm_sub_le _ _
        _ ≤ 3 * ‖Complex.I * (u : ℂ) * (y : ℂ)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Complex.I * (u : ℂ) * (y : ℂ)‖ - 1)]
        _ ≤ _ := by rw [hz]; nlinarith [sq_nonneg y]
  · have hy' : 1 ≤ y ^ 2 := by
      have ha : 1 ≤ |y| := by
        by_contra! h
        exact hy ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
      nlinarith [sq_abs y]
    rw [fourierJump, indicator_of_notMem hy, sub_zero, min_eq_left hy', mul_one]
    exact hb.trans (by nlinarith)

theorem integrable_fourierJump {M : Measure ℝ}
    (hM : Integrable (fun y : ℝ => min 1 (y ^ 2)) M) (u : ℝ) :
    Integrable (fourierJump u) M :=
  (hM.const_mul (2 + 3 * u ^ 2)).mono' (measurable_fourierJump u).aestronglyMeasurable
    (ae_of_all _ (norm_fourierJump_le u))

private theorem sin_stableIndex_neg {θ : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2) :
    Real.sin (Real.pi * θ) < 0 := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (show 0 < θ - 1 by linarith))
    (by nlinarith [mul_pos Real.pi_pos (show 0 < 2 - θ by linarith)])
  rw [mul_sub, mul_one, Real.sin_sub_pi] at hp
  linarith

@[expose] noncomputable def stableWeightPlus (θ h : ℝ) : ℝ :=
  Real.sin (Real.pi * (θ - h)) / (-Real.sin (Real.pi * θ))

@[expose] noncomputable def stableWeightMinus (θ h : ℝ) : ℝ :=
  Real.sin (Real.pi * h) / (-Real.sin (Real.pi * θ))

private theorem stableWeights_nonneg {θ h : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) :
    0 ≤ stableWeightPlus θ h ∧ 0 ≤ stableWeightMinus θ h := by
  have hs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (by simpa using mul_le_mul_of_nonneg_left hr.2 Real.pi_pos.le)
  exact ⟨div_nonneg (hs _ hg) (neg_nonneg.mpr (sin_stableIndex_neg hθ hθ₂).le),
    div_nonneg (hs _ hh) (neg_nonneg.mpr (sin_stableIndex_neg hθ hθ₂).le)⟩

/-- The two one-sided Fourier symbols combine to give the stable phase. -/
theorem stable_fourier_phase {θ h : ℝ} (hθ0 : 0 < θ) (hsin : Real.sin (Real.pi * θ) ≠ 0)
    (u : ℝ) :
    (stableWeightPlus θ h : ℂ) * (-((u : ℂ) * Complex.I)) ^ (θ : ℂ) +
        (stableWeightMinus θ h : ℂ) * (-((↑(-u) : ℂ) * Complex.I)) ^ (θ : ℂ) =
      -((|u| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) * SignType.sign u)) := by
  let a := Real.pi * θ / 2
  let b := Real.pi * θ * (1 / 2 - (θ - h) / θ)
  have hplus : Real.pi * (θ - h) = a - b := by dsimp [a, b]; field_simp [hθ0.ne']; ring
  have hminus : Real.pi * h = a + b := by dsimp [a, b]; field_simp [hθ0.ne']; ring
  have hs : Real.pi * θ = 2 * a := by dsimp [a]; ring
  have hne : (Real.sin (2 * a) : ℂ) ≠ 0 := by
    rw [← hs]
    exact_mod_cast hsin
  have hfactor :
      (stableWeightPlus θ h : ℂ) * Complex.exp (-(Complex.I * (a : ℝ))) +
      (stableWeightMinus θ h : ℂ) * Complex.exp (Complex.I * (a : ℝ)) =
        -Complex.exp (Complex.I * (b : ℝ)) := by
    unfold stableWeightPlus stableWeightMinus
    rw [hplus, hminus, hs]
    simp only [Complex.ofReal_div, Complex.ofReal_neg]
    calc
      _ = -((Real.sin (a - b) : ℂ) * Complex.exp (-(Complex.I * (a : ℝ))) +
          (Real.sin (a + b) : ℂ) * Complex.exp (Complex.I * (a : ℝ))) / (Real.sin (2 * a) : ℂ) := by
        field_simp
        ring
      _ = _ := by rw [N10.stable_phase_sum]; field_simp
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [show -((u : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      N10.cpow_mul_I_of_pos (neg_pos.mpr hn), N10.cpow_neg_mul_I_of_pos (neg_pos.mpr hn),
      abs_of_neg hn, sign_neg hn, SignType.coe_neg_one]
    have hb : Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) * (-1) : ℂ) =
        -(Complex.I * (b : ℝ)) := by dsimp [b]; push_cast; ring
    rw [hb]
    have hc := congrArg (starRingEnd ℂ) hfactor
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I] at hc
    have hc' : (stableWeightPlus θ h : ℂ) * Complex.exp (Complex.I * a) +
        (stableWeightMinus θ h : ℂ) * Complex.exp (-(Complex.I * a)) =
          -Complex.exp (-(Complex.I * b)) := by simpa only [neg_mul, neg_neg] using hc
    calc
      _ = (↑((-u) ^ θ) : ℂ) * ((stableWeightPlus θ h : ℂ) * Complex.exp (Complex.I * a) +
          (stableWeightMinus θ h : ℂ) * Complex.exp (-(Complex.I * a))) := by
        dsimp only [a]; push_cast; ring
      _ = _ := by rw [hc']; ring
  · simp [Real.zero_rpow hθ0.ne', Complex.zero_cpow (by exact_mod_cast hθ0.ne' : (θ : ℂ) ≠ 0)]
  · rw [show -((↑(-u) : ℂ) * Complex.I) = (u : ℂ) * Complex.I by push_cast; ring,
      N10.cpow_mul_I_of_pos hp, N10.cpow_neg_mul_I_of_pos hp, abs_of_pos hp, sign_pos hp,
      SignType.coe_one, mul_one]
    have hb : Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) : ℂ) =
        Complex.I * (b : ℝ) := by dsimp [b]; push_cast; ring
    rw [hb]
    calc
      _ = (↑(u ^ θ) : ℂ) * ((stableWeightPlus θ h : ℂ) * Complex.exp (-(Complex.I * a)) +
          (stableWeightMinus θ h : ℂ) * Complex.exp (Complex.I * a)) := by
        dsimp only [a]; push_cast; ring
      _ = _ := by rw [hfactor]; ring

/-- Above index one the canonical stable Lévy triple is the sum of the compensated positive
power law and its reflection, with the weights fixing the unit time normalization. -/
@[expose] noncomputable def stableTripleSupercritical (θ h : ℝ) : RealLevyTriple where
  b := (stableWeightPlus θ h - stableWeightMinus θ h) * (stableLevyTriple θ).b
  σ := 0
  Pi := ENNReal.ofReal (stableWeightPlus θ h) • (stableLevyTriple θ).Pi +
    ENNReal.ofReal (stableWeightMinus θ h) • ((stableLevyTriple θ).Pi.map (fun x => -x))

theorem isValid_stableTripleSupercritical {θ h : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2) :
    IsValidRealLevyTriple (stableTripleSupercritical θ h) := by
  obtain ⟨h0, hm, hp, hi⟩ := isValidRealLevyTriple_stableLevyTriple ⟨hθ, hθ₂.le⟩
  let M := (stableLevyTriple θ).Pi
  let R := M.map (fun x => -x)
  have hn : Measurable (fun x : ℝ => -x) := measurable_neg
  have hmap (z : ℝ) : R {z} = M {-z} := by
    rw [Measure.map_apply hn (measurableSet_singleton z)]
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact neg_eq_iff_eq_neg
  have hiR : Integrable (fun y : ℝ => min 1 (y ^ 2)) R := by
    apply (integrable_map_measure (by fun_prop) hn.aemeasurable).mpr
    change Integrable (fun y : ℝ => min 1 ((-y) ^ 2)) M
    simpa only [neg_sq] using hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (ENNReal.ofReal _ • M + ENNReal.ofReal _ • R) {0} = 0
    simp [hmap, M, h0]
  · change (ENNReal.ofReal _ • M + ENNReal.ofReal _ • R) {-1} = 0
    simp [hmap, M, hm, hp]
  · change (ENNReal.ofReal _ • M + ENNReal.ofReal _ • R) {1} = 0
    simp [hmap, M, hm, hp]
  · exact (hi.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hiR.smul_measure ENNReal.ofReal_ne_top)

theorem levyExponent_stableTripleSupercritical {θ h : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    levyExponent (stableTripleSupercritical θ h) u =
      -((|u| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) * SignType.sign u)) := by
  let M := (stableLevyTriple θ).Pi
  let R := M.map (fun x => -x)
  have hv := isValidRealLevyTriple_stableLevyTriple ⟨hθ, hθ₂.le⟩
  have hi (v : ℝ) : Integrable (fourierJump v) M := integrable_fourierJump hv.2.2.2 v
  have hir : Integrable (fourierJump u) R := by
    apply (integrable_map_measure (measurable_fourierJump u).aestronglyMeasurable measurable_neg.aemeasurable).mpr
    change Integrable (fun y : ℝ => fourierJump u (-y)) M
    simp_rw [fourierJump_neg]
    exact hi (-u)
  have hIr : (∫ y, fourierJump u y ∂R) = ∫ y, fourierJump (-u) y ∂M := by
    rw [integral_map measurable_neg.aemeasurable (measurable_fourierJump u).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fourierJump_neg u)
  have hσ : (stableLevyTriple θ).σ = 0 := ite_eq_right hθ₂.ne
  obtain ⟨hwp, hwm⟩ := stableWeights_nonneg hθ hθ₂ hh hg
  have hsplit : levyExponent (stableTripleSupercritical θ h) u =
      (stableWeightPlus θ h : ℂ) * levyExponent (stableLevyTriple θ) u +
      (stableWeightMinus θ h : ℂ) * levyExponent (stableLevyTriple θ) (-u) := by
    simp only [levyExponent, stableTripleSupercritical, hσ, NNReal.coe_zero, Complex.ofReal_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, neg_zero, zero_add]
    change Complex.I * ↑((stableWeightPlus θ h - stableWeightMinus θ h) * (stableLevyTriple θ).b) * u +
      (∫ y, fourierJump u y ∂(ENNReal.ofReal (stableWeightPlus θ h) • M +
        ENNReal.ofReal (stableWeightMinus θ h) • R)) = _
    rw [integral_add_measure (hi u |>.smul_measure ENNReal.ofReal_ne_top)
      (hir.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, hIr,
      ENNReal.toReal_ofReal hwp, ENNReal.toReal_ofReal hwm]
    simp only [Complex.real_smul, fourierJump, M]
    push_cast
    ring
  rw [hsplit, levyExponent_stableLevyTriple ⟨hθ, hθ₂.le⟩, levyExponent_stableLevyTriple ⟨hθ, hθ₂.le⟩]
  exact stable_fourier_phase (by linarith) (sin_stableIndex_neg hθ hθ₂).ne u

/-- The branch weights of the stable Lévy triple give the density multipliers
in the supercritical compensated power integrals. -/
theorem stableTripleSupercritical_density_weights {θ : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2)
    (h : ℝ) :
    stableWeightPlus θ h * levyConst θ =
      KappaTheta.densityConstant θ * Real.sin (Real.pi * (θ - h)) ∧
    stableWeightMinus θ h * levyConst θ =
      KappaTheta.densityConstant θ * Real.sin (Real.pi * h) := by
  have hn : Real.Gamma (-θ) ≠ 0 := (BGW.Analysis.StableKernel.Gamma_neg_pos hθ hθ₂).ne'
  have hc : (-Real.sin (Real.pi * θ))⁻¹ * levyConst θ = KappaTheta.densityConstant θ := by
    rw [levyConst, inv_neg, ← densityConstant_mul_gamma_neg (by linarith : 0 < θ) hθ₂ hθ.ne',
      mul_inv_cancel_right₀ hn]
  constructor <;> simp only [stableWeightPlus, stableWeightMinus] <;>
    rw [div_eq_mul_inv, mul_assoc, hc, mul_comm]

end GrowthFragmentationMartingales.P52
