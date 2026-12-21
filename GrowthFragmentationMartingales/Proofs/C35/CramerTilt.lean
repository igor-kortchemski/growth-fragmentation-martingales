/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Sampling
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N13 DriverLLN BGW.Skorokhod

variable {Ωm Ωp : Type} [MeasurableSpace Ωm] [MeasurableSpace Ωp]
  {νm : Measure Ωm} {νp : Measure Ωp} {c cm cp : Characteristics}
  {ηm : Ωm → Path} {ηp : Ωp → Path} {lm : Ωm → ℝ≥0∞} {lp : Ωp → ℝ≥0∞}
  {wm wp : ℝ}

/-- The endpoint tilt by the difference of the roots carries the lower-spine marginal
to the upper-spine marginal at every deterministic time. -/
theorem map_spine_marginal_tilt (hm : IsDriver cm ηm lm νm) (hp : IsDriver cp ηp lp νp)
    (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    (t : ℝ≥0) :
    (νm.withDensity (fun v => ENNReal.ofReal (Real.exp ((wp - wm) * ηm v t)))).map
      (fun v => ηm v t) = νp.map (fun v => ηp v t) := by
  let X (v : Ωm) := ηm v t
  let Y (v : Ωp) := ηp v t
  let a := wp - wm
  let D v := ENNReal.ofReal (Real.exp (a * X v))
  let P := νm.withDensity D
  let _ := hm.isProbabilityMeasure
  let _ := hp.isProbabilityMeasure
  have ha : 0 ≤ a := sub_nonneg.mpr hmp
  have hX : Measurable X := hm.measurable t
  have hY : Measurable Y := hp.measurable t
  have hD : Measurable D := (hX.const_mul a).exp.ennreal_ofReal
  have hkM := killing_eq_zero_of_shift hrm hsm
  have hkP := killing_eq_zero_of_shift hrp hsp
  have hshift (q : ℝ) (hq : 0 ≤ q) : cm.Psi (q + a) = cp.Psi q := by
    rw [hsm _ (add_nonneg hq ha), hsp q hq]
    congr 1
    dsimp [a]
    ring
  have hfin (q : ℝ) (hq : q ∈ Icc 0 r) : cp.Psi q ≠ ⊤ := by
    rw [hsp q hq.1]
    exact hstrip _ hq
  have hmgf (q : ℝ) (hq : q ∈ Icc 0 r) :
      mgf X P q = Real.exp (t * (cp.Psi q).toReal) := by
    change (∫ v, Real.exp (q * X v) ∂(νm.withDensity D)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (v : Ωm) : (D v).toReal • Real.exp (q * X v) = Real.exp ((q + a) * X v) := by
      rw [smul_eq_mul, show (D v).toReal = Real.exp (a * X v) from
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    change mgf (fun v => ηm v t) νm (q + a) = _
    rw [mgf_marginal cm ηm lm νm hm hkM t (add_nonneg hq.1 ha)
      ((hshift _ hq.1).symm ▸ hfin _ hq), hshift _ hq.1]
  have h0 : cp.Psi 0 = 0 := by simpa [hrp] using hsp 0 le_rfl
  have hP : IsProbabilityMeasure P := by
    have he := hmgf 0 ⟨le_rfl, hr.le⟩
    simp only [h0, EReal.toReal_zero, mul_zero, Real.exp_zero, mgf_zero', measureReal_def] at he
    have hf : P univ ≠ ⊤ := fun ht => by simp [ht] at he
    exact ⟨by rw [← ENNReal.ofReal_toReal hf, he, ENNReal.ofReal_one]⟩
  let _ := hP
  change P.map X = νp.map Y
  let _ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
  let _ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 hp.isProbabilityMeasure
  apply Measure.ext_of_charFun
  funext u
  rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
  refine N4.complexMGF_eq_imaginary_of_mgf hX hY hr (fun q hq => ?_)
    (fun q hq => hmgf q hq ▸ Real.exp_pos _) u
  exact (hmgf q hq).trans (mgf_marginal cp ηp lp νp hp hkP t hq.1 (hfin _ hq)).symm

/-- After independent exponential sampling, the two spine increment laws still differ
by the same exponential density. -/
theorem lintegral_sampled_spine_tilt (hm : IsDriver cm ηm lm νm) (hp : IsDriver cp ηp lp νp)
    (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    {a : ℝ} (ha : a < 0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Ωm × ℝ≥0, ENNReal.ofReal (Real.exp ((wp - wm) * ηm p.1 p.2)) * F (ηm p.1 p.2)
      ∂νm.prod (switchTimeLaw a)) =
      ∫⁻ p : Ωp × ℝ≥0, F (ηp p.1 p.2) ∂νp.prod (switchTimeLaw a) := by
  let _ := hm.isProbabilityMeasure
  let _ := hp.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have hMm : Measurable (fun p : Ωm × ℝ≥0 => ηm p.1 p.2) :=
    DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hm).comp measurable_fst).prodMk measurable_snd)
  have hMp : Measurable (fun p : Ωp × ℝ≥0 => ηp p.1 p.2) :=
    DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hp).comp measurable_fst).prodMk measurable_snd)
  have hW : Measurable (fun p : Ωm × ℝ≥0 =>
      ENNReal.ofReal (Real.exp ((wp - wm) * ηm p.1 p.2)) * F (ηm p.1 p.2)) :=
    ((hMm.const_mul (wp - wm)).exp.ennreal_ofReal).mul (hF.comp hMm)
  have hZ : Measurable (fun p : Ωp × ℝ≥0 => F (ηp p.1 p.2)) := hF.comp hMp
  rw [lintegral_prod_symm _ hW.aemeasurable, lintegral_prod_symm _ hZ.aemeasurable]
  apply lintegral_congr
  intro t
  have ht := map_spine_marginal_tilt hm hp hsm hsp hrm hrp hmp hr hstrip t
  have he := congrArg (fun m => ∫⁻ z, F z ∂m) ht
  rw [lintegral_map hF (hm.measurable t), lintegral_map hF (hp.measurable t)] at he
  have hD : Measurable (fun v => ENNReal.ofReal (Real.exp ((wp - wm) * ηm v t))) :=
    ((hm.measurable t).const_mul _).exp.ennreal_ofReal
  have hFt : Measurable (fun v => F (ηm v t)) := hF.comp (hm.measurable t)
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hFt] at he
  exact he

/-- Reversing the endpoint tilt gives the negative exponential weight needed for the
finite-lifetime upper-spine regime. -/
theorem lintegral_sampled_spine_tilt_reverse (hm : IsDriver cm ηm lm νm)
    (hp : IsDriver cp ηp lp νp) (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    {a : ℝ} (ha : a < 0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Ωp × ℝ≥0, ENNReal.ofReal (Real.exp (-(wp - wm) * ηp p.1 p.2)) * F (ηp p.1 p.2)
      ∂νp.prod (switchTimeLaw a)) =
      ∫⁻ p : Ωm × ℝ≥0, F (ηm p.1 p.2) ∂νm.prod (switchTimeLaw a) := by
  let G (z : ℝ) := ENNReal.ofReal (Real.exp (-(wp - wm) * z)) * F z
  have hG : Measurable G := by fun_prop
  rw [← lintegral_sampled_spine_tilt hm hp hsm hsp hrm hrp hmp hr hstrip ha hG]
  apply lintegral_congr
  intro p
  dsimp only [G]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]


end GrowthFragmentationMartingales.N22
