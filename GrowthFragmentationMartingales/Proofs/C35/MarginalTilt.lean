/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.SpineCramer

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

variable {Ωm Ωp : Type} [MeasurableSpace Ωm] [MeasurableSpace Ωp]
  {νm : Measure Ωm} {νp : Measure Ωp} {c cm cp : Characteristics}
  {ηm : Ωm → Path} {ηp : Ωp → Path} {lm : Ωm → ℝ≥0∞} {lp : Ωp → ℝ≥0∞}
  {wm wp : ℝ}

/-- The two spine marginals have unit exponential moments at the signed root gap. -/
theorem lintegral_spine_critical_marginals
    (hm : IsDriver cm ηm lm νm) (hp : IsDriver cp ηp lp νp)
    (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    (t : ℝ≥0) :
    (∫⁻ v, expWeight ((wp - wm) * ηm v t) ∂νm) = 1 ∧
    (∫⁻ v, expWeight (-(wp - wm) * ηp v t) ∂νp) = 1 := by
  let _ := hm.isProbabilityMeasure
  let _ := hp.isProbabilityMeasure
  have hh (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ v, expWeight ((wp - wm) * ηm v t) * F (ηm v t) ∂νm) =
        ∫⁻ v, F (ηp v t) ∂νp := by
    have H := congrArg (fun P => ∫⁻ x, F x ∂P)
      (map_spine_marginal_tilt hm hp hsm hsp hrm hrp hmp hr hstrip t)
    have hD : Measurable (fun v => expWeight ((wp - wm) * ηm v t)) :=
      ((hm.measurable t).const_mul _).exp.ennreal_ofReal
    change (∫⁻ x, F x ∂(νm.withDensity (fun v => expWeight ((wp - wm) * ηm v t))).map
      (fun v => ηm v t)) = ∫⁻ x, F x ∂νp.map (fun v => ηp v t) at H
    rw [lintegral_map hF (hm.measurable t), lintegral_map hF (hp.measurable t)] at H
    rw [lintegral_withDensity_eq_lintegral_mul _ hD
      (show Measurable (fun v => F (ηm v t)) from hF.comp (hm.measurable t))] at H
    exact H
  refine ⟨by simpa using hh (fun _ => 1) measurable_const, ?_⟩
  rw [← hh (fun x => expWeight (-(wp - wm) * x))
    ((measurable_const.mul measurable_id).exp.ennreal_ofReal)]
  calc
    _ = ∫⁻ _ : Ωm, (1 : ℝ≥0∞) ∂νm := by
      apply lintegral_congr
      intro v
      unfold expWeight
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    _ = 1 := by simp

end GrowthFragmentationMartingales.N22
