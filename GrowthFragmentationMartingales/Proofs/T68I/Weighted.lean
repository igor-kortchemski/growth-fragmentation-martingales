/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68I.Stopping
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Use joint convergence for tests weighted by truncated densities. The mean-one
identities express the omitted mass in terms of the truncated means.
-/

public section

open Set Filter Topology MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68I

private theorem mean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Ω → ℝ≥0} (hm : AEMeasurable d μ) (hd : (∫⁻ w, (d w : ℝ≥0∞) ∂μ) = 1) :
    Integrable (fun w => (d w : ℝ)) μ ∧ (∫ w, (d w : ℝ) ∂μ) = 1 := by
  have hf : AEMeasurable (fun w => (d w : ℝ≥0∞)) μ :=
    measurable_coe_nnreal_ennreal.comp_aemeasurable hm
  have hfin : ∀ᵐ w ∂μ, (d w : ℝ≥0∞) < ⊤ := Eventually.of_forall fun _ => ENNReal.coe_lt_top
  constructor
  · have H := integrable_toReal_of_lintegral_ne_top hf (hd ▸ ENNReal.one_ne_top)
    simpa only [ENNReal.coe_toReal] using H
  · simpa only [ENNReal.coe_toReal, hd, ENNReal.toReal_one] using integral_toReal hf hfin

private theorem cutoff_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d b : Ω → ℝ} (hd : Integrable d μ) (hmean : (∫ w, d w ∂μ) = 1)
    (hn : ∀ w, 0 ≤ d w) (hb : AEStronglyMeasurable b μ) {C M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ w, |b w| ≤ C) :
    |(∫ w, d w * b w ∂μ) - ∫ w, min (d w) M * b w ∂μ| ≤
      C * (1 - ∫ w, min (d w) M ∂μ) := by
  have hmin : Integrable (fun w => min (d w) M) μ :=
    hd.mono' ((hd.aemeasurable.min aemeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn w) hM)]
        exact min_le_left _ _)
  have hmul {g : Ω → ℝ} (hg : Integrable g μ) (hg0 : ∀ w, 0 ≤ g w) :
      Integrable (fun w => g w * b w) μ := by
    refine (hg.const_mul C).mono' (hg.aestronglyMeasurable.mul hb)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 w), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound w) (hg0 w)
  rw [← integral_sub (hmul hd hn) (hmul hmin fun w => le_min (hn w) hM),
    ← hmean, ← integral_sub hd hmin, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg ?_
    ((hd.sub hmin).const_mul C) ?_)
  · exact Eventually.of_forall fun w => abs_nonneg _
  · exact Eventually.of_forall fun w => by
      change |d w * b w - min (d w) M * b w| ≤ C * (d w - min (d w) M)
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound w) (sub_nonneg.mpr (min_le_left _ _))

/-- Joint convergence and convergence of the density means pass to weighted path tests. -/
theorem tendsto_weighted_integral {E Ω W : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace W] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure W} [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → ℝ≥0 → E} {Z : W → ℝ≥0 → E}
    {D : ℕ → Ω → ℝ≥0} {V : W → ℝ≥0}
    (h : TendstoInLawJoint atTop μ Y D ν Z V)
    (hD : ∀ n, (∫⁻ w, (D n w : ℝ≥0∞) ∂μ n) = 1)
    (hV : (∫⁻ w, (V w : ℝ≥0∞) ∂ν) = 1) (φ : CadlagPath E →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, (D n w : ℝ) * φ (CadlagPath.ofFun (Y n w)) ∂μ n)
      atTop (𝓝 (∫ w, (V w : ℝ) * φ (CadlagPath.ofFun (Z w)) ∂ν)) := by
  let C := ‖φ‖
  let F (f : ℝ≥0 → E) := φ (CadlagPath.ofFun f)
  let A (n : ℕ) := ∫ w, (D n w : ℝ) * F (Y n w) ∂μ n
  let B := ∫ w, (V w : ℝ) * F (Z w) ∂ν
  let A' (M : ℝ) (n : ℕ) := ∫ w, min (D n w : ℝ) M * F (Y n w) ∂μ n
  let B' (M : ℝ) := ∫ w, min (V w : ℝ) M * F (Z w) ∂ν
  let L (M : ℝ) (n : ℕ) := ∫ w, min (D n w : ℝ) M ∂μ n
  let R (M : ℝ) := ∫ w, min (V w : ℝ) M ∂ν
  have hcut (M : ℝ) (hM : 0 ≤ M) (ψ : CadlagPath E →ᵇ ℝ) :
      Tendsto (fun n => ∫ w, min (D n w : ℝ) M * ψ (CadlagPath.ofFun (Y n w)) ∂μ n)
        atTop (𝓝 (∫ w, min (V w : ℝ) M * ψ (CadlagPath.ofFun (Z w)) ∂ν)) := by
    refine h.tendsto_integral (Φ := fun z => min (z.2 : ℝ) M * ψ (CadlagPath.ofFun z.1))
      ?_ (C := M * ‖ψ‖) ?_ ?_
    · have he (z : CadlagPath E × ℝ≥0) : CadlagPath.ofFun (⇑z.1) = z.1 := by
        exact DFunLike.ext _ _ (congrFun (CadlagPath.coe_ofFun z.1.isCadlag))
      simp only [he]
      fun_prop
    · intro f d _
      change |min (d : ℝ) M * ψ (CadlagPath.ofFun f)| ≤ _
      have hnon : 0 ≤ min (d : ℝ) M := le_min d.coe_nonneg hM
      rw [abs_mul, abs_of_nonneg hnon]
      exact mul_le_mul (min_le_right _ _) (ψ.norm_coe_le_norm _) (abs_nonneg _) hM
    · filter_upwards [h.aePath_limit.2] with w hw u d hu hp hd
      exact ((NNReal.continuous_coe.tendsto _).comp hd |>.min tendsto_const_nhds).mul
        ((ψ.continuous.tendsto _).comp (tendsto_ofFun hu hw hp))
  have hR : Tendsto (fun M : ℕ => R M) atTop (𝓝 1) := by
    have H := mean_one h.aemeasurable_mark_limit hV
    rw [← H.2]
    refine tendsto_integral_of_dominated_convergence (fun w => (V w : ℝ))
      (fun M => (h.aemeasurable_mark_limit.coe_nnreal_real.min aemeasurable_const).aestronglyMeasurable)
      H.1 (fun M => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · change ‖min (V w : ℝ) (M : ℝ)‖ ≤ _
      have hnon : 0 ≤ min (V w : ℝ) (M : ℝ) := le_min (V w).coe_nonneg (Nat.cast_nonneg M)
      rw [Real.norm_eq_abs, abs_of_nonneg hnon]
      exact min_le_left _ _
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (V w : ℝ)] with M hM
      exact (min_eq_left hM).symm
  have hLA (M : ℝ) (hM : 0 ≤ M) : Tendsto (L M) atTop (𝓝 (R M)) := by
    simpa [L, R] using hcut M hM (1 : CadlagPath E →ᵇ ℝ)
  change Tendsto A atTop (𝓝 B)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hCR : Tendsto (fun M : ℕ => C * (1 - R M)) atTop (𝓝 (C * (1 - 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hR)
  have he : 0 < ε / 4 := by positivity
  have hC0 : C * (1 - 1) < ε / 4 := by
    rw [sub_self, mul_zero]
    exact he
  obtain ⟨M, hM⟩ := (hCR.eventually_lt_const hC0).exists
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have htail : Tendsto (fun n => C * (1 - L M n)) atTop (𝓝 (C * (1 - R M))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hLA M hM0))
  filter_upwards [htail.eventually_lt_const (show C * (1 - R M) < ε / 4 from hM),
    Metric.tendsto_nhds.1 (hcut M hM0 φ) (ε / 4) he] with n hn hn'
  have h₁ : |A n - A' M n| ≤ C * (1 - L M n) :=
    cutoff_error (mean_one (h.aemeasurable_mark n) (hD n)).1
      (mean_one (h.aemeasurable_mark n) (hD n)).2 (fun w => (D n w).2)
      (φ.continuous.measurable.comp_aemeasurable (h.aePath n).aemeasurable_ofFun).aestronglyMeasurable
      hM0 (fun _ => φ.norm_coe_le_norm _)
  have h₂ : |B - B' M| ≤ C * (1 - R M) :=
    cutoff_error (mean_one h.aemeasurable_mark_limit hV).1 (mean_one h.aemeasurable_mark_limit hV).2
      (fun w => (V w).2)
      (φ.continuous.measurable.comp_aemeasurable h.aePath_limit.aemeasurable_ofFun).aestronglyMeasurable
      hM0 (fun _ => φ.norm_coe_le_norm _)
  change dist (A' M n) (B' M) < ε / 4 at hn'
  rw [Real.dist_eq]
  have htri := (abs_sub_le (A n) (A' M n) B).trans
    (add_le_add_right (abs_sub_le (A' M n) (B' M) B) _)
  rw [abs_sub_comm (B' M) B] at htri
  rw [Real.dist_eq] at hn'
  linarith

end GrowthFragmentationMartingales.T68I
