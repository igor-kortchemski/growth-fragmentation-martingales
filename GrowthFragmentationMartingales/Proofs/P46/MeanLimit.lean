/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.N20

private theorem le_min_add_rpow (y R : ℝ≥0∞) {p : ℝ} (hp : 1 < p)
    (hR : 0 < R) (hRt : R ≠ ⊤) : y ≤ min y R + y ^ p * R ^ (1 - p) := by
  by_cases hy : y ≤ R
  · rw [min_eq_left hy]
    exact le_self_add
  · have hyR := (lt_of_not_ge hy).le
    obtain rfl | hyt := eq_or_ne y ⊤
    · simp [ENNReal.top_rpow_of_pos (zero_lt_one.trans hp),
        ENNReal.top_mul (ENNReal.rpow_pos hR hRt).ne']
    · refine le_trans ?_ le_add_self
      calc
        y = y ^ p * y ^ (1 - p) := by
          rw [← ENNReal.rpow_add _ _ (hR.trans_le hyR).ne' hyt, show p + (1 - p) = 1 by ring,
            ENNReal.rpow_one]
        _ ≤ _ := by
          apply mul_le_mul' le_rfl
          rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hyR (sub_nonneg.mpr hp.le))

/-- A common mean passes to the almost-sure limit under a uniform moment of order greater
than one. The argument applies to the restriction of the law to any measurable event. -/
theorem lintegral_eq_of_uniform_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞}
    {p : ℝ} (hp : 1 < p) {C M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hF : ∀ n, Measurable (F n)) (hmean : ∀ n, ∫⁻ w, F n w ∂μ = C)
    (hmoment : ∀ n, (∫⁻ w, F n w ^ p ∂μ) ≤ M)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (G w))) :
    ∫⁻ w, G w ∂μ = C := by
  apply le_antisymm
  · calc
      _ = ∫⁻ w, liminf (fun n => F n w) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun _ hw => hw.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ w, F n w ∂μ) atTop := lintegral_liminf_le hF
      _ = C := by simp_rw [hmean]; exact (tendsto_const_nhds (f := (atTop : Filter ℕ))).liminf_eq
  have hc (r : ℝ) (hr : 0 < r) : C ≤ (∫⁻ w, G w ∂μ) + M * ENNReal.ofReal (r ^ (1 - p)) := by
    let R := ENNReal.ofReal r
    have hR : 0 < R := ENNReal.ofReal_pos.mpr hr
    have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
    have hclip := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n w => min (F n w) R) (f := fun w => min (G w) R)
      (fun _ => R) (fun n => (hF n).min measurable_const)
      (fun _ => ae_of_all _ fun _ => min_le_right _ _)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top hRt (measure_ne_top μ _))
      (hlim.mono fun _ hw => hw.min tendsto_const_nhds)
    rw [← ENNReal.ofReal_rpow_of_pos hr]
    change C ≤ (∫⁻ w, G w ∂μ) + M * R ^ (1 - p)
    have hclip' : Tendsto (fun n => (∫⁻ w, min (F n w) R ∂μ) + M * R ^ (1 - p))
        atTop (𝓝 ((∫⁻ w, min (G w) R ∂μ) + M * R ^ (1 - p))) :=
      hclip.add tendsto_const_nhds
    refine (ge_of_tendsto' hclip' fun n => ?_).trans
      (add_le_add (lintegral_mono fun _ => min_le_left _ _) le_rfl)
    rw [← hmean n]
    calc
      _ ≤ ∫⁻ w, min (F n w) R + F n w ^ p * R ^ (1 - p) ∂μ :=
        lintegral_mono fun w => le_min_add_rpow (F n w) R hp hR hRt
      _ = (∫⁻ w, min (F n w) R ∂μ) + (∫⁻ w, F n w ^ p ∂μ) * R ^ (1 - p) := by
        rw [lintegral_add_left ((hF n).min measurable_const), lintegral_mul_const _ ((hF n).pow_const p)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' (hmoment n) le_rfl)
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (1 - p))) atTop (𝓝 0) := by
    rw [show 1 - p = -(p - 1) by ring, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp))
  have hl := tendsto_const_nhds (x := ∫⁻ w, G w ∂μ) (f := (atTop : Filter ℝ))
    |>.add (ENNReal.Tendsto.const_mul ht (a := M) (Or.inr hM))
  apply ge_of_tendsto (by simpa only [mul_zero, add_zero] using hl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact hc r hr

end GrowthFragmentationMartingales.N20
