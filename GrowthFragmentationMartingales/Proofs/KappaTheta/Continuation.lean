/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Beta
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace GrowthFragmentationMartingales.KappaTheta

/-- A quadratic remainder at the singular endpoint permits continuation of its Mellin
transform to the half-plane `-2 < re z`. -/
theorem analyticOnNhd_mellin_of_quadratic {f : ℝ → ℂ}
    (hi : LocallyIntegrableOn f (Ioi 0))
    (hf : f =O[𝓝[>] 0] fun t => t ^ (2 : ℝ))
    (hzero : ∀ t ≥ 1, f t = 0) :
    AnalyticOnNhd ℂ (mellin f) {z : ℂ | -2 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  have hb : -(2 : ℝ) < z.re := hz
  have htop : f =O[atTop] fun t => t ^ (-(z.re + 1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [hzero t ht, norm_zero, zero_mul]
  exact (mellin_differentiableAt_of_isBigO_rpow hi htop (by linarith)
    (by simpa only [neg_neg] using hf) hb).differentiableWithinAt

/-- The factor `z * (z + 1)` removes the two potential poles of the Gamma factor
in a Beta expression. An identity on the convergent half-plane then extends
throughout the half-plane of quadratic compensation. -/
theorem continue_compensated_mellin {f : ℝ → ℂ} {g : ℂ → ℂ}
    (hi : LocallyIntegrableOn f (Ioi 0))
    (hf : f =O[𝓝[>] 0] fun t => t ^ (2 : ℝ))
    (hzero : ∀ t ≥ 1, f t = 0)
    (hg : AnalyticOnNhd ℂ g {z : ℂ | -2 < z.re})
    (heq : ∀ z : ℂ, 0 < z.re → z * (z + 1) * mellin f z = g z)
    {z : ℂ} (hz : -2 < z.re) :
    z * (z + 1) * mellin f z = g z := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w * (w + 1) * mellin f w) {w : ℂ | -2 < w.re} :=
    (analyticOnNhd_id.mul (analyticOnNhd_id.add analyticOnNhd_const)).mul
      (analyticOnNhd_mellin_of_quadratic hi hf hzero)
  have hc : Convex ℝ {w : ℂ | -2 < w.re} :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  have hnear : (fun w : ℂ => w * (w + 1) * mellin f w) =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < (1 : ℂ).re by simp)] with w hw
    exact heq w hw
  exact ha.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected
    (show -2 < (1 : ℂ).re by norm_num) hnear hz

end GrowthFragmentationMartingales.KappaTheta
