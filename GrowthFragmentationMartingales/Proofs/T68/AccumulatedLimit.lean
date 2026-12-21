/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.ClockEndpoint
public import PlanarMapsGrowthFragmentations.Paths.StoppedIntegral
public import PlanarMapsGrowthFragmentations.Paths.LawMapping

public section

open Filter MeasureTheory Set Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

open K4InverseSampling K11StoppedIntegral LampertiPath

set_option backward.isDefEq.respectTransparency false

private theorem eq_integral_of_le {f g : Path} {T t : ℝ≥0} (ht : t ≤ T)
    (h : ∀ s ≤ T, f s = g s) :
    stoppedIntegral f T t = ∫ s in (0 : ℝ)..(t : ℝ), 1 / g s.toNNReal := by
  rw [stoppedIntegral, min_eq_left (NNReal.coe_le_coe.mpr ht)]
  apply intervalIntegral.integral_congr
  intro s hs
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hs' : s ∈ Icc (0 : ℝ) (t : ℝ) := by simpa only [uIcc_of_le ht0] using hs
  have H : s.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs'.1]
    exact hs'.2.trans (NNReal.coe_le_coe.mpr ht)
  exact congrArg (fun z : ℝ => 1 / z) (h _ H)

/-- On a compact interval with a positive lower bound, convergence of
perimeters in the Skorokhod topology gives uniform convergence of their
reciprocal integrals. The lower bound for approximants need only hold
eventually. -/
theorem tendstoUniformlyOn_reciprocalIntegral {u : ℕ → Path} {x : Path}
    (hu : ∀ n, IsCadlag (u n)) (hx : IsCadlag x) (hj : J1Tendsto u x)
    {T : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hl : ∀ t ≤ T, ε ≤ x t)
    (hln : ∀ᶠ n in atTop, ∀ t ≤ T, ε ≤ u n t) :
    TendstoUniformlyOn (fun n (t : ℝ≥0) => ∫ s in (0 : ℝ)..(t : ℝ), 1 / u n s.toNNReal)
      (fun (t : ℝ≥0) => ∫ s in (0 : ℝ)..(t : ℝ), 1 / x s.toNNReal) atTop (Iic T) := by
  let clip (x : ℝ) := max (ε/2) x
  have hclip : Continuous clip := continuous_const.max continuous_id
  have hb (x : ℝ) : ε/4 < clip x := (show ε/4 < ε/2 by linarith).trans_le (le_max_left _ _)
  have H := tendstoUniformlyOn_stoppedIntegral (show 0 < ε/4 by positivity)
    (fun n => (hu n).continuous_comp hclip) (hx.continuous_comp hclip)
    (hj.comp_continuous hx hclip) (sn := fun _ => T) tendsto_const_nhds
    (fun n t _ => hb (u n t)) (fun t _ => hb (x t)) T
  apply (H.congr ?_).congr_right
  · intro t ht
    exact eq_integral_of_le ht (fun s hs =>
      max_eq_right ((half_le_self hε.le).trans (hl s hs)))
  · filter_upwards [hln] with n hn t ht
    exact eq_integral_of_le ht (fun s hs =>
      max_eq_right ((half_le_self hε.le).trans (hn s hs)))

/-- Uniform approximation of the accumulated clock by reciprocal integrals
gives the calibrated clock limit on a compact live interval. -/
theorem tendstoUniformlyOn_accumulatedHeight {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    (hcell : IsCadlag (cellProcess (-θ) 1 y ζ))
    {qtime speed T : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed)
    (hT : T ∈ beforeAbsorption (lampertiTotal (-θ) y ζ / qtime))
    (u : ℕ → Path) (hu : ∀ n, IsCadlag (u n))
    (hScaling : J1Tendsto u (fun t => cellProcess (-θ) 1 y ζ (qtime*t)))
    {ε : ℝ} (hε : 0 < ε) (hl : ∀ t ≤ T, ε ≤ cellProcess (-θ) 1 y ζ (qtime*t))
    (hln : ∀ᶠ n in atTop, ∀ t ≤ T, ε ≤ u n t)
    (H : ℕ → ℝ≥0 → ℝ≥0)
    (hApprox : TendstoUniformlyOn (fun n t => (H n t : ℝ) - ((qtime : ℝ) / speed) *
      ∫ s in (0 : ℝ)..(t : ℝ), 1 / u n s.toNNReal) (fun _ => 0) atTop (Iic T)) :
    TendstoUniformlyOn H (calibratedHeight θ y qtime speed) atTop (Iic T) := by
  let X (t : ℝ≥0) := cellProcess (-θ) 1 y ζ (qtime*t)
  have hX : IsCadlag X := isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
    (fun a b hab => mul_le_mul_of_nonneg_left hab qtime.2)
  have Hconv := tendstoUniformlyOn_reciprocalIntegral hu hX hScaling hε hl hln
  let a := (qtime : ℝ) / (speed : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at Hconv hApprox ⊢
  intro e he
  filter_upwards [Hconv (e / (2*a)) (by positivity), hApprox (e/2) (half_pos he)] with n h1 h2 t ht
  have ht' : t ∈ beforeAbsorption (lampertiTotal (-θ) y ζ / qtime) :=
    (ENNReal.coe_le_coe.mpr ht).trans_lt hT
  rw [NNReal.dist_eq, calibratedHeight_eq_integral hy hcell hq hspeed ht', abs_sub_comm]
  have h1' := h1 t ht
  have h2' := h2 t ht
  rw [Real.dist_eq, abs_lt] at h1'
  rw [Real.dist_eq, zero_sub, abs_neg, abs_lt] at h2'
  have htwo : 0 < 2*a := by positivity
  have hupper := (lt_div_iff₀ htwo).mp h1'.2
  have hlower : -(e/(2*a)) * (2*a) < _ := mul_lt_mul_of_pos_right h1'.1 htwo
  rw [neg_mul, div_mul_cancel₀ _ htwo.ne'] at hlower
  change |(H n t : ℝ) - a * (∫ s in (0:ℝ)..(t:ℝ), 1 / X s.toNNReal)| < e
  change -(e/2) < (H n t : ℝ) - a * (∫ s in (0:ℝ)..(t:ℝ), 1 / u n s.toNNReal) ∧
    (H n t : ℝ) - a * (∫ s in (0:ℝ)..(t:ℝ), 1 / u n s.toNNReal) < e/2 at h2'
  exact abs_lt.mpr ⟨by linarith [hupper, h2'.1], by linarith [hlower, h2'.2]⟩

end GrowthFragmentationMartingales.T68
