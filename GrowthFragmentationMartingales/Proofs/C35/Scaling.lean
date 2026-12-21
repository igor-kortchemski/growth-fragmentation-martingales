/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Survival

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N5

/-- A unit-start spine tail equivalent gives the population mean equivalent from every
positive starting size, with a common constant. -/
theorem tendsto_mean_ratio_of_spine_tail {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : Ω' → Path} {l : Ω' → ℝ≥0∞} {w r α x γ C : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hs : c'.IsShiftOf c w) (hx : 0 < x)
    (hξ : IsCellDriving c ξ ζ μ) (hη : IsDriver c' η l ν)
    (htail : Tendsto (fun u : ℝ≥0 => (ν {v | (u : ℝ≥0∞) < lampertiTotal α (η v) (l v)}).toReal /
      (u : ℝ) ^ γ) atTop (𝓝 C)) :
    Tendsto (fun t : ℝ≥0 => (∫ v, (popSum α x (ξ v) (ζ v) w t).toReal ∂μ) /
      (x ^ (w + α * γ) * (t : ℝ) ^ γ)) atTop (𝓝 C) := by
  let b := clockScale α x
  have hb : (0 : ℝ) < x ^ α := Real.rpow_pos_of_pos hx _
  have hbval : (b : ℝ) = x ^ α := Real.coe_toNNReal _ hb.le
  have ht : Tendsto (fun t : ℝ≥0 => b * t) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simpa only [NNReal.coe_mul, hbval, id_eq] using
      (tendsto_const_mul_atTop_of_pos hb).mpr
        (NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0))))
  refine (htail.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht0
  have he := (integral_popSum_eq_survival (α := α) hw hroot hneg hr hstrip hs hx hξ hη t).2
  change _ / (↑(b * t) : ℝ) ^ γ = _ / _
  rw [he, NNReal.coe_mul, hbval, Real.mul_rpow hb.le t.coe_nonneg, ← Real.rpow_mul hx.le,
    Real.rpow_add hx]
  have hxw := (Real.rpow_pos_of_pos hx w).ne'
  have hxa := (Real.rpow_pos_of_pos hx (α * γ)).ne'
  have htt := (Real.rpow_pos_of_pos (by exact_mod_cast ht0 : (0 : ℝ) < t) γ).ne'
  field_simp
  rw [mul_comm t]

end GrowthFragmentationMartingales.N22
