/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

theorem rpow_tsum_mul_le {a z : ℕ → ℝ≥0∞} {s : ℝ} (hs : 1 ≤ s) :
    (∑' j, a j * z j) ^ s ≤ (∑' j, a j) ^ (s - 1) * (∑' j, a j * z j ^ s) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have hθ : 0 < s⁻¹ := inv_pos.mpr hs₀
  have hη : 0 ≤ 1 - s⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hs.le)
  have he (j : ℕ) : (a j * z j ^ s) ^ s⁻¹ * a j ^ (1 - s⁻¹) = a j * z j := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hs₀.ne', ENNReal.rpow_one, mul_right_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ hθ.le hη, add_sub_cancel, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := (Measure.count : Measure ℕ))
    (f := fun j => a j * z j ^ s) (g := a) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable hθ.le hη (by ring)
  simp_rw [he, lintegral_count] at h
  have h' := ENNReal.rpow_le_rpow h hs₀.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hs₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hs₀.ne', ENNReal.rpow_one, show (1 - s⁻¹) * s = s - 1 by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hs₀.ne'], mul_comm] at h'

theorem exists_rpow_add_le_mul (ρ : ℝ≥0∞) (hρ : ρ < 1) {s : ℝ} (hs : 1 ≤ s) :
    ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧ B * ρ < 1 ∧
      ∀ x y : ℝ≥0∞, (x + y) ^ s ≤ B * x ^ s + C * y ^ s := by
  let f (z : ℝ≥0∞) := z ^ (s - 1) * ρ
  have hf : Continuous f := (ENNReal.continuous_mul_const hρ.ne_top).comp ENNReal.continuous_rpow_const
  have h₁ : f 1 < 1 := by simpa [f] using hρ
  have hlim : Tendsto (fun u : ℝ => f (ENNReal.ofReal u)) (𝓝[>] 1) (𝓝 (f 1)) := by
    have ht : Tendsto (fun u : ℝ => f (ENNReal.ofReal u)) (𝓝[>] 1) (𝓝 (f (ENNReal.ofReal 1))) :=
      ((hf.comp ENNReal.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [ENNReal.ofReal_one] using ht
  obtain ⟨u, hu, hlu⟩ := ((hlim.eventually (gt_mem_nhds h₁)).and self_mem_nhdsWithin).exists
  have hu₁ : 1 < u := hlu
  let b := ENNReal.ofReal u
  let a := b⁻¹
  let d := 1 - a
  have hb : 1 < b := by simpa [b] using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu₁)).mpr hu₁
  have hbfin : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha : a < 1 := by simpa [a] using ENNReal.inv_lt_inv.mpr hb
  have ha₀ : a ≠ 0 := ENNReal.inv_ne_zero.mpr hbfin
  have hafin : a ≠ ⊤ := ha.ne_top
  have hd : d ≠ 0 := (tsub_pos_of_lt ha).ne'
  have hdfin : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine ⟨b ^ (s - 1), d⁻¹ ^ (s - 1),
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hs) hbfin,
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hs) (ENNReal.inv_ne_top.mpr hd), hu, fun x y => ?_⟩
  have he (v z : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ⊤) :
      v * (v⁻¹ * z) ^ s = v⁻¹ ^ (s - 1) * z ^ s := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hs), ← mul_assoc,
      ENNReal.rpow_sub _ _ (ENNReal.inv_ne_zero.mpr hvt) (ENNReal.inv_ne_top.mpr hv),
      ENNReal.rpow_one, div_eq_mul_inv, inv_inv, mul_comm v]
  have hh := ENNReal.rpow_arith_mean_le_arith_mean2_rpow a d (a⁻¹ * x) (d⁻¹ * y)
    (add_tsub_cancel_of_le ha.le) hs
  rwa [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel ha₀ hafin, ENNReal.mul_inv_cancel hd hdfin,
    one_mul, one_mul, he a x ha₀ hafin, he d y hd hdfin, show a⁻¹ = b by simp [a]] at hh

end GrowthFragmentationMartingales.N26
