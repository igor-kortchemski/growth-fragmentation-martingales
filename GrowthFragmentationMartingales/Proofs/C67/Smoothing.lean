/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- A bounded transform discrepancy that is sublinear at zero vanishes
under a smoothing inequality with mean-one weights and a strict power
moment contraction. -/
theorem smoothing_discrepancy_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    {p : ℝ} (hp : 0 < p) {k : ℝ≥0∞} (hk : k < 1)
    (hmean : (∫⁻ w, ∑' j, W w j ∂μ) = 1)
    (hpower : (∫⁻ w, ∑' j, W w j ^ p ∂μ) = k)
    {D : ℝ≥0∞ → ℝ≥0∞} (hbounded : ∀ t, D t ≤ 1)
    (hsmall : ∀ e : ℝ≥0∞, 0 < e → ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ⊤ ∧
      ∀ t ≤ d, D t ≤ e * t)
    (hstep : ∀ t, D t ≤ ∫⁻ w, ∑' j, D (t * W w j) ∂μ)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) : D t = 0 := by
  have improve {e C : ℝ≥0∞} (h : ∀ s, D s ≤ e * s + C * s ^ p) (s : ℝ≥0∞) :
      D s ≤ e * s + (C * k) * s ^ p := by
    refine (hstep s).trans ((lintegral_mono fun w => ENNReal.tsum_le_tsum
      fun j => h (s * W w j)).trans_eq ?_)
    have hm : Measurable (fun w => (e * s) * ∑' j, W w j) :=
      (Measurable.tsum hW).const_mul _
    have hm' : Measurable (fun w => ∑' j, W w j ^ p) :=
      Measurable.tsum fun j => ENNReal.continuous_rpow_const.measurable.comp (hW j)
    have hsum (w : Ω) : (∑' j, (e * (s * W w j) + C * (s * W w j) ^ p)) =
        (e * s) * (∑' j, W w j) + (C * s ^ p) * (∑' j, W w j ^ p) := by
      simp only [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_add,
        ENNReal.tsum_mul_left]
    simp_rw [hsum]
    rw [lintegral_add_left hm, lintegral_const_mul _ (Measurable.tsum hW),
      lintegral_const_mul _ hm', hmean, hpower, mul_one]
    ac_rfl
  have bound (e : ℝ≥0∞) (he : 0 < e) : D t ≤ e * t := by
    obtain ⟨d, hd, hdtop, hsmall'⟩ := hsmall e he
    let C := (d ^ p)⁻¹
    have hC : C ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg hd hp.le).ne'
    have hCd : C * d ^ p = 1 := ENNReal.inv_mul_cancel
      (ENNReal.rpow_pos_of_nonneg hd hp.le).ne' (ENNReal.rpow_ne_top_of_nonneg hp.le hdtop)
    have hstart (s : ℝ≥0∞) : D s ≤ e * s + C * s ^ p := by
      by_cases hs : s ≤ d
      · exact (hsmall' s hs).trans (le_add_right le_rfl)
      · exact (hbounded s).trans (hCd ▸
          ((mul_le_mul_right (ENNReal.rpow_le_rpow (le_of_not_ge hs) hp.le) C).trans
            (le_add_left le_rfl)))
    have hn (n : ℕ) (s : ℝ≥0∞) : D s ≤ e * s + (C * k ^ n) * s ^ p := by
      induction n generalizing s with
      | zero => simpa only [pow_zero, mul_one] using hstart s
      | succ n ih =>
        rw [pow_succ, ← mul_assoc]
        exact improve ih s
    have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk
    have hlim₁ := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
    rw [mul_zero] at hlim₁
    have hlim₂ := ENNReal.Tendsto.mul_const hlim₁
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le ht))
    rw [zero_mul] at hlim₂
    have hlim₃ := hlim₂.const_add (e * t)
    rw [add_zero] at hlim₃
    exact ge_of_tendsto' hlim₃ fun n => hn n t
  have hInv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hlim := ENNReal.Tendsto.mul_const hInv (Or.inr ht)
  rw [zero_mul] at hlim
  have hzero : D t ≤ 0 := ge_of_tendsto' hlim fun n =>
    bound ((↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
  exact nonpos_iff_eq_zero.mp hzero

end GrowthFragmentationMartingales.C67
