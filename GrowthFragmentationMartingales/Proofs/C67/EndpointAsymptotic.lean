/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.EndpointSeries
public import GrowthFragmentationMartingales.Proofs.C67.VolumeLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

public section

open Filter Set
open scoped Topology

namespace GrowthFragmentationMartingales.C67

/-- At the triangulation endpoint, the inner-volume transform on the
mean-one scale 4p²/3 tends to the reciprocal-biased stable transform. -/
theorem tendsto_triangleVolumePGF {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ =>
      triangleVolumePGF (n + 2) (Real.exp (-(3 * z / (4 * ((n : ℝ) + 2) ^ 2)))))
      atTop (𝓝 ((1 + Real.sqrt (2 * z)) * Real.exp (-Real.sqrt (2 * z)))) := by
  let P (n : ℕ) := (n : ℝ) + 2
  let v (n : ℕ) := (3 * z / 4) / P n ^ 2
  let s (n : ℕ) := Real.exp (-v n)
  let r (n : ℕ) := triangleRatio (s n)
  have hP₀ (n : ℕ) : 0 < P n := by unfold P; positivity
  have hP : Tendsto P atTop atTop := by
    simpa [P, Function.comp_def, Nat.cast_add] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hv₀ (n : ℕ) : 0 < v n := by unfold v; positivity
  have hv' : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hP)
  have hv : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv', Eventually.of_forall hv₀⟩
  have hs₀ (n : ℕ) : s n ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv₀ n).le)⟩
  have hs : Tendsto s atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs₀⟩
    simpa only [s, neg_zero, Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hv'.neg
  have hr : Tendsto r atTop (𝓝 1) := by
    have hc : Tendsto triangleRatio (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 (triangleRatio 1)) :=
      continuousOn_triangleRatio.continuousWithinAt (by simp)
    have hh := hc.comp hs
    rw [triangleRatio_one] at hh
    exact hh
  have hr₀ (n : ℕ) : 0 < r n := triangleRatio_pos (hs₀ n)
  have hr₁ (n : ℕ) : r n ≤ 1 := triangleRatio_le_one (hs₀ n)
  have hdef : Tendsto (fun n => P n ^ 2 * (1 - s n)) atTop (𝓝 (3 * z / 4)) := by
    have hh := (tendsto_one_sub_exp_neg_div.comp hv).const_mul (3 * z / 4)
    rw [mul_one] at hh
    apply hh.congr
    intro n
    change (3 * z / 4) * ((1 - s n) / v n) = P n ^ 2 * (1 - s n)
    unfold v
    field_simp [hz.ne', (hP₀ n).ne']
  have hden := (hr.const_mul (2 : ℝ)).const_add 1
  have hratio : Tendsto (fun n => 2 * r n ^ 3 / (1 + 2 * r n)) atTop
      (𝓝 (2 / 3)) := by
    convert ((hr.pow 3).const_mul (2 : ℝ)).div hden (by norm_num) using 1; norm_num
  have hsq : Tendsto (fun n => (P n * (1 - r n)) ^ 2) atTop (𝓝 (z / 2)) := by
    have hh := hratio.mul hdef
    rw [show (2 / 3 : ℝ) * (3 * z / 4) = z / 2 by ring] at hh
    apply hh.congr
    intro n
    have hEq := triangleRatio_deficit (hs₀ n)
    change (1 - r n) ^ 2 * (1 + 2 * r n) = 2 * r n ^ 3 * (1 - s n) at hEq
    calc
      _ = P n ^ 2 * (2 * r n ^ 3 * (1 - s n) / (1 + 2 * r n)) := by ring
      _ = _ := by
        rw [← hEq, mul_div_cancel_right₀ _ (by have := hr₀ n; positivity), mul_pow]
  have hroot : Tendsto (fun n => P n * (1 - r n)) atTop (𝓝 (Real.sqrt (z / 2))) := by
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun n =>
      Real.sqrt_sq (mul_nonneg (hP₀ n).le (sub_nonneg.mpr (hr₁ n)))
  have hb : Real.sqrt (z / 2) * (1 + 1) = Real.sqrt (2 * z) := by
    calc
      _ = Real.sqrt (z / 2) * Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_add_one_eq_two]
      _ = Real.sqrt (2 * z) := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hd : Tendsto (fun n => P n * (1 - r n ^ 2)) atTop (𝓝 (Real.sqrt (2 * z))) := by
    rw [← hb]
    apply (hroot.mul (hr.const_add 1)).congr
    intro n
    ring
  have hf : Tendsto (fun n : ℕ => (n : ℝ) / P n) atTop (𝓝 1) := by
    have h : Tendsto (fun n => 1 - 2 / P n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hP (a := (2 : ℝ)))
    rw [sub_zero] at h
    apply h.congr
    intro n
    field_simp [(hP₀ n).ne']
    simp [P]
  have hpow₀ : Tendsto (fun n : ℕ => (n : ℝ) * (r n ^ 2 - 1)) atTop
      (𝓝 (-Real.sqrt (2 * z))) := by
    simpa only [neg_mul, one_mul] using ((hf.mul hd).neg.congr fun n => by
      field_simp [(hP₀ n).ne']
      ring)
  have hpow : Tendsto (fun n => r n ^ (2 * n + 1)) atTop (𝓝 (Real.exp (-Real.sqrt (2 * z)))) := by
    have h := (Real.tendsto_one_add_pow_exp_of_tendsto hpow₀).mul hr
    rw [mul_one] at h
    apply h.congr
    intro n
    rw [show 1 + (r n ^ 2 - 1) = r n ^ 2 by ring, ← pow_mul, ← pow_succ]
  have hcoef : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) / P n) atTop (𝓝 1) := by
    have h := hf.add (tendsto_const_nhds.div_atTop hP (a := (1 / 2 : ℝ)))
    rw [add_zero] at h
    exact h.congr fun n => (add_div _ _ _).symm
  have hfactor : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1 / 2) * (1 - r n ^ 2)) atTop
      (𝓝 (1 + Real.sqrt (2 * z))) := by
    have h := (hcoef.mul hd).const_add 1
    rw [one_mul] at h
    apply h.congr
    intro n
    field_simp [(hP₀ n).ne']
  rw [mul_comm (1 + Real.sqrt (2 * z)) (Real.exp (-Real.sqrt (2 * z)))]
  apply (hpow.mul hfactor).congr
  intro n
  rw [← triangleVolumePGF_eq n (hs₀ n)]
  have hvEq : v n = 3 * z / (4 * ((n : ℝ) + 2) ^ 2) := by
    change 3 * z / 4 / P n ^ 2 = 3 * z / (4 * P n ^ 2)
    rw [div_div]
  exact congrArg (fun x => triangleVolumePGF (n + 2) (Real.exp (-x))) hvEq

end GrowthFragmentationMartingales.C67
