/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CutRows
public import Mathlib.MeasureTheory.Integral.MeanInequalities

public section

open MeasureTheory
open scoped ENNReal

namespace GrowthFragmentationMartingales.N20

private theorem lintegral_rpow_le_mean_rpow {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {F : E → ℝ≥0∞} (hF : Measurable F)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫⁻ e, F e ^ r ∂ν) ≤ (∫⁻ e, F e ∂ν) ^ r := by
  simpa using ENNReal.lintegral_mul_norm_pow_le (μ := ν) (g := fun _ => 1)
    hF.aemeasurable measurable_const.aemeasurable hr (sub_nonneg.mpr hr') (add_sub_cancel r 1)

/-- The nonnegative sum of independent rows has its `p`-moment bounded by the sum of
individual moments and the `p`-power of the sum of the means, for `1 < p ≤ 2`. -/
theorem lintegral_rpow_independent_rows_le {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 < p) (hp' : p ≤ 2)
    (Y : ℕ → E → ℝ≥0∞) (hY : ∀ i, Measurable (Y i)) :
    (∫⁻ D, (∑' j, Y j (D j)) ^ p ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤
      (∑' j, ∫⁻ e, Y j e ^ p ∂ν) + (∑' j, ∫⁻ e, Y j e ∂ν) ^ p := by
  classical
  let N := Measure.infinitePi fun _ : ℕ => ν
  let A (D : ℕ → E) := ∑' j, Y j (D j)
  let R (j : ℕ) (D : ℕ → E) := ∑' i, if i = j then 0 else Y i (D i)
  let m (j : ℕ) := ∫⁻ e, Y j e ∂ν
  let s := p - 1
  have hs : 0 ≤ s := sub_nonneg.mpr hp.le
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  have hA : Measurable A := Measurable.tsum fun i => (hY i).comp (measurable_pi_apply i)
  have hR (j : ℕ) : Measurable (R j) := Measurable.tsum fun i => by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      exact (hY i).comp (measurable_pi_apply i)
  have hsplit (j : ℕ) (D : ℕ → E) : A D = Y j (D j) + R j D := by
    change (∑' i, Y i (D i)) = Y j (D j) + ∑' i, if i = j then 0 else Y i (D i)
    calc
      _ = Y j (D j) + ∑' i, @ite _ (i = j) (Classical.propDecidable _) 0 (Y i (D i)) :=
        ENNReal.tsum_eq_add_tsum_ite (f := fun i => Y i (D i)) j
      _ = _ := by
        congr 1
        exact tsum_congr fun i => by by_cases h : i = j <;> simp [h]
  have hpadd (a : ℝ≥0∞) : a * a ^ s = a ^ p := by
    conv_lhs => arg 1; rw [← ENNReal.rpow_one a]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hs]
    congr 1
    dsimp [s]
    ring
  have hpure (j : ℕ) : (∫⁻ D, Y j (D j) ^ p ∂N) = ∫⁻ e, Y j e ^ p ∂ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp ((hY j).pow_const p)
  have hmean (j : ℕ) : (∫⁻ D, Y j (D j) ∂N) = m j :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp (hY j)
  have hAmean : (∫⁻ D, A D ∂N) = ∑' j, m j := by
    unfold A
    rw [lintegral_tsum (f := fun j (D : ℕ → E) => Y j (D j)) fun i => ((hY i).comp (measurable_pi_apply i)).aemeasurable]
    exact tsum_congr hmean
  let T (j : ℕ) (D : ℕ → E) := Y j (D j) * R j D ^ s
  have hT (j : ℕ) : Measurable (T j) := ((hY j).comp (measurable_pi_apply j)).fun_mul ((hR j).pow_const s)
  have hcross (j : ℕ) : (∫⁻ D, T j D ∂N) ≤ m j * (∑' i, m i) ^ s := by
    rw [lintegral_update_row ν j (hT j)]
    have he (D : ℕ → E) (e : E) : R j (Function.update D j e) = R j D := by
      apply tsum_congr
      intro i
      by_cases hij : i = j <;> simp [hij]
    simp only [T, Function.update_self, he, lintegral_mul_const _ (hY j)]
    rw [lintegral_const_mul _ ((hR j).pow_const s)]
    refine mul_le_mul' le_rfl ((lintegral_rpow_le_mean_rpow (hR j) hs hs').trans ?_)
    apply ENNReal.rpow_le_rpow _ hs
    rw [← hAmean]
    apply lintegral_mono
    intro D
    rw [hsplit j D]
    exact le_add_self
  have hterm (D : ℕ → E) (j : ℕ) : Y j (D j) * A D ^ s ≤ Y j (D j) ^ p + T j D := by
    rw [hsplit j D]
    refine (mul_le_mul' le_rfl (ENNReal.rpow_add_le_add_rpow _ _ hs hs')).trans ?_
    rw [mul_add, hpadd]
  calc
    _ = ∑' j, ∫⁻ D, Y j (D j) * A D ^ s ∂N := by
      rw [show (fun D => (∑' j, Y j (D j)) ^ p) = fun D => ∑' j, Y j (D j) * A D ^ s from
        funext fun D => by
          change A D ^ p = ∑' j, Y j (D j) * A D ^ s
          rw [ENNReal.tsum_mul_right]
          exact (hpadd (A D)).symm]
      exact lintegral_tsum fun i => (((hY i).comp (measurable_pi_apply i)).fun_mul
        (hA.pow_const s)).aemeasurable
    _ ≤ ∑' j, ∫⁻ D, Y j (D j) ^ p + T j D ∂N :=
      ENNReal.tsum_le_tsum fun j => lintegral_mono fun D => hterm D j
    _ ≤ ∑' j, ((∫⁻ e, Y j e ^ p ∂ν) + m j * (∑' i, m i) ^ s) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hJ : Measurable (fun D : ℕ → E => Y j (D j) ^ p) :=
        ((hY j).comp (measurable_pi_apply j)).pow_const p
      calc
        _ = (∫⁻ D, Y j (D j) ^ p ∂N) + ∫⁻ D, T j D ∂N :=
          lintegral_add_left (g := T j) hJ
        _ ≤ _ := by rw [hpure]; exact add_le_add le_rfl (hcross j)
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hpadd]

end GrowthFragmentationMartingales.N20
