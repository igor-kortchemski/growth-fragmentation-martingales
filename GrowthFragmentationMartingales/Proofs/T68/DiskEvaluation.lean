/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DiskIntegral
public import GrowthFragmentationMartingales.Proofs.T68.UnitInverse
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section

open MeasureTheory Set BGW
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem positive_nonlinear_offspring (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ)
    (hne : μ 1 ≠ 1) : ∃ j : ℕ, 0 < j ∧ 0 < offspringProb μ (j + 1) := by
  by_contra! h
  have hh (j : ℕ) (hj : j ≠ 0) : μ (j + 1) = 0 := by
    have H := h j (Nat.pos_of_ne_zero hj)
    by_contra hn
    exact (not_lt_of_ge H) (ENNReal.toReal_pos hn (μ.apply_ne_top _))
  unfold BGW.StableTrees.IsCritical at hc
  rw [tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add] at hc
  rw [tsum_eq_single 0] at hc
  · exact hne (by simpa using hc)
  · intro j hj
    rw [hh j hj, mul_zero]

theorem positive_prob_sum (μ : PMF ℕ) :
    (∑' j : ℕ, offspringProb μ (j + 1)) = 1 - offspringProb μ 0 := by
  have h := tsum_offspringProb μ
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 (summable_offspringProb μ))] at h
  linarith

theorem leafParameter_maps_unit {μ : PMF ℕ} (h0 : 0 < offspringProb μ 0)
    (hm : StrictMonoOn (leafParameter μ) (Icc 0 1)) :
    MapsTo (leafParameter μ) (Icc 0 1) (Icc 0 1) := by
  have hzero : leafParameter μ 0 = 0 := by simp [leafParameter]
  have hone : leafParameter μ 1 = 1 := by
    unfold leafParameter
    simp only [one_pow, mul_one]
    rw [positive_prob_sum]
    field_simp
    ring
  intro x hx
  exact ⟨hzero ▸ hm.monotoneOn (by norm_num : (0 : ℝ) ∈ Icc 0 1) hx hx.1,
    hone ▸ hm.monotoneOn hx (by norm_num : (1 : ℝ) ∈ Icc 0 1) hx.2⟩

private theorem integral_unit_pow_real (n : ℕ) : (∫ x : ℝ in Icc 0 1, x ^ n) = 1 / (n + 1) := by
  rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

private theorem integral_offspringPoly (μ : PMF ℕ) (n : ℕ) :
    (∫ x : ℝ in Icc 0 1, ∑' j : ℕ, offspringProb μ (j + 1) * x ^ (n + j + 1)) =
      ∑' j : ℕ, offspringProb μ (j + 1) / ((n : ℝ) + j + 2) := by
  let ρ := volume.restrict (Icc (0 : ℝ) 1)
  let f (j : ℕ) (x : ℝ) := offspringProb μ (j + 1) * x ^ (n + j + 1)
  have hc (j : ℕ) : Continuous (f j) := continuous_const.mul (continuous_id.pow _)
  have hi (j : ℕ) : Integrable (f j) ρ := (hc j).continuousOn.integrableOn_compact isCompact_Icc
  have hn (j : ℕ) : (fun x => ‖f j x‖) =ᵐ[ρ] f j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact Real.norm_of_nonneg (mul_nonneg (show 0 ≤ offspringProb μ (j + 1) from ENNReal.toReal_nonneg)
      (pow_nonneg hx.1 _))
  have he (j : ℕ) : (∫ x, f j x ∂ρ) = offspringProb μ (j + 1) / ((n : ℝ) + j + 2) := by
    unfold f
    rw [integral_const_mul, integral_unit_pow_real]
    push_cast
    ring
  have hs : Summable (fun j => ∫ x, ‖f j x‖ ∂ρ) := by
    simp_rw [fun j => integral_congr_ae (hn j), he]
    have hnon (j : ℕ) : 0 ≤ offspringProb μ (j + 1) / ((n : ℝ) + j + 2) :=
      div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hle (j : ℕ) : offspringProb μ (j + 1) / ((n : ℝ) + j + 2) ≤ offspringProb μ (j + 1) :=
      div_le_self ENNReal.toReal_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
    exact Summable.of_nonneg_of_le hnon hle ((summable_nat_add_iff 1).2 (summable_offspringProb μ))
  simpa only [he] using (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq.symm

/-- Evaluation of the reciprocal leaf-count integral in terms of the offspring
probabilities. The denominator kernel is the one paired with `tsum_diskKernel`. -/
theorem integral_leafGF_pow_succ {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (n : ℕ) :
    let μ := P61.mobileOffspring q γ hq
    offspringProb μ 0 * (∫⁻ t : ℝ in Icc 0 1, leafGF μ (ENNReal.ofReal t) ^ (n + 1)).toReal =
      1 / ((n : ℝ) + 2) - ∑' j : ℕ, ((j : ℝ) + 1) * offspringProb μ (j + 1) / ((n : ℝ) + j + 2) := by
  intro μ
  let F (t : ℝ) := (leafGF μ (ENNReal.ofReal t)).toReal
  let G := leafParameter μ
  let L : ℝ := (n : ℝ) + 1
  let ρ := volume.restrict (Icc (0 : ℝ) 1)
  have h0 : 0 < offspringProb μ 0 :=
    ENNReal.toReal_pos (P61.mobileOffspring_zero_pos hq).ne' (μ.apply_ne_top 0)
  obtain ⟨j, hj, hjμ⟩ := positive_nonlinear_offspring μ (P61.mobileOffspring_critical hq)
    (P61.mobileOffspring_one_ne_one hq)
  have hG := leafParameter_strictMono μ (P61.mobileOffspring_critical hq) h0 hj hjμ
  have hGr := leafParameter_maps_unit h0 hG
  have hFin {t : ℝ} (ht : t ∈ Icc 0 1) :
      leafGF μ (ENNReal.ofReal t) ≤ 1 :=
    leafGF_le_one hq (by simpa using ENNReal.ofReal_le_ofReal ht.2)
  have hFr : MapsTo F (Icc 0 1) (Icc 0 1) := fun _ ht =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hFin ht)⟩
  have hInv (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℝ) (hx : x ∈ Icc 0 1) :
      x < F t ↔ G x < t := by
    have H := (hG.lt_iff_lt hx (hFr ht)).symm
    change x < F t ↔ G x < G (F t) at H
    simpa only [show G (F t) = t from leafParameter_leafGF hq ht] using H
  have hEval := lintegral_pow_of_unit_inverse F G (leafGF_measurable μ).ennreal_toReal
    hFr hGr hInv n
  have hfg : (∫⁻ t, leafGF μ (ENNReal.ofReal t) ^ (n + 1) ∂ρ) =
      ∫⁻ t, ENNReal.ofReal (F t ^ (n + 1)) ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hFin ht))]
  have hGm : Measurable G := by unfold G leafParameter offspringProb; fun_prop
  have hInt : Integrable (fun x => (1 - G x) * (L * x ^ n)) ρ := by
    apply (integrable_const L).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hGx := hGr hx
    apply (Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hGx.2)
      (mul_nonneg (by positivity) (pow_nonneg hx.1 _)))).trans_le
    have hn : 0 ≤ L * x ^ n := mul_nonneg (by positivity) (pow_nonneg hx.1 _)
    exact (mul_le_of_le_one_left hn (by linarith [hGx.1])).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2))
  have hnn : 0 ≤ᵐ[ρ] fun x => (1 - G x) * (L * x ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (sub_nonneg.mpr (hGr hx).2) (mul_nonneg (by positivity) (pow_nonneg hx.1 _))
  rw [hfg, hEval]
  have hprod : (∫⁻ x : ℝ in Icc 0 1,
      ENNReal.ofReal (1 - G x) * ENNReal.ofReal (((n : ℝ) + 1) * x ^ n)) =
      ENNReal.ofReal (∫ x, (1 - G x) * (L * x ^ n) ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hGr hx).2)]
  rw [hprod, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ← integral_const_mul]
  have hform : (fun x => offspringProb μ 0 * ((1 - G x) * (L * x ^ n))) =ᵐ[ρ]
      fun x => L * (offspringProb μ 0 * x ^ n - x ^ (n + 1) +
        ∑' j : ℕ, offspringProb μ (j + 1) * x ^ (n + j + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hh (j : ℕ) : offspringProb μ (j + 1) * x ^ (n + j + 1) =
        x ^ n * (offspringProb μ (j + 1) * x ^ (j + 1)) := by
      rw [show n + j + 1 = n + (j + 1) by omega, pow_add]
      ring
    simp_rw [hh, tsum_mul_left]
    unfold G leafParameter
    field_simp [h0.ne']
    ring
  rw [integral_congr_ae hform, integral_const_mul]
  have hi (k : ℕ) : Integrable (fun x : ℝ => x ^ k) ρ :=
    (continuous_id.pow k).continuousOn.integrableOn_compact isCompact_Icc
  have hsInt : Integrable (fun x : ℝ => ∑' j : ℕ, offspringProb μ (j + 1) * x ^ (n + j + 1)) ρ := by
    apply (integrable_const (1 : ℝ)).mono'
      (Measurable.tsum (fun _ => by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnon (j : ℕ) : 0 ≤ offspringProb μ (j + 1) * x ^ (n + j + 1) :=
      mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 _)
    rw [Real.norm_of_nonneg (tsum_nonneg hnon)]
    have hh := (summable_nat_add_iff 1).2 (summable_offspringProb μ)
    have hle (j : ℕ) : offspringProb μ (j + 1) * x ^ (n + j + 1) ≤ offspringProb μ (j + 1) :=
      mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2)
    exact (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le hnon hle hh) hh).trans
      (by rw [positive_prob_sum]; linarith [show 0 ≤ offspringProb μ 0 from ENNReal.toReal_nonneg])
  let a (x : ℝ) := offspringProb μ 0 * x ^ n
  let b (x : ℝ) := x ^ (n + 1)
  let c (x : ℝ) := ∑' j : ℕ, offspringProb μ (j + 1) * x ^ (n + j + 1)
  have ha : Integrable a ρ := (hi n).const_mul _
  have hb : Integrable b ρ := hi _
  change L * (∫ x, ((a - b) + c) x ∂ρ) = _
  rw [integral_add' (ha.sub hb) hsInt, integral_sub' ha hb]
  dsimp only [a, b, c]
  rw [integral_const_mul, integral_unit_pow_real, integral_unit_pow_real, integral_offspringPoly]
  have hterm (j : ℕ) : L * (offspringProb μ (j + 1) / ((n : ℝ) + j + 2)) =
      offspringProb μ (j + 1) - ((j : ℝ) + 1) * offspringProb μ (j + 1) / ((n : ℝ) + j + 2) := by
    dsimp [L]
    field_simp
    ring
  have hM : Summable (fun j : ℕ => ((j : ℝ) + 1) * offspringProb μ (j + 1) / ((n : ℝ) + j + 2)) :=
    Summable.of_nonneg_of_le (fun _ => by unfold offspringProb; positivity)
      (fun j => div_le_self (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]))
      (mean_succ μ (P61.mobileOffspring_critical hq)).summable
  rw [mul_add, ← tsum_mul_left]
  simp_rw [hterm]
  rw [Summable.tsum_sub ((summable_nat_add_iff 1).2 (summable_offspringProb μ)) hM, positive_prob_sum]
  dsimp [L]
  push_cast
  field_simp
  ring

end GrowthFragmentationMartingales.T68
