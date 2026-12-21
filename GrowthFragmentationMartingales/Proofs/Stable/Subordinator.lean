/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Stable.LaplaceKernel
public import BGW.Probability.Stable.Power

public section

open MeasureTheory ProbabilityTheory Set Filter BGW.Probability
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.N10

private noncomputable def cutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem cutoff_pos (n : ℕ) : 0 < cutoff n := Nat.one_div_pos_of_nat

private noncomputable def truncatedJumps (β k : ℝ) (hβ : 0 < β) (n : ℕ) :
    FiniteMeasure ℝ :=
  ⟨(volume.restrict (Ioi (cutoff n))).withDensity
      (fun x : ℝ => ENNReal.ofReal (k * x ^ (-β - 1))),
    isFiniteMeasure_withDensity_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by linarith) (cutoff_pos n)).const_mul k).hasFiniteIntegral⟩

private theorem truncatedJumps_Iio_zero (β k : ℝ) (hβ : 0 < β) (n : ℕ) :
    (truncatedJumps β k hβ n : Measure ℝ) (Iio 0) = 0 := by
  change Measure.withDensity _ _ _ = 0
  rw [withDensity_apply _ measurableSet_Iio]
  apply setLIntegral_measure_zero
  rw [Measure.restrict_apply measurableSet_Iio]
  have h : Iio (0 : ℝ) ∩ Ioi (cutoff n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact not_lt_of_ge hx.1.le ((cutoff_pos n).trans hx.2)
  rw [h, measure_empty]

private theorem integral_truncatedJumps {β k : ℝ} (hβ : 0 < β) (hk : 0 ≤ k)
    (n : ℕ) (s : ℝ) :
    (∫ x, (Real.exp (-s * x) - 1) ∂(truncatedJumps β k hβ n : Measure ℝ)) =
      -k * ∫ x in Ioi (cutoff n), (1 - Real.exp (-(s * x))) * x ^ (-β - 1) := by
  change (∫ x, _ ∂Measure.withDensity _ _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx₀ : 0 < x := (cutoff_pos n).trans hx
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hk (Real.rpow_nonneg hx₀.le _))]
  simp only [smul_eq_mul, neg_mul]
  ring

/-- A probability law with the subordinator Laplace transform for every nonnegative time. -/
theorem exists_subordinatorMarginal {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (t : ℝ)
    (ht : 0 ≤ t) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ s : ℝ, 0 < s →
      Integrable (fun x => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (-(t * s ^ β)) := by
  let k := t * β / Real.Gamma (1 - β)
  have hΓ := Real.Gamma_pos_of_pos (show 0 < 1 - β by linarith)
  have hk : 0 ≤ k := div_nonneg (mul_nonneg ht hβ.le) hΓ.le
  let P (n : ℕ) := compoundPoissonShift (truncatedJumps β k hβ n) 0
  have hΛ : Continuous fun s : ℝ => Real.exp (-(t * s ^ β)) :=
    Real.continuous_exp.comp ((Real.continuous_rpow_const hβ.le).const_mul t).neg
  have hlimit (s : ℝ) (hs : 0 < s) : Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (-(t * s ^ β)))) := by
    have hcut : Tendsto cutoff atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within cutoff
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall cutoff_pos)
    have hcont := IntegrableOn.continuousWithinAt_Ici_primitive_Ioi
      (integrableOn_subordinatorKernel hβ hβ₁ hs.le)
    have hlim := (hcont.tendsto.mono_left
      (nhdsWithin_mono 0 (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))).comp hcut
    rw [integral_subordinatorKernel hβ hβ₁ hs] at hlim
    have hkΓ : -k * (Real.Gamma (1 - β) / β * s ^ β) = -(t * s ^ β) := by
      dsimp [k]
      field_simp [hΓ.ne', hβ.ne']
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hlim.const_mul (-k))
    rw [hkΓ] at hExp
    refine hExp.congr fun n => ?_
    change Real.exp (-k * ∫ x in Ioi (cutoff n), (1 - Real.exp (-(s * x))) * x ^ (-β - 1)) = _
    have hCP := integral_exp_neg_mul_compoundPoissonShift _
      (truncatedJumps_Iio_zero β k hβ n) 0 hs.le
    simp only [mul_zero, neg_zero, zero_add, ← neg_mul, integral_truncatedJumps hβ hk n s] at hCP
    simpa only [neg_mul] using hCP.symm
  obtain ⟨Q, _, hQ⟩ := exists_tendsto_of_exponential_laplace_limit (fun s => -(t * s ^ β))
    (by simp [Real.zero_rpow hβ.ne']) hΛ.continuousAt.continuousWithinAt P hlimit
  exact ⟨Q, hQ⟩

/-- When the coefficient is positive, the Laplace transform forces zero mass on the nonpositive
half-line. -/
theorem subordinatorMarginal_Iic_zero {β t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (Q : ProbabilityMeasure ℝ)
    (hQ : ∀ s : ℝ, 0 < s →
      Integrable (fun x => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (-(t * s ^ β))) :
    (Q : Measure ℝ) (Iic 0) = 0 := by
  have h (s : ℝ) (hs : 0 < s) :
      (Q : Measure ℝ).real (Iic 0) ≤ Real.exp (-(t * s ^ β)) := by
    have hm := (hQ s hs).1.measure_le_integral
      (Eventually.of_forall fun _ => Real.exp_nonneg _) (s := Iic 0) (fun x hx => by
        exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) hx))
    rw [(hQ s hs).2] at hm
    simpa [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hl := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ht (tendsto_rpow_atTop hβ)))
  have hz : (Q : Measure ℝ).real (Iic 0) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl ((eventually_gt_atTop (0 : ℝ)).mono h)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure ℝ) (Iic 0))]
  change ENNReal.ofReal ((Q : Measure ℝ).real (Iic 0)) = 0
  rw [le_antisymm hz ENNReal.toReal_nonneg, ENNReal.ofReal_zero]

end GrowthFragmentationMartingales.N10
