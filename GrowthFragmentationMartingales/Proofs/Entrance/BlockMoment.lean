/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.Shift
public import Mathlib.MeasureTheory.Integral.Layercake

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales.DriverLLN

namespace GrowthFragmentationMartingales.N17

/-- The maximal absolute oscillation on one unit block is integrable. The uniform
grid safety bound upgrades the terminal first moment using the block tail comparison. -/
theorem integrable_blockFunctional {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) : Integrable (fun w => blockFunctional (y w)) μ := by
  let _ := hy.isProbabilityMeasure
  obtain ⟨hk, hzero, d, hd, hder⟩ := shift_positive_mean hc hs
  obtain ⟨r, hr, hfin⟩ := exists_psi_ne_top_Ioo_of_deriv c' hd.ne' hzero hder
  have hevent : ∀ᶠ q in 𝓝[>] (0 : ℝ), c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hhalf : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  have hi := (integrable_marginal_and_integral_eq c' y ζ μ hy hk hzero
    hhalf.1 (hfin _ hhalf) hder hevent 1).1
  obtain ⟨C, hC, hsafe⟩ := exists_uniform_grid_safe c' y μ hy hk hzero hhalf.1
    (hfin _ hhalf) hder hevent
  let X (w : Ω) := blockFunctional (y w) / 2
  let Y (w : Ω) := C + |y w 1|
  have hX : Measurable X :=
    (measurable_blockFunctional.comp (measurable_pi_iff.mpr hy.measurable)).div_const _
  have hx (w : Ω) : 0 ≤ X w := div_nonneg
    (Real.iSup_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hy₀ (w : Ω) : 0 ≤ Y w := add_nonneg hC.le (abs_nonneg _)
  have hyi : Integrable Y μ := (integrable_const C).add hi.abs
  have htail (u : ℝ) : μ {w | u < X w} ≤ 2 * μ {w | u < Y w} := by
    by_cases h : C ≤ u
    · have hset : {w | u < X w} = {w | 2 * u < blockFunctional (y w)} := by
        ext w
        change u < blockFunctional (y w) / 2 ↔ _
        simpa [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2))
      rw [hset]
      have ht := blockFunctional_tail_le_two c' y μ hy hk hr hfin hsafe h
      have hh := ENNReal.ofReal_le_ofReal ht
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ofReal_measureReal, ofReal_measureReal] at hh
      have hb : μ {w | u < |y w 1|} ≤ μ {w | u < Y w} :=
        measure_mono fun w (hw : u < |y w 1|) =>
          show u < Y w from hw.trans_le (le_add_of_nonneg_left hC.le)
      norm_num only [ENNReal.ofReal_ofNat] at hh
      exact hh.trans (mul_le_mul_right hb 2)
    · have hset : {w | u < Y w} = univ := eq_univ_of_forall fun w =>
        (lt_of_not_ge h).trans_le (le_add_of_nonneg_right (abs_nonneg _))
      rw [hset, measure_univ, mul_one]
      exact (prob_le_one).trans (by norm_num)
  have hXi : Integrable X μ := by
    refine ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hx)).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hx) hX.aemeasurable]
    calc
      _ ≤ ∫⁻ u in Ioi (0 : ℝ), 2 * μ {w | u < Y w} := lintegral_mono htail
      _ < ⊤ := by
        rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
          ← lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hy₀) hyi.aemeasurable]
        exact ENNReal.mul_lt_top (by norm_num) ((hasFiniteIntegral_iff_ofReal
          (ae_of_all _ hy₀)).mp hyi.hasFiniteIntegral)
  convert hXi.const_mul 2 using 1
  ext w
  simp only [X]
  ring

end GrowthFragmentationMartingales.N17
