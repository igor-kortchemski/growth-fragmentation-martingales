/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.IntegratedDefect

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N5 N6
open N22 (expWeight weightedLogTail)

/-- The expected mixed terms are finite when the total weight has the critical
moment and the independent marks have the required lower moments. -/
theorem lintegral_mixed_family_lt_top {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [IsProbabilityMeasure ν]
    {A : ℕ → Ω → ℝ≥0∞} (hA : ∀ j, Measurable (A j))
    {B : ℕ → Ω' → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) (hind : iIndepFun B ν)
    {r : ℝ} (hr : 1 < r) (hmean : ∀ j, (∫⁻ v, B j v ∂ν) = 1)
    {K : ℝ≥0∞} (hK : 1 ≤ K) (hKfin : K ≠ ⊤)
    (hsmall : 1 < r - 1 → ∀ j, (∫⁻ v, B j v ^ (r - 1) ∂ν) ≤ K)
    (hweight : (∫⁻ w, (∑' j, A j w) ^ r ∂μ) ≠ ⊤) :
    let X (j : ℕ) (w : Ω × Ω') := A j w.1 * B j w.2
    (∫⁻ w, ∑' i, X i w * (∑' j, if j = i then 0 else X j w) ^ (r - 1) ∂μ.prod ν) ≠ ⊤ := by
  let X (j : ℕ) (w : Ω × Ω') := A j w.1 * B j w.2
  have hX (j : ℕ) : Measurable (X j) :=
    ((hA j).comp measurable_fst).mul ((hB j).comp measurable_snd)
  have hmeas : Measurable (fun w => ∑' i, X i w * (∑' j, if j = i then 0 else X j w) ^ (r - 1)) :=
    Measurable.tsum fun i => (hX i).mul ((Measurable.tsum fun j => by
      by_cases h : j = i
      · simp [h]
      · simpa only [h, ite_false] using hX j).pow_const _)
  change (∫⁻ w, ∑' i, X i w * (∑' j, if j = i then 0 else X j w) ^ (r - 1) ∂μ.prod ν) ≠ ⊤
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine ne_top_of_le_ne_top (b := ∫⁻ w, (∑' j, A j w) ^ r * K ∂μ) ?_
    (lintegral_mono fun w => lintegral_indep_weighted_mixed_le hB hind
      (fun j => A j w) hr hmean hK hsmall)
  rw [lintegral_mul_const _ ((Measurable.tsum hA).pow_const _)]
  exact ENNReal.mul_ne_top hweight hKfin

/-- Finite mixed terms control the two integrated defects, and two positive
contributions on a set of positive measure make their difference strictly positive. -/
theorem lintegral_logTail_defects_lt_of_mixed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {r : ℝ} (hr : 1 < r)
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ j, Measurable (X j))
    (hfin : ∀ᵐ w ∂μ, (∑' j, X j w) ≠ ⊤)
    (hmix : (∫⁻ w, ∑' i, X i w * (∑' j, if j = i then 0 else X j w) ^ (r - 1) ∂μ) ≠ ⊤)
    {i j : ℕ} (hij : i ≠ j) (hpos : 0 < μ {w | 0 < X i w ∧ 0 < X j w}) :
    let T (w : Ω) := ∑' j, X j w
    let M (w : Ω) := ⨆ j, X j w
    let L (t : ℝ) := ∫⁻ w, logTailIndicator r t (M w) ∂μ
    let gp (t : ℝ) := (∫⁻ w, logTailIndicator r t (T w) ∂μ) - L t
    let gm (t : ℝ) := (∫⁻ w, ∑' j, logTailIndicator r t (X j w) ∂μ) - L t
    (∫⁻ t : ℝ, gm t) < ∫⁻ t : ℝ, gp t ∧ (∫⁻ t : ℝ, gp t) ≠ ⊤ := by
  dsimp only
  rw [(lintegral_logTail_defects_of_family (zero_lt_one.trans hr) hX hfin).1,
    (lintegral_logTail_defects_of_family (zero_lt_one.trans hr) hX hfin).2]
  let T (w : Ω) := ∑' j, X j w
  let M (w : Ω) := ⨆ j, X j w
  let d := ENNReal.ofReal r
  let P (w : Ω) := T w ^ r / d - M w ^ r / d
  let N (w : Ω) := (∑' j, X j w ^ r / d) - M w ^ r / d
  have hd0 : d ≠ 0 := by simp [d, zero_lt_one.trans hr]
  have hdtop : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdfin : d⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hd0
  have hPf : (∫⁻ w, P w ∂μ) ≠ ⊤ := by
    let H (w : Ω) := ∑' i, X i w * (∑' j, if j = i then 0 else X j w) ^ (r - 1)
    let K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (r - 1)
    have hH : Measurable H := Measurable.tsum fun i =>
      (hX i).mul ((Measurable.tsum fun j => by
        by_cases h : j = i
        · simp [h]
        · simpa only [h, ite_false] using hX j).pow_const _)
    refine ne_top_of_le_ne_top (b := ∫⁻ w, K * H w ∂μ) ?_ ?_
    · rw [lintegral_const_mul _ hH]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hr.le)
        (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num)).ne hmix
    · apply lintegral_mono_ae
      filter_upwards [hfin] with w hw
      dsimp only [P]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.sub_mul (fun _ _ => hdfin)]
      calc
        _ ≤ (d * K * H w) * d⁻¹ :=
          mul_le_mul_left (rpow_tsum_sub_rpow_iSup_le (fun j => X j w) hr hw) _
        _ = _ := by rw [mul_assoc d, mul_comm d, mul_assoc, ENNReal.mul_inv_cancel hd0 hdtop, mul_one]
  have hle : N ≤ P := fun w => by
    unfold N P
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact tsub_le_tsub_right (mul_le_mul_left (tsum_rpow_le_rpow_tsum (fun j => X j w) hr.le) _) _
  have hP : Measurable P := by
    unfold P
    exact (((Measurable.tsum hX).pow_const _).div_const _).sub
      (((Measurable.iSup hX).pow_const _).div_const _)
  refine ⟨lt_of_not_ge ?_, hPf⟩
  intro hcontra
  have he := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle)
    (ne_top_of_le_ne_top hPf (lintegral_mono hle)) hP.aemeasurable hcontra
  have hh : ∀ᵐ w ∂μ, ¬ (0 < X i w ∧ 0 < X j w) := by
    filter_upwards [he, hfin] with w hw hT ⟨hi, hj⟩
    have hlt := tsum_rpow_lt_rpow_tsum (fun k => X k w) hr hT hij hi hj
    have hMP : M w ^ r / d ≤ T w ^ r / d :=
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
        (iSup_le (fun j => ENNReal.le_tsum (f := fun i => X i w) j)) (zero_lt_one.trans hr).le) d
    have hMN : M w ^ r / d ≤ ∑' j, X j w ^ r / d := by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      apply mul_le_mul_left
      refine (ENNReal.le_rpow_inv_iff (zero_lt_one.trans hr)).mp (iSup_le fun j => ?_)
      exact (ENNReal.le_rpow_inv_iff (zero_lt_one.trans hr)).mpr
        (ENNReal.le_tsum (f := fun k => X k w ^ r) j)
    have heq : N w + M w ^ r / d = P w + M w ^ r / d := congrArg (· + M w ^ r / d) hw
    rw [show N w + M w ^ r / d = ∑' j, X j w ^ r / d from tsub_add_cancel_of_le hMN,
      show P w + M w ^ r / d = T w ^ r / d from tsub_add_cancel_of_le hMP,
      div_eq_mul_inv, show (∑' j, X j w ^ r / d) =
        (∑' j, X j w ^ r) * d⁻¹ by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]] at heq
    exact ((ENNReal.mul_lt_mul_iff_left (by simp [hdtop]) hdfin).mpr hlt).ne heq
  exact hpos.ne' (by simpa only [ae_iff, mem_ofPred_eq, not_not] using hh)

end GrowthFragmentationMartingales.N19
