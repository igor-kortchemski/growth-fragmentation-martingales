/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Assemble
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace GrowthFragmentationMartingales.KappaTheta

private theorem continuousAt_integral_power_weight {s : Set ℝ} (hs : MeasurableSet s)
    {a f : ℝ → ℝ} (ha : Measurable a) (hf : Measurable f) (hpos : ∀ x ∈ s, 0 < a x)
    {l u θ : ℝ} (hl : l < θ) (hu : θ < u)
    (hil : IntegrableOn (fun x => a x ^ (-l - 1) * f x) s)
    (hiu : IntegrableOn (fun x => a x ^ (-u - 1) * f x) s) :
    ContinuousAt (fun t : ℝ => ∫ x in s, a x ^ (-t - 1) * f x) θ := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖a x ^ (-l - 1) * f x‖ + ‖a x ^ (-u - 1) * f x‖)
  · refine Eventually.of_forall fun t => ?_
    have hm : Measurable (fun x => Real.exp (Real.log (a x) * (-t - 1)) * f x) :=
      (Real.measurable_exp.comp ((Real.measurable_log.comp ha).mul_const _)).mul hf
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.rpow_def_of_pos (hpos x hx)]
  · have hb : ∀ᶠ t : ℝ in 𝓝 θ, t ∈ Ioo l u := isOpen_Ioo.mem_nhds (mem_Ioo.mpr ⟨hl, hu⟩)
    filter_upwards [hb] with t ht
    filter_upwards [ae_restrict_mem hs] with x hx
    have hlx : l ≤ t := ht.1.le
    have hux : t ≤ u := ht.2.le
    have hax := hpos x hx
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hax.le _)]
    rcases le_total (a x) 1 with h | h
    · have hp := Real.rpow_le_rpow_of_exponent_ge hax h (show -u - 1 ≤ -t - 1 by linarith)
      exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
    · have hp := Real.rpow_le_rpow_of_exponent_le h (show -t - 1 ≤ -l - 1 by linarith)
      exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  · exact hil.norm.add hiu.norm
  · filter_upwards [ae_restrict_mem hs] with x hx
    have he : ContinuousAt (fun t : ℝ => -t - 1) θ := by fun_prop
    have hp : ContinuousAt (fun t : ℝ => a x ^ t) (-θ - 1) :=
      Real.continuousAt_const_rpow (hpos x hx).ne'
    exact (ContinuousAt.comp' (f := fun t : ℝ => -t - 1) hp he).mul continuousAt_const

private noncomputable def negativeNumerator (q x : ℝ) : ℝ :=
  x ^ q - 1 + q * x * (1 - x) + (1 - x) ^ q

private theorem symmetricNegative_eq_power_weight {θ q x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    symmetricNegative (-θ) q x = (x * (1 - x)) ^ (-θ - 1) * negativeNumerator q x := by
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  rw [Real.mul_rpow hx₀ (sub_nonneg.mpr hx.2.le)]
  unfold symmetricNegative negComp negDaughter negativeNumerator
  ring

private theorem positiveKernel_eq_power_weight {θ q x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    positiveKernel θ q x = (x * (x - 1)) ^ (-θ - 1) * (x ^ q - 1 + q * (1 - x)) := by
  rw [positiveKernel, Real.mul_rpow (zero_le_one.trans hx.le) (sub_nonneg.mpr hx.le)]

private noncomputable def branchCumulant (θ q : ℝ) : ℝ :=
  densityConstant θ * ((∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-θ) q x) +
    positiveMultiplier θ * ∫ x in Ioi (1 : ℝ), positiveKernel θ q x)

private theorem continuousAt_branchCumulant_one {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 3) :
    ContinuousAt (fun θ => branchCumulant θ q) 1 := by
  let l := max (3 / 4 : ℝ) ((q + 1) / 4)
  let u := min ((1 + q) / 2) (3 / 2 : ℝ)
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (le_max_left _ _)
  have hl₁ : l < 1 := max_lt (by norm_num) (by linarith [hq.2])
  have hlu : q < 2 * l + 1 := by dsimp [l]; linarith [le_max_right (3 / 4 : ℝ) ((q + 1) / 4), hq.2]
  have hu₁ : 1 < u := by dsimp [u]; exact lt_min (by linarith [hq.1]) (by norm_num)
  have hu₂ : u < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have huq : u < q := (min_le_left _ _).trans_lt (by linarith [hq.1])
  have hnegInt (θ : ℝ) (hθ₂ : θ < 2) (hθq : θ < q) :
      IntegrableOn (fun x => (x * (1 - x)) ^ (-θ - 1) * negativeNumerator q x) (Ioo (1 / 2) 1) :=
    IntegrableOn.congr_fun
      (IntegrableOn.mono_set (integrableOn_symmetricNegative (b := -θ) (q := q)
        (by linarith) (by linarith)) (Ioo_subset_Ioo_left (by norm_num)))
      (fun _ hx => symmetricNegative_eq_power_weight hx) measurableSet_Ioo
  have hposInt (θ : ℝ) (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθq : q < 2 * θ + 1) :
      IntegrableOn (fun x => (x * (x - 1)) ^ (-θ - 1) * (x ^ q - 1 + q * (1 - x))) (Ioi 1) :=
    IntegrableOn.congr_fun (integrableOn_positiveKernel hθ₀ hθ₂ hθq)
      (fun _ hx => positiveKernel_eq_power_weight hx) measurableSet_Ioi
  have hneg : ContinuousAt (fun t : ℝ => ∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-t) q x) 1 := by
    have heq : (fun t : ℝ => ∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-t) q x) =
        fun t => ∫ x in Ioo (1 / 2 : ℝ) 1, (x * (1 - x)) ^ (-t - 1) * negativeNumerator q x := by
      funext t
      exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => symmetricNegative_eq_power_weight hx
    rw [heq]
    apply continuousAt_integral_power_weight measurableSet_Ioo (by fun_prop)
      (by unfold negativeNumerator; fun_prop)
      (fun x hx => mul_pos (by linarith [hx.1]) (sub_pos.mpr hx.2)) hl₁ hu₁
      (hnegInt l (by linarith) (by linarith [hq.1])) (hnegInt u hu₂ huq)
  have hpos : ContinuousAt (fun t : ℝ => ∫ x in Ioi (1 : ℝ), positiveKernel t q x) 1 := by
    have heq : (fun t : ℝ => ∫ x in Ioi (1 : ℝ), positiveKernel t q x) =
        fun t => ∫ x in Ioi (1 : ℝ), (x * (x - 1)) ^ (-t - 1) * (x ^ q - 1 + q * (1 - x)) := by
      funext t
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => positiveKernel_eq_power_weight hx
    rw [heq]
    exact continuousAt_integral_power_weight measurableSet_Ioi (by fun_prop) (by fun_prop)
      (fun _ hx => mul_pos (zero_lt_one.trans hx) (sub_pos.mpr hx)) hl₁ hu₁
      (hposInt l hl₀ (by linarith) hlu) (hposInt u (by linarith) hu₂ (by linarith))
  have hd : ContinuousAt densityConstant 1 := by
    have hg : ContinuousAt Real.Gamma (2 : ℝ) :=
      (Real.differentiableAt_Gamma fun n h => by linarith [show (0 : ℝ) ≤ n by positivity]).continuousAt
    unfold densityConstant
    have hg' : ContinuousAt Real.Gamma (1 + 1 : ℝ) := by simpa only [one_add_one_eq_two] using hg
    have hc : ContinuousAt (fun θ : ℝ => θ + 1) 1 := by fun_prop
    exact (ContinuousAt.comp' (f := fun θ : ℝ => θ + 1) hg' hc).div_const _
  have hs : Continuous positiveMultiplier := by unfold positiveMultiplier; fun_prop
  exact hd.mul (hneg.add (hs.continuousAt.mul hpos))

private theorem continuousAt_kappaTheta_one {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 3) :
    ContinuousAt (fun θ => kappaTheta θ q) 1 := by
  have hg (x : ℝ) (hx : 0 < x) : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma fun n hn => by linarith [show (0 : ℝ) ≤ n by positivity]).continuousAt
  have ha := hg (q - 1) (by linarith [hq.1])
  have hb := hg (1 + 2 * 1 - q) (by linarith [hq.2])
  unfold kappaTheta
  have hh : ContinuousAt (fun θ : ℝ => Real.cos (Real.pi * (q - θ)) / Real.pi) 1 := by fun_prop
  have hc : ContinuousAt (fun θ : ℝ => q - θ) 1 := by fun_prop
  have hd : ContinuousAt (fun θ : ℝ => 1 + 2 * θ - q) 1 := by fun_prop
  exact (hh.mul (ContinuousAt.comp' (f := fun θ : ℝ => q - θ) ha hc)).mul
    (ContinuousAt.comp' (f := fun θ : ℝ => 1 + 2 * θ - q) hb hd)

private theorem branchCumulant_centered_one {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 3) :
    branchCumulant 1 q - q / 2 * branchCumulant 1 2 =
      kappaTheta 1 q - q / 2 * kappaTheta 1 2 := by
  have htwo : (2 : ℝ) ∈ Ioo (1 : ℝ) 3 := by norm_num
  have hl := (continuousAt_branchCumulant_one hq).sub
    ((continuousAt_branchCumulant_one htwo).const_mul (q / 2))
  have hr := (continuousAt_kappaTheta_one hq).sub
    ((continuousAt_kappaTheta_one htwo).const_mul (q / 2))
  have ho : IsOpen {t : ℝ | 1 / 2 < t ∧ t < 3 / 2 ∧ t < q ∧ q < 2 * t + 1} := by
    exact (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter
        ((isOpen_lt continuous_id continuous_const).inter
          (isOpen_lt continuous_const (show Continuous (fun t : ℝ => 2 * t + 1) by fun_prop))))
  have hmem : (1 : ℝ) ∈ {t : ℝ | 1 / 2 < t ∧ t < 3 / 2 ∧ t < q ∧ q < 2 * t + 1} :=
    ⟨by norm_num, by norm_num, hq.1, by linarith [hq.2]⟩
  have heq : (fun θ => branchCumulant θ q - q / 2 * branchCumulant θ 2) =ᶠ[𝓝[≠] (1 : ℝ)]
      (fun θ => kappaTheta θ q - q / 2 * kappaTheta θ 2) := by
    have hw : ∀ᶠ t : ℝ in 𝓝 1, t ∈ {t : ℝ | 1 / 2 < t ∧ t < 3 / 2 ∧ t < q ∧ q < 2 * t + 1} :=
      ho.mem_nhds hmem
    have he : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), t ≠ 1 := eventually_mem_nhdsWithin
    filter_upwards [hw.filter_mono nhdsWithin_le_nhds, he] with θ hθ hne
    obtain ⟨hlo, hhi, hlow, hhigh⟩ := hθ
    unfold branchCumulant
    rw [integral_branches_eq_kappaTheta_add_linear (by linarith) (by linarith) hne hlow hhigh,
      integral_branches_eq_kappaTheta_add_linear (by linarith) (by linarith) hne
        (by linarith) (by linarith)]
    ring
  exact tendsto_nhds_unique (hl.continuousWithinAt.tendsto)
    ((hr.continuousWithinAt.tendsto).congr' heq.symm)

theorem isKappaThetaCell_one :
    IsKappaThetaCell 1 (characteristics 1 (by constructor <;> norm_num) (anchoredDrift 1)) := by
  have hθ : (1 : ℝ) ∈ Ioc (1 / 2 : ℝ) (3 / 2) := by constructor <;> norm_num
  have hθ' := Ioc_subset_Icc_self hθ
  refine ⟨rfl, levyMeasure_Iio_neg_log_two _, ?_⟩
  intro q hq
  have htwo : (2 : ℝ) ∈ Ioo (1 : ℝ) (2 * 1 + 1) := by norm_num
  have hq' : q ∈ Ioo (1 : ℝ) 3 := ⟨hq.1, by linarith [hq.2]⟩
  apply (characteristics_anchored_kappa_iff hθ hq).mpr
  rw [cutoffCumulant_eq_combined hθ' hq, cutoffCumulant_eq_combined hθ' htwo,
    (combinedKernel_integrable_integral hθ' hq).2,
    (combinedKernel_integrable_integral hθ' htwo).2]
  have he := branchCumulant_centered_one hq'
  unfold branchCumulant at he
  linear_combination he

end GrowthFragmentationMartingales.KappaTheta
