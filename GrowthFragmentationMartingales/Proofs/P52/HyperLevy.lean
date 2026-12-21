/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.CompensatedIntegral
public import GrowthFragmentationMartingales.Proofs.T51.LevyUniqueness

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

noncomputable def hyperNormalizer (γ h : ℝ) : ℝ :=
  Real.Gamma (1 - γ) * Real.Gamma (1 - h)

theorem hyperNormalizer_pos {γ h : ℝ} (hγ : γ < 1) (hh : h < 1) :
    0 < hyperNormalizer γ h :=
  mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hγ)) (Real.Gamma_pos_of_pos (sub_pos.mpr hh))

noncomputable def hyperNegative (β γ h : ℝ) : ℝ → ℝ :=
  branchDensity (β + h) (β + h + γ) γ h β

noncomputable def hyperPositive (β γ h : ℝ) : ℝ → ℝ :=
  branchDensity γ (β + h + γ) h γ (-β)

noncomputable def halfLevy (D : ℝ → ℝ) (N : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (D t / N))

/-- The nonnegative densities obtained from the two branches of the Beta convolution. -/
noncomputable def hyperLevy (β γ h : ℝ) : Measure ℝ :=
  (halfLevy (hyperNegative β γ h) (hyperNormalizer γ h)).map Neg.neg +
    halfLevy (hyperPositive β γ h) (hyperNormalizer γ h)

theorem hyperNegative_nonneg {β γ h t : ℝ} (hβ : 0 < β) (hh : 0 < h) (ht : 0 < t) :
    0 ≤ hyperNegative β γ h t :=
  branchDensity_nonneg (add_pos hβ hh) hh.le (by linarith) ht

theorem hyperPositive_nonneg {β γ h t : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t) :
    0 ≤ hyperPositive β γ h t :=
  branchDensity_nonneg hγ hγ.le (by linarith) ht

theorem measurable_hyperNegative (β γ h : ℝ) : Measurable (hyperNegative β γ h) :=
  measurable_branchDensity _ _ _ _ _

theorem measurable_hyperPositive (β γ h : ℝ) : Measurable (hyperPositive β γ h) :=
  measurable_branchDensity _ _ _ _ _

private theorem halfLevy_integral {D f : ℝ → ℝ} {N : ℝ}
    (hD : Measurable D) (_hf : Measurable f) (hN : 0 < N)
    (hn : ∀ t > 0, 0 ≤ D t) (hi : IntegrableOn (fun t => f t * D t) (Ioi 0)) :
    Integrable f (halfLevy D N) ∧
      (∫ t, f t ∂halfLevy D N) = (∫ t in Ioi (0 : ℝ), f t * D t) / N := by
  let W (t : ℝ) := ENNReal.ofReal (D t / N)
  have hm : Measurable W := (hD.div_const _).ennreal_ofReal
  have hfinite : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), W t < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun t => (f t * D t) / N) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => (W t).toReal • f t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    dsimp only [W]
    rw [ENNReal.toReal_ofReal (div_nonneg (hn t ht) hN.le), smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · exact (integrable_withDensity_iff_integrable_smul' hm hfinite).mpr ((hi.div_const _).congr heq)
  · change (∫ t, f t ∂(volume.restrict (Ioi 0)).withDensity W) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm hfinite,
      ← integral_congr_ae heq, integral_div]

theorem hyperLevy_integral {β γ h : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hn : IntegrableOn (fun t => f (-t) * hyperNegative β γ h t) (Ioi 0))
    (hp : IntegrableOn (fun t => f t * hyperPositive β γ h t) (Ioi 0)) :
    Integrable f (hyperLevy β γ h) ∧
      (∫ y, f y ∂hyperLevy β γ h) =
        ((∫ t in Ioi (0 : ℝ), f (-t) * hyperNegative β γ h t) +
          (∫ t in Ioi (0 : ℝ), f t * hyperPositive β γ h t)) / hyperNormalizer γ h := by
  have hN := hyperNormalizer_pos hγ.2 hh.2
  obtain ⟨hin, hen⟩ := halfLevy_integral (measurable_hyperNegative β γ h)
    (hf.comp measurable_neg) hN (fun _ => hyperNegative_nonneg hβ hh.1) hn
  obtain ⟨hip, hep⟩ := halfLevy_integral (measurable_hyperPositive β γ h)
    hf hN (fun _ => hyperPositive_nonneg hβ hγ.1) hp
  have hn' := (integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable).mpr hin
  constructor
  · exact hn'.add_measure hip
  · simp only [Function.comp_apply] at hen
    rw [hyperLevy, integral_add_measure hn' hip,
      integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable, hen, hep, add_div]

theorem hyperLevy_zero (β γ h : ℝ) : hyperLevy β γ h {0} = 0 := by
  rw [hyperLevy, Measure.add_apply, Measure.map_apply measurable_neg (measurableSet_singleton _),
    show (Neg.neg : ℝ → ℝ) ⁻¹' {0} = {0} by ext; simp, halfLevy, halfLevy,
    withDensity_apply _ (measurableSet_singleton _), withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _),
    show ({0} : Set ℝ) ∩ Ioi 0 = ∅ by simp]
  simp

/-- A common power order for both jump densities. -/
theorem hyperDensity_bounds {β γ h : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ α ∈ Ioo (1 : ℝ) 2,
      HalfLineBounds (hyperNegative β γ h) (-α - 1) (β + h) ∧
      HalfLineBounds (hyperPositive β γ h) (-α - 1) γ := by
  obtain ⟨α, hm, hα₂⟩ := exists_between (show max 1 (γ + h) < 2 from
    max_lt (by norm_num) (by linarith [hγ.2, hh.2]))
  have hα₁ := (le_max_left 1 (γ + h)).trans_lt hm
  have hα := (le_max_right 1 (γ + h)).trans_lt hm
  refine ⟨α, ⟨hα₁, hα₂⟩, ?_, ?_⟩
  · exact branchDensity_halfLineBounds (add_pos hβ hh.1)
      (by linarith [hγ.1, hh.1]) (by linarith) hγ hh.1.le hα₁ hα
  · exact branchDensity_halfLineBounds hγ.1
      (by linarith [hγ.1, hh.1]) (by linarith) hh hγ.1.le hα₁ (by linarith)

theorem minSq_halfLineBounds : HalfLineBounds (fun t : ℝ => min 1 (t ^ 2)) 2 0 := by
  refine ⟨1, zero_lt_one, ?_, ?_⟩
  · intro t _
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), one_mul, Real.rpow_two]
    exact min_le_right _ _
  · intro t _
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), neg_zero, zero_mul,
      Real.exp_zero, one_mul]
    exact min_le_left _ _

theorem hyperLevy_min_sq {β γ h : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂hyperLevy β γ h < ∞ := by
  obtain ⟨α, hα, hn, hp⟩ := hyperDensity_bounds hβ hγ hh
  have hn' := (minSq_halfLineBounds.mul hn).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => min 1 (t ^ 2)).mul (measurable_hyperNegative _ _ _))
    (by linarith [hα.2]) (by linarith [hh.1])
  have hp' := (minSq_halfLineBounds.mul hp).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => min 1 (t ^ 2)).mul (measurable_hyperPositive _ _ _))
    (by linarith [hα.2]) (by linarith [hγ.1])
  have hi := (hyperLevy_integral hβ hγ hh (f := fun y => min 1 (y ^ 2)) (by fun_prop)
    (by simpa only [neg_sq] using hn') hp').1
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
    le_min zero_le_one (sq_nonneg _))).mp hi.hasFiniteIntegral

theorem hyperLevy_exp {β γ h z : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hz : z < γ) :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (z * y)) ∂hyperLevy β γ h < ∞ := by
  let f := (Ioi (1 : ℝ)).indicator (fun y => Real.exp (z * y))
  have hm : Measurable f := (by fun_prop : Measurable fun y => Real.exp (z * y)).indicator measurableSet_Ioi
  obtain ⟨α, hα, _, hP⟩ := hyperDensity_bounds hβ hγ hh
  have hF : HalfLineBounds f (α + 1) (-z) := by
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro t ht
      unfold f
      rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr ht.2.le), norm_zero, one_mul]
      exact Real.rpow_nonneg ht.1.le _
    · intro t ht
      by_cases h : 1 < t
      · unfold f
        rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h), Real.norm_of_nonneg (Real.exp_pos _).le,
          one_mul, neg_neg]
      · unfold f
        rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from h), norm_zero, one_mul]; positivity
  have hiP := (hF.mul hP).integrableOn (hm.mul (measurable_hyperPositive _ _ _)) (by linarith) (by linarith)
  have hiN : IntegrableOn (fun t => f (-t) * hyperNegative β γ h t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 0))
      (fun t ht => ?_) measurableSet_Ioi
    unfold f
    rw [indicator_of_notMem (show -t ∉ Ioi (1 : ℝ) from fun he => by linarith [show 0 < t from ht,
      show 1 < -t from he]), zero_mul]
  have hi := (hyperLevy_integral hβ hγ hh hm hiN hiP).1
  have hnn : ∀ y, 0 ≤ f y := fun y => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hlin := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).mp hi.hasFiniteIntegral
  rw [← lintegral_indicator measurableSet_Ioi]
  have heq : ((Ioi (1 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (z * y)))) =
      fun y => ENNReal.ofReal (f y) := by
    funext y
    by_cases hy : y ∈ Ioi (1 : ℝ) <;> simp [f, hy]
  rwa [heq]

end GrowthFragmentationMartingales.P52
