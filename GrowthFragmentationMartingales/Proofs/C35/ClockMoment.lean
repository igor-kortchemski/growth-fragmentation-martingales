/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.MarginalTilt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N5 N13 BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations (clock)

/-- All positive powers of the independent exponential sampling time are integrable. -/
theorem lintegral_switchTimeLaw_rpow_lt_top {a β : ℝ} (ha : a < 0) (hβ : 0 < β) :
    (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ^ β ∂switchTimeLaw a) < ⊤ := by
  let J (s : ℝ) := s ^ β * Real.exp (s * a)
  have hJ : IntegrableOn J (Ioi 0) := by
    simpa only [J, Real.rpow_one, neg_neg, mul_comm a] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β) (b := -a)
        (by linarith) zero_lt_one (neg_pos.mpr ha)
  have hi := ofReal_integral_eq_lintegral_ofReal hJ
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt (show 0 < s from hs)) _) (Real.exp_nonneg _))
  have hm : Measurable (fun s : ℝ≥0 => (s : ℝ≥0∞) ^ β) :=
    measurable_coe_nnreal_ennreal.pow_const β
  have hw : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (-a) * ENNReal.ofReal (Real.exp (s * a))) :=
    measurable_const.mul ((show Measurable (fun s : ℝ≥0 => (s : ℝ) * a) by fun_prop).exp.ennreal_ofReal)
  rw [switchTimeLaw, lintegral_withDensity_eq_lintegral_mul _ hw hm]
  simp only [Pi.mul_apply]
  have hpow (s : ℝ≥0) : (s : ℝ≥0∞) ^ β = ENNReal.ofReal ((s : ℝ) ^ β) := by
    calc
      _ = ENNReal.ofReal (s : ℝ) ^ β := by rw [ENNReal.ofReal_coe_nnreal]
      _ = _ := ENNReal.ofReal_rpow_of_nonneg s.coe_nonneg hβ.le
  simp_rw [hpow, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    mul_comm (Real.exp _)]
  rw [lintegral_const_mul _ (show Measurable (fun s : ℝ≥0 => ENNReal.ofReal (J s)) by
    unfold J; fun_prop)]
  have he : ((↑) : ℝ≥0 → ℝ) '' Ioi (0 : ℝ≥0) = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact NNReal.coe_pos.mpr (show 0 < s from hs)
    · intro hx
      exact ⟨⟨x, (show 0 < x from hx).le⟩, NNReal.coe_pos.mp hx, rfl⟩
  have hsub : (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (J s) ∂lebNN) =
      ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioi (0 : ℝ≥0), ENNReal.ofReal (J s) :=
    setLIntegral_subtype measurableSet_Ici (Ioi (0 : ℝ≥0)) (fun s : ℝ => ENNReal.ofReal (J s))
  rw [he] at hsub
  change ENNReal.ofReal (-a) * (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (J s) ∂lebNN) < ⊤
  rw [hsub, ← hi]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top

/-- For powers at least one, Hölder controls the elapsed clock by the deterministic
critical exponential moments. -/
theorem lintegral_clock_rpow_le {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {α β : ℝ} (hβ : 1 ≤ β)
    (hcrit : ∀ s : ℝ≥0, (∫⁻ f : ZeroDriver, expWeight (β * (-α * f.1.1 s)) ∂Q) = 1)
    (s : ℝ≥0) :
    (∫⁻ f : ZeroDriver, clock (-α) f.1.1 s ^ β ∂Q) ≤ (s : ℝ≥0∞) ^ β := by
  let _ := h.isProbabilityMeasure
  by_cases hs : s = 0
  · subst s
    simp [PlanarMapsGrowthFragmentations.LampertiPath.clock_zero,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hβ)]
  let μ := volume.restrict (Ioc (0 : ℝ) (s : ℝ))
  have hsμ : μ univ = (s : ℝ≥0∞) := by
    rw [show μ univ = volume (Ioc (0 : ℝ) (s : ℝ)) from Measure.restrict_apply_univ _]
    simp
  let J (p : ZeroDriver × ℝ) := expWeight (-α * p.1.1.1 p.2.toNNReal)
  have hm : Measurable J :=
    ((DLoc.measurable_eval₂.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (show Measurable (fun p : ZeroDriver × ℝ => p.2.toNNReal) by fun_prop))).const_mul (-α)).exp.ennreal_ofReal
  have hp (f : ZeroDriver) : clock (-α) f.1.1 s = ∫⁻ t, J (f, t) ∂μ := rfl
  have hp0 : 0 < β := zero_lt_one.trans_le hβ
  have hpow (t : ℝ) (f : ZeroDriver) : J (f, t) ^ β =
      expWeight (β * (-α * f.1.1 t.toNNReal)) := by
    dsimp [J, expWeight]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm _ β]
  have hpath (f : ZeroDriver) :
      clock (-α) f.1.1 s ^ β ≤ (s : ℝ≥0∞) ^ (β - 1) * ∫⁻ t, J (f, t) ^ β ∂μ := by
    have H := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
      (f := fun _ => 1) (g := fun t => J (f, t) ^ β) measurable_const.aemeasurable
      ((hm.comp (measurable_const.prodMk measurable_id)).pow_const β).aemeasurable
      (p := 1 - β⁻¹) (q := β⁻¹) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hβ))
      (inv_nonneg.mpr hp0.le) (sub_add_cancel _ _)
    have hmul : (1 - β⁻¹) * β = β - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
    have hH := ENNReal.rpow_le_rpow H hp0.le
    simpa only [ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp0.ne', mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hmul, hp, lintegral_const,
      hsμ] using hH
  calc
    _ ≤ ∫⁻ f, (s : ℝ≥0∞) ^ (β - 1) * ∫⁻ t, J (f, t) ^ β ∂μ ∂Q :=
      lintegral_mono hpath
    _ = _ := by
      have hF := (hm.pow_const β).lintegral_prod_right' (ν := μ)
      rw [lintegral_const_mul _ hF, lintegral_lintegral_swap (hm.pow_const β).aemeasurable]
      simp_rw [hpow, hcrit, lintegral_const, one_mul, hsμ]
      conv_lhs => rhs; rw [← ENNReal.rpow_one (s : ℝ≥0∞)]
      rw [← ENNReal.rpow_add_of_nonneg (β - 1) 1 (sub_nonneg.mpr hβ) zero_le_one, sub_add_cancel]

/-- At powers at least one, the critical clock moment at the exponential cut
follows from the unit exponential moments at deterministic times. -/
theorem lintegral_spineCutLaw_clock_rpow_lt_top_of_one_le {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {α β a : ℝ} (ha : a < 0) (hβ : 1 ≤ β)
    (hcrit : ∀ s : ℝ≥0, (∫⁻ f : ZeroDriver, expWeight (β * (-α * f.1.1 s)) ∂Q) = 1) :
    (∫⁻ z, z.2 ^ β ∂spineCutLaw Q α a) < ⊤ := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have hm := measurable_spineCutData h α
  rw [spineCutLaw, lintegral_map (measurable_snd.pow_const β) hm]
  rw [lintegral_prod (fun p : ℝ≥0 × ZeroDriver => clock (-α) p.2.1.1 p.1 ^ β)
    (hm.snd.pow_const β).aemeasurable]
  exact (lintegral_mono (lintegral_clock_rpow_le h hβ hcrit)).trans_lt
    (lintegral_switchTimeLaw_rpow_lt_top ha (zero_lt_one.trans_le hβ))

end GrowthFragmentationMartingales.N22
