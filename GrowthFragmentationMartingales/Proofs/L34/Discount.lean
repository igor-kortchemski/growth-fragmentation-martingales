/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N14

/-- Exponential discount in physical time. -/
@[expose] noncomputable def discount (a t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * t))

theorem measurable_discount (a : ℝ) : Measurable (discount a) :=
  (measurable_const.mul measurable_id).exp.ennreal_ofReal

theorem lintegral_discount_tail {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫⁻ s in Ici u, discount a s) = ENNReal.ofReal (Real.exp (-a * u) / a) := by
  simp only [discount]
  rw [← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) u)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  congr 1
  ring

theorem lintegral_time_shift (s : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ici (0 : ℝ), F (s + t)) = ∫⁻ t in Ici s, F t := by
  have he := (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_emb
    (measurableEmbedding_addLeft s) F (Ici 0)
  rw [image_const_add_Ici, add_zero] at he
  exact he

private theorem lintegral_discount_prefix {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    ENNReal.ofReal a * (∫⁻ s in Icc (0 : ℝ) u, discount a s) + discount a u = 1 := by
  have hunion : Ici (0 : ℝ) = Ico 0 u ∪ Ici u := (Ico_union_Ici_eq_Ici hu).symm
  have hdis : Disjoint (Ico (0 : ℝ) u) (Ici u) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂
  have he :
      (∫⁻ s in Ici (0 : ℝ), discount a s) =
        (∫⁻ s in Icc (0 : ℝ) u, discount a s) + (∫⁻ s in Ici u, discount a s) := by
    rw [hunion, lintegral_union measurableSet_Ici hdis, restrict_Ico_eq_restrict_Ioc,
      restrict_Ioc_eq_restrict_Icc]
  have hmul (t : ℝ) :
      ENNReal.ofReal a * (∫⁻ s in Ici t, discount a s) = discount a t := by
    rw [lintegral_discount_tail ha, discount, ← ENNReal.ofReal_mul ha.le, mul_comm a,
      div_mul_cancel₀ _ ha.ne']
  have h := congrArg (fun b => ENNReal.ofReal a * b) he
  rw [mul_add, hmul, hmul] at h
  simpa [discount] using h.symm

/-- Integrating the first time variable with an exponential weight yields the
undiscounted integral less the exponentially discounted integral, in additive form. -/
theorem lintegral_discount_convolution {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ENNReal.ofReal a * (∫⁻ s in Ici (0 : ℝ), discount a s *
      (∫⁻ t in Ici (0 : ℝ), F (s + t))) +
        (∫⁻ u in Ici (0 : ℝ), discount a u * F u) =
      ∫⁻ u in Ici (0 : ℝ), F u := by
  simp_rw [lintegral_time_shift]
  let K (s u : ℝ) := (Ici s).indicator F u * discount a s
  have hm : Measurable (Function.uncurry K) := by
    exact ((hF.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)).mul
      ((measurable_discount a).comp measurable_fst)
  have he (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      discount a s * (∫⁻ t in Ici s, F t) =
        ∫⁻ u in Ici (0 : ℝ), K s u := by
    change _ = ∫⁻ u in Ici (0 : ℝ), (Ici s).indicator F u * discount a s
    simp_rw [← indicator_mul_const]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr hs), lintegral_mul_const _ hF, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ici he, lintegral_lintegral_swap hm.aemeasurable]
  have he' (u : ℝ) : (∫⁻ s in Ici (0 : ℝ), K s u) =
      (∫⁻ s in Icc (0 : ℝ) u, discount a s) * F u := by
    have hfun (s : ℝ) : K s u = (Iic u).indicator (fun s => discount a s * F u) s := by
      by_cases h : s ≤ u <;> simp [K, h, mul_comm]
    simp_rw [hfun]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ici_inter_Iic, lintegral_mul_const _ (measurable_discount a)]
  simp_rw [he']
  have hprefix : Measurable (fun u : ℝ => ∫⁻ s in Icc (0 : ℝ) u, discount a s) := by
    have hh : Measurable (fun p : ℝ × ℝ => (Iic p.1).indicator (discount a) p.2) :=
      ((measurable_discount a).comp measurable_snd).indicator
        (measurableSet_le measurable_snd measurable_fst)
    have hpre (u : ℝ) : (∫⁻ s in Ici (0 : ℝ), (Iic u).indicator (discount a) s) =
        ∫⁻ s in Icc (0 : ℝ) u, discount a s := by
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ici_inter_Iic]
    simp_rw [← hpre]
    exact hh.lintegral_prod_right'
  have hprod : Measurable (fun u : ℝ => (∫⁻ s in Icc (0 : ℝ) u, discount a s) * F u) :=
    hprefix.mul hF
  have hdisc : Measurable (fun u => discount a u * F u) := (measurable_discount a).mul hF
  rw [← lintegral_const_mul _ hprod, ← lintegral_add_right _ hdisc]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro u hu
  change ENNReal.ofReal a * ((∫⁻ s in Icc (0 : ℝ) u, discount a s) * F u) +
    discount a u * F u = F u
  rw [← mul_assoc, ← add_mul, lintegral_discount_prefix ha hu, one_mul]

end GrowthFragmentationMartingales.N14
