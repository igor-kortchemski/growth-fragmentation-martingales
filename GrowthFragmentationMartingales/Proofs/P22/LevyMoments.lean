/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Shift
public import GrowthFragmentationMartingales.Proofs.Shift.Identity

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N5

open N2Shift

/-- At a root, the negative jump moment is finite and cancels the real Laplace exponent. -/
theorem root_negativeMoment {c : Characteristics} {q : ℝ} (h : c.IsRoot q) :
    c.Psi q ≠ ⊤ ∧ negativeMoment c q ≠ ⊤ ∧
      (c.Psi q).toReal = -(negativeMoment c q).toReal := by
  have hk : c.kappa q ≠ ⊤ := by rw [h.2]; exact EReal.zero_ne_top
  have hψ := (psi_ne_top_iff c q).mpr (largeMoment_ne_top_of_kappa_ne_top hk)
  have hn := negativeMoment_ne_top_of_kappa_ne_top hk
  refine ⟨hψ, hn, ?_⟩
  have hsum : (c.Psi q).toReal + (negativeMoment c q).toReal = 0 := by
    have he := congrArg EReal.toReal h.2
    rw [Characteristics.kappa, ← negativeMoment_def, EReal.toReal_add hψ (psi_ne_bot c q)
      (by simpa using hn) (EReal.coe_ennreal_ne_bot _), EReal.toReal_coe_ennreal,
      EReal.toReal_zero] at he
    exact he
  linarith

/-- If the Lévy measure charges negative marks, the exponent at a root is strictly negative. -/
theorem root_psi_toReal_neg {c : Characteristics} {q : ℝ} (h : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) : (c.Psi q).toReal < 0 := by
  obtain ⟨_, hfin, he⟩ := root_negativeMoment h
  rw [he, neg_lt_zero]
  apply ENNReal.toReal_pos _ hfin
  intro hz
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal ((1 - Real.exp z) ^ q)) := by fun_prop
  have hae := (lintegral_eq_zero_iff hm).mp hz
  apply hneg
  have hempty : ∀ᵐ z ∂c.levy.restrict (Iio 0), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Iio] with z hzero hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_sub_exp_pos hz) q))) hzero
  rw [ae_iff] at hempty
  simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hempty

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

/-- The unkilled exponential moment, expressed as a nonnegative integral. -/
theorem lintegral_driver_exp (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : 0 ≤ q)
    (hψ : c.Psi q ≠ ⊤) (s : ℝ≥0) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (q * ξ w s)) ∂μ) =
      ENNReal.ofReal (Real.exp (s * ((c.Psi q).toReal + c.killing))) := by
  have hi := hξ.laplace 0 s zero_le q hq hψ
  simp only [mgf, hξ.zero, sub_zero, NNReal.coe_zero] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le), hi]
  by_contra hn
  rw [integral_undef hn] at hi
  exact (Real.exp_pos _).ne' hi.symm

/-- The nonnegative live moment factors into the unkilled moment and survival probability. -/
theorem lintegral_killed_exp_factor (hξ : IsDriver c ξ ζ μ) (q : ℝ) (s : ℝ≥0) :
    (∫⁻ w, if (s : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0 ∂μ) =
      ENNReal.ofReal (Real.exp (-(c.killing * s))) *
        ∫⁻ w, ENNReal.ofReal (Real.exp (q * ξ w s)) ∂μ := by
  let := hξ.isProbabilityMeasure
  let F (z : ℝ≥0∞) : ℝ≥0∞ := (Ioi (s : ℝ≥0∞)).indicator 1 z
  let G (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * y))
  have hF : Measurable F := measurable_const.indicator measurableSet_Ioi
  have hG : Measurable G := by fun_prop
  have hind : IndepFun ζ (fun w => ξ w s) μ :=
    hξ.indepFun_lifetime.comp measurable_id (measurable_pi_apply s)
  have hy := hξ.measurable s
  calc
    _ = ∫⁻ w, F (ζ w) * G (ξ w s) ∂μ := by
      apply lintegral_congr
      intro w
      by_cases hw : (s : ℝ≥0∞) < ζ w <;> simp [F, G, hw]
    _ = ∫⁻ p, F p.1 * G p.2 ∂(μ.map ζ).prod (μ.map fun w => ξ w s) := by
      rw [← hind.map_prod_eq_prod_map_map hξ.measurable_lifetime.aemeasurable hy.aemeasurable]
      exact (lintegral_map ((hF.comp measurable_fst).mul (hG.comp measurable_snd))
        (hξ.measurable_lifetime.prodMk hy)).symm
    _ = _ := by
      rw [lintegral_prod_mul hF.aemeasurable hG.aemeasurable,
        lintegral_map hF hξ.measurable_lifetime, lintegral_map hG hy]
      have hsurvival : (∫⁻ w, F (ζ w) ∂μ) =
          ENNReal.ofReal (Real.exp (-(c.killing * s))) := by
        rw [show (fun w => F (ζ w)) = (ζ ⁻¹' Ioi (s : ℝ≥0∞)).indicator 1 from by
          ext w; by_cases hw : (s : ℝ≥0∞) < ζ w <;> simp [F, hw]]
        rw [lintegral_indicator_one (hξ.measurable_lifetime measurableSet_Ioi)]
        exact hξ.lifetime_gt s
      rw [hsurvival]

/-- Independence of the driver and its lifetime supplies the killing factor. -/
theorem lintegral_killed_exp (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : 0 ≤ q)
    (hψ : c.Psi q ≠ ⊤) (s : ℝ≥0) :
    (∫⁻ w, if (s : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0 ∂μ) =
      ENNReal.ofReal (Real.exp (s * (c.Psi q).toReal)) := by
  rw [lintegral_killed_exp_factor hξ, lintegral_driver_exp hξ hq hψ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

end GrowthFragmentationMartingales.N5
