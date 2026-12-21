/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.CompensatedBeta
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.KappaTheta

private theorem integral_compensated_beta_three {a c b : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : -2 < b) (hb₀ : b ≠ 0) (hb₁ : b ≠ -1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) *
        ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) +
          (c - a) * (1 - t) ^ c) =
      Real.Gamma b * (Real.Gamma a / Real.Gamma (b + a) +
        (a - c - 1) * Real.Gamma c / Real.Gamma (b + c) +
        (c - a) * Real.Gamma (c + 1) / Real.Gamma (b + (c + 1))) := by
  let aa : Fin 3 → ℝ := ![a, c, c + 1]
  let cc : Fin 3 → ℝ := ![1, a - c - 1, c - a]
  have hpos : ∀ i ∈ Finset.univ, 0 < aa i := by
    intro i _
    fin_cases i <;> simp [aa] <;> linarith
  have h₀ : ∑ i, cc i = 0 := by
    simp [cc, Fin.sum_univ_succ]
    ring
  have h₁ : ∑ i, cc i * (aa i - 1) = 0 := by
    simp [cc, aa, Fin.sum_univ_succ]
    ring
  have h := integral_compensated_beta Finset.univ aa cc hpos h₀ h₁ hb hb₀ hb₁
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, aa, cc, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul,
    add_sub_cancel_right] at h
  simpa only [add_assoc, div_eq_mul_inv] using h

private theorem integrableOn_compensated_beta_three {a c b : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : -2 < b) :
    IntegrableOn (fun t : ℝ => t ^ (b - 1) *
        ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) +
          (c - a) * (1 - t) ^ c)) (Ioo 0 1) := by
  let aa : Fin 3 → ℝ := ![a, c, c + 1]
  let cc : Fin 3 → ℝ := ![1, a - c - 1, c - a]
  have hpos : ∀ i ∈ Finset.univ, 0 < aa i := by
    intro i _
    fin_cases i <;> simp [aa] <;> linarith
  have h₀ : ∑ i, cc i = 0 := by
    simp [cc, Fin.sum_univ_succ]
    ring
  have h₁ : ∑ i, cc i * (aa i - 1) = 0 := by
    simp [cc, aa, Fin.sum_univ_succ]
    ring
  have h := integrableOn_compensated_beta Finset.univ aa cc hpos h₀ h₁ hb
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, aa, cc, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul, add_sub_cancel_right, add_assoc] using h

/-- The compensated positive-jump integrand before multiplication by the density constant. -/
noncomputable def positiveKernel (θ q x : ℝ) : ℝ :=
  x ^ (-θ - 1) * (x - 1) ^ (-θ - 1) * (x ^ q - 1 + q * (1 - x))

private noncomputable def positiveProfile (θ q t : ℝ) : ℝ :=
  t ^ (-θ - 1) * ((1 - t) ^ (2 * θ + 1 - q - 1) +
    (2 * θ + 1 - q - 2 * θ - 1) * (1 - t) ^ (2 * θ - 1) +
    (2 * θ - (2 * θ + 1 - q)) * (1 - t) ^ (2 * θ))

private theorem positiveProfile_inv {θ q t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t⁻¹ ^ 2 * positiveKernel θ q t⁻¹ = positiveProfile θ q (1 - t) := by
  unfold positiveKernel positiveProfile
  rw [sub_sub_cancel,
    show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.1.ne'],
    show 1 - t⁻¹ = -(1 - t) / t by field_simp [ht.1.ne']; ring,
    Real.div_rpow (sub_nonneg.mpr ht.2.le) ht.1.le, ← Real.rpow_two,
    Real.inv_rpow ht.1.le, Real.inv_rpow ht.1.le, Real.inv_rpow ht.1.le,
    ← Real.rpow_neg ht.1.le, ← Real.rpow_neg ht.1.le, ← Real.rpow_neg ht.1.le]
  have hcombine : t ^ (-(2 : ℝ)) * t ^ (-(-θ - 1)) / t ^ (-θ - 1) =
      t ^ (2 * θ) := by
    rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]
    congr 1
    ring
  have htSplit : t ^ (2 * θ) = t ^ (2 * θ - 1) * t := by
    conv_lhs => rw [show 2 * θ = (2 * θ - 1) + 1 by ring, Real.rpow_add ht.1, Real.rpow_one]
  rw [show (2 * θ + 1 - q) - 1 = 2 * θ + -q by ring, Real.rpow_add ht.1]
  calc
    _ = (1 - t) ^ (-θ - 1) *
        (t ^ (-(2 : ℝ)) * t ^ (-(-θ - 1)) / t ^ (-θ - 1)) *
        (t ^ (-q) - 1 + q * (-(1 - t) / t)) := by ring
    _ = _ := by
      rw [hcombine, htSplit]
      field_simp [ht.1.ne']
      ring

/-- Integrability of the compensated positive branch, including the removable pole at `θ = 1`. -/
theorem integrableOn_positiveKernel {θ q : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < 2)
    (hq : q < 2 * θ + 1) : IntegrableOn (positiveKernel θ q) (Ioi 1) := by
  rw [integrableOn_Ioi_one_inv]
  have hi : IntegrableOn (positiveProfile θ q) (Ioo 0 1) :=
    integrableOn_compensated_beta_three (by linarith : 0 < 2 * θ + 1 - q)
      (by positivity : 0 < 2 * θ) (by linarith : -2 < -θ)
  have hc := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi
  have hr : IntegrableOn (fun t => positiveProfile θ q (1 - t)) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    simpa only [sub_self, sub_zero] using (hc.comp_sub_left 1).symm
  exact hr.congr_fun (fun _ ht => (positiveProfile_inv ht).symm) measurableSet_Ioo

/-- The compensated positive-jump integral in `eq:PsiTheta`, without its density constant,
for the parameters at which the Gamma factor has no pole. -/
theorem integral_positive_compensated {θ q : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) (hq : q < 2 * θ + 1) :
    ∫ x in Ioi (1 : ℝ), x ^ (-θ - 1) * (x - 1) ^ (-θ - 1) *
        (x ^ q - 1 + q * (1 - x)) =
      Real.Gamma (-θ) * (Real.Gamma (2 * θ + 1 - q) / Real.Gamma (θ + 1 - q) +
        (q - 1) * Real.Gamma (2 * θ + 1) / Real.Gamma (θ + 1) -
        q * Real.Gamma (2 * θ) / Real.Gamma θ) := by
  have hb₀ : -θ ≠ 0 := neg_ne_zero.mpr hθ₀.ne'
  have hb₁ : -θ ≠ -1 := fun he => hθ₁ (by linarith)
  have hb₂ : -2 < -θ := by linarith
  rw [integral_Ioi_one_inv]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) *
        ((1 - t) ^ ((2 * θ + 1 - q) - 1) +
          ((2 * θ + 1 - q) - (2 * θ) - 1) * (1 - t) ^ ((2 * θ) - 1) +
          ((2 * θ) - (2 * θ + 1 - q)) * (1 - t) ^ (2 * θ)) := by
      have hreflect := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => t ^ (-θ - 1) *
          ((1 - t) ^ ((2 * θ + 1 - q) - 1) +
            ((2 * θ + 1 - q) - (2 * θ) - 1) * (1 - t) ^ ((2 * θ) - 1) +
            ((2 * θ) - (2 * θ + 1 - q)) * (1 - t) ^ (2 * θ))) (a := 0) (b := 1) 1
      simp only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo] at hreflect
      rw [← hreflect]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact positiveProfile_inv ht
    _ = _ := by
      rw [integral_compensated_beta_three (by linarith : 0 < 2 * θ + 1 - q)
        (by positivity : 0 < 2 * θ) hb₂ hb₀ hb₁,
        show -θ + (2 * θ + 1 - q) = θ + 1 - q by ring,
        show -θ + 2 * θ = θ by ring,
        show -θ + (2 * θ + 1) = θ + 1 by ring]
      ring

end GrowthFragmentationMartingales.KappaTheta
