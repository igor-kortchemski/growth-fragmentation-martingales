/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.Boundary

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open N2Shift

private noncomputable def scaleAffine (c : Characteristics) (a k : ℝ≥0) (b : ℝ) :
    Characteristics where
  sigmaSq := a * c.sigmaSq
  drift := a * c.drift + b
  levy := (a : ℝ≥0∞) • c.levy
  killing := a * c.killing + k
  levy_zero := by simp [Measure.smul_apply, c.levy_zero]
  lintegral_min_sq_lt_top := by
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top c.lintegral_min_sq_lt_top
  exists_exp_moment := by
    obtain ⟨r, hr, hm⟩ := c.exists_exp_moment
    exact ⟨r, hr, by
      rw [setLIntegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hm⟩

private theorem kappa_scaleAffine {c : Characteristics} {q v : ℝ}
    (hv : c.kappa q = (v : EReal)) (a k : ℝ≥0) (b : ℝ) :
    (scaleAffine c a k b).kappa q = ((a * v + b * q - k : ℝ) : EReal) := by
  have hm : c.kappa q ≠ ⊤ := hv ▸ EReal.coe_ne_top _
  have hl := largeMoment_ne_top_of_kappa_ne_top hm
  have hn := negativeMoment_ne_top_of_kappa_ne_top hm
  let d := scaleAffine c a k b
  have hl' : largeMoment d q = (a : ℝ≥0∞) * largeMoment c q := by
    unfold largeMoment d scaleAffine
    rw [setLIntegral_smul_measure, smul_eq_mul]
  have hn' : negativeMoment d q = (a : ℝ≥0∞) * negativeMoment c q := by
    unfold negativeMoment d scaleAffine
    rw [setLIntegral_smul_measure, smul_eq_mul]
  have hd₁ : largeMoment d q ≠ ⊤ := by
    rw [hl']
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hl
  have hd₂ : negativeMoment d q ≠ ⊤ := by
    rw [hn']
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hn
  change d.kappa q = _
  rw [← EReal.coe_toReal ((kappa_ne_top_iff d q).mpr ⟨hd₁, hd₂⟩) (kappa_ne_bot d q),
    EReal.coe_eq_coe_iff, kappa_toReal d q hd₁ hd₂, hl', hn']
  have hv' := kappa_toReal c q hl hn
  rw [hv, EReal.toReal_coe] at hv'
  simp only [d, scaleAffine, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_mul, smul_eq_mul]
  rw [hv']
  ring

/-- The index-one candidate permits extra killing. Its cumulant equals the
recentered exponent plus the difference between the prescribed and chosen killing. -/
theorem exists_index_one_candidate {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (k : ℝ≥0) :
    ∃ cL : Characteristics, cL.levy (Iio (-Real.log 2)) = 0 ∧ cL.killing = k ∧
      ∀ q ∈ Ioo (1 : ℝ) 3, cL.kappa q =
        ((hyperPhi 1 (1 - h) h (q - (1 + 1 + h)) + 2 * Real.cos (Real.pi * h) - k : ℝ) :
          EReal) := by
  obtain ⟨c₁, hc₁⟩ := existsKappaThetaCell_proof 1 (by constructor <;> norm_num)
  let a : ℝ≥0 := ⟨Real.sin (Real.pi * h), Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hh.1.le)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh.2.le Real.pi_pos.le)⟩
  let b := Real.cos (Real.pi * h)
  let cL := scaleAffine c₁ a k b
  refine ⟨cL, by simp [cL, scaleAffine, Measure.smul_apply, hc₁.2.1], ?_, ?_⟩
  · simp [cL, scaleAffine, hc₁.1]
  · intro q hq
    have hq' : q ∈ Ioo (1 : ℝ) (2 * 1 + 1) := by norm_num at hq ⊢; exact hq
    rw [show cL = scaleAffine c₁ a k b from rfl, kappa_scaleAffine (hc₁.2.2 q hq') a k b,
      hyperPhi_one_recenter_at_index_one _ hq, EReal.coe_eq_coe_iff]
    change Real.sin (Real.pi * h) * kappaTheta 1 q + b * q - (k : ℝ) =
      Real.sin (Real.pi * h) * kappaTheta 1 q + b * (q - 2) + 2 * b - (k : ℝ)
    ring

/-- When γ + γ̂ = 1, an affine change of the index-one cumulant gives the locally
largest representation with the prescribed killing. -/
theorem exists_rep_at_index_one {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) {c : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (1 - h), c.Psi q = (hyperPhi 1 (1 - h) h q : EReal)) :
    ∃ cL : Characteristics, c.IsLocallyLargestRep (1 + 1 + h) cL ∧
      (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) := by
  obtain ⟨c₁, hc₁⟩ := existsKappaThetaCell_proof 1 (by constructor <;> norm_num)
  have hlo : 0 < Real.pi * h := mul_pos Real.pi_pos hh
  have hhi : Real.pi * h ≤ Real.pi / 2 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hh' Real.pi_pos.le
  let a : ℝ≥0 := ⟨Real.sin (Real.pi * h), Real.sin_nonneg_of_nonneg_of_le_pi hlo.le
    (by linarith [Real.pi_pos])⟩
  let b := Real.cos (Real.pi * h)
  let k : ℝ≥0 := ⟨2 * b, mul_nonneg (by norm_num)
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hhi)⟩
  let cL := scaleAffine c₁ a k b
  refine ⟨cL, ?_, ?_⟩
  · apply isLocallyLargestRep_of_kappa_eq_recenter (θ := 1) (h := h) hh
      (by linarith) hΨ
    · simp [cL, scaleAffine, Measure.smul_apply, hc₁.2.1]
    · intro q hq
      have hq' : q ∈ Ioo (1 : ℝ) 3 := by norm_num at hq ⊢; exact hq
      rw [show cL = scaleAffine c₁ a k b from rfl, kappa_scaleAffine (hc₁.2.2 q hq) a k b,
        hyperPhi_one_recenter_at_index_one _ hq', EReal.coe_eq_coe_iff]
      change Real.sin (Real.pi * h) * kappaTheta 1 q + b * q - 2 * b =
        Real.sin (Real.pi * h) * kappaTheta 1 q + b * (q - 2)
      ring
  · simp [cL, scaleAffine, hc₁.1, zero_add]
    rfl

end GrowthFragmentationMartingales.P52
