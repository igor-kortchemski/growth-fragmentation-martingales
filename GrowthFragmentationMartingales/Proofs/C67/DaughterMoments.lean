/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.ReproductionMoment
public import GrowthFragmentationMartingales.Proofs.L23.Generations

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

open N5 (driverJumpPowerSum)

private theorem sizeWeight_rpow {z q p : ℝ} (hp : 0 < p) :
    N19.sizeWeight q z ^ p = N19.sizeWeight (q * p) z := by
  by_cases hz : 0 < z
  · simp only [N19.sizeWeight, hz, ite_true]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz.le _) hp.le,
      ← Real.rpow_mul hz.le]
  · simp [N19.sizeWeight, hz, ENNReal.zero_rpow_of_pos hp]

/-- At the lower Cramér root, the daughter weights have mean one and
strictly contract at every power between one and the ratio of the two
Cramér roots. -/
theorem daughterWeight_smoothing_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {ωm ωp : ℝ} (ha : c.IsAdmissible ωp)
    (hm : c.IsLowerRoot ωm ωp) (α : ℝ) {p : ℝ} (hp : 1 < p) (hp' : p < ωp / ωm) :
    let W (w : Ω) (j : ℕ) := N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm w [j]
    (∀ j, Measurable fun w => W w j) ∧
      (∫⁻ w, ∑' j, W w j ∂μ) = 1 ∧
      (∫⁻ w, ∑' j, W w j ^ p ∂μ) < 1 := by
  intro W
  have hr : c.IsRoot ωm := ⟨hm.1.le, hm.2.2.1⟩
  have hsum (q : ℝ) : ∀ᵐ w ∂μ,
      (∑' j, N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j]) =
        driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ := by
    filter_upwards [N6.ae_cell_jumpPowerSum_ne_top h hr ha.1 α 1] with w hw
    have hfin : jumpPowerSum (cellProcess α 1 (ξ w []) (ζ w [])) ωm ⊤ ≠ ⊤ := hw []
    have he := N19.sum_ranked_weights ((h.isDriver []).cadlag w) hm.1.le hfin (q := q)
    change (∑' j, N19.sizeWeight q (negJumpSize (cellProcess α 1 (ξ w []) (ζ w [])) j)) = _
    have hunit : N19.sizeWeight q 1 = 1 := by simp [N19.sizeWeight]
    rwa [hunit, one_mul] at he
  refine ⟨fun j => N19.measurable_birthWeight h α 1 ωm [j], ?_, ?_⟩
  · exact (lintegral_congr_ae (hsum ωm)).trans
      (N5.lintegral_driverJumpPowerSum_top (h.isDriver []) hr ha.1)
  · have hq₁ : ωm < ωm * p := by simpa using mul_lt_mul_of_pos_left hp hm.1
    have hq₂ : ωm * p < ωp := by
      rw [mul_comm]
      exact (lt_div_iff₀ hm.1).mp hp'
    have h := N19.lintegral_driverJumpPowerSum_lt_one (h.isDriver []) ha hm hq₁ hq₂
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h
    filter_upwards [hsum (ωm * p)] with w hw
    rw [← hw]
    apply tsum_congr
    intro j
    exact sizeWeight_rpow (lt_trans zero_lt_one hp)

end GrowthFragmentationMartingales.C67
