/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.BirthRank
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N5 N6 PlanarMapsGrowthFragmentations.Xi

/-- The power weight of a cell's birth size, with zero weight for a missing cell. -/
noncomputable def birthWeight (q z : ℝ) : ℝ≥0∞ := if 0 < z then ENNReal.ofReal (z ^ q) else 0

theorem measurable_birthWeight (q : ℝ) : Measurable (birthWeight q) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- The weight of choosing daughter `j` when revealing a fresh driver for the parent. -/
noncomputable def daughterBirthWeight (α q x : ℝ) (d : KilledDriver) (j : ℕ) : ℝ≥0∞ :=
  birthWeight q (negJumpSize (cellProcess α x d.1.1 d.2) j)

theorem measurable_daughterBirthWeight (α q : ℝ) :
    Measurable (fun p : ℝ × (KilledDriver × ℕ) => daughterBirthWeight α q p.1 p.2.1 p.2.2) := by
  have hm (j : ℕ) : Measurable (fun p : ℝ × KilledDriver => daughterBirthWeight α q p.1 p.2 j) := by
    exact (measurable_birthWeight q).comp
      (measurable_ranked_cellProcess measurable_fst measurable_snd.fst measurable_snd.snd α j).2
  have h : Measurable (fun p : (ℝ × KilledDriver) × ℕ => daughterBirthWeight α q p.1.1 p.1.2 p.2) :=
    measurable_from_prod_countable_left hm
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

private theorem tsum_daughterBirthWeight_eq_jumpPowerSum {α q x : ℝ} (hx : 0 < x)
    (hq : 0 ≤ q) (d : KilledDriver)
    (hfin : jumpPowerSum (cellProcess α x d.1.1 d.2) q ⊤ ≠ ⊤) :
    (∑' j, daughterBirthWeight α q x d j) = jumpPowerSum (cellProcess α x d.1.1 d.2) q ⊤ := by
  classical
  let X := cellProcess α x d.1.1 d.2
  calc
    _ = ∑' j : ℕ, if negJumpTime X j ≠ ⊤ then birthWeight q (negJumpSize X j) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : negJumpTime X j = ⊤
      · rw [ite_eq_right (not_not_intro hj)]
        have hnone : ¬ ∃ s, IsRankedNegJump X j s :=
          fun ⟨s, hs⟩ => ENNReal.coe_ne_top ((negJumpTime_of_rank hs).symm.trans hj)
        simp [daughterBirthWeight, X, negJumpSize, hnone, birthWeight]
      · simp [hj, daughterBirthWeight, X]
    _ = _ := by
      rw [N13.tsum_daughters_eq_driver d.1.2 hx hq hfin (fun _ z => birthWeight q z),
        jumpPowerSum_top_eq_driver d.1.2 hx, driverJumpPowerSum, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro s
      by_cases hs : (s.1 : ℝ≥0∞) < d.2
      · by_cases hj : signedJump d.1.1 s.1 < 0
        · have hz := N2Shift.one_sub_exp_pos hj
          rw [ite_eq_left ⟨hs, hj⟩, ite_eq_left ⟨hs, le_top⟩, birthWeight,
            ite_eq_left (mul_pos (mul_pos hx (Real.exp_pos _)) hz), negativeMarkPower, ite_eq_left hj,
            Real.mul_rpow (mul_nonneg hx.le (Real.exp_pos _).le) hz.le,
            Real.mul_rpow hx.le (Real.exp_pos _).le,
            ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (Real.exp_pos _).le _)),
            ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), mul_assoc, ← Real.exp_mul, mul_comm _ q]
        · simp [hs, hj, negativeMarkPower]
      · simp [hs]

/-- Under the ordinary driver law, the total ranked daughter weight has mean `x ^ q`. -/
theorem lintegral_tsum_daughterBirthWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {α q x : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (hx : 0 < x) :
    (∫⁻ w, ∑' j, daughterBirthWeight α q x (N4.driverPath hξ w, ζ w) j ∂μ) =
      ENNReal.ofReal (x ^ q) := by
  have hm : Measurable (fun w => driverJumpPowerSum q (ξ w) (ζ w) ⊤) :=
    (measurable_driverJumpPowerSum q ⊤).comp
      (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
  have hmean := lintegral_driverJumpPowerSum_top hξ hq hneg
  rw [← lintegral_cell_jumpPowerSum_top (α := α) hξ hq hneg hx]
  apply lintegral_congr_ae
  filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with w hw
  apply tsum_daughterBirthWeight_eq_jumpPowerSum hx hq.1
  change jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ≠ ⊤
  rw [jumpPowerSum_top_eq_driver (hξ.cadlag w) hx]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.ne

end GrowthFragmentationMartingales.N20
