/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.TimeChange
public import GrowthFragmentationMartingales.Proofs.T33.PhysicalBirth

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)
open PlanarMapsGrowthFragmentations.LampertiPath (inverseClock)

namespace GrowthFragmentationMartingales.N13

open N5 N2Shift
open N4 (preJumpPath)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The root-normalized live mass tested in physical time is the expected weight of the
daughter births strictly after the test, with that test of the mother's history. -/
theorem lintegral_live_relativePower_eq_futureJumps (hξ : IsDriver c ξ ζ μ)
    {w α x : ℝ} (hroot : c.IsRoot w) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    (t : ℝ≥0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ y, F y ≤ 1) :
    (∫⁻ v, if 0 < cellProcess α x (ξ v) (ζ v) t then
      relativePower x w (cellProcess α x (ξ v) (ζ v) t) * F (cellProcess α x (ξ v) (ζ v) t)
      else 0 ∂μ) =
    ∫⁻ v, ∑' s : jumpTimes (ξ v),
      if (s.1 : ℝ≥0∞) < ζ v ∧ signedJump (ξ v) s.1 < 0 ∧ t < eventTime α x (ξ v) s.1 then
        ENNReal.ofReal ((Real.exp (Function.leftLim (ξ v) s.1) *
          (1 - Real.exp (signedJump (ξ v) s.1))) ^ w) * F (cellProcess α x (ξ v) (ζ v) t)
      else 0 ∂μ := by
  let K (f : Iic t → ℝ) := F (f ⟨t, le_rfl⟩)
  have hK : Measurable K := hF.comp (measurable_pi_apply _)
  have h := lintegral_clockJumpTail_mul_prefix hξ hroot hneg hx α t hK (fun f => hF1 _)
  change (∫⁻ v, F (cellProcess α x (ξ v) (ζ v) t) *
    clockJumpTail α x w t (ζ v) (N4.driverPath hξ v) ∂μ) =
    ∫⁻ v, F (cellProcess α x (ξ v) (ζ v) t) *
      clockLiveMass α x w t (ζ v) (N4.driverPath hξ v) ∂μ at h
  calc
    _ = ∫⁻ v, F (cellProcess α x (ξ v) (ζ v) t) *
        clockLiveMass α x w t (ζ v) (N4.driverPath hξ v) ∂μ := by
      apply lintegral_congr
      intro v
      let X := cellProcess α x (ξ v) (ζ v)
      let r := inverseClock (-α) (ξ v) (clockScale α x * t)
      let live : Prop := ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ v) (ζ v)
      change (if 0 < X t then relativePower x w (X t) * F (X t) else 0) = _
      by_cases hl : live
      · have he := cellProcess_eq_inverse (α := α) (ζ := ζ v) (hξ.cadlag v) hx t
        have hX : X t = x * Real.exp (ξ v r) := by
          exact he.trans (ite_eq_left hl)
        have hpos : 0 < X t := by rw [hX]; positivity
        have hdiv : X t / x = Real.exp (ξ v r) := by rw [hX]; field_simp [hx.ne']
        rw [ite_eq_left hpos, relativePower, hdiv, Real.rpow_def_of_pos (Real.exp_pos _),
          Real.log_exp, mul_comm (ξ v r) w, mul_comm _ (F (X t))]
        change F (X t) * ENNReal.ofReal (Real.exp (w * ξ v r)) =
          F (X t) * clockLiveMass α x w t (ζ v) (N4.driverPath hξ v)
        rw [show clockLiveMass α x w t (ζ v) (N4.driverPath hξ v) =
          (if live then ENNReal.ofReal (Real.exp (w * ξ v r)) else 0) from rfl, ite_eq_left hl]
      · have he := cellProcess_eq_inverse (α := α) (ζ := ζ v) (hξ.cadlag v) hx t
        have hX : X t = 0 := he.trans (ite_eq_right hl)
        change (if 0 < X t then relativePower x w (X t) * F (X t) else 0) =
          F (X t) * clockLiveMass α x w t (ζ v) (N4.driverPath hξ v)
        rw [show clockLiveMass α x w t (ζ v) (N4.driverPath hξ v) =
          (if live then ENNReal.ofReal (Real.exp (w * ξ v r)) else 0) from rfl, ite_eq_right hl]
        simp [hX]
    _ = ∫⁻ v, F (cellProcess α x (ξ v) (ζ v) t) *
        clockJumpTail α x w t (ζ v) (N4.driverPath hξ v) ∂μ := h.symm
    _ = _ := by
      apply lintegral_congr
      intro v
      let y := ξ v
      let l := ζ v
      let r := inverseClock (-α) y (clockScale α x * t)
      let Z := N4.driverPath hξ v
      let C (s : jumpTimes y) := ENNReal.ofReal
        ((Real.exp (Function.leftLim y s.1) * (1 - Real.exp (signedJump y s.1))) ^ w)
      let X := cellProcess α x y l
      change F (X t) * clockJumpTail α x w t l Z =
        ∑' s : jumpTimes y, if (s.1 : ℝ≥0∞) < l ∧ signedJump y s.1 < 0 ∧
          t < eventTime α x y s.1 then C s * F (X t) else 0
      rw [show clockJumpTail α x w t l Z =
        (if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l then
          driverJumpTail w y l r else 0) from rfl]
      by_cases hl : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l
      · have ht : eventTime α x y r = t := eventTime_inverseClock (hξ.cadlag v) hx hl
        rw [ite_eq_left hl, driverJumpTail, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro s
        have htest : t < eventTime α x y s.1 ↔ r < s.1 := by
          rw [← ht, (eventTime_strictMono (hξ.cadlag v) hx).lt_iff_lt]
        by_cases hs : (s.1 : ℝ≥0∞) < l
        · by_cases hr : r < s.1
          · by_cases hj : signedJump y s.1 < 0
            · have he : C s = ENNReal.ofReal (Real.exp (w * Function.leftLim y s.1)) *
                  ENNReal.ofReal ((1 - Real.exp (signedJump y s.1)) ^ w) := by
                dsimp only [C]
                rw [Real.mul_rpow (Real.exp_pos _).le (one_sub_exp_pos hj).le,
                  ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
                  Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
                  mul_comm (Function.leftLim y s.1) w]
              change F (X t) * (if (s.1 : ℝ≥0∞) < l ∧ r < s.1 then
                ENNReal.ofReal (Real.exp (w * Function.leftLim y s.1)) *
                  negativeMarkPower w (signedJump y s.1) else 0) = _
              simp [hs, hr, hj, he, htest, negativeMarkPower, mul_comm (F (X t))]
            · change F (X t) * (if (s.1 : ℝ≥0∞) < l ∧ r < s.1 then
                ENNReal.ofReal (Real.exp (w * Function.leftLim y s.1)) *
                  negativeMarkPower w (signedJump y s.1) else 0) = _
              simp [hj, negativeMarkPower]
          · change F (X t) * (if (s.1 : ℝ≥0∞) < l ∧ r < s.1 then
              ENNReal.ofReal (Real.exp (w * Function.leftLim y s.1)) *
                negativeMarkPower w (signedJump y s.1) else 0) = _
            simp [hr, htest]
        · change F (X t) * (if (s.1 : ℝ≥0∞) < l ∧ r < s.1 then
            ENNReal.ofReal (Real.exp (w * Function.leftLim y s.1)) *
              negativeMarkPower w (signedJump y s.1) else 0) = _
          simp [hs]
      · rw [ite_eq_right hl, mul_zero]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro s
        by_cases hs : (s.1 : ℝ≥0∞) < l
        · have hs' : ((clockScale α x * eventTime α x y s.1 : ℝ≥0) : ℝ≥0∞) <
              ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) :=
            ((clockScale_eventTime (hξ.cadlag v) hx s.1).trans_lt
              ((clock_lt_lampertiTotal_iff (hξ.cadlag v) s.1).mpr hs)).trans_le (le_of_not_gt hl)
          have hst : eventTime α x y s.1 < t :=
            lt_of_mul_lt_mul_left (ENNReal.coe_lt_coe.mp hs') zero_le
          simp [not_lt_of_ge hst.le]
        · simp [hs]

end GrowthFragmentationMartingales.N13
