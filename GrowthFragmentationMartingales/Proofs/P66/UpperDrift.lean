/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ShiftedLevyMeasure
public import GrowthFragmentationMartingales.Proofs.P66.ShiftBalance
public import GrowthFragmentationMartingales.Proofs.P66.DriftLimit

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The value of the cumulant at the argument one half below the upper
root fixes the drift normalization. -/
theorem cq_mul_kappaTheta_center {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    cq c θ * kappaTheta θ (θ + 1) = -(c / Real.cos ((1 + θ) * Real.pi) / θ) := by
  have ht : 0 < θ := by linarith [hq.2.2.2.1]
  have hΓ := Real.Gamma_pos_of_pos ht
  have hcos : Real.cos ((1 + θ) * Real.pi) ≠ 0 := by
    intro hz
    have hh := cq_pos hq
    unfold cq at hh
    simp [hz] at hh
  unfold kappaTheta cq
  rw [show θ + 1 - θ = 1 by ring, show 1 + 2 * θ - (θ + 1) = θ by ring,
    mul_one, Real.cos_pi, Real.Gamma_one, add_comm 1 θ, Real.Gamma_add_one ht.ne']
  field_simp [Real.pi_ne_zero, hΓ.ne']

private theorem upper_density_factor (c θ x : ℝ) :
    ratioJumpDensity .infinite c θ x = walkRatioDensity c θ x * x ^ (1 / 2 : ℝ) := by
  unfold ratioJumpDensity walkRatioDensity perimeterWeightExponent limitSplitFactor
  split_ifs <;> ring

theorem upper_drift_test {c θ x : ℝ} (hx : 0 < x) :
    ratioJumpDensity .infinite c θ x * truncatedLog x -
        2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1) =
      2 * (ratioJumpDensity .infinite c θ x * realPackageJump (-(1 / 2)) (Real.log x)) := by
  have hp : Real.exp (-(1 / 2) * Real.log x) = x ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  have hi : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have he : packageTruncation (Real.log x) = truncatedLog x := rfl
  rw [realPackageJump, hp, he, upper_density_factor]
  linear_combination -(2 * walkRatioDensity c θ x) * hi

/-- The upper kernel drift equals the actual accelerated driver drift in
the package cutoff. -/
theorem perimeterDrift_infinite_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) :
    perimeterDrift .infinite c θ = packageDrift (cq c θ) cp := by
  let w := θ + 3 / 2
  let t : ℝ := -(1 / 2)
  let a := cq c θ
  have ha := cq_pos hq
  have hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  have hw : w ∈ Ioo θ (2 * θ + 1) := by dsimp [w]; constructor <;> linarith [hθ.1]
  have hw₀ : 0 < w := by dsimp [w]; linarith [hθ.1]
  have hws : w + t = θ + 1 := by dsimp [w, t]; ring
  have hs : θ + 1 ∈ Ioo θ (2 * θ + 1) := by constructor <;> linarith [hθ.1]
  obtain ⟨_, hpl, hpd⟩ := shift_data_of_cumulant_window hL hw₀.le hw hp
  have hσ := (kappaThetaCell_data hθ hL).1
  obtain ⟨hroot, _⟩ := P52.roots_of_kappaTheta hθ.1 hL.2.2
  have hroot' : cL.kappa w = 0 := hroot.2.2.1
  have hfin : cL.kappa (w + t) ≠ ⊤ := by
    rw [hws, hL.2.2 _ hs]
    exact EReal.coe_ne_top _
  have ⟨_, hb⟩ := kappa_difference_eq_package hσ hw₀
    (by rw [hws]; linarith [hθ.1] : 0 ≤ w + t) (hroot'.trans_ne EReal.zero_ne_top) hfin hpl hpd
  have hMp := perimeterJumpMeasure_shift hq hL (by decide : PerimeterRule.infinite ≠ .largest)
  rw [perimeterWeightExponent, show 1 / 2 + θ + 1 = w by dsimp [w]; ring, ← hpl] at hMp
  have hfun : Measurable (realPackageJump t) := by
    unfold realPackageJump
    exact (by fun_prop : Measurable fun y => Real.exp (t * y) - 1).sub
      (measurable_packageTruncation.const_mul t)
  have heq : (∫ x in Ioi (0 : ℝ),
      ratioJumpDensity .infinite c θ x * truncatedLog x -
        2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1)) =
      2 * (a * ∫ y, realPackageJump t y ∂cp.levy) := by
    have hh : (∫ y, realPackageJump t y ∂perimeterJumpMeasure .infinite c θ) =
        a * ∫ y, realPackageJump t y ∂cp.levy := by
      rw [hMp, integral_smul_measure, ENNReal.toReal_ofReal ha.le]
      rfl
    rw [← hh, integral_perimeterJumpMeasure hq .infinite hfun, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => upper_drift_test hx
  unfold perimeterDrift
  rw [heq]
  rw [hws, hroot', hL.2.2 _ hs, EReal.toReal_zero, sub_zero, EReal.toReal_coe] at hb
  have hnorm := cq_mul_kappaTheta_center hq
  dsimp only [packageDrift, t] at hb ⊢
  change _ = a * _
  change a * kappaTheta θ (θ + 1) = _ at hnorm
  linear_combination -2 * a * hb + 2 * hnorm

end GrowthFragmentationMartingales.P66
