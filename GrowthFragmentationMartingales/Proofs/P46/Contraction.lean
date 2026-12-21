/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N2Shift N5

/-- The finite Laplace exponent is convex, by Hölder applied at one unit of Lévy time. -/
private theorem psi_toReal_le_blend {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (h : IsDriver c ξ ζ μ)
    {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hU : c.Psi u ≠ ⊤) (hV : c.Psi v ≠ ⊤) (hW : c.Psi (a * u + b * v) ≠ ⊤) :
    (c.Psi (a * u + b * v)).toReal ≤ a * (c.Psi u).toReal + b * (c.Psi v).toReal := by
  let E (r : ℝ) (w : Ω) := ENNReal.ofReal (Real.exp (r * ξ w 1))
  have he (r : ℝ) : Measurable (E r) := ((h.measurable 1).const_mul r).exp.ennreal_ofReal
  have hineq := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (he u).aemeasurable (he v).aemeasurable ha hb hab
  have hblend (w : Ω) : E u w ^ a * E v w ^ b = E (a * u + b * v) w := by
    simp only [E, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hblend] at hineq
  have heq (r : ℝ) (hr : 0 ≤ r) (hr' : c.Psi r ≠ ⊤) :
      (∫⁻ w, E r w ∂μ) = ENNReal.ofReal (Real.exp ((c.Psi r).toReal + c.killing)) := by
    simpa only [NNReal.coe_one, one_mul] using lintegral_driver_exp h hr hr' 1
  rw [heq u hu hU, heq v hv hV,
    heq _ (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)) hW] at hineq
  simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hineq
  have hh := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hineq)
  nlinarith only [hh, congrArg (fun z : ℝ => z * (c.killing : ℝ)) hab]

/-- Negative jumps supply strict convexity at every interior blend of finite moments. -/
private theorem negativeMoment_toReal_lt_blend {c : Characteristics} {u v a b : ℝ}
    (huv : u < v) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hneg : c.levy (Iio 0) ≠ 0) (hU : negativeMoment c u ≠ ⊤) (hV : negativeMoment c v ≠ ⊤)
    (hW : negativeMoment c (a * u + b * v) ≠ ⊤) :
    (negativeMoment c (a * u + b * v)).toReal <
      a * (negativeMoment c u).toReal + b * (negativeMoment c v).toReal := by
  let F (r : ℝ) (y : ℝ) := ENNReal.ofReal ((1 - Real.exp y) ^ r)
  have hm (r : ℝ) : Measurable (F r) := by unfold F; fun_prop
  let G (y : ℝ) := ENNReal.ofReal a * F u y + ENNReal.ofReal b * F v y
  have hG : Measurable G := (measurable_const.fun_mul (hm u)).fun_add (measurable_const.fun_mul (hm v))
  have hGint : (∫⁻ y in Iio 0, G y ∂c.levy) =
      ENNReal.ofReal a * negativeMoment c u + ENNReal.ofReal b * negativeMoment c v := by
    rw [lintegral_add_left (measurable_const.fun_mul (hm u)), lintegral_const_mul _ (hm u), lintegral_const_mul _ (hm v)]
    rfl
  have hd : c.levy.restrict (Iio 0) ≠ 0 := by
    intro H
    exact hneg (by simpa using congrArg (fun m : Measure ℝ => m univ) H)
  have hlt : negativeMoment c (a * u + b * v) < ∫⁻ y in Iio 0, G y ∂c.levy := by
    apply lintegral_strict_mono hd hG.aemeasurable hW
    filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
    have hz := one_sub_exp_pos hy
    have hlog : Real.log (1 - Real.exp y) < 0 := Real.log_neg hz (by linarith [Real.exp_pos y])
    let l := Real.log (1 - Real.exp y)
    have he (s : ℝ) : (1 - Real.exp y) ^ s = Real.exp (s * l) := by
      rw [Real.rpow_def_of_pos hz, mul_comm]
    have hh := strictConvexOn_exp.2 (mem_univ (u * l)) (mem_univ (v * l))
      (ne_of_gt (mul_lt_mul_of_neg_right huv hlog)) ha hb hab
    simp only [smul_eq_mul] at hh
    rw [← show (a * u + b * v) * l = a * (u * l) + b * (v * l) by ring] at hh
    change F (a * u + b * v) y < G y
    unfold F G
    simp only [he]
    rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le, he, he,
      ← ENNReal.ofReal_add (mul_nonneg ha.le (Real.exp_pos _).le) (mul_nonneg hb.le (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos (mul_pos ha (Real.exp_pos _)) (mul_pos hb (Real.exp_pos _)))).mpr hh
  rw [hGint] at hlt
  have hfin : ENNReal.ofReal a * negativeMoment c u + ENNReal.ofReal b * negativeMoment c v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have he := (ENNReal.toReal_lt_toReal hW hfin).mpr hlt
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le] at he

/-- A power strictly between the two roots has a strictly subunit mean offspring weight. -/
theorem lintegral_reproduction_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (h : IsDriver c ξ ζ μ)
    {u v r : ℝ} (had : c.IsAdmissible v) (hm : c.IsLowerRoot u v)
    (hur : u < r) (hrv : r < v) :
    (∫⁻ w, driverJumpPowerSum r (ξ w) (ζ w) ⊤ ∂μ) < 1 := by
  have hru : c.IsRoot u := ⟨hm.1.le, hm.2.2.1⟩
  have hrv' : c.IsRoot v := ⟨had.2.1.le, had.2.2.2.1⟩
  obtain ⟨hU, hNU, hEu⟩ := root_negativeMoment hru
  obtain ⟨hV, hNV, hEv⟩ := root_negativeMoment hrv'
  have hrκ := hm.2.2.2.1 r ⟨hur.le, hrv.le⟩
  have hW := (psi_ne_top_iff c r).mpr (largeMoment_ne_top_of_kappa_ne_top hrκ)
  have hNW := negativeMoment_ne_top_of_kappa_ne_top hrκ
  let a := (v - r) / (v - u)
  let b := (r - u) / (v - u)
  have huv := hur.trans hrv
  have ha : 0 < a := div_pos (sub_pos.mpr hrv) (sub_pos.mpr huv)
  have hb : 0 < b := div_pos (sub_pos.mpr hur) (sub_pos.mpr huv)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [sub_ne_zero.mpr huv.ne']; ring
  have he : a * u + b * v = r := by dsimp [a, b]; field_simp [sub_ne_zero.mpr huv.ne']; ring
  have hp := psi_toReal_le_blend h hru.1 hrv'.1 ha.le hb.le hab hU hV (he.symm ▸ hW)
  have hn := negativeMoment_toReal_lt_blend huv ha hb hab had.1 hNU hNV (he.symm ▸ hNW)
  rw [he] at hp hn
  have hψ : (c.Psi r).toReal < -(negativeMoment c r).toReal := by
    rw [hEu, hEv, mul_neg, mul_neg, ← neg_add] at hp
    exact hp.trans_lt (neg_lt_neg hn)
  have hψ0 : (c.Psi r).toReal < 0 := hψ.trans_le (neg_nonpos.mpr ENNReal.toReal_nonneg)
  rw [lintegral_driverJumpPowerSum h (hm.1.trans hur).le hW]
  simp only [le_top, ite_true]
  rw [lintegral_lebNN_exp hψ0, ← ENNReal.ofReal_toReal hNW, ← ENNReal.ofReal_mul
    (div_nonneg_of_nonpos (by norm_num) hψ0.le), ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
  calc
    _ = -(negativeMoment c r).toReal / (c.Psi r).toReal := by ring
    _ < 1 := (div_lt_iff_of_neg hψ0).mpr (by simpa only [one_mul] using hψ)

end GrowthFragmentationMartingales.N20
