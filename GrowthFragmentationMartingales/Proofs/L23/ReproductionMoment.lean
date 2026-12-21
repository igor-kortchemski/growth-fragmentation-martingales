/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.DaughterMoment
public import GrowthFragmentationMartingales.Proofs.P22.TerminalMoment
public import GrowthFragmentationMartingales.Proofs.L34.Mellin
public import Mathlib.Analysis.Calculus.Deriv.Slope

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N19

open N5 N2Shift

private theorem jumpWeight_convex (y : Path) (l : ℝ≥0∞) (s : ℝ≥0)
    {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    jumpWeight (a * u + b * v) y l s ≤
      ENNReal.ofReal a * jumpWeight u y l s + ENNReal.ofReal b * jumpWeight v y l s := by
  by_cases hs : (s : ℝ≥0∞) < l
  · by_cases hj : signedJump y s < 0
    · let z := Real.exp (Function.leftLim y s) * (1 - Real.exp (signedJump y s))
      have hz : 0 < z := mul_pos (Real.exp_pos _) (one_sub_exp_pos hj)
      have he (q : ℝ) : jumpWeight q y l s = ENNReal.ofReal (z ^ q) := by
        simp only [jumpWeight, negativeMarkPower, hs, hj, ite_true, z]
        rw [Real.mul_rpow (Real.exp_pos _).le (one_sub_exp_pos hj).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, mul_comm q]
      simp_rw [he]
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [smul_eq_mul] using
          (convexOn_rpow_left hz).2 (mem_univ u) (mem_univ v) ha hb hab)
    · simp [jumpWeight, negativeMarkPower, hs, hj]
  · simp [jumpWeight, hs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private theorem lintegral_driverJumpPowerSum_convex (h : IsDriver c ξ ζ μ)
    {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∫⁻ w, driverJumpPowerSum (a * u + b * v) (ξ w) (ζ w) ⊤ ∂μ) ≤
      ENNReal.ofReal a * (∫⁻ w, driverJumpPowerSum u (ξ w) (ζ w) ⊤ ∂μ) +
      ENNReal.ofReal b * (∫⁻ w, driverJumpPowerSum v (ξ w) (ζ w) ⊤ ∂μ) := by
  have hm (q : ℝ) : Measurable (fun w => driverJumpPowerSum q (ξ w) (ζ w) ⊤) :=
    (measurable_driverJumpPowerSum q ⊤).comp
      (h.measurable_lifetime.prodMk (N4.measurable_driverPath h))
  have he (w : Ω) : driverJumpPowerSum (a * u + b * v) (ξ w) (ζ w) ⊤ ≤
      ENNReal.ofReal a * driverJumpPowerSum u (ξ w) (ζ w) ⊤ +
      ENNReal.ofReal b * driverJumpPowerSum v (ξ w) (ζ w) ⊤ := by
    simp_rw [← jumpWeight_tsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun s => jumpWeight_convex _ _ _ ha hb hab
  refine (lintegral_mono he).trans_eq ?_
  rw [lintegral_add_left ((hm u).const_mul _), lintegral_const_mul _ (hm u),
    lintegral_const_mul _ (hm v)]

private theorem eventually_kappaReal_neg {b : ℝ} (hb : c.IsUpperRoot b) :
    ∀ᶠ s in 𝓝[<] b, c.kappaReal s < 0 := by
  obtain ⟨_, _, hzero, d, hd, hderiv⟩ := hb
  have hh := hderiv.tendsto_slope.mono_left
    (nhdsWithin_mono _ (show Iio b ⊆ {b}ᶜ from fun _ hs => ne_of_lt hs))
  filter_upwards [hh.eventually (Ioi_mem_nhds hd), self_mem_nhdsWithin (s := Iio b)] with s hpos hs
  have hdiv : 0 < (c.kappaReal s - c.kappaReal b) / (s - b) := by
    simpa only [mem_Ioi, slope_def_field] using hpos
  have hneg : s - b < 0 := sub_neg.mpr hs
  have he : c.kappaReal b = 0 := by simp [Characteristics.kappaReal, hzero]
  rw [he, sub_zero, div_pos_iff] at hdiv
  exact hdiv.resolve_left (fun hn => hneg.not_gt hn.2) |>.1

/-- Strict subcriticality of the expected daughter power at every interior exponent. -/
theorem lintegral_driverJumpPowerSum_lt_one (h : IsDriver c ξ ζ μ)
    {m p q : ℝ} (had : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hl : m < q) (hu : q < p) :
    (∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) < 1 := by
  have hΨp : c.Psi p < 0 := by
    have hr : c.IsRoot p := ⟨had.2.1.le, had.2.2.2.1⟩
    rw [← EReal.coe_toReal (root_negativeMoment hr).1 (psi_ne_bot c p)]
    exact EReal.coe_lt_coe_iff.mpr (root_psi_toReal_neg hr had.1)
  let : (𝓝[<] p).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hsp' : ∀ᶠ s in 𝓝[<] p, s < p := self_mem_nhdsWithin
  have hqs' : ∀ᶠ s in 𝓝[<] p, q < s := nhdsWithin_le_nhds (Ioi_mem_nhds hu)
  obtain ⟨s, hks, hsp, hqs⟩ := ((eventually_kappaReal_neg had.2).and (hsp'.and hqs')).exists
  have hs0 : 0 < s := hm.1.trans (hl.trans hqs)
  have hΨs := N14.psi_neg_of_pos_lt h hs0 hsp hΨp
  have hκs : c.kappa s ≠ ⊤ := hm.2.2.2.1 s ⟨(hl.trans hqs).le, hsp.le⟩
  have hΨs' : (c.Psi s).toReal < 0 := by
    have he := EReal.coe_toReal (ne_of_lt (hΨs.trans EReal.zero_lt_top)) (psi_ne_bot c s)
    exact EReal.coe_lt_coe_iff.mp (he ▸ hΨs)
  have hMs : (∫⁻ w, driverJumpPowerSum s (ξ w) (ζ w) ⊤ ∂μ) < 1 := by
    have he := lintegral_cell_jumpPowerSum h hs0.le had.1 (x := 1) one_pos 0
    simp_rw [jumpPowerSum_top_eq_driver (h.cadlag _) one_pos, Real.one_rpow, ENNReal.ofReal_one,
      one_mul] at he
    rw [ite_eq_left ⟨hΨs, hκs⟩] at he
    rw [he, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (sub_lt_self _ (div_pos_of_neg_of_neg hks hΨs'))
  let b := (q - m) / (s - m)
  have hs_m : 0 < s - m := sub_pos.mpr (hl.trans hqs)
  have hb : 0 < b := div_pos (sub_pos.mpr hl) hs_m
  have hb' : b < 1 := (div_lt_one hs_m).mpr (sub_lt_sub_right hqs _)
  have hq : (1 - b) * m + b * s = q := by
    have he := div_mul_cancel₀ (q - m) hs_m.ne'
    change b * (s - m) = q - m at he
    linarith
  have hbound := lintegral_driverJumpPowerSum_convex h (u := m) (v := s) (sub_nonneg.mpr hb'.le)
    hb.le (sub_add_cancel 1 b)
  rw [hq, lintegral_driverJumpPowerSum_top h ⟨hm.1.le, hm.2.2.1⟩ had.1, mul_one] at hbound
  refine hbound.trans_lt ?_
  rw [← ENNReal.ofReal_toReal (hMs.trans ENNReal.one_lt_top).ne,
    ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add (sub_nonneg.mpr hb'.le) (by positivity),
    ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
  have hMs' : (∫⁻ w, driverJumpPowerSum s (ξ w) (ζ w) ⊤ ∂μ).toReal < 1 :=
    (ENNReal.toReal_lt_toReal (hMs.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hMs
  linarith [mul_lt_mul_of_pos_left hMs' hb]

end GrowthFragmentationMartingales.N19
