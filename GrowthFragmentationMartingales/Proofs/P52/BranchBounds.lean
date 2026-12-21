/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.Branches
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

private theorem scale_betaProfile_bound {a b k m v : ℝ} (hb : 0 < b) (ha : k - m < a)
    (hm : 0 ≤ m) (hmk : m ≤ k) (hv : v ∈ Ioo (0 : ℝ) 1) :
    v ^ m * betaProfile b (a) k (1 - v) ≤
      Real.Gamma b * Real.Gamma (a - (k - m)) / Real.Gamma (b + (a - (k - m))) := by
  rw [← KappaTheta.integral_beta_rpow hb (sub_pos.mpr ha), betaProfile, ← integral_const_mul]
  let G (u : ℝ) := u ^ (b - 1) * (1 - u) ^ (a - (k - m) - 1)
  have hG : IntegrableOn G (Ioo 0 1) := integrableOn_beta_rpow hb (sub_pos.mpr ha)
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) 1,
      0 ≤ v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * (1 - (1 - v) * u) ^ (-k)) ∧
        v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * (1 - (1 - v) * u) ^ (-k)) ≤ G u := by
    intro u hu
    let z := 1 - (1 - v) * u
    have hz : v ≤ z := by dsimp [z]; nlinarith [mul_nonneg (sub_nonneg.mpr hv.2.le) (sub_nonneg.mpr hu.2.le)]
    have hz' : 1 - u ≤ z := by dsimp [z]; nlinarith [mul_nonneg hv.1.le hu.1.le]
    have hz₀ : 0 < z := hv.1.trans_le hz
    have hu₀ : 0 < 1 - u := sub_pos.mpr hu.2
    have hA : 0 ≤ u ^ (b - 1) * (1 - u) ^ (a - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hu₀.le _)
    change 0 ≤ v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * z ^ (-k)) ∧ _
    refine ⟨mul_nonneg (Real.rpow_nonneg hv.1.le _) (mul_nonneg hA (Real.rpow_nonneg hz₀.le _)), ?_⟩
    change v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * z ^ (-k)) ≤ G u
    rw [show v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * z ^ (-k)) =
      (u ^ (b - 1) * (1 - u) ^ (a - 1)) * (v ^ m * z ^ (-k)) by ring]
    have hbound : v ^ m * z ^ (-k) ≤ (1 - u) ^ (m - k) := by
      calc
        _ ≤ z ^ m * z ^ (-k) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hv.1.le hz hm) (Real.rpow_nonneg hz₀.le _)
        _ = z ^ (m - k) := by rw [← Real.rpow_add hz₀, sub_eq_add_neg]
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hu₀ hz' (sub_nonpos.mpr hmk)
    dsimp only [G]
    rw [show a - (k - m) - 1 = (a - 1) + (m - k) by ring, Real.rpow_add hu₀, ← mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound hA
  have hF : IntegrableOn (fun u : ℝ =>
      v ^ m * (u ^ (b - 1) * (1 - u) ^ (a - 1) * (1 - (1 - v) * u) ^ (-k))) (Ioo 0 1) :=
    hG.mono' (by fun_prop) <| by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      exact (Real.norm_of_nonneg (hpoint u hu).1).trans_le (hpoint u hu).2
  exact setIntegral_mono_on hF hG measurableSet_Ioo fun u hu => (hpoint u hu).2

/-- A common power estimate for all three shifted profiles at zero, together with their
exponential tail bounds. The index α can be any number strictly between max(1,g+d) and two. -/
theorem branchProfile_bounds {p a g d j α : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : 0 ≤ a + 1 - g - d)
    (hg : g ∈ Ioo (0 : ℝ) 1) (hj : 0 ≤ j)
    (hα₁ : 1 < α) (hα : g + d < α) :
    ∃ C > (0 : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, branchProfile p a g d j t ≤ C * t ^ (1 - α - j)) ∧
      (∀ t ∈ Ici (1 : ℝ), branchProfile p a g d j t ≤ C * Real.exp (-(p + j) * t)) := by
  let b := 1 - g
  let k := a + 1 - g - d
  let m := min k (α - (g + d))
  have hb : 0 < b := sub_pos.mpr hg.2
  have hm : 0 ≤ m := le_min hk (by linarith)
  have hmk : m ≤ k := min_le_left _ _
  have hma : k - m < a + j := by
    dsimp [m]
    rcases le_total k (α - (g + d)) with hl | hr
    · rw [min_eq_left hl, sub_self]
      exact add_pos_of_pos_of_nonneg ha hj
    · rw [min_eq_right hr]
      dsimp [k]
      linarith
  let B := Real.Gamma b * Real.Gamma (a + j - (k - m)) / Real.Gamma (b + (a + j - (k - m)))
  let e := 1 - α - j
  have hB : 0 < B := div_pos (mul_pos (Real.Gamma_pos_of_pos hb)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hma))) (Real.Gamma_pos_of_pos (add_pos hb (sub_pos.mpr hma)))
  have he : e < 0 := by dsimp [e]; linarith
  have hpoint (t : ℝ) (ht : 0 < t) :
      branchProfile p a g d j t ≤ B * Real.exp (-(p + j) * t) * (1 - Real.exp (-t)) ^ e := by
    let v := 1 - Real.exp (-t)
    have hv : v ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)), by linarith [Real.exp_pos (-t)]⟩
    have hx : Real.exp (-t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    have hβ : v ^ m * betaProfile b (a + j) k (Real.exp (-t)) ≤ B := by
      have hh := scale_betaProfile_bound hb hma hm hmk hv
      rwa [show 1 - v = Real.exp (-t) by simp [v]] at hh
    have hC : betaProfile (a + j) b (d + j) (Real.exp (-t)) ≤ B * v ^ e := by
      rw [betaProfile_fractional hx, show a + j + b - (d + j) = k by dsimp [b, k]; ring]
      change v ^ (b - (d + j)) * betaProfile b (a + j) k (Real.exp (-t)) ≤ B * v ^ e
      have hfactor : v ^ (b - (d + j)) =
          v ^ (b - (d + j) - m) * v ^ m := by rw [← Real.rpow_add hv.1, sub_add_cancel]
      rw [hfactor, mul_assoc]
      calc
        _ ≤ v ^ (b - (d + j) - m) * B := mul_le_mul_of_nonneg_left hβ (Real.rpow_nonneg hv.1.le _)
        _ ≤ _ := by
          rw [mul_comm _ B]
          apply mul_le_mul_of_nonneg_left _ hB.le
          apply Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le
          have hm' : m ≤ α - (g + d) := min_le_right _ _
          dsimp [e, b]
          linarith
    calc
      _ = Real.exp (-(p + j) * t) * betaProfile (a + j) b (d + j) (Real.exp (-t)) := by
        simp only [branchProfile, logProfile, mul_neg, neg_mul, b]
      _ ≤ Real.exp (-(p + j) * t) * (B * v ^ e) :=
        mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = _ := by ring
  let C₁ := B * (Real.exp (-1)) ^ e
  let C₂ := B * (1 - Real.exp (-1)) ^ e
  have hC₁ : 0 < C₁ := mul_pos hB (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hbase : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC₂ : 0 < C₂ := mul_pos hB (Real.rpow_pos_of_pos hbase _)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_, ?_⟩
  · intro t ht
    have hx : Real.exp (-1) * t ≤ 1 - Real.exp (-t) := by
      have hs := Real.add_one_le_exp t
      have he₁ := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -t by linarith [ht.2])
      have hh := mul_le_mul_of_nonneg_left (show t ≤ Real.exp t - 1 by linarith) (Real.exp_pos (-t)).le
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hh
      exact (mul_le_mul_of_nonneg_right he₁ ht.1.le).trans hh
    have hx₀ : 0 < Real.exp (-1) * t := mul_pos (Real.exp_pos _) ht.1
    have hpow := Real.rpow_le_rpow_of_nonpos hx₀ hx he.le
    rw [Real.mul_rpow (Real.exp_pos _).le ht.1.le] at hpow
    have hex : Real.exp (-(p + j) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
    calc
      _ ≤ B * Real.exp (-(p + j) * t) * (1 - Real.exp (-t)) ^ e := hpoint _ ht.1
      _ ≤ B * 1 * ((Real.exp (-1)) ^ e * t ^ e) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hex hB.le) hpow
          (Real.rpow_nonneg (hx₀.le.trans hx) _) (by positivity)
      _ = C₁ * t ^ e := by dsimp [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (Real.rpow_nonneg ht.1.le _)
  · intro t ht
    have ht' : 1 ≤ t := ht
    have hpow := Real.rpow_le_rpow_of_nonpos hbase
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith : -t ≤ -1)) 1) he.le
    calc
      _ ≤ B * Real.exp (-(p + j) * t) * (1 - Real.exp (-t)) ^ e :=
        hpoint _ (zero_lt_one.trans_le ht')
      _ ≤ B * Real.exp (-(p + j) * t) * (1 - Real.exp (-1)) ^ e :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₂ * Real.exp (-(p + j) * t) := by dsimp [C₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (Real.exp_pos _).le

end GrowthFragmentationMartingales.P52
