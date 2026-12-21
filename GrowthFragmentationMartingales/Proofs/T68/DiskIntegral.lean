/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LeafGenerating
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory Set BGW
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem lintegral_unit_pow (j : ℕ) :
    (∫⁻ x : ℝ in Icc 0 1, ENNReal.ofReal x ^ j) = ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hI : IntervalIntegrable (fun x : ℝ => x ^ j) volume 0 1 :=
    (continuous_id.pow j).intervalIntegrable _ _
  have hN : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x : ℝ => x ^ j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using pow_nonneg hx.1.le j
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc
    _ = ∫⁻ x : ℝ in Ioc 0 1, ENNReal.ofReal (x ^ j) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
        (ENNReal.ofReal_pow hx.1.le j).symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hN, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      have hcast : ENNReal.ofReal ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ENNReal.ofReal_natCast]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one,
        one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity), hcast]

theorem leafGF_measurable (μ : PMF ℕ) : Measurable (fun x : ℝ => leafGF μ (ENNReal.ofReal x)) := by
  unfold leafGF
  exact Measurable.tsum fun _ => measurable_const.mul (ENNReal.measurable_ofReal.pow_const _)

/-- The reciprocal leaf-count factor in the unpointed disk partition function
is the integral of a power of the one-tree generating function. -/
theorem integral_leafGF_pow {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (ℓ : ℕ) :
    let μ := P61.mobileOffspring q γ hq
    (∫⁻ x : ℝ in Icc 0 1, leafGF μ (ENNReal.ofReal x) ^ ℓ) =
      ∑' j : ℕ, P61.forestLeafMass μ ℓ j / ((j + 1 : ℕ) : ℝ≥0∞) := by
  intro μ
  have hh (x : ℝ) : (∑' j : ℕ, P61.forestLeafMass μ ℓ j * ENNReal.ofReal x ^ j) =
      leafGF μ (ENNReal.ofReal x) ^ ℓ := forestLeafMass_gf hq ℓ _
  simp_rw [← hh]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro j
    rw [lintegral_const_mul, lintegral_unit_pow, div_eq_mul_inv]
    exact ENNReal.measurable_ofReal.pow_const j
  · intro j
    exact (measurable_const.mul (ENNReal.measurable_ofReal.pow_const j)).aemeasurable

/-- The probability in the mobile offspring law, viewed as a real number. -/
noncomputable def offspringProb (μ : PMF ℕ) (k : ℕ) : ℝ := (μ k).toReal

/-- The inverse of the one-tree leaf generating function on the unit interval. -/
noncomputable def leafParameter (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (x - ∑' k : ℕ, offspringProb μ (k + 1) * x ^ (k + 1)) / offspringProb μ 0

theorem leafGF_le_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {t : ℝ≥0∞} (ht : t ≤ 1) : leafGF (P61.mobileOffspring q γ hq) t ≤ 1 := by
  rw [← pow_one (leafGF _ t), ← forestLeafMass_gf hq 1, ← P61.forestLeafMass_tsum hq 1]
  apply ENNReal.tsum_le_tsum
  intro j
  exact mul_le_of_le_one_right' (pow_le_one₀ bot_le ht)

theorem leafParameter_leafGF {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let μ := P61.mobileOffspring q γ hq
    leafParameter μ (leafGF μ (ENNReal.ofReal t)).toReal = t := by
  intro μ
  have H := leafGF_eq μ (ENNReal.ofReal t)
  have hL : leafGF μ (ENNReal.ofReal t) ≤ 1 :=
    leafGF_le_one hq (by simpa using ENNReal.ofReal_le_ofReal ht.2)
  have hfin : leafGF μ (ENNReal.ofReal t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hL
  have hadd : (∑' k : ℕ, μ (k + 1) * leafGF μ (ENNReal.ofReal t) ^ (k + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by calc
      _ ≤ μ 0 * ENNReal.ofReal t + _ := le_add_of_nonneg_left (show 0 ≤ μ 0 * ENNReal.ofReal t from bot_le)
      _ = _ := H.symm)
  have hf (k : ℕ) : μ (k + 1) * leafGF μ (ENNReal.ofReal t) ^ (k + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hadd (ENNReal.le_tsum (f := fun j : ℕ => μ (j + 1) * leafGF μ (ENNReal.ofReal t) ^ (j + 1)) k)
  have hμ0 : offspringProb μ 0 ≠ 0 :=
    (ENNReal.toReal_pos (P61.mobileOffspring_zero_pos hq).ne' (μ.apply_ne_top 0)).ne'
  apply (div_eq_iff hμ0).mpr
  have HH := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (μ.apply_ne_top 0) ENNReal.ofReal_ne_top) hadd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ENNReal.tsum_toReal_eq hf] at HH
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at HH
  unfold offspringProb
  linarith

theorem summable_offspringProb (μ : PMF ℕ) : Summable (offspringProb μ) :=
  ENNReal.summable_toReal μ.tsum_coe_ne_top

theorem tsum_offspringProb (μ : PMF ℕ) : ∑' k, offspringProb μ k = 1 := by
  unfold offspringProb
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

theorem mean_succ (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * offspringProb μ (k + 1)) 1 := by
  unfold BGW.StableTrees.IsCritical at hc
  have hh : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * μ (k + 1)) = 1 := by
    rw [tsum_eq_zero_add' ENNReal.summable] at hc
    simpa only [Nat.cast_zero, zero_mul, zero_add] using hc
  have hfin (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞) * μ (k + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (μ.apply_ne_top _)
  have he (k : ℕ) : (((k + 1 : ℕ) : ℝ≥0∞) * μ (k + 1)).toReal =
      ((k : ℝ) + 1) * offspringProb μ (k + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, offspringProb]
  simp_rw [← he]
  apply (ENNReal.summable_toReal (hh.trans_ne ENNReal.one_ne_top)).hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq hfin, hh, ENNReal.toReal_one]

theorem summable_positiveOffspringGF (μ : PMF ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun k : ℕ => offspringProb μ (k + 1) * x ^ (k + 1)) :=
  Summable.of_nonneg_of_le (fun _ => by exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 _))
    (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2))
    ((summable_nat_add_iff 1).2 (summable_offspringProb μ))

private theorem power_secant_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    y ^ k - x ^ k ≤ (k : ℝ) * (y - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have hxp := pow_le_one₀ hx (hxy.trans hy) (n := k)
    have hpow := pow_le_pow_left₀ hx hxy k
    nlinarith [mul_le_mul_of_nonneg_right ih (hx.trans hxy),
      mul_le_mul_of_nonneg_right hy (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hxy)),
      mul_le_mul_of_nonneg_right hxp (sub_nonneg.mpr hxy)]

private theorem power_secant_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    {k : ℕ} (hk : 0 < k) : y ^ (k + 1) - x ^ (k + 1) < ((k : ℝ) + 1) * (y - x) := by
  rw [pow_succ, pow_succ]
  have hxp := pow_lt_one₀ hx (hxy.trans_le hy) hk.ne'
  nlinarith [mul_le_mul_of_nonneg_right (power_secant_le hx hxy.le hy k) (hx.trans hxy.le),
    mul_le_mul_of_nonneg_right hy (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hxy.le)),
    mul_lt_mul_of_pos_right hxp (sub_pos.mpr hxy)]

theorem leafParameter_strictMono (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ)
    (h0 : 0 < offspringProb μ 0) {j : ℕ} (hj : 0 < j) (hjμ : 0 < offspringProb μ (j + 1)) :
    StrictMonoOn (leafParameter μ) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold leafParameter
  apply (div_lt_div_iff_of_pos_right h0).mpr
  have hh := (mean_succ μ hc).mul_right (y - x)
  have H := Summable.tsum_lt_tsum_of_nonneg (i := j)
    (f := fun k : ℕ => offspringProb μ (k + 1) * (y ^ (k + 1) - x ^ (k + 1)))
    (fun k => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hxy.le _)))
    (fun k => by
      have hk := mul_le_mul_of_nonneg_left (power_secant_le hx.1 hxy.le hy.2 (k + 1))
        (show 0 ≤ offspringProb μ (k + 1) from ENNReal.toReal_nonneg)
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm] using hk)
    (by
      have hj' := mul_lt_mul_of_pos_left (power_secant_lt hx.1 hxy hy.2 hj) hjμ
      simpa only [mul_assoc, mul_left_comm] using hj') hh.summable
  rw [hh.tsum_eq, one_mul] at H
  simp_rw [mul_sub] at H
  rw [Summable.tsum_sub (summable_positiveOffspringGF μ hy) (summable_positiveOffspringGF μ hx)] at H
  linarith

end GrowthFragmentationMartingales.T68
