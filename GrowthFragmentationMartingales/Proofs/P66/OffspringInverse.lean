/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- The inverse leaf generating function given by the offspring recursion. -/
noncomputable def offspringInverse (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (x - ∑' k : ℕ, (μ (k + 1)).toReal * x ^ (k + 1)) / (μ 0).toReal

/-- The derivative of the inverse leaf generating function on the open unit interval. -/
noncomputable def offspringInverseDeriv (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (1 - ∑' k : ℕ, ((k : ℝ) + 1) * (μ (k + 1)).toReal * x ^ k) / (μ 0).toReal

private theorem offspring_summable (μ : PMF ℕ) :
    Summable fun k : ℕ => (μ (k + 1)).toReal :=
  (summable_nat_add_iff 1).2 (ENNReal.summable_toReal (μ.tsum_coe.trans_ne ENNReal.one_ne_top))

theorem offspring_first_moment {μ : PMF ℕ} (hμ : BGW.StableTrees.IsCritical μ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (μ (k + 1)).toReal) 1 := by
  have he : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * μ (k + 1)) = 1 := by
    have h := hμ
    unfold BGW.StableTrees.IsCritical at h
    rw [tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add] at h
    exact h
  have hf (k : ℕ) : (((k + 1 : ℕ) : ℝ≥0∞) * μ (k + 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (μ.apply_ne_top _)
  have ht := ENNReal.hasSum_toReal (he.trans_ne ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq hf, he, ENNReal.toReal_one] at ht
  convert ht using 1
  ext k
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_succ]

theorem continuousOn_offspringInverse (μ : PMF ℕ) :
    ContinuousOn (offspringInverse μ) (Icc 0 1) := by
  apply (continuousOn_id.sub ?_).div_const
  refine continuousOn_tsum (fun _ => by fun_prop) (offspring_summable μ) ?_
  intro k x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hx.1])]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2)

theorem hasDerivAt_offspringInverse {μ : PMF ℕ} (hμ : BGW.StableTrees.IsCritical μ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (offspringInverse μ) (offspringInverseDeriv μ x) x := by
  have hDeriv : HasDerivAt (fun y : ℝ => ∑' k : ℕ, (μ (k + 1)).toReal * y ^ (k + 1))
      (∑' k : ℕ, ((k : ℝ) + 1) * (μ (k + 1)).toReal * x ^ k) x := by
    refine hasDerivAt_tsum_of_isPreconnected (y₀ := x) (t := Ioo (0 : ℝ) 1)
      (g := fun (k : ℕ) (y : ℝ) => (μ (k + 1)).toReal * y ^ (k + 1))
      (g' := fun (k : ℕ) (y : ℝ) => ((k : ℝ) + 1) * (μ (k + 1)).toReal * y ^ k)
      (offspring_first_moment hμ).summable isOpen_Ioo (convex_Ioo 0 1).isPreconnected
      (fun k y _ => ?_) (fun k y hy => ?_) hx ?_ hx
    · convert (hasDerivAt_pow (k + 1) y).const_mul (μ (k + 1)).toReal using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hy.1])]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.1.le hy.2.le)
    · refine Summable.of_nonneg_of_le ?_ ?_ (offspring_summable μ)
      · intro k
        positivity [hx.1]
      · intro k
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1.le hx.2.le)
  exact ((hasDerivAt_id x).sub hDeriv).div_const (μ 0).toReal

theorem offspringInverse_zero (μ : PMF ℕ) : offspringInverse μ 0 = 0 := by
  simp [offspringInverse]

theorem offspringInverse_one {μ : PMF ℕ} (h0 : 0 < μ 0) : offspringInverse μ 1 = 1 := by
  have h := μ.tsum_coe
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  have hfin : (∑' k : ℕ, μ (k + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_left le_rfl)
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (μ.apply_ne_top _) hfin, ENNReal.toReal_one,
    ENNReal.tsum_toReal_eq (fun k => μ.apply_ne_top (k + 1))] at h'
  have hpos := ENNReal.toReal_pos h0.ne' (μ.apply_ne_top 0)
  rw [offspringInverse, div_eq_iff hpos.ne']
  simp only [one_pow, mul_one]
  linarith

theorem offspringInverseDeriv_pos {μ : PMF ℕ} (hμ : BGW.StableTrees.IsCritical μ)
    (h0 : 0 < μ 0) (hlarge : ∃ k : ℕ, 0 < k ∧ 0 < μ (k + 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < offspringInverseDeriv μ x := by
  unfold offspringInverseDeriv
  apply div_pos _ (ENNReal.toReal_pos h0.ne' (μ.apply_ne_top _))
  apply sub_pos.mpr
  let a (k : ℕ) := ((k : ℝ) + 1) * (μ (k + 1)).toReal
  have ha := offspring_first_moment hμ
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hle (k : ℕ) : a k * x ^ k ≤ a k :=
    mul_le_of_le_one_right (ha0 k) (pow_le_one₀ hx.1.le hx.2.le)
  have hsum : Summable (fun k : ℕ => a k * x ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (ha0 k) (pow_nonneg hx.1.le _)) hle ha.summable
  obtain ⟨k, hk, hmass⟩ := hlarge
  have hlt : a k * x ^ k < a k :=
    mul_lt_of_lt_one_right (mul_pos (by positivity) (ENNReal.toReal_pos hmass.ne' (μ.apply_ne_top _)))
      (pow_lt_one₀ hx.1.le hx.2 hk.ne')
  exact (hsum.tsum_lt_tsum hle hlt ha.summable).trans_eq ha.tsum_eq

theorem strictMonoOn_offspringInverse {μ : PMF ℕ} (hμ : BGW.StableTrees.IsCritical μ)
    (h0 : 0 < μ 0) (hlarge : ∃ k : ℕ, 0 < k ∧ 0 < μ (k + 1)) :
    StrictMonoOn (offspringInverse μ) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_offspringInverse μ)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_offspringInverse hμ hx).deriv]
  exact offspringInverseDeriv_pos hμ h0 hlarge hx

end GrowthFragmentationMartingales.P66
