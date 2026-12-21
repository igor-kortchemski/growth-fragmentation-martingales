/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GrowthFragmentationMartingales.N10

private theorem one_sub_exp_neg_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ y ∧
      1 - Real.exp (-y) ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)),
    by linarith [Real.add_one_le_exp (-y)], by linarith [Real.exp_pos (-y)]⟩

private theorem mul_rpow_neg_sub_one {x β : ℝ} (hx : 0 < x) :
    x * x ^ (-β - 1) = x ^ (-β) := by
  rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- The subordinator kernel is absolutely integrable for indices between zero and one. -/
theorem integrableOn_subordinatorKernel {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-β - 1)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hp : IntegrableOn (fun x : ℝ => x ^ (-β)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hp.const_mul s).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx₀ : 0 < x := hx.1
    have hb := one_sub_exp_neg_bounds (mul_nonneg hs hx₀.le)
    have hp₀ := Real.rpow_nonneg hx₀.le (-β - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp₀), ← mul_rpow_neg_sub_one hx₀,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.2.1 hp₀
  · refine (integrableOn_Ioi_rpow_of_lt (a := -β - 1) (by linarith) zero_lt_one).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hb := one_sub_exp_neg_bounds (mul_nonneg hs hx₀.le)
    have hp := Real.rpow_nonneg hx₀.le (-β - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp)]
    exact mul_le_of_le_one_left hp hb.2.2

private theorem tendsto_subordinator_boundary {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 ≤ s) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-β)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-β)) atTop (𝓝 0) := by
  have hb (x : ℝ) (hx : 0 < x) :=
    one_sub_exp_neg_bounds (mul_nonneg hs hx.le)
  have hn {F : Filter ℝ} (hF : ∀ᶠ x in F, 0 < x) :
      ∀ᶠ x in F, 0 ≤ (1 - Real.exp (-(s * x))) * x ^ (-β) :=
    hF.mono fun x hx => mul_nonneg (hb x hx).1 (Real.rpow_nonneg hx.le _)
  have hr : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have ht : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  constructor
  · have hlim : Tendsto (fun x : ℝ => s * x ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_rpow_const (q := 1 - β) (by linarith)).continuousAt
        (x := (0 : ℝ))
      simpa [Real.zero_rpow (by linarith : 1 - β ≠ 0)] using
        (h.continuousWithinAt.tendsto.const_mul s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (hn hr) ?_
    filter_upwards [hr] with x hx
    calc
      _ ≤ (s * x) * x ^ (-β) :=
        mul_le_mul_of_nonneg_right (hb x hx).2.1 (Real.rpow_nonneg hx.le _)
      _ = s * x ^ (1 - β) := by
        rw [mul_assoc, mul_comm x, ← Real.rpow_add_one hx.ne']
        congr 2
        ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop hβ) (hn ht) ?_
    exact ht.mono fun x hx => mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (hb x hx).2.2

/-- Laplace integral for the positive power-law Lévy density on the positive half-line. -/
theorem integral_subordinatorKernel {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) :
    (∫ x : ℝ in Ioi 0, (1 - Real.exp (-(s * x))) * x ^ (-β - 1)) =
      Real.Gamma (1 - β) / β * s ^ β := by
  have hu (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y : ℝ => 1 - Real.exp (-(s * y))) (s * Real.exp (-(s * x))) x := by
    convert (((hasDerivAt_id x).const_mul s).neg.exp).const_sub 1 using 1
    · rfl
    · change s * Real.exp (-(s * x)) = -(Real.exp (-(s * x)) * -(s * 1))
      ring
  have hv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y : ℝ => y ^ (-β) / (-β)) (x ^ (-β - 1)) x := by
    have hx₀ : 0 < x := hx
    convert (Real.hasDerivAt_rpow_const (x := x) (p := -β) (Or.inl hx₀.ne')).div_const (-β)
      using 1
    field_simp [hβ.ne']
  have hg : IntegrableOn (fun x : ℝ => x ^ (-β) * Real.exp (-(s * x))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -β) (p := 1) (b := s)
      (by linarith) one_pos hs
    simpa [Real.rpow_one, neg_mul] using h
  have heq (x : ℝ) : (s * Real.exp (-(s * x))) * (x ^ (-β) / (-β)) =
      (s / (-β)) * (x ^ (-β) * Real.exp (-(s * x))) := by ring
  have hb := tendsto_subordinator_boundary hβ hβ₁ hs.le
  have h₀ : Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * (x ^ (-β) / (-β)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_div_assoc] using hb.1.div_const (-β)
  have htop : Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * (x ^ (-β) / (-β)))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hb.2.div_const (-β)
  have hp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (integrableOn_subordinatorKernel hβ hβ₁ hs.le)
    (IntegrableOn.congr_fun (hg.const_mul (s / (-β))) (fun x _ => (heq x).symm) measurableSet_Ioi) h₀ htop
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - β) (by linarith) hs
  have hsub : 1 - β - 1 = -β := by ring
  rw [hsub] at hΓ
  simp only [zero_sub, sub_zero, heq, integral_const_mul, hΓ] at hp
  rw [hp, one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, show -(1 - β) = β - 1 by ring,
    Real.rpow_sub hs (y := β) (z := 1), Real.rpow_one]
  field_simp [hβ.ne', hs.ne', (Real.rpow_pos_of_pos hs β).ne']

end GrowthFragmentationMartingales.N10
