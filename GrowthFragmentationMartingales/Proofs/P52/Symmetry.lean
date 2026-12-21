/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperBeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open Set Filter Topology

namespace GrowthFragmentationMartingales.P52

/-- Symmetry of a power times a density profile fixes the power and the endpoint
constant when the profile tends to one at zero. -/
theorem exponent_and_constant_of_symmetric_profile {F : ℝ → ℝ} {a s L : ℝ}
    (hL : 0 < L)
    (hzero : Tendsto F (𝓝[>] 0) (𝓝 1))
    (hone : Tendsto (fun x => x ^ s * F (1 - x)) (𝓝[>] 0) (𝓝 L))
    (hsym : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ a * F x = (1 - x) ^ a * F (1 - x)) :
    a = -s ∧ L = 1 := by
  have hp : Tendsto (fun x : ℝ => (1 - x) ^ a) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
      continuousAt_const.sub continuousAt_id
    have hcomp : ContinuousAt (fun x : ℝ => (1 - x) ^ a) 0 :=
      (Real.continuousAt_rpow_const (1 - (0 : ℝ)) a (Or.inl (by norm_num))).comp
        (f := fun x : ℝ => 1 - x) hc
    have ht := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto _ _ (𝓝 ((1 - (0 : ℝ)) ^ a)) at ht
    simpa only [sub_zero, Real.one_rpow] using ht
  have hlim : Tendsto (fun x : ℝ => x ^ (a + s)) (𝓝[>] 0) (𝓝 L) := by
    have hh := (hp.mul hone).div hzero one_ne_zero
    simp only [one_mul, div_one] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (hzero.eventually (lt_mem_nhds zero_lt_one))] with x hx hf
    calc
      _ = x ^ s * ((1 - x) ^ a * F (1 - x)) / F x := by simp only [Pi.div_apply]; ring
      _ = x ^ s * (x ^ a * F x) / F x := by rw [← hsym x hx]
      _ = x ^ s * x ^ a := by rw [← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hf)]
      _ = x ^ (a + s) := by rw [← Real.rpow_add hx.1, add_comm]
  have hsum : a + s = 0 := by
    by_contra! hne
    rcases hne.lt_or_gt with hn | hp'
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero hn) L hlim
    · have hcont : Tendsto (fun x : ℝ => x ^ (a + s)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (a + s))) :=
        (Real.continuousAt_rpow_const 0 (a + s) (Or.inr hp'.le)).continuousWithinAt
      rw [Real.zero_rpow hp'.ne'] at hcont
      exact hL.ne' (tendsto_nhds_unique hlim hcont)
  refine ⟨eq_neg_of_add_eq_zero_left hsum, ?_⟩
  rw [hsum] at hlim
  simp only [Real.rpow_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The endpoint constraints for the negative-jump profile force the
hypergeometric parameter and the tilt in Proposition 5.2 (prop:hyper). -/
theorem hyper_parameters_of_symmetric_profile {βh γ γh w : ℝ} {F : ℝ → ℝ}
    (hβ : 0 < βh) (hγ : 0 < γ) (hh : 0 < γh)
    (hzero : Tendsto F (𝓝[>] 0) (𝓝 1))
    (hone : Tendsto (fun x => x ^ (1 + γ + γh) * F (1 - x)) (𝓝[>] 0)
      (𝓝 (Real.Gamma (βh + γh) * Real.Gamma (1 + γ + γh) /
        (Real.Gamma (1 + γh) * Real.Gamma (βh + γh + γ)))))
    (hsym : ∀ x ∈ Ioo (0 : ℝ) 1,
      x ^ (βh + γh - 1 - w) * F x = (1 - x) ^ (βh + γh - 1 - w) * F (1 - x)) :
    βh = 1 ∧ w = 1 + (γ + γh) + γh := by
  obtain ⟨hw, hconstant⟩ := exponent_and_constant_of_symmetric_profile
    (by positivity : 0 < Real.Gamma (βh + γh) * Real.Gamma (1 + γ + γh) /
      (Real.Gamma (1 + γh) * Real.Gamma (βh + γh + γ))) hzero hone hsym
  have hratio :
      Real.Gamma (βh + γh + γ) / Real.Gamma (βh + γh) =
        Real.Gamma (1 + γh + γ) / Real.Gamma (1 + γh) := by
    rw [show 1 + γh + γ = 1 + γ + γh by ring]
    have hn (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    field_simp [hn _ (by positivity : 0 < βh + γh), hn _ (by positivity : 0 < 1 + γh),
      hn _ (by positivity : 0 < βh + γh + γ)] at hconstant ⊢
    linear_combination -hconstant
  have he := (strictMonoOn_gamma_ratio hγ).injOn
    (show βh + γh ∈ Ioi 0 from add_pos hβ hh)
    (show 1 + γh ∈ Ioi 0 from add_pos zero_lt_one hh) hratio
  exact ⟨by linarith, by linarith⟩

end GrowthFragmentationMartingales.P52
