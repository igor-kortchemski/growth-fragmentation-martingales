/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.OffspringTail
public import GrowthFragmentationMartingales.Proofs.T68.Turn

public section

open Filter Asymptotics
open scoped Topology

namespace GrowthFragmentationMartingales.T68

private theorem index_tendsto_of_ratio {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) : Tendsto k atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hb : ∀ᶠ p : ℕ in atTop, 2 * b ≤ p := eventually_ge_atTop _
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ), hk.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with p hp hp0 hratio
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp0
  have hlarge : (2 : ℝ) * b ≤ p := by exact_mod_cast hp
  have hbound := (lt_div_iff₀ hpos).mp hratio
  exact_mod_cast (show (b : ℝ) ≤ k p by linarith)

/-- A positive weight equivalent to a power has endpoint ratio tending to one
when the final perimeter is asymptotic to the starting perimeter. -/
theorem tendsto_perimeter_weight_ratio {weight : ℕ → ℝ} {a C : ℝ} (hC : 0 < C)
    (hw : weight ~[atTop] fun n : ℕ => C * (n : ℝ) ^ a) {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => weight (k p) / weight p) atTop (𝓝 1) := by
  let g (n : ℕ) := C * (n : ℝ) ^ a
  have hp : ∀ᶠ p : ℕ in atTop, 0 < g p := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
    have H : (0 : ℝ) < p := by exact_mod_cast hp
    exact mul_pos hC (Real.rpow_pos_of_pos H _)
  have he := (isEquivalent_iff_tendsto_one (hp.mono fun _ h => h.ne')).mp hw
  have hindex := index_tendsto_of_ratio hk
  have hr : Tendsto (fun p : ℕ => g (k p) / g p) atTop (𝓝 1) := by
    have H : Tendsto (fun p : ℕ => ((k p : ℝ) / p) ^ a) atTop (𝓝 (1 ^ a)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp hk
    rw [Real.one_rpow] at H
    apply H.congr'
    filter_upwards [hp] with p hp'
    dsimp [g]
    rw [Real.div_rpow (by positivity) (by positivity), mul_div_mul_left _ _ hC.ne']
  have H := ((he.comp hindex).div he one_ne_zero).mul hr
  simp only [one_div, inv_one, mul_one] at H
  apply H.congr'
  filter_upwards [hp, hindex.eventually hp, he.eventually
    (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with p hp' hkp hw'
  have hn : weight p ≠ 0 := (div_pos_iff.mp hw').resolve_right (fun h => h.2.not_gt hp') |>.1.ne'
  change (weight (k p) / g (k p)) / (weight p / g p) * (g (k p) / g p) = weight (k p) / weight p
  field_simp [hp'.ne', hkp.ne', hn]

theorem tendsto_hDown_endpoint_ratio {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => hDown (k p) / hDown p) atTop (𝓝 1) :=
  tendsto_perimeter_weight_ratio (by positivity) P61.hDown_equivalent hk

theorem tendsto_hUp_endpoint_ratio {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => hUp (k p) / hUp p) atTop (𝓝 1) := by
  have H := hk.mul (tendsto_hDown_endpoint_ratio hk)
  rw [mul_one] at H
  apply H.congr
  intro p
  simp only [P61.hUp_eq_two_mul_hDown, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The uniform law controls the relative perimeter at every index bounded by
the maximal duration of a turn, including a path-dependent choice of index. -/
theorem tendsto_relative_perimeter_at_index {walk : ℕ → ℝ} {T : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ => walk n / n) atTop (𝓝 0)) (hT : ∀ p : ℕ, T p ≤ 2 * p) :
    Tendsto (fun p : ℕ => ((p : ℝ) + walk (T p)) / p) atTop (𝓝 1) := by
  have H : Tendsto (fun p : ℕ => walk (T p) / p) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      eventually_uniform_error hW (half_pos hε)] with p hp hwp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp', div_lt_iff₀ hp']
    have hbound := hwp (T p) (hT p)
    simp only [zero_mul, sub_zero] at hbound
    exact hbound.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hp')
  have H' := H.const_add 1
  simp only [add_zero] at H'
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [add_div, div_self hp']

end GrowthFragmentationMartingales.T68
