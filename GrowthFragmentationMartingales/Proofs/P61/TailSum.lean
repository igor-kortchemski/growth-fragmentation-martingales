/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.OffspringTail
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Asymptotics Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P61

private theorem sum_power_tail {a : ℝ} (ha : 0 < a) :
    (fun n : ℕ => ∑' j : ℕ, ((j + n : ℕ) : ℝ) ^ (-a - 1)) ~[atTop]
      fun n => (n : ℝ) ^ (-a) / a := by
  let f := fun x : ℝ => x ^ (-a - 1)
  have he : -a - 1 < -1 := by linarith
  have hf : Summable (fun k : ℕ => f k) := Real.summable_nat_rpow.mpr he
  have hanti (n : ℕ) (hn : 0 < n) : AntitoneOn f (Ici (n : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by exact_mod_cast hn) hx) hxy
      (by linarith)
  have hint (n : ℕ) (hn : 0 < n) :
      ∫ x in Ioi (n : ℝ), f x = (n : ℝ) ^ (-a) / a := by
    rw [integral_Ioi_rpow_of_lt he (by exact_mod_cast hn),
      show -a - 1 + 1 = -a by ring, div_neg, neg_div, neg_neg]
  have hlower (n : ℕ) (hn : 0 < n) :
      (n : ℝ) ^ (-a) / a ≤ ∑' j : ℕ, f (j + n : ℕ) :=
    (hint n hn) ▸ (hanti n hn).integral_le_tsum_comp_add n hf
      (fun x hx => Real.rpow_nonneg ((Nat.cast_nonneg n).trans hx.le) _)
  have hupper (n : ℕ) (hn : 0 < n) :
      (∑' j : ℕ, f (j + n : ℕ)) ≤ f n + (n : ℝ) ^ (-a) / a := by
    have hs : Summable (fun j : ℕ => f (j + 1 + n : ℕ)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff (1 + n)).mpr hf
    have hsplit : (∑' j : ℕ, f (j + n : ℕ)) = f (0 + n : ℕ) + ∑' j : ℕ, f (j + 1 + n : ℕ) :=
      tsum_eq_zero_add' hs
    rw [hsplit]
    simp only [zero_add]
    apply add_le_add_right
    rw [← hint n hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh := (hanti n hn).tsum_comp_add_le_integral n
      (integrableOn_Ioi_rpow_of_lt he hn') (fun x hx => Real.rpow_nonneg (hn'.le.trans (Set.mem_Ioi.mp hx).le) _)
    simpa only [add_right_comm] using hh
  have hhi : Tendsto (fun n : ℕ => 1 + a / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0)).const_add 1
  apply isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) ^ (-a) / a := by positivity
    exact (le_div_iff₀ hp).mpr (by simpa using hlower n hn)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) ^ (-a) / a := by positivity
    change (∑' j : ℕ, f (j + n : ℕ)) / ((n : ℝ) ^ (-a) / a) ≤ 1 + a / (n : ℝ)
    apply (div_le_iff₀ hp).mpr
    refine (hupper n hn).trans_eq ?_
    dsimp [f]
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_neg_one]
    field_simp
    ring

private theorem sum_tail_equivalent {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (he : f ~[atTop] g) (hp : ∀ᶠ n in atTop, 0 < g n) :
    (fun n : ℕ => ∑' j : ℕ, f (j + n)) ~[atTop] fun n => ∑' j : ℕ, g (j + n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  have htail (n : ℕ) (hn : N ≤ n) : 0 < ∑' j : ℕ, g (j + n) := by
    have hs := (summable_nat_add_iff n).mpr hg
    refine (hN n hn).trans_le ?_
    simpa using hs.le_tsum (0 : ℕ) fun j _ => (hN _ (by omega)).le
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((isLittleO_iff.mp he.isLittleO) (half_pos hε))
    filter_upwards [eventually_ge_atTop (max N M)] with n hn
    have hsF := (summable_nat_add_iff n).mpr hf
    have hsG := (summable_nat_add_iff n).mpr hg
    have he' (j : ℕ) : |f (j + n) - g (j + n)| ≤ ε / 2 * g (j + n) := by
      have hh := hM (j + n) (by omega)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (hN (j + n) (by omega))] using hh
    have hl (j : ℕ) : (1 - ε / 2) * g (j + n) ≤ f (j + n) := by
      linarith [(abs_le.mp (he' j)).1]
    have hu (j : ℕ) : f (j + n) ≤ (1 + ε / 2) * g (j + n) := by
      linarith [(abs_le.mp (he' j)).2]
    have hlow := (hsG.mul_left (1 - ε / 2)).tsum_le_tsum hl hsF
    have hhigh := hsF.tsum_le_tsum hu (hsG.mul_left (1 + ε / 2))
    rw [tsum_mul_left] at hlow hhigh
    have ht := htail n (by omega)
    rw [Real.dist_eq]
    change |(∑' j : ℕ, f (j + n)) / (∑' j : ℕ, g (j + n)) - 1| < ε
    apply (abs_lt).mpr
    constructor
    · linarith [(le_div_iff₀ ht).mpr hlow]
    · linarith [(div_le_iff₀ ht).mpr hhigh]
  · filter_upwards [eventually_ge_atTop N] with n hn using (htail n hn).ne'

/-- The cumulative offspring tail, with its constant obtained by summing the point masses. -/
theorem mobileOffspring_tail {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    (fun n : ℕ => ((mobileOffspring q γ hq).toMeasure (Ici n)).toReal) ~[atTop]
      fun n => (2 * c / √Real.pi / (θ + 1 / 2)) * (n : ℝ) ^ (-(θ + 1 / 2)) := by
  let μ := mobileOffspring q γ hq
  let a := θ + 1 / 2
  let C := 2 * c / √Real.pi
  have ha : 0 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have hC : 0 < C := by have := hq.2.1; dsimp [C]; positivity
  have hp : (fun k : ℕ => (μ k).toReal) ~[atTop] fun k => C * (k : ℝ) ^ (-a - 1) := by
    simpa only [a, C, neg_add'] using mobileOffspring_equivalent hq
  have hf : Summable (fun k : ℕ => (μ k).toReal) :=
    ENNReal.summable_toReal (μ.tsum_coe ▸ ENNReal.one_ne_top)
  have hg := (Real.summable_nat_rpow.mpr (show -a - 1 < -1 by linarith)).mul_left C
  have hsum := sum_tail_equivalent hf hg hp (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity)
  have hprob (n : ℕ) : (μ.toMeasure (Ici n)).toReal = ∑' j : ℕ, (μ (j + n)).toReal := by
    rw [μ.toMeasure_apply MeasurableSet.of_discrete]
    have hb (k : ℕ) : (Ici n).indicator μ k ≠ ⊤ := by
      by_cases hk : k ∈ Ici n
      · rw [indicator_of_mem hk]
        exact μ.apply_ne_top k
      · rw [indicator_of_notMem hk]
        exact ENNReal.zero_ne_top
    rw [ENNReal.tsum_toReal_eq hb]
    have hi : Function.Injective (fun j : ℕ => j + n) := fun _ _ h => Nat.add_right_cancel h
    rw [← hi.tsum_eq (f := fun k => ((Ici n).indicator μ k).toReal)]
    · apply tsum_congr
      intro j
      rw [indicator_of_mem (by simp)]
    · intro k hk
      have hnk : n ≤ k := by
        by_contra hn
        apply hk
        change ((Ici n).indicator μ k).toReal = 0
        have hm : k ∉ Ici n := hn
        rw [indicator_of_notMem hm, ENNReal.toReal_zero]
      exact ⟨k - n, Nat.sub_add_cancel hnk⟩
  change (fun n : ℕ => (μ.toMeasure (Ici n)).toReal) ~[atTop] fun n => C / a * (n : ℝ) ^ (-a)
  simp_rw [hprob]
  refine hsum.trans ((Filter.EventuallyEq.isEquivalent ?_).trans
    (((IsEquivalent.refl (u := fun _ : ℕ => C)).mul
      (sum_power_tail ha)).trans (Filter.EventuallyEq.isEquivalent ?_)))
  · filter_upwards with n
    rw [tsum_mul_left]
    rfl
  · filter_upwards with n
    dsimp [a, C]
    ring

end GrowthFragmentationMartingales.P61
