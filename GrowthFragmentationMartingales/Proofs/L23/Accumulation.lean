/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.Monotone

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

theorem capped_add_rpow_le (x a K : ℝ≥0) {p : ℝ} (hp : 1 < p) :
    (min (x + a) K : ℝ≥0∞) ^ p ≤
      (min x K : ℝ≥0∞) ^ p + ENNReal.ofReal p * a * ((min x K : ℝ≥0∞) + a) ^ (p - 1) := by
  let y : ℝ := min x K
  let z : ℝ := y + a
  have hy : 0 ≤ y := (min x K).2
  have ha : 0 ≤ (a : ℝ) := a.2
  have hz : 0 ≤ z := add_nonneg hy ha
  have hcap : min ((x : ℝ) + a) K ≤ z := by
    rcases le_total x K with h | h
    · simpa only [z, y, min_eq_left (show (x : ℝ) ≤ K from h)] using
        (min_le_left ((x : ℝ) + a) (K : ℝ))
    · simpa only [z, y, min_eq_right (show (K : ℝ) ≤ x from h)] using
        (min_le_right ((x : ℝ) + a) (K : ℝ)).trans (le_add_of_nonneg_right ha)
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hpyz : z ^ p ≤ y ^ p + p * a * z ^ (p - 1) := by
    by_cases h : y = z
    · rw [← h]
      exact le_add_of_nonneg_right (by positivity)
    have hlt : y < z := lt_of_le_of_ne (le_add_of_nonneg_right ha) h
    have hs := (convexOn_rpow hp.le).slope_le_of_hasDerivAt hy hz hlt
      (Real.hasDerivAt_rpow_const (Or.inr hp.le))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
    have he : z - y = a := by dsimp [z]; ring
    rw [he] at hs
    linarith [show p * z ^ (p - 1) * a = p * a * z ^ (p - 1) by ring]
  have hc := (Real.rpow_le_rpow (by positivity : 0 ≤ min ((x : ℝ) + a) K) hcap hp0).trans hpyz
  have hpow (v : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) :
      ENNReal.ofReal ((v : ℝ) ^ r) = (v : ℝ≥0∞) ^ r := by
    calc
      _ = ENNReal.ofReal (v : ℝ) ^ r := (ENNReal.ofReal_rpow_of_nonneg v.2 hr).symm
      _ = _ := by rw [ENNReal.ofReal_coe_nnreal]
  have hr : ENNReal.ofReal (((min (x + a) K : ℝ≥0) : ℝ) ^ p) ≤
      ENNReal.ofReal (((min x K : ℝ≥0) : ℝ) ^ p + p * (a : ℝ) *
        (((min x K + a : ℝ≥0) : ℝ) ^ (p - 1))) :=
    ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_add, NNReal.coe_min, y, z] using hc)
  rw [hpow _ _ hp0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ p * (a : ℝ)), ENNReal.ofReal_mul hp0,
    hpow _ _ hp0, hpow _ _ (sub_nonneg.mpr hp.le), ENNReal.ofReal_coe_nnreal] at hr
  simpa only [ENNReal.coe_add, ENNReal.coe_min] using hr

/-- A capped power of an ordered sum is bounded by the sum of its jump contributions.
Each contribution uses only the strict prefix and the current summand. -/
theorem rpow_min_tsum_le_tsum_previous {ι : Type*} [LinearOrder ι]
    (a : ι → ℝ≥0) (K : ℝ≥0) {p : ℝ} (hp : 1 < p) :
    (min (∑' i, (a i : ℝ≥0∞)) K) ^ p ≤
      ∑' i, ENNReal.ofReal p * a i *
        (min (∑' j : {j // j < i}, (a j.1 : ℝ≥0∞)) K + a i) ^ (p - 1) := by
  classical
  let W (i : ι) := ENNReal.ofReal p * a i *
    (min (∑' j : {j // j < i}, (a j.1 : ℝ≥0∞)) K + a i) ^ (p - 1)
  have hfinite (s : Finset ι) :
      (min (∑ i ∈ s, (a i : ℝ≥0∞)) K) ^ p ≤ ∑ i ∈ s, W i := by
    induction s using Finset.induction_on_max with
    | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
    | insert i s hs ih =>
      have hi : i ∉ s := fun h => (lt_irrefl i) (hs i h)
      have hprefix : (∑ j ∈ s, (a j : ℝ≥0∞)) ≤ ∑' j : {j // j < i}, (a j.1 : ℝ≥0∞) := by
        change _ ≤ ∑' j : ({j | j < i} : Set ι), (a j.1 : ℝ≥0∞)
        rw [tsum_subtype ({j | j < i} : Set ι) (fun j => (a j : ℝ≥0∞))]
        calc
          _ = ∑ j ∈ s, ({j | j < i} : Set ι).indicator (fun j => (a j : ℝ≥0∞)) j := by
            exact Finset.sum_congr rfl fun j hj => (Set.indicator_of_mem (show j ∈ ({k | k < i} : Set ι) from hs j hj) (fun k => (a k : ℝ≥0∞))).symm
          _ ≤ _ := ENNReal.sum_le_tsum _
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (a i : ℝ≥0∞)]
      have hc := capped_add_rpow_le (∑ j ∈ s, a j) (a i) K hp
      simp only [ENNReal.ofNNReal_finsetSum] at hc
      refine hc.trans ?_
      rw [add_comm (W i)]
      apply add_le_add ih
      dsimp [W]
      gcongr
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.tsum_eq_iSup_sum (f := W)]
  let F (z : ℝ≥0∞) := (min z K) ^ p
  have hm : Monotone F := fun _ _ hab => ENNReal.rpow_le_rpow (min_le_min_right _ hab)
    (zero_le_one.trans hp.le)
  have hc : Continuous F := (ENNReal.continuous_rpow_const).comp (continuous_id.min continuous_const)
  change F (⨆ s : Finset ι, ∑ i ∈ s, (a i : ℝ≥0∞)) ≤ ⨆ s, ∑ i ∈ s, W i
  have hbot : F ⊥ = ⊥ := by simp [F, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  rw [Monotone.map_iSup_of_continuousAt hc.continuousAt hm hbot]
  exact iSup_mono hfinite

end GrowthFragmentationMartingales.N19
