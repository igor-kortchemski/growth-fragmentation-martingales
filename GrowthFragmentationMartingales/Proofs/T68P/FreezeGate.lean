/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSibling
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeEndpoints

/-!
Give the exact inactive readout when the largest peeling mesh reaches the cutoff before any retained split.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling Corollary19Node
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R

theorem not_mem_retainedAddress_nonroot_of_first_mesh_freeze
    {m : BMap} [Finite m.Dart] {K N ℓ : ℕ} (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v)
    (hlast : layerAlgorithm.perimLargest m (N + 1) ≤ K)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    {n : ℕ} {a : List Bool} (ha : a ≠ []) (z : List m.Dart) :
    (z, some a) ∉ retainedAddresses layerAlgorithm m K n := by
  intro hz
  obtain ⟨i, _, hw⟩ := exists_watchRetainedSplit_of_retained_nonroot layerAlgorithm
    layerAlgorithm_exhaustive ha hz hℓ hv
  let s : ℝ≥0 := (i + 1 : ℕ) / v
  have hs : 0 < s := div_pos (by positivity) hv
  have hvs : v * s = (i + 1 : ℕ) := mul_div_cancel₀ _ hv.ne'
  have hprefix := (mesh_prefix_iff hv).mp hw.2
  rw [hvs, Nat.floor_natCast] at hprefix
  have hiN : i < N := by
    apply lt_of_not_ge
    intro hn
    have he := hprefix (N + 1) (Nat.succ_le_succ hn)
    exact (le_of_eq rfl : (K : ℝ) / ℓ ≤ (K : ℝ) / ℓ).not_gt
      (he.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hlast) (by positivity)))
  have he := hw.1
  change _ < drop (meshPath v (fun k => (layerAlgorithm.perimLargest m k : ℝ) / ℓ)) s at he
  rw [drop, leftLim_meshPath hv hs, meshPath, hvs, Nat.ceil_natCast,
    Nat.floor_natCast, Nat.add_sub_cancel, ← sub_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hℓ)] at he
  have hcast : (layerAlgorithm.perimLargest m i : ℝ) ≤
      (layerAlgorithm.perimLargest m (i + 1) : ℝ) + K + 1 := by exact_mod_cast hstep i hiN
  linarith

theorem not_cutoffSiblingStop_of_first_mesh_freeze
    {m : BMap} [Finite m.Dart] {K N ℓ : ℕ} (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v)
    (hlast : layerAlgorithm.perimLargest m (N + 1) ≤ K)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (n j : ℕ) : ¬ CutoffSiblingStop K [] m n j := by
  intro hC
  obtain ⟨_, _, _, t, _, J, _, _, hsplit⟩ := exists_fullSplit_of_cutoffSibling hC
  obtain ⟨hi, ha⟩ := retainedSlotAddress_spec (hsplit false).2
  let z := (retainedAddresses layerAlgorithm m K (t + 1))[J false]
  have hz : (z.1, some ([false] : List Bool)) ∈ retainedAddresses layerAlgorithm m K (t + 1) := by
    have hm : z ∈ retainedAddresses layerAlgorithm m K (t + 1) := List.getElem_mem hi
    rwa [show (z.1, some ([false] : List Bool)) = z from Prod.ext rfl ha.symm]
  exact not_mem_retainedAddress_nonroot_of_first_mesh_freeze hℓ hv hlast hstep (by simp) _ hz

theorem retainedLabelAt_nonroot_eq_zero_of_first_mesh_freeze
    {m : BMap} [Finite m.Dart] {K N ℓ : ℕ} (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v)
    (hlast : layerAlgorithm.perimLargest m (N + 1) ≤ K)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (r : ℕ) {a : List Bool} (ha : a ≠ []) : retainedLabelAt ℓ K r m a = 0 := by
  by_cases h : ∃ n, FirstSettled m r n
  · rw [retainedLabelAt, dite_eq_left h]
    have hn : ¬ ∃ i : Fin (retainedAddresses layerAlgorithm m K (Nat.find h)).length,
        (retainedAddresses layerAlgorithm m K (Nat.find h))[i.val].2 = some a := by
      rintro ⟨i, hi⟩
      let z := (retainedAddresses layerAlgorithm m K (Nat.find h))[i.val]
      have hz : (z.1, some a) ∈ retainedAddresses layerAlgorithm m K (Nat.find h) := by
        have hm : z ∈ retainedAddresses layerAlgorithm m K (Nat.find h) := List.getElem_mem i.isLt
        rwa [show (z.1, some a) = z from Prod.ext rfl hi.symm]
      exact not_mem_retainedAddress_nonroot_of_first_mesh_freeze hℓ hv hlast hstep ha _ hz
    exact dite_eq_right hn
  · rw [retainedLabelAt, dite_eq_right h]

theorem j1Tendsto_rootOnly_of_eventually_nonroot_zero
    {D : ℕ} {Z : ℕ → ℝ≥0 → List Bool → ℝ} {Y : Path}
    (h : J1Tendsto (fun n t => Z n t []) Y)
    (hz : ∀ᶠ n in atTop, ∀ t (a : cutoffAddresses D), a.val ≠ [] → Z n t a.val = 0) :
    J1Tendsto (fun n t (a : cutoffAddresses D) => Z n t a.val)
      (fun t a => if a.val = [] then Y t else 0) := by
  obtain ⟨clock, hclock, hconv⟩ := h
  refine ⟨clock, hclock, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hz, Metric.tendstoUniformlyOn_iff.mp (hconv T) ε hε] with n hn hnear t ht
  apply (dist_pi_lt_iff hε).2
  intro a
  by_cases ha : a.val = []
  · simpa only [ha, ite_true] using hnear t ht
  · simp only [ha, ite_false, hn _ a ha, dist_self, hε]

end GrowthFragmentationMartingales.T68P
