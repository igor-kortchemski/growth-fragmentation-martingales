/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.Entrance.ObservationShift

/-!
# Pathwise self-similarity of cell systems

For `m > 0` put `c = m^α`. With the same drivers, the cell system started from `m x` is the one
started from `x` with sizes multiplied by `m` and times divided by `c`:
`𝒳^{(mx)}_u(r) = m 𝒳^{(x)}_u(c r)`, `c b^{(mx)}_u = b^{(x)}_u` (`cell_scale`,
`birthTime_scale`, `cellAt_scale`), and `c ϵ^{(mx)} = ϵ^{(x)}` (`extinctionTime_scale`).
In particular `{ϵ^{(1)} > t} = {ϵ^{(t^{1/α})} > 1}` (`extinction_gt_iff_scaled`), the
self-similarity step of Corollary 4.5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N17

theorem tendsto_mul_nhdsLT {c : ℝ≥0} (hc : 0 < c) (s : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => c * r) (𝓝[<] s) (𝓝[<] (c * s)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.mul continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_lt_mul_of_pos_left hr hc

theorem leftLim_scale (f : Path) {m : ℝ} (hm : 0 < m) {c : ℝ≥0} (hc : 0 < c) (s : ℝ≥0) :
    Function.leftLim (fun r => m * f (c * r)) s = m * Function.leftLim f (c * s) := by
  classical
  rcases eq_or_ne s 0 with rfl | hs
  · have h0 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      have hI : Set.Iio (0 : ℝ≥0) = ∅ :=
        Set.eq_empty_of_forall_notMem fun r hr =>
          (not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ r)) (Set.mem_Iio.mp hr)
      rw [hI, nhdsWithin_empty]
    rw [leftLim_eq_of_eq_bot _ h0, mul_zero, leftLim_eq_of_eq_bot _ h0]
  · have hs' : 0 < s := pos_of_ne_zero hs
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs'⟩
    have : (𝓝[<] (c * s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, mul_pos hc hs'⟩
    by_cases hL : ∃ L, Tendsto f (𝓝[<] (c * s)) (𝓝 L)
    · obtain ⟨L, hL⟩ := hL
      rw [leftLim_eq_of_tendsto hL]
      exact leftLim_eq_of_tendsto ((hL.comp (tendsto_mul_nhdsLT hc s)).const_mul m)
    · have hg : ¬ ∃ L, Tendsto (fun r => m * f (c * r)) (𝓝[<] s) (𝓝 L) := by
        rintro ⟨L, hL'⟩
        apply hL
        refine ⟨L / m, ?_⟩
        have hinv : Tendsto (fun r : ℝ≥0 => c⁻¹ * r) (𝓝[<] (c * s)) (𝓝[<] s) := by
          have h := tendsto_mul_nhdsLT (inv_pos.mpr hc) (c * s)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
        refine ((hL'.comp hinv).div_const m).congr' (Eventually.of_forall fun r => ?_)
        change m * f (c * (c⁻¹ * r)) / m = f r
        rw [mul_inv_cancel_left₀ hc.ne', mul_div_cancel_left₀ _ hm.ne']
      rw [leftLim_eq_of_not_tendsto _ hg, leftLim_eq_of_not_tendsto _ hL]

theorem negJump_scale (f : Path) {m : ℝ} (hm : 0 < m) {c : ℝ≥0} (hc : 0 < c) (s : ℝ≥0) :
    negJump (fun r => m * f (c * r)) s = m * negJump f (c * s) := by
  classical
  unfold negJump
  rw [leftLim_scale f hm hc s]
  by_cases h : 0 < f (c * s) ∧ f (c * s) < Function.leftLim f (c * s)
  · have h' : 0 < m * f (c * s) ∧ m * f (c * s) < m * Function.leftLim f (c * s) :=
      ⟨mul_pos hm h.1, mul_lt_mul_of_pos_left h.2 hm⟩
    rw [ite_eq_left h', ite_eq_left h]
    ring
  · have h' : ¬ (0 < m * f (c * s) ∧ m * f (c * s) < m * Function.leftLim f (c * s)) :=
      fun ⟨h1, h2⟩ => h ⟨(mul_pos_iff_of_pos_left hm).mp h1, lt_of_mul_lt_mul_left h2 hm.le⟩
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

theorem isRankedNegJump_scale (f : Path) {m : ℝ} (hm : 0 < m) {c : ℝ≥0} (hc : 0 < c)
    (j : ℕ) (s : ℝ≥0) :
    IsRankedNegJump (fun r => m * f (c * r)) j s ↔ IsRankedNegJump f j (c * s) := by
  have hmono : StrictMono (fun a : ℝ => m * a) := strictMono_mul_left_of_pos hm
  have hcmono : StrictMono (fun r : ℝ≥0 => c * r) := (OrderIso.mulLeft₀ c hc).strictMono
  have hS : {r | negJump (fun r => m * f (c * r)) s < negJump (fun r => m * f (c * r)) r ∨
      (negJump (fun r => m * f (c * r)) r = negJump (fun r => m * f (c * r)) s ∧ s < r)} =
      (fun r => c * r) ⁻¹' {r | negJump f (c * s) < negJump f r ∨
        (negJump f r = negJump f (c * s) ∧ c * s < r)} := by
    ext r
    simp only [mem_ofPred_eq, mem_preimage, negJump_scale f hm hc, hmono.lt_iff_lt,
      hmono.injective.eq_iff, hcmono.lt_iff_lt]
  have hsurj : {r | negJump f (c * s) < negJump f r ∨
      (negJump f r = negJump f (c * s) ∧ c * s < r)} ⊆ range (fun r => c * r) :=
    fun r _ => ⟨c⁻¹ * r, mul_inv_cancel_left₀ hc.ne' r⟩
  unfold IsRankedNegJump
  rw [hS, Set.encard_preimage_of_injective_subset_range hcmono.injective hsurj,
    negJump_scale f hm hc, mul_pos_iff_of_pos_left hm]

theorem negJumpTime_scale (f : Path) {m : ℝ} (hm : 0 < m) {c : ℝ≥0} (hc : 0 < c) (j : ℕ) :
    (c : ℝ≥0∞) * negJumpTime (fun r => m * f (c * r)) j = negJumpTime f j ∧
      negJumpSize (fun r => m * f (c * r)) j = m * negJumpSize f j := by
  by_cases h : ∃ s, IsRankedNegJump (fun r => m * f (c * r)) j s
  · obtain ⟨s, hs⟩ := h
    have hs' := (isRankedNegJump_scale f hm hc j s).mp hs
    rw [negJumpTime_of_rank hs, negJumpTime_of_rank hs', negJumpSize_of_rank hs,
      negJumpSize_of_rank hs', negJump_scale f hm hc]
    exact ⟨by rw [ENNReal.coe_mul], rfl⟩
  · have h' : ¬ ∃ t, IsRankedNegJump f j t := by
      rintro ⟨t, ht⟩
      apply h
      refine ⟨c⁻¹ * t, (isRankedNegJump_scale f hm hc j _).mpr ?_⟩
      rwa [mul_inv_cancel_left₀ hc.ne']
    have ht : negJumpTime (fun r => m * f (c * r)) j = ⊤ := by
      by_contra hne
      exact h (negJumpTime_ne_top_iff.mp hne)
    have ht' : negJumpTime f j = ⊤ := by
      by_contra hne
      exact h' (negJumpTime_ne_top_iff.mp hne)
    rw [ht, ht', negJumpSize_eq_zero_of_unranked h, negJumpSize_eq_zero_of_unranked h',
      mul_zero, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc.ne')]
    exact ⟨rfl, rfl⟩

section Scale

variable (α : ℝ) {m : ℝ} (hm : 0 < m)
include hm

theorem scale_pos : 0 < (m ^ α).toNNReal :=
  Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hm α)

theorem cellProcess_scale (z : ℝ) (y : Path) (l : ℝ≥0∞) (r : ℝ≥0) :
    cellProcess α (m * z) y l r = m * cellProcess α z y l ((m ^ α).toNNReal * r) := by
  by_cases hz : 0 < z
  · exact cellProcess_mul_initial hz hm y l r
  · have hmz : ¬ 0 < m * z := fun h => hz ((mul_pos_iff_of_pos_left hm).mp h)
    simp [cellProcess, hz, hmz]

theorem cell_scale (x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α (m * x) y l u = fun r => m * cell α x y l u ((m ^ α).toNNReal * r) := by
  induction u with
  | nil =>
    funext r
    exact cellProcess_scale α hm x (y []) (l []) r
  | cons j u ih =>
    funext r
    rw [cell, cell, ih, (negJumpTime_scale _ hm (scale_pos α hm) j).2]
    exact cellProcess_scale α hm _ _ _ r

theorem birthTime_scale (x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    ((m ^ α).toNNReal : ℝ≥0∞) * birthTime α (m * x) y l u = birthTime α x y l u := by
  induction u with
  | nil => simp [birthTime]
  | cons j u ih =>
    rw [birthTime, birthTime, mul_add, ih, cell_scale α hm,
      (negJumpTime_scale _ hm (scale_pos α hm) j).1]

theorem cellAt_scale (x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) (r : ℝ≥0) :
    cellAt α (m * x) y l u r = m * cellAt α x y l u ((m ^ α).toNNReal * r) := by
  classical
  set c := (m ^ α).toNNReal
  have hc : 0 < c := scale_pos α hm
  have hb := birthTime_scale α hm x y l u
  set b' := birthTime α (m * x) y l u
  rw [cellAt, cellAt, ← hb]
  have hiff : (c : ℝ≥0∞) * b' ≤ ((c * r : ℝ≥0) : ℝ≥0∞) ↔ b' ≤ (r : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top
  by_cases h : b' ≤ (r : ℝ≥0∞)
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), cell_scale α hm]
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, mul_tsub]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero]

theorem extinctionTime_scale (x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) :
    ((m ^ α).toNNReal : ℝ≥0∞) * extinctionTime α (m * x) y l = extinctionTime α x y l := by
  set c := (m ^ α).toNNReal
  have hc : 0 < c := scale_pos α hm
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hP (t : ℝ≥0) : (∀ u, ¬ 0 < cellAt α (m * x) y l u t) ↔
      (∀ u, ¬ 0 < cellAt α x y l u (c * t)) := by
    simp only [cellAt_scale α hm, mul_pos_iff_of_pos_left hm]
    rfl
  unfold extinctionTime
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
  conv_rhs => rw [← (OrderIso.mulLeft₀ c hc).toEquiv.iInf_comp]
  refine iInf_congr fun t => ?_
  have happ : (OrderIso.mulLeft₀ c hc).toEquiv t = c * t := rfl
  rw [happ, ENNReal.coe_mul]
  exact iInf_congr_Prop (hP t) (fun _ => rfl)

end Scale

/-- **Self-similarity of the extinction time**, pathwise: with the same drivers,
`ϵ^{(1)} > t` if and only if `ϵ^{(t^{1/α})} > 1`, for `t > 0` and `α ≠ 0`. -/
theorem extinction_gt_iff_scaled {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (y : Ulam → Path)
    (l : Ulam → ℝ≥0∞) :
    ENNReal.ofReal t < extinctionTime α 1 y l ↔ 1 < extinctionTime α (t ^ (1 / α)) y l := by
  have hm : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
  have he := extinctionTime_scale α hm 1 y l
  rw [mul_one] at he
  have hc : (t ^ (1 / α)) ^ α = t := by
    rw [← Real.rpow_mul ht.le, one_div, inv_mul_cancel₀ hα, Real.rpow_one]
  rw [hc] at he
  rw [← he]
  have h0 : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr ht).ne'
  have key : (t.toNNReal : ℝ≥0∞) * 1 < (t.toNNReal : ℝ≥0∞) * extinctionTime α (t ^ (1 / α)) y l ↔
      1 < extinctionTime α (t ^ (1 / α)) y l := ENNReal.mul_lt_mul_iff_right h0 ENNReal.coe_ne_top
  rw [mul_one] at key
  exact key

end GrowthFragmentationMartingales.N28
