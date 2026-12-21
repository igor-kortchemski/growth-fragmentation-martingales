/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SampledStop
public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth

public section

open Set Filter PlanarMapsGrowthFragmentations Corollary19Node
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- At a retained binary split, the parent's retirement and both
daughter activations use one time change. Each daughter may have
its own rescaled age path. -/
theorem j1Tendsto_stopped_parent_and_two_restarts
    {P : ℕ → ℝ≥0 → ℝ} {Q : ℝ≥0 → ℝ} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => clock n t) id atTop)
    (hp : ∀ T, TendstoUniformlyOn (fun n t => P n (clock n t)) Q atTop (Iic T))
    {f : Bool → ℕ → ℝ≥0 → ℝ} {g : Bool → ℝ≥0 → ℝ}
    (hf : ∀ i n, IsCadlag (f i n)) (hg : ∀ i, IsCadlag (g i))
    (hfg : ∀ i, J1Tendsto (f i) (g i))
    {d : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (hd : Tendsto d atTop (𝓝 s))
    (hmatch : ∀ᶠ n in atTop, clock n s = d n)
    (hsep : ∀ t, t ≠ s →
      drop (fromBirth s (g false)) t = 0 ∨ drop (fromBirth s (g true)) t = 0) :
    let Y (n : ℕ) (t : ℝ≥0) : Option Bool → ℝ
      | none => if t < d n then P n t else 0
      | some i => fromBirth (d n) (f i n) t
    let Z (t : ℝ≥0) : Option Bool → ℝ
      | none => if t < s then Q t else 0
      | some i => fromBirth s (g i) t
    J1Tendsto Y Z := by
  intro Y Z
  let F (i : Option Bool) (n : ℕ) (t : ℝ≥0) := Y n t i
  let G (i : Option Bool) (t : ℝ≥0) := Z t i
  have hF (i : Option Bool) (n : ℕ) : IsCadlag (F i n) := by
    cases i with
    | none =>
      simpa only [F, Y, ENNReal.coe_lt_coe] using isCadlag_eraseAt (hP n) (d n)
    | some i => exact isCadlag_fromBirth _ (hf i n)
  have hG (i : Option Bool) : IsCadlag (G i) := by
    cases i with
    | none =>
      simpa only [G, Z, ENNReal.coe_lt_coe] using isCadlag_eraseAt hQ s
    | some i => exact isCadlag_fromBirth _ (hg i)
  have hclock (i : Option Bool) :
      ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
        (∀ T, TendstoUniformlyOn (fun n t => F i n (c n t)) (G i) atTop (Iic T)) ∧
        ∀ᶠ n in atTop, c n s = d n := by
    cases i with
    | none =>
      refine ⟨clock, hc, fun T => ?_, hmatch⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hmatch, Metric.tendstoUniformlyOn_iff.mp (hp T) ε hε] with n hn hclose t ht
      change dist (if t < s then Q t else 0) (if clock n t < d n then P n (clock n t) else 0) < ε
      have ht' : clock n t < d n ↔ t < s := by rw [← hn, (clock n).lt_iff_lt]
      by_cases h : t < s
      · rw [ite_eq_left h, ite_eq_left (ht'.mpr h)]
        exact hclose t ht
      · rw [ite_eq_right h, ite_eq_right (fun k => h (ht'.mp k)), dist_self]
        exact hε
    | some i => exact j1Tendsto_fromBirth (hfg i) hs hd
  have hnosplit (i : Option Bool) {t : ℝ≥0} (ht : t < s) (hi : i ≠ none) : drop (G i) t = 0 := by
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp hi
    have hzero : G (some i) t = 0 := ite_eq_right ht.not_ge
    rw [drop, hzero, sub_zero]
    by_cases h : t = 0
    · rw [h, leftLim_eq_of_isBot isBot_zero, ← h]
      exact hzero
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h⟩
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_right ((mem_Iio.mp hu).trans ht).not_ge :
        G (some i) u = 0).symm
  have hparent (t : ℝ≥0) (ht : s < t) : drop (G none) t = 0 := by
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, ht⟩
    have hzero : G none t = 0 := ite_eq_right ht.not_gt
    rw [drop, hzero, sub_zero]
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with u hu
    exact (ite_eq_right (mem_Ioi.mp hu).not_gt : G none u = 0).symm
  apply j1Tendsto_pi_of_shared_activation hF hG
  · intro i
    obtain ⟨c, hc, hp, _⟩ := hclock i
    exact ⟨c, hc, hp⟩
  · intro i j t hij hi hj
    have he : t = s := by
      rcases lt_trichotomy t s with hlt | h | hgt
      · by_cases hi' : i = none
        · exact (hj (hnosplit j hlt (by simpa only [hi', ne_eq, ne_comm] using hij))).elim
        · exact (hi (hnosplit i hlt hi')).elim
      · exact h
      · cases i <;> cases j
        · exact (hij rfl).elim
        · exact (hi (hparent t hgt)).elim
        · exact (hj (hparent t hgt)).elim
        · rename_i i j
          cases i <;> cases j
          · exact (hij rfl).elim
          · exact ((hsep t hgt.ne').elim hi hj).elim
          · exact ((hsep t hgt.ne').elim hj hi).elim
          · exact (hij rfl).elim
    subst t
    obtain ⟨ci, _, hci, hmi⟩ := hclock i
    obtain ⟨cj, _, hcj, hmj⟩ := hclock j
    have hdi := tendsto_drop_of_clock (hF i) (hG i) hci hmi
    have hdj := tendsto_drop_of_clock (hF j) (hG j) hcj hmj
    let ε := min |drop (G i) s| |drop (G j) s| / 2
    have hε : 0 < min |drop (G i) s| |drop (G j) s| :=
      lt_min (abs_pos.mpr hi) (abs_pos.mpr hj)
    have hlt : ε < min |drop (G i) s| |drop (G j) s| := half_lt_self hε
    exact ⟨d, ε, half_pos hε, hd,
      (hdi.abs.eventually_const_lt (hlt.trans_le (min_le_left _ _))).and
        (hdj.abs.eventually_const_lt (hlt.trans_le (min_le_right _ _)))⟩

end GrowthFragmentationMartingales.T68R
