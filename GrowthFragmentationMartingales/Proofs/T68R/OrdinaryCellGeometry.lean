/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellPartition
public import GrowthFragmentationMartingales.Proofs.T68R.MovingDepthZero

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21 T68 K4InverseSampling

private theorem drop_mul_time {f : Path} (hf : IsCadlag f)
    {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    drop (fun r => f (c * r)) t = drop f (c * t) := by
  suffices Function.leftLim (fun r => f (c * r)) t = Function.leftLim f (c * t) by
    rw [drop, drop, this]
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_bot]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    apply leftLim_eq_of_tendsto
    apply (hf.tendsto_nhdsLT_leftLim (c * t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id).continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact strictMono_mul_left_of_pos hc hr

theorem watchRetainedSplit_mul_time {c : ℝ≥0} (hc : 0 < c) {f : Path}
    (hf : IsCadlag f) (t : ℝ≥0) {a b : ℝ} :
    WatchRetainedSplit a b (fun r => f (c * r)) t ↔ WatchRetainedSplit a b f (c * t) := by
  refine and_congr (by rw [drop_mul_time hf hc]) ⟨?_, ?_⟩
  · intro H r hr
    have hr' : r / c ≤ t := (div_le_iff₀ hc).mpr (by rwa [mul_comm])
    simpa only [mul_comm c, div_mul_cancel₀ _ hc.ne'] using H (r / c) hr'
  · intro H r hr
    exact H _ (mul_le_mul_of_nonneg_left hr hc.le)

/-- At each live peel time, the calibrated clock carries both the
drop and the retained split test to the physical-height process. -/
theorem calibratedHeight_watchSplit_iff
    {θ : ℝ} {d : KilledDriver} {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v) (b : ℝ)
    (hF : IsCadlag (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hG : IsCadlag (fun t => cellProcess (1 - θ) 1 d.1.1 d.2 (v * t))) :
    let F (t : ℝ≥0) := cellProcess (-θ) 1 d.1.1 d.2 (a * t)
    let G (t : ℝ≥0) := cellProcess (1 - θ) 1 d.1.1 d.2 (v * t)
    let ζ := lampertiTotal (-θ) d.1.1 d.2 / a
    let C := calibratedHeight θ d.1.1 a v
    ∀ t ∈ beforeAbsorption ζ, G (C t) = F t ∧ drop G (C t) = drop F t ∧
      (WatchRetainedSplit b b G (C t) ↔ WatchRetainedSplit b b F t) := by
  intro F G ζ C t ht
  obtain ⟨hc, hm, hzero⟩ := calibratedHeight_regular (θ := θ) (ζ := d.2) d.1.2 ha hv
  have he : inverseClockPath ζ C F = G :=
    inverseClockPath_calibratedHeight (θ := θ) (ζ := d.2) d.1.2 ha hv
  have hdrop := inverseClockPath_watchRetainedSplit_of_live hm hc hzero hF (he.symm ▸ hG) b t ht
  rw [he] at hdrop
  exact ⟨he ▸ inverseClockPath_apply (x := F) hm ht, hdrop.1,
    and_congr (by rw [hdrop.1]) (Iff.of_eq hdrop.2)⟩

/-- The selected raw split matches the first split in the peeled
path. Its age, sizes, and stopped path are those of the limit parent. -/
theorem ordinaryCellParent_first_peel_watchSplit
    {θ : ℝ} {d : KilledDriver} {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v)
    {b : ℝ} (hb : 0 < b) (e : ℕ → JumpCutIndex) {n : ℕ}
    (hcode : d ∈ ordinaryRawSplitEvent e 1 b n)
    (hF : IsCadlag (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hG : IsCadlag (fun t => cellProcess (1 - θ) 1 d.1.1 d.2 (v * t))) :
    let F (t : ℝ≥0) := cellProcess (-θ) 1 d.1.1 d.2 (a * t)
    let G (t : ℝ≥0) := cellProcess (1 - θ) 1 d.1.1 d.2 (v * t)
    let ζ := lampertiTotal (-θ) d.1.1 d.2 / a
    let C := calibratedHeight θ d.1.1 a v
    let H := jumpCutHistory (e n) d.1
    let s := N5.eventTime (-θ) 1 d.1.1 H.1 / a
    let P := ordinaryCellParent θ v e zero_lt_one b d
    0 < s ∧ s ∈ beforeAbsorption ζ ∧ WatchRetainedSplit b b F s ∧
      (∀ r < s, ¬ WatchRetainedSplit b b F r) ∧
      P.1 = true ∧ P.2.1 = C s ∧ 0 < P.2.1 ∧
      P.2.2.1 = (fun i => if i then drop F s else F s) ∧
      (∀ t, P.2.2.2 t = if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0) ∧
      (∀ t < P.2.1, b ≤ P.2.2.2 t) ∧ (∀ t ≥ P.2.1, P.2.2.2 t = 0) := by
  intro F G ζ C H s P
  let α := 1 - θ
  let τ := switchAge α 1 H
  have hτ : τ = N5.eventTime α 1 d.1.1 H.1 := switchAge_jumpCutHistory α 1 (e n) d.1
  have ht : (H.1 : ℝ≥0∞) < d.2 := by
    change ((jumpCut (e n) d.1.1).toNNReal : ℝ≥0∞) < d.2
    rw [ENNReal.coe_toNNReal (ne_top_of_lt hcode.1.2)]
    exact hcode.1.2
  obtain ⟨hs, hcτ⟩ := calibratedHeight_at_event (θ := θ) d.1.2 ha hv ht
  change s ∈ beforeAbsorption ζ at hs
  change v * C s = _ at hcτ
  rw [← hτ] at hcτ
  obtain ⟨hraw, hfirst⟩ := ordinaryRawSplitEvent_first_watch (α := α) zero_lt_one hb hcode
  change WatchRetainedSplit b b (motherPath α 1 d) τ at hraw
  have hτ0 : 0 < τ := by
    by_contra! h
    have H := hraw.1
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at H
    exact hb.not_gt H
  have hdate : C s = τ / v := by rw [← hcτ, mul_comm, mul_div_cancel_right₀ _ hv.ne']
  have hCpos : 0 < C s := hdate ▸ div_pos hτ0 hv
  obtain ⟨hc, hm, hz⟩ := calibratedHeight_regular (θ := θ) (ζ := d.2) d.1.2 ha hv
  have hs0 : 0 < s := pos_of_ne_zero (fun he => hCpos.ne' (he.symm ▸ hz))
  have hcal := calibratedHeight_watchSplit_iff ha hv b hF hG
  change ∀ t ∈ beforeAbsorption ζ, G (C t) = F t ∧ drop G (C t) = drop F t ∧
    (WatchRetainedSplit b b G (C t) ↔ WatchRetainedSplit b b F t) at hcal
  have hcraw : IsCadlag (motherPath α 1 d) := by
    simpa only [G, motherPath, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul] using
      isCadlag_mul_time hG v⁻¹
  have hGsplit : WatchRetainedSplit b b G (C s) := by
    exact (watchRetainedSplit_mul_time hv hcraw (C s)).mpr (hcτ.symm ▸ hraw)
  have hGfirst (t : ℝ≥0) (ht : t < C s) : ¬ WatchRetainedSplit b b G t := by
    intro h
    have ht' := mul_lt_mul_of_pos_left ht hv
    rw [hcτ] at ht'
    exact hfirst (v * t) ht' ((watchRetainedSplit_mul_time hv hcraw t).mp h)
  have hp : P = rawSplitParent α v zero_lt_one H := ordinaryCellParent_some θ v e zero_lt_one hcode
  have hp1 : P.1 = true := by rw [hp]; rfl
  have hp2 : P.2.1 = C s := by rw [hp, hdate]; rfl
  have hp3 : P.2.2.1 = (fun i => if i then drop F s else F s) := by
    rw [hp]
    funext i
    cases i
    · change switchMass 1 H = F s
      rw [← (hcal s hs).1]
      change switchMass 1 H = motherPath α 1 d (v * C s)
      rw [hcτ]
      exact (motherPath_switchAge zero_lt_one (e n) d hcode.1.2).symm
    · change switchBirthSize α zero_lt_one H = drop F s
      rw [← (hcal s hs).2.1]
      change _ = drop (fun r => motherPath α 1 d (v * r)) (C s)
      rw [drop_mul_time hcraw hv, hcτ]
      rw [switchBirthSize_jumpCutHistory zero_lt_one (e n) d hcode.1.2]
      change negJump (motherPath α 1 d) τ = drop (motherPath α 1 d) τ
      have hd := hraw.1
      rw [drop] at hd
      rw [negJump, ite_eq_left ⟨hb.trans (hraw.2 _ le_rfl), sub_pos.mp (hb.trans hd)⟩, drop]
  have hroot (t : ℝ≥0) : P.2.2.2 t =
      if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0 := by
    rw [hp, watchRetainedStop_eq_of_first_split hGsplit hGfirst]
    change (if v * t < τ then (switchPrefix α zero_lt_one H).1 (v * t) else 0) = _
    have ht : (v * t < τ) ↔ t < C s := by rw [← hcτ, mul_lt_mul_iff_right₀ hv]
    by_cases h : t < C s
    · rw [ite_eq_left (ht.mpr h), ite_eq_left (ENNReal.coe_lt_coe.mpr h)]
      have he := congrFun (switchPrefix_jumpCutHistory (α := α) zero_lt_one (e n) d hcode.1.2) (v * t)
      change _ = motherPath α 1 d (min (v * t) τ) at he
      rw [min_eq_left (ht.mpr h).le] at he
      exact he
    · rw [ite_eq_right (ht.not.mpr h), ite_eq_right (ENNReal.coe_lt_coe.not.mpr h)]
  refine ⟨hs0, hs, (hcal s hs).2.2.mp hGsplit, ?_, hp1, hp2, (hp2.symm ▸ hCpos), hp3, hroot, ?_, ?_⟩
  · intro r hr hr'
    have hrlive := (ENNReal.coe_lt_coe.mpr hr).trans hs
    exact hGfirst _ (hm hrlive hs hr) ((hcal r hrlive).2.2.mpr hr')
  · intro t ht
    rw [hp2] at ht
    rw [hroot, watchRetainedStop_eq_of_first_split hGsplit hGfirst, ite_eq_left (ENNReal.coe_lt_coe.mpr ht)]
    exact (hGsplit.2 t ht.le).le
  · intro t ht
    rw [hp2] at ht
    rw [hroot, watchRetainedStop_eq_of_first_split hGsplit hGfirst, ite_eq_right (ENNReal.coe_lt_coe.not.mpr ht.not_gt)]

end GrowthFragmentationMartingales.T68R
