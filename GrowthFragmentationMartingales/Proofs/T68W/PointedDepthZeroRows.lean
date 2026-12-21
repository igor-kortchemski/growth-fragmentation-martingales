/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellTerminal
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffLimits
public import GrowthFragmentationMartingales.Proofs.T68W.PointedInactiveRows
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellGeometry

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R N5 N6 N21

/-- The first tagged cutoff event occurs while the watched perimeter
is positive. It is either a retained split or a first cutoff hit. -/
theorem exists_first_live_tagged_cutoff_event
    {g : Path} (hg : IsCadlag g) {ζ : ℝ≥0∞}
    (hsmall : SmallBeforeAbsorption ζ g) (hpos : ∀ s ∈ beforeAbsorption ζ, 0 < g s)
    {b : ℝ} (hb : 0 < b) (hstart : b < g 0) :
    ∃ t ∈ beforeAbsorption ζ, 0 < t ∧ 0 < g t ∧ watchRetainedStop b b g = (t : ℝ≥0∞) ∧
      (∀ s < t, b < g s ∧ drop g s ≤ b) ∧
      (WatchRetainedSplit b b g t ∨ (watchFreezeTime b g = (t : ℝ≥0∞) ∧ g t ≤ b)) := by
  obtain ⟨T,hT,_,htail⟩ := hsmall b hb
  have hB : watchFreezeTime b g ≤ (T : ℝ≥0∞) :=
    watchFreezeTime_le_of_le ((le_abs_self _).trans (htail T le_rfl).le)
  have he (t : ℝ≥0) (ht : t ∈ beforeAbsorption ζ)
      (hs : watchRetainedStop b b g = (t : ℝ≥0∞))
      (hc : WatchRetainedSplit b b g t ∨ (watchFreezeTime b g = (t : ℝ≥0∞) ∧ g t ≤ b)) :
      0 < t ∧ 0 < g t ∧ watchRetainedStop b b g = (t : ℝ≥0∞) ∧
        (∀ s < t, b < g s ∧ drop g s ≤ b) ∧
        (WatchRetainedSplit b b g t ∨ (watchFreezeTime b g = (t : ℝ≥0∞) ∧ g t ≤ b)) := by
    refine ⟨?_,hpos t ht,hs,?_ ,hc⟩
    · by_contra! h
      obtain rfl : t = 0 := le_antisymm h bot_le
      rcases hc with h | h
      · have hd := h.1
        rw [drop,leftLim_eq_of_isBot isBot_zero,sub_self] at hd
        exact hb.not_gt hd
      · exact hstart.not_ge h.2
    · intro s hst
      have hh := (lt_watchRetainedStop_iff hg hb s).1 (hs.symm ▸ ENNReal.coe_lt_coe.mpr hst)
      exact ⟨hh.1 s le_rfl, le_of_not_gt fun h => hh.2 s le_rfl ⟨h,hh.1⟩⟩
  let B := (watchFreezeTime b g).toNNReal
  have hB' : watchFreezeTime b g = (B : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hB)).symm
  have hBlive : B ∈ beforeAbsorption ζ := by
    change (B : ℝ≥0∞) < ζ
    rw [← hB']; exact hB.trans_lt hT
  by_cases h : ∃ t ≤ B, WatchRetainedSplit b b g t
  · obtain ⟨t,ht,hs⟩ := h
    obtain ⟨s,hS,hfirst⟩ := exists_first_watchRetainedSplit hg hb hs
    have hst : s ≤ t := le_of_not_gt (fun h => hfirst t h hs)
    have hsl : s ∈ beforeAbsorption ζ := (ENNReal.coe_le_coe.mpr (hst.trans ht)).trans_lt hBlive
    exact ⟨s,hsl,he s hsl (watchRetainedStop_eq_of_first_split hS hfirst) (.inl hS)⟩
  · have hstop : watchRetainedStop b b g = (B : ℝ≥0∞) := by
      rw [← hB']
      apply min_eq_left
      refine le_iInf fun s => le_iInf fun hs => ?_
      rw [hB',ENNReal.coe_le_coe]
      exact le_of_not_ge (fun hsb => h ⟨s,hsb,hs⟩)
    exact ⟨B,hBlive, he B hBlive hstop (.inr ⟨hB',watchFreezeTime_attained hg.isRightContinuous hB'⟩)⟩

private theorem inverseClockPath_mul_clock_eq {ζ : ℝ≥0∞}
    {C : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn C (beforeAbsorption ζ))
    {v : ℝ≥0} (hv : 0 < v) {g G : Path}
    (he : inverseClockPath ζ C g = fun s => G (v*s)) :
    inverseClockPath ζ (fun t => v*C t) g = G := by
  funext s
  let r := s/v
  have hr : v*r = s := mul_div_cancel₀ _ hv.ne'
  by_cases h : ∃ t ∈ beforeAbsorption ζ, C t = r
  · obtain ⟨t,ht,ht'⟩ := h
    have h1 := inverseClockPath_apply (x := g)
      (fun a ha b hb h => mul_lt_mul_of_pos_left (hm ha hb h) hv) ht
    have h2 := inverseClockPath_apply (x := g) hm ht
    rw [ht',hr] at h1
    rw [he,ht'] at h2
    change G (v*r) = g t at h2
    rw [hr] at h2
    exact h1.trans h2.symm
  · have hh : ¬ ∃ t ∈ beforeAbsorption ζ, v*C t = s := by
      rintro ⟨t,ht,hval⟩
      exact h ⟨t,ht,mul_left_cancel₀ hv.ne' (hval.trans hr.symm)⟩
    have h2 : inverseClockPath ζ C g r = 0 := by rw [inverseClockPath,dite_eq_right h]
    rw [he] at h2
    change G (v*r) = 0 at h2
    rw [hr] at h2
    rw [inverseClockPath,dite_eq_right hh,h2]

/-- At a terminal event other than a same-address handoff, the
continuous depth-zero path is the erased tagged height path.
No selected raw handoff cylinder can contain this tree. -/
theorem pointed_depthZero_cell_fallback_at_live_clock
    (A : DrivingArray) {θ x b : ℝ} (hx : 0 < x) (hb : 0 < b) (leaf : ℕ → ℕ)
    {v : ℝ≥0} (hv : 0 < v) {ζ : ℝ≥0∞} {C : ℝ≥0 → ℝ≥0}
    (hm : StrictMonoOn C (beforeAbsorption ζ)) (hc : ContinuousOn C (beforeAbsorption ζ))
    (hC₀ : C 0 = 0) {g : Path} (hg : IsCadlag g) {t : ℝ≥0}
    (htlive : t ∈ beforeAbsorption ζ) (hpos : 0 < g t)
    (hstop : watchRetainedStop b b g = (t : ℝ≥0∞))
    (hcase : WatchRetainedSplit b b g t ∨ (g t ≤ b ∧ drop g t ≤ b)) :
    let α := 1 - θ
    let y (u : Ulam) := (A u).1.1
    let l (u : Ulam) := (A u).2
    let f := cell α x y l []
    let G (s : ℝ≥0) := (taggedPath α x y l leaf s).1
    let Z := inverseClockPath ζ C g
    (∀ u, y u 0 = 0) → (∀ j : ℕ, 0 < l [j]) →
    (∀ k, birthTime α x y l (leafAncestor leaf k) ≠ ⊤) →
    IsCadlag f → IsCadlag G →
    (∀ s, 0 < negJump f s → negJump f s < f s) →
    ∀ q ≥ 0, jumpPowerSum f q ⊤ ≠ ⊤ →
    (∀ s, (retainedBirths α x b y l s).Finite) →
    Z = (fun s => G (v*s)) →
    (∀ i : JumpCutIndex,
      let H := jumpCutHistory i (A []).1
      jumpCut i (A []).1.1 < (A []).2 →
      negJumpTime f (leaf 0) = (switchAge α x H : ℝ≥0∞) →
      ¬ FirstRawTagHandoff x b H.1 H.2.1) ∧
    ∀ s, cellBinaryReadout α x b y l (v*s) [] =
      if (s : ℝ≥0∞) < watchRetainedStop b b Z then Z s else 0 := by
  intro α y l f G Z hzero hlife hfin hroot hG hstrict q hq hpow hbirth hZ
  let C' (s : ℝ≥0) := v * C s
  have hm' : StrictMonoOn C' (beforeAbsorption ζ) := fun _ h₁ _ h₂ h => mul_lt_mul_of_pos_left (hm h₁ h₂ h) hv
  have hc' : ContinuousOn C' (beforeAbsorption ζ) := continuousOn_const.mul hc
  have hC₀' : C' 0 = 0 := by simp [C',hC₀]
  have hG' : inverseClockPath ζ C' g = G := inverseClockPath_mul_clock_eq hm hv hZ
  have hs := inverseClockPath_watchRetainedStop_at_live_event hm' hc' hC₀' hg
    (hG'.symm ▸ hG) hb htlive hpos hstop
  rw [hG'] at hs
  have hZc : IsCadlag Z := hZ.symm ▸ isCadlag_comp_monotone hG
    (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_of_nonneg_left h hv.le)
  have hsZ := inverseClockPath_watchRetainedStop_at_live_event hm hc hC₀ hg hZc hb htlive hpos hstop
  have hGcase : WatchRetainedSplit b b G (C' t) ∨ (G (C' t) ≤ b ∧ drop G (C' t) ≤ b) := by
    have H := inverseClockPath_watchRetainedSplit_of_live hm' hc' hC₀' hg (hG'.symm ▸ hG) b t htlive
    have hval : G (C' t) = g t := hG' ▸ inverseClockPath_apply hm' htlive
    change drop (inverseClockPath ζ C' g) (C' t) = drop g t ∧ _ at H
    rw [hG'] at H
    rcases hcase with hs | ⟨hsmall,hd⟩
    · exact .inl ⟨H.1.symm ▸ hs.1, (Iff.of_eq H.2).2 hs.2⟩
    · exact .inr ⟨hval.symm ▸ hsmall,H.1.symm ▸ hd⟩
  have hy (u : Ulam) : IsCadlag (y u) := (A u).1.2
  have hpath (s : ℝ≥0) : cellBinaryReadout α x b y l s [] = if s < C' t then G s else 0 := by
    rcases hGcase with h | ⟨hsmall,hd⟩
    · exact cellBinaryReadout_root_eq_erased_of_first_tagged_split hb hy hzero hfin hlife hroot
        hstrict hq hpow hbirth hG _ hs h s
    · have h := cellBinaryReadout_eq_erased_of_tagged_freeze_without_handoff hb hy hzero hfin hlife
        hroot hstrict hq hpow hbirth hG _ hs hsmall hd s []
      simpa only [and_true,eq_self] using h
  refine ⟨?_,fun s => ?_⟩
  · intro i H hl hn hraw
    obtain ⟨hstop',_,hs',hd'⟩ := firstTaggedHandoff_of_rawCode A i hx hb leaf
      hzero hlife hfin hroot hG hl hn hraw
    have he : switchAge α x H = C' t := ENNReal.coe_inj.mp (hstop'.symm.trans hs)
    change G (switchAge α x H) ≤ b at hs'
    change b < drop G (switchAge α x H) at hd'
    rw [he] at hs' hd'
    exact hGcase.elim (fun h => (h.2 _ le_rfl).not_ge hs') (fun h => hd'.not_ge h.2)
  · rw [hpath,hsZ,hZ]
    exact if_congr ((mul_lt_mul_iff_right₀ hv).trans ENNReal.coe_lt_coe.symm) rfl rfl

end GrowthFragmentationMartingales.T68W
