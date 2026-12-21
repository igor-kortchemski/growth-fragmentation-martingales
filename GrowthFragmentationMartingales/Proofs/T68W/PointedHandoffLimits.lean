/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellPartition
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffMatched
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

private theorem inverseClockPath_mul_clock {ζ : ℝ≥0∞}
    {C : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn C (beforeAbsorption ζ))
    {v : ℝ≥0} (hv : 0 < v) (g : Path) (r : ℝ≥0) :
    inverseClockPath ζ (fun t => v * C t) g (v * r) = inverseClockPath ζ C g r := by
  by_cases h : ∃ t ∈ beforeAbsorption ζ, C t = r
  · obtain ⟨t,ht,rfl⟩ := h
    rw [inverseClockPath_apply (fun _ hs _ ht h => mul_lt_mul_of_pos_left (hm hs ht h) hv) ht,
      inverseClockPath_apply hm ht]
  · have hh : ¬ ∃ t ∈ beforeAbsorption ζ, v * C t = v * r := by
      rintro ⟨t,ht,he⟩
      exact h ⟨t,ht,mul_left_cancel₀ hv.ne' he⟩
    rw [inverseClockPath, dite_eq_right hh, inverseClockPath, dite_eq_right h]

/-- At a live cutoff event the first stopping date itself, as well as
the erased path, is carried by the clock. -/
theorem inverseClockPath_watchRetainedStop_at_live_event
    {ζ : ℝ≥0∞} {C : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn C (beforeAbsorption ζ))
    (hc : ContinuousOn C (beforeAbsorption ζ)) (hC₀ : C 0 = 0)
    {g : Path} (hg : IsCadlag g) (hZ : IsCadlag (inverseClockPath ζ C g))
    {b : ℝ} (hb : 0 < b) {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ)
    (hpos : 0 < g t) (hstop : watchRetainedStop b b g = (t : ℝ≥0∞)) :
    watchRetainedStop b b (inverseClockPath ζ C g) = (C t : ℝ≥0∞) := by
  let Z := inverseClockPath ζ C g
  let S := watchRetainedStop b b Z
  let F (s : ℝ≥0) := if (s : ℝ≥0∞) < watchRetainedStop b b g then g s else 0
  have he (s : ℝ≥0) (hs : s ∈ beforeAbsorption ζ) :
      F s = if (C s : ℝ≥0∞) < S then g s else 0 := by
    have H := congrFun (inverseClockPath_watchRetainedStop hm hc hC₀ hg hZ hb) (C s)
    change inverseClockPath ζ C F (C s) = (if (C s : ℝ≥0∞) < S then Z (C s) else 0) at H
    rw [inverseClockPath_apply hm hs, show Z (C s) = g s from inverseClockPath_apply hm hs] at H
    exact H
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · have H := he t ht
    change (C t : ℝ≥0∞) < S at h
    rw [ite_eq_left h] at H
    exact hpos.ne' (H.symm.trans (by simp only [F,hstop,lt_irrefl,ite_false]))
  · have hfin : S ≠ ⊤ := ne_top_of_lt h
    let r := S.toNNReal
    have hr : r < C t := by
      rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hfin]
      exact h
    have hsub : Icc (0 : ℝ≥0) t ⊆ beforeAbsorption ζ :=
      fun s hs => (ENNReal.coe_le_coe.mpr hs.2).trans_lt ht
    have hI := intermediate_value_Icc (zero_le : 0 ≤ t) (hc.mono hsub)
      (show r ∈ Icc (C 0) (C t) from ⟨hC₀.symm ▸ zero_le,hr.le⟩)
    obtain ⟨s,hs,hrs⟩ := hI
    have hs' : s < t := hs.2.lt_of_ne (by rintro rfl; exact hr.ne hrs.symm)
    have hgs : 0 < g s := hb.trans (((lt_watchRetainedStop_iff hg hb s).1
      (hstop.symm ▸ ENNReal.coe_lt_coe.mpr hs')).1 s le_rfl)
    have H := he s (hsub hs)
    have hsc : ¬ (C s : ℝ≥0∞) < S := by rw [hrs,ENNReal.coe_toNNReal hfin]; exact lt_irrefl _
    simp only [F,hstop,ENNReal.coe_lt_coe.mpr hs',ite_true,ite_eq_right hsc] at H
    exact hgs.ne' H

/-- A handoff found in the stopped peeling path gives the continuous raw
code with the calibrated activation, ordinary mass and stopped prefix. -/
theorem exists_rawHandoffParent_of_live_clock
    (A : DrivingArray) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {θ x b : ℝ} (hx : 0 < x) (hb : 0 < b) (leaf : ℕ → ℕ)
    {v : ℝ≥0} (hv : 0 < v) {ζ : ℝ≥0∞} {C : ℝ≥0 → ℝ≥0}
    (hm : StrictMonoOn C (beforeAbsorption ζ)) (hc : ContinuousOn C (beforeAbsorption ζ))
    (hC₀ : C 0 = 0) {g : Path} (hg : IsCadlag g) {t : ℝ≥0}
    (ht : 0 < t) (htlive : t ∈ beforeAbsorption ζ)
    (hstop : watchRetainedStop b b g = (t : ℝ≥0∞))
    (hpos : 0 < g t) (hsmall : g t ≤ b) (hside : b < drop g t) :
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
    b ∉ rationalPrefixInfima f →
    Z = (fun s => G (v*s)) →
    ∃ n,
      let H := jumpCutHistory (e n) (A []).1
      let P := rawHandoffParent θ v hx H
      firstLiveJump e n (A []) ∧ FirstRawTagHandoff x b H.1 H.2.1 ∧
        negJumpTime f (leaf 0) = (v * C t : ℝ≥0) ∧
        P.1 = C t ∧ P.2.1 = drop g t ∧
        (∀ s, P.2.2 s = if (s : ℝ≥0∞) < watchRetainedStop b b Z then Z s else 0) ∧
        (∀ s < P.1, b ≤ P.2.2 s) ∧ ∀ s ≥ P.1, P.2.2 s = 0 := by
  intro α y l f G Z hzero hlife hfin hroot hG hstrict hreg hZ
  let C' (s : ℝ≥0) := v * C s
  have hm' : StrictMonoOn C' (beforeAbsorption ζ) := fun _ h₁ _ h₂ h =>
    mul_lt_mul_of_pos_left (hm h₁ h₂ h) hv
  have hc' : ContinuousOn C' (beforeAbsorption ζ) := continuousOn_const.mul hc
  have hC₀' : C' 0 = 0 := by simp [C',hC₀]
  have hG' : inverseClockPath ζ C' g = G := by
    funext s
    have H := inverseClockPath_mul_clock hm hv g (s / v)
    rw [mul_comm v, div_mul_cancel₀ _ hv.ne'] at H
    change inverseClockPath ζ C' g s = Z (s / v) at H
    rw [H,hZ]
    change G (v * (s / v)) = G s
    rw [mul_comm v, div_mul_cancel₀ _ hv.ne']
  have hs := inverseClockPath_watchRetainedStop_at_live_event hm' hc' hC₀' hg
    (hG'.symm ▸ hG) hb htlive hpos hstop
  rw [hG'] at hs
  have hp := inverseClockPath_tagged_mass_pair hm' hc' hg (hG'.symm ▸ hG) ht htlive
  change (inverseClockPath ζ C' g (C' t),drop (inverseClockPath ζ C' g) (C' t)) = _ at hp
  rw [hG'] at hp
  have hval : G (C' t) = g t := congrArg Prod.fst hp
  have hd : drop G (C' t) = drop g t := congrArg Prod.snd hp
  have hpos' : 0 < G (C' t) := hval.symm ▸ hpos
  have hsmall' : G (C' t) ≤ b := hval.symm ▸ hsmall
  have hside' : b < drop G (C' t) := hd.symm ▸ hside
  obtain ⟨n,hl,hraw,hneg,hdate,hmass,hpre⟩ :=
    exists_rawHandoffParent_of_firstTaggedHandoff A e he hx hb leaf hv
      hzero hlife hfin hroot hG hstrict hreg (C' t) hs hpos' hsmall' hside'
  have hd' : C' t / v = C t := mul_div_cancel_left₀ _ hv.ne'
  rw [hd'] at hdate
  have hZc : IsCadlag Z := hZ.symm ▸ isCadlag_comp_monotone hG
    (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_of_nonneg_left h hv.le)
  have hstop' := inverseClockPath_watchRetainedStop_at_live_event hm hc hC₀ hg hZc hb htlive hpos hstop
  refine ⟨n,hl,hraw,hneg,hdate,hmass.trans hd,?_,?_,?_⟩
  · intro s
    rw [hpre,hd',hstop',hZ]
    exact if_congr ENNReal.coe_lt_coe.symm rfl rfl
  · intro s hs
    rw [hpre,hd',ite_eq_left (hdate ▸ hs)]
    have hs' : (s : ℝ≥0∞) < watchRetainedStop b b Z :=
      hstop'.symm ▸ ENNReal.coe_lt_coe.mpr (hdate ▸ hs)
    have hbound := ((lt_watchRetainedStop_iff hZc hb s).1 hs').1 s le_rfl
    rw [hZ] at hbound
    exact hbound.le
  · intro s hs
    rw [hpre,hd',ite_eq_right (not_lt_of_ge (hdate ▸ hs))]

/-- Age and mass matching together with convergence of the stopped mesh
give convergence in the actual parent observation space. -/
theorem tendsto_handoffParent_of_stopped_path
    {P : ℕ → HandoffParent} {V : HandoffParent} {X : ℕ → Path}
    (hage : Tendsto (fun n => (P n).1) atTop (𝓝 V.1))
    (hmass : Tendsto (fun n => (P n).2.1) atTop (𝓝 V.2.1))
    (hex : ∀ᶠ n in atTop, ((P n).2.2 : Path) = X n)
    (hX : J1Tendsto X V.2.2) : Tendsto P atTop (𝓝 V) := by
  refine hage.prodMk_nhds (hmass.prodMk_nhds ?_)
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  obtain ⟨a,ha,hX⟩ := hX
  refine ⟨a,ha,fun T => ?_⟩
  apply (hX T).congr
  exact hex.mono fun n hn s _ => (congrFun hn (a n s)).symm

end GrowthFragmentationMartingales.T68W
