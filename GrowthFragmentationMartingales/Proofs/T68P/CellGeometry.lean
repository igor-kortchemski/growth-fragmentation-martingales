/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.MatchedWeights

/-!
Expose the ordinary cell parent geometry in the form needed by the
pointed cutoff certificates and the lower bounds on their weights.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R N5 N6 N21 K4InverseSampling

theorem cellParent_geometry
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (θ : ℝ) {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v) {b : ℝ} (hb : 0 < b) (w : Ω) :
    let d := drivingArray hξ w []
    let g := cell (1 - θ) 1 (ξ w) (ζ w) []
    let F (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)
    let G (t : ℝ≥0) := g (v * t)
    let Z := lampertiTotal (-θ) (ξ w []) (ζ w []) / a
    let C := calibratedHeight θ (ξ w []) a v
    let P := ordinaryCellParent θ v e one_pos b d
    IsCadlag g → IsCadlag F → RegularWatchCutoff b g → SmallBeforeAbsorption Z F →
    (∀ t, P.2.2.2 t = if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0) ∧
    (P.1 = true →
      ∃ s > 0, s ∈ beforeAbsorption Z ∧ WatchRetainedSplit b b F s ∧
        (∀ r < s, ¬ WatchRetainedSplit b b F r) ∧ P.2.1 = C s ∧ 0 < P.2.1 ∧
        P.2.2.1 = (fun i => if i then drop F s else F s) ∧
        (∀ t < P.2.1, b ≤ P.2.2.2 t) ∧ (∀ t ≥ P.2.1, P.2.2.2 t = 0)) ∧
    (P.1 = false → ∃ t, F t < b ∧ ∀ u ≤ t, ¬ WatchRetainedSplit b b F u) := by
  intro d g F G Z C P hg hF hreg hend
  have hG := isCadlag_mul_time hg v
  cases h : ordinaryRawSplitIndex e 1 b d with
  | none =>
    have hno := (ordinaryRawSplitIndex_eq_none_iff (hξ.isDriver []) e he w zero_lt_one hb hg hreg).mp h
    have hflag : P.1 = false := by simp only [P, ordinaryCellParent, h]
    refine ⟨?_, fun ht => by rw [hflag] at ht; contradiction, fun _ => ?_⟩
    · intro t
      have hstop : ((v * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g ↔
          (t : ℝ≥0∞) < watchRetainedStop b b G := by
        rw [lt_watchRetainedStop_iff hg hb, lt_watchRetainedStop_iff hG hb]
        refine and_congr ⟨fun h r hr => h _ (mul_le_mul_of_nonneg_left hr hv.le), ?_⟩ ⟨?_, ?_⟩
        · intro h r hr
          have hr' : r / v ≤ t := (div_le_iff₀ hv).mpr (by rwa [mul_comm])
          have H := h _ hr'
          change b < g (v * (r / v)) at H
          rwa [mul_comm v, div_mul_cancel₀ _ hv.ne'] at H
        · intro h r hr hs
          exact h _ (mul_le_mul_of_nonneg_left hr hv.le) ((watchRetainedSplit_mul_time hv hg r).mp hs)
        · intro _ r _ hs
          exact hno r hs
      simp only [P, ordinaryCellParent, h]
      have hc := CadlagPath.coe_ofFun (isCadlag_mul_time (isCadlag_eraseAt hg (watchRetainedStop b b g)) v)
      have ht := congrFun hc t
      change _ = if ((v * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g then G t else 0 at ht
      exact ht.trans (if_congr hstop rfl rfl)
    · obtain ⟨T, hT, _, ht⟩ := hend b hb
      refine ⟨T, (le_abs_self _).trans_lt (ht T le_rfl), ?_⟩
      intro t ht hs
      have he := calibratedHeight_watchSplit_iff (d := d) ha hv b hF hG
        t ((ENNReal.coe_le_coe.mpr ht).trans_lt hT)
      have H := (watchRetainedSplit_mul_time hv hg (C t)).mp (he.2.2.mpr hs)
      exact hno _ H
  | some n =>
    have hc := (ordinaryRawSplitIndex_eq_some_iff e 1 b d n).mp h
    obtain ⟨hs, hz, hsplit, hfirst, ht, hdate, hpos, hm, hr, hlive, hstop⟩ :=
      ordinaryCellParent_first_peel_watchSplit ha hv hb e hc hF hG
    exact ⟨hr, fun _ => ⟨_, hs, hz, hsplit, hfirst, hdate, hpos, hm, hlive, hstop⟩,
      fun hf => by change P.1 = false at hf; rw [ht] at hf; contradiction⟩

end GrowthFragmentationMartingales.T68P
