/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CellHistoryMixture
public import GrowthFragmentationMartingales.Proofs.T68P.MatchedGeometry

/-!
Compare the volume coefficients on calibrated map and cell histories.
At a split the two retained fillings are compared individually. At a
freeze the sum includes the endpoint daughter and the surviving mother.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R N5 N6 N21 K4InverseSampling

theorem cellHistoryWeight_le_liminf_at_split
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ)
    (hb : 0 < b) (D : ℕ) {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (C : ∀ n, MapRestartMixture hq (ℓ n) (K n) D)
    {d : KilledDriver} {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v) (e : ℕ → JumpCutIndex)
    {j : ℕ} (hcode : d ∈ ordinaryRawSplitEvent e 1 b j)
    (hpow : jumpPowerSum (motherPath (1 - θ) 1 d) (θ + 1 / 2) ⊤ ≠ ⊤)
    (hF : IsCadlag (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hG : IsCadlag (fun t => cellProcess (1 - θ) 1 d.1.1 d.2 (v * t)))
    (hreg : RegularWatchCutoff b (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hJ : J1Tendsto (fun n => meshPath (Real.toNNReal ((ℓ n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / ℓ n))
      (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hA : ∀ᶠ n in atTop, m n ∈ (C n).active)
    (hM : ∀ i, Tendsto (fun n => ((C n).perimeter i (m n) : ℝ) / ℓ n) atTop
      (𝓝 ((ordinaryCellParent θ v e one_pos b d).2.2.1 i))) :
    ∀ i, cellHistoryWeight (1 - θ) (θ + 1 / 2) b e d i ≤
      liminf (fun n => (C n).weight (m n) i) atTop := by
  let α := 1 - θ
  let H := jumpCutHistory (e j) d.1
  let s := eventTime (-θ) 1 d.1.1 H.1 / a
  let F (t : ℝ≥0) := cellProcess (-θ) 1 d.1.1 d.2 (a * t)
  let P := ordinaryCellParent θ v e one_pos b d
  have hi := (ordinaryRawSplitIndex_eq_some_iff e 1 b d j).mpr hcode
  have hP : P = rawSplitParent α v one_pos H := ordinaryCellParent_some θ v e one_pos hcode
  have hq0 : 0 ≤ θ + 1 / 2 := by linarith [hq.2.2.2.1]
  obtain ⟨hs, _, hsplit, hfirst, _, _, _, hsize, _⟩ :=
    ordinaryCellParent_first_peel_watchSplit ha hv hb e hcode hF hG
  have hstop : (s : ℝ≥0∞) ≤ watchRetainedStop b b F :=
    (watchRetainedStop_eq_of_first_split hsplit hfirst).ge
  have hweights := stoppedRankWeights_and_switchMasses_eq_peelingClock (β := -θ) hq0 ha
    (e j) d hcode.1.2 hpow
  intro i
  simp only [cellHistoryWeight, hi]
  cases i with
  | none =>
    have hprefix : cellSplitWeight α (θ + 1 / 2) H none =
        strictJumpPrefixWeight (θ + 1 / 2) F s := hweights.1
    rw [hprefix]
    let B (n : ℕ) := if h : m n ∈ (C n).active then
      Classical.choose ((C n).active_readout (m n) h) else 0
    exact jumpPowers_le_liminf_codedSplitOrdinaryWeight hq hℓ hℓInf m K B hF hJ hb hreg hK hs hstop _ (by
      filter_upwards [hA] with n hn
      let Test (t : ℕ) :=
        let e := (cutoffLayerAlgorithm (K n)).explore (m n) t
        ∃ (j : ℕ) (i₀ i₁ : Fin e.holes.length), CutoffSiblingStop (K n) [] (m n) t j ∧
          K n < e.holes[i₀.val].length / 2 ∧ K n < e.holes[i₁.val].length / 2 ∧
          splitOrdinaryWeight (q := q) (γ := γ) (ℓ n) e i₀ i₁ ≤ (C n).weight (m n) none
      have h := Classical.choose_spec ((C n).active_readout (m n) hn)
      have he : B n = Classical.choose ((C n).active_readout (m n) hn) := dite_eq_left hn
      refine (congrArg Test he).mpr ?_
      obtain ⟨j, r, I, hstop, _, _, _, _, _, _, hp, hv, _⟩ := h
      exact ⟨j, I false, I true, hstop, (hp false).2 ▸ (hp false).1, (hp true).2 ▸ (hp true).1, hv.ge⟩)
  | some i =>
    have hpos : 0 < P.2.2.1 i := hb.trans (by
      rw [hsize]
      exact Bool.rec (hsplit.2 s le_rfl) hsplit.1 i)
    have hconv := tendsto_selectedFillingWeight hq hℓ hℓInf hpos (hM i)
    have hl := hconv.congr' (hA.mono fun n hn => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := (C n).active_readout (m n) hn
      exact (hw i).symm)
    rw [hl.liminf_eq]
    rw [hP]
    cases i <;> rfl

theorem cellHistoryWeight_le_liminf_at_freeze
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ)
    (hb : 0 < b) (D : ℕ) {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (C : ∀ n, MapRestartMixture hq (ℓ n) (K n) D)
    {d : KilledDriver} {a : ℝ≥0} (ha : 0 < a) (e : ℕ → JumpCutIndex)
    (hi : ordinaryRawSplitIndex e 1 b d = none)
    (hτ0 : 0 < (lowerPassageHistory (Real.log b) d.1).1)
    (hτ : (lowerPassageHistory (Real.log b) d.1).1 < d.2)
    (hno : FreezeNoRawSplit b (lowerPassageHistory (Real.log b) d.1))
    (hg : IsCadlag (motherPath (1 - θ) 1 d))
    (hregg : RegularWatchCutoff b (motherPath (1 - θ) 1 d))
    (hF : IsCadlag (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hreg : RegularWatchCutoff b (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hreg' : RegularWatchCutoff b (cellProcess (-θ) 1 d.1.1 d.2))
    (hstart : b < cellProcess (-θ) 1 d.1.1 d.2 0)
    (hJ : J1Tendsto (fun n => meshPath (Real.toNNReal ((ℓ n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / ℓ n))
      (fun t => cellProcess (-θ) 1 d.1.1 d.2 (a * t)))
    (hA : ∀ᶠ n in atTop, m n ∉ (C n).active) :
    ∀ i, cellHistoryWeight (1 - θ) (θ + 1 / 2) b e d i ≤
      liminf (fun n => (C n).weight (m n) i) atTop := by
  let Y := cellProcess (-θ) 1 d.1.1 d.2
  let τ := (lowerPassageHistory (Real.log b) d.1).1
  have hY : IsCadlag Y := by
    simpa only [Y, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using isCadlag_mul_time hF a⁻¹
  have hfreeze : watchFreezeTime b Y = (eventTime (-θ) 1 d.1.1 τ.toNNReal : ℝ≥0∞) :=
    watchFreezeTime_eq_lowerPassage_eventTime hb d.1 d.2 hY hreg' hτ
  have hbefore := (freezeNoRawSplit_iff_no_watchSplit_before hb d.1 hτ hfreeze).mp hno
  have hnone (t : ℝ≥0) : ¬ WatchRetainedSplit b b (fun u => Y (a * u)) t := by
    intro ht
    have H := (watchRetainedSplit_accelerated_iff Y ha t).mp ht
    apply hbefore _ _ H
    exact lt_of_not_ge fun hn => (H.2 _ hn).not_ge (watchFreezeTime_attained hY.isRightContinuous hfreeze)
  intro i
  cases i with
  | none =>
    simp only [cellHistoryWeight, hi, ite_true]
    rw [measurableFreezeWeight_eq_freezeCellWeight hb d hτ0 hτ hg hregg]
    have h := freezeProjectionWeight_le_liminf_cutoffHaltAreaDensity (α := 1 - θ) hq hℓ hℓInf m K
      hb d.1 ha hτ0 hτ hY hreg' hF hreg (by simpa only [mul_zero] using hstart) hnone hJ hK
    refine h.trans (liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot))
    exact hA.mono fun n hn => ((C n).inactive_weight (m n) hn).1.ge
  | some i =>
    simp only [cellHistoryWeight, hi, Option.some_ne_none, ite_false, zero_le]

end GrowthFragmentationMartingales.T68P
