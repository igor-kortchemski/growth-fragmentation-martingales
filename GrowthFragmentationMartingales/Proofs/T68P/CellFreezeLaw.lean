/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.FreezeReadout
public import GrowthFragmentationMartingales.Proofs.T68P.ClockWeights

/-!
Identify the full projected cell weight on the no-split freeze event.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19 N21 T68R

/-- At the freeze, retain the two endpoint masses in addition to the
area of daughters born strictly earlier. -/
@[expose] noncomputable def freezeCellWeight (α q b : ℝ) (d : KilledDriver) : ℝ≥0∞ :=
  let H := lowerPassageHistory (Real.log b) d.1
  let X := motherPath α 1 d
  let s := eventTime α 1 d.1.1 H.1.toNNReal
  strictJumpPrefixWeight q X s + N20.birthWeight q (drop X s) + N20.birthWeight q (X s)

set_option maxHeartbeats 600000 in
/-- On the live freeze event no-split tests are exactly the binary
readout under the area weight projected onto that history. -/
theorem setLIntegral_genLimit_mul_binary_at_freeze
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α q p b : ℝ} (hb : 0 < b)
    (hq : c.IsLowerRoot q p) (hp : c.IsAdmissible p)
    (D : ℕ) (speed : ℝ≥0)
    {F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := lowerPassageHistory (Real.log b) (d w).1
    let E := {w | (H w).1 < ζ w []}
    let A := {w | FreezeNoRawSplit b (H w)}
    let X (w : Ω) := cellProcess α 1 (ξ w []) (ζ w [])
    let _s (w : Ω) := eventTime α 1 (ξ w []) (H w).1.toNNReal
    let Y (w : Ω) := CadlagPath.ofFun (fun t (a : cutoffAddresses D) =>
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val)
    (∀ᵐ w ∂μ.restrict E, (0 < (H w).1) ∧ IsCadlag (X w) ∧ RegularWatchCutoff b (X w) ∧
      jumpPowerSum (X w) q ⊤ ≠ ⊤ ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
      ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∫⁻ w in E ∩ A, genLimit α 1 (ξ w) (ζ w) q * F (Y w) ∂μ) =
      ∫⁻ w in E ∩ A, freezeCellWeight α q b (d w) * F (Y w) ∂μ := by
  intro d H E A X s Y hgood
  let T (u : ℝ≥0∞ × DLoc) := if FreezeNoRawSplit b u then F (frozenBinaryHistoryPath D α speed u) else 0
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_lowerPassageHistory _).comp hd.fst
  have hE : MeasurableSet E := measurableSet_lt hH.fst hd.snd
  have hA : MeasurableSet A := hH (measurableSet_freezeNoRawSplit hb)
  have hT : Measurable T := (hF.comp (measurable_frozenBinaryHistoryPath D α speed)).ite
    (measurableSet_freezeNoRawSplit hb) measurable_const
  have hreg : ∀ᵐ w ∂μ.restrict E, IsCadlag (X w) ∧ RegularWatchCutoff b (X w) ∧ 0 < s w := by
    filter_upwards [hgood, ae_restrict_mem hE] with w hw he
    have hτ' := ENNReal.toNNReal_pos hw.1.ne' (ne_top_of_lt he)
    exact ⟨hw.2.1, hw.2.2.1, by
      simpa only [s, eventTime_zero] using
        (eventTime_strictMono (α := α) ((hξ.isDriver []).cadlag w) one_pos hτ')⟩
  have htest := setLIntegral_genLimit_mul_frozenHistory hξ hb hq hp D speed hF hreg
  let L (w : Ω) := strictJumpPrefixWeight q (X w) (s w) + N20.birthWeight q (drop (X w) (s w))
  let R (w : Ω) := N20.birthWeight q (X w (s w))
  have hR : AEMeasurable (fun w => T (H w) * R w) (μ.restrict E) := by
    let r (w : Ω) := ENNReal.ofReal (Real.exp (q * (d w).1.1 (H w).1.toNNReal))
    have hr : Measurable r := (measurable_const.mul (DLoc.measurable_eval₂.comp
      (hd.fst.prodMk hH.fst.ennreal_toNNReal))).exp.ennreal_ofReal
    refine ((hT.comp hH).mul hr).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hE] with w hw
    have ha : ((H w).1.toNNReal : ℝ≥0∞) < ζ w [] :=
      (ENNReal.coe_toNNReal (ne_top_of_lt hw)).trans_lt hw
    have hm : X w (s w) = Real.exp ((d w).1.1 (H w).1.toNNReal) := by
      exact (cellProcess_eventTime ((hξ.isDriver []).cadlag w) one_pos ha).trans (one_mul _)
    change T (H w) * r w = T (H w) * N20.birthWeight q (X w (s w))
    rw [hm, N20.birthWeight, ite_eq_left (Real.exp_pos _), ← Real.exp_mul]
    simp only [r, mul_comm q]
  have hid (a : Ω → ℝ≥0∞) : (∫⁻ w in E ∩ A, a w * F (Y w) ∂μ) =
      ∫⁻ w in E, a w * T (H w) ∂μ := by
    rw [inter_comm, ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hE, hgood] with w he hg
    by_cases hw : w ∈ A
    · have hfreeze : watchFreezeTime b (X w) = (s w : ℝ≥0∞) :=
        watchFreezeTime_eq_lowerPassage_eventTime (α := α) hb (d w).1 (ζ w []) hg.2.1 hg.2.2.1 he
      have hno : ∀ t < s w, ¬ WatchRetainedSplit b b (X w) t :=
        (freezeNoRawSplit_iff_no_watchSplit_before hb (d w).1 he hfreeze).mp hw
      have hY : frozenBinaryHistoryPath D α speed (H w) = Y w := by
        have hread := frozenBinaryHistoryPath_eq_cellBinaryReadout D speed hb hq.1.le
          (fun u => (hξ.isDriver u).cadlag w) hg.2.2.2.1 hg.2.1
          (fun j => (hξ.isDriver [j]).zero w) hg.2.2.2.2.1 hg.2.2.2.2.2 he hfreeze hno
        have H' : (fun t (a : cutoffAddresses D) => frozenBinaryHistoryPath D α speed (H w) t a) =
            fun t (a : cutoffAddresses D) => cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val :=
          funext fun t => funext (hread t)
        change _ = CadlagPath.ofFun _
        rw [← H', CadlagPath.ofFun_coe]
      rw [indicator_of_mem hw]
      change _ = a w * (if w ∈ A then _ else _)
      rw [ite_eq_left hw, hY]
    · rw [indicator_of_notMem hw]
      change _ = a w * (if w ∈ A then _ else _)
      rw [ite_eq_right hw, mul_zero]
  rw [hid, hid]
  calc
    _ = (∫⁻ w in E, T (H w) * L w ∂μ) + ∫⁻ w in E, T (H w) * R w ∂μ := by simpa only [L, strictJumpPrefixWeight, R, s, X, T, E, H, d] using htest
    _ = _ := by
      rw [← lintegral_add_right' _ hR]
      apply lintegral_congr
      intro w
      change T (H w) * L w + T (H w) * R w = (L w + R w) * T (H w)
      rw [← mul_add, mul_comm]

private theorem driverJumpPowerSum_through_live
    (q : ℝ) (y : DLoc) {a : ℝ≥0} {z : ℝ≥0∞} (ha : (a : ℝ≥0∞) < z) :
    driverJumpPowerSum q y.1 z (a : ℝ≥0∞) =
      driverJumpPowerSum q y.1 (a : ℝ≥0∞) ⊤ +
        ENNReal.ofReal (Real.exp (q * Function.leftLim y.1 a)) *
          negativeMarkPower q (signedJump y.1 a) := by
  classical
  unfold driverJumpPowerSum
  let f (s : jumpTimes y.1) :=
    ENNReal.ofReal (Real.exp (q * Function.leftLim y.1 s.1)) *
      negativeMarkPower q (signedJump y.1 s.1)
  have he (s : jumpTimes y.1) : (if (s.val : ℝ≥0∞) < z ∧ (s.val : ℝ≥0∞) ≤ a then f s else 0) =
      (if s.val < a then f s else 0) + (if s.val = a then f s else 0) := by
    rcases lt_trichotomy s.val a with h | h | h
    · simp [h, h.ne, h.le, (ENNReal.coe_lt_coe.mpr h).trans ha]
    · simp [h, ha]
    · simp [h.not_gt, h.not_ge, h.ne']
  change (∑' s : jumpTimes y.1, if (s.val : ℝ≥0∞) < z ∧ (s.val : ℝ≥0∞) ≤ a then f s else 0) =
    (∑' s : jumpTimes y.1, if (s.val : ℝ≥0∞) < a ∧ (s.val : ℝ≥0∞) ≤ ⊤ then f s else 0) +
      ENNReal.ofReal (Real.exp (q * Function.leftLim y.1 a)) * negativeMarkPower q (signedJump y.1 a)
  simp_rw [he, ENNReal.tsum_add, le_top, and_true, ENNReal.coe_lt_coe]
  congr 1
  by_cases h : a ∈ jumpTimes y.1
  · have hh (s : jumpTimes y.1) : (s.val = a) ↔ s = ⟨a, h⟩ :=
      ⟨fun hs => Subtype.ext hs, fun hs => congrArg Subtype.val hs⟩
    refine (tsum_congr (fun s => if_congr (hh s) rfl rfl)).trans ?_
    exact tsum_ite_eq (⟨a, h⟩ : jumpTimes y.1) f
  · have hz : signedJump y.1 a = 0 := by
      by_cases h0 : a = 0
      · simp [h0, signedJump, leftLim_eq_of_isBot isBot_zero]
      · exact Classical.byContradiction fun hj => h ⟨pos_of_ne_zero h0, hj⟩
    have hn (s : jumpTimes y.1) : s.val ≠ a := fun hs => h (hs ▸ s.property)
    simp [hn, hz, negativeMarkPower]

/-- A Borel version of the freeze weight, written with the stopping time
and the Lévy jump at that time. -/
@[expose] noncomputable def measurableFreezeWeight (q b : ℝ) (d : KilledDriver) : ℝ≥0∞ :=
  let a := (lowerPassageHistory (Real.log b) d.1).1.toNNReal
  let l := Function.leftLim d.1.1 a
  let x := d.1.1 a
  driverJumpPowerSum q d.1.1 (a : ℝ≥0∞) ⊤ +
    ENNReal.ofReal (Real.exp (q * l)) * negativeMarkPower q (x - l) +
    ENNReal.ofReal (Real.exp (q * x))

theorem measurable_measurableFreezeWeight (q b : ℝ) : Measurable (measurableFreezeWeight q b) := by
  let a (d : KilledDriver) := (lowerPassageHistory (Real.log b) d.1).1.toNNReal
  have ha : Measurable a := ((measurable_lowerPassageHistory _).comp measurable_fst).fst.ennreal_toNNReal
  let G (d : KilledDriver) := (d.1, a d)
  have hG : Measurable G := measurable_fst.prodMk ha
  have hX := DLoc.measurable_eval₂.comp hG
  have hL := (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun y => y.2).comp hG
  exact (((measurable_driverJumpPowerSum q ⊤).comp
    ((measurable_coe_nnreal_ennreal.comp ha).prodMk measurable_fst)).add
    (((measurable_const.mul hL).exp.ennreal_ofReal).mul
      ((measurable_negativeMarkPower q).comp (hX.sub hL)))).add
      ((measurable_const.mul hX).exp.ennreal_ofReal)

theorem measurableFreezeWeight_eq_freezeCellWeight {α q b : ℝ} (hb : 0 < b) (d : KilledDriver)
    (hτ0 : 0 < (lowerPassageHistory (Real.log b) d.1).1)
    (hτ : (lowerPassageHistory (Real.log b) d.1).1 < d.2)
    (hc : IsCadlag (motherPath α 1 d)) (hreg : RegularWatchCutoff b (motherPath α 1 d)) :
    measurableFreezeWeight q b d = freezeCellWeight α q b d := by
  let a := (lowerPassageHistory (Real.log b) d.1).1.toNNReal
  have ha : (a : ℝ≥0∞) < d.2 := (ENNReal.coe_toNNReal (ne_top_of_lt hτ)).trans_lt hτ
  have ha0 : 0 < a := ENNReal.toNNReal_pos hτ0.ne' (ne_top_of_lt hτ)
  have hs : 0 < eventTime α 1 d.1.1 a := by
    simpa only [eventTime_zero] using (eventTime_strictMono (α := α) d.1.2 one_pos ha0)
  have hfreeze : watchFreezeTime b (motherPath α 1 d) =
      (eventTime α 1 d.1.1 a : ℝ≥0∞) :=
    watchFreezeTime_eq_lowerPassage_eventTime hb d.1 d.2 hc hreg hτ
  have hx : motherPath α 1 d (eventTime α 1 d.1.1 a) = Real.exp (d.1.1 a) :=
    (cellProcess_eventTime d.1.2 one_pos ha).trans (one_mul _)
  have hj := jumpPowerSum_at_driver_time (α := α) (q := q) d.1 d.2 a
  have hp := jumpPowerSum_freeze_prefix_and_endpoint (q := q) hc hs hfreeze (hx.symm ▸ Real.exp_pos _)
  have he : N20.birthWeight q (motherPath α 1 d (eventTime α 1 d.1.1 a)) =
      ENNReal.ofReal (Real.exp (q * d.1.1 a)) := by
    rw [hx, N20.birthWeight, ite_eq_left (Real.exp_pos _), ← Real.exp_mul, mul_comm q]
  change driverJumpPowerSum q d.1.1 (a : ℝ≥0∞) ⊤ +
    ENNReal.ofReal (Real.exp (q * Function.leftLim d.1.1 a)) *
      negativeMarkPower q (signedJump d.1.1 a) + ENNReal.ofReal (Real.exp (q * d.1.1 a)) =
    strictJumpPrefixWeight q (motherPath α 1 d) (eventTime α 1 d.1.1 a) +
      N20.birthWeight q (drop (motherPath α 1 d) (eventTime α 1 d.1.1 a)) +
      N20.birthWeight q (motherPath α 1 d (eventTime α 1 d.1.1 a))
  change jumpPowerSum (motherPath α 1 d) q _ = _ at hj
  rw [← driverJumpPowerSum_through_live q d.1 ha, ← hj, ← he, hp]
  rfl

end GrowthFragmentationMartingales.T68P
