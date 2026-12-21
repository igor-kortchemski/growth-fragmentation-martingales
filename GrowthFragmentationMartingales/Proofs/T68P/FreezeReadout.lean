/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.FreezeArea
public import GrowthFragmentationMartingales.Proofs.T68P.SwitchMixture
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedSplitDates
public import GrowthFragmentationMartingales.Proofs.T68R.RawRestartRegular

/-!
Use one measurable partition of the cell driver into the live freeze and the selected raw splits. Identify the corresponding volume-weighted path tests.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open LampertiPath
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68R N5 N6 N17 N19 N21

/-- Root observation read from a stopped driver and erased at its cutoff age. -/
noncomputable def frozenRootHistoryPath (α : ℝ) (speed : ℝ≥0)
    (H : ℝ≥0∞ × DLoc) : CadlagPath ℝ :=
  (rawSplitParent α speed one_pos (H.1.toNNReal, H.2)).2.2.2

theorem measurable_frozenRootHistoryPath (α : ℝ) (speed : ℝ≥0) :
    Measurable (frozenRootHistoryPath α speed) :=
  measurable_snd.snd.snd.comp ((measurable_rawSplitParent α speed one_pos).comp
    (measurable_fst.ennreal_toNNReal.prodMk measurable_snd))

theorem frozenRootHistoryPath_driverPrefix (α : ℝ) (speed : ℝ≥0)
    (y : DLoc) {τ ζ : ℝ≥0∞} (hτ : τ < ζ) (t : ℝ≥0) :
    (frozenRootHistoryPath α speed (τ, driverPrefix τ.toNNReal y)).1 t =
      if speed * t < eventTime α 1 y.1 τ.toNNReal then cellProcess α 1 y.1 ζ (speed * t) else 0 := by
  let a := τ.toNNReal
  let z := driverPrefix a y
  let s := eventTime α 1 y.1 a
  have ha : (a : ℝ≥0∞) < ζ := by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hτ)]
  have he : switchAge α 1 (a, z) = s := by
    change eventTime α 1 (driverPrefix a y).1 a = eventTime α 1 y.1 a
    unfold eventTime
    rw [clock_driverPrefix y le_rfl]
  change (if speed * t < switchAge α 1 (a, z) then
      (switchPrefix α one_pos (a, z)).1 (speed * t) else 0) = _
  rw [he]
  split_ifs with h <;> try rfl
  change cellProcess α 1 z.1 ⊤ (min (speed * t) (switchAge α 1 (a, z))) = _
  rw [he, min_eq_left h.le]
  apply (cellProcess_eq_prefix one_pos y ?_ ha).symm
  rw [← clockScale_eventTime y.2 one_pos]
  exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left h (clockScale_pos one_pos))

theorem frozenRootHistoryPath_eq_of_firstFreeze (α : ℝ) (speed : ℝ≥0)
    (y : DLoc) {τ ζ : ℝ≥0∞} (hτ : τ < ζ) {b : ℝ}
    (hfreeze : watchFreezeTime b (cellProcess α 1 y.1 ζ) =
      (eventTime α 1 y.1 τ.toNNReal : ℝ≥0∞))
    (hno : ∀ t < eventTime α 1 y.1 τ.toNNReal, ¬ WatchRetainedSplit b b (cellProcess α 1 y.1 ζ) t)
    (t : ℝ≥0) :
    (frozenRootHistoryPath α speed (τ, driverPrefix τ.toNNReal y)).1 t =
      if ((speed * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b (cellProcess α 1 y.1 ζ) then
        cellProcess α 1 y.1 ζ (speed * t) else 0 := by
  rw [frozenRootHistoryPath_driverPrefix α speed y hτ]
  have he : watchRetainedStop b b (cellProcess α 1 y.1 ζ) =
      (eventTime α 1 y.1 τ.toNNReal : ℝ≥0∞) := by
    rw [watchRetainedStop, hfreeze]
    exact min_eq_left (le_iInf fun u => le_iInf fun hu =>
      ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => hno u h hu))
  simp only [he, ENNReal.coe_lt_coe]

theorem live_lowerPassage_of_tendsto_atBot {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (y : DLoc) (hy0 : y.1 0 = 0) (hy : Tendsto y.1 atTop atBot) :
    let τ := upperPassage (-Real.log b) (fun t => -y.1 t)
    0 < τ ∧ τ < ⊤ := by
  intro τ
  have ht : τ < ⊤ := upperPassage_lt_top (tendsto_neg_atBot_atTop.comp hy)
  refine ⟨pos_of_ne_zero fun hz => ?_, ht⟩
  have H := level_le_at_upperPassage (a := -Real.log b) (y.2.continuous_comp continuous_neg) ht
  change -Real.log b ≤ -y.1 τ.toNNReal at H
  rw [hz, ENNReal.toNNReal_zero, hy0, neg_zero] at H
  exact (neg_pos.mpr (Real.log_neg hb.1 hb.2)).not_ge H

noncomputable def frozenBinaryHistoryPath (D : ℕ) (α : ℝ) (speed : ℝ≥0)
    (H : ℝ≥0∞ × DLoc) : CadlagPath (cutoffAddresses D → ℝ) :=
  ⟨fun t a => if a.val = [] then (frozenRootHistoryPath α speed H) t else 0,
    Lemma17Node.isCadlag_pi_paths fun a => by
      by_cases ha : a.val = []
      · simp only [ha, ite_true]
        change IsCadlag (frozenRootHistoryPath α speed H).1
        exact (frozenRootHistoryPath α speed H).2
      · simp only [ha, ite_false]
        exact IsCadlag.const⟩

theorem measurable_frozenBinaryHistoryPath (D : ℕ) (α : ℝ) (speed : ℝ≥0) :
    Measurable (frozenBinaryHistoryPath D α speed) := by
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro a
  by_cases ha : a.val = []
  · change Measurable (fun H => if a.val = [] then (frozenRootHistoryPath α speed H) _ else 0)
    simp only [ha, ite_true]
    exact (CadlagPath.measurable_eval _).comp (measurable_frozenRootHistoryPath α speed)
  · change Measurable (fun H => if a.val = [] then (frozenRootHistoryPath α speed H) _ else 0)
    simpa only [ha, ite_false] using (measurable_const (a := (0 : ℝ)))

theorem frozenBinaryHistoryPath_eq_cellBinaryReadout (D : ℕ) {α p b : ℝ} (speed : ℝ≥0)
    (hb : 0 < b) (hp : 0 ≤ p) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u))
    (hpow : jumpPowerSum (cell α 1 y ζ []) p ⊤ ≠ ⊤) (hg : IsCadlag (cell α 1 y ζ []))
    (hy0 : ∀ j : ℕ, y [j] 0 = 0) (hζ : ∀ j : ℕ, 0 < ζ [j])
    (hfin : ∀ t, (retainedBirths α 1 b y ζ t).Finite)
    {τ : ℝ≥0∞} (hτ : τ < ζ [])
    (hfreeze : watchFreezeTime b (cell α 1 y ζ []) =
      (eventTime α 1 (y []) τ.toNNReal : ℝ≥0∞))
    (hno : ∀ t < eventTime α 1 (y []) τ.toNNReal, ¬ WatchRetainedSplit b b (cell α 1 y ζ []) t)
    (t : ℝ≥0) (a : cutoffAddresses D) :
    frozenBinaryHistoryPath D α speed (τ, driverPrefix τ.toNNReal ⟨y [], hy []⟩) t a =
      cellBinaryReadout α 1 b y ζ (speed * t) a.val := by
  let f : DLoc := ⟨y [], hy []⟩
  let s := eventTime α 1 (y []) τ.toNNReal
  have hns (r : ℝ≥0) : ¬ WatchRetainedSplit b b (cell α 1 y ζ []) r := by
    intro hr
    by_cases h : r < s
    · exact hno r h hr
    · exact (hr.2 s (le_of_not_gt h)).not_ge (watchFreezeTime_attained hg.isRightContinuous hfreeze)
  by_cases ha : a.val = []
  · change (if a.val = [] then frozenRootHistoryPath α speed (τ, driverPrefix τ.toNNReal f) t else 0) = _
    rw [ite_eq_left ha, ha, cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hg
      (fun j => hy [j]) hy0 hζ (hfin (speed * t))]
    exact frozenRootHistoryPath_eq_of_firstFreeze α speed f hτ hfreeze hno t
  · have he := cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit (t := speed * t) hb hp hpow
      (fun j => hy [j]) hy0 hζ (fun r _ => hns r) ha
    change (if a.val = [] then frozenRootHistoryPath α speed (τ, driverPrefix τ.toNNReal f) t else 0) = _
    rw [ite_eq_right ha, he]

/-- The selected freeze has no earlier qualifying drop. This condition
uses only the stopped driver and the cutoff. -/
def FreezeNoRawSplit (b : ℝ) (H : ℝ≥0∞ × DLoc) : Prop :=
  ∀ t < H.1.toNNReal, rawMassDrop 1 H.2.1 t ≤ b

theorem measurableSet_freezeNoRawSplit {b : ℝ} (hb : 0 < b) :
    MeasurableSet {H | FreezeNoRawSplit b H} := by
  let j (k : ℕ) (g : DLoc) := (localJumpTimeCover k g).untopD 0
  have hj (k : ℕ) : Measurable (j k) := (localJumpTimeCover_spec.1 k).untopD 0
  have hdrop : Measurable (fun z : DLoc × ℝ≥0 => rawMassDrop 1 z.1.1 z.2) :=
    measurable_const.mul ((Real.measurable_exp.comp
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun g => g.2)).sub
        (Real.measurable_exp.comp DLoc.measurable_eval₂))
  let J := ⋂ k : ℕ, {H : ℝ≥0∞ × DLoc |
    ¬ j k H.2 < H.1.toNNReal ∨ rawMassDrop 1 H.2.1 (j k H.2) ≤ b}
  have hJ : MeasurableSet J := MeasurableSet.iInter fun k =>
    (measurableSet_lt ((hj k).comp measurable_snd) measurable_fst.ennreal_toNNReal).compl.union
      (measurableSet_le (hdrop.comp (measurable_snd.prodMk ((hj k).comp measurable_snd))) measurable_const)
  convert hJ using 1
  ext H
  constructor
  · intro h
    exact mem_iInter.mpr fun k => or_iff_not_imp_left.mpr fun hn => h _ (not_not.mp hn)
  · intro h t ht
    by_cases hd : H.2.1 t = Function.leftLim H.2.1 t
    · simp [rawMassDrop, hd, hb.le]
    · have ht0 : 0 < t := by
        by_contra! h
        have h0 : t = 0 := le_antisymm h bot_le
        rw [h0] at hd
        exact hd (leftLim_eq_of_isBot isBot_zero).symm
      obtain ⟨k, hk⟩ := localJumpTimeCover_spec.2 H.2 t ht0 hd
      have hkt : j k H.2 = t := by simp only [j, hk, WithTop.untopD_coe]
      have H' := mem_iInter.mp h k
      change ¬ j k H.2 < H.1.toNNReal ∨ rawMassDrop 1 H.2.1 (j k H.2) ≤ b at H'
      rw [hkt] at H'
      exact H'.resolve_left (not_not_intro ht)

theorem freezeNoRawSplit_iff_no_watchSplit_before
    {b α : ℝ} (hb : 0 < b) (y : DLoc) {τ ζ : ℝ≥0∞} (hlive : τ < ζ)
    (hfreeze : watchFreezeTime b (cellProcess α 1 y.1 ζ) =
      (eventTime α 1 y.1 τ.toNNReal : ℝ≥0∞)) :
    FreezeNoRawSplit b (τ, driverPrefix τ.toNNReal y) ↔
      ∀ r < eventTime α 1 y.1 τ.toNNReal, ¬ WatchRetainedSplit b b (cellProcess α 1 y.1 ζ) r := by
  let a := τ.toNNReal
  let s := eventTime α 1 y.1 a
  let X := cellProcess α 1 y.1 ζ
  have ha : (a : ℝ≥0∞) < ζ := by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hlive)]
  have he (r : ℝ≥0) (hr : r ≤ a) : rawMassDrop 1 (driverPrefix a y).1 r = rawMassDrop 1 y.1 r := by
    change 1 * (Real.exp (Function.leftLim (fun u => y.1 (min u a)) r) -
      Real.exp (y.1 (min r a))) = _
    rw [min_eq_left hr]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [rawMassDrop, leftLim_eq_of_isBot isBot_zero]
    · rw [← leftLim_eq_stop_of_le (pos_of_ne_zero hr0) hr (driverPrefix a y).2]
      rfl
  change (∀ r < a, rawMassDrop 1 (driverPrefix a y).1 r ≤ b) ↔ ∀ r < s, ¬ WatchRetainedSplit b b X r
  constructor
  · intro h r hr hsplit
    have hdrop : 0 < negJump X r := by
      have H := hsplit.1
      rw [drop] at H
      rw [negJump, ite_eq_left ⟨hb.trans (hsplit.2 _ le_rfl), sub_pos.mp (hb.trans H)⟩]
      exact hb.trans H
    have h0 : 0 < r := pos_of_ne_zero (fun hz => by rw [hz, negJump_zero] at hdrop; exact lt_irrefl _ hdrop)
    obtain ⟨u, _, huζ, _, hu⟩ := exists_eventTime_of_negJump_pos y.2 one_pos h0 hdrop
    have hua := (eventTime_strictMono y.2 one_pos).lt_iff_lt.mp (hu.symm ▸ hr)
    have H := h _ hua
    rw [he _ hua.le, rawMassDrop_eq_drop_eventTime y.2 one_pos huζ, hu] at H
    exact hsplit.1.not_ge H
  · intro h r hr
    by_contra! hdrop
    rw [he _ hr.le, rawMassDrop_eq_drop_eventTime y.2 one_pos ((ENNReal.coe_le_coe.mpr hr.le).trans_lt ha)] at hdrop
    have hrs : eventTime α 1 y.1 r < s := eventTime_strictMono y.2 one_pos hr
    apply h _ hrs ⟨hdrop, ?_⟩
    intro u hu
    exact lt_of_not_ge fun hn =>
      (not_le_of_gt (ENNReal.coe_lt_coe.mpr hrs))
        ((hfreeze.symm.trans_le (watchFreezeTime_le_of_le hn)).trans (ENNReal.coe_le_coe.mpr hu))

set_option maxHeartbeats 600000 in
/-- The area-weighted freeze component is a stopped-history expectation
against the strict-prefix weights and the two terminal contributions. -/
theorem setLIntegral_genLimit_mul_frozenHistory
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α q p b : ℝ} (hb : 0 < b)
    (hq : c.IsLowerRoot q p) (hp : c.IsAdmissible p)
    (D : ℕ) (speed : ℝ≥0)
    {F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := lowerPassageHistory (Real.log b) (d w).1
    let E := {w | (H w).1 < ζ w []}
    let X (w : Ω) := cellProcess α 1 (ξ w []) (ζ w [])
    let s (w : Ω) := eventTime α 1 (ξ w []) (H w).1.toNNReal
    let T (u : ℝ≥0∞ × DLoc) := if FreezeNoRawSplit b u then F (frozenBinaryHistoryPath D α speed u) else 0
    (∀ᵐ w ∂μ.restrict E, IsCadlag (X w) ∧ RegularWatchCutoff b (X w) ∧ 0 < s w) →
    (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q * T (H w) ∂μ) =
      ∫⁻ w in E, T (H w) *
        ((∑' t : {t : ℝ≥0 // t < s w ∧ 0 < negJump (X w) t},
            ENNReal.ofReal (negJump (X w) t ^ q)) +
          N20.birthWeight q (drop (X w) (s w))) ∂μ +
        ∫⁻ w in E, T (H w) * N20.birthWeight q (X w (s w)) ∂μ := by
  intro d H E X s T hreg
  let root := hξ.isDriver []
  let G (d : KilledDriver) :=
    if (lowerPassageHistory (Real.log b) d.1).1 < d.2 then
      T (lowerPassageHistory (Real.log b) d.1) else 0
  have hD : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_lowerPassageHistory _).comp hD.fst
  have hE : MeasurableSet E := measurableSet_lt hH.fst hD.snd
  have hT : Measurable T := (hF.comp (measurable_frozenBinaryHistoryPath D α speed)).ite
    (measurableSet_freezeNoRawSplit hb) measurable_const
  have hLH : Measurable (fun d : KilledDriver => lowerPassageHistory (Real.log b) d.1) :=
    (measurable_lowerPassageHistory _).comp measurable_fst
  have hG : Measurable G := (hT.comp hLH).ite (measurableSet_lt hLH.fst measurable_snd) measurable_const
  have hind (a : Ω → ℝ≥0∞) :
      E.indicator (fun w => a w * T (H w)) = fun w => a w * G (d w) := by
    funext w
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      change _ = _ * (if w ∈ E then _ else _)
      rw [ite_eq_left hw]
    · rw [indicator_of_notMem hw]
      change _ = _ * (if w ∈ E then _ else _)
      rw [ite_eq_right hw, mul_zero]
  have hproj :
      (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q * T (H w) ∂μ) =
        ∫⁻ w in E, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ * T (H w) ∂μ := by
    rw [← lintegral_indicator hE, ← lintegral_indicator hE, hind, hind]
    exact lintegral_genLimit_mul_rootTest hξ hq hp α hG
  refine hproj.trans ?_
  have hneg : c.levy (Iio (0 : ℝ)) ≠ 0 := hp.1
  have hr : c.IsRoot q := ⟨hq.1.le, hq.2.2.1⟩
  have h := setLIntegral_freeze_jumpPowerProjection (α := α) root hb hr hneg hT hreg
  refine Eq.trans ?_ h
  exact lintegral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

@[expose] def RawSplitCodeEvent (b : ℝ) (e : ℕ → JumpCutIndex) (n : ℕ) (d : KilledDriver) : Prop :=
  let H := jumpCutHistory (e n) d.1
  firstLiveJump e n d ∧ FirstRetainedRawSplit 1 b H.1 H.2.1

theorem measurableSet_rawSplitCodeEvent {b : ℝ} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ) :
    MeasurableSet {d | RawSplitCodeEvent b e n d} :=
  (measurableSet_firstLiveJump e n).inter
    (((measurable_jumpCutHistory (e n)).comp measurable_fst) (measurableSet_firstRetainedRawSplit 1 hb))

theorem rawSplitCodeEvent_unique {b : ℝ} {e : ℕ → JumpCutIndex} {d : KilledDriver}
    {i j : ℕ} (hi : RawSplitCodeEvent b e i d) (hj : RawSplitCodeEvent b e j d) : i = j := by
  let t (i : ℕ) := jumpCut (e i) d.1.1
  have H (k : ℕ) (hk : RawSplitCodeEvent b e k d) :
      FirstRetainedRawSplit 1 b (t k).toNNReal d.1.1 :=
    (firstRetainedRawSplit_driverPrefix_iff _ _ _ _).mp hk.2
  have he := firstRetainedRawSplit_unique (H i hi) (H j hj)
  have he' : t i = t j := by
    have H' := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) he
    rwa [ENNReal.coe_toNNReal (ne_top_of_lt hi.1.2), ENNReal.coe_toNNReal (ne_top_of_lt hj.1.2)] at H'
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.1.1 ⟨i, h⟩ he').elim
  · exact h
  · exact (hi.1.1 ⟨j, h⟩ he'.symm).elim

theorem not_freezeNoRawSplit_of_rawSplitCodeEvent
    {b : ℝ} {e : ℕ → JumpCutIndex} {d : KilledDriver} {n : ℕ}
    (hi : RawSplitCodeEvent b e n d) :
    let τ := upperPassage (-Real.log b) (fun t => -d.1.1 t)
    0 < b → τ < d.2 → ¬ FreezeNoRawSplit b (τ, driverPrefix τ.toNNReal d.1) := by
  intro τ hb hτ h
  let a := (jumpCut (e n) d.1.1).toNNReal
  have hr : FirstRetainedRawSplit 1 b a d.1.1 :=
    (firstRetainedRawSplit_driverPrefix_iff _ _ _ _).mp hi.2
  have ha : a < τ.toNNReal := by
    by_contra! hle
    obtain ⟨η, hη, hmargin⟩ := hr.2.1
    have hh := hmargin τ.toNNReal hle
    change b + η ≤ 1 * Real.exp (d.1.1 τ.toNNReal) at hh
    have hg := level_le_at_upperPassage (a := -Real.log b)
      (d.1.2.continuous_comp continuous_neg) (hτ.trans_le le_top)
    change -Real.log b ≤ -d.1.1 τ.toNNReal at hg
    rw [one_mul] at hh
    have hl := Real.exp_le_exp.mpr (neg_le_neg_iff.mp hg)
    rw [Real.exp_log hb] at hl
    linarith
  have hdrop := h _ ha
  have hsame : rawMassDrop 1 (driverPrefix τ.toNNReal d.1).1 a = rawMassDrop 1 d.1.1 a := by
    change 1 * (Real.exp (Function.leftLim (fun u => d.1.1 (min u τ.toNNReal)) a) -
      Real.exp (d.1.1 (min a τ.toNNReal))) = _
    rw [min_eq_left ha.le]
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0]
      simp [rawMassDrop, leftLim_eq_of_isBot isBot_zero]
    · rw [← leftLim_eq_stop_of_le (pos_of_ne_zero ha0) ha.le (driverPrefix τ.toNNReal d.1).2]
      rfl
  exact hr.1.not_ge (hsame ▸ hdrop)

private theorem exists_first_watchRetainedSplit {g : Path} (hg : IsCadlag g)
    {a b : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : WatchRetainedSplit a b g T) :
    ∃ t, WatchRetainedSplit a b g t ∧ ∀ u < t, ¬ WatchRetainedSplit a b g u := by
  have hfinite : {t : ℝ≥0 | t ≤ T ∧ WatchRetainedSplit a b g t}.Finite := by
    apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg ha T).subset
    intro t ht
    exact ⟨ht.1, ht.2.1.trans_le (by rw [BGW.Skorokhod.jumpSize, drop, abs_sub_comm]; exact le_abs_self _)⟩
  have hn : hfinite.toFinset.Nonempty := ⟨T, hfinite.mem_toFinset.mpr ⟨le_rfl, hT⟩⟩
  let t := hfinite.toFinset.min' hn
  obtain ⟨ht, ht'⟩ := hfinite.mem_toFinset.mp (Finset.min'_mem _ hn)
  refine ⟨t, ht', fun u hu h => hu.not_ge ?_⟩
  exact Finset.min'_le _ _ (hfinite.mem_toFinset.mpr ⟨hu.le.trans ht, h⟩)

/-- The live no-split freeze and the countably many first split codes
exhaust the regular cell histories and are disjoint. -/
theorem freeze_or_rawSplitCodeEvent
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (w : Ω) {α b : ℝ} (hb : 0 < b)
    (hg : IsCadlag (cellProcess α 1 (ξ w) (ζ w)))
    (hreg : RegularWatchCutoff b (cellProcess α 1 (ξ w) (ζ w))) :
    let d : KilledDriver := (N4.driverPath hξ w, ζ w)
    let τ := upperPassage (-Real.log b) (fun t => -ξ w t)
    τ < ζ w →
      (FreezeNoRawSplit b (τ, driverPrefix τ.toNNReal d.1) ↔ ¬ ∃ n, RawSplitCodeEvent b e n d) := by
  intro d τ hlive
  constructor
  · rintro h ⟨n, hn⟩
    exact not_freezeNoRawSplit_of_rawSplitCodeEvent hn hb hlive h
  · intro hn
    have hfreeze := watchFreezeTime_eq_lowerPassage_eventTime (α := α) hb d.1 d.2 hg hreg hlive
    refine (freezeNoRawSplit_iff_no_watchSplit_before hb d.1 hlive hfreeze).mpr ?_
    intro r hr hrS
    obtain ⟨u, hu, hfirst⟩ := exists_first_watchRetainedSplit hg hb hrS
    have hu0 : 0 < u := by
      by_contra! nh
      have hz : u = 0 := le_antisymm nh zero_le
      have H := hu.1
      rw [hz, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at H
      exact hb.not_gt H
    obtain ⟨n, he, hCode, _⟩ := exists_rawCode_of_firstRetainedSplit hξ e he w one_pos hb hu0 hg hreg hu hfirst
    exact hn ⟨n, he, hCode⟩

/-- A selected live raw split is exactly the first retained physical
split under Lamperti's clock, even when the clock exponent changes. -/
theorem first_watch_of_firstRetainedRawSplit
    {α b : ℝ} (y : DLoc) {ζ : ℝ≥0∞} {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ)
    (h : FirstRetainedRawSplit 1 b a y.1) :
    let X := cellProcess α 1 y.1 ζ
    let s := eventTime α 1 y.1 a
    WatchRetainedSplit b b X s ∧ ∀ t < s, ¬ WatchRetainedSplit b b X t := by
  intro X s
  have hca : ((clockScale α 1 * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y.1 ζ := by
    change ((clockScale α 1 * eventTime α 1 y.1 a : ℝ≥0) : ℝ≥0∞) < _
    rwa [clockScale_eventTime y.2 one_pos, clock_lt_lampertiTotal_iff y.2]
  have pre (t : ℝ≥0) (ht : t ≤ s) : ∃ r : ℝ≥0, r ≤ a ∧ eventTime α 1 y.1 r = t := by
    let r := inverseClock (-α) y.1 (clockScale α 1 * t)
    have hlt : ((clockScale α 1 * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y.1 ζ :=
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left ht zero_le)).trans_lt hca
    have hr : eventTime α 1 y.1 r = t := eventTime_inverseClock y.2 one_pos hlt
    exact ⟨r, (eventTime_strictMono y.2 one_pos).le_iff_le.mp (hr.symm ▸ ht), hr⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (rawMassDrop_eq_drop_eventTime y.2 one_pos ha).symm ▸ h.1
  · intro t ht
    obtain ⟨r, hra, rfl⟩ := pre t ht
    obtain ⟨η, hη, hm⟩ := h.2.1
    change b < cellProcess α 1 y.1 ζ (eventTime α 1 y.1 r)
    rw [cellProcess_eventTime y.2 one_pos ((ENNReal.coe_le_coe.mpr hra).trans_lt ha)]
    exact (lt_add_of_pos_right _ hη).trans_le (hm r hra)
  · intro t ht hs
    obtain ⟨r, hra, hr⟩ := pre t ht.le
    have hr' : r < a := (eventTime_strictMono y.2 one_pos).lt_iff_lt.mp (hr.symm ▸ ht)
    have hd := h.2.2 r hr'
    rw [rawMassDrop_eq_drop_eventTime y.2 one_pos ((ENNReal.coe_le_coe.mpr hra).trans_lt ha), hr] at hd
    exact hs.1.not_ge hd

set_option maxHeartbeats 600000 in
/-- Replace the selected joined switch row by the ordinary chronological
cell readout in the intrinsic-area weighted identity. -/
theorem setLIntegral_genLimit_mul_binary_at_rawSplit
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n D : ℕ)
    {speed : ℝ≥0} (hv : 0 < speed)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit 1 b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    let M' := M.withDensity (arrayBirthLimit α q)
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let T (H : ℝ≥0 × DLoc) (z : DrivingArray × DrivingArray) := if SwitchTaggedLive α one_pos H then
      f (joinedRestartPath θ D (rawSplitParent α speed one_pos H,
        movingUnitTreePath α speed D (z.1, b / switchMass 1 H),
        movingUnitTreePath α speed D (z.2, b / switchBirthSize α one_pos H))) else 0
    (∀ᵐ w ∂μ.restrict E,
      jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
        ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∀ᵐ A ∂M,
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q * f (CadlagPath.ofFun
      (fun t (a : cutoffAddresses (D + 1)) => cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val)) ∂μ) =
      ∫⁻ h, (∑' j, earlyBirthWeight α q one_pos h j) * (∫⁻ z, T h z ∂M.prod M) +
        N20.birthWeight q (switchMass 1 h) * (∫⁻ z, T h z ∂M'.prod M) +
        switchBirthWeight α q one_pos h * (∫⁻ z, T h z ∂M.prod M') ∂(μ.restrict E).map H := by
  intro α d H E M M' g T hw hM
  have hbR : 0 < (b : ℝ) := hb
  have hq : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit 1 hbR))
  have hg := ae_firstRetainedRawSplit_switchReadoutsGood (α := α) hξ D₀ one_pos hq had.1 hb e n hM
  have htest := lintegral_area_firstRetainedRawSplit_threeTerm (θ := θ) hξ D₀ hm had hbR e n D speed f hf
  refine Eq.trans ?_ htest
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hE, hw, hg] with w he h hwgood
  obtain ⟨hpow, hcad, hl, hfin⟩ := h
  have hgate := switchTaggedLive_of_firstRetainedRawSplit (α := α) one_pos hbR hm.1.le
    (e n) (d w) he.1.2 hpow he.2
  obtain ⟨hleft, hright⟩ := hwgood hgate
  have Hm := firstRetainedRawSplit_lt_switchMasses (α := α) one_pos hbR (H w) he.2
  rw [Real.toNNReal_of_nonneg (hbR.trans Hm.1).le] at hleft
  rw [Real.toNNReal_of_nonneg (hbR.trans Hm.2).le] at hright
  let a := (jumpCut (e n) (d w).1.1).toNNReal
  have ha : (a : ℝ≥0∞) < (d w).2 := by
    change ((jumpCut (e n) (d w).1.1).toNNReal : ℝ≥0∞) < (d w).2
    exact (ENNReal.coe_toNNReal (ne_top_of_lt he.1.2)).trans_lt he.1.2
  have hr : FirstRetainedRawSplit 1 b a (d w).1.1 :=
    (firstRetainedRawSplit_driverPrefix_iff _ _ _ _).mp he.2
  have hs := first_watch_of_firstRetainedRawSplit (α := α) (d w).1 ha hr
  have hage : switchAge α 1 (H w) = eventTime α 1 (ξ w []) a :=
    switchAge_jumpCutHistory α 1 (e n) (d w).1
  have hs' : WatchRetainedSplit b b (g w) (switchAge α 1 (H w)) ∧
      ∀ t < switchAge α 1 (H w), ¬ WatchRetainedSplit b b (g w) t := by
    rw [hage]
    exact hs
  have heq := rawSwitchJoinedPath_eq_cellBinaryReadout (drivingArray hξ w) D₀ (e n)
    one_pos hbR hm.1.le hv D he.1.2 hpow hcad (fun j => (hξ.isDriver [j]).zero w)
    hl hfin hs'.1 hs'.2 hleft hright
  rw [ite_eq_left hgate, heq]
  rfl

/-- The area-weighted tests may be integrated over the no-split freeze
and all selected first-split codes of one cell driver. -/
theorem lintegral_eq_freeze_add_rawSplitSum
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α b : ℝ} (hb : 0 < b) (F : Ω → ℝ≥0∞) :
    let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let τ (w : Ω) := upperPassage (-Real.log b) (fun t => -ξ w t)
    let E₀ := {w | τ w < ζ w ∧ FreezeNoRawSplit b (τ w, driverPrefix (τ w).toNNReal (d w).1)}
    let E (n : ℕ) := {w | RawSplitCodeEvent b e n (d w)}
    (∀ᵐ w ∂μ, τ w < ζ w ∧ IsCadlag (cellProcess α 1 (ξ w) (ζ w)) ∧
      RegularWatchCutoff b (cellProcess α 1 (ξ w) (ζ w))) →
    (∫⁻ w, F w ∂μ) = (∫⁻ w in E₀, F w ∂μ) + ∑' n, ∫⁻ w in E n, F w ∂μ := by
  intro d τ E₀ E h
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hE (n : ℕ) : MeasurableSet (E n) := hd (measurableSet_rawSplitCodeEvent hb e n)
  have hdis : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hne => Set.disjoint_left.mpr
    fun _ hi hj => hne (rawSplitCodeEvent_unique hi hj)
  have hdis₀ : Disjoint E₀ (⋃ n, E n) := Set.disjoint_left.mpr (fun w h₀ h₁ => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h₁
    exact not_freezeNoRawSplit_of_rawSplitCodeEvent hn hb h₀.1 h₀.2)
  have hcover : (univ : Set Ω) =ᵐ[μ] E₀ ∪ ⋃ n, E n := by
    filter_upwards [h] with w ⟨hw, hcad, hreg⟩
    apply propext
    refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
    by_cases h : ∃ n, RawSplitCodeEvent b e n (d w)
    · exact Or.inr (mem_iUnion.mpr h)
    · exact Or.inl ⟨hw, (freeze_or_rawSplitCodeEvent hξ e he w hb hcad hreg hw).mpr h⟩
  calc
    _ = ∫⁻ w in (univ : Set Ω), F w ∂μ := by rw [Measure.restrict_univ]
    _ = ∫⁻ w in (E₀ ∪ ⋃ n, E n), F w ∂μ := setLIntegral_congr hcover
    _ = _ := by rw [lintegral_union (MeasurableSet.iUnion hE) hdis₀, lintegral_iUnion hE hdis]

theorem switchBirthSize_eq_rawMassDrop_of_pos
    {α : ℝ} (H : ℝ≥0 × DLoc) (h : 0 < rawMassDrop 1 H.2.1 H.1) :
    switchBirthSize α one_pos H = rawMassDrop 1 H.2.1 H.1 := by
  let s := switchAge α 1 H
  let g := cellProcess α 1 H.2.1 ⊤
  have hc : IsCadlag (fun t => g (min t s)) := (switchPrefix α one_pos H).2
  have hdrop : rawMassDrop 1 H.2.1 H.1 = drop g s :=
    rawMassDrop_eq_drop_eventTime H.2.2 one_pos ENNReal.coe_lt_top
  have hpos : 0 < g s := by
    change 0 < cellProcess α 1 H.2.1 ⊤ (eventTime α 1 H.2.1 H.1)
    rw [cellProcess_eventTime H.2.2 one_pos ENNReal.coe_lt_top]
    exact mul_pos one_pos (Real.exp_pos _)
  have hdp : 0 < drop g s := hdrop ▸ h
  have he : g s < Function.leftLim g s := sub_pos.mp hdp
  change negJump (fun t => g (min t s)) s = _
  rw [negJump_stop hc, ite_eq_left le_rfl, negJump, ite_eq_left ⟨hpos, he⟩]
  exact hdrop.symm

/-- At every selected split, both ratios passed to the child induction
hypotheses belong to the good deterministic cutoff set. -/
theorem ae_rawSplit_inheritedCutoffs_mem
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {α b : ℝ} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    {B : Set ℝ} (hB : B.Countable) :
    let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | RawSplitCodeEvent b e n (d w)}
    ∀ᵐ w ∂μ.restrict E,
      b / switchMass 1 (H w) ∈ Ioo (0 : ℝ) 1 \ B ∧
        b / switchBirthSize α one_pos (H w) ∈ Ioo (0 : ℝ) 1 \ B := by
  intro d H E
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := hd (measurableSet_rawSplitCodeEvent hb e n)
  have hlive (w : Ω) (hw : w ∈ E) : jumpCut (e n) (ξ w) < ζ w := hw.1.2
  have havoid := ae_of_ae_map hH.aemeasurable
    (ae_stoppedHistory_inherited_cutoff_avoid hξ (e n) hE hlive one_pos hb hB)
  filter_upwards [ae_restrict_mem hE, havoid] with w hw h
  have Hm := firstRetainedRawSplit_lt_switchMasses (α := α) one_pos hb (H w) hw.2
  have hdroppos : 0 < rawMassDrop 1 (H w).2.1 (H w).1 := hb.trans hw.2.1
  let A := stoppedHistoryMark (H w)
  have hneg : A.2 < 0 := by
    change (H w).2.1 (H w).1 - Function.leftLim (H w).2.1 (H w).1 < 0
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mp
    have H := hdroppos
    rwa [rawMassDrop, one_mul, sub_pos] at H
  have Hmass : (1 : ℝ) * Real.exp A.1 * Real.exp A.2 = switchMass 1 (H w) := by
    change 1 * Real.exp (Function.leftLim (H w).2.1 (H w).1) *
        Real.exp ((H w).2.1 (H w).1 - Function.leftLim (H w).2.1 (H w).1) =
      1 * Real.exp ((H w).2.1 (H w).1)
    rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
  have Hbirth : (1 : ℝ) * Real.exp A.1 - (1 * Real.exp A.1 * Real.exp A.2) =
      switchBirthSize α one_pos (H w) := by
    rw [Hmass, switchBirthSize_eq_rawMassDrop_of_pos _ hdroppos]
    simp only [rawMassDrop, switchMass, one_mul]
    rfl
  have havoid' := h hneg
  rw [Hmass] at havoid'
  have Hb' : 1 * Real.exp A.1 - switchMass 1 (H w) = switchBirthSize α one_pos (H w) :=
    Hmass ▸ Hbirth
  rw [Hb'] at havoid'
  exact ⟨⟨⟨div_pos hb (hb.trans Hm.1), (div_lt_one (hb.trans Hm.1)).mpr Hm.1⟩, havoid'.1⟩,
    ⟨⟨div_pos hb (hb.trans Hm.2), (div_lt_one (hb.trans Hm.2)).mpr Hm.2⟩, havoid'.2⟩⟩


end GrowthFragmentationMartingales.T68P
