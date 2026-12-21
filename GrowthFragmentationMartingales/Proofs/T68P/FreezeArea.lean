/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.MarkedRestart
public import GrowthFragmentationMartingales.Proofs.P22.DriverRestart
public import GrowthFragmentationMartingales.Proofs.T68P.AreaRoot
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime

/-!
Project the post-freeze contribution to intrinsic area onto a stopped driver
history. The strong Markov property gives the fresh remaining driver, whose
lower-root jump sum has mean one.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open LampertiPath
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N17 T68R

private def forgetDriverCarrier (z : KilledDriver) : Path × ℝ≥0∞ := (z.1.1, z.2)

private theorem measurable_forgetDriverCarrier : Measurable forgetDriverCarrier :=
  ((measurable_pi_iff.mpr DLoc.measurable_eval).comp measurable_fst).prodMk measurable_snd

private theorem map_forgetDriverCarrier_injective :
    Function.Injective (fun M : Measure KilledDriver => M.map forgetDriverCarrier) := by
  intro M N he
  ext S hS
  have hle : (inferInstance : MeasurableSpace KilledDriver) ≤
      (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap forgetDriverCarrier := by
    change (inferInstance : MeasurableSpace DLoc).prod (inferInstance : MeasurableSpace ℝ≥0∞) ≤
      ((inferInstance : MeasurableSpace Path).prod (inferInstance : MeasurableSpace ℝ≥0∞)).comap
        (Prod.map (fun d : DLoc => d.1) id)
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
    exact sup_le_sup_right (MeasurableSpace.comap_mono N6.dloc_le_comap) _
  obtain ⟨T, hT, rfl⟩ := hle S hS
  simpa only [Measure.map_apply measurable_forgetDriverCarrier hT] using
    congrArg (fun P : Measure (Path × ℝ≥0∞) => P T) he

/-- On the live part of a stopped history the residual driver has the
ordinary law, independently of the history. -/
theorem map_stoppedHistory_restart
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (hτ : Measurable τ) {H : Ω → B} (hH : Measurable H)
    (hstop : ∀ S : Set B, MeasurableSet S → BeforeCut ξ τ (H ⁻¹' S)) :
    let E := {w | τ w < ζ w}
    let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let R (w : Ω) : KilledDriver :=
      (DLoc.shift (τ w).toNNReal (d w).1, ζ w - ((τ w).toNNReal : ℝ≥0∞))
    (μ.restrict E).map (fun w => (H w, R w)) =
      ((μ.restrict E).map H).prod (μ.map d) := by
  intro E d R
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hR : Measurable R :=
    (DLoc.measurable_shift.comp (hτ.ennreal_toNNReal.prodMk hd.fst)).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp hτ.ennreal_toNNReal))
  have hE : MeasurableSet E := measurableSet_lt hτ hξ.measurable_lifetime
  apply Measure.ext_prod
  intro S T hS hT
  let A := H ⁻¹' S
  have hA : MeasurableSet A := hH hS
  have hfactor : (μ.restrict (A ∩ E)).map R = μ (A ∩ E) • μ.map d := by
    apply map_forgetDriverCarrier_injective
    change ((μ.restrict (A ∩ E)).map R).map forgetDriverCarrier =
      (μ (A ∩ E) • μ.map d).map forgetDriverCarrier
    rw [Measure.map_map measurable_forgetDriverCarrier hR,
      Measure.map_smul _ measurable_forgetDriverCarrier.aemeasurable,
      Measure.map_map measurable_forgetDriverCarrier hd]
    exact map_driverRestart_stopped hξ hτ hA (hstop S hS)
  rw [Measure.map_apply (hH.prodMk hR) (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hH hS, Measure.restrict_apply hA]
  have H' := congrArg (fun m : Measure KilledDriver => m T) hfactor
  rw [Measure.map_apply hR hT, Measure.restrict_apply (hR hT), Measure.smul_apply, smul_eq_mul] at H'
  rw [Measure.restrict_apply ((hH.prodMk hR) (hS.prod hT))]
  change μ ((A ∩ R ⁻¹' T) ∩ E) = _
  exact (congrArg μ (by ac_rfl : (A ∩ R ⁻¹' T) ∩ E = R ⁻¹' T ∩ (A ∩ E))).trans H'

/-- At a stopped live driver history, replacing the strictly future jump
sum by the surviving mass to the lower-root power preserves each
nonnegative test of that history. -/
theorem setLIntegral_driverJumpTail_mul_stopped
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (hτ : Measurable τ) {H : Ω → B} (hH : Measurable H)
    (hstop : ∀ S : Set B, MeasurableSet S → BeforeCut ξ τ (H ⁻¹' S))
    {m : B → ℝ} (hm : Measurable m)
    (hval : ∀ w, τ w < ζ w → m (H w) = ξ w (τ w).toNNReal)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : B → ℝ≥0∞} (hF : Measurable F) :
    let E := {w | τ w < ζ w}
    (∫⁻ w in E, F (H w) * driverJumpTail q (ξ w) (ζ w) (τ w).toNNReal ∂μ) =
      ∫⁻ w in E, F (H w) * ENNReal.ofReal (Real.exp (q * m (H w))) ∂μ := by
  intro E
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  let R (w : Ω) : KilledDriver :=
    (DLoc.shift (τ w).toNNReal (d w).1, ζ w - ((τ w).toNNReal : ℝ≥0∞))
  let J (z : KilledDriver) := driverJumpPowerSum q z.1.1 z.2 ⊤
  let G (z : B) := F z * ENNReal.ofReal (Real.exp (q * m z))
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hR : Measurable R :=
    (DLoc.measurable_shift.comp (hτ.ennreal_toNNReal.prodMk hd.fst)).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp hτ.ennreal_toNNReal))
  have hJ : Measurable J := (measurable_driverJumpPowerSum q ⊤).comp measurable_swap
  have hG : Measurable G := hF.mul ((measurable_const.mul hm).exp.ennreal_ofReal)
  have hE : MeasurableSet E := measurableSet_lt hτ hξ.measurable_lifetime
  have hmean : (∫⁻ u, J u ∂μ.map d) = 1 :=
    (lintegral_map hJ hd).trans (lintegral_driverJumpPowerSum_top hξ hq hneg)
  calc
    _ = ∫⁻ w in E, G (H w) * J (R w) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hE] with w hw
      have hh := driverJumpTail_shift q (N4.driverPath hξ w) (ζ w) (τ w).toNNReal
      change driverJumpTail q (ξ w) (ζ w) (τ w).toNNReal =
        ENNReal.ofReal (Real.exp (q * ξ w (τ w).toNNReal)) * J (R w) at hh
      rw [hh, ← hval w hw]
      dsimp only [G]
      rw [mul_assoc]
    _ = ∫⁻ z : B × KilledDriver, G z.1 * J z.2 ∂((μ.restrict E).map (fun w => (H w, R w))) :=
      (lintegral_map ((hG.comp measurable_fst).mul (hJ.comp measurable_snd)) (hH.prodMk hR)).symm
    _ = _ := by
      rw [map_stoppedHistory_restart hξ hτ hH hstop, lintegral_prod_mul hG.aemeasurable hJ.aemeasurable,
        hmean, mul_one, lintegral_map hG hH]

/-- Driver history held constant after the first strict lower passage.
Reflection is used to express the passage time. -/
@[expose] noncomputable def lowerPassageHistory (a : ℝ) (y : DLoc) : ℝ≥0∞ × DLoc :=
  let τ := upperPassage (-a) (fun t => -y.1 t)
  (τ, driverPrefix τ.toNNReal y)

theorem measurable_lowerPassageHistory (a : ℝ) : Measurable (lowerPassageHistory a) := by
  let τ (y : DLoc) := upperPassage (-a) (fun t => -y.1 t)
  have hτ : Measurable τ := measurable_upperPassage measurable_const
    (fun t => (DLoc.measurable_eval t).neg) (fun y => y.2.continuous_comp continuous_neg)
  have hpath (t : ℝ≥0) : Measurable (fun y : DLoc => y.1 (min t (τ y).toNNReal)) :=
    DLoc.measurable_eval₂.comp (measurable_id.prodMk (measurable_const.min hτ.ennreal_toNNReal))
  refine hτ.prodMk ?_
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (hpath t).comap_le

private theorem prefix_measurable_past
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap (driverPast ξ a)]
      (fun w => driverPrefix a (N4.driverPath hξ w)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro s
  rw [MeasurableSpace.comap_comp]
  let r : Iic a := ⟨min s a, min_le_right _ _⟩
  change MeasurableSpace.comap ((fun f : Iic a → ℝ => f r) ∘ driverPast ξ a) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le

theorem beforeCut_lowerPassageHistory
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (a : ℝ)
    {S : Set (ℝ≥0∞ × DLoc)} (hS : MeasurableSet S) :
    BeforeCut ξ (fun w => (lowerPassageHistory a (N4.driverPath hξ w)).1)
      ((fun w => lowerPassageHistory a (N4.driverPath hξ w)) ⁻¹' S) := by
  intro b
  let H (w : Ω) := lowerPassageHistory a (N4.driverPath hξ w)
  let C : Set (Iic b → ℝ) := ⋃ q : {q : ℚ // Real.toNNReal q < b},
    {p | -a < -p ⟨Real.toNNReal q.val, q.property.le⟩}
  have hC : MeasurableSet C :=
    MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (measurable_pi_apply _).neg
  have hc : {w | (H w).1 < (b : ℝ≥0∞)} = driverPast ξ b ⁻¹' C := by
    ext w
    change upperPassage (-a) (fun t => -ξ w t) < (b : ℝ≥0∞) ↔ _
    rw [upperPassage_lt_iff]
    simp only [C, mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨t, ht, hbt⟩
      obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((((hξ.cadlag w).continuous_comp continuous_neg).isRightContinuous t).tendsto
          (Ioi_mem_nhds hbt))
      obtain ⟨q, _, hqt, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp
        (lt_min ht htu)
      exact ⟨q, hqu.trans_le (min_le_left _ _), hu ⟨hqt, hqu.trans_le (min_le_right _ _)⟩⟩
    · rintro ⟨q, hq, hv⟩
      exact ⟨Real.toNNReal q, hq, hv⟩
  let f (w : Ω) : DLoc := driverPrefix b (N4.driverPath hξ w)
  let m := (inferInstance : MeasurableSpace (Iic b → ℝ)).comap (driverPast ξ b)
  have hf : Measurable[m] f := @prefix_measurable_past Ω mΩ μ c ξ ζ hξ b
  have hm : Measurable[m] (fun w => lowerPassageHistory a (f w)) :=
    (measurable_lowerPassageHistory a).comp (show Measurable[m] f from hf)
  obtain ⟨D, hD, hDe⟩ := (show MeasurableSet[m] ((fun w => lowerPassageHistory a (f w)) ⁻¹' S)
    from by
      exact hm hS)
  refine ⟨D ∩ C, hD.inter hC, ?_⟩
  rw [preimage_inter, ← hc, hDe]
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  have hhistory (ht : (H w).1 < (b : ℝ≥0∞)) : lowerPassageHistory a (f w) = H w := by
    have hu : EqOn (fun t => -ξ w t) (fun t => -(f w).1 t) (Iic b) := by
      intro t ht
      change -ξ w t = -ξ w (min t b)
      rw [min_eq_left (show t ≤ b from ht)]
    have hτ := upperPassage_eq_of_eqOn_before hu ht
    refine Prod.ext hτ ?_
    apply Subtype.ext
    funext t
    change ξ w (min (min t (lowerPassageHistory a (f w)).1.toNNReal) b) =
      ξ w (min t (H w).1.toNNReal)
    have hle : (H w).1.toNNReal ≤ b := by
      simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top ht.le
    rw [show (lowerPassageHistory a (f w)).1 = (H w).1 from hτ,
      min_eq_left ((min_le_right _ _).trans hle)]
  exact and_congr_left fun ht => by rw [hhistory ht]

/-- On a live lower passage the stopped driver's jump powers and its
surviving mass give the projected weight for tests of the complete
passage history. -/
theorem setLIntegral_driverJumpPowerSum_mul_lowerPassageHistory
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (a : ℝ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) {F : ℝ≥0∞ × DLoc → ℝ≥0∞} (hF : Measurable F) :
    let H (w : Ω) := lowerPassageHistory a (N4.driverPath hξ w)
    let E := {w | (H w).1 < ζ w}
    (∫⁻ w in E, F (H w) * driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) =
      (∫⁻ w in E, F (H w) * driverJumpPowerSum q (ξ w) (ζ w) ((H w).1.toNNReal : ℝ≥0∞) ∂μ) +
        ∫⁻ w in E, F (H w) * ENNReal.ofReal (Real.exp (q * ξ w (H w).1.toNNReal)) ∂μ := by
  intro H E
  let τ (w : Ω) := (H w).1
  let z (p : ℝ≥0∞ × DLoc) := p.2.1 p.1.toNNReal
  have hH : Measurable H := (measurable_lowerPassageHistory a).comp (N4.measurable_driverPath hξ)
  have hτ : Measurable τ := hH.fst
  have hz (w : Ω) : z (H w) = ξ w (τ w).toNNReal := by
    change ξ w (min (τ w).toNNReal (τ w).toNNReal) = _
    rw [min_self]
  have hzm : Measurable z := DLoc.measurable_eval₂.comp
    (measurable_snd.prodMk measurable_fst.ennreal_toNNReal)
  have ht := setLIntegral_driverJumpTail_mul_stopped hξ hτ hH
    (fun _ hS => beforeCut_lowerPassageHistory hξ a hS) hzm (fun w _ => hz w) hq hneg hF
  have hshift : Measurable (fun w => DLoc.shift (τ w).toNNReal (N4.driverPath hξ w)) :=
    DLoc.measurable_shift.comp (hτ.ennreal_toNNReal.prodMk (N4.measurable_driverPath hξ))
  have htail : Measurable (fun w => F (H w) * driverJumpTail q (ξ w) (ζ w) (τ w).toNNReal) := by
    have he (w : Ω) : driverJumpTail q (ξ w) (ζ w) (τ w).toNNReal =
        ENNReal.ofReal (Real.exp (q * z (H w))) * driverJumpPowerSum q
          (DLoc.shift (τ w).toNNReal (N4.driverPath hξ w)).1 (ζ w - ((τ w).toNNReal : ℝ≥0∞)) ⊤ := by
      rw [hz]
      exact driverJumpTail_shift q (N4.driverPath hξ w) (ζ w) (τ w).toNNReal
    simp_rw [he]
    exact (hF.comp hH).mul ((((measurable_const.mul (hzm.comp hH)).exp.ennreal_ofReal).mul
      ((measurable_driverJumpPowerSum q ⊤).comp
        ((hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp hτ.ennreal_toNNReal)).prodMk
          hshift))))
  have he (w : Ω) := driverJumpPowerSum_split q (ξ w) (ζ w) (τ w).toNNReal
  simp_rw [he, mul_add]
  rw [lintegral_add_right _ htail]
  simp_rw [hz] at ht
  exact congrArg (_ + ·) ht

/-- A live strict passage of the driver gives the cutoff time on the Lamperti clock. -/
theorem watchFreezeTime_eq_lowerPassage_eventTime
    {α b : ℝ} (hb : 0 < b) (y : DLoc) (ζ : ℝ≥0∞) :
    let τ := upperPassage (-Real.log b) (fun t => -y.1 t)
    let X := cellProcess α 1 y.1 ζ
    IsCadlag X → RegularWatchCutoff b X → τ < ζ →
    watchFreezeTime b X = (eventTime α 1 y.1 τ.toNNReal : ℝ≥0∞) := by
  intro τ X hc hreg hlive
  let a := τ.toNNReal
  let s := eventTime α 1 y.1 a
  have ha : (a : ℝ≥0∞) = τ := ENNReal.coe_toNNReal (ne_top_of_lt hlive)
  have hs : X s = Real.exp (y.1 a) := by
    change cellProcess α 1 y.1 ζ (eventTime α 1 y.1 a) = _
    rw [cellProcess_eventTime y.2 one_pos (ha.symm ▸ hlive), one_mul]
  have hmass : X s ≤ b := by
    have H := level_le_at_upperPassage (a := -Real.log b)
      (y.2.continuous_comp continuous_neg) (hlive.trans_le le_top)
    change -Real.log b ≤ -y.1 a at H
    rw [hs, ← Real.exp_log hb]
    exact Real.exp_le_exp.mpr (neg_le_neg_iff.mp H)
  refine (watchFreezeTime_le_of_le hmass).antisymm (le_of_not_gt fun h => ?_)
  obtain ⟨t, hts, ht⟩ := strict_undershoot_after_watchFreezeTime hc hreg.1 h
  have hspos : 0 < X s := hs.symm ▸ Real.exp_pos _
  have hs' : ((clockScale α 1 * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y.1 ζ :=
    (cellProcess_pos_iff y.2 one_pos s).mp hspos
  have htl : ((clockScale α 1 * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y.1 ζ :=
    (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hts.le zero_le)).trans_lt hs'
  let r := inverseClock (-α) y.1 (clockScale α 1 * t)
  have hr : r < a := (eventTime_strictMono y.2 one_pos).lt_iff_lt.mp
    ((eventTime_inverseClock y.2 one_pos htl).trans_lt hts)
  change cellProcess α 1 y.1 ζ t < b at ht
  rw [cellProcess_eq_inverse y.2 one_pos, ite_eq_left htl, one_mul, ← Real.exp_log hb,
    Real.exp_lt_exp] at ht
  have H := le_level_before_upperPassage (a := -Real.log b) (y := fun t => -y.1 t)
    (show (r : ℝ≥0∞) < τ from ha ▸ ENNReal.coe_lt_coe.mpr hr)
  exact (neg_le_neg_iff.mp H).not_gt ht

/-- The jump power sum at an event time is the driver sum up to the corresponding time. -/
theorem jumpPowerSum_at_driver_time
    {α q : ℝ} (y : DLoc) (ζ : ℝ≥0∞) (a : ℝ≥0) :
    jumpPowerSum (cellProcess α 1 y.1 ζ) q (eventTime α 1 y.1 a : ℝ≥0∞) =
      driverJumpPowerSum q y.1 ζ (a : ℝ≥0∞) := by
  rw [jumpPowerSum_eq_driver y.2 (x := 1) one_pos]
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul, driverJumpPowerSum,
    ENNReal.coe_le_coe, (eventTime_strictMono y.2 (x := 1) (α := α) one_pos).le_iff_le]

/-- Resolve the sum up to a live freeze into its strict prefix and its endpoint jump. -/
theorem jumpPowerSum_freeze_prefix_and_endpoint
    {q b : ℝ} {X : Path} (hX : IsCadlag X) {s : ℝ≥0}
    (hs : 0 < s) (hfreeze : watchFreezeTime b X = (s : ℝ≥0∞)) (hpos : 0 < X s) :
    jumpPowerSum X q (s : ℝ≥0∞) =
      (∑' t : {t : ℝ≥0 // t < s ∧ 0 < negJump X t}, ENNReal.ofReal (negJump X t ^ q)) +
        N20.birthWeight q (drop X s) := by
  classical
  have hb : b ≤ Function.leftLim X s := by
    let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    have hmem : ∀ᶠ t in 𝓝[<] s, t ∈ Iio s := self_mem_nhdsWithin
    refine ge_of_tendsto (hX.tendsto_nhdsLT_leftLim s) (hmem.mono fun t ht => ?_)
    exact le_of_not_gt fun H => (ENNReal.coe_lt_coe.mpr (show t < s from ht)).not_ge
      (hfreeze.symm.trans_le (watchFreezeTime_le_of_le H.le))
  have hsle := (watchFreezeTime_attained hX.isRightContinuous hfreeze).trans hb
  have hdrop : negJump X s = drop X s := by
    rcases hsle.eq_or_lt with he | h
    · simp [negJump, drop, he]
    · simp [negJump, drop, h, hpos]
  let g (t : ℝ≥0) : ℝ≥0∞ := if 0 < t ∧ (t : ℝ≥0∞) ≤ (s : ℝ≥0∞) ∧ 0 < negJump X t then
    ENNReal.ofReal (negJump X t ^ q) else 0
  change (∑' t, g t) = _
  rw [ENNReal.tsum_eq_add_tsum_ite s, add_comm]
  have hhead : g s = N20.birthWeight q (drop X s) := by simp [g, hs, hdrop, N20.birthWeight]
  rw [hhead]
  congr 1
  let S := {t : ℝ≥0 | t < s ∧ 0 < negJump X t}
  refine Eq.trans ?_ (tsum_subtype S (fun t => ENNReal.ofReal (negJump X t ^ q))).symm
  apply tsum_congr
  intro t
  rcases lt_trichotomy t s with h | rfl | h
  · rcases eq_or_ne t 0 with rfl | ht
    · simp [g, S, N6.negJump_zero]
    · simp [g, S, Set.indicator, h, h.ne, h.le, pos_of_ne_zero ht]
  · simp [S]
  · simp [g, S, h.ne', h.not_ge, h.not_gt]

/-- Project the full driver jump sum onto a regular live freeze history. The freeze contribution consists of the strict prefix, the endpoint jump and the remaining mass. -/
theorem setLIntegral_freeze_jumpPowerProjection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {α q b : ℝ} (hb : 0 < b) (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) {F : ℝ≥0∞ × DLoc → ℝ≥0∞} (hF : Measurable F) :
    let H (w : Ω) := lowerPassageHistory (Real.log b) (N4.driverPath hξ w)
    let E := {w | (H w).1 < ζ w}
    let X (w : Ω) := cellProcess α 1 (ξ w) (ζ w)
    let s (w : Ω) := eventTime α 1 (ξ w) (H w).1.toNNReal
    (∀ᵐ w ∂μ.restrict E, IsCadlag (X w) ∧ RegularWatchCutoff b (X w) ∧ 0 < s w) →
    (∫⁻ w in E, F (H w) * driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) =
      (∫⁻ w in E, F (H w) *
        ((∑' t : {t : ℝ≥0 // t < s w ∧ 0 < negJump (X w) t},
          ENNReal.ofReal (negJump (X w) t ^ q)) + N20.birthWeight q (drop (X w) (s w))) ∂μ) +
        ∫⁻ w in E, F (H w) * N20.birthWeight q (X w (s w)) ∂μ := by
  intro H E X s hreg
  have hH : Measurable H := (measurable_lowerPassageHistory (Real.log b)).comp (N4.measurable_driverPath hξ)
  have hE : MeasurableSet E := measurableSet_lt hH.fst hξ.measurable_lifetime
  have ht := setLIntegral_driverJumpPowerSum_mul_lowerPassageHistory hξ (Real.log b) hq hneg hF
  refine ht.trans (congrArg₂ (· + ·) (lintegral_congr_ae ?_) (lintegral_congr_ae ?_))
  · filter_upwards [hreg, ae_restrict_mem hE] with w ⟨hc, hr, hs⟩ hw
    have hτ' : (H w).1 = upperPassage (-Real.log b) (fun t => -ξ w t) := rfl
    have he : watchFreezeTime b (X w) = (s w : ℝ≥0∞) := by
      have hh := watchFreezeTime_eq_lowerPassage_eventTime (α := α) hb (N4.driverPath hξ w) (ζ w)
        hc hr (hτ'.symm ▸ hw)
      change watchFreezeTime b (X w) = (eventTime α 1 (ξ w)
        (upperPassage (-Real.log b) (fun t => -ξ w t)).toNNReal : ℝ≥0∞) at hh
      rw [← hτ'] at hh
      exact hh
    have hm : X w (s w) = Real.exp (ξ w (H w).1.toNNReal) := by
      change cellProcess α 1 (ξ w) (ζ w) (eventTime α 1 (ξ w) (H w).1.toNNReal) = _
      rw [cellProcess_eventTime (hξ.cadlag w) one_pos ((ENNReal.coe_toNNReal (ne_top_of_lt hw)).trans_lt hw),
        one_mul]
    have hj : jumpPowerSum (X w) q (s w : ℝ≥0∞) =
        driverJumpPowerSum q (ξ w) (ζ w) ((H w).1.toNNReal : ℝ≥0∞) :=
      jumpPowerSum_at_driver_time (α := α) (q := q) (N4.driverPath hξ w) (ζ w) (H w).1.toNNReal
    change F (H w) * driverJumpPowerSum q (ξ w) (ζ w) ((H w).1.toNNReal : ℝ≥0∞) = _
    rw [← hj,
      jumpPowerSum_freeze_prefix_and_endpoint hc hs he (hm.symm ▸ Real.exp_pos _)]
  · filter_upwards [ae_restrict_mem hE] with w hw
    have hm : X w (s w) = Real.exp (ξ w (H w).1.toNNReal) := by
      change cellProcess α 1 (ξ w) (ζ w) (eventTime α 1 (ξ w) (H w).1.toNNReal) = _
      rw [cellProcess_eventTime (hξ.cadlag w) one_pos ((ENNReal.coe_toNNReal (ne_top_of_lt hw)).trans_lt hw),
        one_mul]
    rw [hm, N20.birthWeight, ite_eq_left (Real.exp_pos _), ← Real.exp_mul, mul_comm q]

end GrowthFragmentationMartingales.T68P
