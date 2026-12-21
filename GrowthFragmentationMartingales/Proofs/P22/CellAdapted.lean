/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations (lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (jumpMeasure jumpTimes signedJump measurable_jumpMeasure
  lintegral_jumpMeasure exists_measurable_cadlag_version)

namespace GrowthFragmentationMartingales.N5

open Classical

theorem cellProcess_pos_iff {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    (hx : 0 < x) (t : ℝ≥0) :
    0 < cellProcess α x y ζ t ↔
      ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
  rw [cellProcess_eq_inverse hy hx]
  split_ifs with h
  · exact iff_of_true (mul_pos hx (Real.exp_pos _)) h
  · exact iff_of_false (lt_irrefl _) h

/-- A cell prefix stopped while alive is càdlàg. -/
theorem isCadlag_cellProcess_stop {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y ζ t) :
    IsCadlag (fun s => cellProcess α x y ζ (min s t)) := by
  let d := clockScale α x
  let u (s : ℝ≥0) := d * min s t
  let q (s : ℝ≥0) := inverseClock (-α) y (u s)
  have ht' := (cellProcess_pos_iff hy hx t).mp ht
  have hu (s : ℝ≥0) : (u s : ℝ≥0∞) < lampertiTotal α y ζ := by
    have hh : u s ≤ d * t := by unfold u; gcongr; exact min_le_right _ _
    exact (ENNReal.coe_le_coe.mpr hh).trans_lt ht'
  have huL (s : ℝ≥0) : (u s : ℝ≥0∞) < lifetime (-α) y := inverseClock_lt_lifetime hy (hu s)
  have hc : Continuous q := by
    have hcont : Continuous u := by unfold u; fun_prop
    exact (continuousOn_inverseClock hy).comp_continuous hcont huL
  have hlt {a b : ℝ≥0} (hab : a < b) (ha : a < t) : q a < q b := by
    apply strictMonoOn_inverseClock hy (huL a) (huL b)
    exact mul_lt_mul_of_pos_left (by rw [min_eq_left ha.le]; exact lt_min hab ha) (clockScale_pos hx)
  have hconst {a b : ℝ≥0} (ha : t ≤ a) (hb : t ≤ b) : q a = q b := by
    simp [q, u, min_eq_right ha, min_eq_right hb]
  have he (s : ℝ≥0) : cellProcess α x y ζ (min s t) = x * Real.exp (y (q s)) := by
    rw [cellProcess_eq_inverse hy hx, ite_eq_left (hu s)]
  simp_rw [he]
  refine IsCadlag.continuous_comp (g := fun z : ℝ => x * Real.exp z) ?_
    (continuous_const.mul Real.continuous_exp)
  constructor
  · intro s
    by_cases hs : s < t
    · exact (hy.isRightContinuous (q s)).comp hc.continuousAt.continuousWithinAt
        (fun _ hr => hlt hr hs)
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact congrArg y (hconst (le_of_not_gt hs) ((le_of_not_gt hs).trans hr.le))
  · intro s
    by_cases hs : s ≤ t
    · refine ⟨Function.leftLim y (q s), (hy.tendsto_nhdsLT_leftLim _).comp ?_⟩
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hlt hr (hr.trans_le hs)
    · have hst : t < s := lt_of_not_ge hs
      refine ⟨y (q s), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with r hr
      exact congrArg y (hconst hst.le hr.le)

private theorem jumpPowerSum_eq_marked (f : DLoc) (q : ℝ) (t : ℝ≥0) :
    jumpPowerSum f.1 q t =
      ∫⁻ p, (if p.1 ≤ t ∧ 0 < p.2.1 + p.2.2 ∧ p.2.2 < 0 then
        ENNReal.ofReal ((-p.2.2) ^ q) else 0) ∂jumpMeasure f := by
  let H (p : ℝ≥0 × ℝ × ℝ) := if p.1 ≤ t ∧ 0 < p.2.1 + p.2.2 ∧ p.2.2 < 0 then
    ENNReal.ofReal ((-p.2.2) ^ q) else 0
  have hM : Measurable H := by
    refine Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_snd.fst.add measurable_snd.snd)).inter
        (measurableSet_lt measurable_snd.snd measurable_const))) ?_ measurable_const
    fun_prop
  rw [lintegral_jumpMeasure f hM]
  let g (s : ℝ≥0) := if 0 < s ∧ (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) ∧ 0 < negJump f.1 s then
    ENNReal.ofReal (negJump f.1 s ^ q) else 0
  change (∑' s, g s) = _
  have hsub : (∑' s, g s) = ∑' s : jumpTimes f.1, g s.1 := by
    rw [tsum_subtype (jumpTimes f.1) g]
    apply tsum_congr
    intro s
    by_cases h : s ∈ jumpTimes f.1
    · simp [h]
    · have hn : g s = 0 := by
        unfold g
        split_ifs with hs
        · exfalso
          apply h
          refine ⟨hs.1, ?_⟩
          have hp := hs.2.2
          unfold negJump at hp
          split_ifs at hp with ht
          · exact sub_ne_zero.mpr ht.2.ne
          · exact ((lt_irrefl _) hp).elim
        · rfl
      simp [hn, h]
  rw [hsub]
  apply tsum_congr
  intro s
  have hs : 0 < s.1 := s.2.1
  have hsum : Function.leftLim f.1 s.1 + signedJump f.1 s.1 = f.1 s.1 := by
    unfold signedJump
    ring
  simp only [g, ENNReal.coe_le_coe, hs, true_and, H, hsum]
  by_cases hh : 0 < f.1 s.1 ∧ f.1 s.1 < Function.leftLim f.1 s.1
  · rw [negJump, ite_eq_left hh]
    have hpos : 0 < Function.leftLim f.1 s.1 - f.1 s.1 := sub_pos.mpr hh.2
    have he : -signedJump f.1 s.1 = Function.leftLim f.1 s.1 - f.1 s.1 := by
      unfold signedJump
      ring
    have hsneg : signedJump f.1 s.1 < 0 := sub_neg.mpr hh.2
    simp only [hpos, and_true, hh.1, hsneg, he]
  · have hh' : ¬ (0 < f.1 s.1 ∧ signedJump f.1 s.1 < 0) := by
      simpa [signedJump] using hh
    simp [negJump, hh, hh']

private theorem measurable_jumpPowerSum_dloc (q : ℝ) (t : ℝ≥0) :
    Measurable (fun f : DLoc => jumpPowerSum f.1 q t) := by
  let H (p : ℝ≥0 × ℝ × ℝ) := if p.1 ≤ t ∧ 0 < p.2.1 + p.2.2 ∧ p.2.2 < 0 then
    ENNReal.ofReal ((-p.2.2) ^ q) else 0
  have he : (fun f : DLoc => jumpPowerSum f.1 q t) = fun f => ∫⁻ p, H p ∂jumpMeasure f :=
    funext fun f => jumpPowerSum_eq_marked f q t
  rw [he]
  refine (Measure.measurable_lintegral (f := H) ?_).comp measurable_jumpMeasure
  refine Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_snd.fst.add measurable_snd.snd)).inter
      (measurableSet_lt measurable_snd.snd measurable_const))) ?_ measurable_const
  fun_prop

theorem pathFiltration_eq_comap_prefix {Ω : Type*} (X : Ω → Path) (t : ℝ≥0) :
    pathFiltration X t = MeasurableSpace.comap (fun (w : Ω) (s : Iic t) => X w s.1) inferInstance := by
  apply le_antisymm
  · unfold pathFiltration
    refine iSup_le fun s => iSup_le fun hs => ?_
    let u : Iic t := ⟨s, hs⟩
    change MeasurableSpace.comap ((fun p : Iic t → ℝ => p u) ∘ fun w => fun r : Iic t => X w r.1)
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
  · let _ : MeasurableSpace Ω := pathFiltration X t
    have hm : Measurable (fun (w : Ω) (s : Iic t) => X w s.1) :=
      measurable_pi_iff.mpr fun s => Measurable.of_comap_le
        (le_iSup_of_le s.1 (le_iSup_of_le s.2 le_rfl))
    exact hm.comap_le

private theorem jumpPowerSum_stopped (X : Path) (s : ℝ≥0)
    (hX : IsCadlag (fun r => X (min r s))) (q : ℝ) :
    jumpPowerSum (fun r => X (min r s)) q s = jumpPowerSum X q s := by
  unfold jumpPowerSum
  apply tsum_congr
  intro r
  by_cases hr : 0 < r ∧ r ≤ s
  · have hr' : r ≤ s := hr.2
    have hlim : Function.leftLim X r = Function.leftLim (fun a => X (min a s)) r := by
      let _ : (𝓝[<] r).NeBot := nhdsWithin_Iio_neBot' ⟨0, hr.1⟩ le_rfl
      apply leftLim_eq_of_tendsto
      refine (hX.tendsto_nhdsLT_leftLim r).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have har : a < r := ha
      rw [min_eq_left (har.le.trans hr')]
    have he : negJump (fun a => X (min a s)) r = negJump X r := by
      unfold negJump
      simp only [min_eq_left hr', hlim]
    rw [he]
  · simp only [ENNReal.coe_le_coe]
    have hn (a : ℝ) : ¬ (0 < r ∧ r ≤ s ∧ 0 < a) := fun h => hr ⟨h.1, h.2.1⟩
    rw [ite_eq_right (hn _), ite_eq_right (hn _)]

variable {Ω : Type*} [MeasurableSpace Ω] {α x : ℝ} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

omit [MeasurableSpace Ω] in
theorem measurable_pathFiltration_eval (X : Ω → Path) {s t : ℝ≥0} (hs : s ≤ t) :
    Measurable[pathFiltration X t] (fun w => X w s) :=
  Measurable.of_comap_le (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

omit [MeasurableSpace Ω] in
private theorem measurable_alive_prefix_sum (hξ : ∀ w, IsCadlag (ξ w)) (hx : 0 < x)
    {s t : ℝ≥0} (hs : s ≤ t) (q : ℝ) :
    let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
    Measurable[pathFiltration X t] (fun w =>
      if 0 < X w s then jumpPowerSum (X w) q s else 0) := by
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let Y (w : Ω) (r : ℝ≥0) := if 0 < X w s then X w (min r s) else 0
  have hY (w : Ω) : IsCadlag (Y w) := by
    by_cases hw : 0 < X w s
    · simpa only [Y, ite_eq_left hw] using isCadlag_cellProcess_stop (hξ w) hx hw
    · simp only [Y, ite_eq_right hw]
      exact IsCadlag.const
  let Z (w : Ω) : DLoc := ⟨Y w, hY w⟩
  have hmZ : Measurable[pathFiltration X t] Z := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Z (⨆ r : ℝ≥0, MeasurableSpace.comap (DLoc.eval r) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro r
    rw [MeasurableSpace.comap_comp]
    have hYmeas : Measurable[pathFiltration X t] (fun w => Y w r) :=
      (measurable_pathFiltration_eval X ((min_le_right r s).trans hs)).ite
        (measurableSet_lt measurable_const (measurable_pathFiltration_eval X hs)) measurable_const
    exact hYmeas.comap_le
  have he (w : Ω) : (if 0 < X w s then jumpPowerSum (X w) q s else 0) =
      jumpPowerSum (Z w).1 q s := by
    by_cases hw : 0 < X w s
    · simpa only [Z, Y, ite_eq_left hw] using
        (jumpPowerSum_stopped (X w) s (isCadlag_cellProcess_stop (hξ w) hx hw) q).symm
    · simp [Z, Y, hw, jumpPowerSum, negJump]
  change Measurable[pathFiltration X t] (fun w => if 0 < X w s then jumpPowerSum (X w) q s else 0)
  simp_rw [he]
  exact (measurable_jumpPowerSum_dloc q s).comp hmZ

private theorem exists_live_rational {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y) (hx : 0 < x)
    {s t : ℝ≥0} (hs : 0 < cellProcess α x y ζ s) (ht : ¬ 0 < cellProcess α x y ζ t)
    (hst : s ≤ t) :
    ∃ r : ℚ, s ≤ min (Real.toNNReal (r : ℝ)) t ∧
      0 < cellProcess α x y ζ (min (Real.toNNReal (r : ℝ)) t) := by
  have hlt : s < t := hst.lt_of_ne (fun he => ht (he ▸ hs))
  let d := clockScale α x
  have hd : 0 < d := clockScale_pos hx
  have hs' := (cellProcess_pos_iff hy hx s).mp hs
  obtain ⟨v, hvs, hv⟩ := exists_between hs'
  have hvfin : v ≠ ⊤ := ne_top_of_lt hv
  let b := v.toNNReal / d
  have hb : d * b = v.toNNReal := mul_div_cancel₀ _ hd.ne'
  have hsb : s < b := by
    apply lt_of_mul_lt_mul_left (a := d) _ (zero_le : 0 ≤ d)
    rw [hb, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hvfin]
    exact hvs
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (lt_min hsb hlt))
  have hr0 : 0 ≤ (r : ℝ) := s.2.trans hr₁.le
  let r' := Real.toNNReal (r : ℝ)
  have hrs : s < r' := NNReal.coe_lt_coe.mp (by simpa [r', Real.coe_toNNReal _ hr0] using hr₁)
  have hrb : r' < min b t := NNReal.coe_lt_coe.mp
    (by simpa [r', Real.coe_toNNReal _ hr0] using hr₂)
  rw [lt_min_iff] at hrb
  refine ⟨r, le_min hrs.le hst, (cellProcess_pos_iff hy hx _).mpr ?_⟩
  change ((d * min r' t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ
  rw [min_eq_left hrb.2.le]
  have hmul := ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left hrb.1 hd)
  rw [hb, ENNReal.coe_toNNReal hvfin] at hmul
  exact hmul.trans hv

private theorem jumpPowerSum_dead_eq_iSup {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y) (hx : 0 < x)
    {t : ℝ≥0} (ht : ¬ 0 < cellProcess α x y ζ t) (q : ℝ) :
    let X := cellProcess α x y ζ
    jumpPowerSum X q t = ⨆ b : ℚ, if 0 < X (min (Real.toNNReal (b : ℝ)) t) then
      jumpPowerSum X q (min (Real.toNNReal (b : ℝ)) t) else 0 := by
  let X := cellProcess α x y ζ
  let r (b : ℚ) := min (Real.toNNReal (b : ℝ)) t
  let W (b : ℝ≥0) (s : ℝ≥0) := if 0 < s ∧ s ≤ b ∧ 0 < negJump X s then
    ENNReal.ofReal (negJump X s ^ q) else 0
  let F (b : ℚ) (s : ℝ≥0) := if 0 < X (r b) then W (r b) s else 0
  have hW : Monotone W := by
    intro a b hab s
    by_cases hs : 0 < s ∧ s ≤ a ∧ 0 < negJump X s
    · rw [show W a s = _ from ite_eq_left hs, show W b s = _ from
        ite_eq_left ⟨hs.1, hs.2.1.trans hab, hs.2.2⟩]
    · rw [show W a s = 0 from ite_eq_right hs]
      exact zero_le
  have hDir : Directed (· ≤ ·) F := by
    intro a b
    by_cases ha : 0 < X (r a)
    · by_cases hb : 0 < X (r b)
      · rcases le_total (r a) (r b) with h | h
        · exact ⟨b, fun s => by simpa [F, ha, hb] using hW h s, le_rfl⟩
        · exact ⟨a, le_rfl, fun s => by simpa [F, ha, hb] using hW h s⟩
      · exact ⟨a, le_rfl, fun s => by simp [F, hb]⟩
    · exact ⟨b, fun s => by simp [F, ha], le_rfl⟩
  have hsup (s : ℝ≥0) : W t s = ⨆ b, F b s := by
    apply le_antisymm
    · by_cases hs : 0 < s ∧ s ≤ t ∧ 0 < negJump X s
      · have hv : 0 < X s := by
          have hp := hs.2.2
          unfold negJump at hp
          split_ifs at hp with h
          · exact h.1
          · exact ((lt_irrefl _) hp).elim
        obtain ⟨b, hsb, hb⟩ := exists_live_rational hy hx hv ht hs.2.1
        refine le_iSup_of_le b ?_
        rw [show F b s = W (r b) s from ite_eq_left hb,
          show W (r b) s = _ from ite_eq_left ⟨hs.1, hsb, hs.2.2⟩,
          show W t s = _ from ite_eq_left hs]
      · simp [W, hs]
    · refine iSup_le fun b => ?_
      by_cases hb : 0 < X (r b)
      · simpa only [F, ite_eq_left hb] using hW (min_le_right _ _) s
      · simp [F, hb]
  let : MeasurableSpace ℝ≥0 := ⊤
  have he (b : ℝ≥0) : jumpPowerSum X q b = ∫⁻ s, W b s ∂Measure.count := by
    rw [lintegral_count]
    simp only [jumpPowerSum, ENNReal.coe_le_coe, W]
  change jumpPowerSum X q t = ⨆ b, if 0 < X (r b) then jumpPowerSum X q (r b) else 0
  have hF (b : ℚ) : (if 0 < X (r b) then jumpPowerSum X q (r b) else 0) =
      ∫⁻ s, F b s ∂Measure.count := by
    by_cases hb : 0 < X (r b) <;> simp [F, he, hb]
  simp_rw [he t, hF, hsup]
  exact lintegral_iSup_directed_of_measurable (fun _ => Measurable.of_comap_le le_top) hDir

omit [MeasurableSpace Ω] in
theorem measurable_jumpPowerSum_pathFiltration (hξ : ∀ w, IsCadlag (ξ w)) (hx : 0 < x)
    (q : ℝ) (t : ℝ≥0) :
    let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
    Measurable[pathFiltration X t] (fun w => jumpPowerSum (X w) q t) := by
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let r (b : ℚ) := min (Real.toNNReal (b : ℝ)) t
  have hm (s : ℝ≥0) (hs : s ≤ t) :
      Measurable[pathFiltration X t] (fun w => if 0 < X w s then jumpPowerSum (X w) q s else 0) :=
    measurable_alive_prefix_sum hξ hx hs q
  let F (w : Ω) := if 0 < X w t then
    (if 0 < X w t then jumpPowerSum (X w) q t else 0) else
      ⨆ b : ℚ, if 0 < X w (r b) then jumpPowerSum (X w) q (r b) else 0
  have hF : Measurable[pathFiltration X t] F := (hm t le_rfl).ite
    (measurableSet_lt measurable_const (measurable_pathFiltration_eval X le_rfl))
    (Measurable.iSup fun b => hm (r b) (min_le_right _ _))
  have he (w : Ω) : F w = jumpPowerSum (X w) q t := by
    by_cases hw : 0 < X w t
    · simp [F, hw]
    · exact (ite_eq_right hw).trans (jumpPowerSum_dead_eq_iSup (hξ w) hx hw q).symm
  change Measurable[pathFiltration X t] (fun w => jumpPowerSum (X w) q t)
  rw [← funext he]
  exact hF

end GrowthFragmentationMartingales.N5
