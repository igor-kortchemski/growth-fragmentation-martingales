/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SpineRegeneration
public import GrowthFragmentationMartingales.Proofs.T33.GenerationEndpoints
public import GrowthFragmentationMartingales.Proofs.T33.NoSwitchEsscher

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N5 N2Shift
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)

private theorem measurable_eventTime_dloc (α x : ℝ) :
    Measurable (fun p : ℝ≥0 × DLoc => eventTime α x p.2.1 p.1) :=
  ((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
    measurable_swap).ennreal_toNNReal.div_const _

/-- Integrating the normalized waiting-time and mark laws cancels the normalizing
constant of the mark law against the exponential rate. -/
theorem lintegral_switchTime_daughterMark {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {c : Characteristics} {w : ℝ} (hroot : c.IsRoot w)
    (hneg : c.levy (Iio 0) ≠ 0) (H : ℝ≥0 → Ω → ℝ → ℝ≥0∞) :
    (∫⁻ s, ∫⁻ f, ∫⁻ z, H s f z ∂daughterMarkLaw c w ∂Q ∂switchTimeLaw (c.Psi w).toReal) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ f, ∫⁻ z, H s f z ∂daughterLevy c w ∂Q) ∂lebNN := by
  obtain ⟨hpos, hlt⟩ := daughterLevy_rate_pos_lt_top hroot hneg
  let m := daughterLevy c w univ
  have hm : m = ENNReal.ofReal (-(c.Psi w).toReal) := daughterLevy_rate hroot
  have hinv : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  rw [switchTimeLaw,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  change (ENNReal.ofReal (-(c.Psi w).toReal) * ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal))) *
    (∫⁻ f, ∫⁻ z, H s f z ∂daughterMarkLaw c w ∂Q) = _
  rw [← hm]
  simp only [daughterMarkLaw, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hinv, mul_comm m, mul_assoc, ← mul_assoc m,
    ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]

private theorem prefix_birth (α x : ℝ) (s : ℝ≥0) (f : ZeroDriver) :
    eventTime α x (driverPrefix s f.1).1 s = eventTime α x f.1.1 s := by
  rw [eventTime, eventTime, clock_driverPrefix f.1 le_rfl]

/-- Observable at switch count `n` averaged under the marked spine law. -/
noncomputable def spineGeneration (Q : Measure ZeroDriver) (J : ProbabilityMeasure ℝ)
    {rate : ℝ} (hr : 0 < rate) (α x : ℝ) (t : ℝ≥0) (n : ℕ) (F : ℝ → ℝ≥0∞) :
    ℝ≥0∞ := ∫⁻ p, spineSlice hr α x t n F p ∂Q.prod (markedSwitchLaw J)

theorem measurable_spineGeneration {A : Type*} [MeasurableSpace A]
    (Q : Measure ZeroDriver) [SFinite Q] (J : ProbabilityMeasure ℝ)
    {rate : ℝ} (hr : 0 < rate) (α : ℝ) (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {x : A → ℝ} {t : A → ℝ≥0} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun a => spineGeneration Q J hr α (x a) (t a) n F) :=
  (measurable_spineSlice hr α n (hx.comp measurable_fst) (ht.comp measurable_fst)
    measurable_snd hF).lintegral_prod_right'

private theorem ae_spine_good (Q : Measure ZeroDriver) [IsProbabilityMeasure Q]
    (J : ProbabilityMeasure ℝ) :
    ∀ᵐ p ∂Q.prod (markedSwitchLaw J),
      (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop := by
  let G : Measure (ℕ → ℝ) := gapLaw
  let M : Measure (ℕ → ℝ) := RealWalk.iidLaw J
  have hp : MeasurePreserving (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ)) (G.prod M) G :=
    measurePreserving_fst
  have hq : MeasurePreserving (Prod.snd : SpinePoint → (ℕ → ℝ) × (ℕ → ℝ))
      (Q.prod (G.prod M)) (G.prod M) := measurePreserving_snd
  exact hq.quasiMeasurePreserving.ae (hp.quasiMeasurePreserving.ae ae_gapLaw_good)

set_option maxHeartbeats 600000 in
/-- Count zero is the Esscher observation before the first physical birth. -/
theorem spineGeneration_zero {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (J : ProbabilityMeasure ℝ) {rate : ℝ} (hr : 0 < rate)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    spineGeneration Q J hr α x t 0 F =
      ∫⁻ s, ∫⁻ f, if t < eventTime α x f.1.1 s then
        F (cellProcess α x f.1.1 ⊤ t) else 0 ∂Q ∂switchTimeLaw (-rate) := by
  let := h.isProbabilityMeasure
  let H (p : ℝ≥0 × DLoc × ℝ × SpinePoint) :=
    if t < eventTime α x p.2.1.1 p.1 then F (cellProcess α x p.2.1.1 ⊤ t) else 0
  have hm₁ : Measurable (fun p : ℝ≥0 × DLoc × ℝ × SpinePoint =>
      eventTime α x p.2.1.1 p.1) :=
    (measurable_eventTime_dloc α x).comp (measurable_fst.prodMk measurable_snd.fst)
  have hm₂ : Measurable (fun p : ℝ≥0 × DLoc × ℝ × SpinePoint =>
      cellProcess α x p.2.1.1 ⊤ t) :=
    (measurable_dloc_cellProcess hx α t).comp (measurable_const.prodMk measurable_snd.fst)
  have hH : Measurable H := by
    unfold H
    exact (hF.comp hm₂).ite
      (measurableSet_lt (measurable_const (a := t)) hm₁) measurable_const
  have hb (s : ℝ≥0) (f : ZeroDriver) (hs : t < eventTime α x f.1.1 s) :
      cellProcess α x f.1.1 ⊤ t = cellProcess α x (driverPrefix s f.1).1 ⊤ t := by
    refine cellProcess_eq_prefix hx f.1 (b := s) ?_ ENNReal.coe_lt_top
    rw [← clockScale_eventTime f.1.2 hx]
    exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left hs (clockScale_pos hx))
  unfold spineGeneration
  calc
    _ = ∫⁻ p, H (firstSwitch rate p.2.1, driverPrefix (firstSwitch rate p.2.1) p.1.1,
        p.2.2 0, spineTail rate p) ∂Q.prod (markedSwitchLaw J) := by
      apply lintegral_congr_ae
      filter_upwards [ae_spine_good Q J] with p hp
      let s := firstSwitch rate p.2.1
      change _ = (if t < eventTime α x (driverPrefix s p.1.1).1 s then
        F (cellProcess α x (driverPrefix s p.1.1).1 ⊤ t) else 0)
      rw [prefix_birth α x s p.1]
      by_cases hs : t < eventTime α x p.1.1.1 s
      · rw [spineSlice_before_first hr hp hx (show t < (spineBirth rate α x p).1 from hs),
          ite_eq_left hs, hb s p.1 hs]
        rfl
      · rw [spineSlice_zero_after_first hr hp hx
          (show (spineBirth rate α x p).1 ≤ t from le_of_not_gt hs), ite_eq_right hs]
    _ = _ := by
      rw [lintegral_spine_first_restart hr J h hH]
      simp only [H, prefix_birth, lintegral_const, measure_univ, mul_one]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro f
      split_ifs with hs
      · rw [← hb s f hs]
      · rfl

set_option maxHeartbeats 600000 in
/-- Count `n+1` is the first-switch integral of count `n` under the restarted spine law. -/
theorem spineGeneration_succ {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (J : ProbabilityMeasure ℝ) {rate : ℝ} (hr : 0 < rate)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    spineGeneration Q J hr α x t (n + 1) F =
      ∫⁻ s, ∫⁻ f, ∫⁻ z, if eventTime α x f.1.1 s ≤ t then
        spineGeneration Q J hr α (x * Real.exp (f.1.1 s + z)) (t - eventTime α x f.1.1 s) n F
        else 0 ∂(J : Measure ℝ) ∂Q ∂switchTimeLaw (-rate) := by
  let := h.isProbabilityMeasure
  let b (p : ℝ≥0 × DLoc × ℝ × SpinePoint) := eventTime α x p.2.1.1 p.1
  let y (p : ℝ≥0 × DLoc × ℝ × SpinePoint) := x * Real.exp (p.2.1.1 p.1 + p.2.2.1)
  let H (p : ℝ≥0 × DLoc × ℝ × SpinePoint) :=
    if b p ≤ t then spineSlice hr α (y p) (t - b p) n F p.2.2.2 else 0
  have hproj : Measurable (fun p : ℝ≥0 × DLoc × ℝ × SpinePoint => (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hb : Measurable b := (measurable_eventTime_dloc α x).comp hproj
  have hvalue : Measurable (fun p : ℝ≥0 × DLoc × ℝ × SpinePoint => p.2.1.1 p.1) :=
    DLoc.measurable_eval₂.comp (measurable_swap.comp hproj)
  have hy : Measurable y := (hvalue.add measurable_snd.snd.fst).exp.const_mul x
  have hslice : Measurable (fun p : ℝ≥0 × DLoc × ℝ × SpinePoint =>
      spineSlice hr α (y p) (t - b p) n F p.2.2.2) :=
    measurable_spineSlice hr α n hy (measurable_const.sub hb) measurable_snd.snd.snd hF
  have hH : Measurable H := by
    unfold H
    exact hslice.ite (measurableSet_le hb (measurable_const (a := t))) measurable_const
  have hval (f : DLoc) (s : ℝ≥0) : (driverPrefix s f).1 s = f.1 s := by
    change f.1 (min s s) = f.1 s
    rw [min_self]
  unfold spineGeneration
  calc
    _ = ∫⁻ p, H (firstSwitch rate p.2.1, driverPrefix (firstSwitch rate p.2.1) p.1.1,
        p.2.2 0, spineTail rate p) ∂Q.prod (markedSwitchLaw J) := by
      apply lintegral_congr_ae
      filter_upwards [ae_spine_good Q J] with p hp
      let s := firstSwitch rate p.2.1
      have hb' : b (s, driverPrefix s p.1.1, p.2.2 0, spineTail rate p) =
          (spineBirth rate α x p).1 := prefix_birth α x s p.1
      have hy' : y (s, driverPrefix s p.1.1, p.2.2 0, spineTail rate p) =
          (spineBirth rate α x p).2 := by simp [y, spineBirth, s, hval]
      change _ = H (s, driverPrefix s p.1.1, p.2.2 0, spineTail rate p)
      unfold H
      rw [hb', hy']
      by_cases ht : (spineBirth rate α x p).1 ≤ t
      · rw [ite_eq_left ht]
        exact spineSlice_after_first hr hp hx ht n F
      · rw [ite_eq_right ht, spineSlice_before_first hr hp hx (lt_of_not_ge ht)]
        simp
    _ = _ := by
      rw [lintegral_spine_first_restart hr J h hH]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro f
      apply lintegral_congr
      intro z
      simp only [H, b, y, prefix_birth, hval]
      split_ifs <;> simp

end GrowthFragmentationMartingales.N13
