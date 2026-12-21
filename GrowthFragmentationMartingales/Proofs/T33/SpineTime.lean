/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.MarkedSpine
public import GrowthFragmentationMartingales.Proofs.T33.CanonicalMother
public import GrowthFragmentationMartingales.Proofs.L32.CellRestart

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.LampertiRestart

namespace GrowthFragmentationMartingales.N13

open N5

abbrev SpinePoint := SpineSample ZeroDriver

/-- The state of the sample immediately after the first switch. -/
noncomputable def spineTail (rate : ℝ) (p : SpinePoint) : SpinePoint :=
  (⟨DLoc.shift (firstSwitch rate p.2.1) p.1.1, by simp [DLoc.shift]⟩,
    RealWalk.shift 1 p.2.1, RealWalk.shift 1 p.2.2)

theorem measurable_spineTail (rate : ℝ) : Measurable (spineTail rate) :=
  ((DLoc.measurable_shift.comp
    (((measurable_firstSwitch rate).comp measurable_snd.fst).prodMk
      (measurable_subtype_coe.comp measurable_fst))).subtype_mk).prodMk
    (((RealWalk.measurable_shift 1).comp measurable_snd.fst).prodMk
      ((RealWalk.measurable_shift 1).comp measurable_snd.snd))

/-- The càdlàg spine before its Lamperti time change. -/
noncomputable def spineDriver {rate : ℝ} (hr : 0 < rate) (p : SpinePoint) : DLoc :=
  ⟨markedSpinePath (fun f : ZeroDriver => f.1.1) rate p,
    isCadlag_markedSpinePath (fun f : ZeroDriver => f.1.2) hr p⟩

theorem measurable_spineDriver {rate : ℝ} (hr : 0 < rate) : Measurable (spineDriver hr) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (spineDriver hr)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (measurable_markedSpinePath (fun t => (DLoc.measurable_eval t).comp measurable_subtype_coe) rate t).comap_le

/-- Time and size of the first physical switch computed from the mother and first mark. -/
noncomputable def spineBirth (rate α x : ℝ) (p : SpinePoint) : ℝ≥0 × ℝ :=
  let a := firstSwitch rate p.2.1
  (eventTime α x p.1.1.1 a, x * Real.exp (p.1.1.1 a + p.2.2 0))

/-- The observation of the spine in switch count `n` at physical time `t`. -/
noncomputable def spineSlice {rate : ℝ} (hr : 0 < rate) (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    (F : ℝ → ℝ≥0∞) (p : SpinePoint) : ℝ≥0∞ :=
  let y := (spineDriver hr p).1
  let z := cellProcess α x y ⊤ t
  if 0 < z ∧ switchCount rate p.2.1 (inverseClock (-α) y (clockScale α x * t)) = n then F z else 0

private theorem clock_congr_before {γ : ℝ} {y z : Path} {s : ℝ≥0}
    (h : ∀ a < s, y a = z a) : clock γ y s = clock γ z s := by
  unfold clock
  simp_rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  have hrs : r.toNNReal < s := by
    exact_mod_cast (show (r.toNNReal : ℝ) < (s : ℝ) by
      rw [Real.coe_toNNReal _ hr.1.le]; exact hr.2)
  rw [h _ hrs]

theorem spineDriver_before_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    {s : ℝ≥0} (hs : s < firstSwitch rate p.2.1) :
    (spineDriver hr p).1 s = p.1.1.1 s := by
  simp [spineDriver, markedSpinePath, markedSwitchPath, switchCount_before_first hr hg hs,
    RealWalk.partialSum]

theorem eventTime_spineDriver_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (α x : ℝ) :
    eventTime α x (spineDriver hr p).1 (firstSwitch rate p.2.1) = (spineBirth rate α x p).1 := by
  unfold spineBirth eventTime
  rw [clock_congr_before (fun _ hs => spineDriver_before_first hr hg hs)]

theorem spineDriver_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop) :
    (spineDriver hr p).1 (firstSwitch rate p.2.1) =
      p.1.1.1 (firstSwitch rate p.2.1) + p.2.2 0 := by
  have h := switchCount_restart hr hg 0
  simp only [add_zero, switchCount_zero] at h
  simp [spineDriver, markedSpinePath, markedSwitchPath, h, RealWalk.partialSum]

theorem spineDriver_shift_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop) :
    DLoc.shift (firstSwitch rate p.2.1) (spineDriver hr p) =
      spineDriver hr (spineTail rate p) := by
  apply Subtype.ext
  funext s
  change (spineDriver hr p).1 (firstSwitch rate p.2.1 + s) -
    (spineDriver hr p).1 (firstSwitch rate p.2.1) = _
  rw [spineDriver_first hr hg]
  have hc := switchCount_restart hr hg s
  change p.1.1.1 (firstSwitch rate p.2.1 + s) +
    RealWalk.partialSum p.2.2 (switchCount rate p.2.1 (firstSwitch rate p.2.1 + s)) -
    (p.1.1.1 (firstSwitch rate p.2.1) + p.2.2 0) =
    p.1.1.1 (firstSwitch rate p.2.1 + s) - p.1.1.1 (firstSwitch rate p.2.1) +
      RealWalk.partialSum (RealWalk.shift 1 p.2.2) (switchCount rate (RealWalk.shift 1 p.2.1) s)
  rw [hc, RealWalk.partialSum_add, RealWalk.blockSum_eq_partialSum_shift, show
    RealWalk.partialSum p.2.2 1 = p.2.2 0 by simp [RealWalk.partialSum]]
  ring

private theorem inverseClock_spine_restart {α x : ℝ} {y : DLoc} (hx : 0 < x)
    {s : ℝ≥0} (u : ℝ≥0)
    (hu : 0 < cellProcess α x y.1 ⊤ (eventTime α x y.1 s + u)) :
    inverseClock (-α) y.1 (clockScale α x * (eventTime α x y.1 s + u)) =
      s + inverseClock (-α) (DLoc.shift s y).1 (clockScale α (x * Real.exp (y.1 s)) * u) := by
  have hz : 0 < x * Real.exp (y.1 s) := by positivity
  have hp := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) (a := s) y.2 hx ENNReal.coe_lt_top u
  rw [hp, ENNReal.top_sub_coe] at hu
  have ha := (cellProcess_pos_iff (DLoc.shift s y).2 hz u).mp hu
  have hscale : clockScale α x =
      timeFactor (-α) y.1 s * clockScale α (x * Real.exp (y.1 s)) := by
    apply NNReal.eq
    rw [NNReal.coe_mul]
    change ((x ^ α).toNNReal : ℝ) =
      Real.exp (-α * y.1 s) * (((x * Real.exp (y.1 s)) ^ α).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (Real.rpow_pos_of_pos hx _).le,
      Real.coe_toNNReal _ (Real.rpow_pos_of_pos hz _).le,
      Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
    rw [show -α * y.1 s + y.1 s * α = 0 by ring, Real.exp_zero, mul_one]
  have htime : clockScale α x * (eventTime α x y.1 s + u) =
      elapsedTime (-α) y.1 s + timeFactor (-α) y.1 s *
        (clockScale α (x * Real.exp (y.1 s)) * u) := by
    have he := congrArg ENNReal.toNNReal (clockScale_eventTime (α := α) y.2 hx s)
    simp only [ENNReal.toNNReal_coe] at he
    rw [mul_add, he, ← mul_assoc, ← hscale]
    rfl
  rw [htime]
  exact inverseClock_elapsed_add y.2 (inverseClock_lt_lifetime (DLoc.shift s y).2 ha)

/-- For a time at or after the first birth, the physical-time observation
in generation `n+1` is the observation of the restarted spine in generation `n`. -/
theorem spineSlice_after_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    {α x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : (spineBirth rate α x p).1 ≤ t)
    (n : ℕ) (F : ℝ → ℝ≥0∞) :
    spineSlice hr α x t (n + 1) F p =
      spineSlice hr α (spineBirth rate α x p).2 (t - (spineBirth rate α x p).1) n F
        (spineTail rate p) := by
  let y := spineDriver hr p
  let b := (spineBirth rate α x p).1
  let a := firstSwitch rate p.2.1
  let z := (spineBirth rate α x p).2
  let u := t - b
  have hb : eventTime α x y.1 a = b := eventTime_spineDriver_first hr hg α x
  have hz : x * Real.exp (y.1 a) = z := by rw [show y.1 a = _ from spineDriver_first hr hg]; rfl
  have he : eventTime α x y.1 a + u = t := by rw [hb, add_tsub_cancel_of_le ht]
  have hshift := spineDriver_shift_first hr hg
  have hp := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) y.2 hx (a := a) ENNReal.coe_lt_top u
  change cellProcess α x y.1 (⊤ : ℝ≥0∞) (eventTime α x y.1 a + u) =
    cellProcess α (x * Real.exp (y.1 a)) (DLoc.shift a y).1 (⊤ - (a : ℝ≥0∞)) u at hp
  rw [he, hz, ENNReal.top_sub_coe, show DLoc.shift a y = _ from hshift] at hp
  let y' := spineDriver hr (spineTail rate p)
  let A := cellProcess α x y.1 ⊤ t
  let B := cellProcess α z y'.1 ⊤ u
  change (if 0 < A ∧ switchCount rate p.2.1 (inverseClock (-α) y.1 (clockScale α x * t)) = n + 1
      then F A else 0) =
    (if 0 < B ∧ switchCount rate (RealWalk.shift 1 p.2.1)
        (inverseClock (-α) y'.1 (clockScale α z * u)) = n then F B else 0)
  rw [show A = B from hp]
  by_cases hh : 0 < B
  · have hh' : 0 < cellProcess α x y.1 ⊤ (eventTime α x y.1 a + u) := by rwa [he, hp]
    have hi := inverseClock_spine_restart hx u hh'
    rw [he, hz, show DLoc.shift a y = _ from hshift] at hi
    rw [hi,
      switchCount_restart hr hg]
    change (if _ ∧ 1 + switchCount rate (RealWalk.shift 1 p.2.1) _ = n + 1 then _ else 0) =
      (if _ ∧ switchCount rate (RealWalk.shift 1 p.2.1) _ = n then _ else 0)
    have hcount (k : ℕ) : 1 + k = n + 1 ↔ k = n := by omega
    simp only [hcount]
    rfl
  · simp [hh]

/-- Observation before the first switch agrees with the unkilled mother and has count zero. -/
theorem spineSlice_before_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    {α x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : t < (spineBirth rate α x p).1)
    (n : ℕ) (F : ℝ → ℝ≥0∞) :
    spineSlice hr α x t n F p =
      if n = 0 then F (cellProcess α x p.1.1.1 ⊤ t) else 0 := by
  let a := firstSwitch rate p.2.1
  let y := (spineDriver hr p).1
  let f := p.1.1.1
  let r := inverseClock (-α) y (clockScale α x * t)
  have hy := (spineDriver hr p).2
  have hf := p.1.1.2
  have hb : eventTime α x y a = (spineBirth rate α x p).1 := eventTime_spineDriver_first hr hg α x
  have hc : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) y a := by
    rw [← clockScale_eventTime hy hx]
    exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left (ht.trans_eq hb.symm) (clockScale_pos hx))
  have he (s : ℝ≥0) (hs : s ≤ a) : clock (-α) y s = clock (-α) f s :=
    clock_congr_before (fun _ hu => spineDriver_before_first hr hg (hu.trans_le hs))
  have hL : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ := by
    rw [lampertiTotal_top]
    exact hc.trans (clock_lt_lifetime hy a)
  have hL' : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f ⊤ := by
    rw [lampertiTotal_top]
    exact (hc.trans_eq (he a le_rfl)).trans (clock_lt_lifetime hf a)
  have hi : clock (-α) y r = ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) :=
    clock_inverseClock hy (inverseClock_lt_lifetime hy hL)
  have hra : r < a := (strictMono_clock hy).lt_iff_lt.mp (hi.symm ▸ hc)
  have hir : inverseClock (-α) f (clockScale α x * t) = r :=
    inverseClock_eq_of_clock_eq hf (inverseClock_lt_lifetime hf hL') ((he r hra.le).symm.trans hi)
  have hv : cellProcess α x y ⊤ t = cellProcess α x f ⊤ t := by
    rw [cellProcess_eq_inverse hy hx, ite_eq_left hL, cellProcess_eq_inverse hf hx,
      ite_eq_left hL', hir]
    exact congrArg (fun z => x * Real.exp z) (spineDriver_before_first hr hg hra)
  have hcount : switchCount rate p.2.1 r = 0 := switchCount_before_first hr hg hra
  have hpos := (cellProcess_pos_iff hy hx t).mpr hL
  change (if 0 < cellProcess α x y ⊤ t ∧ switchCount rate p.2.1 r = n then
    F (cellProcess α x y ⊤ t) else 0) = _
  rw [hcount, hv]
  simp [hv ▸ hpos, eq_comm (a := (0 : ℕ))]
  rfl

/-- At or after the first switch, generation zero contributes zero. -/
theorem spineSlice_zero_after_first {rate : ℝ} (hr : 0 < rate) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    {α x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : (spineBirth rate α x p).1 ≤ t)
    (F : ℝ → ℝ≥0∞) : spineSlice hr α x t 0 F p = 0 := by
  let a := firstSwitch rate p.2.1
  let y := (spineDriver hr p).1
  let r := inverseClock (-α) y (clockScale α x * t)
  have hy := (spineDriver hr p).2
  change (if 0 < cellProcess α x y ⊤ t ∧ switchCount rate p.2.1 r = 0 then
    F (cellProcess α x y ⊤ t) else 0) = _
  rw [ite_eq_right]
  rintro ⟨hl, hn⟩
  have he : eventTime α x y r = t :=
    eventTime_inverseClock hy hx ((cellProcess_pos_iff hy hx t).mp hl)
  have ha : a ≤ r := (eventTime_strictMono hy hx).le_iff_le.mp
    ((eventTime_spineDriver_first hr hg α x).trans_le (ht.trans_eq he.symm))
  rw [← add_tsub_cancel_of_le ha, switchCount_restart hr hg] at hn
  omega

/-- Measurability of a count slice, jointly in initial size and observation time. -/
theorem measurable_spineSlice {A : Type*} [MeasurableSpace A]
    {rate : ℝ} (hr : 0 < rate) (α : ℝ) (n : ℕ) {x : A → ℝ} {t : A → ℝ≥0}
    {p : A → SpinePoint} (hx : Measurable x) (ht : Measurable t) (hp : Measurable p)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun a => spineSlice hr α (x a) (t a) n F (p a)) := by
  let y (a : A) := spineDriver hr (p a)
  have hy : Measurable y := (measurable_spineDriver hr).comp hp
  have hz : Measurable (fun a => cellProcess α (x a) (y a).1 ⊤ (t a)) :=
    N6.measurable_cellProcess_eval hx hy measurable_const ht α
  have hs : Measurable (fun a => clockScale α (x a) * t a) :=
    ((measurable_real_toNNReal.comp (hx.pow_const α))).mul ht
  have hτ : Measurable (fun a => inverseClock (-α) (y a).1 (clockScale α (x a) * t a)) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_inverseClock
      (fun f : DLoc => f.2) DLoc.measurable_eval _).comp (hy.prodMk hs)
  have hc := (measurable_switchCount rate).comp (hp.snd.fst.prodMk hτ)
  exact (hF.comp hz).ite
    ((measurableSet_lt measurable_const hz).inter (measurableSet_eq_fun hc measurable_const))
    measurable_const

theorem tsum_spineSlice {rate : ℝ} (hr : 0 < rate) (α x : ℝ) (t : ℝ≥0)
    (F : ℝ → ℝ≥0∞) (p : SpinePoint) :
    (∑' n, spineSlice hr α x t n F p) =
      let z := cellProcess α x (spineDriver hr p).1 ⊤ t
      if 0 < z then F z else 0 := by
  let k := switchCount rate p.2.1
    (inverseClock (-α) (spineDriver hr p).1 (clockScale α x * t))
  rw [tsum_eq_single k]
  · simp [spineSlice, k]
  · intro j hj
    have hh : k ≠ j := Ne.symm hj
    change (if 0 < cellProcess α x (spineDriver hr p).1 ⊤ t ∧ k = j then _ else 0) = _
    simp [hh]


end GrowthFragmentationMartingales.N13
