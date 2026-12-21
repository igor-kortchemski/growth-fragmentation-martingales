/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SpinePrefix
public import GrowthFragmentationMartingales.Proofs.T42.Concatenate

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)
open N5 (eventTime clockScale)
open N13 (SpinePoint spineSlice spineDriver spineTail spineBirth switchCount)

theorem isCadlag_preJumpPath {f : Path} (hf : IsCadlag f) (s : ℝ≥0) :
    IsCadlag (preJumpPath f s) := by
  constructor
  · intro t
    by_cases ht : t < s
    · refine (hf.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [preJumpPath, ht])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu
      simp [preJumpPath, mem_Iio.mp hu]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with u hu
      simp [preJumpPath, ht, not_lt_of_ge ((le_of_not_gt ht).trans (mem_Ioi.mp hu).le)]
  · intro t
    by_cases ht : t ≤ s
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      simp [preJumpPath, (mem_Iio.mp hu).trans_le ht]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with u hu
      simp [preJumpPath, not_lt_of_ge (mem_Ioi.mp hu).le]

/-- The strict history of a live cell at a cut is càdlàg when padded by zero. -/
theorem isCadlag_liveHistory {α x : ℝ} {y : DLoc} {l : ℝ≥0∞}
    {s : ℝ≥0} (hx : 0 < x) (hs : 0 < cellProcess α x y.1 l s) :
    IsCadlag (preJumpPath (cellProcess α x y.1 l) s) := by
  have hp := isCadlag_preJumpPath (N5.isCadlag_cellProcess_stop y.2 hx hs) s
  convert hp using 1
  funext t
  by_cases ht : t < s
  · simp [preJumpPath, ht, min_eq_left ht.le]
  · simp [preJumpPath, ht]

private theorem goodGaps_tail {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop) (rate : ℝ) :
    (∀ i, 0 < (spineTail rate p).2.1 i) ∧
      Tendsto (RealWalk.partialSum (spineTail rate p).2.1) atTop atTop := by
  let g := p.2.1
  change (∀ i, 0 < RealWalk.shift 1 g i) ∧ Tendsto (RealWalk.partialSum (RealWalk.shift 1 g)) atTop atTop
  refine ⟨fun i => hg.1 (1 + i), ?_⟩
  have he (n : ℕ) : RealWalk.partialSum (RealWalk.shift 1 g) n =
      RealWalk.partialSum g (1 + n) - g 0 := by
    rw [RealWalk.partialSum_add, RealWalk.blockSum_eq_partialSum_shift]
    simp [RealWalk.partialSum]
  change Tendsto (fun n => RealWalk.partialSum (RealWalk.shift 1 g) n) atTop atTop
  simp_rw [he]
  have ha : Tendsto (fun n : ℕ => 1 + n) atTop atTop := by
    simpa only [add_comm] using tendsto_add_atTop_nat 1
  simpa only [sub_eq_add_neg, Function.comp_apply] using
    tendsto_atTop_add_const_right _ (-g 0) (hg.2.comp ha)

private theorem segmentTime_spine_succ (rate α x : ℝ) (p : SpinePoint) (n : ℕ) :
    segmentTime (spineSegment rate α (x, p)) (n + 1) = (spineBirth rate α x p).1 +
      segmentTime (spineSegment rate α ((spineBirth rate α x p).2, spineTail rate p)) n := by
  induction n with
  | zero =>
    rw [segmentTime_succ]
    change 0 + (spineBirth rate α x p).1 = (spineBirth rate α x p).1 + 0
    simp
  | succ n ih =>
    rw [segmentTime_succ, ih, segmentTime_succ, ← add_assoc, spineSegment_succ_front]
    rfl

private theorem spineSlice_eq_segment {E : Path × ℝ≥0 → ℝ}
    (hE : ∀ (f : DLoc) (t : ℝ≥0), E (f.1, t) = f.1 t)
    {rate : ℝ} (hr : 0 < rate) (α : ℝ) (n : ℕ)
    {x : ℝ} (hx : 0 < x) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (t : ℝ≥0) (F : ℝ → ℝ≥0∞) :
    open Classical in
    let r := spineSegment rate α (x, p)
    spineSlice hr α x t n F p =
      if InSegment r t n then F (E ((r n).1.2, t - segmentTime r n)) else 0 := by
  classical
  let r := spineSegment rate α (x, p)
  let b := (spineBirth rate α x p).1
  let z := (spineBirth rate α x p).2
  change spineSlice hr α x t n F p =
    if InSegment r t n then F (E ((r n).1.2, t - segmentTime r n)) else 0
  induction n generalizing x p t with
  | zero =>
    have hseg : InSegment r t 0 ↔ t < b := by
      change segmentTime r 0 ≤ t ∧ t < segmentTime r 1 ↔ t < b
      rw [segmentTime_spine_succ]
      simp [segmentTime, b]
    by_cases ht : t < b
    · rw [ite_eq_left (hseg.mpr ht), N13.spineSlice_before_first hr hg hx ht]
      simp only [ite_true, segmentTime, Finset.range_zero, Finset.sum_empty, tsub_zero]
      have hpos : 0 < cellProcess α x p.1.1.1 ⊤ b := by
        change 0 < cellProcess α x p.1.1.1 ⊤ (eventTime α x p.1.1.1 (N13.firstSwitch rate p.2.1))
        rw [N5.cellProcess_eventTime p.1.1.2 hx ENNReal.coe_lt_top]
        exact mul_pos hx (Real.exp_pos _)
      let f : DLoc := ⟨preJumpPath (cellProcess α x p.1.1.1 ⊤) b, isCadlag_liveHistory hx hpos⟩
      change F (cellProcess α x p.1.1.1 ⊤ t) = F (E (f.1, t))
      rw [hE f t]
      simp [f, preJumpPath, ht]
    · rw [N13.spineSlice_zero_after_first hr hg hx (le_of_not_gt ht), ite_eq_right (hseg.not.mpr ht)]
  | succ n ih =>
    let r' := spineSegment rate α (z, spineTail rate p)
    have hleft : segmentTime r (n + 1) = b + segmentTime r' n := segmentTime_spine_succ _ _ _ _ _
    have hright : segmentTime r (n + 1 + 1) = b + segmentTime r' (n + 1) :=
      segmentTime_spine_succ _ _ _ _ _
    by_cases ht : t < b
    · have hnot : ¬ InSegment r t (n + 1) := by
        intro h
        have hle : b ≤ segmentTime r (n + 1) := by rw [hleft]; exact le_self_add
        exact (ht.trans_le (hle.trans h.1)).false
      rw [ite_eq_right hnot, N13.spineSlice_before_first hr hg hx ht]
      simp
    · have ht' : b ≤ t := le_of_not_gt ht
      have hz : 0 < z := mul_pos hx (Real.exp_pos _)
      have hseg : InSegment r t (n + 1) ↔ InSegment r' (t - b) n := by
        unfold InSegment
        rw [hleft, hright]
        constructor
        · intro h
          rw [← add_tsub_cancel_of_le ht'] at h
          simpa only [add_le_add_iff_left, add_lt_add_iff_left, add_tsub_cancel_left] using h
        · intro h
          exact ⟨(add_le_add_right h.1 b).trans_eq (add_tsub_cancel_of_le ht'),
            (add_tsub_cancel_of_le ht').symm.trans_lt (add_lt_add_right h.2 b)⟩
      rw [N13.spineSlice_after_first hr hg hx ht', ih hz (goodGaps_tail hg rate), ← hseg, hleft]
      have hh : r (n + 1) = r' n := by
        change spineSegment rate α (x, p) (n + 1) = spineSegment rate α (z, spineTail rate p) n
        simp only [spineSegment, spineState_succ_front]
        rfl
      rw [hh, tsub_add_eq_tsub_tsub]

/-- The concatenated canonical segments reproduce the Lamperti marked path,
including its generation coordinate and the cemetery. -/
theorem concatPath_eq_spinePath {E : Path × ℝ≥0 → ℝ}
    (hE : ∀ (f : DLoc) (t : ℝ≥0), E (f.1, t) = f.1 t)
    {rate : ℝ} (hr : 0 < rate) (α : ℝ) (p : SpinePoint)
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop) :
    concatPath E (spineSegment rate α (1, p)) =
      spinePath α (spineDriver hr p).1 (switchCount rate p.2.1) := by
  classical
  funext t
  let r := spineSegment rate α (1, p)
  let y := (spineDriver hr p).1
  let τ := inverseClock (-α) y t
  let k := switchCount rate p.2.1 τ
  let z := cellProcess α 1 y ⊤ t
  have hc : clockScale α 1 * t = t := by simp [clockScale]
  have hlive : 0 < z ↔ (t : ℝ≥0∞) < lampertiTotal α y ⊤ := by
    rw [show z = cellProcess α 1 y ⊤ t from rfl, N5.cellProcess_pos_iff (spineDriver hr p).2 one_pos, hc]
  have hτ (ht : (t : ℝ≥0∞) < lampertiTotal α y ⊤) : lampertiTime α y ⊤ t = τ := by
    unfold τ lampertiTime inverseClock
    congr 1
    ext a
    change (t : ℝ≥0∞) < lampertiClock α y ⊤ a ↔ (t : ℝ≥0∞) < clock (-α) y a
    rw [N5.lampertiClock_eq_min (spineDriver hr p).2, lt_min_iff, and_iff_left ht]
  have hslice (n : ℕ) (F : ℝ → ℝ≥0∞) :
      (if 0 < z ∧ k = n then F z else 0) =
        if InSegment r t n then F (E ((r n).1.2, t - segmentTime r n)) else 0 := by
    have hh := spineSlice_eq_segment hE hr α n one_pos hg t F
    unfold spineSlice at hh
    simpa only [hc] using hh
  by_cases hv : ∃ n, InSegment r t n
  · obtain ⟨n, hn⟩ := hv
    have h1 := hslice n (fun _ => 1)
    rw [ite_eq_left hn] at h1
    have hz : 0 < z ∧ k = n := by
      by_contra hn'
      simp [hn'] at h1
    have h2 := hslice n (fun u => if u = z then 1 else 0)
    rw [ite_eq_left hz, ite_eq_left hn] at h2
    have he : E ((r n).1.2, t - segmentTime r n) = z := by
      by_contra he
      simp [he] at h2
    rw [concatPath_eq_of_segment E hn.1 hn.2, spinePath, ite_eq_left (hlive.mp hz.1)]
    change (E ((r n).1.2, t - segmentTime r n), n) =
      (z, switchCount rate p.2.1 (lampertiTime α y ⊤ t))
    rw [he, hτ (hlive.mp hz.1), show switchCount rate p.2.1 τ = n from hz.2]
  · have hnot : ¬ (t : ℝ≥0∞) < lampertiTotal α y ⊤ := by
      intro ht
      have h := hslice k (fun _ => 1)
      simp [hlive.mpr ht, show ¬ InSegment r t k from fun hk => hv ⟨k, hk⟩] at h
    rw [concatPath, dite_eq_right hv, spinePath, ite_eq_right hnot]

end GrowthFragmentationMartingales.N21
