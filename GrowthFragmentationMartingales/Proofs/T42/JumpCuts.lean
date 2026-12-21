/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverStopping
public import GrowthFragmentationMartingales.Proofs.T42.SpineLaw
public import BGW.Skorokhod.JumpDetection

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc firstJumpAbove firstJumpAbove_lt_iff exists_rat_firstJumpAbove_eq)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N21

/-- Rational thresholds and rational starting times for a countable cover
of all jumps by stopping times. -/
abbrev JumpCutIndex := ℚ≥0 × {ε : ℚ // 0 < ε}

/-- The first jump above the specified threshold after the specified time. -/
@[expose] noncomputable def jumpCut (i : JumpCutIndex) (f : Path) : ℝ≥0∞ :=
  firstJumpAbove (i.1 : ℝ≥0) (i.2.1 : ℝ) f

private theorem jumpCut_lt_factors {Ω : Type*} {ξ : Ω → Path} (hc : ∀ w, IsCadlag (ξ w))
    (i : JumpCutIndex) (t : ℝ≥0) :
    ∃ B : Set (Iic t → ℝ), MeasurableSet B ∧
      {w | jumpCut i (ξ w) < (t : ℝ≥0∞)} = N6.driverPast ξ t ⁻¹' B := by
  let R (ε' : ℚ) (n : ℕ) (a b : ℚ≥0) :=
    if h : i.1 < a ∧ a < b ∧ (b : ℝ≥0) < t ∧ ((b : ℝ) - a < 1 / (n + 1)) then
      {f : Iic t → ℝ | (ε' : ℝ) ≤
        |f ⟨(b : ℝ≥0), h.2.2.1.le⟩ - f ⟨(a : ℝ≥0), (by exact_mod_cast h.2.1.le :
          (a : ℝ≥0) ≤ (b : ℝ≥0)).trans h.2.2.1.le⟩|}
    else ∅
  have hR (ε' : ℚ) (n : ℕ) (a b : ℚ≥0) : MeasurableSet (R ε' n a b) := by
    unfold R
    split_ifs with h
    · let u : Iic t := ⟨(b : ℝ≥0), h.2.2.1.le⟩
      let v : Iic t := ⟨(a : ℝ≥0), (by exact_mod_cast h.2.1.le :
        (a : ℝ≥0) ≤ (b : ℝ≥0)).trans h.2.2.1.le⟩
      exact measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply u).sub (measurable_pi_apply v)))
    · exact MeasurableSet.empty
  let B := ⋃ ε' : {ε' : ℚ // i.2.1 < ε'}, ⋂ n, ⋃ a, ⋃ b, R ε' n a b
  refine ⟨B, MeasurableSet.iUnion fun ε' => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => hR ε' n a b, ?_⟩
  ext w
  simp only [mem_ofPred_eq, jumpCut, firstJumpAbove_lt_iff (hc w) i.1 i.2.2,
    mem_preimage, B, mem_iUnion, mem_iInter, Subtype.exists]
  apply exists_congr
  intro ε'
  rw [exists_prop]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  by_cases hab : i.1 < a ∧ a < b ∧ (b : ℝ≥0) < t ∧ ((b : ℝ) - a < 1 / (n + 1))
  · rw [show N6.driverPast ξ t w ∈ R ε' n a b ↔ (ε' : ℝ) ≤
        |ξ w (b : ℝ≥0) - ξ w (a : ℝ≥0)| from by
      unfold R; rw [dite_eq_left hab]; rfl]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, h⟩⟩
  · simp only [R, dite_eq_right hab, mem_empty_iff_false, iff_false]
    exact fun h => hab ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Strict slices of the jump cut are measurable in the raw driver history. -/
theorem beforeCut_jumpCut {Ω : Type*} {ξ : Ω → Path} (hc : ∀ w, IsCadlag (ξ w))
    (i : JumpCutIndex) : N6.BeforeCut ξ (fun w => jumpCut i (ξ w)) univ := by
  intro t
  obtain ⟨B, hB, he⟩ := jumpCut_lt_factors hc i t
  exact ⟨B, hB, by simpa only [univ_inter] using he⟩

/-- Every positive-time jump belongs to the countable family of raw stopping cuts. -/
theorem exists_jumpCut_eq {f : Path} (hf : IsCadlag f) {s : ℝ≥0} (hs : 0 < s)
    (hj : f s ≠ Function.leftLim f s) :
    ∃ i : JumpCutIndex, jumpCut i f = (s : ℝ≥0∞) := by
  obtain ⟨q, ε, hε, he⟩ := exists_rat_firstJumpAbove_eq hf hs hj
  exact ⟨(q, ⟨ε, hε⟩), he⟩

theorem measurable_jumpCut {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Path} (hm : ∀ t, Measurable (fun w => ξ w t)) (hc : ∀ w, IsCadlag (ξ w))
    (i : JumpCutIndex) : Measurable (fun w => jumpCut i (ξ w)) := by
  apply measurable_of_Iio
  intro t
  change MeasurableSet {w | jumpCut i (ξ w) < t}
  by_cases ht : t = ⊤
  · subst t
    have he : {w | jumpCut i (ξ w) < (⊤ : ℝ≥0∞)} =
        ⋃ n : ℕ, {w | jumpCut i (ξ w) < ((n : ℝ≥0) : ℝ≥0∞)} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (jumpCut i (ξ w)).toNNReal
        exact ⟨n, (ENNReal.coe_toNNReal h.ne) ▸ ENNReal.coe_lt_coe.mpr hn⟩
      · rintro ⟨n, hn⟩
        exact hn.trans ENNReal.coe_lt_top
    rw [he]
    exact MeasurableSet.iUnion fun n => by
      obtain ⟨B, hB, he⟩ := jumpCut_lt_factors hc i n
      rw [he]
      exact (Measurable.of_eval fun s => hm s.1) hB
  · obtain ⟨B, hB, he⟩ := jumpCut_lt_factors hc i t.toNNReal
    rw [ENNReal.coe_toNNReal ht] at he
    rw [he]
    exact (Measurable.of_eval fun s => hm s.1) hB

private theorem jumpCut_lt_congr_prefix (i : JumpCutIndex) {f g : DLoc} {t : ℝ≥0}
    (h : ∀ s ≤ t, f.1 s = g.1 s) :
    jumpCut i f.1 < (t : ℝ≥0∞) ↔ jumpCut i g.1 < (t : ℝ≥0∞) := by
  obtain ⟨B, _, hB⟩ := jumpCut_lt_factors (fun f : DLoc => f.2) i t
  have he : N6.driverPast (fun f : DLoc => f.1) t f =
      N6.driverPast (fun f : DLoc => f.1) t g := funext fun s => h s.1 s.2
  exact (congrArg (fun S : Set DLoc => f ∈ S) hB).to_iff.trans
    ((congrArg (· ∈ B) he).to_iff.trans (congrArg (fun S : Set DLoc => g ∈ S) hB).to_iff.symm)

private theorem jumpCut_eq_of_lt_of_prefix (i : JumpCutIndex) {f g : DLoc} {t : ℝ≥0}
    (h : ∀ s ≤ t, f.1 s = g.1 s) (ht : jumpCut i f.1 < (t : ℝ≥0∞)) :
    jumpCut i f.1 = jumpCut i g.1 := by
  have ht' := (jumpCut_lt_congr_prefix i h).mp ht
  apply le_antisymm
  · by_contra! hlt
    let s := (jumpCut i f.1).toNNReal
    have hs : (s : ℝ≥0∞) = jumpCut i f.1 := ENNReal.coe_toNNReal (ne_top_of_lt ht)
    have hst : s ≤ t := ENNReal.coe_le_coe.mp (by rw [hs]; exact ht.le)
    have hh := (jumpCut_lt_congr_prefix i (fun u hu => h u (hu.trans hst))).mpr
      (show jumpCut i g.1 < (s : ℝ≥0∞) by rwa [hs])
    rw [hs] at hh
    exact (lt_irrefl _) hh
  · by_contra! hlt
    let s := (jumpCut i g.1).toNNReal
    have hs : (s : ℝ≥0∞) = jumpCut i g.1 := ENNReal.coe_toNNReal (ne_top_of_lt ht')
    have hst : s ≤ t := ENNReal.coe_le_coe.mp (by rw [hs]; exact ht'.le)
    have hh := (jumpCut_lt_congr_prefix i (fun u hu => h u (hu.trans hst))).mp
      (show jumpCut i f.1 < (s : ℝ≥0∞) by rwa [hs])
    rw [hs] at hh
    exact (lt_irrefl _) hh

/-- The measured history through the cut, including the jump at the cut. -/
@[expose] noncomputable def jumpCutHistory (i : JumpCutIndex) (f : DLoc) : ℝ≥0 × DLoc :=
  let s := (jumpCut i f.1).toNNReal
  (s, N5.driverPrefix s f)

theorem measurable_jumpCutHistory (i : JumpCutIndex) : Measurable (jumpCutHistory i) := by
  have hs := (measurable_jumpCut DLoc.measurable_eval (fun f : DLoc => f.2) i).ennreal_toNNReal
  exact hs.prodMk (measurable_dloc_of_eval fun t =>
    DLoc.measurable_eval₂.comp (measurable_id.prodMk (measurable_const.min hs)))

set_option maxHeartbeats 350000 in
/-- Testing the stopped history and discarding repeated entries of the jump
cover are both permitted in the raw strong Markov identity. -/
theorem beforeCut_jumpCutHistory_first {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (n : ℕ)
    {B : Set (ℝ≥0 × DLoc)} (hB : MeasurableSet B) :
    N6.BeforeCut ξ (fun w => jumpCut (e n) (ξ w))
      {w | jumpCutHistory (e n) (N4.driverPath hξ w) ∈ B ∧
        ∀ j : Fin n, jumpCut (e j) (ξ w) ≠ jumpCut (e n) (ξ w)} := by
  intro t
  let f (w : Ω) := N4.driverPath hξ w
  let g (w : Ω) := N5.driverPrefix t (f w)
  let m := (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (N6.driverPast ξ t)
  have hg : Measurable[m] g := by
    let := m
    apply measurable_dloc_of_eval
    intro s
    let u : Iic t := ⟨min s t, min_le_right _ _⟩
    have hPast : Measurable (N6.driverPast ξ t) := Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply u).comp hPast
  let E := {d : DLoc | jumpCutHistory (e n) d ∈ B ∧
    (∀ j : Fin n, jumpCut (e j) d.1 ≠ jumpCut (e n) d.1) ∧ jumpCut (e n) d.1 < (t : ℝ≥0∞)}
  have hm (j : ℕ) : Measurable (fun d : DLoc => jumpCut (e j) d.1) :=
    measurable_jumpCut DLoc.measurable_eval (fun d : DLoc => d.2) (e j)
  have hdistinct : MeasurableSet {d : DLoc | ∀ j : Fin n,
      jumpCut (e j) d.1 ≠ jumpCut (e n) d.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j : Fin n => (measurableSet_eq_fun (hm j) (hm n)).compl
  have hE : MeasurableSet E := ((measurable_jumpCutHistory (e n)) hB).inter
    (hdistinct.inter (measurableSet_lt (hm n) measurable_const))
  obtain ⟨C, hC, hCe⟩ := hg hE
  refine ⟨C, hC, ?_⟩
  rw [hCe]
  apply Set.ext
  intro w
  have hp (s : ℝ≥0) (hs : s ≤ t) : (f w).1 s = (g w).1 s := by
    change ξ w s = ξ w (min s t)
    rw [min_eq_left hs]
  change (jumpCutHistory (e n) (f w) ∈ B ∧
    (∀ j : Fin n, jumpCut (e j) (f w).1 ≠ jumpCut (e n) (f w).1)) ∧
      jumpCut (e n) (f w).1 < (t : ℝ≥0∞) ↔
    jumpCutHistory (e n) (g w) ∈ B ∧
      (∀ j : Fin n, jumpCut (e j) (g w).1 ≠ jumpCut (e n) (g w).1) ∧
        jumpCut (e n) (g w).1 < (t : ℝ≥0∞)
  have hlt (j : ℕ) : jumpCut (e j) (f w).1 < (t : ℝ≥0∞) ↔
      jumpCut (e j) (g w).1 < (t : ℝ≥0∞) := jumpCut_lt_congr_prefix (e j) hp
  by_cases ht : jumpCut (e n) (f w).1 < (t : ℝ≥0∞)
  · have hn := jumpCut_eq_of_lt_of_prefix (e n) hp ht
    have htime : (jumpCut (e n) (f w).1).toNNReal ≤ t :=
      ENNReal.coe_le_coe.mp (by rw [ENNReal.coe_toNNReal (ne_top_of_lt ht)]; exact ht.le)
    have hh : jumpCutHistory (e n) (f w) = jumpCutHistory (e n) (g w) := by
      unfold jumpCutHistory
      rw [← hn]
      let s₀ := (jumpCut (e n) (f w).1).toNNReal
      have hprefix : N5.driverPrefix s₀ (f w) = N5.driverPrefix s₀ (g w) := by
        apply Subtype.ext
        funext s
        exact hp _ ((min_le_right _ _).trans htime)
      exact congrArg (fun v => (s₀, v)) hprefix
    have hj (j : Fin n) : jumpCut (e j) (f w).1 ≠ jumpCut (e n) (f w).1 ↔
        jumpCut (e j) (g w).1 ≠ jumpCut (e n) (g w).1 := by
      by_cases hjt : jumpCut (e j) (f w).1 < (t : ℝ≥0∞)
      · rw [jumpCut_eq_of_lt_of_prefix (e j) hp hjt, hn]
      · exact iff_of_true (ne_of_gt (ht.trans_le (le_of_not_gt hjt)))
          (ne_of_gt (((hlt n).mp ht).trans_le (le_of_not_gt (mt (hlt j).mpr hjt))))
    simp only [ht, (hlt n).mp ht, hh, hj, and_true]
  · have hnot := mt (hlt n).mpr ht
    simp [ht, hnot]

/-- Strong Markov restart at an enumerated jump, on any event determined
by the stopped raw history. -/
theorem map_driverRestart_jumpCut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (i : JumpCutIndex) {A : Set Ω} (hAm : MeasurableSet A)
    (hA : N6.BeforeCut ξ (fun w => jumpCut i (ξ w)) A) :
    let τ (w : Ω) := jumpCut i (ξ w)
    let E := A ∩ {w | τ w < ζ w}
    (μ.restrict E).map
        (fun w => (futurePath (ξ w) (τ w).toNNReal, ζ w - ((τ w).toNNReal : ℝ≥0∞))) =
      μ E • μ.map (fun w => (ξ w, ζ w)) :=
  N6.map_driverRestart_stopped hξ (measurable_jumpCut hξ.measurable hξ.cadlag i) hAm hA

end GrowthFragmentationMartingales.N21
