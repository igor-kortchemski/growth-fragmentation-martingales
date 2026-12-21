/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SegmentKernel
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

/-- On càdlàg paths, evaluation at a variable time has a measurable
representative in the raw evaluation sigma-field. -/
theorem exists_measurable_cadlag_eval :
    ∃ E : Path × ℝ≥0 → ℝ, Measurable E ∧
      ∀ (f : DLoc) (t : ℝ≥0), E (f.1, t) = f.1 t := by
  let project : DLoc × ℝ≥0 → Path × ℝ≥0 := Prod.map (fun f => f.1) id
  have hm : Measurable[(inferInstance : MeasurableSpace (Path × ℝ≥0)).comap project]
      (fun p : DLoc × ℝ≥0 => p.1.1 p.2) := by
    refine DLoc.measurable_eval₂.mono ?_ le_rfl
    change (inferInstance : MeasurableSpace DLoc).prod (inferInstance : MeasurableSpace ℝ≥0) ≤
      ((inferInstance : MeasurableSpace Path).prod (inferInstance : MeasurableSpace ℝ≥0)).comap project
    rw [show project = Prod.map (fun f : DLoc => f.1) id from rfl, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id]
    exact sup_le_sup_right (MeasurableSpace.comap_mono N6.dloc_le_comap) _
  obtain ⟨E, hE, h⟩ := hm.exists_eq_measurable_comp
  exact ⟨E, hE, fun f t => (congrFun h (f, t)).symm⟩

/-- The absolute birth time associated with the n-th segment. -/
@[expose] def segmentTime (r : ℕ → TagSegment) (n : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range n, (r j).1.1

theorem segmentTime_succ (r : ℕ → TagSegment) (n : ℕ) :
    segmentTime r (n + 1) = segmentTime r n + (r n).1.1 :=
  Finset.sum_range_succ _ _

theorem measurable_segmentTime (n : ℕ) :
    Measurable (fun r : ℕ → TagSegment => segmentTime r n) := by
  unfold segmentTime
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).fst.fst

private theorem monotone_segmentTime (r : ℕ → TagSegment) : Monotone (segmentTime r) :=
  monotone_nat_of_le_succ fun n => by rw [segmentTime_succ]; exact le_self_add

@[expose] def InSegment (r : ℕ → TagSegment) (t : ℝ≥0) (n : ℕ) : Prop :=
  segmentTime r n ≤ t ∧ t < segmentTime r (n + 1)

private theorem eq_of_inSegment {r : ℕ → TagSegment} {t : ℝ≥0} {n m : ℕ}
    (hn : InSegment r t n) (hm : InSegment r t m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hn.2.trans_le ((monotone_segmentTime r) h |>.trans hm.1)).false.elim
  · exact h
  · exact (hm.2.trans_le ((monotone_segmentTime r) h |>.trans hn.1)).false.elim

/-- Concatenate the strict segment histories, recording the generation and
sending times outside the union of the birth intervals to the cemetery. -/
@[expose] noncomputable def concatPath (E : Path × ℝ≥0 → ℝ) (r : ℕ → TagSegment) (t : ℝ≥0) :
    ℝ × ℕ := open Classical in
  if h : ∃ n, InSegment r t n then
    (E ((r h.choose).1.2, t - segmentTime r h.choose), h.choose)
  else (0, 0)

theorem concatPath_eq_of_segment (E : Path × ℝ≥0 → ℝ) {r : ℕ → TagSegment} {t : ℝ≥0} {n : ℕ}
    (hl : segmentTime r n ≤ t) (hu : t < segmentTime r (n + 1)) :
    concatPath E r t = (E ((r n).1.2, t - segmentTime r n), n) := by
  have h : ∃ k, InSegment r t k := ⟨n, hl, hu⟩
  rw [concatPath, dite_eq_left h, eq_of_inSegment h.choose_spec ⟨hl, hu⟩]

theorem measurable_concatPath {E : Path × ℝ≥0 → ℝ} (hE : Measurable E) :
    Measurable (concatPath E) := by
  apply Measurable.of_eval
  intro t
  let J (n : ℕ) := {r : ℕ → TagSegment | InSegment r t n}
  let D := (⋃ n, J n)ᶜ
  let F (n : ℕ) (r : ℕ → TagSegment) := (E ((r n).1.2, t - segmentTime r n), n)
  have ht : Measurable (fun _ : ℕ → TagSegment => t) := measurable_const
  have hJ (n : ℕ) : MeasurableSet (J n) := by
    change MeasurableSet ({r | segmentTime r n ≤ t} ∩ {r | t < segmentTime r (n + 1)})
    have hlt : MeasurableSet {r : ℕ → TagSegment | t < segmentTime r (n + 1)} :=
      measurableSet_lt ht (measurable_segmentTime (n + 1))
    exact (measurableSet_le (measurable_segmentTime n) ht).inter hlt
  have hD : MeasurableSet D := (MeasurableSet.iUnion hJ).compl
  have hF (n : ℕ) : Measurable (F n) := (hE.comp
    ((measurable_pi_apply n).fst.snd.prodMk (measurable_const.sub (measurable_segmentTime n)))).prodMk
      measurable_const
  intro S hS
  have he : (fun r => concatPath E r t) ⁻¹' S =
      {r | r ∈ D ∧ (0, 0) ∈ S} ∪ ⋃ n, J n ∩ F n ⁻¹' S := by
    ext r
    by_cases hr : ∃ n, InSegment r t n
    · obtain ⟨n, hn⟩ := hr
      have hnd : r ∉ D := by
        exact fun h => h (mem_iUnion.mpr ⟨n, hn⟩)
      simp only [mem_preimage, mem_union, mem_ofPred_eq, hnd, false_and, false_or, mem_iUnion]
      constructor
      · intro hp
        refine ⟨n, hn, ?_⟩
        change F n r ∈ S
        change concatPath E r t ∈ S at hp
        rw [concatPath_eq_of_segment E hn.1 hn.2] at hp
        exact hp
      · rintro ⟨k, hk, hp⟩
        rw [concatPath_eq_of_segment E hk.1 hk.2]
        exact hp
    · have hrd : r ∈ D := fun h => by
        obtain ⟨n, hn⟩ := mem_iUnion.mp h
        exact hr ⟨n, hn⟩
      have hzero : concatPath E r t = (0, 0) := dite_eq_right hr
      simp only [mem_preimage, hzero, mem_union, mem_ofPred_eq, hrd, true_and, mem_iUnion]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨n, hn, _⟩ => (hr ⟨n, hn⟩).elim⟩
  rw [he]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun n => (hJ n).inter (hF n hS))
  by_cases hz : (0, 0) ∈ S
  · simpa [hz] using hD
  · simp [hz]

/-- A sequence of segments agreeing with the ancestral birth times and
the cell values on their open upper endpoints reconstructs the frozen tag. -/
theorem concatPath_eq_taggedPath {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {r : ℕ → TagSegment} {E : Path × ℝ≥0 → ℝ}
    (hb : ∀ n, (segmentTime r n : ℝ≥0∞) = birthTime α x y ζ (leafAncestor ℓ n))
    (hval : ∀ n t, segmentTime r n ≤ t → t < segmentTime r (n + 1) →
      E ((r n).1.2, t - segmentTime r n) = cellAt α x y ζ (leafAncestor ℓ n) t) :
    concatPath E r = taggedPath α x y ζ ℓ := by
  funext t
  by_cases ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ
  · obtain ⟨n, hn, hn'⟩ := exists_birthInterval_of_lt_leafBirthTime ht
    have hl := ENNReal.coe_le_coe.mp (by rwa [hb n] :
      (segmentTime r n : ℝ≥0∞) ≤ (t : ℝ≥0∞))
    have hu := ENNReal.coe_lt_coe.mp (by rwa [hb (n + 1)] :
      (t : ℝ≥0∞) < (segmentTime r (n + 1) : ℝ≥0∞))
    rw [concatPath_eq_of_segment E hl hu, taggedPath_eq_of_birthInterval hn hn', hval n t hl hu]
  · have hn : ¬ ∃ n, InSegment r t n := by
      rintro ⟨n, _, hn⟩
      apply ht
      exact (hb (n + 1) ▸ ENNReal.coe_lt_coe.mpr hn).trans_le
        (le_iSup (fun k => birthTime α x y ζ (leafAncestor ℓ k)) _)
    rw [concatPath, dite_eq_right hn, taggedPath, ite_eq_right ht]

end GrowthFragmentationMartingales.N21
