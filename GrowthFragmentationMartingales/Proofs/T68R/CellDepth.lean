/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.DepthApproximation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

private theorem isCadlag_survivalMask {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    (a : ℝ≥0) (b : ℝ) (P : Prop) :
    IsCadlag (fun t : ℝ≥0 => if P ∧ (∀ s ≤ t - a, b < f s) then (1 : ℝ) else 0) := by
  classical
  let live (t : ℝ≥0) := P ∧ (∀ s ≤ t - a, b < f s)
  let v (t : ℝ≥0) := if live t then (1 : ℝ) else 0
  have hlive : Antitone live := fun t s h hs =>
    ⟨hs.1, fun u hu => hs.2 u (hu.trans (tsub_le_tsub_right h _))⟩
  change IsCadlag v
  constructor
  · intro t
    change Tendsto v (𝓝[>] t) (𝓝 (v t))
    by_cases h : live t
    · have hft : b < f (t - a) := h.2 _ le_rfl
      obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf _).tendsto (Ioi_mem_nhds hft))
      have hnear : ∀ᶠ s in 𝓝[>] t, s - a < r :=
        (((continuous_id.sub continuous_const).tendsto t).eventually (Iio_mem_nhds hr)).filter_mono
          nhdsWithin_le_nhds
      rw [show v t = 1 from ite_eq_left h]
      refine tendsto_const_nhds.congr' (hnear.mono fun s hs => ?_)
      apply Eq.symm
      apply ite_eq_left
      refine ⟨h.1, fun u hu => ?_⟩
      exact (le_or_gt u (t - a)).elim (h.2 u) (fun htu => hI ⟨htu, hu.trans_lt hs⟩)
    · rw [show v t = 0 from ite_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (fun h' => h (hlive (mem_Ioi.mp hs).le h'))).symm
  · intro t
    by_cases h : ∃ s < t, ¬ live s
    · obtain ⟨s, hst, hs⟩ := h
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with u hu
      exact (ite_eq_right (fun h' => hs (hlive (mem_Ioi.mp hu).le h'))).symm
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_left (not_not.mp fun h' => h ⟨u, hu, h'⟩)).symm

/-- Killing a coordinate at the ancestry cutoff preserves càdlàg
regularity. The survival test is right-continuous even at an exact
hit of the cutoff. -/
theorem isCadlag_cellAt_retained {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) (hu : IsCadlag (cellAt α x y ζ u)) :
    IsCadlag (fun t => if cellRetainedAtAge α x y ζ b u (t - (birthTime α x y ζ u).toNNReal)
      then cellAt α x y ζ u t else 0) := by
  classical
  have hf : IsRightContinuous (cell α x y ζ u) := by
    rw [N26.cell_eq_cellProcess']
    exact N26.tendsto_cellProcess_nhdsGT (hy u)
  let a := (birthTime α x y ζ u).toNNReal
  have hmask : IsCadlag (fun t : ℝ≥0 =>
      if cellRetainedAtAge α x y ζ b u (t - a) then (1 : ℝ) else 0) := by
    cases u with
    | nil =>
      convert isCadlag_survivalMask hf a b True using 1
      funext t
      by_cases h : ∀ s ≤ t - a, b < cell α x y ζ [] s
      · exact (ite_eq_left (show cellRetainedAtAge α x y ζ b [] (t - a) from h)).trans
          (ite_eq_left (show True ∧ ∀ s ≤ t - a, b < cell α x y ζ [] s from ⟨trivial, h⟩)).symm
      · exact (ite_eq_right (show ¬ cellRetainedAtAge α x y ζ b [] (t - a) from h)).trans
          (ite_eq_right (show ¬ (True ∧ ∀ s ≤ t - a, b < cell α x y ζ [] s) from fun H => h H.2)).symm
    | cons j u =>
      simpa only [cellRetainedAtAge, and_comm] using isCadlag_survivalMask hf a b
        (cellRetainedAtAge α x y ζ b u (negJumpTime (cell α x y ζ u) j).toNNReal)
  have H := hmask.mul hu
  convert H using 1
  funext t
  by_cases h : cellRetainedAtAge α x y ζ b u (t - a) <;> simp [h, a]

/-- Positive-cutoff ranking is càdlàg whenever the labelled coordinates
are càdlàg and the family is finite above the cutoff on compact intervals. -/
theorem isCadlag_rankedRetainedCellPath_of_compact_finite {α x p b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} (hp : 1 ≤ p) (hx : 0 ≤ x)
    (hy : ∀ u, IsCadlag (y u)) (hc : ∀ u, IsCadlag (cellAt α x y ζ u))
    (hfin : ∀ T : ℝ≥0, {u : Ulam | ∃ t ≤ T, b < cellAt α x y ζ u t}.Finite) :
    IsCadlag (rankedRetainedCellPath α x p b y ζ) := by
  classical
  let z (u : Ulam) (t : ℝ≥0) :=
    if cellRetainedAtAge α x y ζ b u (t - (birthTime α x y ζ u).toNNReal)
    then cellAt α x y ζ u t else 0
  have hz (u : Ulam) (t : ℝ≥0) : 0 ≤ z u t := by
    unfold z
    split
    · exact N26.cellAt_nonneg hx _ _ _ _
    · exact le_rfl
  apply isCadlag_of_compact_approx
  intro T ε hε
  let F := (hfin T).toFinset
  refine ⟨fun t => rankFamily p fun u : F => z u t,
    isCadlag_rankFamily_finset hp F z hz (fun u => isCadlag_cellAt_retained hy u (hc u)), ?_⟩
  intro t ht
  have he : rankedRetainedCellPath α x p b y ζ t = rankFamily p (fun u : F => z u t) := by
    unfold rankedRetainedCellPath
    apply rankFamily_eq_of_injective_zero_extension _ Subtype.val Subtype.coe_injective
    intro u hu
    change z u t ≤ 0
    unfold z
    split
    · rename_i h
      by_cases hborn : birthTime α x y ζ u ≤ t
      · have ht' : b < cellAt α x y ζ u t := by
          rw [cellAt, ite_eq_left hborn]
          cases u with
          | nil => exact h _ le_rfl
          | cons j u => exact h.1 _ le_rfl
        exact (hu ⟨⟨u, (hfin T).mem_toFinset.mpr ⟨t, ht, ht'⟩⟩, rfl⟩).elim
      · rw [cellAt, ite_eq_right hborn]
    · exact le_rfl
  simpa only [he, dist_self] using hε

/-- Every retained birth before a compact horizon is a large observation
at its birth time, so there are only finitely many such births. -/
theorem finite_retained_births_on_compact {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {T : ℝ≥0} (hfin : {u : Ulam | ∃ t ≤ T, b < cellAt α x y ζ u t}.Finite) :
    {u : Ulam | birthTime α x y ζ u ≤ T ∧ cellRetainedAtAge α x y ζ b u 0}.Finite := by
  refine hfin.subset fun u ⟨ht, hu⟩ => ?_
  let a := birthTime α x y ζ u
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have he : (a.toNNReal : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha
  refine ⟨a.toNNReal, ENNReal.coe_le_coe.mp (he.trans_le ht), ?_⟩
  have hborn : birthTime α x y ζ u ≤ (a.toNNReal : ℝ≥0∞) := he.ge
  rw [cellAt, ite_eq_left hborn]
  change b < cell α x y ζ u (a.toNNReal - a.toNNReal)
  rw [tsub_self]
  cases u with
  | nil => exact hu _ le_rfl
  | cons j u => exact hu.1 _ le_rfl

/-- Finite cutoff families have tight Ulam generation under the ordinary
driving law. The depth here counts Ulam generations. -/
theorem tendsto_ordinary_cellGeneration_tail
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α p b : ℝ} (ha : c.IsAdmissible p)
    (hb : 0 < b) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => μ {w | ∃ u : Ulam, D < u.length ∧ ∃ t ≤ T,
      b < cellAt α 1 (ξ w) (ζ w) u t}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  refine tendsto_measure_deep_large_of_ae_finite List.length _ T b
    (N6.measurable_cellAt hξ α 1) (ae_of_all _ fun w u t =>
      N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w) u t) ?_
  filter_upwards [ae_finite_labels_ever_above hξ (α := α) ha zero_le_one hb] with w hw
  exact hw.subset fun u ⟨t, _, ht⟩ => ⟨t, ht.le⟩

/-- The area tilt preserves tightness of the Ulam generation of the
finite cutoff family. -/
theorem tendsto_areaTilted_cellGeneration_tail
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α p r b : ℝ} (ha : c.IsAdmissible p)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))} [IsFiniteMeasure P]
    (hP : IsAreaTiltedLaw 1 μ r Ar P) (hb : 0 < b) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => P {w | ∃ u : Ulam, D < u.length ∧ ∃ t ≤ T,
      b < cellAt α 1 (ξ w.1) (ζ w.1) u t}) atTop (𝓝 0) := by
  refine tendsto_measure_deep_large_of_ae_finite List.length _ T b
    (fun u t => (N6.measurable_cellAt hξ α 1 u t).comp measurable_fst) (ae_of_all _ fun w u t =>
      N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w.1) u t) ?_
  filter_upwards [ae_areaTilted_finite_labels_ever_above hξ (α := α) ha hP hb] with w hw
  exact hw.subset fun u ⟨t, _, ht⟩ => ⟨t, ht.le⟩

/-- Under the upper-root tilt the finite cutoff family has tight Ulam
generation on compact height intervals. -/
theorem tendsto_upperTilted_cellGeneration_tail
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α p b : ℝ} (ha : c.IsAdmissible p) (hα : α ≤ 0)
    {P : Measure (Ω × (ℕ → ℕ))} [IsFiniteMeasure P]
    (hP : IsTiltedLaw α 1 ξ ζ μ p P) (hb : 0 < b) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => P {w | ∃ u : Ulam, D < u.length ∧ ∃ t ≤ T,
      b < cellAt α 1 (ξ w.1) (ζ w.1) u t}) atTop (𝓝 0) := by
  refine tendsto_measure_deep_large_of_ae_finite List.length _ T b
    (fun u t => (N6.measurable_cellAt hξ α 1 u t).comp measurable_fst) (ae_of_all _ fun w u t =>
      N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w.1) u t) ?_
  filter_upwards [ae_upperTilted_finite_labels_above_on_compact ha hα hξ hP] with w hw
  exact (hw T b hb).subset fun u ⟨t, ht, h⟩ => ⟨t, ht, h.le⟩

end GrowthFragmentationMartingales.T68R
