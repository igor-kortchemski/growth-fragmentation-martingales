/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.MarkedLaw
public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N21

theorem measurable_dloc_of_eval {Ω : Type*} [MeasurableSpace Ω] {F : Ω → DLoc}
    (h : ∀ t, Measurable (fun p => (F p).1 t)) : Measurable F := by
  apply Measurable.of_comap_le
  refine (MeasurableSpace.comap_mono N6.dloc_le_comap).trans ?_
  rw [MeasurableSpace.comap_comp]
  exact (Measurable.of_eval h).comap_le

private theorem measurable_spinePath_dloc (α : ℝ) :
    Measurable (fun p : DLoc × DLoc => spinePath α p.1.1 (fun t => ⌊p.2.1 t⌋₊)) := by
  apply Measurable.of_eval
  intro t
  let T (p : DLoc × DLoc) := lampertiTotal α p.1.1 ⊤
  let a (p : DLoc × DLoc) := inverseClock (-α) p.1.1 t
  have hT : Measurable T :=
    (N5.measurable_dloc_lampertiTotal α).comp (measurable_const.prodMk measurable_fst)
  have ha : Measurable a := (N5.measurable_dloc_inverseClock (-α) t).comp measurable_fst
  have hx : Measurable (fun p : DLoc × DLoc => cellProcess α 1 p.1.1 ⊤ t) :=
    N6.measurable_cellProcess_eval measurable_const measurable_fst measurable_const measurable_const α
  have hn : Measurable (fun p : DLoc × DLoc => ⌊p.2.1 (a p)⌋₊) :=
    Nat.measurable_floor.comp (DLoc.measurable_eval₂.comp (measurable_snd.prodMk ha))
  have he (p : DLoc × DLoc) :
      spinePath α p.1.1 (fun r => ⌊p.2.1 r⌋₊) t =
        if (t : ℝ≥0∞) < T p then (cellProcess α 1 p.1.1 ⊤ t, ⌊p.2.1 (a p)⌋₊) else (0, 0) := by
    unfold spinePath
    change (if (t : ℝ≥0∞) < T p then
      (cellProcess α 1 p.1.1 ⊤ t, ⌊p.2.1 (lampertiTime α p.1.1 ⊤ t)⌋₊) else (0, 0)) = _
    split_ifs with ht
    · have hclock : lampertiTime α p.1.1 ⊤ t = a p := by
        unfold lampertiTime a inverseClock
        congr 1
        ext r
        change ((t : ℝ≥0∞) < lampertiClock α p.1.1 ⊤ r) ↔ (t : ℝ≥0∞) < clock (-α) p.1.1 r
        rw [N5.lampertiClock_eq_min p.1.2, lt_min_iff, and_iff_left ht]
      rw [hclock]
    · rfl
  simp only [he]
  exact (hx.prodMk hn).ite (measurableSet_lt measurable_const hT) measurable_const

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {ν' : Measure Ω'} {c : Characteristics} {ω : ℝ}
    {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ} {η' : Ω' → Path} {N' : Ω' → ℝ≥0 → ℕ}

private def markedDLoc (h : IsMarkedDriver c ω η N ν) (p : Ω) : DLoc × DLoc :=
  (⟨η p, h.cadlag p⟩, ⟨fun t => (N p t : ℝ), h.count_cadlag p⟩)

private theorem measurable_markedDLoc (h : IsMarkedDriver c ω η N ν) :
    Measurable (markedDLoc h) :=
  (measurable_dloc_of_eval h.measurable).prodMk (measurable_dloc_of_eval fun t =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (h.measurable_count t))

/-- The Lamperti path of a marked driver is measurable on the evaluation sigma-field. -/
theorem measurable_spinePath (h : IsMarkedDriver c ω η N ν) (α : ℝ) :
    Measurable (fun p => spinePath α (η p) (N p)) := by
  simpa [markedDLoc, Function.comp_def] using
    (measurable_spinePath_dloc α).comp (measurable_markedDLoc h)

/-- The Lamperti path with its mark count has the same law for any two drivers
satisfying the same admissible marked transform. -/
theorem lintegral_spinePath_eq (hc : c.IsAdmissible ω)
    (h : IsMarkedDriver c ω η N ν) (h' : IsMarkedDriver c ω η' N' ν') (α : ℝ)
    {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (spinePath α (η p) (N p)) ∂ν) =
      ∫⁻ p, G (spinePath α (η' p) (N' p)) ∂ν' := by
  let := h.isProbabilityMeasure
  let := h'.isProbabilityMeasure
  have hd := measurable_markedDLoc h
  have hd' := measurable_markedDLoc h'
  have he : ν.map (markedDLoc h) = ν'.map (markedDLoc h') := by
    apply Measure.ext_prod
    intro A B hA hB
    obtain ⟨A', hA', rfl⟩ := N6.dloc_le_comap A hA
    obtain ⟨B', hB', rfl⟩ := N6.dloc_le_comap B hB
    let proj (z : ℝ≥0 → ℝ × ℕ) : Path × Path :=
      (fun t => (z t).1, fun t => (z t).2)
    have hproj : Measurable proj :=
      (Measurable.of_eval fun t => (measurable_pi_apply t).fst).prodMk
        (Measurable.of_eval fun t => (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (measurable_pi_apply t).snd)
    have hh := congrArg (fun M => M (proj ⁻¹' (A' ×ˢ B'))) (markedDriver_pathLaw_eq hc h h')
    rw [Measure.map_apply (Measurable.of_eval fun t => (h.measurable t).prodMk (h.measurable_count t))
        (hproj (hA'.prod hB')),
      Measure.map_apply (Measurable.of_eval fun t => (h'.measurable t).prodMk (h'.measurable_count t))
        (hproj (hA'.prod hB'))] at hh
    rw [Measure.map_apply hd (hA.prod hB), Measure.map_apply hd' (hA.prod hB)]
    exact hh
  let F (p : DLoc × DLoc) := G (spinePath α p.1.1 (fun t => ⌊p.2.1 t⌋₊))
  have hF : Measurable F := hG.comp (measurable_spinePath_dloc α)
  simpa [F, markedDLoc, lintegral_map hF hd, lintegral_map hF hd'] using
    congrArg (fun M => ∫⁻ p, F p ∂M) he

end GrowthFragmentationMartingales.N21
