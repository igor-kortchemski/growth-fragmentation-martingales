/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceCutLimit
public import GrowthFragmentationMartingales.Proofs.T42.FreshSwitchRows
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N6 N21

theorem indepFun_dloc_drivingArray {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {Z : Ω → Path} {F : Ω → DLoc}
    (h : IsCellDriving c ξ ζ μ) (hind : IndepFun Z (fun w => (ξ w, ζ w)) μ)
    (hFe : ∀ᵐ w ∂μ, (F w).1 = Z w) :
    IndepFun F (drivingArray h) μ := by
  let P (w : Ω) := (ξ w, ζ w)
  let Zv (w : Ω) : Path := (F w).1
  have hindv : IndepFun Zv P μ := hind.congr (show Zv =ᵐ[μ] Z from hFe).symm (Filter.EventuallyEq.rfl)
  have hD := measurable_drivingArray h
  have hDP : MeasurableSpace.comap (drivingArray h) inferInstance ≤
      MeasurableSpace.comap P inferInstance := by
    change MeasurableSpace.comap (drivingArray h)
      (⨆ u : Ulam, MeasurableSpace.comap (fun D : DrivingArray => D u) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun w => drivingArray h w u)
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine sup_le ?_ ?_
    · change MeasurableSpace.comap (fun w => N4.driverPath (h.isDriver u) w) (⨆ s : ℝ≥0,
        MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro s
      rw [MeasurableSpace.comap_comp]
      have hm : Measurable (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.1 u s) :=
        (measurable_pi_apply s).comp ((measurable_pi_apply u).comp measurable_fst)
      rw [show (DLoc.eval s ∘ fun w => N4.driverPath (h.isDriver u) w) =
        (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.1 u s) ∘ P from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
    · have hm : Measurable (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.2 u) :=
        (measurable_pi_apply u).comp measurable_snd
      rw [show (Prod.snd ∘ fun w => drivingArray h w u) =
        (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.2 u) ∘ P from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
  have hindD : IndepFun F (drivingArray h) μ := by
    apply indep_of_indep_of_le hindv
    · change MeasurableSpace.comap F (⨆ s : ℝ≥0,
        MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro s
      rw [MeasurableSpace.comap_comp, show (DLoc.eval s ∘ F) = (fun e : Path => e s) ∘ Zv from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
    · exact hDP
  exact hindD

abbrev DriverRows := ℕ → DrivingArray

def daughterDriverRows (D : DrivingArray) : DriverRows :=
  fun j u => D (u ++ [j])

theorem measurable_daughterDriverRows : Measurable daughterDriverRows :=
  Measurable.of_eval fun j => Measurable.of_eval fun u => measurable_pi_apply (u ++ [j])

theorem map_daughterDriverRows {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) :
    μ.map (daughterDriverRows ∘ drivingArray h) =
      Measure.infinitePi (fun _ : ℕ => μ.map (drivingArray h)) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let R (w : Ω) := (drivingArray h w [], daughterDriverRows (drivingArray h w))
  have hm : Measurable R := ((measurable_pi_apply []).prodMk measurable_daughterDriverRows).comp
    (measurable_drivingArray h)
  rw [show daughterDriverRows ∘ drivingArray h = Prod.snd ∘ R from rfl,
    ← Measure.map_map measurable_snd hm]
  change (μ.map (fun w => (drivingArray h w [], fun j u => drivingArray h w (u ++ [j])))).map
    Prod.snd = _
  rw [map_root_daughterArrays h]
  exact measurePreserving_snd.map_eq

/-- Bounded rank tests on a cut entrance population, parametrized by the
entrance path, the cut and the daughter driving arrays. -/
noncomputable def cutEveRankTest (α : ℝ) {k : ℕ} (s : Fin k → ℝ≥0)
    (g : (Fin k → ℕ → ℝ) → ℝ) (p : DLoc × ℝ≥0 × DriverRows) : ℝ :=
  g (fun i => rankedAtom (cutEveSidePopulation p.1.1
    (fun j z d => arrayPop α z (p.2.2 j) d) p.2.1 (s i)))

theorem measurable_cutEveSidePopulation (α : ℝ) :
    Measurable (fun (p : DLoc × ℝ≥0 × DriverRows) =>
      cutEveSidePopulation p.1.1 (fun j z d => arrayPop α z (p.2.2 j) d) p.2.1) := by
  apply Measurable.of_eval
  intro t
  let d : KilledDriver := (⟨fun _ => 0, IsCadlag.const⟩, 0)
  let A (p : DLoc × ℝ≥0 × DriverRows) := assembleDrivers d p.2.2
  have hm : Measurable A := measurable_assembleDrivers.comp (measurable_const.prodMk measurable_snd.snd)
  have he (p : DLoc × ℝ≥0 × DriverRows) :
      cutEveSidePopulation p.1.1 (fun j z t => arrayPop α z (p.2.2 j) t) p.2.1 t =
      pointPopulation (cutEveCell α p.1.1 (fun u => (A p u).1.1) (fun u => (A p u).2) p.2.1 t) := by
    rw [← cutEveSidePopulation_eq_pointPopulation]
    simp only [A, assembleDrivers_append, arrayPop]
  simp_rw [he, pointPopulation]
  apply measurable_sum_measure
  intro v
  exact measurable_liveAtom.comp ((measurable_cutEveCell_array α t v).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk hm)))

theorem measurable_cutEveRankTest (α : ℝ) {k : ℕ} (s : Fin k → ℝ≥0)
    {g : (Fin k → ℕ → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (cutEveRankTest α s g) :=
  hg.comp (Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_rankedAtom j).comp ((measurable_pi_apply (s i)).comp
      (measurable_cutEveSidePopulation α)))

end GrowthFragmentationMartingales.N28
