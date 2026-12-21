/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov
public import GrowthFragmentationMartingales.Proofs.L32.SelectedDrivers
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N6

/-- A càdlàg driver equipped with its killing time. -/
abbrev KilledDriver : Type := DLoc × ℝ≥0∞

/-- The driving data for one cell system, indexed by tree addresses. -/
abbrev DrivingArray : Type := Ulam → KilledDriver

private def forgetCadlag : KilledDriver → Path × ℝ≥0∞ := Prod.map (fun p : DLoc => p.1) id

private theorem measurable_forgetCadlag : Measurable forgetCadlag :=
  (measurable_pi_iff.mpr DLoc.measurable_eval).prodMap measurable_id

private theorem comap_forgetCadlag :
    (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap forgetCadlag =
      (inferInstance : MeasurableSpace KilledDriver) := by
  apply le_antisymm measurable_forgetCadlag.comap_le
  change (inferInstance : MeasurableSpace DLoc).prod (inferInstance : MeasurableSpace ℝ≥0∞) ≤
    ((inferInstance : MeasurableSpace Path).prod (inferInstance : MeasurableSpace ℝ≥0∞)).comap
      (Prod.map (fun p : DLoc => p.1) id)
  rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  exact sup_le_sup_right (MeasurableSpace.comap_mono dloc_le_comap) _

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ξ' : Ω' → Path} {ζ : Ω → ℝ≥0∞} {ζ' : Ω' → ℝ≥0∞}

theorem killedDriverLaw_eq (h : IsDriver c ξ ζ μ) (h' : IsDriver c ξ' ζ' μ') :
    μ.map (fun w : Ω => (N4.driverPath h w, ζ w)) =
      μ'.map (fun w : Ω' => (N4.driverPath h' w, ζ' w)) := by
  have hm := (N4.measurable_driverPath h).prodMk h.measurable_lifetime
  have hm' := (N4.measurable_driverPath h').prodMk h'.measurable_lifetime
  have hl := driverPairLaw_eq h h'
  ext S hS
  have hSm : MeasurableSet[(inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap forgetCadlag] S :=
    comap_forgetCadlag.symm ▸ hS
  obtain ⟨B, hB, rfl⟩ := hSm
  rw [Measure.map_apply hm (measurable_forgetCadlag hB),
    Measure.map_apply hm' (measurable_forgetCadlag hB)]
  have he := congrArg (fun M : Measure (Path × ℝ≥0∞) => M B) hl
  rw [Measure.map_apply ((measurable_pi_iff.mpr h.measurable).prodMk h.measurable_lifetime) hB,
    Measure.map_apply ((measurable_pi_iff.mpr h'.measurable).prodMk h'.measurable_lifetime) hB] at he
  exact he

variable {X : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}

/-- The càdlàg carriers retain exactly the independent driving data. -/
@[expose] def drivingArray (h : IsCellDriving c X L μ) (w : Ω) : DrivingArray :=
  fun u => (N4.driverPath (h.isDriver u) w, L w u)

theorem measurable_drivingArray (h : IsCellDriving c X L μ) : Measurable (drivingArray h) :=
  measurable_pi_iff.mpr fun u => (N4.measurable_driverPath (h.isDriver u)).prodMk
    (h.isDriver u).measurable_lifetime

theorem iIndepFun_drivingArray (h : IsCellDriving c X L μ) :
    iIndepFun (fun u w => drivingArray h w u) μ := by
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le (iIndepFun_iff_iIndep _ _ _ |>.mp h.indep)
  intro u
  change (inferInstance : MeasurableSpace KilledDriver).comap _ ≤
    (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap (forgetCadlag ∘ fun w => drivingArray h w u)
  rw [← MeasurableSpace.comap_comp, comap_forgetCadlag]

/-- Joint law of the mother driver and her full daughter-subtree driver arrays. -/
theorem map_root_daughterArrays (h : IsCellDriving c X L μ) :
    μ.map (fun w => (drivingArray h w [], fun j u => drivingArray h w (u ++ [j]))) =
      (μ.map (fun w => drivingArray h w [])).prod
        (Measure.infinitePi fun _ : ℕ => μ.map (drivingArray h)) := by
  have hD (u : Ulam) : Measurable (fun w => drivingArray h w u) :=
    (measurable_pi_apply u).comp (measurable_drivingArray h)
  have hl (u : Ulam) : μ.map (fun w => drivingArray h w u) = μ.map (fun w => drivingArray h w []) :=
    killedDriverLaw_eq (h.isDriver u) (h.isDriver [])
  have hI := iIndepFun_drivingArray h
  have hprod : μ.map (drivingArray h) = Measure.infinitePi fun _ : Ulam =>
      μ.map (fun w => drivingArray h w []) := by
    change μ.map (fun w u => drivingArray h w u) = _
    rw [hI.map_fun_eq_infinitePi_map hD]
    congr 1
    funext u
    exact hl u
  rw [hprod]
  exact map_root_daughterRows hD hI hl

end GrowthFragmentationMartingales.N6
