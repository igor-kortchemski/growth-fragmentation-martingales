/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (clock)

namespace GrowthFragmentationMartingales.N17

/-- A measurable observation of a càdlàg path with extra measurable
parameters has a measurable version on raw paths. The version agrees at
every càdlàg path and every parameter. -/
theorem exists_measurable_rawPath_observation {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {F : DLoc × A → B} (hF : Measurable F) :
    ∃ G : Path × A → B, Measurable G ∧ ∀ (f : DLoc) a, G (f.1, a) = F (f, a) := by
  let π := Prod.map (fun f : DLoc => f.1) (id : A → A)
  have he : MeasurableSpace.comap π inferInstance = (inferInstance : MeasurableSpace (DLoc × A)) := by
    change ((inferInstance : MeasurableSpace Path).prod (inferInstance : MeasurableSpace A)).comap
      (Prod.map (fun f : DLoc => f.1) (id : A → A)) =
        (inferInstance : MeasurableSpace DLoc).prod (inferInstance : MeasurableSpace A)
    rw [MeasurableSpace.comap_prodMap, ← dloc_measurableSpace_eq_comap, MeasurableSpace.comap_id]
  have hm : Measurable[MeasurableSpace.comap π inferInstance] F := he.symm ▸ hF
  obtain ⟨G, hG, hEq⟩ := hm.exists_eq_measurable_comp
  exact ⟨G, hG, fun f a => (congrFun hEq (f, a)).symm⟩

/-- The physical clock can be evaluated measurably from a raw stopped mark
and agrees with the clock of the càdlàg representative. -/
theorem exists_measurable_rawPath_eventTime (α : ℝ) :
    ∃ G : Path × (ℝ × ℝ≥0) → ℝ≥0, Measurable G ∧
      ∀ (f : DLoc) x t, G (f.1, (x, t)) = N5.eventTime α x f.1 t := by
  let F (p : DLoc × (ℝ × ℝ≥0)) := N5.eventTime α p.2.1 p.1.1 p.2.2
  have hc : Measurable (fun p : DLoc × (ℝ × ℝ≥0) => clock (-α) p.1.1 p.2.2) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
      (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hs : Measurable (fun p : DLoc × (ℝ × ℝ≥0) => N5.clockScale α p.2.1) :=
    measurable_real_toNNReal.comp ((measurable_fst.comp measurable_snd).pow_const α)
  obtain ⟨G, hG, hEq⟩ := exists_measurable_rawPath_observation (F := F)
    (hc.ennreal_toNNReal.div hs)
  exact ⟨G, hG, fun f x t => hEq f (x, t)⟩

/-- A single measurable version evaluates a Lamperti cell from a raw stopped
mark at all masses and times of its càdlàg representative. -/
theorem exists_measurable_rawPath_cellProcess (α : ℝ) :
    ∃ G : Path × (Ioi (0 : ℝ) × ℝ≥0) → ℝ, Measurable G ∧
      ∀ (f : DLoc) (x : Ioi (0 : ℝ)) t, G (f.1, (x, t)) = cellProcess α x f.1 ⊤ t := by
  let F (p : DLoc × (Ioi (0 : ℝ) × ℝ≥0)) := cellProcess α p.2.1 p.1.1 ⊤ p.2.2
  have hF : Measurable F := measurable_cellProcess_top measurable_fst
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    (fun p => p.2.1.2) (measurable_snd.comp measurable_snd) α
  obtain ⟨G, hG, hEq⟩ := exists_measurable_rawPath_observation hF
  exact ⟨G, hG, fun f x t => hEq f (x, t)⟩


/-- Before the physical cycle boundary, the stopped mark determines the
cell value. The residual driver is needed only at and after the boundary. -/
theorem cellProcess_eq_passageMark_before_cut {α x : ℝ} (hx : 0 < x)
    (f : DLoc) (a : ℝ) {t : ℝ≥0}
    (ht : t < N5.eventTime α x f.1 (upperPassage a f.1).toNNReal) :
    cellProcess α x f.1 ⊤ t = cellProcess α x (passageMark a f.1).2.2 ⊤ t := by
  let T := (upperPassage a f.1).toNNReal
  have hc : ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) f.1 T := by
    rw [← N5.clockScale_eventTime f.2 hx T]
    exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left ht (N5.clockScale_pos hx))
  change cellProcess α x f.1 ⊤ t = cellProcess α x (N5.driverPrefix T f).1 ⊤ t
  exact N5.cellProcess_eq_prefix hx f hc ENNReal.coe_lt_top

/-- The passage clock ending a stopped mark is the clock ending its original
cycle. -/
theorem eventTime_passageMark (α x : ℝ) (f : DLoc) (a : ℝ) :
    let T := (upperPassage a f.1).toNNReal
    N5.eventTime α x (passageMark a f.1).2.2 T = N5.eventTime α x f.1 T := by
  let T := (upperPassage a f.1).toNNReal
  change N5.eventTime α x (N5.driverPrefix T f).1 T = N5.eventTime α x f.1 T
  simp only [N5.eventTime, N5.clock_driverPrefix f (le_refl T) (-α)]

end GrowthFragmentationMartingales.N17
