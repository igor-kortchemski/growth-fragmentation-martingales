/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPhysicalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling

public section

open Set MeasureTheory
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21 T68R

/-- The restarted mother and daughter, read in binary addresses,
together with the shifted leaf of the daughter. -/
abbrev TaggedBinarySwitch :=
  PhysicalSwitchHistory × ((ℝ≥0 → List Bool → ℝ) × ((ℝ≥0 → List Bool → ℝ) × (ℕ → ℕ)))

/-- The two restarting branches can be read with one fixed absolute
cutoff, even when their positive restart masses are selected from the
stopped prefix. -/
theorem exists_taggedBinarySwitch_observation (α b : ℝ) :
    ∃ B : TaggedPhysicalSwitch → TaggedBinarySwitch, Measurable B ∧
      ∀ {x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) (A D : DrivingArray) (ℓ : ℕ → ℕ),
      let m := switchMass x H
      let z := switchBirthSize α hx H
      let yA := fun u => (A u).1.1
      let lA := fun u => (A u).2
      let yD := fun u => (D u).1.1
      let lD := fun u => (D u).2
      (∀ u, IsCadlag (cell α m yA lA u) ∧ b ∉ rationalPrefixInfima (cell α m yA lA u)) →
      (∀ u, IsCadlag (cell α z yD lD u) ∧ b ∉ rationalPrefixInfima (cell α z yD lD u)) →
      (∀ t, (retainedBirths α m b yA lA t).Finite) →
      (∀ t, (retainedBirths α z b yD lD t).Finite) →
      B (physicalSwitchOfRows α hx H A (D, ℓ)) =
        (((switchAge α x H, (switchPrefix α hx H).1), z),
          (cellBinaryReadout α m b yA lA, cellBinaryReadout α z b yD lD, ℓ)) := by
  obtain ⟨F, hF, hf⟩ := exists_cellBinaryReadout_observation α b
  let B (p : TaggedPhysicalSwitch) : TaggedBinarySwitch :=
    (p.1, F p.2.1, F p.2.2.1, p.2.2.2)
  refine ⟨B, measurable_fst.prodMk ((hF.comp measurable_snd.fst).prodMk
    ((hF.comp measurable_snd.snd.fst).prodMk measurable_snd.snd.snd)), ?_⟩
  intro x hx H A D ℓ m z yA lA yD lD hA hD hfinA hfinD
  have heA : F (drivingCells α m A) = cellBinaryReadout α m b yA lA :=
    hf m yA lA (fun u => (A u).1.2) hA hfinA
  have heD : F (drivingCells α z D) = cellBinaryReadout α z b yD lD :=
    hf z yD lD (fun u => (D u).1.2) hD hfinD
  change (_, F (drivingCells α m A), F (drivingCells α z D), ℓ) = _
  rw [heA, heD]
  rfl

/-- At the lower root the area tilt has the same physical cell and
leaf observation as the canonical tilted tree. -/
theorem map_observe_eq_reassembled_of_isAreaTiltedLaw
    {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {ν : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (h : IsCellDriving c Y L ν)
    {α q wp : ℝ} (x : PositiveMass)
    (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂ν, IsAreaMeasure α x.1 (Y w) (L w) q (A w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw x.1 ν q A P) :
    let hq : c.IsRoot q := ⟨hlo.1.le, hlo.2.2.1⟩
    P.map (observe α x.1 Y L) = (reassembledTilt hξ α x hq had.1).map
      (observe α x.1 (fun (W : Ulam → E) u => ξ (W u)) (fun W u => ζ (W u))) := by
  intro hq
  exact map_taggedCells_eq_of_isCellDriving x.2 hq had.1 h (isCellDriving_iidTree hξ)
    (N20.isTiltedLaw_of_isAreaTiltedLaw h had hlo hA hP)
    (isTiltedLaw_reassembledTilt hξ α x hq had.1)

end GrowthFragmentationMartingales.T68W
