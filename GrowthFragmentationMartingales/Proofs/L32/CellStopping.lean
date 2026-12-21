/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CellRestart
public import GrowthFragmentationMartingales.Proofs.L32.DriverStopping
public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

open N5

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The inverse of the unkilled clock with value infinity at an unreachable reading. -/
@[expose] noncomputable def clockCut (γ : ℝ) (u : ℝ≥0) (y : Path) : ℝ≥0∞ :=
  if (u : ℝ≥0∞) < lifetime γ y then inverseClock γ y u else ⊤

theorem clockCut_lt {γ : ℝ} {u a : ℝ≥0} {y : Path} (hy : IsCadlag y) :
    clockCut γ u y < (a : ℝ≥0∞) ↔ (u : ℝ≥0∞) < clock γ y a := by
  by_cases hu : (u : ℝ≥0∞) < lifetime γ y
  · rw [clockCut, ite_eq_left hu, ENNReal.coe_lt_coe,
      ← (strictMono_clock (γ := γ) hy).lt_iff_lt, clock_inverseClock hy hu]
  · have hn := not_lt.mpr ((clock_lt_lifetime (γ := γ) hy a).le.trans (not_lt.mp hu))
    simp [clockCut, hu, hn]

theorem measurable_clockCut (hξ : IsDriver c ξ ζ μ) (γ : ℝ) (u : ℝ≥0) :
    Measurable (fun w => clockCut γ u (ξ w)) := by
  have hm : Measurable (fun w => lifetime γ (ξ w)) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_lifetime
      (fun f : DLoc => f.2) DLoc.measurable_eval γ).comp (N4.measurable_driverPath hξ)
  exact ((measurable_coe_nnreal_ennreal.comp (measurable_dloc_inverseClock γ u)).comp
    (N4.measurable_driverPath hξ)).ite (measurableSet_lt measurable_const hm) measurable_const

theorem clockCut_lt_killing_iff {α : ℝ} {u : ℝ≥0} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) :
    clockCut (-α) u y < l ↔ (u : ℝ≥0∞) < lampertiTotal α y l := by
  by_cases hl : l = ⊤
  · rw [hl, lampertiTotal_top, clockCut]
    split_ifs with h <;> simp [h]
  · rw [← ENNReal.coe_toNNReal hl, clockCut_lt hy, ENNReal.coe_toNNReal hl, lampertiTotal_eq_clock hl]

private theorem prefix_measurable_past (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap (driverPast ξ a)]
      (fun w => driverPrefix a (N4.driverPath hξ w)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro s
  rw [MeasurableSpace.comap_comp]
  let r : Iic a := ⟨min s a, min_le_right _ _⟩
  change MeasurableSpace.comap ((fun f : Iic a → ℝ => f r) ∘ driverPast ξ a) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le

private theorem beforeCut_clockCut (hξ : IsDriver c ξ ζ μ) {α x : ℝ}
    (hx : 0 < x) (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B) :
    BeforeCut ξ (fun w => clockCut (-α) (clockScale α x * t) (ξ w))
      ((fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B) := by
  intro a
  suffices hm : MeasurableSet[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] ((fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B ∩
        {w | clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞)}) by
    obtain ⟨D, hD, he⟩ := hm
    exact ⟨D, hD, he.symm⟩
  let f (w : Ω) := driverPrefix a (N4.driverPath hξ w)
  have hf := prefix_measurable_past hξ a
  let C := {w | ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (f w).1 a}
  have hC : MeasurableSet[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] C :=
    measurableSet_lt measurable_const ((measurable_dloc_clock _ _).comp hf)
  let Y (w : Ω) (s : Iic t) := cellProcess α x (f w).1 ⊤ s
  have hY : Measurable[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] Y := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Y (⨆ s : Iic t,
      MeasurableSpace.comap (fun f : Iic t → ℝ => f s) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_dloc_cellProcess hx α s).comp (measurable_const.prodMk hf)).comap_le
  rw [show (fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B ∩
      {w | clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞)} = Y ⁻¹' B ∩ C by
    ext w
    have hc : w ∈ C ↔ clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞) := by
      change ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (f w).1 a ↔ _
      rw [clock_driverPrefix (N4.driverPath hξ w) le_rfl, clockCut_lt (hξ.cadlag w)]
      rfl
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ← hc]
    by_cases hw : w ∈ C
    · have he (s : Iic t) : cellProcess α x (ξ w) ⊤ s = Y w s := by
        apply cellProcess_eq_prefix hx (N4.driverPath hξ w) _ ENNReal.coe_lt_top
        have hh : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (ξ w) a :=
          (clockCut_lt (hξ.cadlag w)).mp (hc.mp hw)
        exact (ENNReal.coe_le_coe.mpr (by gcongr; exact s.2)).trans_lt hh
      simp only [hw, and_true, funext he]
    · simp [hw]]
  exact (hY hB).inter hC

/-- Given any event determined by a cell's past, the restarted driver on the part of
the event where the cell is alive has its original joint law, scaled by the mass of
that part of the event. -/
theorem map_cellRestart_restrict (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B) :
    let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
    let E := (fun w (s : Iic t) => cellProcess α x (ξ w) (ζ w) s) ⁻¹' B ∩
      {w | 0 < cellProcess α x (ξ w) (ζ w) t}
    (μ.restrict E).map (fun w => (futurePath (ξ w) (a w), ζ w - (a w : ℝ≥0∞))) =
      μ E • μ.map (fun w => (ξ w, ζ w)) := by
  let τ (w : Ω) := clockCut (-α) (clockScale α x * t) (ξ w)
  let A := (fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B
  have hA : MeasurableSet A :=
    (measurable_pi_iff.mpr fun s : Iic t =>
      (measurable_dloc_cellProcess hx _ _).comp
        (measurable_const.prodMk (N4.measurable_driverPath hξ))) hB
  have hlive (w : Ω) (s : ℝ≥0) :
      0 < cellProcess α x (ξ w) (ζ w) s ↔
        ((clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w) := by
    rw [cellProcess_eq_inverse (hξ.cadlag w) hx]
    split_ifs with hs
    · exact iff_of_true (mul_pos hx (Real.exp_pos _)) hs
    · exact iff_of_false (lt_irrefl _) hs
  have hE : A ∩ {w | τ w < ζ w} =
      (fun w (s : Iic t) => cellProcess α x (ξ w) (ζ w) s) ⁻¹' B ∩
        {w | 0 < cellProcess α x (ξ w) (ζ w) t} := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hlive]
    rw [clockCut_lt_killing_iff (hξ.cadlag w)]
    by_cases ht : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)
    · have he (s : Iic t) :
          cellProcess α x (ξ w) (ζ w) s = cellProcess α x (ξ w) ⊤ s := by
        have hs : ((clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w) :=
          (ENNReal.coe_le_coe.mpr (by gcongr; exact s.2)).trans_lt ht
        rw [cellProcess_eq_inverse (hξ.cadlag w) hx, ite_eq_left hs,
          cellProcess_eq_inverse (hξ.cadlag w) hx, ite_eq_left]
        rw [lampertiTotal_top]
        exact inverseClock_lt_lifetime (hξ.cadlag w) hs
      simp only [A, mem_preimage, funext he]
    · simp only [ht, and_false]
  have h := map_driverRestart_stopped hξ (measurable_clockCut hξ _ _) hA
    (beforeCut_clockCut hξ hx t hB)
  dsimp only at h ⊢
  rwa [← hE]

/-- The restarted driver in the stopped law drives the actual future of the living cell. -/
theorem cellProcess_restart_clockCut {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y l t) (s : ℝ≥0) :
    let a := (clockCut (-α) (clockScale α x * t) y).toNNReal
    cellProcess α x y l (t + s) =
      cellProcess α (cellProcess α x y l t) (futurePath y a) (l - a) s := by
  have hc : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l := by
    by_contra hn
    rw [cellProcess_eq_inverse hy hx, ite_eq_right hn] at ht
    exact (lt_irrefl _) ht
  dsimp only
  rw [clockCut, ite_eq_left (inverseClock_lt_lifetime hy hc), ENNReal.toNNReal_coe]
  exact cellProcess_restart hy hx ht s

end GrowthFragmentationMartingales.N6
