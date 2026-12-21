/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart
public import GrowthFragmentationMartingales.Proofs.T68R.ActiveRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedSplitDates

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal

namespace GrowthFragmentationMartingales.T68R

open N6 N21

/-- Transfer a conull measurable set by a single test of its complement. -/
theorem ae_mem_of_lintegral_indicator_eq
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {ν : Measure V} {f : W → V} (hf : Measurable f)
    {A : Set V} (hA : MeasurableSet A) (ha : ∀ᵐ v ∂ν, v ∈ A)
    (h : (∫⁻ w, Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (f w) ∂μ) =
      ∫⁻ v, Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v ∂ν) :
    ∀ᵐ w ∂μ, f w ∈ A := by
  classical
  have he : (fun w => Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (f w)) =
      (f ⁻¹' Aᶜ).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
  rw [he, lintegral_indicator (hf hA.compl), lintegral_indicator hA.compl,
    setLIntegral_one, setLIntegral_one] at h
  have hz : ν Aᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (ha.mono fun _ hv => notMem_compl_iff.mpr hv)
  exact (measure_eq_zero_iff_ae_notMem.mp (h.trans hz)).mono
    fun _ hw => notMem_compl_iff.mp hw

private theorem indicator_congr_membership
    {V : Type*} {A : Set V} {v w : V} (h : v ∈ A ↔ w ∈ A) :
    Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v =
      Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) w := by
  classical
  simp only [Set.indicator_apply]
  exact if_congr h.not rfl rfl

/-- The selected history, restarted mother, selected daughter and earlier daughters. -/
abbrev SelectedSwitchRows := (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))

private theorem ae_mem_of_active_test_integrals
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {ν : Measure SelectedSwitchRows}
    {G : W → SelectedSwitchRows} (hG : Measurable G)
    {α x : ℝ} (hx : 0 < x)
    (testLaw : ∀ (F : SelectedSwitchRows → ℝ≥0∞), Measurable F →
      (∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
        (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
          (motherPath α (switchMass x H) R) k → D k = D' k) → F (H, switchTrees R D) = F (H, switchTrees R D')) →
      (∫⁻ w, F (G w) ∂μ) = ∫⁻ v, F v ∂ν)
    {A : Set SelectedSwitchRows} (hA : MeasurableSet A)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
      ((H, switchTrees R D) ∈ A ↔ (H, switchTrees R D') ∈ A))
    (ha : ∀ᵐ v ∂ν, v ∈ A) :
    ∀ᵐ w ∂μ, G w ∈ A :=
  ae_mem_of_lintegral_indicator_eq hG hA ha
    (testLaw _ (measurable_const.indicator hA.compl)
      (fun H R D D' h => indicator_congr_membership (hrows H R D D' h)))

/-- The conull events detectable from active rows carry over from the
independent restart law to the selected rows of the original tree. -/
theorem ae_mem_firstRetainedRawSplit_of_switch_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q b : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    {A : Set SelectedSwitchRows} (hA : MeasurableSet A)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
      ((H, switchTrees R D) ∈ A ↔ (H, switchTrees R D') ∈ A)) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    (∀ᵐ p ∂((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))), p ∈ A) →
    ∀ᵐ w ∂μ.restrict E, (H w, originalSwitchTrees α hx D₀ (e n) (d w)
      (fun j u => drivingArray hξ w (u ++ [j]))) ∈ A := by
  intro d H E M ha
  let Y (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
  let O (p : KilledDriver × (ℕ → DrivingArray)) := originalSwitchTrees α hx D₀ (e n) p.1 p.2
  let G (w : Ω) : SelectedSwitchRows := (H w, O (d w, Y w))
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hY : Measurable Y := Measurable.of_eval fun j => Measurable.of_eval fun u =>
    (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ)
  have hO : Measurable O := measurable_originalSwitchTrees α hx D₀ (e n)
  have hDY : Measurable (fun w : Ω => (d w, Y w)) := hd.prodMk hY
  have hOY : Measurable (fun w : Ω => O (d w, Y w)) := hO.comp hDY
  have hG : Measurable G := hH.prodMk hOY
  let ν : Measure SelectedSwitchRows :=
    ((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))
  change ∀ᵐ w ∂μ.restrict E, G w ∈ A
  refine ae_mem_of_active_test_integrals (μ := μ.restrict E) (ν := ν) (G := G)
    (α := α) hG hx ?_ hA hrows ha
  intro F hF hrows'
  exact lintegral_firstRetainedRawSplit_switchTrees (α := α) hξ D₀ hx hq hneg hb e n hF hrows'

end GrowthFragmentationMartingales.T68R
