/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellPartition
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryConditionalSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSuccessor

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- At every selected cell split the inherited cutoff is admissible
and the two conditional restart observations are separated. -/
theorem ae_ordinaryCellParent_admissible_disjoint
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex)
    {θ : ℝ} (hθ : 1 < θ) {b : ℝ≥0} (hb : 0 < b)
    {speed : ℝ≥0} (hv : 0 < speed) (D : ℕ)
    (hpath : ∀ᵐ w ∂μ, (∀ u, IsCadlag (cellAt (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      (∀ u, IsCadlag (cell (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      ∀ b > (0 : ℝ), ∀ T, (retainedBirths (1 - θ) 1 b (ξ w) (ζ w) T).Finite)
    {B : Set ℝ} (hB : B.Countable)
    (hgood : ∀ r > (0 : ℝ), r ∉ B → ∀ᵐ w ∂μ.map (drivingArray hξ), RawUnitGood (1 - θ) r w) :
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let R := unitRestartObservationLaw θ speed D M
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (drivingArray hξ w [])
    ∀ᵐ w ∂μ, (P w).1 = true →
      (∀ i, (b : ℝ) / (P w).2.2.1 i ∈ Ioo (0 : ℝ) 1 \ B) ∧
      ∀ᵐ z ∂((R (b / (P w).2.2.1 false) : Measure (BinaryDepthObservation D)).prod
        (R (b / (P w).2.2.1 true) : Measure (BinaryDepthObservation D))),
        ∀ (i j : cutoffAddresses D) t, (P w).2.1 < t →
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) true) r j) t = 0 := by
  intro M R P
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let d (w : Ω) := drivingArray hξ w []
  let E (n : ℕ) := d ⁻¹' ordinaryRawSplitEvent e 1 b n
  let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hE (n : ℕ) : MeasurableSet (E n) := hd (measurableSet_ordinaryRawSplitEvent e 1 hb n)
  have hH (n : ℕ) : Measurable (H n) := (measurable_jumpCutHistory (e n)).comp hd.fst
  have H (n : ℕ) : ∀ᵐ w ∂μ.restrict (E n), (∀ i, (b : ℝ) / (P w).2.2.1 i ∈ Ioo (0 : ℝ) 1 \ B) ∧
      ∀ᵐ z ∂((R (b / (P w).2.2.1 false) : Measure (BinaryDepthObservation D)).prod
        (R (b / (P w).2.2.1 true) : Measure (BinaryDepthObservation D))),
        ∀ (i j : cutoffAddresses D) t, (P w).2.1 < t →
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) true) r j) t = 0 := by
    have hlive (w : Ω) (h : w ∈ E n) : jumpCut (e n) (ξ w []) < ζ w [] := h.1.2
    have hraw (w : Ω) (h : w ∈ E n) : FirstRetainedRawSplit 1 b (H n w).1 (H n w).2.1 := h.2
    have ha := ae_stoppedHistory_switch_cutoffs_admissible (α := 1 - θ) (hξ.isDriver []) (e n)
      (hE n) hlive zero_lt_one hb hB hraw
    have hs := ae_stoppedHistory_unitRestartObservationLaw_disjoint hξ (e n) (hE n) hlive hθ zero_lt_one hb
      hv D hraw hpath hB hgood
    filter_upwards [ae_restrict_mem (hE n), ae_of_ae_map (hH n).aemeasurable ha,
      ae_of_ae_map (hH n).aemeasurable hs] with w hw ha hs
    rw [show P w = rawSplitParent (1 - θ) speed zero_lt_one (H n w) from ordinaryCellParent_some θ speed e zero_lt_one hw]
    exact ⟨fun i => Bool.rec ha.1 ha.2 i, hs⟩
  have hg (n : ℕ) := (ae_restrict_iff' (hE n)).mp (H n)
  filter_upwards [ae_all_iff.mpr hg] with w hw ht
  cases h : ordinaryRawSplitIndex e 1 b (d w) with
  | none =>
    change (ordinaryCellParent θ speed e zero_lt_one b (d w)).1 = true at ht
    simp only [ordinaryCellParent, h, Bool.false_eq_true] at ht
  | some n => exact hw n ((ordinaryRawSplitIndex_eq_some_iff e 1 b _ n).mp h)

/-- The cell test can be pulled back to a space carrying a coupling
with maps. Its expectation is the original chronological cell law. -/
theorem lintegral_ordinaryCellParent_jointLaw_on_coupling
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ρ : Measure W}
    [IsProbabilityMeasure μ]
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {θ q : ℝ} (hq : c.IsRoot q) (hq0 : 0 ≤ q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {b : ℝ≥0} (hb : 0 < b) {speed : ℝ≥0} (hv : 0 < speed) (D : ℕ)
    {J : W → Ω} (hJ : MeasurePreserving J ρ μ)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (drivingArray hξ w [])
    let M := μ.map (drivingArray hξ)
    let R := unitRestartObservationLaw θ speed D M
    let Z (w : Ω) (t : ℝ≥0) (i : cutoffAddresses (D + 1)) :=
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) i.val
    (∀ᵐ w ∂μ, jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧
      (∀ j : ℕ, 0 < ζ w [j]) ∧ (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) ∧
      RegularWatchCutoff b (g w)) →
    (∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    AEPath μ Z →
    (∫⁻ z : BinaryDepthObservation (D + 1), f z.1 ∂(jointLaw μ Z (fun _ => ()) : Measure _)) =
      ∫⁻ w, ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
        f (joinedRestartPath θ D (P (J w), z.1.1, z.2.1))
        ∂((R (b / (P (J w)).2.2.1 false) : Measure _).prod (R (b / (P (J w)).2.2.1 true) : Measure _)) ∂ρ := by
  intro α g P M R Z hgood hM hZ
  let T (w : Ω) := ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
        f (joinedRestartPath θ D (P w, z.1.1, z.2.1))
        ∂((R (b / (P w).2.2.1 false) : Measure _).prod (R (b / (P w).2.2.1 true) : Measure _))
  have hT : AEMeasurable T μ :=
    aemeasurable_lintegral_ordinaryCellParent_join hξ hq0 hb e he D hv hf hgood hZ
  have hF : Measurable (fun z : BinaryDepthObservation (D + 1) => f z.1) := hf.comp measurable_fst
  rw [toMeasure_jointLaw, lintegral_map' hF.aemeasurable
    (hZ.aemeasurable_pairPath aemeasurable_const)]
  change (∫⁻ w, f (CadlagPath.ofFun (Z w)) ∂μ) = ∫⁻ w, T (J w) ∂ρ
  calc
    _ = ∫⁻ w, T w ∂μ := lintegral_ordinaryCellParent_join hξ D₀ hq hq0 hneg hb e he D hv f hf hgood hM
    _ = _ := by
      rw [← hJ.map_eq]
      exact lintegral_map' (hJ.map_eq.symm ▸ hT) hJ.measurable.aemeasurable

end GrowthFragmentationMartingales.T68R
