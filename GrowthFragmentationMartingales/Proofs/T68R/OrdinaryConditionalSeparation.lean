/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.CanonicalDepth

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- Almost every retained split has conditionally separated binary
restart observations from the two fresh driving families. The
stopped-history compensation supplies separation before conditioning. -/
theorem ae_stoppedHistory_unitRestartObservationLaw_disjoint
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (k : JumpCutIndex) {E : Set Ω} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w []) < ζ w [])
    {θ x : ℝ} (hθ : 1 < θ) (hx : 0 < x) {b : ℝ≥0} (hb : 0 < b)
    {speed : ℝ≥0} (hv : 0 < speed) (D : ℕ)
    (hraw : ∀ w ∈ E, let H := jumpCutHistory k (N4.driverPath (hξ.isDriver []) w)
      FirstRetainedRawSplit x b H.1 H.2.1)
    (hpath : ∀ᵐ w ∂μ, (∀ u, IsCadlag (cellAt (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      (∀ u, IsCadlag (cell (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      ∀ b > (0 : ℝ), ∀ T, (retainedBirths (1 - θ) 1 b (ξ w) (ζ w) T).Finite)
    {B : Set ℝ} (hB : B.Countable)
    (hgood : ∀ r > (0 : ℝ), r ∉ B → ∀ᵐ w ∂μ.map (drivingArray hξ), RawUnitGood (1 - θ) r w) :
    let H (w : Ω) := jumpCutHistory k (N4.driverPath (hξ.isDriver []) w)
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let R := unitRestartObservationLaw θ speed D M
    ∀ᵐ h ∂(μ.restrict E).map H,
      let P := rawSplitParent (1 - θ) speed hx h
      let a (i : Bool) := (b : ℝ) / (P.2.2.1 i)
      ∀ᵐ z ∂((R (a false) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit)).prod
        (R (a true) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit))),
        ∀ (i j : cutoffAddresses D) t, P.2.1 < t →
          drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D (P, z.1.1, z.2.1) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D (P, z.1.1, z.2.1) true) r j) t = 0 := by
  intro H M R
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let α := 1 - θ
  let ν := (μ.restrict E).map H
  let σ := μ.prod μ
  have hX : MeasurePreserving (drivingArray hξ) μ M := ⟨measurable_drivingArray hξ, rfl⟩
  have h₀ : MeasurePreserving Prod.fst σ μ := measurePreserving_fst
  have h₁ : MeasurePreserving Prod.snd σ μ := measurePreserving_snd
  have hp₀ := h₀.quasiMeasurePreserving.ae hpath
  have hp₁ := h₁.quasiMeasurePreserving.ae hpath
  have hb' : (0 : ℝ) < b := hb
  have hsep := ae_stoppedHistory_prod_restart_readouts_disjoint (hξ.isDriver []) k hE hlive hx
    (show α < 0 from sub_neg.mpr hθ) hb (isCellDriving_of_measurePreserving hξ h₀)
    (isCellDriving_of_measurePreserving hξ h₁) (hp₀.mono fun _ h => h.1) (hp₁.mono fun _ h => h.1)
    (hp₀.mono fun _ h => h.2.1) (hp₁.mono fun _ h => h.2.1)
    (hp₀.mono fun _ h => h.2.2) (hp₁.mono fun _ h => h.2.2)
  have had := ae_stoppedHistory_switch_cutoffs_admissible (α := α) (hξ.isDriver []) k hE hlive hx hb' hB hraw
  have hH : Measurable H := (measurable_jumpCutHistory k).comp (N4.measurable_driverPath (hξ.isDriver []))
  have hr : ∀ᵐ h ∂ν, FirstRetainedRawSplit x b h.1 h.2.1 :=
    (ae_map_iff hH.aemeasurable (measurableSet_firstRetainedRawSplit x hb')).mpr
      ((ae_restrict_mem hE).mono hraw)
  filter_upwards [Measure.ae_ae_of_ae_prod hsep, had, hr] with h hs ha hr
  let P := rawSplitParent α speed hx h
  let a (i : Bool) := (b : ℝ) / (P.2.2.1 i)
  have hP (i : Bool) : 0 < P.2.2.1 i := by
    have H := firstRetainedRawSplit_lt_switchMasses (α := α) hx hb' h hr
    cases i
    · exact hb'.trans H.1
    · exact hb'.trans H.2
  have ha' (i : Bool) : a i ∈ Ioo (0 : ℝ) 1 \ B := by
    cases i
    · exact ha.1
    · exact ha.2
  let A (p : Ω × Ω) (i : Bool) := if i then drivingArray hξ p.2 else drivingArray hξ p.1
  let F (i : Bool) (w : Ω) := (movingUnitTreePath α speed D (drivingArray hξ w, a i), ())
  have hF (i : Bool) : MeasurePreserving (F i) μ (R (a i) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit)) :=
    (measurePreserving_unitRestartObservationLaw θ speed D M (a i)).comp hX
  have hgd₀ := h₀.quasiMeasurePreserving.ae (hX.quasiMeasurePreserving.ae
    (hgood (a false) (ha' false).1.1 (ha' false).2))
  have hgd₁ := h₁.quasiMeasurePreserving.ae (hX.quasiMeasurePreserving.ae
    (hgood (a true) (ha' true).1.1 (ha' true).2))
  dsimp only
  rw [← ((hF false).prod (hF true)).map_eq]
  apply (ae_map_iff ((hF false).prod (hF true)).measurable.aemeasurable
    (measurableSet_restartJoin_no_common_drop θ D P rfl)).mpr
  filter_upwards [hs, hgd₀, hgd₁] with z hsep h₀ h₁
  obtain ⟨hn, hm, hd⟩ := firstRetainedRawSplit_switchMasses (α := α) hx hb' h hr
  have hG (i : Bool) : RawUnitGood α (a i) (A z i) := by cases i <;> assumption
  have hsep' (s : ℝ≥0) (hs : 0 < s) (i j : List Bool) :
      ContinuousAt (fun t => cellBinaryReadout α (P.2.2.1 false) b
        (fun u => (A z false u).1.1) (fun u => (A z false u).2) t i) s ∨
      ContinuousAt (fun t => cellBinaryReadout α (P.2.2.1 true) b
        (fun u => (A z true u).1.1) (fun u => (A z true u).2) t j) s := by
    change ContinuousAt (fun t => cellBinaryReadout α (switchMass x h) b (ξ z.1) (ζ z.1) t i) s ∨
      ContinuousAt (fun t => cellBinaryReadout α (switchBirthSize α hx h) b (ξ z.2) (ζ z.2) t j) s
    rw [hm, hd]
    exact hsep hn s hs i j
  exact drops_disjoint_of_continuous_physical_restarts θ D hv P (A z) b hP hG hsep'

end GrowthFragmentationMartingales.T68R
