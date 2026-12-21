/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.HaltedProjection
public import GrowthFragmentationMartingales.Proofs.T68P.WatchLimit
public import GrowthFragmentationMartingales.Proofs.T68P.PointedDepth
public import GrowthFragmentationMartingales.Proofs.T68P.WeightedRows

/-!
Apply the halted cutoff density on the ordinary binary coupling.
An increasing projected lower bound gives the pointed law when its
limit induces the area-weighted observation. The argument keeps the
joint binary path together through the change of law.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open T68R

/-- On a coupled ordinary sequence of moving cutoffs, projected lower
bounds that exhaust the target weighted observation give pointed
convergence of the joint finite-depth readout. -/
theorem tendstoInLaw_pointed_binary_of_cutoffHalt_liminf
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (K : ℕ → ℕ) (D : ℕ)
    {W W' : Type} [MeasurableSpace W] [MeasurableSpace W']
    {ρ : Measure W} {P : Measure W'} [IsProbabilityMeasure P]
    {m : ℕ → W → BMap} (hm : ∀ n, MeasurePreserving (m n) ρ (boltzmannLaw q (p n)))
    {Z : W → ℝ≥0 → cutoffAddresses D → ℝ} (hZ : AEPath ρ Z)
    {X : W' → ℝ≥0 → cutoffAddresses D → ℝ} (hX : AEPath P X)
    {V : ℕ → W → ℝ≥0∞} (hV : ∀ k, AEMeasurable (V k) ρ)
    (hmono : ∀ᵐ w ∂ρ, Monotone fun k => V k w)
    (hlim : ∀ᵐ w ∂ρ, J1Tendsto
      (fun n t a => retainedLabelPathAt θ (K n) (p n) (m n w) t a.val) (Z w))
    (hle : ∀ k, ∀ᵐ w ∂ρ, V k w ≤
      liminf (fun n => cutoffHaltAreaDensity q γ (p n) (K n) (m n w)) atTop)
    (hP : P.map (pairPath X (fun _ => ())) =
      (ρ.withDensity (fun w => ⨆ k, V k w)).map (pairPath Z (fun _ => ()))) :
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (p n))
      (fun n w t a => retainedLabelPathAt θ (K n) (p n) w.map t a.val) P X := by
  let Y (n : ℕ) (m : BMap) (t : ℝ≥0) (a : cutoffAddresses D) :=
    retainedLabelPathAt θ (K n) (p n) m t a.val
  let ν (n : ℕ) := pointedBoltzmannLaw q (p n)
  let A (n : ℕ) (w : PMap) := Y n w.map
  let d (n : ℕ) := cutoffHaltAreaDensity q γ (p n) (K n)
  let (n : ℕ) : IsProbabilityMeasure (ν n) := N12.pointedBoltzmannLaw_prob q (hpos n)
    (P63.partWpt_pos hq (hpos n)) (P63.partWpt_ne_top hq (hpos n)).lt_top
  have hY (n : ℕ) : AEPath (boltzmannLaw q (p n)) (Y n) := by
    apply aePath_retainedLabelPathAt_finite _ θ (K n)
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q (p n)] with m ⟨hm, hp⟩
    let _ := hm
    exact ⟨P63.finite_hasFiniteApproximants m, hp⟩
  have hA (n : ℕ) : AEPath (ν n) (A n) := by
    have hν : (ν n).map PMap.map ≪ boltzmannLaw q (p n) := by
      dsimp only [ν]
      rw [map_pointed_eq_withDensity_volume hq (hpos n)]
      exact withDensity_absolutelyContinuous _ _
    have hp : Measurable PMap.map := fun _ _ => trivial
    exact ⟨fun t => (((hY n).1 t).mono_ac hν).comp_aemeasurable hp.aemeasurable,
      ae_of_ae_map hp.aemeasurable (hν.ae_le (hY n).2)⟩
  have hd (n : ℕ) : AEMeasurable (d n) (boltzmannLaw q (p n)) :=
    aemeasurable_cutoffHaltAreaDensity q γ (p n) (K n)
  let F (n : ℕ) := pairPath (Y n) (fun _ => ())
  have hF (n : ℕ) : AEMeasurable (F n) (boltzmannLaw q (p n)) :=
    (hY n).aemeasurable_pairPath aemeasurable_const
  have hQ (n : ℕ) : (jointLaw (ν n) (A n) (fun _ => ()) : Measure _) =
      (ρ.withDensity (d n ∘ m n)).map (F n ∘ m n) := by
    rw [map_weighted_comp (hm n) (hF n) (hd n), toMeasure_jointLaw]
    exact map_pointed_eq_map_cutoffHaltAreaDensity hq (hpos n) (K n) (F n) (hF n)
      (fun hh hs => congrArg (fun path => (CadlagPath.ofFun path, ()))
        (funext fun t => funext fun a => retainedLabelAt_eq_of_cutoff_halt_same hh hs (p n) _ a.val))
  have hPt : Tendsto (fun n => jointLaw (ν n) (A n) (fun _ => ())) atTop
      (𝓝 (jointLaw P X (fun _ => ()))) := by
    let _ : PseudoMetricSpace (CadlagPath (cutoffAddresses D → ℝ) × Unit) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    apply tendsto_weightedLaw_of_projected_liminf
      (μ := ρ) (Y := fun n => F n ∘ m n) (X := pairPath Z (fun _ => ()))
      (D := fun _ n => d n ∘ m n) (V := V)
    · exact fun n => (hF n).comp_quasiMeasurePreserving (hm n).quasiMeasurePreserving
    · exact hZ.aemeasurable_pairPath aemeasurable_const
    · exact fun _ n => (hd n).comp_quasiMeasurePreserving (hm n).quasiMeasurePreserving
    · exact hV
    · exact hmono
    · have hcad (n : ℕ) : ∀ᵐ w ∂ρ, IsCadlag (Y n (m n w)) :=
        (hm n).quasiMeasurePreserving.ae (hY n).2
      filter_upwards [hlim, hZ.2, ae_all_iff.mpr hcad] with w hw hz hy
      exact (tendsto_ofFun hy hz hw).prodMk_nhds tendsto_const_nhds
    · exact hle
    · exact fun _ => hQ
    · exact hP
  exact ((tendstoInLawJoint_iff_tendsto hA (fun _ => aemeasurable_const) hX
    aemeasurable_const).mpr hPt).tendstoInLaw

abbrev BinaryDepthObservation (D : ℕ) := CadlagPath (cutoffAddresses D → ℝ) × Unit

set_option synthInstance.maxSize 512 in
/-- The two moving-cutoff induction hypotheses apply to a volume
mixture on a common parent history. Its three terms retain the
parent and both binary observations jointly. -/
theorem tendsto_volume_weighted_binary_siblings_at_random_cutoff
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {S : Set ℝ}
    (hOrd : ∀ b ∈ S, OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L)
    (hPt : ∀ b ∈ S, PointedMovingBinaryDepthLaw q c γ θ b D P Y L)
    {W A : Type*} [MeasurableSpace W] {ρ : Measure W}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {X : ℕ → W → A} {Z : W → A} (hX : ∀ n, Measurable (X n))
    (hlim : ∀ᵐ w ∂ρ, Tendsto (fun n => X n w) atTop (𝓝 (Z w)))
    {p : Bool → ℕ → W → ℕ} {K : ℕ → W → ℕ} {b : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hK : ∀ n, Measurable (K n))
    (hpar : ∀ i, ∀ᵐ w ∂ρ, b i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
      Tendsto (fun n => (K n w : ℝ) / p i n w) atTop (𝓝 (b i w)))
    {d : ℕ → W → Option Bool → ℝ≥0∞} {e : W → Option Bool → ℝ≥0∞}
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop) :
    let Q := ordinaryBinaryDepthObservationLaw hq D
    let O := pointedBinaryDepthObservationLaw hq D
    let R (b : ℝ) := jointLaw μ
      (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
      (fun _ => ())
    let H (b : ℝ) := jointLaw P
      (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w.1 t a.val)
      (fun _ => ())
    let Q' (n : ℕ) (w : W) := pointedSiblingProduct (X n w)
      (fun i => Q (p i n w) (K n w)) (fun i => O (p i n w) (K n w))
    let R' (w : W) := pointedSiblingProduct (Z w) (fun i => R (b i w)) (fun i => H (b i w))
    ∀ {U : ℕ → ProbabilityMeasure (A × BinaryDepthObservation D × BinaryDepthObservation D)}
      {V : ProbabilityMeasure (A × BinaryDepthObservation D × BinaryDepthObservation D)},
      (∀ n B, MeasurableSet B →
        (U n : Measure (A × BinaryDepthObservation D × BinaryDepthObservation D)) B =
          ∑ i, ∫⁻ w, d n w i * (Q' n w i : Measure (A × BinaryDepthObservation D × BinaryDepthObservation D)) B ∂ρ) →
      (∀ B, MeasurableSet B →
        (V : Measure (A × BinaryDepthObservation D × BinaryDepthObservation D)) B =
          ∑ i, ∫⁻ w, e w i * (R' w i : Measure (A × BinaryDepthObservation D × BinaryDepthObservation D)) B ∂ρ) →
      Tendsto U atTop (𝓝 V) := by
  intro Q O R H Q' R' U V hU hV
  let _ : PseudoMetricSpace (BinaryDepthObservation D) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  apply tendsto_volume_weighted_siblings_at_random_cutoff ρ hX hlim Q O R H
    (S := S) (p := p) (K := K) (b := b) _ _ hp hK hpar hd hw hU hV
  · intro p K b hb hp hK
    exact tendsto_ordinaryBinaryDepthObservationLaw hq (hOrd b hb) hp hK
  · intro p K b hb hp hK
    exact tendsto_pointedBinaryDepthObservationLaw hq (hPt b hb) hp hK

end GrowthFragmentationMartingales.T68P
