/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.UnpointedLimit
public import GrowthFragmentationMartingales.Proofs.C67.EndpointVolume
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Law of a weighted sum of finitely many independent disk volumes. -/
noncomputable def weightedVolumeLaw {I : Type*} [Fintype I] (a : I → ℝ)
    (P : I → ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (ProbabilityMeasure.pi P).map (fun v => ∑ i, a i * v i)

theorem tendsto_weightedVolumeLaw {I : Type*} [Fintype I]
    {a : ℕ → I → ℝ} {a₀ : I → ℝ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    {P : ℕ → I → ProbabilityMeasure ℝ} {P₀ : I → ProbabilityMeasure ℝ}
    (hP : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (P₀ i))) :
    Tendsto (fun n => weightedVolumeLaw (a n) (P n)) atTop (𝓝 (weightedVolumeLaw a₀ P₀)) := by
  let f (z : (I → ℝ) × (I → ℝ)) := ∑ i, z.1 i * z.2 i
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hdir := continuous_diracProba.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ha)
  have hprod := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hP)
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hdir.prodMk_nhds hprod)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  have he (b : I → ℝ) (Q : I → ProbabilityMeasure ℝ) :
      ((diracProba b).prod (ProbabilityMeasure.pi Q)).map f = weightedVolumeLaw b Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map f ((Measure.dirac b).prod _) = _
    rw [Measure.dirac_prod, Measure.map_map hf.measurable (by fun_prop)]
    rfl
  simpa only [Function.comp_apply, he] using hm

/-- Independent ordinary disk fillings with diverging half-perimeters have
the weighted reciprocal-biased stable limit, with weights supplied separately
by the normalized half-perimeters. -/
theorem tendsto_weighted_diskVolumeLaw {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ)
    {I : Type*} [Fintype I] {p : ℕ → I → ℕ} (hp : ∀ i, Tendsto (fun n => p n i) atTop atTop)
    {a : ℕ → I → ℝ} {a₀ : I → ℝ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i))) :
    ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      Tendsto (fun n => weightedVolumeLaw (a n) (fun i => normalizedVolume hq (p n i - 1)))
        atTop (𝓝 (weightedVolumeLaw a₀ (fun _ => P))) := by
  obtain ⟨P, hm, hP⟩ := tendsto_normalizedVolume hq hρ
  exact ⟨P, hm, tendsto_weightedVolumeLaw ha
    (fun i => hP.comp ((tendsto_sub_atTop_nat 1).comp (hp i)))⟩

/-- Independent endpoint triangulation fillings converge with moving
perimeters and weights. -/
theorem tendsto_weighted_triangleVolumeLaw {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / 2) ρ)
    {I : Type*} [Fintype I] {p : ℕ → I → ℕ} (hp : ∀ i, Tendsto (fun n => p n i) atTop atTop)
    {a : ℕ → I → ℝ} {a₀ : I → ℝ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i))) :
    ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      Tendsto (fun n => weightedVolumeLaw (a n) (fun i => normalizedTriangleVolume (p n i - 2)))
        atTop (𝓝 (weightedVolumeLaw a₀ (fun _ => P))) := by
  obtain ⟨P, hm, hP⟩ := tendsto_normalizedTriangleVolume hρ
  exact ⟨P, hm, tendsto_weightedVolumeLaw ha
    (fun i => hP.comp ((tendsto_sub_atTop_nat 2).comp (hp i)))⟩

/-- Integrate a pointwise lower bound on the limiting conditional tails,
then pass the upper bound through weak convergence of the whole volume. -/
theorem integrated_volume_tail_le_of_liminf_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : ℕ → Ω → ℝ → ℝ≥0∞} {Q : Ω → ProbabilityMeasure ℝ}
    (hPQ : ∀ r, ∀ᵐ w ∂μ, (Q w : Measure ℝ) (Ioi r) ≤
      liminf (fun n => F n w r) atTop)
    (hm : ∀ n r, AEMeasurable (fun w => F n w r) μ)
    (hQ : ∀ r, Measurable (fun w => (Q w : Measure ℝ) (Ioi r)))
    {V : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ w, F n w r ∂μ) ≤
      (V n : Measure ℝ) (Ioi r)) (r : ℝ) :
    (∫⁻ w, (Q w : Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r) := by
  have hc (t : ℝ) : (∫⁻ w, (Q w : Measure ℝ) (Ioi t) ∂μ) ≤ (S : Measure ℝ) (Ici t) := by
    calc
      _ ≤ ∫⁻ w, liminf (fun n => F n w t) atTop ∂μ :=
        lintegral_mono_ae (hPQ t)
      _ ≤ liminf (fun n => ∫⁻ w, F n w t ∂μ) atTop :=
        lintegral_liminf_le' (fun n => hm n t)
      _ ≤ liminf (fun n => (V n : Measure ℝ) (Ici t)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall fun n =>
          (hdom n t).trans (measure_mono Ioi_subset_Ici_self))
      _ ≤ limsup (fun n => (V n : Measure ℝ) (Ici t)) atTop := liminf_le_limsup
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hV isClosed_Ici
  let t (j : ℕ) := r + 1 / ((j : ℝ) + 1)
  have ht (j : ℕ) : r < t j := by exact lt_add_of_pos_right r (by positivity)
  have hlim : Tendsto t atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) : _)
  have hanti : Antitone t := by
    intro i j hij
    dsimp [t]
    gcongr
  have hset : Ioi r = ⋃ j, Ioi (t j) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun hx => (hlim.eventually (Iio_mem_nhds hx)).exists, ?_⟩
    rintro ⟨j, hj⟩
    exact (ht j).trans hj
  rw [hset]
  simp_rw [((fun w => (show Monotone (fun j => Ioi (t j)) from
    fun _ _ h => Ioi_subset_Ioi (hanti h)).measure_iUnion (μ := (Q w : Measure ℝ))) )]
  rw [← hset]
  rw [lintegral_iSup_directed]
  · exact iSup_le (fun j => (hc _).trans (measure_mono (Ici_subset_Ioi.mpr (ht j))))
  · exact fun j => (hQ (t j)).aemeasurable
  · apply Monotone.directed_le
    intro i j hij w
    exact measure_mono (Ioi_subset_Ioi (hanti hij))

/-- Apply the integrated tail bound to a sequence of conditional probability laws. -/
theorem integrated_volume_tail_le_of_liminf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : ℕ → Ω → ProbabilityMeasure ℝ} {Q : Ω → ProbabilityMeasure ℝ}
    (hPQ : ∀ r, ∀ᵐ w ∂μ, (Q w : Measure ℝ) (Ioi r) ≤
      liminf (fun n => (P n w : Measure ℝ) (Ioi r)) atTop)
    (hm : ∀ n r, AEMeasurable (fun w => (P n w : Measure ℝ) (Ioi r)) μ)
    (hQ : ∀ r, Measurable (fun w => (Q w : Measure ℝ) (Ioi r)))
    {V : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ w, (P n w : Measure ℝ) (Ioi r) ∂μ) ≤
      (V n : Measure ℝ) (Ioi r)) (r : ℝ) :
    (∫⁻ w, (Q w : Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r) :=
  integrated_volume_tail_le_of_liminf_test μ hPQ hm hQ hV hdom r

/-- Pass a stochastic bound through pointwise weak convergence of the
conditional filling laws and weak convergence of the whole volume. -/
theorem integrated_volume_tail_le_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : ℕ → Ω → ProbabilityMeasure ℝ} {Q : Ω → ProbabilityMeasure ℝ}
    (hPQ : ∀ᵐ w ∂μ, Tendsto (fun n => P n w) atTop (𝓝 (Q w)))
    (hm : ∀ n r, AEMeasurable (fun w => (P n w : Measure ℝ) (Ioi r)) μ)
    (hQ : ∀ r, Measurable (fun w => (Q w : Measure ℝ) (Ioi r)))
    {V : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ w, (P n w : Measure ℝ) (Ioi r) ∂μ) ≤
      (V n : Measure ℝ) (Ioi r)) (r : ℝ) :
    (∫⁻ w, (Q w : Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r) :=
  integrated_volume_tail_le_of_liminf μ
    (fun _ => hPQ.mono fun _ hw =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_Ioi)
    hm hQ hV hdom r

/-- A limit of selected volume laws gives a lower bound for the limiting
tails of the full conditional laws. The selection only needs to exist
pointwise and can depend on the limit and prelimit paths together. -/
theorem volume_tail_le_liminf_of_selected {P R : ℕ → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hR : Tendsto R atTop (𝓝 Q)) (r : ℝ)
    (hsel : ∀ᶠ n in atTop, (R n : Measure ℝ) (Ioi r) ≤ (P n : Measure ℝ) (Ioi r)) :
    (Q : Measure ℝ) (Ioi r) ≤ liminf (fun n => (P n : Measure ℝ) (Ioi r)) atTop :=
  (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hR isOpen_Ioi).trans
    (liminf_le_liminf hsel)

end GrowthFragmentationMartingales.C67
