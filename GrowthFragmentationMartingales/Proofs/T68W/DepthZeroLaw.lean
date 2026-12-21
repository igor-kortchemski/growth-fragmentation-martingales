/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroCell
public import GrowthFragmentationMartingales.Proofs.T68W.StoppedWatchMeasurable

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- Distributional convergence of the stopped depth-zero coordinate. -/
theorem tendstoInLaw_ordinary_depthZero_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp_shift : cp.IsShiftOf cL (θ+3/2)) (hm_shift : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cL y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    {b : ℝ} (hb : 0 < b)
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (y w) (ζ w) ((cq c θ).toNNReal*t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (y w) (ζ w) 0)
    (hZ : AEPath μ (fun w t =>
      let g := fun s => cellProcess (1-θ) 1 (y w) (ζ w) ((2*cq c θ / aq q γ).toNNReal*s)
      if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) :
    TendstoInLaw atTop (fun n : ℕ => boltzmannLaw q (n+1))
      (fun n m t => retainedLabelPathAt θ (perimeterCutoff b (n+1)) (n+1) m t []) μ
      (fun w t =>
        let g := fun s => cellProcess (1-θ) 1 (y w) (ζ w)
            ((2*cq c θ / aq q γ).toNNReal*s)
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  let Z w (t : ℝ≥0) :=
    let g := fun s => cellProcess (1-θ) 1 (y w) (ζ w) ((2*cq c θ / aq q γ).toNNReal*s)
    if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0
  let U l m t := retainedLabelPathAt θ (perimeterCutoff b l) l m t []
  have hU (l : ℕ) : AEPath (boltzmannLaw q l) (U l) := by
    have H := aePath_retainedLabelPathAt_finite
      ((P64.ae_finiteDart_perimeter_boltzmannLaw q l).mono
        (fun m hm => by
          let : Finite m.Dart := hm.1
          exact ⟨P63.finite_hasFiniteApproximants m,hm.2⟩))
      θ (perimeterCutoff b l) ({[]} : Finset (List Bool))
    let i : (↑({[]} : Finset (List Bool))) := ⟨[],by simp⟩
    exact ⟨fun t => (measurable_pi_apply i).comp_aemeasurable (H.1 t),
      ae_of_all _ fun m => K4Clocks.isCadlag_natFloorPath _
        (Real.rpow_nonneg (Nat.cast_nonneg l) _) (fun r => retainedLabelAt l (perimeterCutoff b l) r m [])⟩
  apply tendstoInLawJoint_of_subseq (fun n => hU (n+1)) (fun _ => aemeasurable_const)
    hZ aemeasurable_const
  intro ns hns
  let p n := ns n+1
  have hp (n : ℕ) : 0 < p n := Nat.succ_pos _
  have hpInf : Tendsto p atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hns.tendsto_atTop
  obtain ⟨P,hP,hpr,k,m,hk,hm,hlaw,hJ⟩ :=
    exists_subseq_ordinary_depthZero_of_proposition6_6 h66 hq hθ hL hp_shift hm_shift hy
      hyp hym p hp hpInf hb hreg hstart
  let : IsProbabilityMeasure P := hP
  have hY (n : ℕ) : AEPath P (U (p (k n)) ∘ m n) := by
    have H := hU (p (k n))
    exact ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hm n).aemeasurable,
      ae_of_ae_map (hm n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
  have hZP : AEPath P (Z ∘ Prod.snd) :=
    ⟨fun t => ((hpr.map_eq.symm ▸ hZ.1 t)).comp_aemeasurable hpr.measurable.aemeasurable,
      hpr.quasiMeasurePreserving.ae hZ.2⟩
  have H := tendstoInLawJoint_of_ae_tendsto (S := fun _ _ => ()) (R := fun _ => ())
    hY (fun _ => aemeasurable_const) hZP aemeasurable_const
    (hJ.mono fun _ hw => ⟨hw.2.2.2,tendsto_const_nhds⟩)
  refine ⟨k,hk,fun n => ⟨(hU _).1,aemeasurable_const⟩,⟨hZ.1,aemeasurable_const⟩,
    fun n => (hU _).2,hZ.2,?_⟩
  intro F hF hbF hcF
  have hFZ : AEMeasurable (fun w => F (Z w,())) μ :=
    hF.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have hlim := H.2.2.2.2 F hF hbF hcF
  change Tendsto (fun n => ∫ w, F (U (p (k n)) (m n w),()) ∂P) atTop
    (𝓝 (∫ w, F (Z w.2,()) ∂P)) at hlim
  have heq : (∫ w, F (Z w.2,()) ∂P) = ∫ w, F (Z w,()) ∂μ := by
    rw [← hpr.map_eq,integral_map hpr.measurable.aemeasurable (hpr.map_eq.symm ▸ hFZ.aestronglyMeasurable)]
  rw [heq] at hlim
  apply hlim.congr
  intro n
  have hFYn : AEMeasurable (fun u => F (U (p (k n)) u,())) (boltzmannLaw q (p (k n))) :=
    hF.comp_aemeasurable ((hU _).aemeasurable.prodMk aemeasurable_const)
  change (∫ w, F (U (p (k n)) (m n w),()) ∂P) = ∫ u, F (U (p (k n)) u,()) ∂boltzmannLaw q (p (k n))
  rw [← hlaw n,integral_map (hm n).aemeasurable ((hlaw n).symm ▸ hFYn.aestronglyMeasurable)]

/-- For levels regular in both clocks, the full sequence converges in law
with the continuous stopped-path measurability discharged. -/
theorem tendstoInLaw_ordinary_depthZero_of_regularCutoffs
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp_shift : cp.IsShiftOf cL (θ+3/2)) (hm_shift : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cL y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    {b : ℝ} (hb : 0 < b)
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (y w) (ζ w) ((cq c θ).toNNReal*t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (y w) (ζ w) 0)
    (hregHeight : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (1-θ) 1 (y w) (ζ w) ((2*cq c θ / aq q γ).toNNReal*t))) :
    TendstoInLaw atTop (fun n : ℕ => boltzmannLaw q (n+1))
      (fun n m t => retainedLabelPathAt θ (perimeterCutoff b (n+1)) (n+1) m t []) μ
      (fun w t =>
        let g := fun s => cellProcess (1-θ) 1 (y w) (ζ w)
            ((2*cq c θ / aq q γ).toNNReal*s)
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  have H := tendstoInLaw_ordinary_layerPath_of_proposition6_6 h66 hq hθ hL hp_shift hm_shift
    hy hyp hym
  exact tendstoInLaw_ordinary_depthZero_of_proposition6_6 h66 hq hθ hL hp_shift hm_shift
    hy hyp hym hb hreg hstart (aePath_stoppedWatch
      (fun _ => N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
        hy.measurable_lifetime measurable_const _) H.aePath_limit.2 hb hregHeight)

/-- For every positive cutoff below the initial mass outside a countable
exceptional set, the ordinary stopped depth-zero path converges in law. -/
theorem exists_countable_badCutoffs_ordinary_depthZero_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp_shift : cp.IsShiftOf cL (θ+3/2)) (hm_shift : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cL y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
        TendstoInLaw atTop (fun n : ℕ => boltzmannLaw q (n+1))
      (fun n m t => retainedLabelPathAt θ (perimeterCutoff b (n+1)) (n+1) m t []) μ
      (fun w t =>
        let g := fun s => cellProcess (1-θ) 1 (y w) (ζ w)
            ((2*cq c θ / aq q γ).toNNReal*s)
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  let v := (2*cq c θ / aq q γ).toNNReal
  let F (w : Ω) (i : Bool) (t : ℝ≥0) :=
    if i then cellProcess (1-θ) 1 (y w) (ζ w) (v*t) else cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  have hM (i : Bool) (t : ℝ≥0) : Measurable (fun w => F w i t) := by
    cases i
    · exact N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
        hy.measurable_lifetime measurable_const _
    · exact N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
        hy.measurable_lifetime measurable_const _
  have hH := (tendstoInLaw_ordinary_layerPath_of_proposition6_6 h66 hq hθ hL hp_shift hm_shift
    hy hyp hym).aePath_limit.2
  have hP := (h66 q c γ θ hq cL hL cp cm hp_shift hm_shift layerAlgorithm layerAlgorithm_exhaustive
    Ω μ y ζ hy Ωp μp yp ζp hyp Ωm μm ym ζm hym).2.1.aePath_limit.2
  have hP' : ∀ᵐ w ∂μ, IsCadlag (F w false) := by
    simpa only [F,a,ite_false,Bool.false_eq_true,Real.toNNReal_mul (P66.cq_pos hq).le,
      Real.toNNReal_coe] using hP
  obtain ⟨B,hB,hreg⟩ := exists_countable_badWatchCutoffs hM (by
    filter_upwards [hH,hP'] with w hH hP i
    cases i
    · exact hP
    · exact hH)
  have hζ : ∀ᵐ w ∂μ, 0 < ζ w := by
    apply (ae_iff_measure_eq
      (measurableSet_lt measurable_const hy.measurable_lifetime).nullMeasurableSet).mpr
    simpa using hy.lifetime_gt 0
  refine ⟨B,hB,fun b hb hbB => ?_⟩
  have H := hreg b hbB
  apply tendstoInLaw_ordinary_depthZero_of_regularCutoffs h66 hq hθ hL hp_shift hm_shift
    hy hyp hym hb.1 (H.mono fun _ hw => hw false) ?_ (H.mono fun _ hw => hw true)
  filter_upwards [hζ] with w hw
  have H0 := N5.cellProcess_eventTime (α := -θ) (hy.cadlag w) zero_lt_one (s := 0)
    (by simpa only [ENNReal.coe_zero] using hw)
  simpa only [N5.eventTime_zero,hy.zero,Real.exp_zero,one_mul,mul_zero] using
    (show b < cellProcess (-θ) 1 (y w) (ζ w) (N5.eventTime (-θ) 1 (y w) 0) by
      rw [H0,hy.zero,Real.exp_zero,one_mul]
      exact hb.2)

end GrowthFragmentationMartingales.T68W
