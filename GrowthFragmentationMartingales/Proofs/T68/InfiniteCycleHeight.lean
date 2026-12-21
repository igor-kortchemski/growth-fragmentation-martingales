/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.UpperDriverLifetime
public import GrowthFragmentationMartingales.Proofs.T68.CanonicalCycleHeight

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

open N6 (KilledDriver)

private theorem tendstoInLaw_infinite_layerPath_on_carrier
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cp y ζ μ)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    TendstoInLaw atTop U
      (fun l => infiniteLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellProcess (1-θ) 1 (y w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t)) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  let speed := (2*cq c θ / aq q γ).toNNReal
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  have hθ0 : 0 < θ := by linarith
  have hp0 : 0 < θ-1 := by linarith
  have hpeel := ae_upper_driver_lifetime_top hq hL hp hm hy hθ0
  have hheight := ae_upper_driver_lifetime_top hq hL hp hm hy hp0
  apply tendstoInLaw_infinite_height_of_peelingLaw hq hθ U hU y ζ d hd hdpos
  · have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      ΩL μL yL ζL hyL Ω μ y ζ hy Ωm μm ym ζm hym).1 U hU
    have hd' (l : ℕ) : (l : ℝ)*d l = (l : ℝ)^θ := by
      by_cases hl : l = 0
      · simp [d,hl,Real.zero_rpow (by linarith : θ ≠ 0)]
      · have hr : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
        calc
          (l : ℝ) * d l = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (θ-1) := by
            rw [Real.rpow_one]
          _ = (l : ℝ) ^ θ := by rw [← Real.rpow_add hr, show (1 : ℝ)+(θ-1) = θ by ring]
    have hpath :
        (fun (l : ℕ) (m : BMap) => meshPath (Real.toNNReal ((l:ℝ)*d l))
          (fun i => (layerAlgorithm.perimInf m i:ℝ)/l)) =
        (fun (l : ℕ) (m : BMap) (t : ℝ≥0) =>
          (layerAlgorithm.perimInf m ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ)/l) := by
      funext l m t
      change (layerAlgorithm.perimInf m
        ⌊(((Real.toNNReal ((l:ℝ)*d l)) * t : ℝ≥0):ℝ)⌋₊ : ℝ)/l = _
      rw [NNReal.coe_mul, hd', Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  · refine ⟨fun t => (N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
      hy.measurable_lifetime measurable_const (1-θ)).aemeasurable,?_⟩
    filter_upwards [hheight] with w ⟨hz,hfin⟩
    have hc := SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) (θ-1) (Or.inr hfin)
    have H := isCadlag_comp_monotone hc (show Continuous (fun t : ℝ≥0 => speed*t) by fun_prop)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ speed))
    simpa only [Function.comp_def,P66.lamperti_eq_cellProcess_top,show -(θ-1) = 1-θ by ring,← hz] using H
  · filter_upwards [hpeel,hheight] with w ⟨hz,hfin⟩ ⟨_,hfin'⟩
    have hc : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inr hfin)
    refine ⟨hy.cadlag w,?_,?_⟩
    · simpa only [P66.lamperti_eq_cellProcess_top,← hz] using hc
    · rw [hz,N5.lampertiTotal_top,show -(1-θ) = θ-1 by ring]
      exact hfin'

/-- The infinite cycle-height limit from Proposition 6.6, against the
upper-shift driver on an arbitrary measurable space. -/
theorem tendstoInLaw_infinite_layerPath_of_proposition6_6_driver
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cp ξ ζ μ) :
    TendstoInLaw atTop U
      (fun l => infiniteLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t)) := by
  obtain ⟨ΩL,msL,μL,yL,ζL,hyL⟩ := exists_driver cL
  obtain ⟨Ωm,msm,μm,ym,ζm,hym⟩ := exists_driver cm
  let : MeasurableSpace ΩL := msL
  let : MeasurableSpace Ωm := msm
  let F := canonicalSample hξ
  have hF : Measurable F := measurable_canonicalSample hξ
  let ν := μ.map F
  have hd := canonical_driver hξ
  let : IsProbabilityMeasure ν := hd.isProbabilityMeasure
  let : Nonempty KilledDriver := nonempty_of_isProbabilityMeasure ν
  let Z (v : KilledDriver) t :=
    cellProcess (1-θ) 1 (canonicalPath v) v.2 ((2*cq c θ / aq q γ).toNNReal * t)
  have he (w : Ω) (t : ℝ≥0) : Z (F w) t =
      cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t) := by
    dsimp only [Z]
    rw [canonicalPath_sample hξ]
    rfl
  simp_rw [← he]
  have H := tendstoInLaw_infinite_layerPath_on_carrier h66 hq hθ hL hp hm U hU hd hyL hym
  have hZ : AEPath ν Z := H.aePath_limit
  refine ⟨H.1, ⟨fun t => (hZ.1 t).comp_aemeasurable hF.aemeasurable,aemeasurable_const⟩,
    H.2.2.1,ae_of_ae_map hF.aemeasurable hZ.2,?_⟩
  intro Φ hΦ hb hc
  have hmΦ : AEMeasurable (fun z : KilledDriver => Φ (Z z, ())) ν :=
    hΦ.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have heq : (∫ z, Φ (Z z, ()) ∂ν) = ∫ w, Φ (Z (F w), ()) ∂μ :=
    integral_map hF.aemeasurable hmΦ.aestronglyMeasurable
  exact heq ▸ H.2.2.2.2 Φ hΦ hb hc

end GrowthFragmentationMartingales.T68
