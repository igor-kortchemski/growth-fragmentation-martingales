/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PointedHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.CanonicalCycleHeight

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

open N6 (KilledDriver)

/-- Pointed cycle-height limit from Proposition 6.6, with the limiting
driver on its standard Borel carrier. -/
theorem tendstoInLaw_pointed_layerPath_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL) :
    TendstoInLaw atTop (pointedBoltzmannLaw q)
      (fun l => pointedLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellProcess (1-θ) 1 (y w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t)) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  let speed := (2*cq c θ / aq q γ).toNNReal
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (a : ℝ≥0∞)
  let R w := (τ w).toNNReal + 1
  have ha : 0 < a := Real.toNNReal_pos.mpr (P66.cq_pos hq)
  have ha' : (↑a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hθI : θ ∈ Ioo (1/2 : ℝ) (3/2) := ⟨hq.2.2.2.1,hq.2.2.2.2.1⟩
  obtain ⟨_,⟨hσ,hk,_,_⟩⟩ := P66.kappaTheta_shifts_data hθI hL hp hm
  have ⟨_,_,hLevy⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hneg := (P66.largest_lower_Psi_neg hθI.1 hL hm).2
  have hprofile := ae_finite_driver_absorption hq .pointed hσ hk hLevy
    (by norm_num : 0 < (1/2 : ℝ)) hneg hy (by linarith : 0 < θ)
  have hR : Measurable R :=
    (ENNReal.measurable_toNNReal.comp (((N5.measurable_dloc_lampertiTotal (-θ)).comp
      (hy.measurable_lifetime.prodMk (N4.measurable_driverPath hy))).div_const (a : ℝ≥0∞))).add_const 1
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  apply tendstoInLaw_pointed_height_of_peelingLaw hq hθ y ζ R hR d hd hdpos
  · have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      ΩL μL yL ζL hyL Ωp μp yp ζp hyp Ω μ y ζ hy).2.2
    have hd' (l : ℕ) : (l : ℝ)*d l = (l : ℝ)^θ := by
      by_cases hl : l = 0
      · simp [d,hl,Real.zero_rpow (by linarith : θ ≠ 0)]
      · have hr : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
        calc
          (l : ℝ) * d l = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (θ-1) := by
            rw [Real.rpow_one]
          _ = (l : ℝ) ^ θ := by rw [← Real.rpow_add hr, show (1 : ℝ)+(θ-1) = θ by ring]
    have hpath :
        (fun (l : ℕ) (m : PMap) => meshPath (Real.toNNReal ((l:ℝ)*d l))
          (fun i => (layerAlgorithm.perimPointed m i:ℝ)/l)) =
        (fun (l : ℕ) (m : PMap) (t : ℝ≥0) =>
          (layerAlgorithm.perimPointed m ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ)/l) := by
      funext l m t
      change (layerAlgorithm.perimPointed m
        ⌊(((Real.toNNReal ((l:ℝ)*d l)) * t : ℝ≥0):ℝ)⌋₊ : ℝ)/l = _
      rw [NNReal.coe_mul, hd', Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  · refine ⟨fun t => (N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
      hy.measurable_lifetime measurable_const (1-θ)).aemeasurable,?_⟩
    filter_upwards [hprofile] with w ⟨hz,hdecay,_⟩
    have hcad := SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) (θ-1) (Or.inl hdecay)
    have H := isCadlag_comp_monotone hcad (show Continuous (fun t : ℝ≥0 => speed*t) by fun_prop)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ speed))
    simpa only [Function.comp_def,P66.lamperti_eq_cellProcess_top,show -(θ-1) = 1-θ by ring,← hz] using H
  · filter_upwards [hprofile] with w ⟨hz,hdecay,hfin⟩
    have hcad : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inl hdecay)
    have hC : IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) := by
      simpa only [P66.lamperti_eq_cellProcess_top,← hz] using hcad
    have hSmall : SmallBeforeAbsorption (τ w) (fun t => cellProcess (-θ) 1 (y w) (ζ w) (a*t)) := by
      change SmallBeforeAbsorption (lampertiTotal (-θ) (y w) (ζ w) / (a : ℝ≥0∞)) _
      rw [hz]
      exact smallBeforeAbsorption_cellProcess_top (hy.cadlag w) hdecay ha
    have hτ : τ w ≠ ⊤ := by
      apply ENNReal.div_ne_top _ ha'
      rw [hz,N5.lampertiTotal_top,neg_neg]
      exact hfin
    have hτR : τ w < (R w : ℝ≥0∞) := by
      calc
        τ w = ((τ w).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hτ).symm
        _ < (R w : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (by simp [R])
    refine ⟨hy.cadlag w,hC,hSmall,hτR,fun t ht => ?_⟩
    have hAfter := (ENNReal.div_le_iff_le_mul (Or.inl ha') (Or.inl ENNReal.coe_ne_top)).mp ht
    rw [N5.cellProcess_eq_inverse (hy.cadlag w) zero_lt_one]
    have hClock : N5.clockScale (-θ) 1 = 1 := by simp [N5.clockScale]
    rw [hClock,one_mul,ite_eq_right]
    rw [ENNReal.coe_mul,mul_comm]
    exact not_lt_of_ge hAfter

/-- Pointed cycle-height limit against the lower-shift driver on an
arbitrary measurable space. -/
theorem tendstoInLaw_pointed_layerPath_of_proposition6_6_driver
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cm ξ ζ μ) :
    TendstoInLaw atTop (pointedBoltzmannLaw q)
      (fun l => pointedLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t)) := by
  obtain ⟨ΩL,msL,μL,yL,ζL,hyL⟩ := exists_driver cL
  obtain ⟨Ωp,msp,μp,yp,ζp,hyp⟩ := exists_driver cp
  let : MeasurableSpace ΩL := msL
  let : MeasurableSpace Ωp := msp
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
  have H := tendstoInLaw_pointed_layerPath_of_proposition6_6 h66 hq hθ hL hp hm hd hyp hyL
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
