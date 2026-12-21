/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroMesh
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- Couple the stopped ordinary root coordinate with the stopped continuous
root, retaining the full peeling mesh until the cutoff tests are complete. -/
theorem exists_subseq_ordinary_depthZero_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cL y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (p : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    {b : ℝ} (hb : 0 < b)
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (y w) (ζ w) ((cq c θ).toNNReal*t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (y w) (ζ w) 0) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → unitInterval × Ω → BMap), StrictMono k ∧
        (∀ n, Measurable (m n)) ∧ (∀ n, P.map (m n) = boltzmannLaw q (p (k n))) ∧
        ∀ᵐ w ∂P,
          let a := (cq c θ).toNNReal
          let v := (2*cq c θ / aq q γ).toNNReal
          let u n i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ-1)
          let A n := Real.toNNReal ((p (k n) : ℝ)*d n)
          let g := fun t => cellProcess (1-θ) 1 (y w.2) (ζ w.2) (v*t)
          (∀ n, Finite (m n w).Dart) ∧
          J1Tendsto (fun n => meshPath (A n) (u n))
            (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (a*t)) ∧
          (∀ T ∈ beforeAbsorption (lampertiTotal (-θ) (y w.2) (ζ w.2) / a),
            TendstoUniformlyOn (fun n => meshPath (A n) (fun i =>
              (layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest i : ℝ≥0) / (d n).toNNReal))
              (calibratedHeight θ (y w.2) a v) atTop (Iic T)) ∧
          J1Tendsto
            (fun n t => retainedLabelPathAt θ (perimeterCutoff b (p (k n))) (p (k n)) (m n w) t [])
            (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  let speed := (2*cq c θ / aq q γ).toNNReal
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (a : ℝ≥0∞)
  let R w := (τ w).toNNReal + 1
  have ha : 0 < a := Real.toNNReal_pos.mpr (P66.cq_pos hq)
  have ha' : (↑a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hθI : θ ∈ Ioo (1/2 : ℝ) (3/2) := ⟨hq.2.2.2.1,hq.2.2.2.2.1⟩
  have ⟨hσ,_⟩ := P66.kappaThetaCell_data hθI hL
  have ⟨_,hLevy,_⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hneg := (P66.largest_lower_Psi_neg hθI.1 hL hm).1
  have hprofile := ae_finite_driver_absorption hq .largest hσ hL.1 hLevy
    (by linarith : 0 < θ+1) hneg hy (by linarith : 0 < θ)
  have hR : Measurable R :=
    (ENNReal.measurable_toNNReal.comp (((N5.measurable_dloc_lampertiTotal (-θ)).comp
      (hy.measurable_lifetime.prodMk (N4.measurable_driverPath hy))).div_const (a : ℝ≥0∞))).add_const 1
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  let Y (l : ℕ) (m : BMap) := meshPath (Real.toNNReal ((l : ℝ)*d l))
    (fun i => (layerAlgorithm.perimLargest m i : ℝ) / l)
  have hpeel : TendstoInLaw atTop (boltzmannLaw q) Y μ X := by
    change TendstoInLaw atTop (boltzmannLaw q)
      (fun l m => meshPath (Real.toNNReal ((l:ℝ)*d l))
        (fun i => (layerAlgorithm.perimLargest m i:ℝ)/l)) μ X
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      Ω μ y ζ hy Ωp μp yp ζp hyp Ωm μm ym ζm hym).2.1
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
          (fun i => (layerAlgorithm.perimLargest m i:ℝ)/l)) =
        (fun (l : ℕ) (m : BMap) (t : ℝ≥0) =>
          (layerAlgorithm.perimLargest m ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ)/l) := by
      funext l m t
      change (layerAlgorithm.perimLargest m
        ⌊(((Real.toNNReal ((l:ℝ)*d l)) * t : ℝ≥0):ℝ)⌋₊ : ℝ)/l = _
      rw [NNReal.coe_mul, hd', Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  have hlive : ∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
        ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0 := by
    filter_upwards [hprofile] with w ⟨hz,hdecay,hfin⟩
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
    dsimp only [X]
    rw [N5.cellProcess_eq_inverse (hy.cadlag w) zero_lt_one]
    have hClock : N5.clockScale (-θ) 1 = 1 := by simp [N5.clockScale]
    rw [hClock,one_mul,ite_eq_right]
    rw [ENNReal.coe_mul,mul_comm]
    exact not_lt_of_ge hAfter

  obtain ⟨P,hP,hpr,m,hmeas,hlaw,hJ⟩ := exists_ordinary_input_coupling hq p hpos
    (fun n => Real.toNNReal ((p n : ℝ)*d (p n))) (hpeel.comp_tendsto hpInf)
  let : IsProbabilityMeasure P := hP
  have heval (n : ℕ) : AEMeasurable (fun w => Y (p n) (m n w) (R w.2)) P := by
    have H := hpeel.aePath (p n)
    have hY : AEPath P (Y (p n) ∘ m n) :=
      ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hmeas n).aemeasurable,
        ae_of_ae_map (hmeas n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
    exact hY.aemeasurable_eval (hR.comp measurable_snd).aemeasurable
  obtain ⟨k,hk,hmesh⟩ := exists_subseq_ordinary_fullMesh hq hθ m hmeas p hpos hpInf hlaw d hd
    (fun n => hdpos _ (hpos n)) (y ∘ Prod.snd) (ζ ∘ Prod.snd) (R ∘ Prod.snd) heval (by
      filter_upwards [hpr.quasiMeasurePreserving.ae hlive,hJ] with w ⟨hy,hc,hs,hr,hz⟩ hj
      exact ⟨hy,hc,hj,hs,hr,hz⟩)
  refine ⟨P,hP,hpr,k,fun n => m (k n),hk,fun n => hmeas (k n),fun n => hlaw (k n),?_⟩
  have ⟨ha',hspeed,_⟩ := reciprocal_clock_factor hq hθ
  have hpow (l : ℕ) (hl : 0 < l) : (l : ℝ)*d l = (l : ℝ)^θ := by
    have hr : 0 < (l : ℝ) := by exact_mod_cast hl
    have he := (Real.rpow_add hr 1 (θ-1)).symm
    rw [Real.rpow_one, show (1 : ℝ)+(θ-1) = θ by ring] at he
    exact he
  let A n := Real.toNNReal ((p (k n) : ℝ)*d (p (k n)))
  have hA : Tendsto A atTop atTop := by
    have HH : A = fun n => Real.toNNReal ((p (k n) : ℝ)^θ) :=
      funext fun n => congrArg Real.toNNReal (hpow _ (hpos _))
    rw [HH]
    exact Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < θ)).comp
      (tendsto_natCast_atTop_atTop.comp (hpInf.comp hk.tendsto_atTop)))
  have hA₀ (n : ℕ) : 0 < A n :=
    Real.toNNReal_pos.mpr (mul_pos (by exact_mod_cast hpos (k n)) (hdpos _ (hpos _)))
  have hc : Tendsto (fun n => Real.toNNReal (d (p (k n)))) atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp (hd.comp (hpInf.comp hk.tendsto_atTop))
  filter_upwards [hmesh,hpr.quasiMeasurePreserving.ae hreg,hpr.quasiMeasurePreserving.ae hstart,
    hpr.quasiMeasurePreserving.ae hprofile] with w ⟨hf,hy,hX,hj,hclock,hsmall,hEnd⟩ hr hs
      ⟨hz,hdecay,_⟩
  let : ∀ n, Finite (m (k n) w).Dart := hf
  dsimp only [Function.comp_apply] at hy hX hj hclock hEnd
  obtain ⟨hcont,hmono,hzero⟩ := calibratedHeight_regular (θ := θ) (ζ := ζ w.2) hy ha' hspeed
  have hZ : IsCadlag (fun t => cellProcess (1-θ) 1 (y w.2) (ζ w.2) (speed*t)) := by
    have hcad := SelfSimilarMarkovChains.isCadlag_lamperti hy (θ-1) (Or.inl hdecay)
    have H := isCadlag_comp_monotone hcad (show Continuous (fun t : ℝ≥0 => speed*t) by fun_prop)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ speed))
    simpa only [Function.comp_def,P66.lamperti_eq_cellProcess_top,show -(θ-1) = 1-θ by ring,← hz] using H
  have hcal := inverseClockPath_calibratedHeight (θ := θ) (ζ := ζ w.2) hy ha' hspeed
  have H := j1Tendsto_retainedLabelPathAt_root_of_coupled_largest θ (fun n => hpos (k n))
    (hpInf.comp hk.tendsto_atTop) (fun n => m (k n) w) hA hA₀ hX hb hr (by simpa using hs)
    hc hj hclock hcont hzero hmono (calibratedHeight_endpoint (θ := θ) (ζ := ζ w.2) hy ha' hspeed)
    hsmall (fun _ => hEnd)
  rw [inverseClockPath_watchRetainedStop hmono hcont hzero hX (hcal.symm ▸ hZ) hb,hcal] at H
  exact ⟨hf,hj,hclock,H⟩

end GrowthFragmentationMartingales.T68W
