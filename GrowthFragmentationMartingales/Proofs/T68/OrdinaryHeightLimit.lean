/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteAbsorption

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- Locally largest perimeter read at the successive actual layer starts. -/
@[expose] noncomputable def ordinaryLayerPath (ℓ : ℕ) (d : ℝ≥0) (m : BMap) : Path :=
  fun t => (layerAlgorithm.perimLargest m
    (layerWatchStart m EdgePeelingAlgorithm.pickLargest ⌊d*t⌋₊) : ℝ) / ℓ

theorem aePath_ordinaryLayerPath (q : ℕ → NNReal) (ℓ : ℕ) (d : ℝ≥0) :
    AEPath (boltzmannLaw q ℓ) (ordinaryLayerPath ℓ d) := by
  refine ⟨fun t => ?_,Eventually.of_forall fun m => ?_⟩
  · have H : AEMeasurable (fun m => layerAlgorithm.perimLargest m
        (layerWatchStart m EdgePeelingAlgorithm.pickLargest ⌊d*t⌋₊)) (boltzmannLaw q ℓ) := by
      apply aemeasurable_finiteMap_observable ℓ _ 0
      intro m u hfin h
      let : Finite m.Dart := hfin
      rw [ordinary_layerWatchStart_eq_of_iso h,
        P66.perimLargest_eq_of_finiteIso layerAlgorithm_exhaustive h]
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ) / ℓ)).comp_aemeasurable H
  · exact K4Clocks.isCadlag_natFloorPath (d : ℝ) d.2 (fun r =>
      (layerAlgorithm.perimLargest m (layerWatchStart m EdgePeelingAlgorithm.pickLargest r) : ℝ) / ℓ)

private theorem ordinaryLayerPath_eq_sampled {m : BMap} [Finite m.Dart] (ℓ : ℕ) (d : ℝ≥0) :
    ordinaryLayerPath ℓ d m =
      sampledPath d (layerWatchHeight m EdgePeelingAlgorithm.pickLargest)
        (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ) := by
  funext t
  symm
  exact sampledPath_layerWatchHeight (finite_hasFiniteApproximants m)
    EdgePeelingAlgorithm.pickLargest (fun _ _ => List.mem_of_find?_eq_some) _
    (fun i hi => by
      unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
      rw [hi]
      simp) d t

private theorem ordinaryClockError_eq_mesh (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ) {d : ℝ}
    (hd : 0 < d) (m : BMap) (t : ℝ≥0) :
    let a := Real.toNNReal ((ℓ : ℝ)*d)
    let h := layerWatchHeight m EdgePeelingAlgorithm.pickLargest
    let u i := (layerAlgorithm.perimLargest m i : ℝ) / ℓ
    ordinaryClockError q γ ℓ d t m =
      (meshPath a (fun j => (h j : ℝ≥0) / d.toNNReal) t : ℝ) -
        (aq q γ / 2) * (∫ s in (0:ℝ)..(t : ℝ), 1 / meshPath a u s.toNNReal) := by
  dsimp only [ordinaryClockError,meshPath]
  rw [Real.coe_toNNReal _ hd.le]
  have ha : ((Real.toNNReal ((ℓ : ℝ)*d) : ℝ≥0) : ℝ) = ℓ*d :=
    Real.coe_toNNReal _ (by positivity)
  have he : ⌊Real.toNNReal ((ℓ : ℝ)*d)*t⌋₊ = ⌊(ℓ : ℝ)*d*t⌋₊ := by
    change ⌊((Real.toNNReal ((ℓ : ℝ)*d) * t : ℝ≥0) : ℝ)⌋₊ = _
    rw [NNReal.coe_mul,ha]
  rw [he]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  have hs0 : 0 ≤ s := (uIcc_of_le t.2 ▸ hs).1
  change _ = 1 / ((layerAlgorithm.perimLargest m
    ⌊((Real.toNNReal ((ℓ : ℝ)*d) * s.toNNReal : ℝ≥0) : ℝ)⌋₊ : ℝ) / ℓ)
  rw [NNReal.coe_mul,ha,Real.coe_toNNReal _ hs0]

/-- On a coupled ordinary sequence with peeling-time scaling, live
intervals and the absorption tail give height-time convergence along a
subsequence. The peeling-time input is intended to come from Proposition 6.6. -/
theorem exists_subseq_ordinary_heightLimit_of_coupling
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (m : ℕ → Ω → BMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = boltzmannLaw q (p n))
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (hdpos : ∀ n, 0 < d (p n))
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) (R : Ω → ℝ≥0) :
    let qtime := Real.toNNReal (cq c θ)
    let speed := Real.toNNReal (2 * cq c θ / aq q γ)
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
    let a n := Real.toNNReal ((p n : ℝ)*d (p n))
    let u n w i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n
    AEPath μ Z →
    (∀ n, AEMeasurable (fun w => meshPath (a n) (u n w) (R w)) μ) →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (X w) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
      ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoInLaw atTop (fun _ => μ)
      (fun n w => ordinaryLayerPath (p (φ n)) (d (p (φ n))).toNNReal (m (φ n) w)) μ Z := by
  dsimp only
  intro hZ heval hpath
  let qtime := Real.toNNReal (cq c θ)
  let speed := Real.toNNReal (2 * cq c θ / aq q γ)
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
  let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
  let a n := Real.toNNReal ((p n : ℝ)*d (p n))
  let u n w i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n
  let h n w := layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest
  have ⟨hqtime,hspeed,hfactor⟩ := reciprocal_clock_factor hq hθ
  have hAEM (n : ℕ) : AEMeasurable (m n) μ := (hm n).aemeasurable
  have hfinite (n : ℕ) : ∀ᵐ w ∂μ, Finite (m n w).Dart := by
    apply ae_of_ae_map (hAEM n) (p := fun v : BMap => Finite v.Dart)
    rw [hlaw n]
    exact (P64.ae_finiteDart_perimeter_boltzmannLaw q (p n)).mono (fun _ z => z.1)
  have hlive := ordinary_live_band_of_scaling m p d hp hdpos hqtime y ζ (by
    filter_upwards [hpath] with w ⟨hy,hx,hJ,_,_,_⟩
    exact ⟨hy,isCadlag_comp_monotone hx (continuous_const.mul continuous_id)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime)),hJ⟩)
  obtain ⟨φ,hφ,hclock⟩ := exists_subseq_ordinary_reciprocalApprox hq hθ m hAEM p hpInf hlaw d hd τ hlive
  obtain ⟨ψ,hψ,hsmall⟩ := exists_subseq_largest_smallAfterEntrance hq layerAlgorithm layerAlgorithm_exhaustive
    (fun n => m (φ n)) (fun n => hm (φ n)) (fun n => p (φ n)) (fun n => hp (φ n))
    (hpInf.comp hφ.tendsto_atTop) (fun n => hlaw (φ n)) (fun n => a (φ n))
    (Eventually.of_forall fun n => Real.toNNReal_pos.mpr (mul_pos
      (by exact_mod_cast hp (φ n)) (hdpos (φ n)))) R τ X (fun n => heval (φ n)) (by
      filter_upwards [hpath] with w ⟨hy,_,hJ,hSmall,hR,hZero⟩
      have hsub := hJ.subseq hφ
      refine ⟨hR,hZero,hsub,hSmall,fun T hT => ?_⟩
      obtain ⟨b,hb,_,h⟩ := eventually_live_lower_bound hy hqtime hT hsub
      exact ⟨b,hb,h⟩)
  let k := φ ∘ ψ
  have hk : StrictMono k := hφ.comp hψ
  let D (n : ℕ) := (d (p (k n))).toNNReal
  have hD₀ : Tendsto (fun n => d (p (k n))) atTop atTop :=
    hd.comp (hpInf.comp hk.tendsto_atTop)
  have hD : Tendsto D atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (hD₀.eventually_ge_atTop (b : ℝ)).mono fun n hn =>
      NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ (hdpos (k n)).le])
  have ha : Tendsto (fun n => a (k n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    refine (hD₀.eventually_ge_atTop (b : ℝ)).mono fun n hn => NNReal.coe_le_coe.mp ?_
    have hp' : (1 : ℝ) ≤ p (k n) := by exact_mod_cast hp (k n)
    dsimp only [a]
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (hdpos (k n)).le)]
    exact hn.trans (le_mul_of_one_le_left (hdpos (k n)).le hp')
  let Y n w := ordinaryLayerPath (p (k n)) (D n) (m (k n) w)
  have hY (n : ℕ) : AEPath μ (Y n) := by
    have H := aePath_ordinaryLayerPath q (p (k n)) (D n)
    exact ⟨fun t => ((hlaw (k n)).symm ▸ H.1 t).comp_aemeasurable (hAEM (k n)),
      ae_of_ae_map (hAEM (k n)) ((hlaw (k n)).symm ▸ H.2)⟩
  have he (n : ℕ) : ∀ᵐ w ∂μ, Y n w = sampledPath (D n) (h (k n) w) (u (k n) w) := by
    filter_upwards [hfinite (k n)] with w hw
    let : Finite (m (k n) w).Dart := hw
    exact ordinaryLayerPath_eq_sampled (p (k n)) (D n)
  refine ⟨k,hk,?_⟩
  have H := tendstoInLaw_cycleHeight_of_reciprocalClock ha hD hqtime hspeed
    (fun n => h (k n)) (fun n => u (k n)) y ζ
    (fun n => (hY n).congr (he n)) hZ
    (hpath.mono fun w ⟨_,_,hJ,_,_,_⟩ => hJ.subseq hk)
    (by
      filter_upwards [hpath,hsmall,ae_all_iff.mpr hfinite] with w ⟨hy,hx,_,hEnd,_,_⟩ hs hf
      refine ⟨hy,hx,fun n => ⟨?_,?_⟩,hs,fun _ => hEnd⟩
      · let : Finite (m (k n) w).Dart := hf (k n)
        exact layerWatchHeight_monotone (finite_hasFiniteApproximants _)
          EdgePeelingAlgorithm.pickLargest (fun _ _ => List.mem_of_find?_eq_some)
      · exact K4Clocks.isCadlag_natFloorPath (a (k n) : ℝ) (a (k n)).2 (u (k n) w))
    (by
      filter_upwards [hclock] with w hw T hT
      have H := Metric.tendstoUniformlyOn_iff.mp (hw T hT)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hψ.tendsto_atTop.eventually (H ε hε)] with n hn t ht
      have heq : ordinaryClockError q γ (p (k n)) (d (p (k n))) t (m (k n) w) =
          (meshPath (a (k n)) (fun j => (h (k n) w j : ℝ≥0) / D n) t : ℝ) -
            (aq q γ / 2) * (∫ s in (0:ℝ)..(t : ℝ), 1 / meshPath (a (k n)) (u (k n) w) s.toNNReal) :=
        ordinaryClockError_eq_mesh q γ (p (k n)) (hdpos (k n)) (m (k n) w) t
      have HH : dist 0 (ordinaryClockError q γ (p (k n)) (d (p (k n))) t (m (k n) w)) < ε := hn t ht
      rw [heq] at HH
      rw [hfactor]
      exact HH)
  refine ⟨fun n => ⟨(hY n).1,aemeasurable_const⟩,H.2.1,(fun n => (hY n).2),H.2.2.2.1,?_⟩
  intro F hF hbound hcont
  apply (H.2.2.2.2 F hF hbound hcont).congr
  intro n
  exact integral_congr_ae ((he n).mono fun w hw => congrArg (fun z : Path => F (z,())) hw.symm)

end GrowthFragmentationMartingales.T68
