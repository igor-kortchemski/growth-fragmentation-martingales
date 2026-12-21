/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PointedInputCoupling
public import GrowthFragmentationMartingales.Proofs.T68.PointedAbsorption
public import GrowthFragmentationMartingales.Proofs.T68.WatchHeightLimit

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private noncomputable def pointedWatchHeight (u : PMap) :=
  layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)

/-- The marked cycle read at the successive actual pointed layer starts. -/
@[expose] noncomputable def pointedLayerPath (l : ℕ) (d : ℝ≥0) (u : PMap) : Path :=
  fun t => (layerAlgorithm.perimPointed u (layerWatchStart u.map
    (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) ⌊d*t⌋₊) : ℝ)/l

theorem aePath_pointedLayerPath (q : ℕ → NNReal) (l : ℕ) (d : ℝ≥0) :
    AEPath (pointedBoltzmannLaw q l) (pointedLayerPath l d) :=
  ⟨fun _ => measurable_from_top.aemeasurable, ae_of_all _ fun u =>
    K4Clocks.isCadlag_natFloorPath (d : ℝ) d.2 (fun r => (layerAlgorithm.perimPointed u
      (layerWatchStart u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) r) : ℝ)/l)⟩

private theorem pointedLayerPath_eq_sampled {u : PMap} (hu : HasFiniteApproximants u.map)
    (ℓ : ℕ) (d : ℝ≥0) :
    pointedLayerPath ℓ d u = sampledPath d (pointedWatchHeight u)
      (fun i => (layerAlgorithm.perimPointed u i : ℝ) / ℓ) := by
  funext t
  symm
  exact sampledPath_layerWatchHeight hu (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
    (fun _ _ => List.mem_of_find?_eq_some) _ (fun i hi => by
      unfold EdgePeelingAlgorithm.perimPointed EdgePeelingAlgorithm.distHalfPerim
      rw [hi]
      simp) d t

/-- The pointed height limit on the actual finite marked maps, using
the peeling-time law and the discrete excursion bound for absorption. -/
theorem tendstoInLaw_pointed_height_of_peelingLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (y : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (R : Ω → ℝ≥0) (hR : Measurable R) (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hdpos : ∀ l > 0, 0 < d l) :
    let qtime := Real.toNNReal (cq c θ)
    let speed := Real.toNNReal (2*cq c θ / aq q γ)
    let τ (w : Ω) := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
    TendstoInLaw atTop (pointedBoltzmannLaw q)
      (fun l m => meshPath (Real.toNNReal ((l : ℝ)*d l))
        (fun i => (layerAlgorithm.perimPointed m i : ℝ) / l)) ν X →
    AEPath ν Z →
    (∀ᵐ w ∂ν, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
      ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0) →
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun l => pointedLayerPath l (d l).toNNReal) ν Z := by
  dsimp only
  intro hpeel hZ hlive
  let qtime := Real.toNNReal (cq c θ)
  let speed := Real.toNNReal (2*cq c θ / aq q γ)
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
  let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
  let Y (l : ℕ) (m : PMap) : Path := meshPath (Real.toNNReal ((l : ℝ)*d l))
    (fun i => (layerAlgorithm.perimPointed m i : ℝ) / l)
  let U l := pointedLayerPath l (d l).toNNReal
  change TendstoInLaw atTop (pointedBoltzmannLaw q) U ν Z
  apply tendstoInLawJoint_of_subseq (fun l => aePath_pointedLayerPath q l _) (fun _ => aemeasurable_const)
    hZ aemeasurable_const
  intro ns hns
  let p n := ns (n+1)
  have hp (n : ℕ) : 0 < p n := (Nat.succ_pos n).trans_le (hns.id_le _)
  have hpInf : Tendsto p atTop atTop := hns.tendsto_atTop.comp
    (strictMono_nat_of_lt_succ (fun n => Nat.lt_succ_self (n+1))).tendsto_atTop
  have H := hpeel.comp_tendsto hpInf
  obtain ⟨μ,hμ,hpr,m,hm,hlaw,hJ⟩ := exists_pointed_input_coupling hq p hp
    (fun n => Real.toNNReal ((p n : ℝ)*d (p n))) H
  let : IsProbabilityMeasure μ := hμ
  have hZμ : AEPath μ (Z ∘ Prod.snd) := by
    refine ⟨fun t => ((hpr.map_eq.symm ▸ hZ.1 t)).comp_aemeasurable hpr.measurable.aemeasurable,
      hpr.quasiMeasurePreserving.ae hZ.2⟩
  have hY (n : ℕ) : AEPath μ (Y (p n) ∘ m n) := by
    have H := hpeel.aePath (p n)
    exact ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hm n).aemeasurable,
      ae_of_ae_map (hm n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
  have heval (n : ℕ) : AEMeasurable (fun w => Y (p n) (m n w) (R w.2)) μ :=
    (hY n).aemeasurable_eval (hR.comp measurable_snd).aemeasurable
  let τ (w : unitInterval × Ω) := lampertiTotal (-θ) (y w.2) (ζ w.2) / (qtime : ℝ≥0∞)
  let A n := Real.toNNReal ((p n : ℝ)*d (p n))
  have hs := hpr.quasiMeasurePreserving.ae hlive
  obtain ⟨ψ,hψ,hsmall⟩ := exists_subseq_pointed_smallAfterEntrance hq layerAlgorithm layerAlgorithm_exhaustive m hm p hp
    hlaw A (Eventually.of_forall fun n => Real.toNNReal_pos.mpr
      (mul_pos (by exact_mod_cast hp n) (hdpos _ (hp n))))
    (R ∘ Prod.snd) τ (X ∘ Prod.snd) heval (by
      filter_upwards [hs,hJ] with w ⟨hy,_,hSmall,hR',hZero⟩ hJ'
      refine ⟨hR',hZero,hJ',hSmall,fun T hT => ?_⟩
      obtain ⟨b,hb,_,h⟩ := eventually_live_lower_bound hy
        (Real.toNNReal_pos.mpr (P66.cq_pos hq)) hT hJ'
      exact ⟨b,hb,h⟩)
  have he (n : ℕ) : ∀ᵐ w ∂μ, U (p n) (m n w) =
      sampledPath (d (p n)).toNNReal (pointedWatchHeight (m n w))
        (fun i => (layerAlgorithm.perimPointed (m n w) i : ℝ) / p n) := by
    have H := ae_of_ae_map (hm n).aemeasurable
      ((hlaw n).symm ▸ ae_pointedBoltzmann_finiteDart q (p n))
    exact H.mono fun w hw => by
      let : Finite (m n w).map.Dart := hw
      exact pointedLayerPath_eq_sampled (finite_hasFiniteApproximants _) _ _
  have hm' (n : ℕ) : ∀ᵐ w ∂μ, Monotone (pointedWatchHeight (m n w)) := by
    have H := ae_of_ae_map (hm n).aemeasurable
      ((hlaw n).symm ▸ ae_pointedBoltzmann_finiteDart q (p n))
    filter_upwards [H] with w hw
    let : Finite (m n w).map.Dart := hw
    exact layerWatchHeight_monotone (finite_hasFiniteApproximants _) _ (fun _ _ => List.mem_of_find?_eq_some)
  have hyData (n : ℕ) : AEPath μ (fun w => sampledPath (d (p n)).toNNReal (pointedWatchHeight (m n w))
      (fun i => (layerAlgorithm.perimPointed (m n w) i : ℝ) / p n)) := by
    have H := aePath_pointedLayerPath q (p n) (d (p n)).toNNReal
    have H' : AEPath μ (U (p n) ∘ m n) :=
      ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hm n).aemeasurable,
        ae_of_ae_map (hm n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
    exact H'.congr (he n)
  obtain ⟨χ,hχ,hheight'⟩ := exists_subseq_watch_heightLimit_of_coupling hq hθ
    (pointedBoltzmannLaw q) (m ∘ ψ) (fun n => (hm (ψ n)).aemeasurable) (p ∘ ψ)
    (fun n => hp (ψ n)) (hpInf.comp hψ.tendsto_atTop) (fun n => hlaw (ψ n))
    d hd (fun n => hdpos _ (hp (ψ n))) (fun u i => layerAlgorithm.perimPointed u i) pointedWatchHeight
    (fun hf hb hT hε => tendsto_pointed_reciprocalClock_on_band hq hθ hf hb hT d hd hε)
    (y ∘ Prod.snd) (ζ ∘ Prod.snd) (fun n => hyData (ψ n)) hZμ (by
      filter_upwards [hs,hJ,hsmall,ae_all_iff.mpr hm'] with w ⟨hy,hX,hSmall,_,_⟩ hj hs hmono
      exact ⟨hy,hX,fun n => hmono (ψ n),hj.subseq hψ,fun _ => hs,fun _ => hSmall⟩)
  let φ := ψ ∘ χ
  have hφ := hψ.comp hχ
  have hheight : TendstoInLaw atTop (fun _ => μ)
      (fun n w => U (p (φ n)) (m (φ n) w)) μ (Z ∘ Prod.snd) := by
    refine ⟨fun n => ⟨?_,aemeasurable_const⟩,hheight'.2.1,fun n => ?_,hheight'.2.2.2.1,?_⟩
    · exact ((hheight'.aePath n).congr ((he (φ n)).mono fun _ h => h.symm)).1
    · exact ((hheight'.aePath n).congr ((he (φ n)).mono fun _ h => h.symm)).2
    · intro F hF hb hc
      apply (hheight'.2.2.2.2 F hF hb hc).congr
      intro n
      exact integral_congr_ae ((he (φ n)).mono fun w hw => congrArg (fun z : Path => F (z,())) hw.symm)
  let ms n := φ n + 1
  refine ⟨ms,fun _ _ h => Nat.succ_lt_succ (hφ h),?_⟩
  refine ⟨fun n => ⟨(aePath_pointedLayerPath q _ _).1,aemeasurable_const⟩,
    ⟨hZ.1,aemeasurable_const⟩,fun n => (aePath_pointedLayerPath q _ _).2,hZ.2,?_⟩
  intro F hF hbound hcont
  have hFZ : AEMeasurable (fun w => F (Z w,())) ν :=
    hF.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have hlim := hheight.2.2.2.2 F hF hbound hcont
  change Tendsto (fun n => ∫ w, F (U (p (φ n)) (m (φ n) w),()) ∂μ) atTop
    (𝓝 (∫ w, F (Z w.2,()) ∂μ)) at hlim
  have heq : (∫ w, F (Z w.2,()) ∂μ) = ∫ w, F (Z w,()) ∂ν := by
    rw [← hpr.map_eq,integral_map hpr.measurable.aemeasurable (hpr.map_eq.symm ▸
      hFZ.aestronglyMeasurable)]
  rw [heq] at hlim
  apply hlim.congr
  intro n
  let l := p (φ n)
  have hFYn : AEMeasurable (fun m => F (U l m,())) (pointedBoltzmannLaw q l) :=
    hF.comp_aemeasurable ((aePath_pointedLayerPath q l _).aemeasurable.prodMk aemeasurable_const)
  change (∫ w, F (U l (m (φ n) w),()) ∂μ) = ∫ m, F (U l m,()) ∂pointedBoltzmannLaw q l
  rw [show pointedBoltzmannLaw q l = μ.map (m (φ n)) from (hlaw (φ n)).symm,integral_map (hm (φ n)).aemeasurable
    ((hlaw (φ n)).symm ▸ hFYn.aestronglyMeasurable)]

end GrowthFragmentationMartingales.T68
