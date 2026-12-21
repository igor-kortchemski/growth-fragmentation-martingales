/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteWatchMeasurable
public import GrowthFragmentationMartingales.Proofs.T68.WatchDataCoupling

public section

open Function Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P66 GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private noncomputable def infiniteWatchData (u : BMap) : WatchData :=
  (layerAlgorithm.perimInf u, layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap))

private theorem aemeasurable_infiniteWatchData
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    AEMeasurable infiniteWatchData μ :=
  (aemeasurable_pi_iff.mpr (aemeasurable_perimInf hq layerAlgorithm layerAlgorithm_exhaustive hℓ hμ)).prodMk
    (aemeasurable_pi_iff.mpr (aemeasurable_infinite_layerWatchHeight hq hℓ hμ))

/-- The infinite distinguished cycle read at the successive actual
layer starts. -/
@[expose] noncomputable def infiniteLayerPath (ℓ : ℕ) (d : ℝ≥0) (u : BMap) : Path :=
  fun t => (layerAlgorithm.perimInf u
    (layerWatchStart u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) ⌊d*t⌋₊) : ℝ) / ℓ

private theorem infiniteLayerPath_eq_sampled {u : BMap} (hu : HasFiniteApproximants u)
    (ℓ : ℕ) (d : ℝ≥0) :
    infiniteLayerPath ℓ d u = sampledPath d (infiniteWatchData u).2
      (fun i => ((infiniteWatchData u).1 i : ℝ) / ℓ) := by
  funext t
  symm
  exact sampledPath_layerWatchHeight hu (EdgePeelingAlgorithm.pickInfinite u.toRootedMap)
    (fun _ _ => List.mem_of_find?_eq_some) _ (fun i hi => by
      unfold infiniteWatchData EdgePeelingAlgorithm.perimInf EdgePeelingAlgorithm.distHalfPerim
      dsimp only
      rw [hi]
      simp) d t

private theorem aePath_infiniteLayerPath {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ ℓ ≥ 1, IsInfiniteBoltzmann q ℓ (U ℓ))
    (ℓ : ℕ) (d : ℝ≥0) : AEPath (U ℓ) (infiniteLayerPath ℓ d) := by
  by_cases hℓ : 0 < ℓ
  · have he := (ae_hasFiniteApproximants (hU ℓ hℓ)).mono fun u hu => infiniteLayerPath_eq_sampled hu ℓ d
    have H : AEPath (U ℓ) (fun u => sampledPath d (infiniteWatchData u).2
        (fun i => ((infiniteWatchData u).1 i : ℝ) / ℓ)) :=
      ⟨fun t => (measurable_sampledWatchData ℓ d t).comp_aemeasurable
        (aemeasurable_infiniteWatchData hq hℓ (hU ℓ hℓ)),
        ae_of_all _ (fun u => isCadlag_sampledPath _ _ _)⟩
    exact H.congr (he.mono fun _ hw => hw.symm)
  · have hzero : ℓ = 0 := by omega
    subst ℓ
    have he : infiniteLayerPath 0 d = fun _ _ => 0 := by
      funext u t
      simp [infiniteLayerPath]
    rw [he]
    exact ⟨fun _ => aemeasurable_const,ae_of_all _ (fun _ => K4Clocks.isCadlag_natFloorPath 0 le_rfl (fun _ => (0 : ℝ)))⟩

/-- Transfer the infinite peeling-time law on the actual map watch
through the reciprocal clock when the calibrated height lifetime is infinite. -/
theorem tendstoInLaw_infinite_height_of_peelingLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (U : ℕ → Measure BMap) (hU : ∀ ℓ ≥ 1, IsInfiniteBoltzmann q ℓ (U ℓ))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (y : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (hdpos : ∀ l > 0, 0 < d l) :
    let a (l : ℕ) := Real.toNNReal ((l:ℝ)*d l)
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
    TendstoInLaw atTop U
      (fun l m => meshPath (a l) (fun i => (layerAlgorithm.perimInf m i : ℝ)/l)) ν X →
    AEPath ν Z →
    (∀ᵐ w ∂ν, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      lampertiTotal (1-θ) (y w) (ζ w) = ⊤) →
    TendstoInLaw atTop U (fun l => infiniteLayerPath l (d l).toNNReal) ν Z := by
  dsimp only
  intro hpeel hZ hlive
  let a (l : ℕ) := Real.toNNReal ((l:ℝ)*d l)
  let qtime := (cq c θ).toNNReal
  let speed := (2 * cq c θ / aq q γ).toNNReal
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
  let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
  let V l := (U l).map infiniteWatchData
  let Y l (w : WatchData) := sampledPath (d l).toNNReal w.2 (fun i => (w.1 i : ℝ) / l)
  let L l := infiniteLayerPath l (d l).toNNReal
  have hL (l : ℕ) : AEPath (U l) (L l) := aePath_infiniteLayerPath hq U hU _ _
  apply tendstoInLawJoint_of_subseq hL (fun _ => aemeasurable_const) hZ aemeasurable_const
  intro ns hns
  let p n := ns (n+1)
  have hp (n : ℕ) : 0 < p n := (Nat.succ_pos n).trans_le (hns.id_le _)
  have hpInf : Tendsto p atTop atTop := hns.tendsto_atTop.comp
    (strictMono_nat_of_lt_succ (fun n => Nat.lt_succ_self (n+1))).tendsto_atTop
  have hW (l : ℕ) (hl : 0 < l) : AEMeasurable infiniteWatchData (U l) :=
    aemeasurable_infiniteWatchData hq hl (hU l hl)
  obtain ⟨μ,hμ,hpr,m,hm,hlaw,hJ⟩ := exists_watchData_input_coupling
    (fun n => U (p n)) (fun n => (hU _ (hp n)).1) infiniteWatchData
    (fun n => hW _ (hp n)) p (fun n => a (p n)) (hpeel.comp_tendsto hpInf)
  let : IsProbabilityMeasure μ := hμ
  have hZμ : AEPath μ (Z ∘ Prod.snd) :=
    ⟨fun t => ((hpr.map_eq.symm ▸ hZ.1 t)).comp_aemeasurable hpr.measurable.aemeasurable,
      hpr.quasiMeasurePreserving.ae hZ.2⟩
  have hY (n : ℕ) : AEPath μ (Y (p n) ∘ m n) :=
    ⟨fun t => ((measurable_sampledWatchData _ _ t).comp (hm n)).aemeasurable,
      ae_of_all _ (fun w => show IsCadlag (Y (p n) (m n w)) from isCadlag_sampledPath _ _ _)⟩
  have hErr {f b T ε : ℝ} (hf : 0 < f) (hb : 0 < b) (hT : 0 ≤ T) (hε : 0 < ε) :
      Tendsto (fun l => V l {u |
        (∀ i ≤ ⌊(l : ℝ)*d l*T⌋₊, f ≤ (u.1 i : ℝ)/l ∧ (u.1 i : ℝ)/l ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ l (d l) t u.1 u.2|}) atTop (𝓝 0) := by
    refine (tendsto_infinite_reciprocalClock_on_band hq hθ U hU hf hb hT d hd hε).congr' ?_
    filter_upwards [hd.eventually_ge_atTop (0 : ℝ),eventually_gt_atTop (0 : ℕ)] with l hdl hl
    symm
    exact Measure.map_apply_of_aemeasurable (hW l hl) (measurableSet_watchBandEvent q γ l (d l) f b T ε hdl)
  have hmono (n : ℕ) : ∀ᵐ w ∂μ, Monotone (m n w).2 := by
    have hMeas : MeasurableSet {z : WatchData | Monotone z.2} := by
      change MeasurableSet {z : WatchData | ∀ i j : ℕ, i ≤ j → z.2 i ≤ z.2 j}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)
    apply ae_of_ae_map (hm n).aemeasurable (p := fun z : WatchData => Monotone z.2)
    rw [hlaw n, ae_map_iff (hW _ (hp n)) hMeas]
    filter_upwards [ae_hasFiniteApproximants (hU _ (hp n))] with u hu
    exact layerWatchHeight_monotone hu _ (fun _ _ => List.mem_of_find?_eq_some)
  obtain ⟨φ,hφ,hheight⟩ := exists_subseq_watch_heightLimit_of_coupling hq hθ V m
    (fun n => (hm n).aemeasurable) p hp hpInf hlaw d hd (fun n => hdpos _ (hp n))
    Prod.fst Prod.snd hErr (y ∘ Prod.snd) (ζ ∘ Prod.snd) hY hZμ (by
      filter_upwards [hpr.quasiMeasurePreserving.ae hlive,hJ,ae_all_iff.mpr hmono] with
        w ⟨hy,hX,htop⟩ hj hm'
      have hB : lampertiTotal (1-θ) (y w.2) (ζ w.2) / (speed : ℝ≥0∞) = ⊤ := by
        rw [htop,ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
      exact ⟨hy,hX,hm',hj,fun h => (h.not_ge (ge_of_eq hB)).elim,
        fun h => (h.not_ge (ge_of_eq hB)).elim⟩)
  refine ⟨fun n => φ n + 1,fun _ _ h => Nat.succ_lt_succ (hφ h),?_⟩
  refine ⟨fun n => ⟨(hL _).1,aemeasurable_const⟩,⟨hZ.1,aemeasurable_const⟩,
    fun n => (hL _).2,hZ.2,?_⟩
  intro F hF hb hc
  have hlim := hheight.2.2.2.2 F hF hb hc
  change Tendsto (fun n => ∫ w, F (Y (p (φ n)) (m (φ n) w),()) ∂μ) atTop
    (𝓝 (∫ w, F (Z w.2,()) ∂μ)) at hlim
  have heq : (∫ w, F (Z w.2,()) ∂μ) = ∫ w, F (Z w,()) ∂ν := by
    rw [← hpr.map_eq,integral_map hpr.measurable.aemeasurable]
    exact hpr.map_eq.symm ▸
      (hF.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable
  rw [heq] at hlim
  apply hlim.congr
  intro n
  let l := p (φ n)
  have hfY : Measurable (fun u : WatchData => F (Y l u, ())) :=
    hF.comp ((measurable_pi_iff.mpr (measurable_sampledWatchData l (d l).toNNReal)).prodMk measurable_const)
  change (∫ w, F (Y l (m (φ n) w),()) ∂μ) = ∫ w, F (L l w,()) ∂U l
  calc
    _ = ∫ u, F (Y l u,()) ∂V l := by
      rw [show V l = μ.map (m (φ n)) from (hlaw (φ n)).symm,
        integral_map (hm (φ n)).aemeasurable hfY.aestronglyMeasurable]
    _ = ∫ w, F (Y l (infiniteWatchData w),()) ∂U l :=
      integral_map (hW l (hp (φ n))) hfY.aestronglyMeasurable
    _ = _ := integral_congr_ae ((ae_hasFiniteApproximants (hU l (hp (φ n)))).mono
      fun u hu => congrArg (fun z : Path => F (z,())) (infiniteLayerPath_eq_sampled hu l _).symm)

end GrowthFragmentationMartingales.T68
