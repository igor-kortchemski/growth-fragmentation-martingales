/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryHeightLimit
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private structure OrdinaryMapCode where
  perimeter : ℕ
  cls : allMapClasses perimeter

private noncomputable def OrdinaryMapCode.map (z : OrdinaryMapCode) : BMap :=
  Quotient.out z.cls.val

private instance : Countable OrdinaryMapCode := by
  let : ∀ p : ℕ, Countable (allMapClasses p) := countable_allMapClasses
  let f (z : OrdinaryMapCode) : Σ p : ℕ, allMapClasses p := ⟨z.perimeter,z.cls⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨p,x⟩ ⟨l,y⟩ h
  cases h
  rfl

private instance : MeasurableSpace OrdinaryMapCode := ⊤

private instance : DiscreteMeasurableSpace OrdinaryMapCode := ⟨fun _ => trivial⟩

private noncomputable def ordinaryCodeLaw (q : ℕ → NNReal) (p : ℕ) : Measure OrdinaryMapCode :=
  Measure.sum (fun x : allMapClasses p =>
    ((Quotient.out x.val).weight q / partWfull q p) •
      @Measure.dirac OrdinaryMapCode inferInstance ⟨p,x⟩)

private theorem ordinaryCodeLaw_map (q : ℕ → NNReal) (p : ℕ) :
    (ordinaryCodeLaw q p).map OrdinaryMapCode.map = boltzmannLaw q p := by
  have hm : Measurable OrdinaryMapCode.map := measurable_from_top
  unfold ordinaryCodeLaw boltzmannLaw
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext x
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_dirac' hm]
  rfl

/-- The peeling-time limit for ordinary maps admits a Skorokhod coupling
that retains the full maps and the limiting input. -/
theorem exists_ordinary_input_coupling {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (a : ℕ → ℝ≥0)
    (h : TendstoInLaw atTop (fun n => boltzmannLaw q (p n))
      (fun n m => meshPath (a n) (fun i => (layerAlgorithm.perimLargest m i : ℝ) / p n)) ν X) :
    ∃ μ : Measure (unitInterval × Ω), IsProbabilityMeasure μ ∧ MeasurePreserving Prod.snd μ ν ∧
      ∃ m : ℕ → unitInterval × Ω → BMap,
        (∀ n, Measurable (m n)) ∧ (∀ n, μ.map (m n) = boltzmannLaw q (p n)) ∧
          ∀ᵐ w ∂μ, J1Tendsto
            (fun n => meshPath (a n) (fun i => (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n))
            (X w.2) := by
  let μ n := ordinaryCodeLaw q (p n)
  have fmeas : Measurable OrdinaryMapCode.map := measurable_from_top
  have hmap (n : ℕ) : (μ n).map OrdinaryMapCode.map = boltzmannLaw q (p n) :=
    ordinaryCodeLaw_map q (p n)
  let hprob (n : ℕ) : IsProbabilityMeasure (μ n) := by
    constructor
    have H := Measure.map_apply fmeas (μ := μ n) MeasurableSet.univ
    rw [hmap n,preimage_univ] at H
    exact H.symm.trans (P64.isProbabilityMeasure_boltzmannLaw hq (hp n)).measure_univ
  let : ∀ n, IsProbabilityMeasure (μ n) := hprob
  let : Nonempty OrdinaryMapCode := nonempty_of_isProbabilityMeasure (μ 0)
  let Y n m := meshPath (a n) (fun i => (layerAlgorithm.perimLargest m i : ℝ) / p n)
  have hL : TendstoInLaw atTop μ (fun n z => Y n z.map) ν X := by
    refine ⟨fun n => ⟨fun _ => measurable_from_top.aemeasurable,aemeasurable_const⟩,
      h.2.1,(fun n => ?_),h.2.2.2.1,?_⟩
    · have H : ∀ᵐ m ∂(μ n).map OrdinaryMapCode.map, IsCadlag (Y n m) :=
        (hmap n).symm ▸ h.2.2.1 n
      exact ae_of_ae_map fmeas.aemeasurable H
    · intro F hF hb hc
      apply (h.2.2.2.2 F hF hb hc).congr
      intro n
      have hY : AEPath ((μ n).map OrdinaryMapCode.map) (Y n) :=
        (hmap n).symm ▸ h.aePath n
      change (∫ m, F (Y n m,()) ∂boltzmannLaw q (p n)) = ∫ z, F (Y n z.map,()) ∂μ n
      rw [← hmap n]
      exact integral_map (f := fun m => F (Y n m,())) fmeas.aemeasurable
        ((hF.comp_aemeasurable (hY.aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable)
  obtain ⟨P,hP,hPr,W,hW,hconv⟩ := Lemma17Node.exists_input_driver_coupling hL
  let M n := OrdinaryMapCode.map ∘ W n
  exact ⟨P,hP,hPr,M,fun n => fmeas.comp (hW n).measurable,
    fun n => by rw [← Measure.map_map fmeas (hW n).measurable,(hW n).map_eq,hmap n],hconv⟩

/-- For ordinary maps, the peeling-time limit transfers to the actual
layer samples. The limiting driver input is retained in the coupling. -/
theorem tendstoInLaw_ordinary_height_of_peelingLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (y : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (R : Ω → ℝ≥0) (hR : Measurable R) (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hdpos : ∀ l > 0, 0 < d l) :
    let qtime := Real.toNNReal (cq c θ)
    let speed := Real.toNNReal (2*cq c θ / aq q γ)
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
    TendstoInLaw atTop (boltzmannLaw q)
      (fun l m => meshPath (Real.toNNReal ((l : ℝ)*d l))
        (fun i => (layerAlgorithm.perimLargest m i : ℝ) / l)) ν X →
    AEPath ν Z →
    (∀ᵐ w ∂ν, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
      ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0) →
    TendstoInLaw atTop (boltzmannLaw q) (fun l => ordinaryLayerPath l (d l).toNNReal) ν Z := by
  dsimp only
  intro hpeel hZ hlive
  let qtime := Real.toNNReal (cq c θ)
  let speed := Real.toNNReal (2*cq c θ / aq q γ)
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
  let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
  let Y (l : ℕ) (m : BMap) : Path := meshPath (Real.toNNReal ((l : ℝ)*d l))
    (fun i => (layerAlgorithm.perimLargest m i : ℝ) / l)
  let U l := ordinaryLayerPath l (d l).toNNReal
  change TendstoInLaw atTop (boltzmannLaw q) U ν Z
  apply tendstoInLawJoint_of_subseq (fun l => aePath_ordinaryLayerPath q l _) (fun _ => aemeasurable_const)
    hZ aemeasurable_const
  intro ns hns
  let p n := ns (n+1)
  have hp (n : ℕ) : 0 < p n := (Nat.succ_pos n).trans_le (hns.id_le _)
  have hpInf : Tendsto p atTop atTop := hns.tendsto_atTop.comp
    (strictMono_nat_of_lt_succ (fun n => Nat.lt_succ_self (n+1))).tendsto_atTop
  have H := hpeel.comp_tendsto hpInf
  obtain ⟨μ,hμ,hpr,m,hm,hlaw,hJ⟩ := exists_ordinary_input_coupling hq p hp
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
  obtain ⟨φ,hφ,hheight⟩ := exists_subseq_ordinary_heightLimit_of_coupling hq hθ m hm p hp hpInf hlaw d hd
    (fun n => hdpos _ (hp n)) (y ∘ Prod.snd) (ζ ∘ Prod.snd) (R ∘ Prod.snd) hZμ heval (by
      filter_upwards [hpr.quasiMeasurePreserving.ae hlive,hJ] with w ⟨hy,hX,hSmall,hR',hZero⟩ hJ'
      exact ⟨hy,hX,hJ',hSmall,hR',hZero⟩)
  let ms n := φ n + 1
  refine ⟨ms,fun _ _ h => Nat.succ_lt_succ (hφ h),?_⟩
  refine ⟨fun n => ⟨(aePath_ordinaryLayerPath q _ _).1,aemeasurable_const⟩,
    ⟨hZ.1,aemeasurable_const⟩,fun n => (aePath_ordinaryLayerPath q _ _).2,hZ.2,?_⟩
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
  have hFYn : AEMeasurable (fun m => F (U l m,())) (boltzmannLaw q l) :=
    hF.comp_aemeasurable ((aePath_ordinaryLayerPath q l _).aemeasurable.prodMk aemeasurable_const)
  change (∫ w, F (U l (m (φ n) w),()) ∂μ) = ∫ m, F (U l m,()) ∂boltzmannLaw q l
  rw [show boltzmannLaw q l = μ.map (m (φ n)) from (hlaw (φ n)).symm,integral_map (hm (φ n)).aemeasurable
    ((hlaw (φ n)).symm ▸ hFYn.aestronglyMeasurable)]

end GrowthFragmentationMartingales.T68
