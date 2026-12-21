/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PointedCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- The pointed coupling retains the actual maps and the full height
clock up to absorption. -/
theorem exists_subseq_pointed_fullMesh_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL) 
    (p : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → unitInterval × Ω → PMap), StrictMono k ∧
        (∀ n, Measurable (m n)) ∧ (∀ n, P.map (m n) = pointedBoltzmannLaw q (p (k n))) ∧
        ∀ᵐ w ∂P,
          let a := (cq c θ).toNNReal
          let v := (2*cq c θ / aq q γ).toNNReal
          let τ := lampertiTotal (-θ) (y w.2) (ζ w.2) / (a : ℝ≥0∞)
          let X t := cellProcess (-θ) 1 (y w.2) (ζ w.2) (a*t)
          let u n i := (layerAlgorithm.perimPointed (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ-1)
          let A n := Real.toNNReal ((p (k n) : ℝ)*d n)
          (∀ n, Finite (m n w).map.Dart) ∧ IsCadlag (y w.2) ∧ IsCadlag X ∧
          J1Tendsto (fun n => meshPath (A n) (u n)) X ∧
          (∀ T ∈ beforeAbsorption τ,
            TendstoUniformlyOn (fun n => meshPath (A n) (fun i =>
              (layerWatchHeight (m n w).map (EdgePeelingAlgorithm.pickPointed (m n w).map.toRootedMap (m n w).pt) i : ℝ≥0) / (d n).toNNReal))
              (calibratedHeight θ (y w.2) a v) atTop (Iic T)) ∧
          SmallAfterEntrance u ∧ SmallBeforeAbsorption τ X ∧
          (∀ b > 0, RegularWatchCutoff b X → b < X 0 →
            let Z t := cellProcess (1-θ) 1 (y w.2) (ζ w.2) (v*t)
            J1Tendsto (fun n => taggedStoppedLayerPath θ b (p (k n))
              (layerWatchHeight (m n w).map
                (EdgePeelingAlgorithm.pickPointed (m n w).map.toRootedMap (m n w).pt))
              (layerAlgorithm.perimPointed (m n w)))
              (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b Z then Z t else 0)) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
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
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  let Y (l : ℕ) (m : PMap) := meshPath (Real.toNNReal ((l:ℝ)*d l))
    (fun i => (layerAlgorithm.perimPointed m i:ℝ)/l)
  have hpeel : TendstoInLaw atTop (pointedBoltzmannLaw q) Y μ X := by
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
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
    dsimp only [Y]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  have hlive : ∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
        ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0 := by
    filter_upwards [hprofile] with w ⟨hz,hdecay,hfin⟩
    have hcad : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inl hdecay)
    have hX : IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) := by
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
    refine ⟨hy.cadlag w,hX,hSmall,hτR,fun t ht => ?_⟩
    have hAfter := (ENNReal.div_le_iff_le_mul (Or.inl ha') (Or.inl ENNReal.coe_ne_top)).mp ht
    dsimp only [X]
    rw [N5.cellProcess_eq_inverse (hy.cadlag w) zero_lt_one]
    have hClock : N5.clockScale (-θ) 1 = 1 := by simp [N5.clockScale]
    rw [hClock,one_mul,ite_eq_right]
    rw [ENNReal.coe_mul,mul_comm]
    exact not_lt_of_ge hAfter
  obtain ⟨P,hP,hpr,m,hmeas,hlaw,hJ⟩ := exists_pointed_input_coupling hq p hpos
    (fun n => Real.toNNReal ((p n : ℝ)*d (p n))) (hpeel.comp_tendsto hpInf)
  let : IsProbabilityMeasure P := hP
  have heval (n : ℕ) : AEMeasurable (fun w => Y (p n) (m n w) (R w.2)) P := by
    have H := hpeel.aePath (p n)
    have hY : AEPath P (Y (p n) ∘ m n) :=
      ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hmeas n).aemeasurable,
        ae_of_ae_map (hmeas n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
    exact hY.aemeasurable_eval (hR.comp measurable_snd).aemeasurable
  have hs := hpr.quasiMeasurePreserving.ae hlive
  obtain ⟨φ,hφ,hsmall⟩ := exists_subseq_pointed_smallAfterEntrance hq layerAlgorithm
    layerAlgorithm_exhaustive m hmeas p hpos hlaw
    (fun n => Real.toNNReal ((p n : ℝ)*d (p n))) (Eventually.of_forall fun n =>
      Real.toNNReal_pos.mpr (mul_pos (by exact_mod_cast hpos n) (hdpos _ (hpos n))))
    (R ∘ Prod.snd) (τ ∘ Prod.snd) (X ∘ Prod.snd) heval (by
      filter_upwards [hs,hJ] with w ⟨hy,_,hSmall,hR',hZero⟩ hj
      refine ⟨hR',hZero,hj,hSmall,fun T hT => ?_⟩
      obtain ⟨b,hb,_,h⟩ := eventually_live_lower_bound hy ha hT hj
      exact ⟨b,hb,h⟩)
  obtain ⟨ψ,hψ,hmesh⟩ := exists_subseq_tagged_fullMesh hq hθ (pointedBoltzmannLaw q)
    (m ∘ φ) (fun n => (hmeas (φ n)).aemeasurable) (p ∘ φ) (fun n => hpos (φ n))
    (hpInf.comp hφ.tendsto_atTop) (fun n => hlaw (φ n)) d (fun n => hdpos _ (hpos (φ n)))
    (fun u i => layerAlgorithm.perimPointed u i)
    (fun u => layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
    (fun hf hb hT hε => tendsto_pointed_reciprocalClock_on_band hq hθ hf hb hT d hd hε)
    (y ∘ Prod.snd) (ζ ∘ Prod.snd) (by
      filter_upwards [hs,hJ] with w ⟨hy,hc,_,_,_⟩ hj
      exact ⟨hy,hc,hj.subseq hφ⟩)
  let k := φ ∘ ψ
  have hfinite (n : ℕ) : ∀ᵐ w ∂P, Finite (m (k n) w).map.Dart :=
    ae_of_ae_map (hmeas (k n)).aemeasurable
      ((hlaw (k n)).symm ▸ ae_pointedBoltzmann_finiteDart q (p (k n)))
  refine ⟨P,hP,hpr,k,fun n => m (k n),hφ.comp hψ,fun n => hmeas (k n),fun n => hlaw (k n),?_⟩
  filter_upwards [hmesh,hsmall,hs,ae_all_iff.mpr hfinite] with w ⟨hj,hclock⟩ hh ⟨hy,hc,hend,_,_⟩ hf
  have hX : IsCadlag (X w.2) := isCadlag_comp_monotone hc (continuous_const.mul continuous_id)
    (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ a))
  have hsmall' : SmallAfterEntrance
      (fun n i => (layerAlgorithm.perimPointed (m (k n) w) i : ℝ) / p (k n)) := by
    intro δ hδ
    obtain ⟨ε,hε,h⟩ := hh δ hδ
    exact ⟨ε,hε,hψ.tendsto_atTop.eventually h⟩
  refine ⟨hf,hy,hX,hj,hclock,hsmall',hend,?_⟩
  intro b hb hreg hstart
  have hmono (n : ℕ) : Monotone (layerWatchHeight (m (k n) w).map
      (EdgePeelingAlgorithm.pickPointed (m (k n) w).map.toRootedMap (m (k n) w).pt)) := by
    let : Finite (m (k n) w).map.Dart := hf n
    exact layerWatchHeight_monotone (P63.finite_hasFiniteApproximants _) _ (fun _ _ => List.mem_of_find?_eq_some)
  have ⟨ha',hv,_⟩ := reciprocal_clock_factor hq hθ
  exact j1Tendsto_taggedStoppedMesh_of_calibratedHeight hθ (fun n => hpos (k n))
    (hpInf.comp (hφ.comp hψ).tendsto_atTop) ha' hv hy hmono hb hX hreg hstart hj hclock
    (fun _ => ⟨hsmall',hend⟩)

end GrowthFragmentationMartingales.T68W
