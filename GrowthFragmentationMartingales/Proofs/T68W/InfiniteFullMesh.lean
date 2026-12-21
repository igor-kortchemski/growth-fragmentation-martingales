/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteMapCarrier

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66 P63

/-- The infinite coupling keeps the full map with its exact law,
together with the tagged peeling path and calibrated height clock. -/
theorem exists_subseq_infinite_fullMesh_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cp y ζ μ)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (p : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → unitInterval × Ω → BMap), StrictMono k ∧
        (∀ n, MeasurePreserving (m n) P (U (p (k n)))) ∧
        ∀ᵐ w ∂P,
          let a := (cq c θ).toNNReal
          let v := (2*cq c θ / aq q γ).toNNReal
          let τ := lampertiTotal (-θ) (y w.2) (ζ w.2) / (a : ℝ≥0∞)
          let X t := cellProcess (-θ) 1 (y w.2) (ζ w.2) (a*t)
          let u n i := (layerAlgorithm.perimInf (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ-1)
          let A n := Real.toNNReal ((p (k n) : ℝ)*d n)
          (∀ n, HasFiniteApproximants (m n w)) ∧ IsCadlag (y w.2) ∧ IsCadlag X ∧
          J1Tendsto (fun n => meshPath (A n) (u n)) X ∧
          (∀ T ∈ beforeAbsorption τ,
            TendstoUniformlyOn (fun n => meshPath (A n) (fun i =>
              (layerWatchHeight (m n w) (EdgePeelingAlgorithm.pickInfinite (m n w).toRootedMap) i : ℝ≥0) / (d n).toNNReal))
              (calibratedHeight θ (y w.2) a v) atTop (Iic T)) ∧
          lampertiTotal (1-θ) (y w.2) (ζ w.2) = ⊤ ∧
          (∀ b > 0, RegularWatchCutoff b X → b < X 0 →
            let Z t := cellProcess (1-θ) 1 (y w.2) (ζ w.2) (v*t)
            J1Tendsto (fun n => taggedStoppedLayerPath θ b (p (k n))
              (layerWatchHeight (m n w) (EdgePeelingAlgorithm.pickInfinite (m n w).toRootedMap))
              (layerAlgorithm.perimInf (m n w)))
              (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b Z then Z t else 0)) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  have hθ0 : 0 < θ := by linarith
  have hp0 : 0 < θ-1 := by linarith
  have hpeel := ae_upper_driver_lifetime_top hq hL hp hm hy hθ0
  have hheight := ae_upper_driver_lifetime_top hq hL hp hm hy hp0
  let a := (cq c θ).toNNReal
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  let A (l : ℕ) := Real.toNNReal ((l:ℝ)*d l)
  have he : TendstoInLaw atTop U
      (fun l (m : BMap) => meshPath (A l) (fun i => (layerAlgorithm.perimInf m i:ℝ)/l)) μ X := by
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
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
  let (n : ℕ) : IsProbabilityMeasure ((U ∘ p) n) := (hU _ (hpos n)).1
  obtain ⟨P,hP,hpr,m,hm,hJ⟩ := exists_bmap_input_coupling (U ∘ p) (he.comp_tendsto hpInf)
  let : IsProbabilityMeasure P := hP
  have hprofiles : ∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      lampertiTotal (1-θ) (y w) (ζ w) = ⊤ := by
    filter_upwards [hpeel,hheight] with w ⟨hz,hfin⟩ ⟨_,hfin'⟩
    have hc : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inr hfin)
    refine ⟨hy.cadlag w,?_,?_⟩
    · simpa only [P66.lamperti_eq_cellProcess_top,← hz] using hc
    · rw [hz,N5.lampertiTotal_top,show -(1-θ) = θ-1 by ring]
      exact hfin'
  have hs := hpr.quasiMeasurePreserving.ae hprofiles
  obtain ⟨k,hk,hmesh⟩ := exists_subseq_tagged_fullMesh hq hθ U m
    (fun n => (hm n).measurable.aemeasurable) p hpos hpInf (fun n => (hm n).map_eq)
    d (fun n => hdpos _ (hpos n)) (fun u i => layerAlgorithm.perimInf u i)
    (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap))
    (fun hf hb hT hε => tendsto_infinite_reciprocalClock_on_band hq hθ U hU hf hb hT d hd hε)
    (y ∘ Prod.snd) (ζ ∘ Prod.snd) (by
      filter_upwards [hs,hJ] with w ⟨hy,hc,_⟩ hj
      exact ⟨hy,hc,hj⟩)
  have hgood (n : ℕ) : ∀ᵐ w ∂P, HasFiniteApproximants (m (k n) w) :=
    (hm (k n)).quasiMeasurePreserving.ae (P63.ae_hasFiniteApproximants (hU _ (hpos (k n))))
  refine ⟨P,hP,hpr,k,fun n => m (k n),hk,fun n => hm (k n),?_⟩
  filter_upwards [hs,hmesh,ae_all_iff.mpr hgood] with w ⟨hy,hc,htop⟩ ⟨hj,hclock⟩ hgood
  have hX : IsCadlag (X w.2) := isCadlag_comp_monotone hc (continuous_const.mul continuous_id)
    (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ a))
  refine ⟨hgood,hy,hX,hj,hclock,htop,?_⟩
  intro b hb hreg hstart
  have hmono (n : ℕ) : Monotone (layerWatchHeight (m (k n) w)
      (EdgePeelingAlgorithm.pickInfinite (m (k n) w).toRootedMap)) :=
    layerWatchHeight_monotone (hgood n) _ (fun _ _ => List.mem_of_find?_eq_some)
  have ⟨ha',hv,_⟩ := reciprocal_clock_factor hq hθ
  exact j1Tendsto_taggedStoppedMesh_of_calibratedHeight hθ (fun n => hpos (k n))
    (hpInf.comp hk.tendsto_atTop) ha' hv hy hmono hb hX hreg hstart hj hclock (by
      rw [htop,ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
      intro h
      exact (lt_irrefl _ h).elim)

end GrowthFragmentationMartingales.T68W
