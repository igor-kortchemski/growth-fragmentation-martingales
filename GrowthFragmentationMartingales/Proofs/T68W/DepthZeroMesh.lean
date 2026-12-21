/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68R.MapStop

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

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

/-- On the common peeling coupling, keep the full height mesh and the
absorption bounds on a single subsequence. -/
theorem exists_subseq_ordinary_fullMesh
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
    let a n := Real.toNNReal ((p n : ℝ)*d (p n))
    let u n w i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n
    (∀ n, AEMeasurable (fun w => meshPath (a n) (u n w) (R w)) μ) →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (X w) ∧
      SmallBeforeAbsorption (τ w) (X w) ∧ τ w < (R w : ℝ≥0∞) ∧
      ∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → X w t = 0) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ w ∂μ,
      (∀ n, Finite (m (k n) w).Dart) ∧ IsCadlag (y w) ∧ IsCadlag (X w) ∧
      J1Tendsto (fun n => meshPath (a (k n)) (u (k n) w)) (X w) ∧
      (∀ T ∈ beforeAbsorption (τ w), TendstoUniformlyOn
        (fun n => meshPath (a (k n)) (fun j =>
          (layerWatchHeight (m (k n) w) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) /
            (d (p (k n))).toNNReal))
        (calibratedHeight θ (y w) qtime speed) atTop (Iic T)) ∧
      SmallAfterEntrance (fun n => u (k n) w) ∧ SmallBeforeAbsorption (τ w) (X w) := by
  dsimp only
  intro heval hpath
  let qtime := Real.toNNReal (cq c θ)
  let speed := Real.toNNReal (2 * cq c θ / aq q γ)
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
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
  refine ⟨k,hk,?_⟩
  filter_upwards [hpath,ae_all_iff.mpr hfinite,hsmall,hclock] with w hw hf hs hc
  obtain ⟨hy,hcell,hJ,hEnd,_,_⟩ := hw
  have hX : IsCadlag (X w) := isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
    (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime))
  refine ⟨fun n => hf (k n),hy,hX,hJ.subseq hk,?_,hs,hEnd⟩
  intro T hT
  obtain ⟨ε,hε,hl,hln⟩ := eventually_live_lower_bound hy hqtime hT (hJ.subseq hk)
  refine tendstoUniformlyOn_accumulatedHeight hy hcell hqtime hspeed hT
    (fun n => meshPath (a (k n)) (u (k n) w))
    (fun n => K4Clocks.isCadlag_natFloorPath (a (k n) : ℝ) (a (k n)).2 (u (k n) w))
    (hJ.subseq hk) hε hl hln _ ?_
  have HH := Metric.tendstoUniformlyOn_iff.mp (hc T hT)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hψ.tendsto_atTop.eventually (HH ε hε)] with n hn t ht
  have he := ordinaryClockError_eq_mesh q γ (p (k n)) (hdpos (k n)) (m (k n) w) t
  have HH : dist 0 (ordinaryClockError q γ (p (k n)) (d (p (k n))) t (m (k n) w)) < ε := hn t ht
  dsimp only at he
  rw [he] at HH
  rw [hfactor]
  exact HH

end GrowthFragmentationMartingales.T68W
