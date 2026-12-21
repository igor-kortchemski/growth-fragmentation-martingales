/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchHeightLimit

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- Keep the tagged clock on the full peeling mesh, jointly with the
peeling path and any additional coordinates of the original coupling. -/
theorem exists_subseq_tagged_fullMesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (law : ℕ → Measure V) (m : ℕ → Ω → V) (hm : ∀ n, AEMeasurable (m n) μ)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = law (p n))
    (d : ℕ → ℝ) (hdpos : ∀ n, 0 < d (p n))
    (P H : V → ℕ → ℕ)
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun ℓ => law ℓ {u |
        (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, f ≤ (P u i : ℝ) / ℓ ∧ (P u i : ℝ) / ℓ ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ ℓ (d ℓ) t (P u) (H u)|}) atTop (𝓝 0))
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) :
    let a n := Real.toNNReal ((p n : ℝ) * d (p n))
    let u n w i := (P (m n w) i : ℝ) / p n

    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (X w)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ,
      J1Tendsto (fun n => meshPath (a (φ n)) (u (φ n) w)) (X w) ∧
      ∀ T ∈ beforeAbsorption (τ w), TendstoUniformlyOn
        (fun n => meshPath (a (φ n)) (fun j =>
          (H (m (φ n) w) j : ℝ≥0) / (d (p (φ n))).toNNReal))
        (calibratedHeight θ (y w) qtime speed) atTop (Iic T) := by
  dsimp only
  intro hpath
  let a n := Real.toNNReal ((p n : ℝ) * d (p n))
  let u n w i := (P (m n w) i : ℝ) / p n
  let qtime := (cq c θ).toNNReal
  let speed := (2 * cq c θ / aq q γ).toNNReal
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
  obtain ⟨hqtime,hspeed,hfactor⟩ := reciprocal_clock_factor hq hθ
  have hlive := watch_live_band_of_scaling P m p d hp hdpos hqtime y ζ (by
    filter_upwards [hpath] with w ⟨hy,hx,hJ⟩
    exact ⟨hy,isCadlag_comp_monotone hx (continuous_const.mul continuous_id)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime)),hJ⟩)
  obtain ⟨φ,hφ,hclock⟩ := exists_subseq_watch_reciprocalApprox law m hm p hpInf hlaw d τ P
    (fun ℓ d t u => watchReciprocalError q γ ℓ d t (P u) (H u)) (fun hf hb hT hε => hErr hf hb hT hε) hlive
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hpath,hclock] with w ⟨hy,hcell,hJ⟩ hc
  have hsub := hJ.subseq hφ
  refine ⟨hsub,fun T hT => ?_⟩
  obtain ⟨ε,hε,hl,hln⟩ := eventually_live_lower_bound hy hqtime hT hsub
  refine tendstoUniformlyOn_accumulatedHeight hy hcell hqtime hspeed hT
    (fun n => meshPath (a (φ n)) (u (φ n) w))
    (fun n => K4Clocks.isCadlag_natFloorPath (a (φ n) : ℝ) (a (φ n)).2 (u (φ n) w))
    hsub hε hl hln _ ?_
  have HH := Metric.tendstoUniformlyOn_iff.mp (hc T hT)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [HH ε hε] with n hn t ht
  have he := watchReciprocalError_eq_mesh q γ (p (φ n)) (hdpos (φ n))
    (P (m (φ n) w)) (H (m (φ n) w)) t
  have HH := hn t ht
  dsimp only at he
  rw [he] at HH
  rw [hfactor]
  exact HH

end GrowthFragmentationMartingales.T68W
