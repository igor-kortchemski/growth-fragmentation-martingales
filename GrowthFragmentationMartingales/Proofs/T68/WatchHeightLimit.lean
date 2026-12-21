/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedInverse
public import GrowthFragmentationMartingales.Proofs.T68.MarkedClockCoupling

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- Reciprocal-clock error expressed using the two integer sequences
observed by the watch. -/
@[expose] noncomputable def watchReciprocalError (q : ℕ → NNReal) (γ : ℝ)
    (ℓ : ℕ) (d t : ℝ) (P H : ℕ → ℕ) : ℝ :=
  (H ⌊(ℓ : ℝ)*d*t⌋₊ : ℝ) / d -
    (aq q γ / 2) * (∫ s in (0:ℝ)..t, 1 / ((P ⌊(ℓ : ℝ)*d*s⌋₊ : ℝ) / ℓ))

theorem watchReciprocalError_eq_mesh (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ) {d : ℝ}
    (hd : 0 < d) (P H : ℕ → ℕ) (t : ℝ≥0) :
    let a := Real.toNNReal ((ℓ : ℝ)*d)
    let h := H
    let u i := (P i : ℝ) / ℓ
    watchReciprocalError q γ ℓ d t P H =
      (meshPath a (fun j => (h j : ℝ≥0) / d.toNNReal) t : ℝ) -
        (aq q γ / 2) * (∫ s in (0:ℝ)..(t : ℝ), 1 / meshPath a u s.toNNReal) := by
  dsimp only [watchReciprocalError,meshPath]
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
  change _ = 1 / ((P
    ⌊((Real.toNNReal ((ℓ : ℝ)*d) * s.toNNReal : ℝ≥0) : ℝ)⌋₊ : ℝ) / ℓ)
  rw [NNReal.coe_mul,ha,Real.coe_toNNReal _ hs0]

/-- The measured compact-band clock estimates suffice on a coupled
watch. The entrance tail is needed only for finite height lifetimes. -/
theorem exists_subseq_watch_heightLimit_of_coupling
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (law : ℕ → Measure V) (m : ℕ → Ω → V) (hm : ∀ n, AEMeasurable (m n) μ)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = law (p n))
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (hdpos : ∀ n, 0 < d (p n))
    (P H : V → ℕ → ℕ)
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun ℓ => law ℓ {u |
        (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, f ≤ (P u i : ℝ) / ℓ ∧ (P u i : ℝ) / ℓ ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ ℓ (d ℓ) t (P u) (H u)|}) atTop (𝓝 0))
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) :
    let a n := Real.toNNReal ((p n : ℝ) * d (p n))
    let u n w i := (P (m n w) i : ℝ) / p n
    let Δ n := (d (p n)).toNNReal
    let Y n w := sampledPath (Δ n) (H (m n w)) (u n w)
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1-θ) 1 (y w) (ζ w) (speed*t)
    let B w := lampertiTotal (1-θ) (y w) (ζ w) / (speed : ℝ≥0∞)
    (∀ n, AEPath μ (Y n)) → AEPath μ Z →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      (∀ n, Monotone (H (m n w))) ∧ J1Tendsto (fun n => meshPath (a n) (u n w)) (X w) ∧
      (B w < ⊤ → SmallAfterEntrance (fun n => u n w)) ∧
      (B w < ⊤ → SmallBeforeAbsorption (τ w) (X w))) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoInLaw atTop (fun _ => μ) (fun n => Y (φ n)) μ Z := by
  dsimp only
  intro hY hZ hpath
  let a n := Real.toNNReal ((p n : ℝ) * d (p n))
  let u n w i := (P (m n w) i : ℝ) / p n
  let Δ n := (d (p n)).toNNReal
  let qtime := (cq c θ).toNNReal
  let speed := (2 * cq c θ / aq q γ).toNNReal
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
  obtain ⟨hqtime,hspeed,hfactor⟩ := reciprocal_clock_factor hq hθ
  have hlive := watch_live_band_of_scaling P m p d hp hdpos hqtime y ζ (by
    filter_upwards [hpath] with w ⟨hy,hx,_,hJ,_,_⟩
    exact ⟨hy,isCadlag_comp_monotone hx (continuous_const.mul continuous_id)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime)),hJ⟩)
  obtain ⟨φ,hφ,hclock⟩ := exists_subseq_watch_reciprocalApprox law m hm p hpInf hlaw d τ P
    (fun ℓ d t u => watchReciprocalError q γ ℓ d t (P u) (H u)) (fun hf hb hT hε => hErr hf hb hT hε) hlive
  have hd' := hd.comp (hpInf.comp hφ.tendsto_atTop)
  have hD : Tendsto (fun n => Δ (φ n)) atTop atTop := Real.tendsto_toNNReal_atTop.comp hd'
  have ha : Tendsto (fun n => a (φ n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    refine (hd'.eventually_ge_atTop (b : ℝ)).mono fun n hn => NNReal.coe_le_coe.mp ?_
    have hp' : (1 : ℝ) ≤ p (φ n) := by exact_mod_cast hp (φ n)
    dsimp only [a]
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (hdpos (φ n)).le)]
    exact hn.trans (le_mul_of_one_le_left (hdpos (φ n)).le hp')
  refine ⟨φ,hφ,?_⟩
  apply tendstoInLaw_cycleHeight_of_reciprocalClock_with_endpoint ha hD hqtime hspeed
    (fun n w => H (m (φ n) w)) (fun n => u (φ n)) y ζ (fun n => hY (φ n)) hZ
  · exact hpath.mono (fun w hw => hw.2.2.2.1.subseq hφ)
  · filter_upwards [hpath] with w ⟨hy,hx,hmono,_,hsmall,hend⟩
    refine ⟨hy,hx,fun n => ⟨hmono (φ n),?_⟩,fun h => ?_,hend⟩
    · exact K4Clocks.isCadlag_natFloorPath (a (φ n) : ℝ) (a (φ n)).2 (u (φ n) w)
    · intro δ hδ
      obtain ⟨ε,hε,he⟩ := hsmall h δ hδ
      exact ⟨ε,hε,hφ.tendsto_atTop.eventually he⟩
  · filter_upwards [hclock] with w hw T hT
    have H' := Metric.tendstoUniformlyOn_iff.mp (hw T hT)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [H' ε hε] with n hn t ht
    have HH := hn t ht
    rw [watchReciprocalError_eq_mesh q γ (p (φ n)) (hdpos (φ n)), ← hfactor] at HH
    exact HH

end GrowthFragmentationMartingales.T68
