/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroCoupling
public import GrowthFragmentationMartingales.Proofs.T68R.CellBinaryLimit

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- The stopped continuous root coordinate commutes with the deterministic
height multiplier, using the same cutoff on both sides. -/
theorem cellBinaryReadout_root_scaled_eq {α x b : ℝ} {y : Ulam → Path}
    {ζ : Ulam → ℝ≥0∞} {speed : ℝ≥0} (hspeed : 0 < speed)
    (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hg : IsCadlag (cell α x y ζ []))
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j])
    (hfin : ∀ t, (retainedBirths α x b y ζ t).Finite) :
    let g := fun t => cell α x y ζ [] (speed*t)
    (fun t => cellBinaryReadout α x b y ζ (speed*t) []) =
      fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0 := by
  intro g
  let clock (t : ℝ≥0) := t / speed
  have hm : StrictMonoOn clock (beforeAbsorption ⊤) :=
    fun s _ t _ h => (div_lt_div_iff_of_pos_right hspeed).mpr h
  have hcont : ContinuousOn clock (beforeAbsorption ⊤) :=
    (continuous_id.div_const _).continuousOn
  have hzero : clock 0 = 0 := zero_div _
  have he (f : Path) : inverseClockPath ⊤ clock f = fun t => f (speed*t) := by
    funext t
    have H := inverseClockPath_apply (x := f) hm (t := speed*t) (by simp [beforeAbsorption])
    have ht : clock (speed*t) = t := by
      dsimp [clock]
      rw [mul_comm, mul_div_cancel_right₀ _ hspeed.ne']
    simpa only [ht] using H
  have hge : inverseClockPath ⊤ clock (cell α x y ζ []) = g := he _
  have hgc : IsCadlag g := isCadlag_comp_monotone hg (continuous_const.mul continuous_id)
    (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ speed))
  have H := inverseClockPath_watchRetainedStop hm hcont hzero hg (hge.symm ▸ hgc) hb
  rw [hge,he] at H
  funext t
  exact (cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hg hy hy0 hζ
    (hfin (speed*t))).trans (congrFun H t)

/-- The depth-zero ordinary map path converges on a common coupling to
the continuous binary root coordinate of the given cell system. -/
theorem exists_subseq_ordinary_cellBinary_root_of_proposition6_6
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
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (y w) (ζ w) 0)
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞)
    (hroot : ∀ w, Y w [] = y w ∧ L w [] = ζ w)
    (hcell : ∀ᵐ w ∂μ, ∃ P : ℝ, 0 ≤ P ∧
      jumpPowerSum (cell (1-θ) 1 (Y w) (L w) []) P ⊤ ≠ ⊤ ∧
      IsCadlag (cell (1-θ) 1 (Y w) (L w) []) ∧
      (∀ j : ℕ, IsCadlag (Y w [j])) ∧ (∀ j : ℕ, Y w [j] 0 = 0) ∧
      (∀ j : ℕ, 0 < L w [j]) ∧ (∀ t, (retainedBirths (1-θ) 1 b (Y w) (L w) t).Finite)) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → unitInterval × Ω → BMap), StrictMono k ∧
        (∀ n, Measurable (m n)) ∧ (∀ n, P.map (m n) = boltzmannLaw q (p (k n))) ∧
        ∀ᵐ w ∂P,
          let a := (cq c θ).toNNReal
          let v := (2*cq c θ / aq q γ).toNNReal
          let u n i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ-1)
          let A n := Real.toNNReal ((p (k n) : ℝ)*d n)
          (∀ n, Finite (m n w).Dart) ∧
          J1Tendsto (fun n => meshPath (A n) (u n))
            (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (a*t)) ∧
          (∀ T ∈ beforeAbsorption (lampertiTotal (-θ) (y w.2) (ζ w.2) / a),
            TendstoUniformlyOn (fun n => meshPath (A n) (fun i =>
              (layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest i : ℝ≥0) / (d n).toNNReal))
              (calibratedHeight θ (y w.2) a v) atTop (Iic T)) ∧
          J1Tendsto
            (fun n t => retainedLabelPathAt θ (perimeterCutoff b (p (k n))) (p (k n)) (m n w) t [])
            (fun t => scaledCellBinaryReadoutAt q c γ θ Y L b w.2 t []) := by
  obtain ⟨P,hP,hpr,k,m,hk,hmeas,hlaw,hJ⟩ :=
    exists_subseq_ordinary_depthZero_of_proposition6_6 h66 hq hθ hL hp hm hy hyp hym
      p hpos hpInf hb hreg hstart
  have ⟨_,hspeed,_⟩ := reciprocal_clock_factor hq hθ
  refine ⟨P,hP,hpr,k,m,hk,hmeas,hlaw,?_⟩
  filter_upwards [hJ,hpr.quasiMeasurePreserving.ae hcell] with w ⟨hf,hfull,hclock,hj⟩
    ⟨P,hP,hpow,hcad,hy,hzero,hζ,hfin⟩
  refine ⟨hf,hfull,hclock,?_⟩
  have H := cellBinaryReadout_root_scaled_eq hspeed hb hP hpow hcad hy hzero hζ hfin
  have he : (fun t => scaledCellBinaryReadoutAt q c γ θ Y L b w.2 t []) =
      fun t => cellBinaryReadout (1-θ) 1 b (Y w.2) (L w.2)
        ((2*cq c θ / aq q γ).toNNReal*t) [] := by
    funext t
    have ht : Real.toNNReal ((2*cq c θ / aq q γ)*(t : ℝ)) =
        (2*cq c θ / aq q γ).toNNReal*t := by
      simpa [mul_comm] using
        (Real.toNNReal_mul (p := (t : ℝ)) (q := 2*cq c θ / aq q γ) (NNReal.coe_nonneg t))
    rw [scaledCellBinaryReadoutAt,ht]
  rw [he,H]
  simp only [cell,(hroot w.2).1,(hroot w.2).2]
  exact hj

end GrowthFragmentationMartingales.T68W
