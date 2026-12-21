/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalJumpSeparation
public import GrowthFragmentationMartingales.Proofs.T68W.PointedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68.TiltedCycleHeight

public section

open Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.PeelingD2 K4InverseSampling
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace GrowthFragmentationMartingales.T68W
open T68

/-- Adjoin a realization of a second parent law to an existing coupling
along a shared measurable observation. -/
theorem exists_parent_coupling_of_map_eq
    {W E V : Type*} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace V]
    [StandardBorelSpace E] [Nonempty E]
    {μ : Measure W} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : W → V} {Y : E → V} (hX : Measurable X) (hY : Measurable Y)
    (hD : MeasurableSet {z : V × E | z.1 = Y z.2}) (hlaw : μ.map X = ν.map Y) :
    ∃ P : Measure (W × E), IsProbabilityMeasure P ∧ MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving Prod.snd P ν ∧ ∀ᵐ z ∂P, X z.1 = Y z.2 := by
  let K := condDistrib (id : E → E) Y ν
  let P := μ ⊗ₘ K.comap X hX
  let J (z : W × E) := (X z.1, z.2)
  have hJ : Measurable J := (hX.comp measurable_fst).prodMk measurable_snd
  have hYpair : Measurable (fun v => (Y v, v)) := hY.prodMk measurable_id
  have hdis : (ν.map Y) ⊗ₘ K = ν.map (fun v => (Y v, v)) :=
    compProd_map_condDistrib hY.aemeasurable measurable_id.aemeasurable
  have hpush : P.map J = ν.map (fun v => (Y v, v)) := by
    rw [← hdis, ← hlaw]
    ext s hs
    rw [Measure.map_apply hJ hs, Measure.compProd_apply (hJ hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hs) hX]
    rfl
  have hfst : MeasurePreserving Prod.fst P μ :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hsnd : MeasurePreserving Prod.snd P ν := by
    refine ⟨measurable_snd, ?_⟩
    change P.map (Prod.snd ∘ J) = _
    rw [← Measure.map_map measurable_snd hJ, hpush,
      Measure.map_map measurable_snd hYpair]
    exact Measure.map_id
  have hfull : IsProbabilityMeasure P := ⟨Measure.compProd_apply_univ.trans (measure_univ (μ := μ))⟩
  refine ⟨P, hfull, hfst, hsnd, ?_⟩
  rw [ae_iff]
  let S : Set (V × E) := {z | z.1 = Y z.2}
  change P (J ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply hJ hD.compl, hpush, Measure.map_apply hYpair hD.compl]
  have h : (fun v => (Y v, v)) ⁻¹' Sᶜ = ∅ := by
    ext v
    simp [S]
  rw [h, measure_empty]

/-- Equality in law of rational traces suffices to add the continuous
tagged observation to a map coupling, with equality at all times. -/
theorem exists_parent_coupling_of_trace_eq
    {W E : Type*} [MeasurableSpace W] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ : Measure W} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : W → Path} {Y : E → Path}
    (hX : ∀ t, Measurable (fun w => X w t)) (hY : ∀ t, Measurable (fun z => Y z t))
    (hrX : ∀ᵐ w ∂μ, ∀ t, ContinuousWithinAt (X w) (Set.Ioi t) t)
    (hrY : ∀ᵐ z ∂ν, ∀ t, ContinuousWithinAt (Y z) (Set.Ioi t) t)
    (hlaw : μ.map (fun w (r : ℚ) => X w (Real.toNNReal r)) =
      ν.map (fun z (r : ℚ) => Y z (Real.toNNReal r))) :
    ∃ P : Measure (W × E), IsProbabilityMeasure P ∧ MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving Prod.snd P ν ∧ ∀ᵐ z ∂P, X z.1 = Y z.2 := by
  let Xr (w : W) (r : ℚ) := X w (Real.toNNReal r)
  let Yr (z : E) (r : ℚ) := Y z (Real.toNNReal r)
  have hXr : Measurable Xr := Measurable.of_eval fun r => hX (Real.toNNReal r)
  have hYr : Measurable Yr := Measurable.of_eval fun r => hY (Real.toNNReal r)
  have hD : MeasurableSet {z : (ℚ → ℝ) × E | z.1 = Yr z.2} := by
    rw [show {z : (ℚ → ℝ) × E | z.1 = Yr z.2} =
      ⋂ r : ℚ, {z | z.1 r = Yr z.2 r} from by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]]
    exact MeasurableSet.iInter fun r => measurableSet_eq_fun
      ((measurable_pi_apply r).comp measurable_fst) ((hY _).comp measurable_snd)
  obtain ⟨P, hP, hfst, hsnd, he⟩ := exists_parent_coupling_of_map_eq hXr hYr hD hlaw
  refine ⟨P, hP, hfst, hsnd, ?_⟩
  filter_upwards [he, hfst.quasiMeasurePreserving.ae hrX, hsnd.quasiMeasurePreserving.ae hrY]
    with z hz hx hy
  exact T68R.eq_of_eval_rat_eq_of_rightContinuous hx hy (congrFun hz)

/-- The area-tilted tagged mass and the lower-shift driver have the same
height-time path law. A shared discrete approximating law identifies
their rational trace distributions. -/
theorem map_taggedPath_trace_eq_lower_driver_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {A : Type} [MeasurableSpace A] {ν : Measure A}
    {Y : A → Ulam → Path} {L : A → Ulam → ℝ≥0∞} (hY : IsCellDriving cL Y L ν)
    {Ar : A → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂ν, IsAreaMeasure (1-θ) 1 (Y w) (L w) (θ+1/2) (Ar w))
    {P : Measure (A × (ℕ → ℕ))} [IsProbabilityMeasure P]
    (hP : IsAreaTiltedLaw 1 ν (θ+1/2) Ar P) :
    let speed := (2 * cq c θ / aq q γ).toNNReal
    P.map (fun p (r : ℚ) => (taggedPath (1-θ) 1 (Y p.1) (L p.1) p.2
        (speed * Real.toNNReal r)).1) =
      μ.map (fun w (r : ℚ) => cellProcess (1-θ) 1 (y w) (ζ w) (speed * Real.toNNReal r)) := by
  intro speed
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let s (n : ℕ) := n + 1
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (s n)) :=
    N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
      (P63.partWpt_ne_top hq (Nat.succ_pos n)).lt_top
  let Z (w : Ω) t := cellProcess (1-θ) 1 (y w) (ζ w) (speed * t)
  let X (p : A × (ℕ → ℕ)) t := (taggedPath (1-θ) 1 (Y p.1) (L p.1) p.2 (speed * t)).1
  have hs : Filter.Tendsto s Filter.atTop Filter.atTop := tendsto_add_atTop_nat 1
  have ha := T68.tendstoInLaw_pointed_layerPath_of_proposition6_6_driver h66 hq hθ hL hp hm hy
  have ht := T68.tendstoInLaw_pointed_taggedPath_of_proposition6_6 h66 hq hθ hL hY hAr hP
  have hv : 0 ≤ 2 * cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  simp only [Real.toNNReal_mul hv, Real.toNNReal_coe] at ht
  have ha' := (ha.comp_tendsto hs).tendsto_jointLaw
  have ht' := (ht.comp_tendsto hs).tendsto_jointLaw
  have he : jointLaw P X (fun _ => ()) = jointLaw μ Z (fun _ => ()) := tendsto_nhds_unique ht' ha'
  let trace (z : CadlagPath ℝ × Unit) (r : ℚ) := z.1 (Real.toNNReal r)
  have htrace : Measurable trace := Measurable.of_eval fun r =>
    (CadlagPath.measurable_eval (Real.toNNReal r)).comp measurable_fst
  have hmap {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
      {F : W → Path} (hF : AEPath μ F) :
      μ.map (fun w (r : ℚ) => F w (Real.toNNReal r)) =
        ((jointLaw μ F (fun _ => ()) : Measure _)).map trace := by
    rw [toMeasure_jointLaw, AEMeasurable.map_map_of_aemeasurable htrace.aemeasurable
      (hF.aemeasurable_pairPath aemeasurable_const)]
    apply Measure.map_congr
    filter_upwards [hF.ofFun_ae_eq] with w hw
    exact funext fun r => (congrFun hw (Real.toNNReal r)).symm
  change P.map (fun w (r : ℚ) => X w (Real.toNNReal r)) =
    μ.map (fun w (r : ℚ) => Z w (Real.toNNReal r))
  have hXt : AEPath P X := ht.aePath_limit
  have hZt : AEPath μ Z := ha.aePath_limit
  exact (hmap hXt).trans ((congrArg (fun Q : ProbabilityMeasure (CadlagPath ℝ × Unit) =>
    (Q : Measure _).map trace) he).trans (hmap hZt).symm)

/-- The actual pointed peeling mesh and the area-tilted cell tree can
be read on one probability space. Their limiting tagged height paths
agree pointwise, and both original marginals are preserved. -/
theorem exists_subseq_pointed_fullMesh_with_areaTilt_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {A : Type} [MeasurableSpace A] {ν : Measure A}
    {Y : A → Ulam → Path} {L : A → Ulam → ℝ≥0∞} (hY : IsCellDriving cL Y L ν)
    {Ar : A → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂ν, IsAreaMeasure (1-θ) 1 (Y w) (L w) (θ+1/2) (Ar w))
    {P : Measure (A × (ℕ → ℕ))} [IsProbabilityMeasure P]
    (hP : IsAreaTiltedLaw 1 ν (θ+1/2) Ar P)
    (p : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop) :
    let W := (A × (ℕ → ℕ)) × (unitInterval × Ω)
    let driver (w : W) := w.2.2
    let a := (cq c θ).toNNReal
    let v := (2 * cq c θ / aq q γ).toNNReal
    ∃ (R : Measure W), IsProbabilityMeasure R ∧ MeasurePreserving Prod.fst R P ∧
      MeasurePreserving driver R μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → W → PMap), StrictMono k ∧
        (∀ n, Measurable (m n)) ∧ (∀ n, R.map (m n) = pointedBoltzmannLaw q (p (k n))) ∧
        ∀ᵐ w ∂R,
          let τ := lampertiTotal (-θ) (y (driver w)) (ζ (driver w)) / (a : ℝ≥0∞)
          let X t := cellProcess (-θ) 1 (y (driver w)) (ζ (driver w)) (a*t)
          let u n i := (layerAlgorithm.perimPointed (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ-1)
          let A n := Real.toNNReal ((p (k n) : ℝ)*d n)
          let Z t := cellProcess (1-θ) 1 (y (driver w)) (ζ (driver w)) (v*t)
          (∀ n, Finite (m n w).map.Dart) ∧ IsCadlag (y (driver w)) ∧ IsCadlag X ∧
          J1Tendsto (fun n => meshPath (A n) (u n)) X ∧
          (∀ T ∈ beforeAbsorption τ,
            TendstoUniformlyOn (fun n => meshPath (A n) (fun i =>
              (layerWatchHeight (m n w).map
                (EdgePeelingAlgorithm.pickPointed (m n w).map.toRootedMap (m n w).pt) i : ℝ≥0) /
                  (d n).toNNReal)) (calibratedHeight θ (y (driver w)) a v) atTop (Set.Iic T)) ∧
          SmallAfterEntrance u ∧ SmallBeforeAbsorption τ X ∧
          (∀ t, (taggedPath (1-θ) 1 (Y w.1.1) (L w.1.1) w.1.2 (v*t)).1 = Z t) := by
  intro W driver a v
  obtain ⟨Q,hQ,hdriver,k,m,hk,hmaps,hlaws,hmesh⟩ :=
    exists_subseq_pointed_fullMesh_of_proposition6_6 h66 hq hθ hL hp hm hy hyp
      (hY.isDriver []) p hpos hpInf
  let : IsProbabilityMeasure Q := hQ
  let X (z : A × (ℕ → ℕ)) t := (taggedPath (1-θ) 1 (Y z.1) (L z.1) z.2 (v*t)).1
  let Z (w : Ω) t := cellProcess (1-θ) 1 (y w) (ζ w) (v*t)
  let Z' (w : unitInterval × Ω) := Z w.2
  have hX (t : ℝ≥0) : Measurable (fun z => X z t) :=
    measurable_fst.comp ((measurable_pi_apply (v*t)).comp (N21.measurable_taggedPath hY))
  have hZ (t : ℝ≥0) : Measurable (fun w => Z w t) :=
    N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
      hy.measurable_lifetime measurable_const _
  have hZ' (t : ℝ≥0) : Measurable (fun w => Z' w t) := (hZ t).comp measurable_snd
  have hht := T68.tendstoInLaw_pointed_taggedPath_of_proposition6_6 h66 hq hθ hL hY hAr hP
  have hhZ := T68.tendstoInLaw_pointed_layerPath_of_proposition6_6_driver h66 hq hθ hL hp hm hy
  have hv : 0 ≤ 2 * cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  simp only [Real.toNNReal_mul hv, Real.toNNReal_coe] at hht
  have hrX : ∀ᵐ z ∂P, ∀ t, ContinuousWithinAt (X z) (Set.Ioi t) t :=
    hht.aePath_limit.2.mono fun _ hz => hz.isRightContinuous
  have hrZ' : ∀ᵐ z ∂Q, ∀ t, ContinuousWithinAt (Z' z) (Set.Ioi t) t :=
    hdriver.quasiMeasurePreserving.ae (hhZ.aePath_limit.2.mono fun _ hz => hz.isRightContinuous)
  have he := map_taggedPath_trace_eq_lower_driver_of_proposition6_6 h66 hq hθ hL hp hm hy hY hAr hP
  have hlaw : P.map (fun w (r : ℚ) => X w (Real.toNNReal r)) =
      Q.map (fun w (r : ℚ) => Z' w (Real.toNNReal r)) := by
    let Zr (w : Ω) (r : ℚ) := Z w (Real.toNNReal r)
    have hZr : Measurable Zr := Measurable.of_eval fun r => hZ (Real.toNNReal r)
    change _ = Q.map (Zr ∘ Prod.snd)
    rw [← Measure.map_map hZr hdriver.measurable, hdriver.map_eq]
    exact he
  obtain ⟨R,hR,hRP,hRQ,hmatch⟩ := exists_parent_coupling_of_trace_eq hX hZ' hrX hrZ' hlaw
  refine ⟨R,hR,hRP,hdriver.comp hRQ,k,fun n => m n ∘ Prod.snd,hk,
    fun n => (hmaps n).comp measurable_snd,fun n => ?_,?_⟩
  · rw [← Measure.map_map (hmaps n) hRQ.measurable,hRQ.map_eq,hlaws n]
  · filter_upwards [hRQ.quasiMeasurePreserving.ae hmesh,hmatch] with w hw he
    exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,
      hw.2.2.2.2.2.1,hw.2.2.2.2.2.2.1,congrFun he⟩

end GrowthFragmentationMartingales.T68W
