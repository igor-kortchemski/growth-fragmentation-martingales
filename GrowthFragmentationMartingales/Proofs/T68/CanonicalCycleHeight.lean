/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryCycleHeight
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving

public section

open Function Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

open N6 (KilledDriver)

@[expose] def canonicalPath (p : KilledDriver) : Path := (DLoc.shift 0 p.1).1

theorem measurable_canonicalPath_eval (t : ℝ≥0) :
    Measurable (fun p : KilledDriver => canonicalPath p t) := by
  change Measurable (fun p : KilledDriver => p.1.1 (0 + t) - p.1.1 0)
  exact ((DLoc.measurable_eval _).comp measurable_fst).sub
    ((DLoc.measurable_eval _).comp measurable_fst)

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

@[expose] def canonicalSample (hξ : IsDriver c ξ ζ μ) (ω : Ω) : KilledDriver :=
  (N4.driverPath hξ ω, ζ ω)

theorem measurable_canonicalSample (hξ : IsDriver c ξ ζ μ) :
    Measurable (canonicalSample hξ) :=
  (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime

theorem canonicalPath_sample (hξ : IsDriver c ξ ζ μ) (ω : Ω) :
    canonicalPath (canonicalSample hξ ω) = ξ ω := by
  funext t
  change ξ ω (0 + t) - ξ ω 0 = ξ ω t
  rw [zero_add, hξ.zero, sub_zero]

theorem canonical_driver (hξ : IsDriver c ξ ζ μ) :
    IsDriver c canonicalPath Prod.snd (μ.map (canonicalSample hξ)) := by
  let F := canonicalSample hξ
  have hF : Measurable F := measurable_canonicalSample hξ
  let := hξ.isProbabilityMeasure
  have hpath (ω : Ω) : canonicalPath (F ω) = ξ ω := canonicalPath_sample hξ ω
  refine ⟨inferInstance, measurable_canonicalPath_eval, measurable_snd,
    fun p => (DLoc.shift 0 p.1).2, fun p => by simp [canonicalPath, DLoc.shift], ?_, ?_, ?_, ?_⟩
  · intro n u hu
    let Z (i : Fin n) (p : KilledDriver) := canonicalPath p (u i.succ) - canonicalPath p (u i.castSucc)
    have hZ (i : Fin n) : Measurable (Z i) :=
      (measurable_canonicalPath_eval _).sub (measurable_canonicalPath_eval _)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)).2
    change (μ.map F).map (fun p i => Z i p) = Measure.pi (fun i => (μ.map F).map (Z i))
    rw [Measure.map_map (measurable_pi_iff.mpr hZ) hF]
    simp_rw [Measure.map_map (hZ _) hF]
    have he (i : Fin n) : Z i ∘ F = fun ω => ξ ω (u i.succ) - ξ ω (u i.castSucc) := by
      funext ω
      dsimp only [Z, Function.comp_apply]
      rw [hpath]
    have he' : (fun p i => Z i p) ∘ F = fun ω i => ξ ω (u i.succ) - ξ ω (u i.castSucc) := by
      funext ω i
      exact congrFun (he i) ω
    rw [he']
    simp_rw [he]
    exact (hξ.indep n u hu).map_fun_eq_pi_map
      (fun i => ((hξ.measurable _).sub (hξ.measurable _)).aemeasurable)
  · intro s t hst q hq hfin
    have hm : Measurable (fun p : KilledDriver => canonicalPath p t - canonicalPath p s) :=
      (measurable_canonicalPath_eval _).sub (measurable_canonicalPath_eval _)
    change mgf _ (μ.map F) q = _
    rw [mgf_map hF.aemeasurable ((hm.const_mul q).exp.aestronglyMeasurable)]
    change (∫ ω, Real.exp (q * (canonicalPath (F ω) t - canonicalPath (F ω) s)) ∂μ) = _
    simp_rw [hpath]
    exact hξ.laplace s t hst q hq hfin
  · have hm : Measurable canonicalPath := measurable_pi_iff.mpr measurable_canonicalPath_eval
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable hm.aemeasurable).2
    change (μ.map F).map (fun p : KilledDriver => (p.2, canonicalPath p)) =
      ((μ.map F).map Prod.snd).prod ((μ.map F).map canonicalPath)
    rw [Measure.map_map (measurable_snd.prodMk hm) hF,
      Measure.map_map measurable_snd hF, Measure.map_map hm hF]
    have he : canonicalPath ∘ F = ξ := funext hpath
    have he' : (fun p : KilledDriver => (p.2, canonicalPath p)) ∘ F = fun ω => (ζ ω, ξ ω) := by
      funext ω
      exact congrArg (Prod.mk (ζ ω)) (hpath ω)
    change μ.map _ = (μ.map ζ).prod (μ.map (canonicalPath ∘ F))
    rw [he', he]
    exact hξ.indepFun_lifetime.map_prod_eq_prod_map_map hξ.measurable_lifetime.aemeasurable
      (measurable_pi_iff.mpr hξ.measurable).aemeasurable
  · intro t
    rw [Measure.map_apply hF (measurableSet_lt measurable_const measurable_snd)]
    exact hξ.lifetime_gt t

/-- The locally largest clause of `eq:cycleheight` for a driver on an
arbitrary measurable space. The coupling uses only the càdlàg driver
and its lifetime. -/
theorem tendstoInLaw_ordinary_layerPath_of_proposition6_6_driver
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (hξ : IsDriver cL ξ ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    TendstoInLaw atTop (boltzmannLaw q)
      (fun l => ordinaryLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t)) := by
  let F := canonicalSample hξ
  have hF : Measurable F := measurable_canonicalSample hξ
  let ν := μ.map F
  have hd := canonical_driver hξ
  let : IsProbabilityMeasure ν := hd.isProbabilityMeasure
  let : Nonempty KilledDriver := nonempty_of_isProbabilityMeasure ν
  let Z (v : KilledDriver) t :=
    cellProcess (1-θ) 1 (canonicalPath v) v.2 ((2*cq c θ / aq q γ).toNNReal * t)
  have he (w : Ω) (t : ℝ≥0) : Z (F w) t =
      cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t) := by
    dsimp only [Z]
    rw [canonicalPath_sample hξ]
    rfl
  change TendstoInLaw atTop (boltzmannLaw q) _ μ (fun w t =>
    cellProcess (1-θ) 1 (ξ w) (ζ w) ((2*cq c θ / aq q γ).toNNReal * t))
  simp_rw [← he]
  have H := tendstoInLaw_ordinary_layerPath_of_proposition6_6 h66 hq hθ hL hp hm hd hyp hym
  have hZ : AEPath ν Z := H.aePath_limit
  refine ⟨H.1, ⟨fun t => (hZ.1 t).comp_aemeasurable hF.aemeasurable, aemeasurable_const⟩,
    H.2.2.1, ae_of_ae_map hF.aemeasurable hZ.2, ?_⟩
  intro Φ hΦ hb hc
  have hmΦ : AEMeasurable (fun z : KilledDriver => Φ (Z z, ())) ν :=
    hΦ.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have heq : (∫ z, Φ (Z z, ()) ∂ν) = ∫ w, Φ (Z (F w), ()) ∂μ :=
    integral_map hF.aemeasurable hmΦ.aestronglyMeasurable
  exact heq ▸ H.2.2.2.2 Φ hΦ hb hc

/-- The ordinary locally largest limit in the coordinates and time
calibration of Theorem 6.8. The auxiliary shifted drivers are constructed
from the characteristics. -/
theorem tendstoInLaw_ordinary_rootCellAt_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞} (hX : IsCellDriving cL X L μ) :
    TendstoInLaw atTop (boltzmannLaw q)
      (fun l => ordinaryLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      μ (fun w t => cellAt (1-θ) 1 (X w) (L w) [] (Real.toNNReal (2*cq c θ / aq q γ * t))) := by
  have hθ0 : 1/2 < θ := by linarith
  obtain ⟨hu,hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp,hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm,hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp,mp,μp,yp,ζp,hyp⟩ := exists_driver cp
  obtain ⟨Ωm,mm,μm,ym,ζm,hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  have h := tendstoInLaw_ordinary_layerPath_of_proposition6_6_driver h66 hq hθ hL hp hm
    (hX.isDriver []) hyp hym
  have hs : 0 ≤ 2*cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  simpa only [Real.toNNReal_mul hs, Real.toNNReal_coe, cellAt, birthTime, zero_le,
    ite_true, ENNReal.toNNReal_zero, tsub_zero, cell] using h

end GrowthFragmentationMartingales.T68
