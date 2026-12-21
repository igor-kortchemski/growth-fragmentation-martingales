/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryDepthZero
public import GrowthFragmentationMartingales.Proofs.T68.CanonicalCycleHeight

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {cL : Characteristics} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}

/-- The canonical driving array retains every driver and killing time. -/
theorem canonical_drivingArray_eq (hξ : IsCellDriving cL Y L μ) (w : Ω) :
    (fun u => canonicalPath (N6.drivingArray hξ w u)) = Y w := by
  funext u
  exact canonicalPath_sample (hξ.isDriver u) w

private theorem isDriver_pullback {W V : Type} [MeasurableSpace W] [MeasurableSpace V]
    {ν : Measure W} {F : W → V} (hF : Measurable F)
    {p : V → Path} {z : V → ℝ≥0∞} (h : IsDriver cL p z (ν.map F)) :
    IsDriver cL (p ∘ F) (z ∘ F) ν := by
  let : IsProbabilityMeasure (ν.map F) := h.isProbabilityMeasure
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map hF.aemeasurable
  refine ⟨inferInstance, fun t => (h.measurable t).comp hF, h.measurable_lifetime.comp hF,
    fun w => h.cadlag (F w), fun w => h.zero (F w), ?_, ?_, ?_, ?_⟩
  · intro n u hu
    let Z (i : Fin n) (v : V) := p v (u i.succ) - p v (u i.castSucc)
    have hZ (i : Fin n) : Measurable (Z i) := (h.measurable _).sub (h.measurable _)
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((hZ i).comp hF).aemeasurable)).2
    change ν.map ((fun v i => Z i v) ∘ F) = Measure.pi (fun i => ν.map (Z i ∘ F))
    rw [← Measure.map_map (measurable_pi_iff.mpr hZ) hF]
    simp_rw [← Measure.map_map (hZ _) hF]
    exact (h.indep n u hu).map_fun_eq_pi_map fun i => (hZ i).aemeasurable
  · intro s t hst q hq hfin
    have H := h.laplace s t hst q hq hfin
    rw [mgf_map (X := fun w => p w t - p w s) hF.aemeasurable
      ((((h.measurable t).sub (h.measurable s)).const_mul q).exp.aestronglyMeasurable)] at H
    exact H
  · have hp : Measurable p := measurable_pi_iff.mpr h.measurable
    apply (indepFun_iff_map_prod_eq_prod_map_map (h.measurable_lifetime.comp hF).aemeasurable
      (hp.comp hF).aemeasurable).2
    change ν.map ((fun v => (z v, p v)) ∘ F) = (ν.map (z ∘ F)).prod (ν.map (p ∘ F))
    rw [← Measure.map_map (h.measurable_lifetime.prodMk hp) hF,
      ← Measure.map_map h.measurable_lifetime hF, ← Measure.map_map hp hF]
    exact h.indepFun_lifetime.map_prod_eq_prod_map_map h.measurable_lifetime.aemeasurable hp.aemeasurable
  · intro t
    rw [← h.lifetime_gt t, Measure.map_apply hF (measurableSet_lt measurable_const h.measurable_lifetime)]
    rfl

/-- A measure-preserving change of sample carries a driving family
with its joint independence. -/
theorem isCellDriving_of_measurePreserving
    {W : Type} [MeasurableSpace W] {ν : Measure W} {F : W → Ω}
    (hξ : IsCellDriving cL Y L μ) (hF : MeasurePreserving F ν μ) :
    IsCellDriving cL (Y ∘ F) (L ∘ F) ν := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure (ν.map F) := hF.map_eq.symm ▸ (inferInstance : IsProbabilityMeasure μ)
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map hF.measurable.aemeasurable
  constructor
  · intro u
    exact isDriver_pullback hF.measurable (hF.map_eq.symm ▸ hξ.isDriver u)
  · let Q (u : Ulam) (w : Ω) := (Y w u, L w u)
    have hQ (u : Ulam) : Measurable (Q u) :=
      (measurable_pi_iff.mpr (hξ.isDriver u).measurable).prodMk (hξ.isDriver u).measurable_lifetime
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hQ u).comp hF.measurable)).2
    change ν.map ((fun w u => Q u w) ∘ F) = Measure.infinitePi (fun u => ν.map (Q u ∘ F))
    rw [← Measure.map_map (measurable_pi_iff.mpr hQ) hF.measurable, hF.map_eq]
    simp_rw [← Measure.map_map (hQ _) hF.measurable, hF.map_eq]
    exact hξ.indep.map_fun_eq_infinitePi_map hQ

/-- Independence and the driver laws are preserved on the càdlàg array. -/
theorem isCellDriving_canonical_array (hξ : IsCellDriving cL Y L μ) :
    IsCellDriving cL (fun (v : N6.DrivingArray) u => canonicalPath (v u))
      (fun v u => (v u).2) (μ.map (N6.drivingArray hξ)) := by
  let F := N6.drivingArray hξ
  have hF : Measurable F := N6.measurable_drivingArray hξ
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure (μ.map F) := inferInstance
  constructor
  · intro u
    let G : N6.DrivingArray → N6.KilledDriver := fun v => v u
    have hG : Measurable G := measurable_pi_apply u
    have H := canonical_driver (hξ.isDriver u)
    have hmap : (μ.map F).map G = μ.map (canonicalSample (hξ.isDriver u)) :=
      Measure.map_map hG hF
    rw [← hmap] at H
    exact isDriver_pullback hG H
  · let Q (u : Ulam) (v : N6.DrivingArray) := (canonicalPath (v u), (v u).2)
    have hQ (u : Ulam) : Measurable (Q u) :=
      (((measurable_pi_iff.mpr measurable_canonicalPath_eval).prodMk measurable_snd).comp
        (measurable_pi_apply u))
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hQ).2
    change (μ.map F).map (fun v u => Q u v) =
      Measure.infinitePi (fun u => (μ.map F).map (Q u))
    rw [Measure.map_map (measurable_pi_iff.mpr hQ) hF]
    simp_rw [Measure.map_map (hQ _) hF]
    have hEq (u : Ulam) : Q u ∘ F = fun w => (Y w u, L w u) :=
      funext fun w => Prod.ext (congrFun (canonical_drivingArray_eq hξ w) u) rfl
    have hEq' : (fun v u => Q u v) ∘ F = fun w u => (Y w u, L w u) :=
      funext fun w => funext fun u => congrFun (hEq u) w
    rw [hEq']
    simp_rw [hEq]
    exact hξ.indep.map_fun_eq_infinitePi_map fun u =>
      (measurable_pi_iff.mpr (hξ.isDriver u).measurable).prodMk (hξ.isDriver u).measurable_lifetime

/-- Transfer a ranked law proved on the canonical array to the
original driving family. -/
theorem tendstoInLaw_ordinary_ranked_of_canonical_array
    {q : ℕ → NNReal} {c γ θ : ℝ} (hξ : IsCellDriving cL Y L μ)
    (H : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) (μ.map (N6.drivingArray hξ))
      (rankedCellPath q c γ θ (fun v u => canonicalPath (v u)) (fun v u => (v u).2))) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  let ν := μ.map (N6.drivingArray hξ)
  let X (v : N6.DrivingArray) u := canonicalPath (v u)
  let K (v : N6.DrivingArray) u := (v u).2
  let F := N6.drivingArray hξ
  let Z := rankedCellPath q c γ θ X K
  have hF : Measurable F := N6.measurable_drivingArray hξ
  have he : Z ∘ F = rankedCellPath q c γ θ Y L := by
    funext w t
    have H₁ : X (F w) = Y w := canonical_drivingArray_eq hξ w
    have H₂ : K (F w) = L w := rfl
    change rankedCellPath q c γ θ X K (F w) t = _
    unfold rankedCellPath
    rw [H₁, H₂]
  rw [← he]
  have hZ : AEPath ν Z := H.aePath_limit
  refine ⟨H.1, ⟨fun t => (hZ.1 t).comp_aemeasurable hF.aemeasurable, aemeasurable_const⟩,
    H.2.2.1, ae_of_ae_map hF.aemeasurable hZ.2, ?_⟩
  intro Φ hΦ hb hc
  have hmΦ : AEMeasurable (fun z : N6.DrivingArray => Φ (Z z, ())) ν :=
    hΦ.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have heq : (∫ z, Φ (Z z, ()) ∂ν) = ∫ w, Φ (Z (F w), ()) ∂μ :=
    integral_map hF.aemeasurable hmΦ.aestronglyMeasurable
  exact heq ▸ H.2.2.2.2 Φ hΦ hb hc

/-- The ordinary ranked conclusion on the given sample space, from a
binary successor step on the standard Borel driving array. -/
theorem tendstoInLaw_ordinary_ranked_of_canonical_depth_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL Y L μ)
    (B : Set ℝ) (hB : B.Countable) :
    let ν := μ.map (N6.drivingArray hξ)
    let X (v : N6.DrivingArray) u := canonicalPath (v u)
    let K (v : N6.DrivingArray) u := (v u).2
    (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → ∀ D,
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses D) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        ν (fun v t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ X K b v t a.val) →
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses (D + 1)) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        ν (fun v t (a : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ X K b v t a.val)) →
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  intro ν X K hstep
  have hθ0 : 1 / 2 < θ := by linarith
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp, mp, μp, yp, ζp, hyp⟩ := exists_driver cp
  obtain ⟨Ωm, mm, μm, ym, ζm, hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  have hν : IsCellDriving cL X K ν := isCellDriving_canonical_array hξ
  let : IsProbabilityMeasure ν := (hν.isDriver []).isProbabilityMeasure
  let : Nonempty N6.DrivingArray := nonempty_of_isProbabilityMeasure ν
  have H := tendstoInLaw_ordinary_ranked_of_binary_depth_step h66 hq hθ hL hp hm hν hyp hym B hB hstep
  exact tendstoInLaw_ordinary_ranked_of_canonical_array hξ H

/-- The ordinary clause reduces to the diagonal binary successor
on the canonical driving array, with depth-dependent exceptions. -/
theorem tendstoInLaw_ordinary_ranked_of_canonical_diagonal_successor
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL Y L μ) :
    let ν := μ.map (N6.drivingArray hξ)
    let X (v : N6.DrivingArray) u := canonicalPath (v u)
    let K (v : N6.DrivingArray) u := (v u).2
    (∀ D (B : Set ℝ), B.Countable →
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → OrdinaryMovingBinaryDepthLaw q c γ θ b D ν X K) →
      ∃ C : Set ℝ, C.Countable ∧
        ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C → OrdinaryMovingBinaryDepthLaw q c γ θ b (D + 1) ν X K) →
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  intro ν X K hstep
  have hθ0 : 1 / 2 < θ := by linarith
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp, mp, μp, yp, ζp, hyp⟩ := exists_driver cp
  obtain ⟨Ωm, mm, μm, ym, ζm, hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  have hν : IsCellDriving cL X K ν := isCellDriving_canonical_array hξ
  let : IsProbabilityMeasure ν := (hν.isDriver []).isProbabilityMeasure
  let : Nonempty N6.DrivingArray := nonempty_of_isProbabilityMeasure ν
  have hz := exists_countable_badCutoffs_binary_moving_depthZero h66 hq hθ hL hp hm hν hyp hym
  obtain ⟨b, hbpos, hb, hd⟩ := exists_ordinary_binary_depth_sequence_of_diagonal_successor hz hstep
  exact tendstoInLaw_ordinary_ranked_of_canonical_array hξ
    (tendstoInLaw_ordinary_ranked_of_binary_sequence h66 hq hθ hL hν hbpos hb hd)

end GrowthFragmentationMartingales.T68R
