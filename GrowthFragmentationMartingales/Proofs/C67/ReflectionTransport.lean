/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionIntegrate
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionContraction
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionAtom
public import GrowthFragmentationMartingales.Proofs.C67.Admissible

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

/-- Cut-history law for the common residual driver and a specified mark law. -/
noncomputable def reflectionHistoryLaw (Q : Measure ZeroDriver) (M : ProbabilityMeasure ℝ)
    (r : ℝ) : Measure ReflectionHistory :=
  (Q.prod (markedSwitchLaw M)).map (cutHistory r)

instance (Q : Measure ZeroDriver) [IsProbabilityMeasure Q] (M : ProbabilityMeasure ℝ) (r : ℝ) :
    IsProbabilityMeasure (reflectionHistoryLaw Q M r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_cutHistory r).aemeasurable).2 inferInstance

/-- The actual population observation has the law obtained by first drawing
the marked history and then drawing the continuation populations. -/
theorem map_reflectionMass_kernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c b : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r)
    {M : ProbabilityMeasure ℝ} {Q : Measure ZeroDriver}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hD : IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
      (Q.prod (markedSwitchLaw M)))
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0) :
    let ν := μ.map (drivingArray h)
    ν.map (reflectionMass q 1 t) =
      ((reflectionHistoryLaw Q M r).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (Function.uncurry (reflectionCutMass q t)) := by
  intro ν
  let := (h.isDriver []).isProbabilityMeasure
  let := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h).aemeasurable).2 inferInstance
  let N := Measure.infinitePi fun _ : ℕ => ν
  let P := Q.prod (markedSwitchLaw M)
  let K := reflectionHistoryLaw Q M r
  apply Measure.ext_of_lintegral
  intro H hH
  let A (p : ReflectionHistory × (ℕ → DrivingArray)) := H (reflectionCutMass q t p.1 p.2)
  have hA : Measurable A := hH.comp (measurable_reflectionCutMass q t)
  have hY : Measurable (reflectionMass q 1 t) :=
    measurable_reflectionMass_param q measurable_const measurable_const measurable_id
  rw [lintegral_map hH hY, lintegral_map hH (measurable_reflectionCutMass q t)]
  change (∫⁻ D, H (reflectionMass q 1 t D) ∂ν) = ∫⁻ p, A p ∂K.prod N
  rw [lintegral_prod _ hA.aemeasurable]
  have hF : Measurable (fun k : ReflectionHistory => ∫⁻ D, A (k, D) ∂N) :=
    hA.lintegral_prod_right'
  change _ = ∫⁻ k, (fun k : ReflectionHistory => ∫⁻ D, A (k, D) ∂N) k ∂P.map (cutHistory r)
  rw [lintegral_map hF (measurable_cutHistory r)]
  exact lintegral_reflectionMass_cut h hr hQ hD hM hq hneg t hH

/-- Reflected marks give the same cut kernel once the independent continuation
rows are integrated out. -/
theorem map_reflected_kernel_eq {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν] (q : ℝ) (t : ℝ≥0) :
    let N := Measure.infinitePi fun _ : ℕ => ν
    ((reflectionHistoryLaw Q (M.map jumpMap) r).prod N).map
        (Function.uncurry (reflectionCutMass q t)) =
      ((reflectionHistoryLaw Q M r).prod N).map (Function.uncurry (reflectionCutMass q t)) := by
  intro N
  let := hQ.isProbabilityMeasure
  apply Measure.ext_of_lintegral
  intro H hH
  let A (p : ReflectionHistory × (ℕ → DrivingArray)) := H (reflectionCutMass q t p.1 p.2)
  have hA : Measurable A := hH.comp (measurable_reflectionCutMass q t)
  let F (k : ReflectionHistory) := ∫⁻ D, A (k, D) ∂N
  have hF : Measurable F := hA.lintegral_prod_right'
  rw [lintegral_map hH (measurable_reflectionCutMass q t),
    lintegral_map hH (measurable_reflectionCutMass q t)]
  change (∫⁻ p, A p ∂(reflectionHistoryLaw Q (M.map jumpMap) r).prod N) =
    ∫⁻ p, A p ∂(reflectionHistoryLaw Q M r).prod N
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hA.aemeasurable]
  change (∫⁻ k, F k ∂reflectionHistoryLaw Q (M.map jumpMap) r) =
    ∫⁻ k, F k ∂reflectionHistoryLaw Q M r
  rw [reflectionHistoryLaw, reflectionHistoryLaw, lintegral_map hF (measurable_cutHistory r),
    lintegral_map hF (measurable_cutHistory r), lintegral_reflect_cutHistory hr M hQ hF]
  have hcoord : (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)).map (fun m => m 0) =
      (M : Measure ℝ) := RealWalk.map_coord M 0
  have hm : ∀ᵐ m : ℕ → ℝ ∂(↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)), m 0 < 0 :=
    ae_of_ae_map (measurable_pi_apply 0).aemeasurable (hcoord.symm ▸ hM)
  have hp := (measurePreserving_snd (μ := (↑gapLaw : Measure (ℕ → ℝ)))
    (ν := (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually hm
  have hP := (measurePreserving_snd (μ := Q) (ν := markedSwitchLaw M)).quasiMeasurePreserving.tendsto_ae.eventually hp
  apply lintegral_congr_ae
  filter_upwards [hP] with p hp
  exact lintegral_reflectionCutMass_reflect ν q t (cutHistory r p) hp hH

/-- Once a marked clock has been constructed for both orientations, the cut
kernel and finite-horizon uniqueness give transport of the lower-root power. -/
theorem map_popSum_of_marked_reflection
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c c' b : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c' ξ' ζ' μ')
    {r : ℝ} (hr : 0 < r) {M : ProbabilityMeasure ℝ} {Q : Measure ZeroDriver}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hD : IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
      (Q.prod (markedSwitchLaw M)))
    (hD' : IsDriver c' (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
      (Q.prod (markedSwitchLaw (M.map jumpMap))))
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    {q w : ℝ} (ha : c.IsAdmissible w) (ha' : c'.IsAdmissible w)
    (hq : c.IsLowerRoot q w) (hq' : c'.IsLowerRoot q w)
    (hfin : b.Psi q ≠ ⊤) (t : ℝ≥0) :
    μ.map (fun v => popSum 0 1 (ξ v) (ζ v) q t) =
      μ'.map (fun v => popSum 0 1 (ξ' v) (ζ' v) q t) := by
  let := (h.isDriver []).isProbabilityMeasure
  let := (h'.isDriver []).isProbabilityMeasure
  let := hQ.isProbabilityMeasure
  let ν := μ.map (drivingArray h)
  let ν' := μ'.map (drivingArray h')
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h').aemeasurable).2 inferInstance
  let K := reflectionHistoryLaw Q M r
  have hM' : ∀ᵐ y ∂(M.map jumpMap : Measure ℝ), y < 0 :=
    (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iio).mpr
      (hM.mono fun _ hy => jumpMap_neg hy)
  have hc : c.IsRoot q := ⟨hq.1.le, hq.2.2.1⟩
  have hc' : c'.IsRoot q := ⟨hq'.1.le, hq'.2.2.1⟩
  obtain ⟨δ, hδ, hpos⟩ := reflectionAtom_uniform_pos hr M hQ hq.1.le hfin t
  have hpos' s (hs : s ≤ t) : δ ≤ ∫⁻ k, reflectionAtom q s k ∂K := by
    rw [show K = (Q.prod (markedSwitchLaw M)).map (cutHistory r) from rfl,
      lintegral_map (measurable_reflectionAtom q s) (measurable_cutHistory r)]
    exact hpos s hs
  have he : ν.map (reflectionMass q 1 t) = ν'.map (reflectionMass q 1 t) :=
    map_reflectionMass_eq_of_cut (K := K) q (lintegral_reflectionMass_one h ha hq)
      (lintegral_reflectionMass_one h' ha' hq')
      (map_reflectionMass_kernel h hr hQ hD hM hc ha.1)
      (fun s => (map_reflectionMass_kernel h' hr hQ hD' hM' hc' ha'.1 s).trans
        (map_reflected_kernel_eq hr M hQ hM ν' q s)) hδ hpos' le_rfl
  have hY : Measurable (reflectionMass q 1 t) :=
    measurable_reflectionMass_param q measurable_const measurable_const measurable_id
  change (μ.map (drivingArray h)).map (reflectionMass q 1 t) =
    (μ'.map (drivingArray h')).map (reflectionMass q 1 t) at he
  rw [Measure.map_map hY (measurable_drivingArray h),
    Measure.map_map hY (measurable_drivingArray h')] at he
  exact he

/-- The nonzero reflected part has a finite marked representation in
both orientations, with the original and reflected mark laws. -/
theorem exists_reflection_mark_laws {θ : ℝ} (hθ : 1 / 2 < θ) {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) (hJ₀ : c.levy (Iio (-Real.log 2)) ≠ 0) :
    let b := reflectionRemainder c
    ∃ (r : ℝ) (Q : Measure ZeroDriver) (M : ProbabilityMeasure ℝ),
      0 < r ∧ (∀ᵐ y ∂(M : Measure ℝ), y < 0) ∧
        IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q ∧
        IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
          (Q.prod (markedSwitchLaw M)) ∧
        IsDriver cL (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
          (Q.prod (markedSwitchLaw (M.map jumpMap))) := by
  intro b
  let J := c.levy.restrict (Iio (-Real.log 2))
  let r := (J univ).toReal
  obtain ⟨Q, M, hr, hscale, hQ, hD, _⟩ := exists_reflected_drivers hθ hκ hL hJ₀
  change 0 < r at hr
  change J = ENNReal.ofReal r • (M : Measure ℝ) at hscale
  have hn : ∀ᵐ y ∂J, y < 0 :=
    (ae_restrict_mem (μ := c.levy) (s := Iio (-Real.log 2)) measurableSet_Iio).mono fun _ hy =>
      hy.trans (neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0 :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hr).ne').mp (hscale ▸ hn)
  have hM' : ∀ᵐ y ∂(M.map jumpMap : Measure ℝ), y < 0 :=
    (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iio).mpr
      (hM.mono fun _ hy => jumpMap_neg hy)
  have hb : b.killing = 0 := by
    change c.killing = 0
    exact killing_eq_zero_of_kappaTheta hθ hκ hL
  have hcL : cL.killing = 0 := killing_eq_zero_of_kappaTheta hθ hL.2.2 hL
  have hscale' : J.map jumpMap = ENNReal.ofReal r • (M.map jumpMap : Measure ℝ) := by
    rw [hscale, Measure.map_smul _ measurable_jumpMap.aemeasurable]
    rfl
  refine ⟨r, Q, M, hr, hM, hQ, hD, isDriver_add_marked_negative hQ hb hcL hr _ hM' ?_⟩
  intro q hq
  have hh := (psi_finite_reflection hθ hκ hL hq).2
  change cL.Psi q = b.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J.map jumpMap : ℝ) : EReal) at hh
  rwa [hscale', integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul] at hh

/-- Population transport in the case where the two characteristics
have genuinely exchanged negative jumps. -/
theorem map_homogeneous_popSum_eq_of_reflected_jumps
    {θ : ℝ} (hθ : 1 / 2 < θ) {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) (hJ : c.levy (Iio (-Real.log 2)) ≠ 0)
    {Ω ΩL : Type} [MeasurableSpace Ω] [MeasurableSpace ΩL]
    {μ : Measure Ω} {μL : Measure ΩL}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξL : ΩL → Ulam → Path} {ζL : ΩL → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (hcL : IsCellDriving cL ξL ζL μL) (t : ℝ≥0) :
    μ.map (fun v => popSum 0 1 (ξ v) (ζ v) (θ + 1 / 2) t) =
      μL.map (fun v => popSum 0 1 (ξL v) (ζL v) (θ + 1 / 2) t) := by
  obtain ⟨r, Q, M, hr, hM, hQ, hD, hD'⟩ := exists_reflection_mark_laws hθ hκ hL hJ
  obtain ⟨ha, hm⟩ := admissible_of_kappaTheta (h.isDriver []) hθ hκ
  obtain ⟨ha', hm'⟩ := admissible_of_kappaTheta (hcL.isDriver []) hθ hL.2.2
  have hroot : c.IsRoot (θ + 1 / 2) := ⟨hm.1.le, hm.2.2.1⟩
  have hfin : (reflectionRemainder c).Psi (θ + 1 / 2) ≠ ⊤ := by
    have hh := (psi_finite_reflection hθ hκ hL hroot.1).1
    have he := hh ▸ (root_negativeMoment hroot).1
    exact (EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp he
  exact map_popSum_of_marked_reflection h hcL hr hQ hD hD' hM ha ha' hm hm' hfin t

end GrowthFragmentationMartingales.C67
