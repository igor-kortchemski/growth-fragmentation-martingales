/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionDriver
public import GrowthFragmentationMartingales.Proofs.T33.SpineRegeneration
public import BGW.Skorokhod.JumpEnumeration

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N2Shift N5 N13

private theorem map_firstSwitch {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ) :
    (markedSwitchLaw M).map (fun p => firstSwitch r p.1) = switchTimeLaw (-r) := by
  let G : Measure (ℕ → ℝ) := ↑gapLaw
  let A (g : ℕ → ℝ) := (firstSwitch r g, RealWalk.shift 1 g)
  have hA : Measurable A := (measurable_firstSwitch r).prodMk (RealWalk.measurable_shift 1)
  have hmap : G.map (firstSwitch r) = switchTimeLaw (-r) := by
    change G.map (Prod.fst ∘ A) = _
    rw [← Measure.map_map measurable_fst hA, map_firstSwitch_head_tail hr,
      Measure.map_fst_prod, measure_univ, one_smul]
  change (G.prod (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ))).map
    (firstSwitch r ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_firstSwitch r) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, hmap]

/-- At the independent first mark the residual path has no jump. -/
theorem ae_firstReflection_clean {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    (Q : Measure ZeroDriver) [SFinite Q] :
    ∀ᵐ p : SpinePoint ∂Q.prod (markedSwitchLaw M),
      let a := firstSwitch r p.2.1
      0 < a ∧ Function.leftLim p.1.1.1 a = p.1.1.1 a := by
  let S := switchTimeLaw (-r)
  let : IsProbabilityMeasure S := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
  let T (p : SpinePoint) := (p.1, firstSwitch r p.2.1)
  have hT : Measurable T :=
    measurable_fst.prodMk ((measurable_firstSwitch r).comp measurable_snd.fst)
  have hMP : MeasurePreserving T (Q.prod (markedSwitchLaw M)) (Q.prod S) := by
    refine ⟨hT, ?_⟩
    change (Q.prod (markedSwitchLaw M)).map
      (Prod.map id (firstSwitch r ∘ Prod.fst)) = _
    rw [← Measure.map_prod_map _ _ measurable_id ((measurable_firstSwitch r).comp measurable_fst),
      Measure.map_id]
    exact congrArg (Measure.prod Q) (map_firstSwitch hr M)
  have hS (s : ℝ≥0) : S {s} = 0 := by
    let : NullSingletonClass lebNN := ⟨fun x => by
      change Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume {x} = 0
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply]
      have he : (Subtype.val : Ici (0 : ℝ) → ℝ) '' ({x} : Set (Ici (0 : ℝ))) =
          {(x : ℝ)} := image_singleton
      rw [he, measure_singleton]⟩
    unfold S switchTimeLaw
    exact measure_singleton s
  have hn (n : ℕ) : ∀ᵐ p : ZeroDriver × ℝ≥0 ∂Q.prod S,
      localJumpTimeCover n p.1.1 ≠ (p.2 : WithTop ℝ≥0) := by
    have hm : MeasurableSet {p : ZeroDriver × ℝ≥0 |
        localJumpTimeCover n p.1.1 ≠ (p.2 : WithTop ℝ≥0)} :=
      (measurableSet_eq_fun
        (((localJumpTimeCover_spec.1 n).comp measurable_subtype_coe).comp measurable_fst)
        (measurable_snd.withTop_coe)).compl
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact ae_of_all _ fun f => by
      cases h : localJumpTimeCover n f.1 with
      | top =>
        exact ae_of_all _ fun t => by
          change localJumpTimeCover n f.1 ≠ (t : WithTop ℝ≥0)
          rw [h]
          exact WithTop.top_ne_coe
      | coe s =>
        have hs : ∀ᵐ t ∂S, t ≠ s := by simpa [ae_iff] using hS s
        filter_upwards [hs] with t ht
        rw [h]
        exact fun he => ht (WithTop.coe_injective he).symm
  have hp : ∀ᵐ p : ZeroDriver × ℝ≥0 ∂Q.prod S, 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
    exact ae_of_all _ fun _ => by simpa [ae_iff, not_lt, le_zero_iff] using hS 0
  filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually hp,
      hMP.quasiMeasurePreserving.tendsto_ae.eventually (ae_all_iff.2 hn)] with p hp hn
  change 0 < firstSwitch r p.2.1 at hp
  refine ⟨hp, ?_⟩
  by_contra h
  obtain ⟨n, hn'⟩ := localJumpTimeCover_spec.2 p.1.1 (firstSwitch r p.2.1) hp (Ne.symm h)
  exact hn n hn'

private theorem leftLim_spineDriver_first {r : ℝ} (hr : 0 < r) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (hs : 0 < firstSwitch r p.2.1) :
    Function.leftLim (spineDriver hr p).1 (firstSwitch r p.2.1) =
      Function.leftLim p.1.1.1 (firstSwitch r p.2.1) := by
  let _ : (𝓝[<] firstSwitch r p.2.1).NeBot := nhdsWithin_Iio_neBot' ⟨0, hs⟩ le_rfl
  have he : (spineDriver hr p).1 =ᶠ[𝓝[<] firstSwitch r p.2.1] p.1.1.1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact spineDriver_before_first hr hg hs'
  exact tendsto_nhds_unique ((spineDriver hr p).2.tendsto_nhdsLT_leftLim _)
    ((p.1.1.2.tendsto_nhdsLT_leftLim (firstSwitch r p.2.1)).congr' he.symm)

theorem homogeneous_eventTime (x : ℝ) (y : Path) (s : ℝ≥0) :
    eventTime 0 x y s = s := by
  unfold eventTime clockScale PlanarMapsGrowthFragmentations.clock
  simp

/-- At the first clean negative mark, the two homogeneous offspring
sizes are the two complementary fractions of the residual size. -/
theorem homogeneous_firstReflection_split {r : ℝ} (hr : 0 < r) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (hs : 0 < firstSwitch r p.2.1)
    (hn : Function.leftLim p.1.1.1 (firstSwitch r p.2.1) = p.1.1.1 (firstSwitch r p.2.1))
    (hm : p.2.2 0 < 0) {x : ℝ} (hx : 0 < x) :
    let a := firstSwitch r p.2.1
    let f := cellProcess 0 x (spineDriver hr p).1 ⊤
    let z := x * Real.exp (p.1.1.1 a)
    (f a, negJump f a) = (z * Real.exp (p.2.2 0), z * (1 - Real.exp (p.2.2 0))) := by
  intro a f z
  have he : f a = z * Real.exp (p.2.2 0) := by
    have h := cellProcess_eventTime (α := 0) (spineDriver hr p).2 hx
      (s := a) ENNReal.coe_lt_top
    rw [homogeneous_eventTime, spineDriver_first hr hg, Real.exp_add, ← mul_assoc] at h
    exact h
  have hl : Function.leftLim f a = z := by
    have h := leftLim_cellProcess_eventTime (α := 0) (spineDriver hr p).2 hx
      (s := a) hs ENNReal.coe_lt_top
    rwa [homogeneous_eventTime, leftLim_spineDriver_first hr hg hs, hn] at h
  have hz : 0 < z := mul_pos hx (Real.exp_pos _)
  have hpos : 0 < f a := by
    rw [he]
    exact mul_pos hz (Real.exp_pos _)
  have hlt : f a < Function.leftLim f a := by
    rw [he, hl]
    exact mul_lt_of_lt_one_right hz (Real.exp_lt_one_iff.mpr hm)
  refine Prod.ext he ?_
  rw [negJump, ite_eq_left ⟨hpos, hlt⟩, hl, he]
  ring

/-- Reflecting the mark interchanges the two complementary size ratios. -/
theorem firstReflection_swap_ratios {y z : ℝ} (hy : y < 0) :
    (z * Real.exp (jumpMap y), z * (1 - Real.exp (jumpMap y))) =
      (z * (1 - Real.exp y), z * Real.exp y) := by
  rw [jumpMap, Real.exp_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr hy))]
  congr 2
  ring

/-- The first marked cut records its age, the stopped residual driver, and the mark. -/
noncomputable def reflectionHistory (r : ℝ) (p : SpinePoint) : ℝ≥0 × DLoc × ℝ :=
  (firstSwitch r p.2.1, driverPrefix (firstSwitch r p.2.1) p.1.1, p.2.2 0)

theorem measurable_reflectionHistory (r : ℝ) : Measurable (reflectionHistory r) := by
  have h : Measurable (fun p : SpinePoint => firstSwitch r p.2.1) :=
    (measurable_firstSwitch r).comp measurable_snd.fst
  exact h.prodMk
    ((measurable_motherPrefix.comp (h.prodMk measurable_fst)).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd))

/-- The first marked cut separates its recorded history from an independent
copy of the marked driver. -/
theorem map_firstReflection_restart {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q) :
    let P := Q.prod (markedSwitchLaw M)
    P.map (fun p => (reflectionHistory r p, spineTail r p)) =
      (P.map (reflectionHistory r)).prod P := by
  intro P
  let := hQ.isProbabilityMeasure
  let hH := measurable_reflectionHistory r
  let K (p : SpinePoint) := (reflectionHistory r p, spineTail r p)
  have hK : Measurable K := hH.prodMk (measurable_spineTail r)
  apply Measure.ext_of_lintegral
  intro F hF
  let G (p : ℝ≥0 × DLoc × ℝ × SpinePoint) := F ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst) |>.prodMk measurable_snd.snd.snd)
  let U (v : ℝ≥0 × DLoc × ℝ) := ∫⁻ p, F (v, p) ∂P
  have hU : Measurable U := hF.lintegral_prod_right'
  let V (p : ℝ≥0 × DLoc × ℝ × SpinePoint) := U (p.1, p.2.1, p.2.2.1)
  have hV : Measurable V := hU.comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have hg := lintegral_spine_first_restart hr M hQ hG
  have hv := lintegral_spine_first_restart hr M hQ hV
  change (∫⁻ p, F (K p) ∂P) =
    ∫⁻ s, ∫⁻ f, ∫⁻ z, U (s, driverPrefix s f.1, z)
      ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) at hg
  have hv' : (∫⁻ p, U (reflectionHistory r p) ∂P) =
      ∫⁻ s, ∫⁻ f, ∫⁻ z, U (s, driverPrefix s f.1, z)
        ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) := by
    have hv'' : (∫⁻ p, U (reflectionHistory r p) ∂P) =
        ∫⁻ s, ∫⁻ f, ∫⁻ z, ∫⁻ _ : SpinePoint, U (s, driverPrefix s f.1, z) ∂P
          ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) := hv
    let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Q.prod (markedSwitchLaw M)))
    simpa only [lintegral_const, measure_univ, mul_one] using hv''
  rw [lintegral_map hF hK, lintegral_prod _ hF.aemeasurable, lintegral_map hU hH]
  exact hg.trans hv'.symm

/-- After adjoining a fresh independent driver for the daughter, either
ordering of the two continuation samples has the same product law. -/
theorem map_firstReflection_swap_continuations {r : ℝ} (hr : 0 < r)
    (M : ProbabilityMeasure ℝ) {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q) :
    let P := Q.prod (markedSwitchLaw M)
    (P.prod P).map (fun p => (reflectionHistory r p.1, p.2, spineTail r p.1)) =
      (P.map (reflectionHistory r)).prod (P.prod P) := by
  intro P
  let := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Q.prod (markedSwitchLaw M)))
  let R := P.map (reflectionHistory r)
  let K (p : SpinePoint) := (reflectionHistory r p, spineTail r p)
  have hK : Measurable K := (measurable_reflectionHistory r).prodMk (measurable_spineTail r)
  let A := MeasurableEquiv.prodAssoc
    (α := ℝ≥0 × DLoc × ℝ) (β := SpinePoint) (γ := SpinePoint)
  let B := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ≥0 × DLoc × ℝ))
    (MeasurableEquiv.prodComm (α := SpinePoint) (β := SpinePoint))
  change (P.prod P).map (B ∘ (A ∘ Prod.map K id)) = R.prod (P.prod P)
  rw [← Measure.map_map B.measurable (A.measurable.comp (hK.prodMap measurable_id)),
    ← Measure.map_map A.measurable (hK.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hK measurable_id, Measure.map_id]
  have hrestart : P.map K = R.prod P := map_firstReflection_restart hr M hQ
  rw [hrestart, (measurePreserving_prodAssoc R P P).map_eq]
  exact ((MeasurePreserving.id R).prod (Measure.measurePreserving_swap (μ := P) (ν := P))).map_eq

end GrowthFragmentationMartingales.C67
