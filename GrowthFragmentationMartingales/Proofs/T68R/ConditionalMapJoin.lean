/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryDepthZero
public import GrowthFragmentationMartingales.Proofs.T68R.JoinedRestartPaths

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology Function

namespace GrowthFragmentationMartingales.T68R

open T68 K4InverseSampling

/-- The marked row sampled on its height mesh is a measurable observation
in the càdlàg space. -/
@[expose] noncomputable def sampledMarkedPath (θ : ℝ) (ℓ D : ℕ) (Z : RetainedMarkedReadout) :
    CadlagPath (cutoffAddresses D → ℝ) :=
  ⟨sampleMarkedBinary θ ℓ D Z, K4Clocks.isCadlag_natFloorPath _ (by positivity)
    (fun h (a : cutoffAddresses D) => Z.1 h a.val)⟩

theorem measurable_sampledMarkedPath (θ : ℝ) (ℓ D : ℕ) :
    Measurable (sampledMarkedPath θ ℓ D) := by
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro a
  change Measurable (fun Z : RetainedMarkedReadout =>
    Z.1 ⌊(ℓ : ℝ) ^ (θ - 1) * (Real.toNNReal r : ℝ)⌋₊ a.val)
  exact (measurable_pi_apply a.val).comp ((measurable_pi_apply _).comp measurable_fst)

/-- Sampling a fresh marked row at its own perimeter gives the ordinary
depth observation law. -/
theorem measurePreserving_sampledMarkedPath_ordinaryBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) (hp : 0 < p) :
    MeasurePreserving (fun Z => (sampledMarkedPath θ p D Z, ()))
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout p K))
      (ordinaryBinaryDepthObservationLaw hq D p K : Measure _) := by
  have h : Measurable (fun Z => (sampledMarkedPath θ p D Z, ())) :=
    (measurable_sampledMarkedPath θ p D).prodMk measurable_const
  refine ⟨h, ?_⟩
  rw [Measure.map_map h (measurable_finiteRetainedMarkedReadout _ _)]
  unfold ordinaryBinaryDepthObservationLaw
  simp only [max_eq_left (show 1 ≤ p from hp), toMeasure_jointLaw]
  apply Measure.map_congr
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q p] with u hu
  let : Finite u.Dart := hu.1
  apply Prod.ext
  · have H := sampleMarkedBinary_eq_retainedLabelPathAt θ p K D u
    change sampledMarkedPath θ p D (finiteRetainedMarkedReadout p K u) =
      CadlagPath.ofFun (fun t a => retainedLabelPathAt θ K p u t a.val)
    rw [← H]
    apply CadlagPath.ext
    intro t
    rw [show ⇑(CadlagPath.ofFun (sampleMarkedBinary θ p D (finiteRetainedMarkedReadout p K u))) =
      sampleMarkedBinary θ p D (finiteRetainedMarkedReadout p K u) from CadlagPath.coe_ofFun
        (sampledMarkedPath θ p D (finiteRetainedMarkedReadout p K u)).isCadlag]
    rfl
  · rfl

private theorem restart_mesh_scale_eq (θ : ℝ) (p ℓ : ℕ) :
    Real.toNNReal (((ℓ : ℝ) ^ (θ - 1)) / ((p : ℝ) ^ (θ - 1))) =
      Real.toNNReal (((p : ℝ) / ℓ) ^ (1 - θ)) := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hℓ : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  rw [Real.div_rpow hp hℓ, show 1 - θ = -(θ - 1) by ring, Real.rpow_neg hp, Real.rpow_neg hℓ,
    inv_div_inv]

/-- At the coded activation layer the angular order of the retained
addresses and the height-mesh scaling give exactly the càdlàg join. -/
theorem sampledMarkedPath_assemble_eq_joinedRestartPath
    (θ : ℝ) (D : ℕ) {ℓ r : ℕ} (hℓ : 0 < ℓ) (hr : 0 < r)
    {p : Bool → ℕ} (hp : ∀ b, 0 < p b)
    (A : (ℕ → ℝ) × (Bool → ℕ → ℕ → Bool)) (Z : Bool → RetainedMarkedReadout) :
    let P : StoppedRestartParent := (true, Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)),
      fun b => (p b : ℝ) / ℓ,
      ⟨fun t => A.1 ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊,
        K4Clocks.isCadlag_natFloorPath _ (by positivity) A.1⟩)
    sampledMarkedPath θ ℓ (D + 1)
      (assembleMarkedSiblingRow (A, fun b =>
        ambientizeMarkedReadout r (scaleMarkedReadoutMass ((p b : ℝ) / ℓ) (Z b)))) =
    joinedRestartPath θ D
      (P, sampledMarkedPath θ (p false) D (Z false), sampledMarkedPath θ (p true) D (Z true)) := by
  intro P
  apply CadlagPath.ext
  intro t
  funext a
  change sampleMarkedBinary θ ℓ (D + 1)
    (assembleMarkedSiblingRow (A, fun b =>
      ambientizeMarkedReadout r (scaleMarkedReadoutMass ((p b : ℝ) / ℓ) (Z b)))) t a =
    joinedRestartReadout θ D
      (P, sampledMarkedPath θ (p false) D (Z false), sampledMarkedPath θ (p true) D (Z true)) t a
  obtain ⟨i, rfl⟩ := (cutoffAddresses_succ_equiv D).symm.surjective a
  cases i with
  | none =>
    simp only [joinedRestartReadout, Equiv.apply_symm_apply, sampleMarkedBinary,
      cutoffAddresses_succ_equiv_symm_none_val, assembleMarkedSiblingRow, P]
    rfl
  | some i =>
    obtain ⟨b, j⟩ := i
    have H := congrFun (sampleMarkedBinary_ambientize D θ hℓ (hp b) hr (Z b) t) j
    rw [restart_mesh_scale_eq] at H
    simp only [joinedRestartReadout, Equiv.apply_symm_apply]
    change sampleMarkedBinary θ ℓ (D + 1) _ t _ =
      fromBirthPath P.2.1 (restartAgePath θ D
        (P, sampledMarkedPath θ (p false) D (Z false), sampledMarkedPath θ (p true) D (Z true)) b) t j
    have H' : restartAgePath θ D
        (P, sampledMarkedPath θ (p false) D (Z false), sampledMarkedPath θ (p true) D (Z true)) b =
        fun s => ((p b : ℝ) / ℓ) • sampleMarkedBinary θ (p b) D (Z b)
          (Real.toNNReal (((p b : ℝ) / ℓ) ^ (1 - θ)) * s) := by
      cases b <;> rfl
    rw [H']
    simpa only [P, sampleMarkedBinary, cutoffAddresses_succ_equiv_symm_some_val,
      assembleMarkedSiblingRow, scaleMarkedReadoutMass] using H

/-- Reindex the ordinary sibling product to the two inputs of the
càdlàg joining function. -/
theorem measurePreserving_piBoolPair {E : Type*} [MeasurableSpace E]
    (Q : Bool → Measure E) [∀ i, SigmaFinite (Q i)] :
    MeasurePreserving (fun z : Bool → E => (z false, z true))
      (Measure.pi Q) ((Q false).prod (Q true)) := by
  let e := finTwoEquiv
  let (i : Fin 2) : SigmaFinite (Q (e i)) := inferInstance
  have h := (measurePreserving_piFinTwo (fun i : Fin 2 => Q (e i))).comp
    (measurePreserving_piCongrLeft (fun i : Fin 2 => Q (e i)) e.symm)
  have hfun : (⇑(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => E)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => E) e.symm)) =
      (fun z : Bool → E => (z false, z true)) := by
    funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinTwo_apply]
    rfl
  rw [hfun] at h
  have hzero : e 0 = false := rfl
  have hone : e 1 = true := rfl
  simpa only [Equiv.apply_symm_apply, hzero, hone] using h

/-- On a positive continuation cylinder of the root, integrating a
test of the full successor readout is the same as integrating its join
against the ordinary product of depth laws at the two continuation
perimeters. The cutoff is the same integer in both restart laws. -/
theorem lintegral_joinedSiblingDepth_on_continuationCode
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {ℓ K : ℕ} (hℓ : 0 < ℓ)
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop K []))
    (hE : boltzmannLaw q ℓ E.val ≠ 0) :
    ∃ (r : ℕ) (p : Bool → ℕ) (A : (ℕ → ℝ) × (Bool → ℕ → ℕ → Bool)),
      0 < r ∧ (∀ b, 0 < p b) ∧
      (∀ u [Finite u.Dart], u ∈ E.val →
        SiblingContinuationReadout K [] u r p ∧ finiteMarkedParent ℓ K [] u = A) ∧
      ∀ f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞, Measurable f →
        let P : StoppedRestartParent := (true, Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)),
          fun b => (p b : ℝ) / ℓ,
          ⟨fun t => A.1 ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊,
            K4Clocks.isCadlag_natFloorPath _ (by positivity) A.1⟩)
        (∫⁻ u in E.val, f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u))
          ∂boltzmannLaw q ℓ) =
        boltzmannLaw q ℓ E.val * ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
            (CadlagPath (cutoffAddresses D → ℝ) × Unit), f (joinedRestartPath θ D (P, z.1.1, z.2.1))
          ∂(((ordinaryBinaryDepthObservationLaw hq D (p false) K : Measure _).prod
            (ordinaryBinaryDepthObservationLaw hq D (p true) K : Measure _))) := by
  obtain ⟨r, p, hr, hp, hphysical, hrow⟩ := lintegral_sibling_readout_product_on_continuationCode hq E hE
  obtain ⟨A, hA⟩ := exists_markedParent_of_sibling_continuationCode E
  let μ := boltzmannLaw q ℓ
  refine ⟨r, p, A, hr, hp, fun u hu huv => ⟨hphysical u huv, hA u huv⟩, ?_⟩
  intro f hf P
  let F (z : Bool → RetainedMarkedReadout) :=
    f (sampledMarkedPath θ ℓ (D + 1) (assembleMarkedSiblingRow (A, z)))
  have hF : Measurable F := hf.comp ((measurable_sampledMarkedPath θ ℓ _).comp
    (measurable_assembleMarkedSiblingRow.comp (measurable_const.prodMk measurable_id)))
  let Q (b : Bool) := (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout (p b) K)
  let Q' (b : Bool) := (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout ℓ K)
  let (b : Bool) : IsProbabilityMeasure (boltzmannLaw q (p b)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hp b)
  let (b : Bool) : IsProbabilityMeasure (Q b) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout _ _).aemeasurable).2 inferInstance
  let (b : Bool) : IsProbabilityMeasure (Q' b) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout _ _).aemeasurable).2 inferInstance
  have hscale := measurePreserving_pi Q Q' fun b =>
    measurePreserving_scaleMarkedReadoutMass (ell := ℓ) (cutoff := K) (hp b)
  let R (b : Bool) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit) :=
    ordinaryBinaryDepthObservationLaw hq D (p b) K
  let (b : Bool) : IsProbabilityMeasure (R b) := inferInstanceAs
    (IsProbabilityMeasure (ordinaryBinaryDepthObservationLaw hq D (p b) K :
      Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit)))
  have hsamp := (measurePreserving_piBoolPair R).comp <|
    measurePreserving_pi Q R fun b =>
      measurePreserving_sampledMarkedPath_ordinaryBinaryDepthObservationLaw hq D (p b) K (hp b)
  let J (z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
      (CadlagPath (cutoffAddresses D → ℝ) × Unit)) := f (joinedRestartPath θ D (P, z.1.1, z.2.1))
  have hJ : Measurable J := hf.comp ((measurable_joinedRestartPath θ D).comp
    (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)))
  calc
    _ = ∫⁻ u in E.val, F (fun b => finiteRetainedMarkedReadoutAt ℓ K 0 0 [b] u) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem E.measurableSet,
        ae_restrict_of_ae (P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ)] with u huv hfin
      let : Finite u.Dart := hfin.1
      unfold F
      rw [← hA u huv]
      exact congrArg (fun z => f (sampledMarkedPath θ ℓ (D + 1) z))
        (assembleMarkedSiblingRow_eq_ambient ℓ K [] u).symm
    _ = μ E.val * ∫⁻ z, F (fun b => ambientizeMarkedReadout r (z b)) ∂Measure.pi Q' := hrow F hF
    _ = μ E.val * ∫⁻ z, F (fun b =>
        ambientizeMarkedReadout r (scaleMarkedReadoutMass ((p b : ℝ) / ℓ) (z b))) ∂Measure.pi Q := by
      congr 1
      exact (hscale.lintegral_comp (hF.comp (Measurable.of_eval fun b =>
        (measurable_ambientizeMarkedReadout r).comp (measurable_pi_apply b)))).symm
    _ = μ E.val * ∫⁻ z, J z ∂((R false).prod (R true)) := by
      congr 1
      rw [← hsamp.lintegral_comp hJ]
      apply lintegral_congr
      intro z
      exact congrArg f (sampledMarkedPath_assemble_eq_joinedRestartPath θ D hℓ hr hp A z)

/-- The conditional test at each coded continuation, with the original
observation on histories without a positive continuation code, integrates
to the original ambient test. -/
theorem exists_integral_joinedSiblingDepth_on_ordinary_histories
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {ℓ K : ℕ} (hℓ : 0 < ℓ) :
    let Codes := FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop K [])
    let μ := boltzmannLaw q ℓ
    let PathD := CadlagPath (cutoffAddresses (D + 1) → ℝ)
    ∃ (H : BMap → Unit ⊕ Codes) (_ : Measurable H)
      (P : Codes → StoppedRestartParent) (p : Codes → Bool → ℕ),
      (∀ u [Finite u.Dart] E, H u = Sum.inr E ↔ u ∈ E.val) ∧
      (∀ E : Codes, μ E.val ≠ 0 → ∃ r : ℕ,
        0 < r ∧ (∀ b, 0 < p E b) ∧ (P E).1 = true ∧
        (P E).2.1 = Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)) ∧
        (P E).2.2.1 = (fun b => (p E b : ℝ) / ℓ) ∧
        ∀ u [Finite u.Dart], u ∈ E.val → SiblingContinuationReadout K [] u r (p E) ∧
          ∀ t : ℝ≥0, (P E).2.2.2 t = (finiteMarkedParent ℓ K [] u).1 ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊) ∧
      ∀ f : PathD → ℝ≥0∞, Measurable f →
        let Y (u : BMap) := sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u)
        let J (E : Codes) :=
          ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
              f (joinedRestartPath θ D (P E, z.1.1, z.2.1))
            ∂(((ordinaryBinaryDepthObservationLaw hq D (p E false) K : Measure _).prod
              (ordinaryBinaryDepthObservationLaw hq D (p E true) K : Measure _)))
        let test (u : BMap) := match H u with
          | .inl _ => f (Y u)
          | .inr E => if μ E.val = 0 then f (Y u) else J E
        Measurable test ∧ (∫⁻ u, test u ∂μ) = ∫⁻ u, f (Y u) ∂μ := by
  classical
  intro Codes μ PathD
  obtain ⟨H, hH, hcode, _⟩ := exists_measurable_finiteStopCylinder_code
    (ℓ := ℓ) (isFiniteHistoryStop_siblingContinuationStop K [])
  let : MeasurableSingletonClass (Unit ⊕ Codes) :=
    ⟨fun i => measurableSet_sum_iff.mpr (by cases i <;> simp)⟩
  let Good := {E : Codes // μ E.val ≠ 0}
  choose r p A hr hp hdata hj using fun E : Good =>
    lintegral_joinedSiblingDepth_on_continuationCode hq D hℓ E.val E.property
  let Pc (E : Good) : StoppedRestartParent :=
    (true, Real.toNNReal ((r E : ℝ) / (ℓ : ℝ) ^ (θ - 1)),
      fun b => (p E b : ℝ) / ℓ, ⟨fun t => (A E).1 ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊,
        K4Clocks.isCadlag_natFloorPath _ (by positivity) (A E).1⟩)
  let P (E : Codes) : StoppedRestartParent :=
    if h : μ E.val ≠ 0 then Pc ⟨E, h⟩ else (false, 0, fun _ => 0, ⟨0, IsCadlag.const⟩)
  let Pnat (E : Codes) : Bool → ℕ :=
    if h : μ E.val ≠ 0 then p ⟨E, h⟩ else fun _ => 1
  refine ⟨H, hH, P, Pnat, fun u hu E => hcode u E, ?_, ?_⟩
  · intro E hE
    let e : Good := ⟨E, hE⟩
    refine ⟨r e, hr e, ?_⟩
    simp only [Pnat, P, dite_eq_left hE, Pc, true_and, e]
    refine ⟨hp e, fun u hu huv => ⟨(hdata e u huv).1, fun t => ?_⟩⟩
    rw [(hdata e u huv).2]
    rfl
  · intro f hf Y J test
    have hY : Measurable Y :=
      (measurable_sampledMarkedPath θ ℓ _).comp (measurable_finiteRetainedMarkedReadout ℓ K)
    have htest : Measurable test := by
      let F (z : BMap × (Unit ⊕ Codes)) :=
        match z.2 with | .inl _ => f (Y z.1)
                       | .inr E => if μ E.val = 0 then f (Y z.1) else J E
      have hF : Measurable F := by
        apply measurable_from_prod_countable_left
        intro i
        cases i with
        | inl v => exact hf.comp hY
        | inr E =>
          by_cases h : μ E.val = 0
          · simpa only [F, h, ite_true, Function.comp_def] using hf.comp hY
          · simpa only [F, h, ite_false] using
              (measurable_const : Measurable fun _ : BMap => J E)
      exact hF.comp (measurable_id.prodMk hH)
    refine ⟨htest, ?_⟩
    let C (i : Unit ⊕ Codes) := H ⁻¹' {i}
    have hC (i : Unit ⊕ Codes) : MeasurableSet (C i) := hH (measurableSet_singleton i)
    have hCd : Pairwise (Disjoint on C) := fun _ _ hij =>
      disjoint_left.2 fun u hi hj => hij ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))
    have hu : ⋃ i, C i = univ := eq_univ_of_forall fun u => mem_iUnion.2 ⟨H u, rfl⟩
    conv_lhs => rw [← (Measure.restrict_univ (μ := μ)), ← hu, lintegral_iUnion hC hCd]
    conv_rhs => rw [← (Measure.restrict_univ (μ := μ)), ← hu, lintegral_iUnion hC hCd]
    congr 1
    funext i
    cases i with
    | inl v =>
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hC (.inl v))] with u hu
      have he : H u = Sum.inl v := mem_singleton_iff.mp hu
      simp only [test, he]
    | inr E =>
      have he : C (.inr E) =ᵐ[μ] E.val := by
        filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with u hu
        let : Finite u.Dart := hu.1
        exact propext (hcode u E)
      rw [Measure.restrict_congr_set he]
      by_cases hE : μ E.val = 0
      · rw [Measure.restrict_eq_zero.mpr hE]
        simp only [lintegral_zero_measure]
      · let e : Good := ⟨E, hE⟩
        calc
          _ = ∫⁻ _, J E ∂μ.restrict E.val := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem E.measurableSet,
              ae_restrict_of_ae (P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ)] with u huv hu
            let : Finite u.Dart := hu.1
            simp only [test, (hcode u E).mpr huv, hE, ite_false]
          _ = μ E.val * J E := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          _ = _ := by
            simpa only [Y, J, P, Pnat, dite_eq_left hE, Pc, e] using (hj e f hf).symm

/-- The selected height matches the disappearance of the root and
provides the margin required for a common joining clock. -/
theorem retainedLabelPathAt_root_stopped_at_watched_split
    {m : BMap} [Finite m.Dart] {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {v t : ℝ≥0} (hv : 0 < v)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath v (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath v (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) s)
    (W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest (⌈v * t⌉₊ - 1))
    (θ : ℝ) {j : ℕ}
    (hslot : RetainedSplitSlot layerAlgorithm cutoff [] false m (W.time + 1) j) :
    let birth := Real.toNNReal (((boundarySideHeight m W.dart + 1 : ℕ) : ℝ) / (ℓ : ℝ) ^ (θ - 1))
    (∀ s < birth, (((cutoff : ℝ) + 1) / ℓ) ≤ retainedLabelPathAt θ cutoff ℓ m s []) ∧
      ∀ s ≥ birth, retainedLabelPathAt θ cutoff ℓ m s [] = 0 := by
  intro birth
  let r := boundarySideHeight m W.dart + 1
  let L := (ℓ : ℝ) ^ (θ - 1)
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ) _
  have hb : (birth : ℝ) = r / L := Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hL.le)
  have he (s : ℝ≥0) : birth ≤ s ↔ r ≤ ⌊L * (s : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff' (show r ≠ 0 by dsimp [r]; omega), ← NNReal.coe_le_coe, hb,
      div_le_iff₀ hL, mul_comm (s : ℝ)]
  constructor
  · intro s h
    change _ ≤ retainedLabelAt ℓ cutoff ⌊L * (s : ℝ)⌋₊ m []
    apply retainedLabelAt_root_ge_before_first_mesh_split hℓ hv hs hfirst W
    have H := (he s).not.mp h.not_ge
    dsimp only [r] at H
    omega
  · intro s h
    change retainedLabelAt ℓ cutoff ⌊L * (s : ℝ)⌋₊ m [] = 0
    exact retainedLabelAt_parent_after_activation W.next_eq
      (show boundarySideHeight m W.dart < ⌊L * (s : ℝ)⌋₊ from (he s).mp h) hslot

/-- The continuation-code identity pulls back to any coupling of
the ordinary map, in the form required by the conditional successor. -/
theorem exists_ordinary_map_test_on_coupling
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {ℓ K : ℕ} (hℓ : 0 < ℓ) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : W → BMap} (hX : MeasurePreserving X μ (boltzmannLaw q ℓ)) :
    let Codes := FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop K [])
    let PathD := CadlagPath (cutoffAddresses (D + 1) → ℝ)
    let E := (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
      (CadlagPath (cutoffAddresses D → ℝ) × Unit)
    ∃ (H : W → Unit ⊕ Codes) (P : W → StoppedRestartParent) (p : Bool → W → ℕ)
      (A : Set W), Measurable H ∧ Measurable P ∧ (∀ b, Measurable (p b)) ∧ MeasurableSet A ∧
      (∀ w [Finite (X w).Dart], ∀ z : Codes, H w = Sum.inr z ↔ X w ∈ z.val) ∧
      (∀ w, (w ∈ A ↔ ∃ z : Codes, H w = Sum.inr z ∧ boltzmannLaw q ℓ z.val ≠ 0)) ∧
      (∀ w [Finite (X w).Dart], w ∈ A → ∃ r : ℕ,
          0 < r ∧ (∀ b, 0 < p b w) ∧ (P w).1 = true ∧
          (P w).2.1 = Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)) ∧
          (P w).2.2.1 = (fun b => (p b w : ℝ) / ℓ) ∧
          SiblingContinuationReadout K [] (X w) r (fun b => p b w) ∧
          ∀ t : ℝ≥0, (P w).2.2.2 t = retainedLabelPathAt θ K ℓ (X w) t []) ∧
      ∀ f : PathD → ℝ≥0∞, Measurable f →
        let Y (u : BMap) := sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u)
        let test (w : W) (z : E) := by
          classical
          exact if w ∈ A then f (joinedRestartPath θ D (P w, z.1.1, z.2.1)) else f (Y (X w))
        (∫⁻ z : PathD × Unit, f z.1 ∂(ordinaryBinaryDepthObservationLaw hq (D + 1) ℓ K : Measure _)) =
          ∫⁻ w, ∫⁻ z : E, test w z
          ∂(((ordinaryBinaryDepthObservationLaw hq D (p false w) K : Measure _).prod
            (ordinaryBinaryDepthObservationLaw hq D (p true w) K : Measure _))) ∂μ := by
  classical
  intro Codes PathD E
  let M := boltzmannLaw q ℓ
  obtain ⟨H, hH, P, p, hHcode, hdata, htest⟩ :=
    exists_integral_joinedSiblingDepth_on_ordinary_histories hq D hℓ (K := K)
  let A (i : Unit ⊕ Codes) := ∃ z : Codes, i = Sum.inr z ∧ M z.val ≠ 0
  let P' (i : Unit ⊕ Codes) := i.elim (fun _ => (false, 0, fun _ => 0, ⟨0, IsCadlag.const⟩)) P
  let p' (b : Bool) (i : Unit ⊕ Codes) := i.elim (fun _ => 1) (fun z => p z b)
  let : MeasurableSingletonClass (Unit ⊕ Codes) :=
    ⟨fun i => measurableSet_sum_iff.mpr (by cases i <;> simp)⟩
  let : DiscreteMeasurableSpace (Unit ⊕ Codes) :=
    ⟨fun _ => (Set.to_countable _).measurableSet⟩
  let HX := H ∘ X
  have hHX : Measurable HX := hH.comp hX.measurable
  refine ⟨HX, P' ∘ HX, fun b => p' b ∘ HX, {w | A (HX w)}, hHX,
    Measurable.of_discrete.comp hHX, fun _ => Measurable.of_discrete.comp hHX,
    hHX (t := {i | A i}) MeasurableSet.of_discrete, fun w hw z => hHcode (X w) z, fun w => Iff.rfl, ?_, ?_⟩
  · intro w hw h
    obtain ⟨z, hz, hM⟩ := h
    obtain ⟨r, hr, hp, hflag, hs, hsize, hrow⟩ := hdata z hM
    obtain ⟨hphysical, hroot⟩ := hrow (X w) ((hHcode (X w) z).mp hz)
    refine ⟨r, hr, ?_⟩
    simp only [Function.comp_apply, hz, P', p', Sum.elim_inr, hflag, hs, hsize, true_and]
    refine ⟨hp, hphysical, fun t => ?_⟩
    rw [hroot]
    simp only [finiteMarkedParent, finiteRetainedMarkedReadoutAt, ite_eq_left hw,
      retainedMarkedReadout, retainedLabelPathAt, zero_add, List.nil_append]
  · intro f hf Y test
    obtain ⟨hm, he⟩ := htest f hf
    have hY := (measurePreserving_sampledMarkedPath_ordinaryBinaryDepthObservationLaw hq (D + 1) ℓ K hℓ).comp
      (Measurable.measurePreserving (measurable_finiteRetainedMarkedReadout ℓ K) M)
    calc
      _ = ∫⁻ u, f (Y u) ∂M := (hY.lintegral_comp (hf.comp measurable_fst)).symm
      _ = _ := he.symm
      _ = _ := (hX.lintegral_comp hm).symm
      _ = _ := by
        apply lintegral_congr
        intro w
        cases hz : H (X w) with
        | inl v =>
          have ha : ¬ A (Sum.inl v) := by simp [A]
          simp only [test, Function.comp_apply, HX, mem_ofPred_eq, hz, ha, ite_false]
          rw [lintegral_const, measure_univ, mul_one]
        | inr z =>
          have ha : A (Sum.inr z) ↔ M z.val ≠ 0 := by simp [A]
          by_cases h : boltzmannLaw q ℓ z.val = 0
          · have hn := ha.not.mpr (not_not_intro h)
            simp only [test, Function.comp_apply, HX, mem_ofPred_eq, hz, hn, h, ite_false, ite_true]
            rw [lintegral_const, measure_univ, mul_one]
          · simp only [test, Function.comp_apply, HX, mem_ofPred_eq, hz, ha.mpr h, h,
              ite_true, ite_false, P', p', Sum.elim_inr]
            rfl

end GrowthFragmentationMartingales.T68R
