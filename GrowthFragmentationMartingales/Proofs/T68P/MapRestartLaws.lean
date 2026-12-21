/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffCodeMixture
public import GrowthFragmentationMartingales.Proofs.T68P.PointedDepth
public import GrowthFragmentationMartingales.Proofs.T68P.GatedMixture

/-!
Identify the ordinary and pointed filling kernels, then sum the tests on
the active cutoff cylinders and on the complementary halted histories.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R WithHoles

/-- The restarted readout in the units of the filling perimeter. -/
@[expose] noncomputable def sampledFillingPath (θ : ℝ) (D p K : ℕ) (u : BMap) :
    CadlagPath (cutoffAddresses D → ℝ) :=
  sampledMarkedPath θ p D (finiteRetainedMarkedReadout p K u)

theorem measurable_sampledFillingPath (θ : ℝ) (D p K : ℕ) :
    Measurable (sampledFillingPath θ D p K) :=
  (measurable_sampledMarkedPath θ p D).comp (measurable_finiteRetainedMarkedReadout p K)

theorem sampledFillingPath_eq_of_finite (θ : ℝ) (D p K : ℕ) (u : BMap) [Finite u.Dart] :
    sampledFillingPath θ D p K u =
      CadlagPath.ofFun (fun t (a : cutoffAddresses D) => retainedLabelPathAt θ K p u t a.val) := by
  rw [← sampleMarkedBinary_eq_retainedLabelPathAt θ p K D u]
  exact (CadlagPath.ofFun_coe (sampledFillingPath θ D p K u)).symm

/-- Forget the unit coordinate of the ordinary depth observation. -/
@[expose] noncomputable def ordinaryFillingPathLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D p K : ℕ) :
    ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ)) :=
  (ordinaryBinaryDepthObservationLaw hq D p K).map Prod.fst

/-- Forget the unit coordinate of the pointed depth observation. -/
@[expose] noncomputable def pointedFillingPathLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D p K : ℕ) :
    ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ)) :=
  (pointedBinaryDepthObservationLaw hq D p K).map Prod.fst

private theorem map_pointed_observationLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) (hp : 0 < p) :
    ((pointedBoltzmannLaw q p).map PMap.map).map
      (fun u => (sampledFillingPath θ D p K u, ())) =
      (pointedBinaryDepthObservationLaw hq D p K : Measure _) := by
  have hm : Measurable PMap.map := fun _ _ => trivial
  rw [Measure.map_map ((measurable_sampledFillingPath θ D p K).prodMk measurable_const) hm]
  unfold pointedBinaryDepthObservationLaw
  simp only [max_eq_left (show 1 ≤ p from hp), toMeasure_jointLaw]
  apply Measure.map_congr
  filter_upwards [ae_pointedBoltzmann_finiteDart q p] with u hu
  let : Finite u.map.Dart := hu
  exact Prod.ext (sampledFillingPath_eq_of_finite θ D p K u.map) rfl

/-- The conditional filling laws give the depth kernels in either channel. -/
theorem map_fillingMapLaw_sampledFillingPath
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) (hp : 0 < p) (bit : Bool) :
    (fillingMapLaw q p bit).map (sampledFillingPath θ D p K) =
      (if bit then (pointedFillingPathLaw hq D p K : Measure _) else ordinaryFillingPathLaw hq D p K) := by
  let S := sampledFillingPath θ D p K
  let F (u : BMap) := (S u, ())
  have hF : Measurable F := (measurable_sampledFillingPath θ D p K).prodMk measurable_const
  have hpush : ∀ M : Measure BMap, M.map S = (M.map F).map Prod.fst := by
    intro M
    rw [Measure.map_map measurable_fst hF]
    rfl
  cases bit
  · rw [show fillingMapLaw q p false = boltzmannLaw q p from rfl, hpush]
    have h := (measurePreserving_sampledMarkedPath_ordinaryBinaryDepthObservationLaw hq D p K hp).map_eq
    rw [Measure.map_map ((measurable_sampledMarkedPath θ p D).prodMk measurable_const)
      (measurable_finiteRetainedMarkedReadout p K)] at h
    change (boltzmannLaw q p).map F = _ at h
    rw [h]
    exact (ProbabilityMeasure.toMeasure_map _).symm
  · rw [show fillingMapLaw q p true = (pointedBoltzmannLaw q p).map PMap.map from rfl, hpush,
      map_pointed_observationLaw hq D p K hp]
    exact (ProbabilityMeasure.toMeasure_map _).symm

private theorem lintegral_fillingMapLaw_pair
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D K : ℕ) {p : Bool → ℕ} (hp : ∀ b, 0 < p b) (i : Option Bool)
    {f : RestartPathPair D → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : BMap × BMap, f (sampledFillingPath θ D (p false) K z.1,
      sampledFillingPath θ D (p true) K z.2) ∂
      ((fillingMapLaw q (p false) (i = some false)).prod
        (fillingMapLaw q (p true) (i = some true)))) =
      ∫⁻ z, f z ∂(siblingPair (fun b => ordinaryFillingPathLaw hq D (p b) K)
        (fun b => pointedFillingPathLaw hq D (p b) K) i : Measure (RestartPathPair D)) := by
  let μ := fillingMapLaw q (p false) (i = some false)
  let ν := fillingMapLaw q (p true) (i = some true)
  have hpν : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (fillingMapLaw q (p true) (decide (i = some true)))
    by_cases h : i = some true
    · simp only [h, decide_true, fillingMapLaw, ite_true]
      let : IsProbabilityMeasure (pointedBoltzmannLaw q (p true)) :=
        N12.pointedBoltzmannLaw_prob q (hp true) (P63.partWpt_pos hq (hp true))
          (P63.partWpt_ne_top hq (hp true)).lt_top
      exact (Measure.isProbabilityMeasure_map_iff (show AEMeasurable PMap.map _ from (show Measurable PMap.map from fun _ _ => trivial).aemeasurable)).mpr inferInstance
    · simp only [h, decide_false, fillingMapLaw, Bool.false_eq_true, ite_false]
      exact P64.isProbabilityMeasure_boltzmannLaw hq (hp true)
  let U := sampledFillingPath θ D (p false) K
  let V := sampledFillingPath θ D (p true) K
  have hU : Measurable U := measurable_sampledFillingPath ..
  have hV : Measurable V := measurable_sampledFillingPath ..
  have H (b : Bool) :=
    map_fillingMapLaw_sampledFillingPath hq D (p b) K (hp b) (decide (i = some b))
  have lift (b : Bool) :
      ((if i = some b then pointedFillingPathLaw hq D (p b) K else ordinaryFillingPathLaw hq D (p b) K) :
        ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ))).toMeasure =
      if decide (i = some b) then (pointedFillingPathLaw hq D (p b) K : Measure _)
        else ordinaryFillingPathLaw hq D (p b) K := by
    by_cases h : i = some b <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  unfold siblingPair
  rw [ProbabilityMeasure.toMeasure_prod, lift false, lift true, ← H false, ← H true]
  change _ = ∫⁻ z, f z ∂(μ.map U).prod (ν.map V)
  rw [Measure.map_prod_map μ ν hU hV, lintegral_map hf (hU.prodMap hV)]
  rfl

/-- A common stopped history for the parent readout and all volume
coefficients. The inactive observation reads the whole cutoff path. -/
structure MapRestartMixture {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ K D : ℕ) where
  active : Set BMap
  parent : BMap → StoppedRestartParent
  perimeter : Bool → BMap → ℕ
  weight : BMap → Option Bool → ℝ≥0∞
  measurable_active : MeasurableSet active
  measurable_parent : Measurable parent
  measurable_perimeter : ∀ b, Measurable (perimeter b)
  aemeasurable_weight : ∀ i, AEMeasurable (fun u => weight u i) (boltzmannLaw q ℓ)
  active_iff : ∀ u [Finite u.Dart], u.perimeter = 2 * ℓ →
    (u ∈ active ↔ ∃ n j, CutoffSiblingStop K [] u n j)
  active_readout : ∀ u [Finite u.Dart], u ∈ active →
    CutoffCodeReadout q γ θ ℓ K u (fun b => perimeter b u) (parent u) (weight u)
  inactive_weight : ∀ u, u ∉ active →
    weight u none = cutoffHaltAreaDensity q γ ℓ K u ∧ ∀ b, weight u (some b) = 0
  test : ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ z : CadlagPath (cutoffAddresses (D + 1) → ℝ) × Unit, f z.1
      ∂(pointedBinaryDepthObservationLaw hq (D + 1) ℓ K : Measure _)) =
      ∫⁻ u, ∑ i, weight u i * ∫⁻ z : RestartPathPair D,
        f (if u ∈ active then joinedRestartPath θ D (parent u, z.1, z.2)
            else sampledFillingPath θ (D + 1) ℓ K u)
        ∂(siblingPair (fun b => ordinaryFillingPathLaw hq D (perimeter b u) K)
          (fun b => pointedFillingPathLaw hq D (perimeter b u) K) i : Measure _) ∂boltzmannLaw q ℓ

set_option maxHeartbeats 800000 in
/-- Identify the pointed test on the common active and halted map
histories. All three weights and the parent path are physically realized. -/
theorem nonempty_mapRestartMixture
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (K D : ℕ) : Nonempty (MapRestartMixture hq ℓ K D) := by
  let C := CutoffCode K ℓ
  obtain ⟨H, hH, hcode, hstop⟩ := exists_measurable_finiteStopCylinder_code
    (ℓ := ℓ) (isFiniteHistoryStop_cutoffSiblingStop K [])
  obtain ⟨p, P, v, hgeom, htest⟩ := exists_pointed_active_cutoffCode_mixture hq hℓ K D H hH hcode
  let A : Set BMap := {u | H u ≠ Sum.inl ()}
  let P' (u : BMap) : StoppedRestartParent :=
    (H u).elim (fun _ => (false, 0, fun _ => 0, ⟨0, IsCadlag.const⟩)) P
  let p' (b : Bool) (u : BMap) : ℕ := (H u).elim (fun _ => 1) (fun E => p E b)
  let v' (u : BMap) (i : Option Bool) : ℝ≥0∞ :=
    if u ∈ A then (H u).elim (fun _ => 0) (fun E => v E i)
    else if i = none then cutoffHaltAreaDensity q γ ℓ K u else 0
  let : MeasurableSingletonClass (Unit ⊕ C) :=
    ⟨fun i => measurableSet_sum_iff.mpr (by cases i <;> simp)⟩
  let : DiscreteMeasurableSpace (Unit ⊕ C) :=
    ⟨fun _ => (Set.to_countable _).measurableSet⟩
  have hA : MeasurableSet A := (hH (t := {Sum.inl ()}) MeasurableSet.of_discrete).compl
  have hC (u : BMap) (E : C) (h : H u = Sum.inr E) : u ∈ A := fun hn => Sum.inr_ne_inl (h.symm.trans hn)
  refine ⟨⟨A, P', p', v', hA, Measurable.of_discrete.comp hH,
    fun _ => Measurable.of_discrete.comp hH, ?_, fun _ _ hp => hstop _ hp, ?_, ?_, ?_⟩⟩
  · intro i
    let L (u : BMap) := (H u).elim (fun _ => 0) (fun E => v E i)
    let R (u : BMap) := if i = none then cutoffHaltAreaDensity q γ ℓ K u else 0
    have hL : Measurable L := Measurable.of_discrete.comp hH
    have hR : AEMeasurable R (boltzmannLaw q ℓ) := by
      by_cases hi : i = none
      · simpa only [R, hi, ite_true] using aemeasurable_cutoffHaltAreaDensity q γ ℓ K
      · simp only [R, hi, ite_false]
        exact aemeasurable_const
    refine ⟨A.piecewise L (hR.mk R), hL.piecewise hA hR.measurable_mk, ?_⟩
    filter_upwards [hR.ae_eq_mk] with u hu
    change (if u ∈ A then L u else R u) = (if u ∈ A then L u else hR.mk R u)
    rw [hu]
  · intro u hu h
    cases hH' : H u with
    | inl z =>
      cases z
      exact (h hH').elim
    | inr E =>
      simpa only [P', p', v', hH', Sum.elim_inr, ite_eq_left h] using hgeom E u ((hcode u E).mp hH')
  · intro u hu
    simp only [v', hu, ite_false, ite_true, Option.some_ne_none, and_self, implies_true]
  · intro f hf
    let μ := boltzmannLaw q ℓ
    let ν := (pointedBoltzmannLaw q ℓ).map PMap.map
    let X := sampledFillingPath θ (D + 1) ℓ K
    have hν : ν ≪ μ := by
      dsimp only [ν, μ]
      rw [map_pointed_eq_withDensity_volume hq hℓ]
      exact withDensity_absolutelyContinuous _ _
    have hF : Measurable (f ∘ X) := hf.comp (measurable_sampledFillingPath ..)
    let G (E : C) (i : Option Bool) :=
      ∫⁻ z : RestartPathPair D, f (joinedRestartPath θ D (P E, z.1, z.2))
        ∂(siblingPair (fun b => ordinaryFillingPathLaw hq D (p E b) K)
          (fun b => pointedFillingPathLaw hq D (p E b) K) i : Measure _)
    let W (u : BMap) := (H u).elim (fun _ => 0)
      (fun E => v E none * G E none + v E (some false) * G E (some false) +
        v E (some true) * G E (some true))
    have hW : Measurable W := Measurable.of_discrete.comp hH
    have hactive : (∫⁻ u in A, f (X u) ∂ν) = ∫⁻ u, W u ∂μ := by
      refine (htest f hf).trans (lintegral_congr fun u => ?_)
      cases h : H u with
      | inl z => simp only [W, h, Sum.elim_inl]
      | inr E =>
        simp only [W, h, Sum.elim_inr]
        have hp (b : Bool) : 0 < p E b := by
          obtain ⟨m, hm, n, j, _, _, he⟩ := E.property
          let : Finite m.Dart := hm
          have hmem : m ∈ E.val := by rw [he]; exact same_refl _
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbig, _⟩ := hgeom E m hmem
          exact Nat.zero_lt_of_lt (hbig b).1
        have hJ : Measurable (fun z : RestartPathPair D => f (joinedRestartPath θ D (P E, z.1, z.2))) :=
          hf.comp ((measurable_joinedRestartPath θ D).comp (measurable_const.prodMk measurable_id))
        have Heq (i : Option Bool) := lintegral_fillingMapLaw_pair hq D K hp i hJ
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg (v E none * ·) (Heq none))
            (congrArg (v E (some false) * ·) (Heq (some false))))
          (congrArg (v E (some true) * ·) (Heq (some true)))
    have hinactive : (∫⁻ u in Aᶜ, f (X u) ∂ν) =
        ∫⁻ u in Aᶜ, cutoffHaltAreaDensity q γ ℓ K u * f (X u) ∂μ := by
      have hh := setLIntegral_pointed_cutoffCode_inactive hq hℓ hH hcode hf
      have hset : Aᶜ = {u | H u = Sum.inl ()} := by ext u; simp [A]
      have hleft : ∀ᵐ u ∂ν.restrict Aᶜ, f (X u) = f (CadlagPath.ofFun
          (fun t (a : cutoffAddresses (D + 1)) => retainedLabelPathAt θ K ℓ u t a.val)) := by
        apply ae_restrict_of_ae
        filter_upwards [hν.ae_le (P64.ae_finiteDart_boltzmannLaw q ℓ)] with u hu
        let : Finite u.Dart := hu
        exact congrArg f (sampledFillingPath_eq_of_finite ..)
      have hright : ∀ᵐ u ∂μ.restrict Aᶜ, X u = CadlagPath.ofFun
          (fun t (a : cutoffAddresses (D + 1)) => retainedLabelPathAt θ K ℓ u t a.val) := by
        apply ae_restrict_of_ae
        filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
        let : Finite u.Dart := hu
        exact sampledFillingPath_eq_of_finite ..
      rw [lintegral_congr_ae hleft, hset, hh, ← hset]
      exact lintegral_congr_ae (hright.mono fun u h => by dsimp only; rw [h])
    calc
      _ = ∫⁻ u, f (X u) ∂ν := by
        rw [← map_pointed_observationLaw hq (D + 1) ℓ K hℓ]
        exact lintegral_map (hf.comp measurable_fst)
          ((measurable_sampledFillingPath θ (D + 1) ℓ K).prodMk measurable_const)
      _ = (∫⁻ u in A, f (X u) ∂ν) + ∫⁻ u in Aᶜ, f (X u) ∂ν := by
        rw [← lintegral_union hA.compl disjoint_compl_right, union_compl_self, Measure.restrict_univ]
      _ = _ := by
        rw [hactive, hinactive, ← lintegral_indicator hA.compl, ← lintegral_add_left hW]
        apply lintegral_congr
        intro u
        cases h : H u with
        | inl z =>
          cases z
          have hn : u ∉ A := fun Hn => Hn h
          rw [indicator_of_mem (show u ∈ Aᶜ from hn)]
          simp only [W, h, Sum.elim_inl, zero_add, v', hn, ite_false, Fintype.sum_option,
            Fintype.sum_bool, Option.some_ne_none, ite_true, zero_mul, add_zero, lintegral_const,
            measure_univ, mul_one]
          rfl
        | inr E =>
          have ha := hC u E h
          rw [indicator_of_notMem (show u ∉ Aᶜ from not_not_intro ha)]
          simp only [W, h, Sum.elim_inr, add_zero, v', ha, ite_true, P', p', Fintype.sum_option,
            Fintype.sum_bool, add_assoc]
          change v E none * G E none + (v E (some false) * G E (some false) + v E (some true) * G E (some true)) =
            v E none * G E none + (v E (some true) * G E (some true) + v E (some false) * G E (some false))
          ac_rfl

end GrowthFragmentationMartingales.T68P
