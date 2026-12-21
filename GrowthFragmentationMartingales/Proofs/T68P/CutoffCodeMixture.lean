/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSiblingJoin
public import GrowthFragmentationMartingales.Proofs.T68P.HaltSelector
public import GrowthFragmentationMartingales.Proofs.T68P.SplitWeightLimit

/-!
Sum the pointed conditional tests over the countable cutoff cylinders.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

private theorem setLIntegral_optionalCode_of_cylinder_tests
    {W E : Type*} [MeasurableSpace W] [Countable E]
    (μ ν : Measure W) (H : W → Unit ⊕ E) (f : W → ℝ≥0∞) (g : E → ℝ≥0∞)
    (hH : ∀ i, MeasurableSet {w | H w = Sum.inr i})
    (hE : ∀ i, (∫⁻ w in {w | H w = Sum.inr i}, f w ∂ν) =
      μ {w | H w = Sum.inr i} * g i) :
    (∫⁻ w in {w | H w ≠ Sum.inl ()}, f w ∂ν) =
      ∫⁻ w, (H w).elim (fun _ => 0) g ∂μ := by
  let S (i : E) := {w | H w = Sum.inr i}
  let A := {w | H w ≠ Sum.inl ()}
  let F (w : W) := (H w).elim (fun _ => 0) g
  have ha : A = ⋃ i, S i := by
    ext w
    simp only [A, S, mem_ofPred_eq, mem_iUnion]
    cases hw : H w with
    | inl z => cases z; simp
    | inr i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => Sum.inr_ne_inl⟩
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j hne => Set.disjoint_left.mpr
    fun w (hi : H w = Sum.inr i) (hj : H w = Sum.inr j) => hne (Sum.inr.inj (hi.symm.trans hj))
  have hf : A.indicator F = F := by
    funext w
    by_cases hw : w ∈ A
    · exact indicator_of_mem hw _
    · have h : H w = Sum.inl () := not_not.mp hw
      rw [indicator_of_notMem hw]
      simp only [F, h, Sum.elim_inl]
  have hA : MeasurableSet A := ha ▸ MeasurableSet.iUnion hH
  change (∫⁻ w in A, f w ∂ν) = ∫⁻ w, F w ∂μ
  rw [← hf, lintegral_indicator hA, ha, lintegral_iUnion hH hd, lintegral_iUnion hH hd]
  apply tsum_congr
  intro i
  rw [hE i]
  have hconst : (∫⁻ w in S i, F w ∂μ) = ∫⁻ _ in S i, g i ∂μ := by
    apply setLIntegral_congr_fun (hH i)
    intro w hw
    change H w = Sum.inr i at hw
    simp only [F, hw, Sum.elim_inr]
  rw [hconst, lintegral_const, Measure.restrict_apply_univ, mul_comm]

abbrev CutoffCode (K ℓ : ℕ) :=
  FiniteStopCylinder (cutoffLayerAlgorithm K) ℓ (CutoffSiblingStop K [])

/-- Physical readback of a certified cutoff code, with the three
coefficients realized on the same ambient map. -/
@[expose] def CutoffCodeReadout (q : ℕ → NNReal) (γ θ : ℝ) (ℓ K : ℕ)
    (m : BMap) (p : Bool → ℕ) (P : StoppedRestartParent) (d : Option Bool → ℝ≥0∞) : Prop :=
  ∃ (n j r : ℕ) (I : Bool ↪ Fin ((cutoffLayerAlgorithm K).explore m n).holes.length),
    let e := (cutoffLayerAlgorithm K).explore m n
    CutoffSiblingStop K [] m n j ∧
    r > 0 ∧ P.1 = true ∧ P.2.1 = Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)) ∧
    P.2.2.1 = (fun b => (p b : ℝ) / ℓ) ∧
    SiblingContinuationReadout K [] m r p ∧
    (∀ t, P.2.2.2 t = retainedLabelPathAt θ K ℓ m t []) ∧
    (∀ b, K < p b ∧ p b = e.holes[(I b).val].length / 2) ∧
    d none = splitOrdinaryWeight (q := q) (γ := γ) ℓ e (I false) (I true) ∧
    (∀ b, d (some b) = ENNReal.ofReal (fDown q γ (p b)) / ENNReal.ofReal (fDown q γ ℓ))

set_option maxHeartbeats 800000 in
/-- The selected active cylinders give the full integrated three-channel
law on the event that the cutoff history contains a certified restart. -/
theorem exists_pointed_active_cutoffCode_mixture
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (K D : ℕ)
    (H : BMap → Unit ⊕ CutoffCode K ℓ) (hH : Measurable H)
    (hcode : ∀ m [Finite m.Dart] (E : CutoffCode K ℓ), H m = Sum.inr E ↔ m ∈ E.val) :
    ∃ (perimeter : CutoffCode K ℓ → Bool → ℕ) (parent : CutoffCode K ℓ → StoppedRestartParent)
      (weight : CutoffCode K ℓ → Option Bool → ℝ≥0∞),
      (∀ E m [Finite m.Dart], m ∈ E.val →
        CutoffCodeReadout q γ θ ℓ K m (perimeter E) (parent E) (weight E)) ∧
      ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
        let G (E : CutoffCode K ℓ) (i : Option Bool) :=
          ∫⁻ z : BMap × BMap, f (joinedRestartPath θ D (parent E,
            sampledMarkedPath θ (perimeter E false) D (finiteRetainedMarkedReadout (perimeter E false) K z.1),
            sampledMarkedPath θ (perimeter E true) D (finiteRetainedMarkedReadout (perimeter E true) K z.2))) ∂
              ((fillingMapLaw q (perimeter E false) (i = some false)).prod
                (fillingMapLaw q (perimeter E true) (i = some true)))
        (∫⁻ w in {w | H w ≠ Sum.inl ()}, f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K w))
          ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
        ∫⁻ w, (H w).elim (fun _ => 0)
          (fun E => weight E none * G E none + weight E (some false) * G E (some false) +
            weight E (some true) * G E (some true)) ∂boltzmannLaw q ℓ := by
  let C := cutoffLayerAlgorithm K
  let μ := boltzmannLaw q ℓ
  let ν := (pointedBoltzmannLaw q ℓ).map PMap.map
  choose m hm n j hp hs he using fun E : CutoffCode K ℓ => E.property
  let (E : CutoffCode K ℓ) : Finite (m E).Dart := hm E
  let A (E : CutoffCode K ℓ) := C.explore (m E) (n E)
  choose r I hr hset hgeo hbig htest using fun E : CutoffCode K ℓ =>
    lintegral_joinedSiblingDepth_on_cutoffCylinder_with_geometry hq D hℓ (hp E) (hs E)
  let p (E : CutoffCode K ℓ) (b : Bool) := (A E).holes[I E b].length / 2
  let P (E : CutoffCode K ℓ) : StoppedRestartParent :=
    (true, Real.toNNReal ((r E : ℝ) / (ℓ : ℝ) ^ (θ - 1)), fun b => (p E b : ℝ) / ℓ,
      ⟨fun t => if ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ < r E then
          retainedLabelAt ℓ K ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ (m E) [] else 0,
        K4Clocks.isCadlag_natFloorPath _ (by positivity)
          (fun h => if h < r E then retainedLabelAt ℓ K h (m E) [] else 0)⟩)
  let v (E : CutoffCode K ℓ) (i : Fin (A E).holes.length) :=
    ENNReal.ofReal (fDown q γ ((A E).holes[i].length / 2)) / ENNReal.ofReal (fDown q γ ℓ)
  let d (E : CutoffCode K ℓ) (i : Option Bool) : ℝ≥0∞ :=
    match i with
    | none => splitOrdinaryWeight (q := q) (γ := γ) ℓ (A E) (I E false) (I E true)
    | some b => v E (I E b)
  have hphysical (E : CutoffCode K ℓ) (u : BMap) [Finite u.Dart] (hu : u ∈ E.val) :
      CutoffCodeReadout q γ θ ℓ K u (p E) (P E) (d E) := by
    have hu' : (C.explore (m E) (n E)).Same (C.explore u (n E)) := by
      rw [he E] at hu
      exact hu
    have hsu := ((isFiniteHistoryStop_cutoffSiblingStop K []).invariant hu').mp (hs E)
    obtain ⟨J, hIJ, hJ, hroot⟩ := cutoffSibling_geometry_of_same (ℓ := ℓ) hu' (hset E) (I E) (hgeo E)
    obtain ⟨n', j', hG⟩ := exists_fullSiblingStop_of_cutoff hsu
    let B := C.explore u (n E)
    have hmass (b : Bool) : p E b = B.holes[(J b).val].length / 2 :=
      congrArg (· / 2) (hJ b).2.1.symm
    have hread := siblingContinuationReadout_of_cutoff_geometry hG hsu (r E) J
      (fun b => ⟨(hJ b).1, (hJ b).2.2⟩)
    have hread' : SiblingContinuationReadout K [] u (r E) (p E) :=
      (funext hmass).symm ▸ hread
    refine ⟨n E, j E, r E, J, hsu, hr E, rfl, rfl, rfl, hread', ?_,
      fun b => ⟨hbig E b, hmass b⟩, ?_, fun _ => rfl⟩
    · intro t
      let k := ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
      change (if k < r E then retainedLabelAt ℓ K k (m E) [] else 0) = retainedLabelAt ℓ K k u []
      by_cases hk : k < r E
      · rw [ite_eq_left hk, hroot k hk]
      · rw [ite_eq_right hk, retainedLabelAt_parent_after_siblingContinuation hread' (le_of_not_gt hk)]
    · obtain ⟨f, hf⟩ := hu'
      change splitOrdinaryWeight (q := q) (γ := γ) ℓ (A E) (I E false) (I E true) = _
      exact splitOrdinaryWeight_eq_of_historyIso ℓ hf
        (valid_of_edgeReachable (perimeter_pos (m E)) (explore_reachable C (m E) (n E)))
        _ _ _ _ (hIJ false) (hIJ true)
  refine ⟨p, P, d, hphysical, fun f hf => ?_⟩
  intro G
  let F (w : BMap) := f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K w))
  let T (E : CutoffCode K ℓ) := d E none * G E none + d E (some false) * G E (some false) +
    d E (some true) * G E (some true)
  apply setLIntegral_optionalCode_of_cylinder_tests μ ν H F T
    (fun E => by
      change MeasurableSet (H ⁻¹' ({Sum.inr E} : Set (Unit ⊕ CutoffCode K ℓ)))
      apply hH
      have h : MeasurableSet ((Sum.inr : CutoffCode K ℓ → Unit ⊕ CutoffCode K ℓ) '' ({E} : Set (CutoffCode K ℓ))) :=
        (MeasurableSet.singleton E).inr_image
      simpa only [Set.image_singleton] using h)
  intro E
  have hAE : {w | H w = Sum.inr E} =ᵐ[μ] E.val := by
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm
    let : Finite m.Dart := hm
    exact propext ((hcode m E))
  have hν : ν ≪ μ := by
    dsimp only [ν, μ]
    rw [map_pointed_eq_withDensity_volume hq hℓ]
    exact withDensity_absolutelyContinuous _ _
  rw [setLIntegral_congr (hν.ae_le hAE), measure_congr hAE, he E]
  have h₀ : decide ((none : Option Bool) = some false) = false := by decide
  have h₁ : decide ((none : Option Bool) = some true) = false := by decide
  simpa only [F, μ, ν, T, d, splitOrdinaryWeight, G, p, P, v, A, C, h₀, h₁,
    Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, decide_false, decide_true] using htest E f hf

end GrowthFragmentationMartingales.T68P
