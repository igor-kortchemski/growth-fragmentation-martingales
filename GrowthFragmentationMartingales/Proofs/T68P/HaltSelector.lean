/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.HaltedProjection
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSibling

/-!
Include the selected cutoff code in the jointly tested observation at the first halt.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

private theorem eq_explore_of_next_none (A : EdgePeelingAlgorithm) {m : BMap} {i j : ℕ}
    (hi : A.next m (A.explore m i) = none) (hij : i ≤ j) :
    A.explore m j = A.explore m i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [EdgePeelingAlgorithm.explore, ih, hi]

theorem cutoffSiblingStop_before_halt {m : BMap} [Finite m.Dart] {K n j h : ℕ} {a : List Bool}
    (hs : CutoffSiblingStop K a m n j)
    (hh : FirstHalt (cutoffLayerAlgorithm K) m h) : n < h := by
  let C := cutoffLayerAlgorithm K
  by_contra! hle
  obtain ⟨_, _, H, _⟩ := exists_fullSplit_of_cutoffSibling hs
  obtain ⟨i, hi, _⟩ := H false
  let v := (C.explore m n).holes[i.val]
  have hv : v ∈ (C.explore m n).holes := List.getElem_mem i.isLt
  have hvh : v ∈ (C.explore m h).holes := by rwa [← eq_explore_of_next_none C hh.1 hle]
  exact (cutoff_lt_of_mem_retainedAddresses C m K n hi).not_ge
    ((cutoffLayerAlgorithm_none_iff (explore_reachable C m _) K).mp hh.1 v hvh)

abbrev CutoffSiblingCode (K ℓ : ℕ) :=
  Unit ⊕ FiniteStopCylinder (cutoffLayerAlgorithm K) ℓ (CutoffSiblingStop K [])

theorem cutoffSiblingCode_eq_of_halt_same {K ℓ : ℕ} {H : BMap → CutoffSiblingCode K ℓ}
    (hH : ∀ u [Finite u.Dart] (E : FiniteStopCylinder (cutoffLayerAlgorithm K) ℓ
      (CutoffSiblingStop K [])), H u = Sum.inr E ↔ u ∈ E.val)
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {h : ℕ}
    (hh : FirstHalt (cutoffLayerAlgorithm K) m h)
    (hs : ((cutoffLayerAlgorithm K).explore m h).Same ((cutoffLayerAlgorithm K).explore u h)) :
    H m = H u := by
  let C := cutoffLayerAlgorithm K
  have hhu : FirstHalt C u h := (first_halt_iff_of_same hs).mp hh
  have hc : ∀ {w v : BMap} [Finite w.Dart] [Finite v.Dart],
      FirstHalt C w h → (C.explore w h).Same (C.explore v h) →
      ∀ E, H w = Sum.inr E → H v = Sum.inr E := by
    intro w v _ _ hw hv E he
    have hm := (hH w E).mp he
    obtain ⟨m', hm', n, j, _, hstop, hE⟩ := E.property
    let : Finite m'.Dart := hm'
    rw [hE] at hm
    have hsw := ((isFiniteHistoryStop_cutoffSiblingStop K []).invariant hm).mp hstop
    have hn := cutoffSiblingStop_before_halt hsw hw
    have hp := P64.explore_same_of_le C hn.le hv
    have F := valid_of_edgeReachable (perimeter_pos m') (explore_reachable C m' n)
    exact (hH v E).mpr (hE.symm ▸ same_trans F hm hp)
  cases hm : H m with
  | inl z =>
    cases z
    cases hu : H u with
    | inl z => cases z; rfl
    | inr E =>
      have F (b : BMap) := valid_of_edgeReachable (perimeter_pos b) (explore_reachable C b h)
      have He := hc hhu (same_symm (F m) (F u) hs) E hu
      exact (Sum.inl_ne_inr (hm.symm.trans He)).elim
  | inr E => exact (hc hh hs E hm).symm

/-- The area prediction at the common halt also gives the joint law of
the binary readout and the selected sibling code. This permits testing
the inactive or uncoded part by restricting this joint law. -/
theorem map_pointed_eq_map_cutoffHaltAreaDensity_with_code
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {K D : ℕ} {H : BMap → CutoffSiblingCode K ℓ} (hm : Measurable H)
    (hH : ∀ u [Finite u.Dart] (E : FiniteStopCylinder (cutoffLayerAlgorithm K) ℓ
      (CutoffSiblingStop K [])), H u = Sum.inr E ↔ u ∈ E.val) :
    let F (m : BMap) := (H m, CadlagPath.ofFun
      (fun t (a : cutoffAddresses D) => retainedLabelPathAt θ K ℓ m t a.val))
    (pointedBoltzmannLaw q ℓ).map (F ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (cutoffHaltAreaDensity q γ ℓ K)).map F := by
  intro F
  apply map_pointed_eq_map_cutoffHaltAreaDensity hq hℓ K F
  · apply hm.aemeasurable.prodMk
    apply AEPath.aemeasurable_ofFun
    apply aePath_retainedLabelPathAt_finite _ θ K
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m ⟨hm, hp⟩
    let _ := hm
    exact ⟨P63.finite_hasFiniteApproximants m, hp⟩
  · intro m u _ _ h hh hs
    apply Prod.ext (cutoffSiblingCode_eq_of_halt_same hH hh hs)
    apply congrArg CadlagPath.ofFun
    funext t a
    exact retainedLabelAt_eq_of_cutoff_halt_same hh hs ℓ _ a.val

/-- The part of the actual pointed law with no selected sibling code is
the stopped cutoff-area prediction testing the same inactive readout. -/
theorem setLIntegral_pointed_cutoffCode_inactive
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {K D : ℕ} {H : BMap → CutoffSiblingCode K ℓ} (hm : Measurable H)
    (hH : ∀ u [Finite u.Dart] (E : FiniteStopCylinder (cutoffLayerAlgorithm K) ℓ
      (CutoffSiblingStop K [])), H u = Sum.inr E ↔ u ∈ E.val)
    {f : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    let F (m : BMap) := CadlagPath.ofFun
      (fun t (a : cutoffAddresses D) => retainedLabelPathAt θ K ℓ m t a.val)
    (∫⁻ m in {m | H m = Sum.inl ()}, f (F m) ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
      ∫⁻ m in {m | H m = Sum.inl ()}, cutoffHaltAreaDensity q γ ℓ K m * f (F m) ∂boltzmannLaw q ℓ := by
  intro F
  let μ := boltzmannLaw q ℓ
  let ν := (pointedBoltzmannLaw q ℓ).map PMap.map
  let d := cutoffHaltAreaDensity q γ ℓ K
  let G (m : BMap) := (H m, F m)
  let A : Set (CutoffSiblingCode K ℓ × CadlagPath (cutoffAddresses D → ℝ)) :=
    {z | z.1 = Sum.inl ()}
  let B := {m | H m = Sum.inl ()}
  let T := A.indicator (f ∘ Prod.snd)
  have hS : MeasurableSet ({Sum.inl ()} : Set (CutoffSiblingCode K ℓ)) := by
    have Hs : MeasurableSet ((Sum.inl : Unit → CutoffSiblingCode K ℓ) '' ({()} : Set Unit)) :=
      (MeasurableSet.singleton ()).inl_image
    simpa only [Set.image_singleton] using Hs
  have hA : MeasurableSet A := measurable_fst hS
  have hB : MeasurableSet B := hm hS
  have hT : Measurable T := (hf.comp measurable_snd).indicator hA
  have hν : ν ≪ μ := by
    dsimp only [ν, μ]
    rw [map_pointed_eq_withDensity_volume hq hℓ]
    exact withDensity_absolutelyContinuous _ _
  have hG : AEMeasurable G μ := by
    apply hm.aemeasurable.prodMk
    apply AEPath.aemeasurable_ofFun
    apply aePath_retainedLabelPathAt_finite _ θ K
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m ⟨hm, hp⟩
    let _ := hm
    exact ⟨P63.finite_hasFiniteApproximants m, hp⟩
  have hd : AEMeasurable d μ := aemeasurable_cutoffHaltAreaDensity q γ ℓ K
  have hLaw := map_pointed_eq_map_cutoffHaltAreaDensity_with_code (D := D) hq hℓ hm hH
  have hPm : Measurable PMap.map := fun _ _ => trivial
  have hLaw' : ν.map G = (μ.withDensity d).map G := by
    rw [AEMeasurable.map_map_of_aemeasurable (hG.mono_ac hν) hPm.aemeasurable]
    exact hLaw
  have hleft : T ∘ G = B.indicator (fun m => f (F m)) := rfl
  calc
    _ = ∫⁻ z, T z ∂ν.map G := by
      rw [lintegral_map' hT.aemeasurable (hG.mono_ac hν), ← lintegral_indicator hB]
      exact lintegral_congr (fun w => congrFun hleft.symm w)
    _ = ∫⁻ m, d m * T (G m) ∂μ := by
      rw [hLaw', lintegral_map' hT.aemeasurable (hG.mono_ac (withDensity_absolutelyContinuous _ _))]
      exact lintegral_withDensity_eq_lintegral_mul₀ hd (hT.comp_aemeasurable hG)
    _ = _ := by
      rw [← lintegral_indicator hB]
      apply lintegral_congr
      intro m
      by_cases h : m ∈ B
      · rw [indicator_of_mem h]
        rw [show T (G m) = f (F m) by
          change (B.indicator (fun m => f (F m))) m = _
          exact indicator_of_mem h _]
      · rw [indicator_of_notMem h]
        rw [show T (G m) = 0 by
          change (B.indicator (fun m => f (F m))) m = _
          exact indicator_of_notMem h _, mul_zero]

end GrowthFragmentationMartingales.T68P
