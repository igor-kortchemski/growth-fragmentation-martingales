/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.MapRestartLaws

/-!
Transport the exact pointed map mixture to any ordinary coupling.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68R

set_option maxHeartbeats 600000 in
theorem MapRestartMixture.measure_apply_on_coupling
    {q : ℕ → NNReal} {c γ θ : ℝ} {hq : IsWeightClass q c γ θ} {ℓ K D : ℕ}
    (C : MapRestartMixture hq ℓ K D) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {m : W → BMap} (hm : MeasurePreserving m μ (boltzmannLaw q ℓ))
    {S : Set (CadlagPath (cutoffAddresses (D + 1) → ℝ))} (hS : MeasurableSet S) :
    (pointedFillingPathLaw hq (D + 1) ℓ K : Measure _) S =
      ∑ i, ∫⁻ w, C.weight (m w) i *
        ((siblingPair (fun b => ordinaryFillingPathLaw hq D (C.perimeter b (m w)) K)
          (fun b => pointedFillingPathLaw hq D (C.perimeter b (m w)) K) i).map
          (fun z : RestartPathPair D =>
            if m w ∈ C.active then joinedRestartPath θ D (C.parent (m w), z.1, z.2)
            else sampledFillingPath θ (D + 1) ℓ K (m w)) : Measure _) S ∂μ := by
  let M := boltzmannLaw q ℓ
  let E := RestartPathPair D
  let F (u : BMap) (z : E) :=
    if u ∈ C.active then joinedRestartPath θ D (C.parent u, z.1, z.2)
    else sampledFillingPath θ (D + 1) ℓ K u
  let Q (u : BMap) (i : Option Bool) :=
    siblingPair (fun b => ordinaryFillingPathLaw hq D (C.perimeter b u) K)
      (fun b => pointedFillingPathLaw hq D (C.perimeter b u) K) i
  have hF : Measurable (fun z : BMap × E => F z.1 z.2) :=
    ((measurable_joinedRestartPath θ D).comp
      ((C.measurable_parent.comp measurable_fst).prodMk measurable_snd)).ite
      (measurable_fst C.measurable_active) ((measurable_sampledFillingPath ..).comp measurable_fst)
  have hFu (u : BMap) : Measurable (F u) := hF.comp (measurable_const.prodMk measurable_id)
  let f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  have htest (u : BMap) (i : Option Bool) :
      ((Q u i).map (F u) : Measure _) S =
        ∫⁻ z, f (F u z) ∂(Q u i : Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map, ← lintegral_map hf (hFu u)]
    exact (lintegral_indicator_one hS).symm
  have hmeas (i : Option Bool) : Measurable (fun u => ((Q u i).map (F u) : Measure _) S) := by
    have H (u : BMap) : ((Q u i).map (F u) : Measure _) S = (Q u i : Measure E) {z | F u z ∈ S} := by
      exact Measure.map_apply (hFu u) hS
    simp_rw [H]
    let J (v : BMap × (ℕ × ℕ)) :=
      (siblingPair (fun b => ordinaryFillingPathLaw hq D (if b then v.2.2 else v.2.1) K)
        (fun b => pointedFillingPathLaw hq D (if b then v.2.2 else v.2.1) K) i : Measure E)
        {z | F v.1 z ∈ S}
    have hJ : Measurable J := by
      apply measurable_from_prod_countable_left
      intro v
      let K' : Measure E :=
        (siblingPair (fun b => ordinaryFillingPathLaw hq D (if b then v.2 else v.1) K)
          (fun b => pointedFillingPathLaw hq D (if b then v.2 else v.1) K) i : Measure E)
      change Measurable (fun u : BMap => K' {z | F u z ∈ S})
      exact measurable_measure_prodMk_left (ν := K') (hF hS)
    -- Prove the identification explicitly, by cases on the Boolean, rather than through a
    -- definitional unfolding, which is very costly for the kernel.
    have hQ (u : BMap) : (Q u i : Measure E) =
        (siblingPair
          (fun b => ordinaryFillingPathLaw hq D
            (if b then C.perimeter true u else C.perimeter false u) K)
          (fun b => pointedFillingPathLaw hq D
            (if b then C.perimeter true u else C.perimeter false u) K) i : Measure E) := by
      have h (b : Bool) : C.perimeter b u =
          (if b then C.perimeter true u else C.perimeter false u) := by
        cases b <;> rfl
      simp only [Q, ← h]
    have hfun : (fun u => (Q u i : Measure E) {z | F u z ∈ S}) =
        J ∘ fun u => (u, C.perimeter false u, C.perimeter true u) := by
      funext u
      rw [Function.comp_apply, hQ u]
    rw [hfun]
    exact hJ.comp (measurable_id.prodMk ((C.measurable_perimeter false).prodMk (C.measurable_perimeter true)))
  have hW (i : Option Bool) : AEMeasurable (fun u => C.weight u i * ((Q u i).map (F u) : Measure _) S) M :=
    (C.aemeasurable_weight i).mul (hmeas i).aemeasurable
  calc
    _ = ∫⁻ z : CadlagPath (cutoffAddresses (D + 1) → ℝ) × Unit, f z.1
        ∂(pointedBinaryDepthObservationLaw hq (D + 1) ℓ K : Measure _) := by
      rw [pointedFillingPathLaw, ProbabilityMeasure.toMeasure_map, ← lintegral_indicator_one hS]
      exact lintegral_map hf measurable_fst
    _ = ∫⁻ u, ∑ i, C.weight u i * ∫⁻ z, f (F u z) ∂(Q u i : Measure E) ∂M :=
      C.test f hf
    _ = ∑ i, ∫⁻ u, C.weight u i * ((Q u i).map (F u) : Measure _) S ∂M := by
      simp_rw [← htest]
      exact lintegral_finsetSum' _ fun i _ => hW i
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : μ.map m = M := hm.map_eq
      rw [← he]
      exact lintegral_map' (he.symm ▸ hW i) hm.measurable.aemeasurable

end GrowthFragmentationMartingales.T68P
