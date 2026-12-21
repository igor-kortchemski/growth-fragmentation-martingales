/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.FrozenKernel

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- Distinct sampled contours can be assigned distinct slots in the frontier. -/
theorem exists_getElem_embedding {I A : Type*} (L : List A) (b : I ↪ A)
    (hb : ∀ i, b i ∈ L) :
    ∃ e : I ↪ Fin L.length, ∀ i, L[e i] = b i := by
  have hh (i : I) : ∃ j : Fin L.length, L[j] = b i := by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hb i)
    exact ⟨⟨i, hi⟩, he⟩
  choose e he using hh
  exact ⟨⟨e, fun i j h => b.injective ((he i).symm.trans (h ▸ he j))⟩, he⟩

theorem weightedVolumeLaw_map_mul {I : Type*} [Fintype I] (a b : I → ℝ)
    (P : I → ProbabilityMeasure ℝ) :
    weightedVolumeLaw a (fun i => (P i).map (fun v => b i * v)) =
      weightedVolumeLaw (fun i => a i * b i) P := by
  apply ProbabilityMeasure.toMeasure_injective
  let f (z : I → ℝ) (i : I) := b i * z i
  let g (z : I → ℝ) := ∑ i, a i * z i
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hm (i : I) : Measurable (fun v : ℝ => b i * v) := by fun_prop
  let τ (i : I) : Measure ℝ := ((P i).map (fun v => b i * v) : Measure ℝ)
  let (i : I) : SigmaFinite (((P i : Measure ℝ)).map fun v => b i * v) :=
    inferInstanceAs (SigmaFinite (τ i))
  have hp : (Measure.pi (fun i => (P i : Measure ℝ))).map f = Measure.pi τ :=
    Measure.pi_map_pi (fun i => (hm i).aemeasurable)
  change (Measure.pi τ).map g =
    (Measure.pi (fun i => (P i : Measure ℝ))).map (fun z : I → ℝ => ∑ i, (a i * b i) * z i)
  rw [← hp, Measure.map_map hg hf]
  congr 1
  funext z
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- Zero coefficients can be removed from a finite sum of independent marks. -/
theorem weightedVolumeLaw_eq_subtype_of_zero {I : Type*} [Fintype I] (S : Set I)
    [DecidablePred (· ∈ S)] (a : I → ℝ) (P : I → ProbabilityMeasure ℝ)
    (h : ∀ i ∉ S, a i = 0) :
    weightedVolumeLaw a P =
      weightedVolumeLaw (fun j : S => a j.val) (fun j : S => P j.val) := by
  classical
  let e : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let g (v : S → ℝ) := ∑ i, a i.val * v i
  let f (v : I → ℝ) (i : S) := v i.val
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun i => (P i : Measure ℝ))).map (fun v : I → ℝ => ∑ i, a i * v i) =
    (Measure.pi (fun i : S => (P i.val : Measure ℝ))).map g
  have he : (Measure.pi (fun i => (P i : Measure ℝ))).map f =
      Measure.pi (fun i : S => (P i.val : Measure ℝ)) :=
    pi_map_embedding e (fun i => (P i : Measure ℝ))
  rw [← he, Measure.map_map hg hf]
  congr 1
  funext z
  change _ = ∑ i : S, a i.val * z i.val
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun _ => by simp)
    (fun i => a i * z i)]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni =>
    mul_eq_zero_of_left (h i (by simpa using hni)) _).symm

theorem measurable_weightedVolumeLaw_tail {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (a : Ω → I → ℝ) (ha : ∀ i, Measurable fun w => a w i)
    (P : I → ProbabilityMeasure ℝ) (r : ℝ) :
    Measurable (fun w => (weightedVolumeLaw (a w) P : Measure ℝ) (Ioi r)) := by
  let η := Measure.pi (fun i => (P i : Measure ℝ))
  let f (z : Ω × (I → ℝ)) := ∑ j, a z.1 j * z.2 j
  have hf : Measurable f := Finset.measurable_sum _ fun j _ =>
    ((ha j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  let g (z : Ω × (I → ℝ)) : ℝ≥0∞ :=
    ((Ioi r).indicator (fun _ => 1)) (f z)
  have hg : Measurable g := (measurable_const.indicator measurableSet_Ioi).comp hf
  have hm := hg.lintegral_prod_right' (ν := η)
  convert hm using 1
  funext w
  have hf' : Measurable (fun v : I → ℝ => f (w, v)) := hf.comp (measurable_const.prodMk measurable_id)
  change (η.map (fun v => f (w, v))) (Ioi r) = ∫⁻ v, g (w, v) ∂η
  rw [Measure.map_apply hf' measurableSet_Ioi,
    ← lintegral_indicator_one (hf' measurableSet_Ioi)]
  apply lintegral_congr
  intro v
  by_cases hv : r < f (w, v) <;> simp [g, Set.indicator, hv]

end GrowthFragmentationMartingales.C67
