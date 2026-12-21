/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.TriangleStopped
public import GrowthFragmentationMartingales.Proofs.C67.FrozenKernel
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleVolume

@[expose] public section

open MeasureTheory Set PlanarMapsGrowthFragmentations
open PeelingD2 Proposition3Finite Counting WithHoles
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- The inner volume inspected at an indexed hole of the reference history. -/
noncomputable def fillingInnerVolume (A : PeelingAlgorithm) (n i : ℕ) (U : Triangulation) : ℕ :=
  ((A.explore U n).holes[i]?).elim 0 U.volumeInside

theorem aemeasurable_triangle_innerVertices (p : ℕ) :
    AEMeasurable (fun T : Triangulation => T.innerVertices) (boltzmann p) := by
  apply aemeasurable_to_countable'
  intro k
  apply nullMeasurableSet_of_iso
  intro T U h hT
  obtain ⟨e⟩ := iso_mapIso h
  exact e.innerVertices.symm.trans hT

private theorem triangle_filling_innerVolume_joint_law (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    let H := A.explore T n
    let V (U : Triangulation) (i : Fin H.holes.length) := fillingInnerVolume A n i.val U
    let Q (i : Fin H.holes.length) :=
      (boltzmann H.holes[i].length).map (fun U : Triangulation => U.innerVertices)
    (AEMeasurable V ((boltzmann T.perimeter).restrict S)) ∧
      ((boltzmann T.perimeter).restrict S).map V =
        boltzmann T.perimeter S • Measure.pi Q := by
  classical
  intro S H V Q
  let μ := boltzmann T.perimeter
  let I := Fin H.holes.length
  let (i : I) : IsProbabilityMeasure (Q i) := by
    let : IsProbabilityMeasure (boltzmann H.holes[i].length) :=
      boltzmannProbability _ (List.length_pos_iff.mpr ((valid_of_reachable
        (explore_reachable A T n)).nonempty _ (List.getElem_mem i.isLt)))
    unfold Q
    infer_instance
  suffices h : ∀ k : I → ℕ, ∃ E : Set Triangulation, NullMeasurableSet E μ ∧
      ({U | V U = k} ∩ S) =ᵐ[μ] E ∧ μ E = μ S * ∏ j : I, Q j {k j} by
    have hS := nullMeasurableSet_history T.perimeter A T n
    have hm : AEMeasurable V (μ.restrict S) := by
      apply aemeasurable_to_countable'
      intro k
      obtain ⟨E, hE, he, _⟩ := h k
      apply (hE.mono Measure.restrict_le_self).congr
      apply (ae_restrict_iff'₀ hS).mpr
      filter_upwards [he] with U hU hUS
      exact propext ((Iff.of_eq hU.symm).trans ⟨And.left, fun hu => ⟨hu, hUS⟩⟩)
    refine ⟨hm, Measure.ext_of_singleton fun k => ?_⟩
    obtain ⟨E, _, he, hmass⟩ := h k
    rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _),
      Measure.restrict_apply₀' hS, Measure.smul_apply, smul_eq_mul,
      ← Set.univ_pi_singleton, Measure.pi_pi, Set.univ_pi_singleton]
    exact (measure_congr he).trans hmass
  intro k
  let B (j : ℕ) : Set Triangulation := if hj : j < H.holes.length then
    {U | Finite U.Dart ∧ U.perimeter = H.holes[j].length ∧ U.innerVertices = k ⟨j, hj⟩}
    else univ
  have hB (j : ℕ) : MeasurableSet (B j) := by
    unfold B
    split_ifs with hj
    · exact measurable_finite_event _ {U | U.innerVertices = k ⟨j, hj⟩} (by
        intro U W hU hw
        obtain ⟨e⟩ := iso_mapIso hU
        exact e.innerVertices.symm.trans hw)
    · exact MeasurableSet.univ
  have hmass : μ (fillingEvent A n H B) = μ S * ∏ j : I, Q j {k j} := by
    rw [(proposition3_finite reachableRegions A T n).2 B hB]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show Q j {k j} = _ from Measure.map_apply_of_aemeasurable
      (aemeasurable_triangle_innerVertices _) (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter H.holes[j].length] with U hU
    apply propext
    change (U ∈ B j) ↔ U.innerVertices = k j
    unfold B
    rw [dite_eq_left (show j.val < H.holes.length from j.isLt)]
    exact ⟨fun h => h.2.2, fun h => ⟨hU.1, hU.2, h⟩⟩
  have hev : {U | V U = k} ∩ S =ᵐ[μ] fillingEvent A n H B := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
    apply propext
    let hUreach := explore_reachable A U n
    constructor
    · rintro ⟨hk, hS⟩
      refine ⟨hS, ?_⟩
      intro i b hbi
      have hi' : i < (A.explore U n).holes.length := List.getElem?_eq_some_iff.mp hbi |>.1
      have hi : i < H.holes.length := (same_hole_count hS).symm ▸ hi'
      have hlen : b.length = H.holes[i].length := by
        change i < (A.explore T n).holes.length at hi
        have hlength := congrArg (fun l : List ℕ => l[i]?) (same_perimeters hS)
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hbi, Option.map_some,
          Option.some.injEq] at hlength
        exact hlength.symm
      obtain ⟨v, hfill, hper, hv, hfin, _⟩ :=
        exists_filling_unique reachableRegions hUreach (List.mem_iff_getElem?.mpr ⟨i, hbi⟩)
      have hval := congrFun hk (⟨i, hi⟩ : I)
      change fillingInnerVolume A n i U = _ at hval
      rw [fillingInnerVolume, hbi] at hval
      refine ⟨v, ?_, hfill⟩
      simp only [B, dite_eq_left hi, Set.mem_ofPred_eq]
      exact ⟨hfin hU.1, hper.trans hlen, hv.symm.trans hval⟩
    · rintro ⟨hS, hfill⟩
      refine ⟨?_, hS⟩
      funext i
      have hi : i.val < (A.explore U n).holes.length := (same_hole_count hS) ▸ i.isLt
      let b := (A.explore U n).holes[i.val]
      have hbi : (A.explore U n).holes[i.val]? = some b := List.getElem?_eq_getElem hi
      obtain ⟨v, hv, hfill⟩ := hfill i.val b hbi
      obtain ⟨R, hR⟩ := reachableRegions U _ hUreach
      have he := hR.encloses (valid_of_reachable hUreach).external (List.getElem_mem hi)
      change fillingInnerVolume A n i.val U = k i
      rw [fillingInnerVolume, hbi]
      apply (volumeInside_eq he hfill).trans
      unfold B at hv
      rw [dite_eq_left (show i.val < H.holes.length from i.isLt)] at hv
      exact hv.2.2
  exact ⟨fillingEvent A n H B, nullMeasurableSet_fillingEvent T.perimeter A T n B, hev, hmass⟩

/-- Conditional on an exploration history, the joint inner volume of
any selected triangulation fillings is dominated by that of the whole disk. -/
theorem triangle_selected_filling_volume_le (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) {g : ℕ → ℝ≥0∞} (hg : Monotone g)
    (J : Finset (Fin (A.explore T n).holes.length)) :
    let H := A.explore T n
    let S := {U | H.Same (A.explore U n)}
    let Q (i : Fin H.holes.length) :=
      (boltzmann H.holes[i].length).map (fun U : Triangulation => U.innerVertices)
    boltzmann T.perimeter S * (∫⁻ v, g (∑ i ∈ J, v i) ∂Measure.pi Q) ≤
      ∫⁻ U in S, g U.innerVertices ∂boltzmann T.perimeter := by
  intro H S Q
  let V (U : Triangulation) (i : Fin H.holes.length) := fillingInnerVolume A n i.val U
  have hV := triangle_filling_innerVolume_joint_law A T n
  let f (z : Fin H.holes.length → ℕ) := g (∑ i ∈ J, z i)
  have hf : Measurable f := measurable_of_countable f
  change _ * (∫⁻ z, f z ∂Measure.pi Q) ≤ _
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hV.2, lintegral_map' hf.aemeasurable hV.1]
  apply lintegral_mono_ae
  apply (ae_restrict_iff'₀ (nullMeasurableSet_history T.perimeter A T n)).mpr
  filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU hS
  let := hU.1
  have hu := explore_reachable A U n
  obtain ⟨R, hR⟩ := reachableRegions U _ hu
  let L := (A.explore U n).holes
  have hlen : L.length = H.holes.length := (same_hole_count hS).symm
  have hs : (L.map U.volumeInside).sum = ∑ i : Fin H.holes.length, V U i := by
    conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.sum_ofFn]
    calc
      _ = ∑ i : Fin H.holes.length, U.volumeInside (getElem L i.val (hlen.symm ▸ i.isLt)) :=
        (Fin.sum_congr' (fun j : Fin L.length => U.volumeInside (getElem L j.val j.isLt))
          hlen.symm).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val < L.length := hlen.symm ▸ i.isLt
        simp only [V, fillingInnerVolume, show (A.explore U n).holes[i.val]? = some L[i.val] from
          List.getElem?_eq_getElem hi, Option.elim_some]
  change g (∑ i ∈ J, V U i) ≤ g U.innerVertices
  apply hg
  rw [innerVertices_eq_add_sum hR (valid_of_reachable hu), ← show (L.map U.volumeInside).sum =
    ((A.explore U n).holes.map U.volumeInside).sum from rfl, hs]
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)

/-- Closed-fibre volume domination for the actual stopped triangulation
exploration, with all frozen contours included. -/
theorem triangle_closed_filling_volume_le (T : Triangulation) (n : ℕ)
    {g : ℕ → ℝ≥0∞} (hg : Monotone g) :
    ∃ (A : PeelingAlgorithm),
      (∀ U j, j ≤ n → A.explore U j = (triangleLargestPolicy.run U j).1) ∧
      let H := A.explore T n
      let S := {U | H.Same (A.explore U n)}
      let J : Finset (Fin H.holes.length) :=
        Finset.univ.filter (fun j => (triangleLargestPolicy.run T n).2 ≠ some j.val)
      let Q (i : Fin H.holes.length) :=
        (boltzmann H.holes[i].length).map (fun U : Triangulation => U.innerVertices)
      boltzmann T.perimeter S * (∫⁻ v, g (∑ i ∈ J, v i) ∂Measure.pi Q) ≤
        ∫⁻ U in S, g U.innerVertices ∂boltzmann T.perimeter := by
  classical
  obtain ⟨A, hA, _⟩ := StageB.LemmaE2.exists_algorithm_replay triangleLargestPolicy n
  exact ⟨A, hA, triangle_selected_filling_volume_le A T n hg _⟩

/-- A triangulation filling scaled by the volume denominator of the whole
disk. The value at perimeter zero is used for absent fillings. -/
noncomputable def scaledTriangleFilling (a : ℝ) (p : ℕ) : ProbabilityMeasure ℝ :=
  ⟨if 0 < p then (boltzmann p).map (fun U : Triangulation => (U.innerVertices : ℝ) / a)
    else Measure.dirac 0, by
    split_ifs with hp
    · let : IsProbabilityMeasure (boltzmann p) := boltzmannProbability p hp
      infer_instance
    · infer_instance⟩

theorem ae_nonneg_scaledTriangleFilling {a : ℝ} (ha : 0 ≤ a) (p : ℕ) :
    ∀ᵐ v ∂(scaledTriangleFilling a p : Measure ℝ), 0 ≤ v := by
  change ∀ᵐ v ∂(if 0 < p then (boltzmann p).map
    (fun U : Triangulation => (U.innerVertices : ℝ) / a) else Measure.dirac 0), 0 ≤ v
  split_ifs with hp
  · have hm := (measurable_of_countable (fun k : ℕ => (k : ℝ) / a)).comp_aemeasurable
      (aemeasurable_triangle_innerVertices p)
    exact (ae_map_iff hm measurableSet_Ici).mpr
      (ae_of_all _ fun _ => div_nonneg (Nat.cast_nonneg _) ha)
  · simp

/-- On an actual exploration fibre, the scaled selected filling sum has
its independent product law and is dominated in upper tails by the whole
triangulation volume. -/
theorem triangle_scaled_filling_tail_le (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ)
    (J : Finset (Fin (A.explore T n).holes.length)) :
    let H := A.explore T n
    let S := {U | H.Same (A.explore U n)}
    let Q (i : Fin H.holes.length) := scaledTriangleFilling a H.holes[i].length
    boltzmann T.perimeter S *
        (weightedVolumeLaw (fun i => if i ∈ J then 1 else 0) Q : Measure ℝ) (Ioi r) ≤
      ∫⁻ U in S, indicator (Ioi r) (fun _ => (1 : ℝ≥0∞)) ((U.innerVertices : ℝ) / a)
        ∂boltzmann T.perimeter := by
  classical
  intro H S Q
  let I := Fin H.holes.length
  let V (i : I) := (boltzmann H.holes[i].length).map (fun U : Triangulation => U.innerVertices)
  let f (k : ℕ) : ℝ := k / a
  let g (k : ℕ) : ℝ≥0∞ := indicator (Ioi r) (fun _ => 1) (f k)
  have hg : Monotone g := by
    intro k l hkl
    have hf : f k ≤ f l := div_le_div_of_nonneg_right (by exact_mod_cast hkl) ha
    by_cases h : r < f k
    · have h' := h.trans_le hf
      simp [g, h, h']
    · simp [g, h]
  have hQ (i : I) : (Q i : Measure ℝ) = (V i).map f := by
    have hp : 0 < H.holes[i].length := List.length_pos_iff.mpr
      ((valid_of_reachable (explore_reachable A T n)).nonempty _ (List.getElem_mem i.isLt))
    change (if 0 < H.holes[i].length then (boltzmann H.holes[i].length).map
      (fun U : Triangulation => (U.innerVertices : ℝ) / a) else Measure.dirac 0) = _
    rw [ite_eq_left hp]
    exact (AEMeasurable.map_map_of_aemeasurable
      ((measurable_of_countable f).aemeasurable)
      (aemeasurable_triangle_innerVertices _)).symm
  have he :
      (weightedVolumeLaw (fun i => if i ∈ J then 1 else 0) Q : Measure ℝ) (Ioi r) =
        ∫⁻ v, g (∑ i ∈ J, v i) ∂Measure.pi V := by
    let h (z : I → ℝ) := ∑ i, (if i ∈ J then 1 else 0) * z i
    have hm : Measurable h := by unfold h; fun_prop
    have hp : ∀ i, SigmaFinite ((V i).map f) := fun i => hQ i ▸ inferInstance
    let := hp
    change ((Measure.pi fun i => (Q i : Measure ℝ)).map h) (Ioi r) = _
    simp_rw [hQ]
    have hm' : Measurable (fun z : I → ℕ => fun i => f (z i)) :=
      measurable_pi_iff.mpr fun i => (measurable_of_countable f).comp (measurable_pi_apply i)
    rw [← Measure.pi_map_pi (fun _ => (measurable_of_countable f).aemeasurable),
      Measure.map_map hm hm', Measure.map_apply (hm.comp hm') measurableSet_Ioi,
      ← lintegral_indicator_one ((hm.comp hm') measurableSet_Ioi)]
    congr 1
    funext z
    have hf : h (fun i => f (z i)) = f (∑ i ∈ J, z i) := by
      simp only [h, f, Nat.cast_sum, Finset.sum_div]
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
    by_cases hz : r < h (fun i => f (z i)) <;>
      simp [g, ← hf, Set.indicator, Function.comp_def, hz]
  rw [he]
  exact triangle_selected_filling_volume_le A T n hg J

end GrowthFragmentationMartingales.C67
