/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.TrianglePerimeter
public import GrowthFragmentationMartingales.Proofs.C67.TriangleFillingVolume

@[expose] public section

open MeasureTheory Set PlanarMapsGrowthFragmentations
open PeelingD2 Proposition3Finite Counting RootStep WithHoles StatefulPeeling
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- All frontier perimeters of the stopped exploration, including the
remaining active perimeter if the path has yet to terminate. -/
noncomputable def triangleFrontierObservation (p n : ℕ) (T : Triangulation) : List ℕ :=
  finiteTriangleObservation p (fun U => (triangleLargestPolicy.run U n).1.holes.map List.length) T

theorem measurable_triangleFrontierObservation (p n : ℕ) :
    @Measurable Triangulation (List ℕ) inferInstance ⊤ (triangleFrontierObservation p n) := by
  let : MeasurableSpace (List ℕ) := ⊤
  apply measurable_finiteTriangleObservation
  intro T U h
  obtain ⟨e⟩ := iso_mapIso h
  exact same_perimeters ⟨_, (triangleLargestPolicy.run_iso e n).1⟩

/-- The sum of independent triangulation fillings given an ordered frontier. -/
noncomputable def triangleFrontierVolumeLaw (a : ℝ) (L : List ℕ) : ProbabilityMeasure ℝ :=
  frozenVolumeKernel (scaledTriangleFilling a) (fun j : Fin L.length => L[j])

theorem measurable_triangleFrontierVolumeLaw_tail (a r : ℝ) :
    @Measurable (List ℕ) ℝ≥0∞ ⊤ inferInstance
      (fun L => (triangleFrontierVolumeLaw a L : Measure ℝ) (Ioi r)) :=
  measurable_from_top

/-- The measurable frontier kernel has tails bounded by those of the whole
triangulation. Keeping the active contour allows the terminal boundary
lengths alone to specify the kernel. -/
theorem triangle_frontier_kernel_tail_le {p : ℕ} (hp : 0 < p) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    (∫⁻ T, (triangleFrontierVolumeLaw a (triangleFrontierObservation p n T) : Measure ℝ)
      (Ioi r) ∂boltzmann p) ≤ (scaledTriangleFilling a p : Measure ℝ) (Ioi r) := by
  classical
  obtain ⟨A, hA, _⟩ := StageB.LemmaE2.exists_algorithm_replay triangleLargestPolicy n
  let Hist (T : Triangulation) := {U | (A.explore T n).Same (A.explore U n)}
  let I := ↥(Set.range (fun T : Census p => Hist T.rep))
  let : Countable I := (Set.countable_range (fun T : Census p => Hist T.rep)).to_subtype
  let rep (i : I) := (Classical.choose i.property).rep
  have hre (i : I) : Hist (rep i) = i.val := Classical.choose_spec i.property
  have hper (i : I) : (rep i).perimeter = p := (Classical.choose i.property).spec.2.1
  have hfin (i : I) : Finite (rep i).Dart := (Classical.choose i.property).spec.1
  let code (i : I) := triangleFrontierObservation p n (rep i)
  have hc : ∀ᵐ T ∂boltzmann p, T ∈ ⋃ i : I, i.val := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
    obtain ⟨i, hi⟩ := Census.exists_rep T hT.1 hT.2
    obtain ⟨e⟩ := iso_mapIso hi
    exact mem_iUnion.mpr ⟨⟨Hist i.rep, i, rfl⟩, ⟨_, explore_iso A e n⟩⟩
  have hval (T : Triangulation) := valid_of_reachable (explore_reachable A T n)
  have hd : Pairwise fun i j : I => Disjoint i.val j.val := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hi hj
    rw [← hre i] at hi
    rw [← hre j] at hj
    have he := same_trans (hval (rep i)) hi (same_symm (hval (rep j)) (hval T) hj)
    apply hij
    apply Subtype.ext
    rw [← hre, ← hre]
    ext U
    exact ⟨fun h => same_trans (hval (rep j))
      (same_symm (hval (rep i)) (hval (rep j)) he) h,
        fun h => same_trans (hval (rep i)) he h⟩
  have hm (i : I) : MeasurableSet i.val := by
    rw [← hre i]
    exact MartingaleNode.measurableSet_history A (rep i) n
  have hF (i : I) : ∀ᵐ U ∂(boltzmann p).restrict i.val,
      triangleFrontierObservation p n U = code i := by
    apply (ae_restrict_iff' (hm i)).mpr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with U hU hUi
    have he : Hist (rep i) = i.val := hre i
    rw [← he] at hUi
    have hs := same_perimeters hUi
    rw [hA _ _ le_rfl, hA _ _ le_rfl] at hs
    simp [code, triangleFrontierObservation, finiteTriangleObservation, hU,
      hfin i, hper i, hs]
  refine le_trans (lintegral_frozenVolumeKernel_tail_le (boltzmann p)
    (H := fun i : I => i.val) hm hd hc
    (fun L => (triangleFrontierVolumeLaw a L : Measure ℝ) (Ioi r)) code hF
    (fun U => indicator (Ioi r) (fun _ => (1 : ℝ≥0∞)) ((U.innerVertices : ℝ) / a)) ?_) ?_
  · intro i
    have he := triangle_scaled_filling_tail_le A (rep i) n ha r Finset.univ
    rw [hper i] at he
    change _ * _ ≤ _ at he
    have hcode : code i = (A.explore (rep i) n).holes.map List.length := by
      simp [code, triangleFrontierObservation, finiteTriangleObservation, hfin i,
        hper i, hA _ _ le_rfl]
    rw [← hre i, hcode]
    let L := (A.explore (rep i) n).holes
    have hker : triangleFrontierVolumeLaw a (L.map List.length) =
        weightedVolumeLaw (fun _ : Fin L.length => 1)
          (fun j => scaledTriangleFilling a L[j].length) := by
      let e : Fin (L.map List.length).length ≃ Fin L.length := finCongr (List.length_map List.length)
      let P (j : Fin L.length) := scaledTriangleFilling a L[j].length
      refine Eq.trans ?_ (weightedVolumeLaw_reindex e P (fun _ => 1))
      unfold triangleFrontierVolumeLaw frozenVolumeKernel
      congr 1
      funext j
      simp only [P, Function.comp_apply]
      exact congrArg (scaledTriangleFilling a)
        (List.getElem_map List.length (l := L) (i := j.val) (h := j.isLt))
    rw [hker]
    simpa [Hist] using he
  · change _ ≤ (if 0 < p then (boltzmann p).map (fun U : Triangulation =>
      (U.innerVertices : ℝ) / a) else Measure.dirac 0) (Ioi r)
    rw [ite_eq_left hp]
    have hm' : AEMeasurable (fun U : Triangulation => (U.innerVertices : ℝ) / a) (boltzmann p) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ) / a)).comp_aemeasurable
        (aemeasurable_triangle_innerVertices p)
    rw [Measure.map_apply_of_aemeasurable hm' measurableSet_Ioi,
      ← lintegral_indicator_one₀ (hm'.nullMeasurable measurableSet_Ioi)]
    exact le_of_eq (lintegral_congr fun _ => rfl)

end GrowthFragmentationMartingales.C67
