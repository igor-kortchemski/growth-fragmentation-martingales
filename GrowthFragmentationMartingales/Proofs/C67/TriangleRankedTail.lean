/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.RankedFillingLimit
public import GrowthFragmentationMartingales.Proofs.C67.TriangleDrops
public import GrowthFragmentationMartingales.Proofs.C67.TriangleKernel

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open PeelingD2 Counting RootStep WithHoles StatefulPeeling
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67


private theorem stoppedTrianglePerimeter_cadlag (p : ℕ) (T : Triangulation) :
    IsCadlag (stoppedTrianglePerimeter p T) :=
  SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ (3 / 2 : ℝ))
    (fun j => (trianglePerimeter T j : ℝ) / p)

private theorem stoppedTrianglePerimeter_iso (p : ℕ) {T U : Triangulation} (h : T.Iso U) :
    stoppedTrianglePerimeter p T = stoppedTrianglePerimeter p U := by
  obtain ⟨e⟩ := iso_mapIso h
  funext t
  unfold stoppedTrianglePerimeter
  let j := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊
  have he := triangleLargestPolicy.run_iso e j
  have hp := same_perimeters ⟨_, he.1⟩
  change (trianglePerimeter T j : ℝ) / p = (trianglePerimeter U j : ℝ) / p
  unfold trianglePerimeter triangleActive
  cases hs : (triangleLargestPolicy.run T j).2 with
  | none => simp [hs, ← he.2]
  | some i =>
    simp only [hs, ← he.2, Option.bind_some]
    rw [← List.getElem?_map, ← List.getElem?_map, hp]

/-- At every perimeter, use the triangulation normalization for that
perimeter, including the perimeter-one fillings in the stopped frontier. -/
noncomputable def triangleUnitFilling (p : ℕ) : ProbabilityMeasure ℝ :=
  scaledTriangleFilling (4 * (p : ℝ) ^ 2 / 3) p

theorem triangleUnitFilling_add_two (n : ℕ) :
    triangleUnitFilling (n + 2) = normalizedTriangleVolume n := by
  apply ProbabilityMeasure.toMeasure_injective
  change (if 0 < n + 2 then (boltzmann (n + 2)).map (fun T : Triangulation =>
    (T.innerVertices : ℝ) / (4 * (((n + 2 : ℕ) : ℝ)) ^ 2 / 3)) else Measure.dirac 0) = _
  rw [ite_eq_left (by omega : 0 < n + 2)]
  push_cast
  rfl

private theorem scaledTriangleFilling_eq_unit_map (p d : ℕ) (hp : 0 < p) :
    scaledTriangleFilling (4 * (p : ℝ) ^ 2 / 3) d =
      (triangleUnitFilling d).map (fun v => ((d : ℝ) / p) ^ (2 : ℝ) * v) := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases hd : 0 < d
  · have hmeas (a : ℝ) : AEMeasurable (fun T : Triangulation => (T.innerVertices : ℝ) / a)
        (boltzmann d) := (measurable_of_countable (fun k : ℕ => (k : ℝ) / a)).comp_aemeasurable
          (aemeasurable_triangle_innerVertices d)
    have hm : Measurable (fun v : ℝ => ((d : ℝ) / p) ^ (2 : ℝ) * v) := by fun_prop
    change (if 0 < d then (boltzmann d).map _ else Measure.dirac 0) =
      (if 0 < d then (boltzmann d).map _ else Measure.dirac 0).map _
    rw [ite_eq_left hd, ite_eq_left hd,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hmeas _)]
    congr 1
    funext T
    have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [Function.comp_apply, Real.rpow_two]
    rw [div_pow]
    field_simp
  · have hz : d = 0 := by omega
    subst d
    change Measure.dirac (0 : ℝ) = (Measure.dirac 0).map _
    rw [Measure.map_dirac' (by fun_prop)]
    simp

private theorem triangleFrontierVolumeLaw_eq_weighted (p : ℕ) (hp : 0 < p) (L : List ℕ) :
    triangleFrontierVolumeLaw (4 * (p : ℝ) ^ 2 / 3) L =
      weightedVolumeLaw (fun j : Fin L.length => ((L[j] : ℝ) / p) ^ (2 : ℝ))
        (fun j => triangleUnitFilling L[j]) := by
  unfold triangleFrontierVolumeLaw frozenVolumeKernel
  simp_rw [scaledTriangleFilling_eq_unit_map p _ hp]
  simpa only [one_mul] using weightedVolumeLaw_map_mul (fun _ : Fin L.length => 1)
    (fun j => ((L[j] : ℝ) / p) ^ (2 : ℝ)) (fun j => triangleUnitFilling L[j])

private theorem triangle_frontier_matches (p : ℕ) (hp : 0 < p) (v : Triangulation) (T : ℝ≥0)
    {I : Type} [Fintype I] (t : I → ℝ≥0) (hti : Function.Injective t)
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 1 / (p : ℝ) < negJump (stoppedTrianglePerimeter p v) (t j)) :
    let N := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ)⌋₊
    let L := (triangleLargestPolicy.run v N).1.holes.map List.length
    ∃ e : I ↪ Fin L.length, ∀ j,
      negJump (stoppedTrianglePerimeter p v) (t j) = ((L[e j] : ℝ) - 1) / p := by
  classical
  intro N L
  let e := (Fintype.equivFin I).symm
  have hn (j : Fin (Fintype.card I)) : ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t (e j) : ℝ)⌋₊ ≤ N :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast (ht (e j)).le)
      (Real.rpow_nonneg (by positivity) _))
  obtain ⟨b, hb⟩ := stoppedTrianglePerimeter_finite_frozen_drops hp (hti.comp e.injective)
    hn (fun j => (by positivity : 0 ≤ 1 / (p : ℝ)).trans_lt (hdrop (e j)))
  let H := (triangleLargestPolicy.run v N).1.holes
  have hf (i : Fin (Fintype.card I)) : b i ∈ H := by
    have hh := (hb i).1
    dsimp only [triangleFrozen] at hh
    cases hopt : (triangleLargestPolicy.run v N).2 with
    | none => simpa only [hopt] using hh
    | some j => exact (List.eraseIdx_sublist H j).subset (by simpa only [hopt] using hh)
  obtain ⟨ix, hix⟩ := exists_getElem_embedding H b hf
  let q : Fin H.length ≃ Fin L.length := finCongr (List.length_map List.length).symm
  refine ⟨(e.symm.toEmbedding.trans ix).trans q.toEmbedding, fun j => ?_⟩
  have he : t (e (e.symm j)) = t j := congrArg t (e.apply_symm_apply j)
  have hl : L[q (ix (e.symm j))] = (b (e.symm j)).length :=
    (List.getElem_map List.length (l := H)).trans (congrArg List.length (hix _))
  have hh := (hb (e.symm j)).2
  change negJump (stoppedTrianglePerimeter p v) (t (e (e.symm j))) = _ at hh
  rw [he] at hh
  change _ = ((L[q (ix (e.symm j))] : ℝ) - 1) / p
  rwa [hl]

/-- Finite ranked fillings of the endpoint limit, stopped at a deterministic
horizon, are dominated by the whole limiting triangulation volume. -/
theorem triangle_ranked_volume_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → Path}
    (h : TendstoInLaw atTop boltzmann stoppedTrianglePerimeter ν Z)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / 2) ρ) (T : ℝ≥0) (k : ℕ) (r : ℝ) :
    ∃ S : ProbabilityMeasure ℝ, (S : Measure ℝ) = reciprocalBias ρ 1 ∧
      (∫⁻ w, (weightedVolumeLaw (fun i : Fin k =>
        rankedHorizonWeight 2 T (CadlagPath.ofFun (Z w)) i.val) (fun _ => S) :
          Measure ℝ) (Ioi r) ∂ν) ≤ (S : Measure ℝ) (Ioi r) := by
  obtain ⟨S, hS, hV⟩ := tendsto_normalizedTriangleVolume hρ
  refine ⟨S, hS, ?_⟩
  let p (n : ℕ) := n + 2
  have hp (n : ℕ) : 0 < p n := by dsimp [p]; omega
  let μ (n : ℕ) := boltzmann (p n)
  let (n : ℕ) : IsProbabilityMeasure (μ n) := boltzmannProbability _ (hp n)
  have ht := TendstoInLawJoint.comp_tendsto h (tendsto_add_atTop_nat 2)
  let Y (n : ℕ) := stoppedTrianglePerimeter (p n)
  let K (n : ℕ) := range (fun c : Census (p n) => CadlagPath.ofFun (Y n c.rep))
  have hK (n : ℕ) : (K n).Countable := countable_range _
  have hmem (n : ℕ) : ∀ᵐ v ∂μ n, CadlagPath.ofFun (Y n v) ∈ K n := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter (p n)] with v hv
    obtain ⟨d, hd⟩ := Census.exists_rep v hv.1 hv.2
    exact ⟨d, congrArg CadlagPath.ofFun (stoppedTrianglePerimeter_iso (p n) hd)⟩
  let N (n : ℕ) := ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ)⌋₊
  let L (n : ℕ) (v : Triangulation) := (triangleLargestPolicy.run v (N n)).1.holes.map List.length
  have hP : Tendsto triangleUnitFilling atTop (𝓝 S) := by
    apply (hV.comp (tendsto_sub_atTop_nat 2)).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    change normalizedTriangleVolume (n - 2) = _
    rw [← triangleUnitFilling_add_two, Nat.sub_add_cancel hn]
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨v, hv⟩ := (hmem n).exists
    exact ⟨_, hv⟩
  have hre (n : ℕ) (f : CadlagPath ℝ) (hf : f ∈ K n) : ∃ v, True ∧ Y n v = ⇑f := by
    obtain ⟨c, rfl⟩ := hf
    exact ⟨c.rep, trivial, (CadlagPath.coe_ofFun (stoppedTrianglePerimeter_cadlag _ _)).symm⟩
  refine ranked_volume_tail_le_of_frontier (Y := Y) ht K hK hne hmem
    (fun _ _ => True) (fun _ => ae_of_all _ fun _ => trivial) hre
    p hp (tendsto_add_atTop_nat 2) (by norm_num : 0 < (2 : ℝ)) 1 T L
    (fun n v _ => triangle_frontier_matches _ (hp n) v T)
    hP (fun d => ae_nonneg_scaledTriangleFilling (by positivity) d) hV ?_ k r
  intro n s
  have hh := triangle_frontier_kernel_tail_le (hp n) (N n)
    (a := 4 * (p n : ℝ) ^ 2 / 3) (by positivity) s
  rw [show scaledTriangleFilling (4 * (p n : ℝ) ^ 2 / 3) (p n) =
    normalizedTriangleVolume n from triangleUnitFilling_add_two n] at hh
  refine le_trans (le_of_eq ?_) hh
  apply lintegral_congr_ae
  filter_upwards [BoltzmannProbability.ae_finite_perimeter (p n)] with v hv
  rw [← triangleFrontierVolumeLaw_eq_weighted _ (hp n), triangleFrontierObservation,
    finiteTriangleObservation, ite_eq_left hv]

end GrowthFragmentationMartingales.C67
