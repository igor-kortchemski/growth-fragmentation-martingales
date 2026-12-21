/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.RankedFillingLimit
public import GrowthFragmentationMartingales.Proofs.C67.DiskPerimeterLimit
public import GrowthFragmentationMartingales.Proofs.C67.DiskKernel
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain
public import SelfSimilarMarkovChains.Bridges.Assembly

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- Each ordinary filling with the denominator for its own half-perimeter. -/
noncomputable def diskUnitFilling {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (p : ℕ) : ProbabilityMeasure ℝ :=
  scaledDiskFilling hq (diskVolumeScale c γ θ * (p : ℝ) ^ (θ + 1 / 2)) p

theorem diskUnitFilling_add_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (n : ℕ) : diskUnitFilling hq (n + 1) = normalizedVolume hq n := by
  apply ProbabilityMeasure.toMeasure_injective
  change (if 0 < n + 1 then (boltzmannLaw q (n + 1)).map _ else Measure.dirac 0) = _
  rw [ite_eq_left (Nat.succ_pos n)]
  unfold normalizedVolume
  push_cast
  rfl

private theorem scaledDiskFilling_eq_unit_map {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (p d : ℕ) (hp : 0 < p) :
    scaledDiskFilling hq (diskVolumeScale c γ θ * (p : ℝ) ^ (θ + 1 / 2)) d =
      (diskUnitFilling hq d).map (fun v => ((d : ℝ) / p) ^ (θ + 1 / 2) * v) := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases hd : 0 < d
  · have hmeas (a : ℝ) : Measurable (fun m : BMap => (Nat.card m.Vertex : ℝ) / a) := by
      let f (k : ℕ) := (k : ℝ) / a
      exact (measurable_of_countable f).comp P64.measurable_card_vertex
    have hm : Measurable (fun v : ℝ => ((d : ℝ) / p) ^ (θ + 1 / 2) * v) := by fun_prop
    change (if 0 < d then (boltzmannLaw q d).map _ else Measure.dirac 0) =
      (if 0 < d then (boltzmannLaw q d).map _ else Measure.dirac 0).map _
    rw [ite_eq_left hd, ite_eq_left hd, Measure.map_map hm (hmeas _)]
    congr 1
    funext m
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
    simp only [Function.comp_apply, Real.div_rpow hd₀.le hp₀.le]
    field_simp [(Real.rpow_pos_of_pos hp₀ (θ + 1 / 2)).ne',
      (Real.rpow_pos_of_pos hd₀ (θ + 1 / 2)).ne',
      (diskVolumeScale_pos hq).ne']
  · have hz : d = 0 := by omega
    subst d
    change Measure.dirac (0 : ℝ) = (Measure.dirac 0).map _
    rw [Measure.map_dirac' (by fun_prop), mul_zero]

private theorem diskFrontierVolumeLaw_eq_weighted {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (p : ℕ) (hp : 0 < p) (L : List ℕ) :
    diskFrontierVolumeLaw hq (diskVolumeScale c γ θ * (p : ℝ) ^ (θ + 1 / 2)) L =
      weightedVolumeLaw (fun j : Fin L.length => ((L[j] : ℝ) / p) ^ (θ + 1 / 2))
        (fun j => diskUnitFilling hq L[j]) := by
  unfold diskFrontierVolumeLaw frozenVolumeKernel
  simp_rw [scaledDiskFilling_eq_unit_map hq p _ hp]
  simpa only [one_mul] using weightedVolumeLaw_map_mul (fun _ : Fin L.length => 1)
    (fun j => ((L[j] : ℝ) / p) ^ (θ + 1 / 2)) (fun j => diskUnitFilling hq L[j])

private theorem stoppedDiskPerimeter_cadlag (θ : ℝ) (p : ℕ) (m : BMap) :
    IsCadlag (stoppedDiskPerimeter θ p m) :=
  SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ θ)
    (fun j => (((diskLargestActive false m j).map List.length).getD 0 / 2 : ℕ) / (p : ℝ))

private theorem stoppedDiskPerimeter_iso (θ : ℝ) (p : ℕ) {m u : BMap} [Finite m.Dart]
    [Finite u.Dart] (h : m.Iso u) :
    stoppedDiskPerimeter θ p m = stoppedDiskPerimeter θ p u := by
  obtain ⟨A, hA, ht⟩ := exists_exhaustive_diskLargest
  funext t
  unfold stoppedDiskPerimeter
  let j := ⌊(p : ℝ) ^ θ * (t : ℝ)⌋₊
  have hh := P66.perimLargest_eq_of_finiteIso hA h j
  unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim at hh
  rw [ht ⟨u, inferInstance⟩ j, ht ⟨m, inferInstance⟩ j] at hh
  exact congrArg (fun x : ℕ => (x : ℝ) / (p : ℝ)) hh.symm

private theorem disk_frontier_matches (θ : ℝ) (p : ℕ) (hp : 0 < p) (v : BMap) [Finite v.Dart] (T : ℝ≥0)
    {I : Type} [Fintype I] (t : I → ℝ≥0) (hti : Function.Injective t)
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 1 / (p : ℝ) < negJump (stoppedDiskPerimeter θ p v) (t j)) :
    let N := ⌊(p : ℝ) ^ θ * (T : ℝ)⌋₊
    let L := diskFrontier N v
    ∃ e : I ↪ Fin L.length, ∀ j,
      negJump (stoppedDiskPerimeter θ p v) (t j) = ((L[e j] : ℝ) - (-1)) / p := by
  classical
  intro N L
  let e := (Fintype.equivFin I).symm
  have hn (j : Fin (Fintype.card I)) : ⌊(p : ℝ) ^ θ * (t (e j) : ℝ)⌋₊ ≤ N :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast (ht (e j)).le)
      (Real.rpow_nonneg (by positivity) _))
  obtain ⟨b, hb⟩ := stoppedDiskPerimeter_finite_frozen_drops hp (hti.comp e.injective)
    hn (fun j => hdrop (e j))
  let H := ((diskLargestPolicy false).run v N).1.holes
  have hf (i : Fin (Fintype.card I)) : b i ∈ H := by
    have hh := (hb i).1
    dsimp only [diskFrozen] at hh
    cases hopt : ((diskLargestPolicy false).run v N).2 with
    | none => simpa only [hopt] using hh
    | some j => exact (List.eraseIdx_sublist H j).subset (by simpa only [hopt] using hh)
  obtain ⟨ix, hix⟩ := exists_getElem_embedding H b hf
  let q : Fin H.length ≃ Fin L.length := finCongr (List.length_map _).symm
  refine ⟨(e.symm.toEmbedding.trans ix).trans q.toEmbedding, fun j => ?_⟩
  have he : t (e (e.symm j)) = t j := congrArg t (e.apply_symm_apply j)
  have hl : L[q (ix (e.symm j))] = (b (e.symm j)).length / 2 :=
    (List.getElem_map (fun x => x.length / 2) (l := H)).trans
      (congrArg (fun x : List v.Dart => x.length / 2) (hix _))
  have hh := (hb (e.symm j)).2
  change negJump (stoppedDiskPerimeter θ p v) (t (e (e.symm j))) = _ at hh
  rw [he] at hh
  change _ = ((L[q (ix (e.symm j))] : ℝ) - (-1)) / p
  simpa only [hl, sub_neg_eq_add] using hh

/-- Finite ranked fillings of the bipartite perimeter limit, stopped at a
deterministic horizon, are dominated by the whole limiting disk volume. -/
theorem disk_ranked_volume_tail_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → Path}
    (h : TendstoInLaw atTop (boltzmannLaw q) (stoppedDiskPerimeter θ) ν Z)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (T : ℝ≥0) (k : ℕ) (r : ℝ) :
    ∃ S : ProbabilityMeasure ℝ, (S : Measure ℝ) = reciprocalBias ρ 1 ∧
      (∫⁻ w, (weightedVolumeLaw (fun i : Fin k =>
        rankedHorizonWeight (θ + 1 / 2) T (CadlagPath.ofFun (Z w)) i.val) (fun _ => S) :
          Measure ℝ) (Ioi r) ∂ν) ≤ (S : Measure ℝ) (Ioi r) := by
  obtain ⟨S, hS, hV⟩ := tendsto_normalizedVolume hq hρ
  refine ⟨S, hS, ?_⟩
  let p (n : ℕ) := n + 1
  have hp (n : ℕ) : 0 < p n := Nat.succ_pos n
  let μ (n : ℕ) := boltzmannLaw q (p n)
  let (n : ℕ) : IsProbabilityMeasure (μ n) := P64.isProbabilityMeasure_boltzmannLaw hq (hp n)
  have ht := TendstoInLawJoint.comp_tendsto h (tendsto_add_atTop_nat 1)
  let Y (n : ℕ) := stoppedDiskPerimeter θ (p n)
  let K (n : ℕ) := range (fun c : allMapClasses (p n) => CadlagPath.ofFun (Y n (Quotient.out c.val)))
  have hK (n : ℕ) : (K n).Countable := by
    let := P63.countable_allMapClasses (p n)
    exact countable_range _
  have hg (n : ℕ) : ∀ᵐ v ∂μ n, Finite v.Dart := P64.ae_finiteDart_boltzmannLaw q (p n)
  have hmem (n : ℕ) : ∀ᵐ v ∂μ n, CadlagPath.ofFun (Y n v) ∈ K n := by
    filter_upwards [P64.ae_exists_positive_class q (p n), hg n] with v ⟨d, _, hd⟩ hv
    let := hv
    let := P63.allMapClasses_out_finite d
    exact ⟨d, congrArg CadlagPath.ofFun (stoppedDiskPerimeter_iso θ (p n) hd)⟩
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨v, hv⟩ := (hmem n).exists
    exact ⟨_, hv⟩
  have hre (n : ℕ) (f : CadlagPath ℝ) (hf : f ∈ K n) : ∃ v, Finite v.Dart ∧ Y n v = ⇑f := by
    obtain ⟨d, rfl⟩ := hf
    exact ⟨Quotient.out d.val, P63.allMapClasses_out_finite d,
      (CadlagPath.coe_ofFun (stoppedDiskPerimeter_cadlag _ _ _)).symm⟩
  let N (n : ℕ) := ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊
  let L (n : ℕ) (v : BMap) := diskFrontier (N n) v
  have hP : Tendsto (diskUnitFilling hq) atTop (𝓝 S) := by
    apply (hV.comp (tendsto_sub_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change normalizedVolume hq (n - 1) = _
    rw [← diskUnitFilling_add_one, Nat.sub_add_cancel hn]
  have hβ : 0 < θ + 1 / 2 := by linarith [hq.2.2.2.1]
  refine ranked_volume_tail_le_of_frontier (Y := Y) ht K hK hne hmem
    (fun _ v => Finite v.Dart) hg hre p hp (tendsto_add_atTop_nat 1) hβ (-1) T L
    (fun n v hv => @disk_frontier_matches θ (p n) (hp n) v hv T) hP
    (fun d => ae_nonneg_scaledDiskFilling hq
      (mul_nonneg (diskVolumeScale_pos hq).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) d) hV ?_ k r
  intro n s
  have hh := disk_frontier_kernel_tail_le hq (hp n) (N n)
    (a := diskVolumeScale c γ θ * (p n : ℝ) ^ (θ + 1 / 2))
    (mul_nonneg (diskVolumeScale_pos hq).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) s
  rw [show scaledDiskFilling hq (diskVolumeScale c γ θ * (p n : ℝ) ^ (θ + 1 / 2)) (p n) =
    normalizedVolume hq n from diskUnitFilling_add_one hq n] at hh
  simpa only [L, diskFrontierVolumeLaw_eq_weighted hq (p n) (hp n)] using hh

end GrowthFragmentationMartingales.C67
