/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.DiskClosedVolume
public import GrowthFragmentationMartingales.Proofs.C67.FiniteFillingLaws

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open PeelingD2 WithHoles
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- An ordinary bipartite filling whose volume uses the whole disk's
denominator. Perimeter zero serves as the empty filling. -/
noncomputable def scaledDiskFilling {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (a : ℝ) (p : ℕ) : ProbabilityMeasure ℝ :=
  ⟨if 0 < p then (boltzmannLaw q p).map (fun m => (Nat.card m.Vertex : ℝ) / a)
    else Measure.dirac 0, by
    split_ifs with hp
    · let := P64.isProbabilityMeasure_boltzmannLaw hq hp
      infer_instance
    · infer_instance⟩

private theorem measurable_scaled_disk_volume (a : ℝ) :
    Measurable (fun m : BMap => (Nat.card m.Vertex : ℝ) / a) := by
  let f (k : ℕ) : ℝ := (k : ℝ) / a
  change Measurable (f ∘ fun m : BMap => Nat.card m.Vertex)
  exact (measurable_of_countable f).comp P64.measurable_card_vertex

theorem ae_nonneg_scaledDiskFilling {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {a : ℝ} (ha : 0 ≤ a) (p : ℕ) : ∀ᵐ v ∂(scaledDiskFilling hq a p : Measure ℝ), 0 ≤ v := by
  let f (m : BMap) : ℝ := (Nat.card m.Vertex : ℝ) / a
  change ∀ᵐ v : ℝ ∂(if 0 < p then Measure.map f (boltzmannLaw q p) else Measure.dirac (0 : ℝ)), 0 ≤ v
  split_ifs
  · have hm : Measurable f := measurable_scaled_disk_volume a
    exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      (ae_of_all _ fun _ => div_nonneg (Nat.cast_nonneg _) ha)
  · simp

local instance classMeasurableSpace (d : ℕ) : MeasurableSpace (allMapClasses d) := ⊤
local instance (d : ℕ) : DiscreteMeasurableSpace (allMapClasses d) := ⟨fun _ => trivial⟩

private noncomputable def diskClassMeasure (q : ℕ → ℝ≥0) (d : ℕ) :
    Measure (allMapClasses d) :=
  Measure.sum fun x : allMapClasses d =>
    ((Quotient.out x.val).weight q / partWfull q d) • Measure.dirac x

private theorem diskClassMeasure_map_rep (q : ℕ → ℝ≥0) (d : ℕ) :
    (diskClassMeasure q d).map (fun x => Quotient.out x.val) = boltzmannLaw q d := by
  have hm : Measurable (fun x : allMapClasses d => Quotient.out x.val) := measurable_from_top
  unfold diskClassMeasure boltzmannLaw
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext x
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]

private theorem diskClassMeasure_singleton (q : ℕ → ℝ≥0) (d : ℕ) (x : allMapClasses d) :
    diskClassMeasure q d {x} = (Quotient.out x.val).weight q / partWfull q d := by
  classical
  rw [diskClassMeasure, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single x]
  · simp
  · intro j hj
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hj]

private theorem scaledDiskFilling_eq_map_class {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (a : ℝ) {p : ℕ} (hp : 0 < p) :
    (scaledDiskFilling hq a p : Measure ℝ) =
      (diskClassMeasure q p).map (fun x => (Nat.card (Quotient.out x.val).Vertex : ℝ) / a) := by
  change (if 0 < p then (boltzmannLaw q p).map _ else Measure.dirac 0) = _
  rw [ite_eq_left hp, ← diskClassMeasure_map_rep q p,
    Measure.map_map (measurable_scaled_disk_volume a) measurable_from_top]
  rfl

set_option maxHeartbeats 800000 in
/-- Independent volume marks on all frontier holes are bounded by the
whole disk's volume on that exploration fibre. -/
theorem disk_scaled_filling_tail_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    let H := A.explore m n
    let S := {u | H.Same (A.explore u n)}
    let L (i : Fin H.holes.length) := H.holes[i].length / 2
    boltzmannLaw q ℓ S * (weightedVolumeLaw (fun _ => 1)
      (fun i => scaledDiskFilling hq a (L i)) : Measure ℝ) (Ioi r) ≤
      ∫⁻ u in S, indicator (Ioi r) (fun _ => (1 : ℝ≥0∞)) ((Nat.card u.Vertex : ℝ) / a)
        ∂boltzmannLaw q ℓ := by
  classical
  intro H S L
  let I := Fin H.holes.length
  let C (i : I) := allMapClasses (L i)
  let π (i : I) := diskClassMeasure q (L i)
  let f (i : I) (x : C i) := (Nat.card (Quotient.out x.val).Vertex : ℝ) / a
  let (i : I) : Countable (C i) := P63.countable_allMapClasses (L i)
  have he := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m n)
  have hL (i : I) : 0 < L i := P63.hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  let (i : I) : IsProbabilityMeasure (π i) := by
    have hh := (Measure.isProbabilityMeasure_map_iff
      (μ := π i) (f := fun x => Quotient.out x.val) measurable_from_top.aemeasurable)
    rw [diskClassMeasure_map_rep] at hh
    exact hh.mp (P64.isProbabilityMeasure_boltzmannLaw hq (hL i))
  have hQ (i : I) : (scaledDiskFilling hq a (L i) : Measure ℝ) = (π i).map (f i) :=
    scaledDiskFilling_eq_map_class hq a (hL i)
  let (i : I) : SigmaFinite ((π i).map (f i)) := hQ i ▸ inferInstance
  let g (k : ℕ) : ℝ≥0∞ := (Ioi r).indicator (fun _ => 1) ((k : ℝ) / a)
  have hg : Monotone g := by
    intro k l hkl
    have hf' : (k : ℝ) / a ≤ (l : ℝ) / a := div_le_div_of_nonneg_right (by exact_mod_cast hkl) ha
    by_cases h : r < (k : ℝ) / a
    · have h' := h.trans_le hf'
      simp [g, h, h']
    · simp [g, h]
  have htail :
      (weightedVolumeLaw (fun _ => 1) (fun i => scaledDiskFilling hq a (L i)) : Measure ℝ) (Ioi r) =
        ∑' y : (i : I) → C i, g (∑ i, Nat.card (Quotient.out (y i).val).Vertex) *
          ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i)) := by
    let h (z : I → ℝ) := ∑ i, (1 : ℝ) * z i
    have hm : Measurable h := by unfold h; fun_prop
    have hm' : Measurable (fun z : (i : I) → C i => fun i => f i (z i)) :=
      measurable_pi_iff.mpr fun i => (measurable_from_top (f := f i)).comp (measurable_pi_apply i)
    change ((Measure.pi fun i => (scaledDiskFilling hq a (L i) : Measure ℝ)).map h) (Ioi r) = _
    simp_rw [hQ]
    rw [← Measure.pi_map_pi (fun i => (measurable_from_top (f := f i)).aemeasurable),
      Measure.map_map hm hm', Measure.map_apply (hm.comp hm') measurableSet_Ioi,
      ← lintegral_indicator_one ((hm.comp hm') measurableSet_Ioi), lintegral_countable']
    apply tsum_congr
    intro z
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    have hh : h (fun i => f i (z i)) = ((∑ i, Nat.card (Quotient.out (z i).val).Vertex : ℕ) : ℝ) / a := by
      simp only [h, f, one_mul, Nat.cast_sum, Finset.sum_div]
    have hπ (i : I) := diskClassMeasure_singleton q (L i) (z i)
    simp_rw [show ∀ i, π i {z i} = _ from hπ]
    congr 1
    have heq : (((h ∘ fun z i => f i (z i)) ⁻¹' Ioi r).indicator
        (fun _ => (1 : ℝ≥0∞))) z = g (∑ i, Nat.card (Quotient.out (z i).val).Vertex) := by
      simp only [Set.indicator, Set.mem_preimage, Function.comp_apply, g, mem_Ioi, hh]
    exact heq
  rw [htail]
  simpa only using selected_filling_volume_le hq A ℓ n hp hg (Finset.univ : Finset I)

/-- The ordered half-perimeter frontier of the stopped bipartite exploration. -/
noncomputable def diskFrontier (N : ℕ) (m : BMap) : List ℕ :=
  (((diskLargestPolicy false).run m N).1.holes.map (fun x => x.length / 2))

/-- The independent filling law indexed by the stopped frontier. -/
noncomputable def diskFrontierVolumeLaw {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (a : ℝ) (L : List ℕ) : ProbabilityMeasure ℝ :=
  frozenVolumeKernel (scaledDiskFilling hq a) (fun j : Fin L.length => L[j])

open InfBoltzmann in
/-- The disk-wide integrated frontier bound for the actual stopped policy.
All holes in the terminal frontier can be used, including the active hole. -/
theorem disk_frontier_kernel_tail_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {p : ℕ} (hp : 0 < p) (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    (∫⁻ v, (diskFrontierVolumeLaw hq a (diskFrontier N v) : Measure ℝ) (Ioi r)
      ∂boltzmannLaw q p) ≤ (scaledDiskFilling hq a p : Measure ℝ) (Ioi r) := by
  classical
  obtain ⟨A, hA, _, _⟩ := (diskLargestPolicy false).exists_algorithm_replay_all
  let I := History A N p
  let m (i : I) := historyMap i
  have he (i : I) : {u | (A.explore (m i) N).Same (A.explore u N)} = i.val :=
    congrArg Subtype.val (finiteHistory_historyMap i)
  have hc : ∀ᵐ v ∂boltzmannLaw q p, v ∈ ⋃ i : I, i.val := by
    filter_upwards [P64.ae_exists_positive_class q p] with u ⟨x, _, hu⟩
    let : Finite (Quotient.out x.val).Dart := P63.allMapClasses_out_finite x
    exact mem_iUnion.mpr ⟨⟨historyEvent A N x, mem_range_self x⟩,
      P63.explore_same_of_finiteIso A hu N⟩
  let code (i : I) := (A.explore (m i) N).holes.map (fun x => x.length / 2)
  have hF (i : I) : ∀ᵐ u ∂(boltzmannLaw q p).restrict i.val, diskFrontier N u = code i := by
    have hm := measurableSet_history A N p i
    apply (ae_restrict_iff' hm).mpr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q p] with u hu hui
    rw [← he i] at hui
    have hs := congrArg (List.map (· / 2)) (same_perimeters hui)
    rw [hA ⟨u, hu⟩ N] at hs
    rw [List.map_map, List.map_map] at hs
    exact hs.symm
  refine le_trans (lintegral_frozenVolumeKernel_tail_le (boltzmannLaw q p)
    (H := fun i : I => i.val) (measurableSet_history A N p) (history_pairwise_disjoint A N p) hc
    (fun L => (diskFrontierVolumeLaw hq a L : Measure ℝ) (Ioi r)) code hF
    (fun u => (Ioi r).indicator (fun _ => (1 : ℝ≥0∞)) ((Nat.card u.Vertex : ℝ) / a)) ?_) ?_
  · intro i
    have hh := disk_scaled_filling_tail_le hq A p N (historyMap_perimeter i) ha r
    change _ * _ ≤ _ at hh
    rw [← he i]
    let H := (A.explore (m i) N).holes
    have hker : diskFrontierVolumeLaw hq a (code i) =
        weightedVolumeLaw (fun _ : Fin H.length => 1)
          (fun j => scaledDiskFilling hq a (H[j].length / 2)) := by
      let e : Fin (code i).length ≃ Fin H.length := finCongr (List.length_map _)
      let P (j : Fin H.length) := scaledDiskFilling hq a (H[j].length / 2)
      refine Eq.trans ?_ (weightedVolumeLaw_reindex e P (fun _ => 1))
      unfold diskFrontierVolumeLaw frozenVolumeKernel
      congr 1
      funext j
      exact congrArg (scaledDiskFilling hq a)
        (List.getElem_map (fun x => x.length / 2) (l := H) (i := j.val) (h := j.isLt))
    rw [hker]
    exact hh
  · change _ ≤ (if 0 < p then (boltzmannLaw q p).map _ else Measure.dirac 0) (Ioi r)
    rw [ite_eq_left hp, Measure.map_apply (measurable_scaled_disk_volume a) measurableSet_Ioi,
      ← lintegral_indicator_one ((measurable_scaled_disk_volume a) measurableSet_Ioi)]
    exact le_of_eq (lintegral_congr fun _ => rfl)

end GrowthFragmentationMartingales.C67
