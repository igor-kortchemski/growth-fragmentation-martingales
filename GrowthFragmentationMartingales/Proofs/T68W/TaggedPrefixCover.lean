/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterKernel
public import GrowthFragmentationMartingales.Proofs.P66.PointedPrefixLaw

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

/-- The infinite prefix estimate allows an additional event that is
constant on each marked history at the next hit. -/
theorem measure_infinite_prefix_with_history_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (k : ℕ) (x : ℕ → ℕ) (y : ℕ) (S : Set BMap)
    (hS : ∀ (a : InfiniteWatchIndex A ℓ) {u v : BMap},
      u ∈ a.goodCylinder → v ∈ a.goodCylinder → InfiniteWatchAt A ℓ k a.1 u →
      (u ∈ S ↔ v ∈ S)) :
    μ {u | (u ∈ S ∧ ∀ i ≤ k, A.perimInf u i = x i) ∧ A.perimInf u (k+1) = y} ≤
      μ {u | u ∈ S ∧ ∀ i ≤ k, A.perimInf u i = x i} *
        perimeterAtom .infinite q γ (x k) y := by
  let H := {u | u ∈ S ∧ ∀ i ≤ k, A.perimInf u i = x i}
  let B := {u | u ∈ H ∧ A.perimInf u (k+1) = y}
  let J := {a : InfiniteWatchIndex A ℓ // ∃ u ∈ a.goodCylinder, InfiniteWatchAt A ℓ k a.1 u ∧ u ∈ H}
  let C (a : J) := a.val.goodCylinder
  let : Countable (InfiniteWatchIndex A ℓ) := infiniteWatchIndex_countable A ℓ
  have hgood := ae_infiniteWatchGood hq A hℓ hμ
  have hm (a : J) : NullMeasurableSet (C a) μ := by
    let x := a.val.2.1
    let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
    obtain ⟨v,hv⟩ := mem_iUnion.mp x.property
    have hp := (P61.mapClass_out_constraints (⟨x.val,hv⟩ : mapClasses ℓ v)).2.1
    exact (nullMeasurableSet_infiniteMarkedCylinder A a.val.1 hq hp hμ a.val.2.2).congr
      (hgood.mono fun _ h => propext ⟨fun hc => ⟨hc,h⟩,And.left⟩)
  have ht (a : J) {u : BMap} (hu : u ∈ C a) : InfiniteWatchAt A ℓ k a.val.1 u ∧ u ∈ H := by
    obtain ⟨v,hv,hV,hVH⟩ := a.property
    obtain ⟨hU,he⟩ := hV.transport hv.1 hu.1 hu.2
    exact ⟨hU,(hS a.val hv hu hV).mp hVH.1,fun i hi => (he i hi).symm.trans (hVH.2 i hi)⟩
  change μ B ≤ μ H * _
  refine measure_le_mul_of_continuation_cover C hm ?_ (fun a _ hu => (ht a hu).2) ?_ ?_
  · intro a b
    by_cases h : Disjoint (C a) (C b)
    · exact Or.inr h
    · obtain ⟨u,ha,hb⟩ := not_disjoint_iff.mp h
      exact Or.inl (InfiniteWatchIndex.goodCylinder_eq ha hb ((ht a ha).1.time_eq (ht b hb).1))
  · filter_upwards [hgood] with u hu hb
    obtain ⟨a,ha,hU⟩ := exists_infiniteWatchIndex A hA hu (k := k)
    exact mem_iUnion.mpr ⟨⟨a,u,⟨ha,hu⟩,hU,hb.1⟩,ha,hu⟩
  · intro a
    obtain ⟨u,hu,hU,hH⟩ := a.property
    refine (measure_mono (fun _ hv => ⟨hv.2,hv.1.2⟩ :
      B ∩ C a ⊆ C a ∩ {v | A.perimInf v (k+1) = y})).trans ?_
    rw [← hH.2 k le_rfl]
    exact infinite_cylinder_step_le hq A hℓ hμ a.val k y u hu.1 hU

/-- Exact positive pointed prefix mass, including an additional
condition constant on the marked continuation histories. -/
theorem measure_pointed_prefix_with_history_pos_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (ℓ k : ℕ) (x : ℕ → ℕ)
    (hp : 0 < x k) {y : ℕ} (hy : 0 < y) (S : Set PMap)
    (hS : ∀ (a : PointedWatchIndex A ℓ) {u v : PMap},
      u ∈ a.finiteCylinder → v ∈ a.finiteCylinder → PointedWatchAt A k a.1 u →
      (u ∈ S ↔ v ∈ S)) :
    pointedBoltzmannLaw q ℓ {u | (u ∈ S ∧ ∀ i ≤ k, A.perimPointed u i = x i) ∧
        A.perimPointed u (k+1) = y} =
      pointedBoltzmannLaw q ℓ {u | u ∈ S ∧ ∀ i ≤ k, A.perimPointed u i = x i} *
        perimeterAtom .pointed q γ (x k) y := by
  let μ := pointedBoltzmannLaw q ℓ
  let H := {u | u ∈ S ∧ ∀ i ≤ k, A.perimPointed u i = x i}
  let B := {u | u ∈ H ∧ A.perimPointed u (k+1) = y}
  let J := {a : PointedWatchIndex A ℓ // ∃ u ∈ a.finiteCylinder, PointedWatchAt A k a.1 u ∧ u ∈ H}
  let C (a : J) := a.val.finiteCylinder
  let : Countable (PointedWatchIndex A ℓ) := pointedWatchIndex_countable A ℓ
  have ht (a : J) {w : PMap} (hw : w ∈ C a) : PointedWatchAt A k a.val.1 w ∧ w ∈ H := by
    obtain ⟨u,huc,hU,hH⟩ := a.property
    let : Finite u.map.Dart := huc.2
    let : Finite w.map.Dart := hw.2
    obtain ⟨hW,hprefix⟩ := hU.transport hA huc.1 hw.1
    exact ⟨hW,(hS a.val huc hw hU).mp hH.1,fun i hi => (hprefix i hi).symm.trans (hH.2 i hi)⟩
  change μ B = μ H * _
  refine measure_eq_mul_of_continuation_cover C (fun _ => by trivial) (by trivial) ?_
    (fun _ h => h.1) (fun a _ h => (ht a h).2) ?_ ?_
  · intro a b
    by_cases h : Disjoint (C a) (C b)
    · exact Or.inr h
    · obtain ⟨w,ha,hb⟩ := not_disjoint_iff.mp h
      exact Or.inl (PointedWatchIndex.finiteCylinder_eq ha hb ((ht a ha).1.time_eq (ht b hb).1))
  · filter_upwards [ae_perimeter_pointedBoltzmann q ℓ,ae_pointedBoltzmann_finiteDart q ℓ]
      with w hw hf hH
    let : Finite w.map.Dart := hf
    obtain ⟨a,ha,hW⟩ := exists_pointedWatchIndex hA w hw (by rwa [hH.2 k le_rfl])
    exact mem_iUnion.mpr ⟨⟨a,w,⟨ha,hf⟩,hW,hH⟩,ha,hf⟩
  · intro a
    obtain ⟨u,huc,hU,hH⟩ := a.property
    let : Finite u.map.Dart := huc.2
    have he : B ∩ C a = C a ∩ {v | A.perimPointed v (k+1) = y} := by
      ext w
      exact ⟨fun hw => ⟨hw.2,hw.1.2⟩,fun hw => ⟨⟨(ht a hw.1).2,hw.2⟩,hw.1⟩⟩
    rw [he,← hH.2 k le_rfl]
    exact pointed_cylinder_step_eq hq A hA a.val u huc.1 hU hy

end GrowthFragmentationMartingales.T68W
