/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedLaw

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P63

/-- A local limit of size-conditioned Boltzmann laws gives zero mass to
each finite map class. -/
theorem infiniteBoltzmann_finiteIsoClass_null {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (m : BMap) [Finite m.Dart] :
    μ {u | m.Iso u} = 0 := by
  obtain ⟨r, hr⟩ := finiteIsoClass_eq_cylinder m
  let S : Set BMap := {u | m.Iso u}
  have hlim : Tendsto (fun N => boltzmannSized q ℓ N S) atTop (𝓝 (μ S)) := by
    change Tendsto (fun N => boltzmannSized q ℓ N {u | m.Iso u}) atTop (𝓝 (μ {u | m.Iso u}))
    rw [hr]
    exact hμ.2 r m
  have hS : FiniteIsoInvariant S := by
    intro u v _ huv
    exact ⟨fun h => BMap.isoSetoid.trans h huv,
      fun h => BMap.isoSetoid.trans h (BMap.isoSetoid.symm huv)⟩
  have hz : (fun N => boltzmannSized q ℓ N S) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop (Nat.card m.Vertex)] with N hN
    rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N hS]
    have hn : (∑' x : {x : mapClasses ℓ N // Quotient.out x.val ∈ S},
        (Quotient.out x.val.val).weight q) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro x
      obtain ⟨_, _, hcard⟩ := P61.mapClass_out_constraints x.val
      obtain ⟨F⟩ := nonempty_mapIso x.property
      exact False.elim (hN.ne ((Nat.card_congr F.vertices).trans hcard))
    rw [hn, ENNReal.zero_div]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hz.symm)

/-- The finite maps form the countable union of their rooted
isomorphism classes. -/
theorem finiteDart_eq_iUnion :
    {m : BMap | Finite m.Dart} =
      ⋃ x : (Σ k : ℕ, allMapClasses k), {m : BMap | (Quotient.out x.2.val).Iso m} := by
  ext m
  constructor
  · intro hm
    let : Finite m.Dart := hm
    let e := WithHoles.start m.toRootedMap
    have hc : m.boundary ∈ e.holes := List.mem_singleton.mpr rfl
    have he := cutRootedMap_even_perimeter (frontier_start m (perimeter_pos m)) hc
    rw [cutRootedMap_perimeter, length_boundary] at he
    obtain ⟨k, hk⟩ := he
    have hp : m.perimeter = 2 * k := by omega
    let x : allMapClasses k := ⟨Quotient.mk BMap.isoSetoid m, Set.mem_iUnion.mpr
      ⟨Nat.card m.Vertex, m, ⟨hm, hp, rfl⟩, rfl⟩⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨k, x⟩, ?_⟩
    change (Quotient.out (Quotient.mk BMap.isoSetoid m)).Iso m
    exact Quotient.exact (Quotient.out_eq (Quotient.mk BMap.isoSetoid m))
  · intro hm
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hm
    obtain ⟨F⟩ := nonempty_mapIso hx
    let : Finite (Quotient.out x.2.val).Dart := allMapClasses_out_finite x.2
    exact Finite.of_equiv _ F.darts

theorem measurableSet_finiteDart : MeasurableSet {m : BMap | Finite m.Dart} := by
  let : ∀ k, Countable (allMapClasses k) := countable_allMapClasses
  rw [finiteDart_eq_iUnion]
  apply MeasurableSet.iUnion
  intro x
  let : Finite (Quotient.out x.2.val).Dart := allMapClasses_out_finite x.2
  exact measurable_finiteIsoClass _

/-- The probability of a finite map under a local limit of the size-conditioned
Boltzmann laws is zero. -/
theorem infiniteBoltzmann_finiteDart_null {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) : μ {m : BMap | Finite m.Dart} = 0 := by
  let : ∀ k, Countable (allMapClasses k) := countable_allMapClasses
  rw [finiteDart_eq_iUnion]
  apply measure_iUnion_null
  intro x
  let : Finite (Quotient.out x.2.val).Dart := allMapClasses_out_finite x.2
  exact infiniteBoltzmann_finiteIsoClass_null hμ _

/-- The exploration event in eq:peellaw2 is null when no holes remain. -/
theorem infiniteBoltzmann_explore_no_holes {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (A : EdgePeelingAlgorithm) (m : BMap)
    [Finite m.Dart] (n : ℕ) (he : (A.explore m n).holes = []) :
    μ {u | (A.explore m n).Same (A.explore u n)} = 0 := by
  have hS : {u | (A.explore m n).Same (A.explore u n)} = {u | m.Iso u} := by
    ext u
    exact explore_same_iff_iso_of_no_holes A n he
  rw [hS]
  exact infiniteBoltzmann_finiteIsoClass_null hμ m

end GrowthFragmentationMartingales.P63
