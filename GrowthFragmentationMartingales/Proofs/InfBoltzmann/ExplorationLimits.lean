/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteExploration

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

set_option maxHeartbeats 800000 in
private theorem eventually_sized_closed_exploration_zero
    (q : ℕ → ℝ≥0) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)
    (hp : m.perimeter = 2 * ℓ) (he : (A.explore m n).holes = []) :
    ∀ᶠ N in atTop, boltzmannSized q ℓ N {u | (A.explore m n).Same (A.explore u n)} = 0 := by
  let e := A.explore m n
  let : IsEmpty (Fin e.holes.length) := by
    change IsEmpty (Fin (A.explore m n).holes.length)
    rw [he]
    exact Fin.isEmpty
  filter_upwards [eventually_gt_atTop (internalVertices e)] with N hN
  rw [boltzmannSized_explore_convolution A n ℓ N q hp]
  change tildeWeight q e / partW q ℓ N *
      (∑' s : {s : Fin e.holes.length → ℕ // internalVertices e + ∑ i, s i = N},
        ∏ i, partW q (e.holes[i].length / 2) (s.val i)) = 0
  have : IsEmpty {s : Fin e.holes.length → ℕ // internalVertices e + ∑ i, s i = N} :=
    ⟨fun s => hN.ne (by simpa only [Finset.sum_of_isEmpty, add_zero] using s.property)⟩
  rw [tsum_empty, mul_zero]

/-- Each finite exploration event has a size-conditioned limit. Each term in
the limit corresponds to the hole whose filling carries the diverging size. -/
theorem tendsto_sized_exploration {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    Tendsto (fun N => boltzmannSized q ℓ N {u | e.Same (A.explore u n)}) atTop
      (𝓝 (ENNReal.ofReal ((tildeWeight q e).toReal *
        ∑ i, (hUp (L i) * γ ^ (-(L i : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
          (∏ j, if j = i then 1 else partWfull q (L j)).toReal))) := by
  dsimp only
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let S : Set BMap := {u | e.Same (A.explore u n)}
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  by_cases hK : 0 < e.holes.length
  · have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    have hL (i : Fin e.holes.length) : 0 < L i :=
      hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
    have hconv := (normalized_convolution_tendsto hq hK L hL hℓ (internalVertices e)).const_mul
      (tildeWeight q e).toReal
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv).congr
    intro N
    have hfin : boltzmannSized q ℓ N S ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (subset_univ S)).trans (boltzmannSized_univ_le_one q ℓ N))
    change ENNReal.ofReal _ = boltzmannSized q ℓ N S
    rw [← ENNReal.ofReal_toReal hfin]
    apply congrArg ENNReal.ofReal
    change _ = (boltzmannSized q ℓ N {u | (A.explore m n).Same (A.explore u n)}).toReal
    rw [boltzmannSized_explore_convolution A n ℓ N q hp]
    simp only [ENNReal.toReal_mul, div_eq_mul_inv]
    ac_rfl
  · have he : e.holes = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hK)
    have : IsEmpty (Fin e.holes.length) := by
      rw [he]
      exact Fin.isEmpty
    change Tendsto (fun N => boltzmannSized q ℓ N S) atTop
      (𝓝 (ENNReal.ofReal ((tildeWeight q e).toReal *
        ∑ i : Fin e.holes.length, (hUp (L i) * γ ^ (-(L i : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
          (∏ j, if j = i then 1 else partWfull q (L j)).toReal)))
    rw [Finset.sum_of_isEmpty, mul_zero, ENNReal.ofReal_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_sized_closed_exploration_zero q A n ℓ hp he] with N hN
    exact hN.symm

end GrowthFragmentationMartingales.InfBoltzmann
