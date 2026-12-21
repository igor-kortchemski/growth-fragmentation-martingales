/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedMixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteFixedFillings

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- At each positive perimeter the coefficient is nonzero at all
sufficiently large sizes. -/
theorem partW_eventually_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) : ∀ᶠ n in atTop, 0 < partW q k n := by
  have hγ := hq.2.2.1
  have hp := mul_pos (c0Const_pos hq) (mul_pos (hUp_pos hk) (by positivity : 0 < γ ^ (-(k : ℤ))))
  filter_upwards [(partW_rescaled_tendsto hq hk).eventually_const_lt hp] with n hn
  by_contra! h
  have hz : partW q k n = 0 := le_antisymm h bot_le
  rw [hz, ENNReal.toReal_zero, zero_div] at hn
  exact hn.false

/-- For prescribed finite side fillings, the remaining filling has the
local Boltzmann limit on every cylinder event, in joint-mass form. -/
theorem infiniteBoltzmann_mixedFillingEvent_cylinder {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length)
    {ν : Measure BMap} (hν : IsInfiniteBoltzmann q ((A.explore m n).holes[j].length / 2) ν)
    (r : ℕ) (t : BMap) :
    μ (MixedFillingEvent A m n j (tupleRep A n z) (mapCylinder r t)) =
      μ (FixedFillingEvent A m n {j.val} (tupleRep A n z)) * ν (mapCylinder r t) := by
  let e := A.explore m n
  let k := e.holes[j].length / 2
  let b := fixedFillingSize A n z j
  let D := tupleRep A n z
  let S := FixedFillingEvent A m n {j.val} D
  let B := mapCylinder r t
  let T := MixedFillingEvent A m n j D B
  let W := (∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q).toReal
  let C := (tildeWeight q e).toReal * (hUp k * γ ^ (-(k : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) * W
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  have hm (X : Set BMap) : μ X ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ X)).trans_eq measure_univ)
  have hn : ν B ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ B)).trans_eq measure_univ)
  have hBm : MeasurableSet B := MeasurableSpace.measurableSet_generateFrom ⟨r, t, rfl⟩
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have hlim : Tendsto (fun N => ((boltzmannSized q ℓ N) T).toReal) atTop (𝓝 ((μ T).toReal)) :=
    (ENNReal.continuousAt_toReal (hm T)).tendsto.comp
      (tendsto_boltzmannSized_mixedFillingEvent hμ A m n j D (tupleRep_finite A n z) r t)
  have hs : Tendsto (fun N => ((boltzmannSized q k (N - b)) B).toReal) atTop (𝓝 ((ν B).toReal)) :=
    ((ENNReal.continuousAt_toReal hn).tendsto.comp (hν.2 r t)).comp (tendsto_sub_atTop_nat b)
  have hr := ((partW_sub_ratio_tendsto hq hk hℓ b).const_mul (tildeWeight q e).toReal).mul_const W
  have heq : ∀ᶠ N in atTop,
      (tildeWeight q e).toReal * ((partW q k (N - b)).toReal / (partW q ℓ N).toReal) * W *
          ((boltzmannSized q k (N - b)) B).toReal =
        ((boltzmannSized q ℓ N) T).toReal := by
    filter_upwards [eventually_ge_atTop b, (tendsto_sub_atTop_nat b).eventually (partW_eventually_pos hq hk)]
      with N hN hpos
    have hh : (∑' a : {x : mapClasses k (N - b) // Quotient.out x.val ∈ B},
        (Quotient.out a.val.val).weight q) = partW q k (N - b) * boltzmannSized q k (N - b) B := by
      rw [boltzmannSized_apply_finiteIsoInvariant q k (N - b) (measurable_finiteIsoInvariant hBm)]
      exact (ENNReal.mul_div_cancel hpos.ne' (partW_ne_top hq hk (N - b))).symm
    change _ = (boltzmannSized q ℓ N (MixedFillingEvent A m n j (tupleRep A n z) B)).toReal
    rw [boltzmannSized_mixedFillingEvent A n ℓ q hp z j N hN B hBm]
    change _ = (tildeWeight q e / partW q ℓ N *
      ((∑' a : {x : mapClasses k (N - b) // Quotient.out x.val ∈ B},
        (Quotient.out a.val.val).weight q) *
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q)).toReal
    rw [hh]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    change (tildeWeight q e).toReal * ((partW q k (N - b)).toReal * (partW q ℓ N).toReal⁻¹) * W *
        ((boltzmannSized q k (N - b)) B).toReal =
      ((tildeWeight q e).toReal * (partW q ℓ N).toReal⁻¹) *
        ((partW q k (N - b)).toReal * ((boltzmannSized q k (N - b)) B).toReal * W)
    ac_rfl
  have hf : μ S = ENNReal.ofReal C := infiniteBoltzmann_fixedFillingEvent hq A n ℓ hp hμ z j
  have hγ := hq.2.2.1
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (mul_nonneg (hUp_pos hk).le (by positivity))
        (mul_nonneg (hUp_pos hℓ).le (by positivity)))) ENNReal.toReal_nonneg
  change μ T = μ S * ν B
  apply (ENNReal.toReal_eq_toReal_iff' (hm T) (ENNReal.mul_ne_top (hm S) hn)).mp
  rw [tendsto_nhds_unique hlim ((hr.mul hs).congr' heq), ENNReal.toReal_mul, hf, ENNReal.toReal_ofReal hC]

/-- The marked cylinder event has the same mass after explicitly
requiring an infinite interior at the marked hole. -/
theorem infiniteBoltzmann_markedMixedFillingEvent {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n : ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart)
    (j : Fin (A.explore m n).holes.length) (B : Set BMap) :
    μ {u | u ∈ MixedFillingEvent A m n j D B ∧
        ∀ c, (A.explore u n).holes[j.val]? = some c → (u.toRootedMap.inside c).Infinite} =
      μ (MixedFillingEvent A m n j D B) := by
  apply measure_congr
  have H : ∀ᵐ u ∂μ, ¬ Finite u.Dart :=
    ae_iff.mpr (by simpa only [not_not] using infiniteBoltzmann_finiteDart_null hμ)
  filter_upwards [H] with u hu
  apply propext
  exact ⟨And.left, fun h => ⟨h, infinite_inside_of_fixedFillingEvent A n D hD j h.1
    (not_finite_iff_infinite.mp hu)⟩⟩

end GrowthFragmentationMartingales.P63
