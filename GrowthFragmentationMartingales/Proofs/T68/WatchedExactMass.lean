/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchedMass
public import GrowthFragmentationMartingales.Proofs.T68.WatchedRealization

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

theorem ae_pointedBoltzmann_perimeter (q : ℕ → NNReal) (ℓ : ℕ) :
    ∀ᵐ p ∂pointedBoltzmannLaw q ℓ, p.map.perimeter = 2 * ℓ := by
  apply ae_iff.mpr
  rw [pointedBoltzmannLaw_apply]
  have h (x : allMapClasses ℓ) :
      (∑' _ : {a : (Quotient.out x.val).Vertex // ¬ (Quotient.out x.val).perimeter = 2 * ℓ},
        (Quotient.out x.val).weight q) = 0 := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.property
    have H := P61.mapClass_out_constraints ⟨x.val, hk⟩
    let : IsEmpty {a : (Quotient.out x.val).Vertex // ¬ (Quotient.out x.val).perimeter = 2 * ℓ} :=
      ⟨fun a => a.property H.2.1⟩
    exact tsum_empty
  simp only [Set.mem_ofPred_eq, h, tsum_zero, ENNReal.zero_div]

theorem ae_infiniteBoltzmann_perimeter {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, u.perimeter = 2 * ℓ := by
  let A := largestLayerAlgorithm
  let E := {u | (A.explore m 0).Same (A.explore u 0)}
  obtain ⟨R, hR⟩ := exploreEvent_ball_invariant A m 0
  have hmE : MeasurableSet E := measurableSet_of_ball_invariant R hR
  let : IsProbabilityMeasure μ := hμ.1
  have hμE : μ E = 1 := by
    have H := infiniteBoltzmann_explore hq A 0 ℓ hp hμ
    change μ E = _ at H
    have he : boltzmannLaw q ℓ E = 1 := cylinderMass_zero hq A hp
    rw [H, he, mul_one]
    have hn : fUp q γ ℓ ≠ 0 := (fUp_positive hq (by have := perimeter_pos m; omega)).ne'
    have hlen : m.boundary.length / 2 = ℓ := by rw [length_boundary, hp]; omega
    simp [EdgePeelingAlgorithm.explore, WithHoles.start, hlen, hn]
  have hae : ∀ᵐ u ∂μ, u ∈ E := (mem_ae_iff_prob_eq_one hmE).mpr hμE
  filter_upwards [hae] with u hu
  exact (perimeter_eq_of_same_history A 0 hu).symm.trans hp

/-- Exact projected singleton masses in the localization window. Both
observed events agree almost surely with their indexed marked cylinders. -/
theorem measure_watched_prefix {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {anchor n : ℕ} (h0 : 0 < anchor) (hn : 0 < n)
    (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i+1) : ℤ) = P i + (word i).increment) :
    let A := largestLayerAlgorithm
    let R := ∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)
    (∀ μ : Measure BMap, IsInfiniteBoltzmann q anchor μ →
      μ {u | orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) n =
        fun i => some (word i.val)} = R * ENNReal.ofReal (hUp (P n) / hUp anchor)) ∧
    pointedBoltzmannLaw q anchor
      {p | orientedPrefix A p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) n =
        fun i => some (word i.val)} = R * ENNReal.ofReal (hDown (P n) / hDown anchor) := by
  dsimp only
  let A := largestLayerAlgorithm
  obtain ⟨j, hslot, hInf, hPt⟩ := measure_markedGeometricWordEvent hq hθ h0 n P word hP hw hinc
  constructor
  · intro μ hμ
    rw [← hInf μ hμ]
    obtain ⟨v, hfin, hp, hv, _⟩ := exists_realized_word h0 n P word hP hw hinc
    let : Finite v.Dart := hfin
    have he := geometricWordEvent_eq_cylinder A P word hp hv
    apply measure_congr
    filter_upwards [ae_hasFiniteApproximants hμ, ae_infiniteBoltzmann_perimeter hq hp hμ,
      ae_unique_infinite_hole A n hq hp hμ] with u hum hup hu
    apply propext
    exact watched_iff_marked_geometric hum h0 hn P word hup hP hw hinc
      (fun z => (u.toRootedMap.inside z).Infinite) j (hslot u)
      (fun _ _ h i _ => exists_infinite_hole_of_terminal A u i h)
      (fun h b hb hib c hc hic => hu ((Set.ext_iff.mp he u).mp h) c hc hic b hb hib)
  · rw [← hPt]
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q anchor,
      ae_pointedBoltzmann_perimeter q anchor] with p hp hper
    let : Finite p.map.Dart := hp
    apply propext
    exact watched_iff_marked_geometric (finite_hasFiniteApproximants p.map) h0 hn P word hper hP hw hinc
      (fun a => p.pt ∈ fillingVertices a) j (hslot p.map)
      (fun _ hb hm _ hi => exists_pointed_hole_of_terminal A p hi hb hm)
      (fun _ b hb hmb c hc hmc => pointed_hole_unique A p n hc hb hmc hmb)

end GrowthFragmentationMartingales.T68
