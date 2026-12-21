/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedFixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteExploration

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- Under the infinite law, a particular tuple of finite side fillings
contributes the product of its weights times the remaining perimeter's
coefficient ratio. -/
theorem infiniteBoltzmann_fixedFillingEvent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ) (hp : m.perimeter = 2 * ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length) :
    μ (FixedFillingEvent A m n {j.val} (tupleRep A n z)) =
      ENNReal.ofReal ((tildeWeight q (A.explore m n)).toReal *
        (hUp ((A.explore m n).holes[j].length / 2) *
          γ ^ (-(((A.explore m n).holes[j].length / 2 : ℕ) : ℤ)) /
          (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
        (∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q).toReal) := by
  let e := A.explore m n
  let k := e.holes[j].length / 2
  let b := fixedFillingSize A n z j
  let S := FixedFillingEvent A m n {j.val} (tupleRep A n z)
  let W := (∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q).toReal
  let : IsProbabilityMeasure μ := hμ.1
  have hμS : μ S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ S)).trans_eq measure_univ)
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have hlim : Tendsto (fun N => (boltzmannSized q ℓ N S).toReal) atTop (𝓝 ((μ S).toReal)) :=
    (ENNReal.continuousAt_toReal hμS).tendsto.comp
      (tendsto_boltzmannSized_fixedFillingEvent hμ A m n {j.val} _ (tupleRep_finite A n z))
  have hr := ((partW_sub_ratio_tendsto hq hk hℓ b).const_mul (tildeWeight q e).toReal).mul_const W
  have heq : ∀ᶠ N in atTop,
      (tildeWeight q e).toReal * ((partW q k (N - b)).toReal / (partW q ℓ N).toReal) * W =
        (boltzmannSized q ℓ N S).toReal := by
    filter_upwards [eventually_ge_atTop b] with N hN
    change _ = (boltzmannSized q ℓ N (FixedFillingEvent A m n {j.val} (tupleRep A n z))).toReal
    rw [boltzmannSized_fixedFillingEvent A n ℓ q hp z j N hN]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    change (tildeWeight q e).toReal * ((partW q k (N - b)).toReal * (partW q ℓ N).toReal⁻¹) * W =
      ((tildeWeight q e).toReal * (partW q ℓ N).toReal⁻¹) * ((partW q k (N - b)).toReal * W)
    ac_rfl
  change μ S = ENNReal.ofReal ((tildeWeight q e).toReal * _ * W)
  rw [← tendsto_nhds_unique hlim (hr.congr' heq), ENNReal.ofReal_toReal hμS]

/-- Once every side filling is finite, an infinite completion has an
infinite interior at the single remaining hole. -/
theorem infinite_inside_of_fixedFillingEvent (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n : ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart)
    (j : Fin (A.explore m n).holes.length) {u : BMap}
    (hu : u ∈ FixedFillingEvent A m n {j.val} D) (hInf : Infinite u.Dart) :
    ∀ c, (A.explore u n).holes[j.val]? = some c → (u.toRootedMap.inside c).Infinite := by
  let e := A.explore u n
  let hr := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  obtain ⟨⟨f, hf⟩, hw⟩ := hu
  intro c hc
  change e.holes[j.val]? = some c at hc
  by_contra hn
  have hfc : (u.toRootedMap.inside c).Finite := Set.not_infinite.mp hn
  have hfaces (i : Fin e.holes.length) : (u.toRootedMap.inside e.holes[i]).Finite := by
    by_cases hi : i.val = j.val
    · have hci : e.holes[i.val]? = some e.holes[i] := List.getElem?_eq_getElem i.isLt
      have hci' := (congrArg (fun n : ℕ => e.holes[n]?) hi).symm.trans hci
      exact (Option.some.inj (hc.symm.trans hci')) ▸ hfc
    · obtain ⟨g, hg⟩ := hw i.val e.holes[i] hi (List.getElem?_eq_getElem i.isLt)
      let : Finite (D i.val).Dart := hD i.val
      apply (Set.finite_range (fun d => u.leftFace (g d))).subset
      intro G hG
      have hG' : u.leftFace G.out ∈ u.toRootedMap.inside e.holes[i] :=
        by rwa [show u.leftFace G.out = G from Quotient.out_eq G]
      obtain ⟨a, _, ha⟩ := hg.2.1.surjOn hG'
      exact ⟨a, (congrArg u.leftFace ha).trans (Quotient.out_eq G)⟩
  have hex : e.faces.Finite := by
    apply (Set.finite_range (fun d => u.leftFace (f d))).subset
    intro G hG
    have hg : G.out ∈ e.sides := by
      change u.leftFace G.out ∈ e.faces
      rwa [show u.leftFace G.out = G from Quotient.out_eq G]
    obtain ⟨a, _, ha⟩ := hf.bijOn.surjOn hg
    exact ⟨a, (congrArg u.leftFace ha).trans (Quotient.out_eq G)⟩
  have hcover : (univ : Set u.Face) ⊆ e.faces ∪ ⋃ i : Fin e.holes.length, u.toRootedMap.inside e.holes[i] := by
    intro G _
    rcases face_covered hr G with hG | ⟨d, hd, hG⟩
    · exact Or.inl hG
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hG⟩)
  let : Finite u.Face := Set.finite_univ_iff.mp ((hex.union (Set.finite_iUnion hfaces)).subset hcover)
  let : ∀ F : u.Face, Finite {d : u.Dart // u.leftFace d = F} := fun F =>
    ((u.face_finite F.out).subset (fun d (hd : u.leftFace d = F) => by
      have he : u.leftFace d = u.leftFace F.out :=
        hd.trans (show u.leftFace F.out = F from Quotient.out_eq F).symm
      exact (show u.face.SameCycle d F.out from Quotient.exact he).symm)).to_subtype
  exact hInf.not_finite (Finite.of_equiv _ (Equiv.sigmaFiberEquiv u.leftFace))

/-- On a side-filling event with one free index, requiring that index
to be infinite does not change its mass under the local limit. -/
theorem infiniteBoltzmann_markedFixedFillingEvent {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n : ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart)
    (j : Fin (A.explore m n).holes.length) :
    μ {u | u ∈ FixedFillingEvent A m n {j.val} D ∧
        ∀ c, (A.explore u n).holes[j.val]? = some c → (u.toRootedMap.inside c).Infinite} =
      μ (FixedFillingEvent A m n {j.val} D) := by
  apply measure_congr
  have H : ∀ᵐ u ∂μ, ¬ Finite u.Dart :=
    ae_iff.mpr (by simpa only [not_not] using infiniteBoltzmann_finiteDart_null hμ)
  filter_upwards [H] with u hu
  apply propext
  exact ⟨And.left, fun h => ⟨h, infinite_inside_of_fixedFillingEvent A n D hD j h
    (not_finite_iff_infinite.mp hu)⟩⟩

end GrowthFragmentationMartingales.P63
