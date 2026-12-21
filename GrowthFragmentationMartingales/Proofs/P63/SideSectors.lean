/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.MarkedPushforward
public import GrowthFragmentationMartingales.Proofs.P63.SideFillingSums

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- The common full-measure support for the cut-outs of infinite maps. -/
def InfiniteSupport : Set BMap := {u | HasFiniteApproximants u ∧ Infinite u.Dart}

theorem measurableSet_infiniteDart : MeasurableSet {u : BMap | Infinite u.Dart} := by
  convert measurableSet_finiteDart.compl using 1
  ext u
  exact not_finite_iff_infinite.symm

theorem measurableSet_infiniteSupport : MeasurableSet InfiniteSupport :=
  measurableSet_hasFiniteApproximants.inter measurableSet_infiniteDart

theorem ae_infiniteSupport {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) : ∀ᵐ u ∂μ, u ∈ InfiniteSupport := by
  have hi : ∀ᵐ u ∂μ, ¬ Finite u.Dart := by
    exact ae_iff.mpr (by simpa only [not_not] using infiniteBoltzmann_finiteDart_null hμ)
  filter_upwards [ae_hasFiniteApproximants hμ, hi] with u ha hu
  exact ⟨ha, not_finite_iff_infinite.mp hu⟩

theorem filling_inside_finite {u t : BMap} [Finite t.Dart] {c : List u.Dart}
    (h : IsFilling c t.toRootedMap) : (u.toRootedMap.inside c).Finite := by
  obtain ⟨g, hg⟩ := h
  apply (Set.finite_range (fun d => u.leftFace (g d))).subset
  intro G hG
  have hG' : u.leftFace G.out ∈ u.toRootedMap.inside c :=
    by rwa [show u.leftFace G.out = G from Quotient.out_eq G]
  obtain ⟨a, _, ha⟩ := hg.2.1.surjOn hG'
  exact ⟨a, (congrArg u.leftFace ha).trans (Quotient.out_eq G)⟩

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)

/-- A fixed tuple of finite side fillings on the infinite support. -/
def sideSector (j : Fin (A.explore m n).holes.length) (z : SideFillingTuple A n j) : Set BMap :=
  FixedFillingEvent A m n {j.val} (tupleRep A n (sideTuple A n j z)) ∩ InfiniteSupport

theorem measurableSet_sideSector (j : Fin (A.explore m n).holes.length)
    (z : SideFillingTuple A n j) : MeasurableSet (sideSector A n j z) :=
  (measurableSet_fixedFillingEvent A m n _ _ (tupleRep_finite A n _)).inter
    measurableSet_infiniteSupport

theorem sideSector_marked_infinite (j : Fin (A.explore m n).holes.length)
    {z : SideFillingTuple A n j} {u : BMap} (hu : u ∈ sideSector A n j z) :
    ∀ c, (A.explore u n).holes[j.val]? = some c → (u.toRootedMap.inside c).Infinite :=
  infinite_inside_of_fixedFillingEvent A n _ (tupleRep_finite A n _) j hu.1 hu.2.2

theorem sideSector_side_finite (j i : Fin (A.explore m n).holes.length) (hij : i ≠ j)
    {z : SideFillingTuple A n j} {u : BMap} (hu : u ∈ sideSector A n j z) :
    ∀ c, (A.explore u n).holes[i.val]? = some c → (u.toRootedMap.inside c).Finite := by
  intro c hc
  let : Finite (tupleRep A n (sideTuple A n j z) i.val).Dart := tupleRep_finite A n _ _
  exact filling_inside_finite (hu.1.2 i.val c (fun h => hij (Fin.ext h)) hc)

theorem sideSector_pairwise :
    Pairwise (Disjoint on fun a : Σ j, SideFillingTuple (m := m) A n j => sideSector A n a.1 a.2) := by
  rintro ⟨j, z⟩ ⟨k, y⟩ hne
  refine disjoint_left.mpr fun u hu hv => hne ?_
  have hsame := hu.1.1
  have hjk : j = k := by
    by_contra hij
    let cy := matchingHole A n hsame j
    have hc : (A.explore u n).holes[j.val]? = some cy := matchingHole_lookup A n hsame j
    exact (sideSector_marked_infinite A n j hu cy hc)
      (sideSector_side_finite A n k j hij hv cy hc)
  subst k
  congr 1
  funext i
  apply Subtype.ext
  by_cases hi : i = j
  · exact ((z i).property hi).trans ((y i).property hi).symm
  · let cy := matchingHole A n hsame i
    have hc : (A.explore u n).holes[i.val]? = some cy := matchingHole_lookup A n hsame i
    have hn : i.val ∉ ({j.val} : Set ℕ) := fun h => hi (Fin.ext h)
    have hz := hu.1.2 i.val cy hn hc
    have hy := hv.1.2 i.val cy hn hc
    rw [tupleRep_fin A n _ i] at hz hy
    have hcy := (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)).nonempty
      cy (matchingHole_mem A n hsame i)
    exact Subtype.ext ((Quotient.out_eq _).symm.trans <|
      (Quotient.sound (filling_unique hcy hz hy)).trans (Quotient.out_eq _))

theorem measure_sideSector {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (j : Fin (A.explore m n).holes.length)
    (z : SideFillingTuple A n j) :
    μ (sideSector A n j z) = μ (FixedFillingEvent A m n {j.val} (tupleRep A n (sideTuple A n j z))) := by
  apply measure_congr
  filter_upwards [ae_infiniteSupport hμ] with u hu
  exact propext ⟨And.left, fun h => ⟨h, hu⟩⟩

theorem tsum_sideSector {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    (∑' z : SideFillingTuple (m := m) A n j, μ (sideSector A n j z)) =
      μ {u | (A.explore m n).Same (A.explore u n)} *
        ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fUp q γ ((A.explore m n).holes[i].length / 2)) := by
  simp only [measure_sideSector A n hμ, infiniteBoltzmann_fixedFillingEvent_factor hq A n ℓ hp hμ]
  rw [ENNReal.tsum_mul_left]
  let E : SideTests (m := m) A n j (fun _ => univ) ≃ SideFillingTuple (m := m) A n j :=
    ⟨Subtype.val, fun z => ⟨z, fun _ _ => mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  have h : (∑' z : SideTests (m := m) A n j (fun _ => univ),
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z.val i).val.val).weight q) =
      (∑' z : SideFillingTuple (m := m) A n j,
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val.val).weight q) :=
    E.tsum_eq (fun z => ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val.val).weight q)
  rw [← h, tsum_sideFilling_weights A n hq j (fun _ => univ) (fun _ => MeasurableSet.univ)]
  have hL (i : Fin (A.explore m n).holes.length) : 0 < (A.explore m n).holes[i].length / 2 :=
    hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
  simp only [finiteBoltzmann_univ hq (hL _), mul_one]
  exact markedScale_normalize hq A n ℓ hp hμ j

/-- The disjoint sectors exhaust the exploration event up to a null set. -/
theorem ae_sideSector_cover {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j₀ : Fin (A.explore m n).holes.length) :
    (⋃ a : Σ j, SideFillingTuple (m := m) A n j, sideSector A n a.1 a.2) =ᵐ[μ]
      {u | (A.explore m n).Same (A.explore u n)} := by
  let S : Set BMap := {u | (A.explore m n).Same (A.explore u n)}
  let f (i : Fin (A.explore m n).holes.length) :=
    fUp q γ ((A.explore m n).holes[i].length / 2)
  have hf i : 0 < f i := fUp_pos hq (hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt))
  have hs : 0 < ∑ i, f i :=
    Finset.sum_pos' (fun i _ => (hf i).le) ⟨j₀, Finset.mem_univ _, hf j₀⟩
  let V := ⋃ a : Σ j, SideFillingTuple (m := m) A n j, sideSector A n a.1 a.2
  have hV : V ⊆ S := by
    intro u hu
    obtain ⟨a, ha⟩ := mem_iUnion.mp hu
    exact ha.1.1
  have hmV : MeasurableSet V := MeasurableSet.iUnion fun a => measurableSet_sideSector A n a.1 a.2
  have hm : μ V = μ S := by
    change μ (⋃ a : Σ j, SideFillingTuple (m := m) A n j, sideSector A n a.1 a.2) = μ S
    rw [measure_iUnion (sideSector_pairwise (m := m) A n) (fun a => measurableSet_sideSector A n a.1 a.2),
      ENNReal.tsum_sigma', tsum_fintype]
    simp only [tsum_sideSector A n hq ℓ hp hμ]
    change (∑ i, μ S * ENNReal.ofReal (f i / ∑ k, f k)) = μ S
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hf i).le hs.le),
      ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one, mul_one]
  let : IsProbabilityMeasure μ := hμ.1
  exact ae_eq_of_subset_of_measure_ge hV hm.ge hmV.nullMeasurableSet (measure_ne_top μ S)

end GrowthFragmentationMartingales.P63
