/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SideSectors
public import GrowthFragmentationMartingales.Proofs.P63.PointedLaw

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)
variable (j : Fin (A.explore m n).holes.length) (B : ℕ → Set BMap)

/-- The filling rectangle with the infinite filling at the prescribed index. -/
def IndexedFillingEvent : Set BMap :=
  {u | (A.explore m n).Same (A.explore u n) ∧
    (∀ cy, (A.explore u n).holes[j.val]? = some cy → (u.toRootedMap.inside cy).Infinite) ∧
    HolesFilledIn (A.explore u n) B ∅}

private def sideRectangle (z : SideTests (m := m) A n j B) : Set BMap :=
  MixedFillingEvent A m n j (tupleRep A n (sideTuple A n j z.val)) (B j) ∩ InfiniteSupport

private theorem sideRectangle_subset (z : SideTests (m := m) A n j B) :
    sideRectangle A n j B z ⊆ sideSector A n j z.val :=
  fun _ h => ⟨h.1.1, h.2⟩

private theorem sideRectangle_measurable (hB : ∀ i, MeasurableSet (B i))
    (z : SideTests (m := m) A n j B) : MeasurableSet (sideRectangle A n j B z) := by
  unfold sideRectangle
  change MeasurableSet (_ ∩ ({u : BMap | HasFiniteApproximants u} ∩ {u : BMap | Infinite u.Dart}))
  rw [← inter_assoc]
  exact (measurableSet_mixed_inter_approx A m n j _ (tupleRep_finite A n _) (hB j)).inter
    measurableSet_infiniteDart

private theorem sideRectangle_pairwise :
    Pairwise (Disjoint on sideRectangle (m := m) A n j B) := by
  intro z y hzy
  refine (sideSector_pairwise (m := m) A n (i := ⟨j, z.val⟩) (j := ⟨j, y.val⟩) ?_).mono
    (sideRectangle_subset A n j B z) (sideRectangle_subset A n j B y)
  intro h
  exact hzy (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2))

private theorem sideRectangle_into_indexed (z : SideTests (m := m) A n j B) :
    sideRectangle A n j B z ⊆ IndexedFillingEvent (m := m) A n j B := by
  intro u hu
  have hv := sideRectangle_subset A n j B z hu
  have he := hv.1.1
  refine ⟨he, sideSector_marked_infinite A n j hv, ?_⟩
  intro i cy _ hc
  by_cases hi : i = j.val
  · subst i
    obtain ⟨d, hd, t, ht, ht'⟩ := hu.1.2
    have hc' : d = cy := Option.some.inj (hd.symm.trans hc)
    exact ⟨t, ht, hc' ▸ ht'⟩
  · let k : Fin (A.explore m n).holes.length :=
      ⟨i, (same_hole_count he).symm ▸ (List.getElem?_eq_some_iff.mp hc).1⟩
    have hk : k ≠ j := fun h => hi (congrArg Fin.val h)
    have hfill := hv.1.2 i cy hi hc
    change IsFilling cy (tupleRep A n (sideTuple A n j z.val) k.val).toRootedMap at hfill
    rw [tupleRep_fin A n _ k] at hfill
    exact ⟨_, z.property k hk, hfill⟩

private theorem indexed_into_sideRectangle (hB : ∀ i, MeasurableSet (B i))
    {u : BMap} (hu : u ∈ IndexedFillingEvent (m := m) A n j B)
    {k : Fin (A.explore m n).holes.length} {z : SideFillingTuple A n k}
    (hv : u ∈ sideSector A n k z) :
    u ∈ ⋃ y : SideTests (m := m) A n j B, sideRectangle A n j B y := by
  have hjk : j = k := by
    by_contra hjk
    let cy := matchingHole A n hu.1 j
    have hc : (A.explore u n).holes[j.val]? = some cy := matchingHole_lookup A n hu.1 j
    exact hu.2.1 cy hc (sideSector_side_finite A n k j hjk hv cy hc)
  subst k
  have htests : ∀ i : Fin (A.explore m n).holes.length, i ≠ j →
      Quotient.out (z i).val.val ∈ B i := by
    intro i hi
    let cy := matchingHole A n hu.1 i
    have hc : (A.explore u n).holes[i.val]? = some cy := matchingHole_lookup A n hu.1 i
    have hf := hv.1.2 i.val cy (fun h => hi (Fin.ext h)) hc
    rw [tupleRep_fin A n _ i] at hf
    obtain ⟨t, ht, hfill⟩ := hu.2.2 i.val cy (by simp) hc
    have hcy := (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)).nonempty
      cy (matchingHole_mem A n hu.1 i)
    exact (measurable_isoInvariant (hB i) (filling_unique hcy hf hfill)).mpr ht
  let cy := matchingHole A n hu.1 j
  have hc : (A.explore u n).holes[j.val]? = some cy := matchingHole_lookup A n hu.1 j
  exact mem_iUnion.mpr ⟨⟨z, htests⟩, ⟨⟨hv.1, cy, hc, hu.2.2 j.val cy (by simp) hc⟩, hv.2⟩⟩

private theorem ae_indexed_eq_union {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (hB : ∀ i, MeasurableSet (B i)) :
    IndexedFillingEvent (m := m) A n j B =ᵐ[μ]
      ⋃ y : SideTests (m := m) A n j B, sideRectangle A n j B y := by
  filter_upwards [ae_sideSector_cover A n hq ℓ hp hμ j] with u hu
  apply propext
  constructor
  · intro hx
    have hmem : u ∈ {w | (A.explore m n).Same (A.explore w n)} := hx.1
    obtain ⟨⟨k, z⟩, hz⟩ := mem_iUnion.mp ((Iff.of_eq hu).mpr hmem)
    exact indexed_into_sideRectangle A n j B hB hx hz
  · intro hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    exact sideRectangle_into_indexed A n j B z hz

private theorem measure_sideRectangle {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    {ν : Measure BMap} (hν : IsInfiniteBoltzmann q ((A.explore m n).holes[j].length / 2) ν)
    (hB : ∀ i, MeasurableSet (B i)) (z : SideTests (m := m) A n j B) :
    μ (sideRectangle A n j B z) = markedScale q γ ℓ (A.explore m n) j *
      (∏ i ∈ Finset.univ.erase j, (Quotient.out (z.val i).val.val).weight q) * ν (B j) := by
  have he : μ (sideRectangle A n j B z) =
      μ (MixedFillingEvent A m n j (tupleRep A n (sideTuple A n j z.val)) (B j)) := by
    apply measure_congr
    filter_upwards [ae_infiniteSupport hμ] with u hu
    exact propext ⟨And.left, fun h => ⟨h, hu⟩⟩
  rw [he, infiniteBoltzmann_mixedFillingEvent A m n j hq ℓ hp hμ _ hν (hB j),
    infiniteBoltzmann_fixedFillingEvent_factor hq A n ℓ hp hμ]

/-- Proposition 6.3 (iii), for all measurable filling tests. -/
theorem infiniteBoltzmann_explore_fillings {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) (U : ℕ → Measure BMap)
    (hU : ∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) (hℓ : 1 ≤ ℓ)
    (hB : ∀ i, MeasurableSet (B i)) :
    U ℓ (IndexedFillingEvent (m := m) A n j B) =
      U ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fUp q γ ((A.explore m n).holes[i].length / 2)) *
        ∏ i : Fin (A.explore m n).holes.length, if i = j then
          U ((A.explore m n).holes[i].length / 2) (B i)
        else boltzmannLaw q ((A.explore m n).holes[i].length / 2) (B i) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  have hL : 1 ≤ L j := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  have hμ := hU ℓ hℓ
  have hν := hU (L j) hL
  rw [measure_congr (ae_indexed_eq_union A n j B hq ℓ hp hμ hB),
    measure_iUnion (sideRectangle_pairwise A n j B) (sideRectangle_measurable A n j B hB)]
  simp only [measure_sideRectangle A n j B hq ℓ hp hμ hν hB]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_sideFilling_weights A n hq j B hB]
  let W (i : Fin e.holes.length) := if i = j then 1 else partWfull q (L i)
  let P (i : Fin e.holes.length) := if i = j then 1 else boltzmannLaw q (L i) (B i)
  have hprod : (∏ i : Fin e.holes.length, if i = j then 1 else
        partWfull q (L i) * boltzmannLaw q (L i) (B i)) = (∏ i, W i) * ∏ i, P i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j <;> simp [W, P, hi]
  rw [hprod, ← mul_assoc, markedScale_normalize hq A n ℓ hp hμ j, mul_assoc]
  congr 1
  rw [mul_comm (∏ i, P i), mul_prod_eq_prod_mul_at j]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [P, L, e]
  · simp [P, L, e, hi]

end GrowthFragmentationMartingales.P63
