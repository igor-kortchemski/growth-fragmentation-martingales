/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteIndexed
public import GrowthFragmentationMartingales.Proofs.P63.PointedConditional
public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import GrowthFragmentationMartingales.Proofs.Weights.Nondegenerate
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

private theorem slot_test_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (h : CutGeometry e) (j : ℕ) (B : Set BMap) :
    HolesFilledIn e (fun i => if i = j then B else univ) ∅ ↔
      ∀ c, e.holes[j]? = some c → ∃ v ∈ B, IsFilling c v.toRootedMap := by
  constructor
  · intro H c hc
    simpa only [ite_true] using H j c (notMem_empty j) hc
  · intro H i c _ hc
    by_cases hi : i = j
    · subst i
      simpa only [ite_true] using H c hc
    · have hmem := List.mem_of_getElem? hc
      exact ⟨h.filling hmem, by simp [hi], h.isFilling hmem⟩

private theorem holesFilledIn_univ {m : BMap} {e : WithHoles m.toRootedMap}
    (h : CutGeometry e) (J : Set ℕ) : HolesFilledIn e (fun _ => univ) J := by
  intro i c _ hc
  have hmem := List.mem_of_getElem? hc
  exact ⟨h.filling hmem, mem_univ _, h.isFilling hmem⟩

private theorem ordinary_filling_prob {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)
    (i : Fin (A.explore m n).holes.length) :
    IsProbabilityMeasure (boltzmannLaw q ((A.explore m n).holes[i].length / 2)) := by
  have hi := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt)
  exact N12.boltzmannLaw_prob q hi (partWfull_pos hq hi) (partWfull_ne_top hq hi).lt_top

/-- On a fixed history, the ordinary filling at a specified slot has the
ordinary Boltzmann law at its own half-perimeter. -/
theorem measure_ordinary_restart {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) (n : ℕ) (j : Fin (A.explore m n).holes.length)
    {B : Set BMap} (hB : MeasurableSet B) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        ∀ c, (A.explore u n).holes[j.val]? = some c → ∃ v ∈ B, IsFilling c v.toRootedMap} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        boltzmannLaw q ((A.explore m n).holes[j].length / 2) B := by
  let tests (i : ℕ) : Set BMap := if i = j.val then B else univ
  have htest (i : ℕ) : MeasurableSet (tests i) := by
    by_cases hi : i = j.val <;> simp [tests, hi, hB]
  calc
    _ = boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        HolesFilledIn (A.explore u n) tests ∅} := by
      apply measure_congr
      filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with u hu
      ext
      constructor
      · rintro ⟨hs, hslot⟩
        let : Finite u.Dart := hu.1
        exact ⟨hs, (slot_test_iff (explore_cutGeometry A n hs (finite_hasFiniteApproximants u))
          j.val B).mpr hslot⟩
      · rintro ⟨hs, hall⟩
        let : Finite u.Dart := hu.1
        exact ⟨hs, (slot_test_iff (explore_cutGeometry A n hs (finite_hasFiniteApproximants u))
          j.val B).mp hall⟩
    _ = _ := by
      rw [boltzmannLaw_explore_fillings hq A n ℓ hp tests htest]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp [tests]
      · intro i _ hi
        let : IsProbabilityMeasure (boltzmannLaw q ((A.explore m n).holes[i].length / 2)) :=
          ordinary_filling_prob hq A n i
        have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
        simp [tests, hne]
      · simp

/-- On a fixed history and marked slot, the pointed filling has the
pointed Boltzmann law at its own half-perimeter. -/
theorem measure_pointed_restart {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) (n : ℕ) (j : Fin (A.explore m n).holes.length)
    {B : Set PMap} (hB : PMap.IsIsoInvariant B) :
    let E (S : Set PMap) := {u | (A.explore m n).Same (A.explore u.map n) ∧
      PointedInHole A n j.val S u}
    pointedBoltzmannLaw q ℓ (E B) =
      pointedBoltzmannLaw q ℓ (E univ) *
        pointedBoltzmannLaw q ((A.explore m n).holes[j].length / 2) B := by
  dsimp only
  let E (S : Set PMap) := {u | (A.explore m n).Same (A.explore u.map n) ∧
    PointedInHole A n j.val S u}
  let k := (A.explore m n).holes[j].length / 2
  let C := pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
    u.pt ∉ internalVertexSet (A.explore u.map n)} *
    ENNReal.ofReal (fDown q γ k /
      ∑ i : Fin (A.explore m n).holes.length, fDown q γ ((A.explore m n).holes[i].length / 2))
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q k) :=
    N12.pointedBoltzmannLaw_prob q hk (partWpt_pos hq hk) (partWpt_ne_top hq hk).lt_top
  have H (S : Set PMap) (hS : PMap.IsIsoInvariant S) :
      pointedBoltzmannLaw q ℓ (E S) = C * pointedBoltzmannLaw q k S := by
    calc
      _ = pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
          PointedInHole A n j.val S u ∧ HolesFilledIn (A.explore u.map n) (fun _ => univ) {j.val}} := by
        apply measure_congr
        filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
        let : Finite u.map.Dart := hu
        exact propext ⟨fun ⟨hs, hm⟩ => ⟨hs, hm, holesFilledIn_univ
          (explore_cutGeometry A n hs (finite_hasFiniteApproximants u.map)) _⟩,
          fun ⟨hs, hm, _⟩ => ⟨hs, hm⟩⟩
      _ = _ := by
        rw [pointedBoltzmannLaw_explore_fillings hq A n ℓ hp _ (fun _ => MeasurableSet.univ) S hS j]
        change C * pointedBoltzmannLaw q k S * _ = _
        have hon (i : Fin (A.explore m n).holes.length) :
            boltzmannLaw q ((A.explore m n).holes[i].length / 2) univ = 1 :=
          (ordinary_filling_prob hq A n i).measure_univ
        simp only [hon, ite_self, Finset.prod_const_one, mul_one]
  change pointedBoltzmannLaw q ℓ (E B) = pointedBoltzmannLaw q ℓ (E univ) * pointedBoltzmannLaw q k B
  rw [H B hB, H univ (by intro; simp), measure_univ, mul_one]

/-- On a fixed history and infinite slot, the infinite filling has its own
infinite Boltzmann law. This identity holds on every measurable test. -/
theorem measure_infinite_restart {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) (n : ℕ) (j : Fin (A.explore m n).holes.length)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {B : Set BMap} (hB : MeasurableSet B) :
    let tests (S : Set BMap) (i : ℕ) := if i = j.val then S else univ
    U ℓ (IndexedFillingEvent (m := m) A n j (tests B)) =
      U ℓ (IndexedFillingEvent (m := m) A n j (tests univ)) *
        U ((A.explore m n).holes[j].length / 2) B := by
  dsimp only
  let tests (S : Set BMap) (i : ℕ) := if i = j.val then S else univ
  let k := (A.explore m n).holes[j].length / 2
  let C := U ℓ {u | (A.explore m n).Same (A.explore u n)} *
    ENNReal.ofReal (fUp q γ k /
      ∑ i : Fin (A.explore m n).holes.length, fUp q γ ((A.explore m n).holes[i].length / 2))
  have hk : 1 ≤ k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  have hℓ : 1 ≤ ℓ := by have := perimeter_pos m; omega
  let : IsProbabilityMeasure (U k) := (hU k hk).1
  have H (S : Set BMap) (hS : MeasurableSet S) :
      U ℓ (IndexedFillingEvent (m := m) A n j (tests S)) = C * U k S := by
    have htest (i : ℕ) : MeasurableSet (tests S i) := by
      by_cases hi : i = j.val <;> simp [tests, hi, hS]
    rw [infiniteBoltzmann_explore_fillings A n j (tests S) hq ℓ hp U hU hℓ htest]
    change C * _ = C * U k S
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [tests, k]
    · intro i _ hi
      let : IsProbabilityMeasure (boltzmannLaw q ((A.explore m n).holes[i].length / 2)) :=
        ordinary_filling_prob hq A n i
      have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
      simp [tests, hi, hne]
    · simp
  rw [H B hB, H univ MeasurableSet.univ, measure_univ, mul_one]

end GrowthFragmentationMartingales.T68
