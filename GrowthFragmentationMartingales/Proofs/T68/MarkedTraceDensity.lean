/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedCylinderDensity
public import GrowthFragmentationMartingales.Proofs.T68.MarkedStoppedHistory

public section

open Function Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.P66 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- Two families of cylinders indexed by the same countable data can be
summed even when the indexing includes duplicate representatives. -/
theorem measure_iUnion_le_mul_of_paired_cylinders {V W I : Type*}
    [MeasurableSpace V] [MeasurableSpace W] [Countable I]
    {μ : Measure V} {ν : Measure W} (C : I → Set V) (D : I → Set W)
    (hD : ∀ i, NullMeasurableSet (D i) ν)
    (hpair : ∀ i j, (C i = C j ∧ D i = D j) ∨ Disjoint (D i) (D j))
    {r : ℝ≥0∞} (hbound : ∀ i, μ (C i) ≤ r * ν (D i)) :
    μ (⋃ i, C i) ≤ r * ν (⋃ i, D i) := by
  let J := range (fun i => (C i,D i))
  let : Countable J := (countable_range _).to_subtype
  have hd : Pairwise (Disjoint on (fun j : J => j.val.2)) := by
    intro i j hij
    obtain ⟨a,ha⟩ := i.property
    obtain ⟨b,hb⟩ := j.property
    rcases hpair a b with ⟨hc,hd⟩ | he
    · exact (hij (Subtype.ext (ha.symm.trans ((Prod.ext hc hd).trans hb)))).elim
    · change Disjoint i.val.2 j.val.2
      rw [← ha,← hb]
      exact he
  have hm (j : J) : NullMeasurableSet j.val.2 ν := by
    obtain ⟨i,hi⟩ := j.property
    exact (congrArg Prod.snd hi) ▸ hD i
  have hB (j : J) : μ j.val.1 ≤ r * ν j.val.2 := by
    obtain ⟨i,hi⟩ := j.property
    rw [← hi]
    exact hbound i
  have hCeq : (⋃ i, C i) = ⋃ j : J, j.val.1 := by
    ext x
    exact ⟨fun h => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨(C i,D i),mem_range_self i⟩,hi⟩,
      fun h => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        obtain ⟨i,hi⟩ := j.property
        have he : C i = j.val.1 := congrArg Prod.fst hi
        exact mem_iUnion.mpr ⟨i,he.symm ▸ hj⟩⟩
  have hDeq : (⋃ j : J, j.val.2) ⊆ ⋃ i, D i := by
    intro x h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,hi⟩ := j.property
    have he : D i = j.val.2 := congrArg Prod.snd hi
    exact mem_iUnion.mpr ⟨i,he.symm ▸ hj⟩
  rw [hCeq]
  calc
    _ ≤ ∑' j : J, μ j.val.1 := measure_iUnion_le _
    _ ≤ ∑' j : J, r * ν j.val.2 := ENNReal.tsum_le_tsum hB
    _ = r * ν (⋃ j : J, j.val.2) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion₀ (fun i j hij => (hd hij).aedisjoint) hm]
    _ ≤ _ := mul_le_mul_right (measure_mono hDeq) _

/-- The perimeter trace through two matching terminal marked histories
is identical at every global exploration index through the terminal time. -/
theorem marked_trace_eq_of_common_history {A : EdgePeelingAlgorithm} {m u v : BMap} [Finite m.Dart]
    {n : ℕ} {a : Fin (A.explore m n).holes.length}
    (hu : (A.explore m n).Same (A.explore u n)) (hv : (A.explore m n).Same (A.explore v n))
    {mu : List u.Dart → Prop} {mv : List v.Dart → Prop}
    (T : FrontierMark A u mu n) (S : FrontierMark A v mv n)
    (hT : (A.explore u n).holes[a.val]? = some (T.hole n))
    (hS : (A.explore v n).holes[a.val]? = some (S.hole n)) :
    ∀ j ≤ n, (T.hole j).length = (S.hole j).length := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  obtain ⟨e,H,he⟩ := exists_peelHistoryMap_of_common_reference A hf hg
  have hh (w : BMap) {f : m.Dart → w.Dart} (hf : IsIso f (A.explore m n) (A.explore w n))
      {b : List w.Dart} (h : (A.explore w n).holes[a.val]? = some b) :
      b = ((A.explore m n).holes[a]).map (across f) := by
    rw [hf.holes,List.getElem?_map,List.getElem?_eq_getElem a.isLt,Option.map_some] at h
    exact (Option.some.inj h).symm
  have ht : (T.hole n).map e = S.hole n := by
    rw [hh u hf hT,hh v hg hS]
    exact he n le_rfl _ (List.getElem_mem a.isLt)
  intro j hj
  rw [← T.map_of_terminal H S ht j hj,List.length_map]

end GrowthFragmentationMartingales.T68
