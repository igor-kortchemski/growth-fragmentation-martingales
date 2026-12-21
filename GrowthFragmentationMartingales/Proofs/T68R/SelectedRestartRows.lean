/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- On a stopped history cylinder, an injective selection of continuation
slots retains the product of the ordinary filling laws, in the order
of the selected branches. -/
theorem measure_ordinary_restart_selected_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) (n : ℕ) {I : Type*} [Fintype I]
    (j : I ↪ Fin (A.explore m n).holes.length)
    (B : I → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        ∀ i c, (A.explore u n).holes[(j i).val]? = some c →
          ∃ v ∈ B i, IsFilling c v.toRootedMap} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ∏ i, boltzmannLaw q ((A.explore m n).holes[j i].length / 2) (B i) := by
  let k : I ↪ ℕ := j.trans ⟨Fin.val, Fin.val_injective⟩
  let tests (i : ℕ) := if hi : i ∈ range k then B hi.choose else univ
  have ht (i : I) : tests (j i).val = B i := by
    have hu : (j i).val ∈ range k := ⟨i, rfl⟩
    dsimp [tests]; rw [dite_eq_left hu]
    exact congrArg B (k.injective hu.choose_spec)
  have ht' (i : ℕ) : MeasurableSet (tests i) := by
    unfold tests
    split
    · exact hB _
    · exact MeasurableSet.univ
  have hE : boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        ∀ i c, (A.explore u n).holes[(j i).val]? = some c →
          ∃ v ∈ B i, IsFilling c v.toRootedMap} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        HolesFilledIn (A.explore u n) tests ∅} := by
    apply measure_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
    apply propext
    constructor
    · rintro ⟨hs, hrow⟩
      let : Finite u.Dart := hu
      let H := explore_cutGeometry A n hs (finite_hasFiniteApproximants u)
      refine ⟨hs, fun i c _ hc => ?_⟩
      by_cases hi : i ∈ range k
      · obtain ⟨v, hv⟩ := hi
        change (j v).val = i at hv
        subst i
        rw [ht]
        exact hrow v c hc
      · have hm := List.mem_of_getElem? hc
        exact ⟨H.filling hm, by simp only [tests, dite_eq_right hi, mem_univ], H.isFilling hm⟩
    · rintro ⟨hs, hrow⟩
      refine ⟨hs, fun i c hc => ?_⟩
      simpa only [ht] using hrow (j i).val c (notMem_empty _) hc
  rw [hE, boltzmannLaw_explore_fillings hq A n ℓ hp tests ht']
  congr 1
  let p (i : Fin (A.explore m n).holes.length) :=
    boltzmannLaw q ((A.explore m n).holes[i].length / 2) (tests i.val)
  have hs : ∏ i, p i = ∏ i, p (j i) := by
    refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.map j)) ?_).symm.trans ?_
    · intro i _ hi
      have hnot : i.val ∉ range k := by
        rintro ⟨u, hu⟩
        exact hi (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, Fin.ext hu⟩)
      have hpos := hole_halfPerimeter_pos
        (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt)
      let : IsProbabilityMeasure (boltzmannLaw q ((A.explore m n).holes[i].length / 2)) :=
        N12.boltzmannLaw_prob q hpos (partWfull_pos hq hpos) (partWfull_ne_top hq hpos).lt_top
      simp only [p, tests, dite_eq_right hnot, measure_univ]
    · exact Finset.prod_map _ _ _
  change (∏ i, p i) = _
  rw [hs]
  exact Finset.prod_congr rfl fun i _ => by simp only [p, ht]

/-- The selected daughter subtrees may be sampled from fresh independent
driver arrays after reading the mother driver. The choice of active
daughter ranks may depend on the complete mother path. -/
theorem map_selected_cell_daughter_rows
    {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (select : N6.KilledDriver → I → ℕ)
    (hm : ∀ i, Measurable (fun d => select d i))
    (active : N6.KilledDriver → I → Prop) (ha : ∀ i, MeasurableSet {d | active d i})
    (hinj : ∀ d, InjOn (select d) {i | active d i}) (empty : N6.DrivingArray) :
    let root w := N6.drivingArray hξ w []
    let Q := μ.map (N6.drivingArray hξ)
    μ.map (fun w => (root w, fun i => if active (root w) i then
      fun u => N6.drivingArray hξ w (u ++ [select (root w) i]) else empty)) =
    ((μ.map root).prod (Measure.infinitePi fun _ : I => Q)).map
      (fun z => (z.1, fun i => if active z.1 i then z.2 i else empty)) := by
  intro root Q
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have harray := N6.measurable_drivingArray hξ
  have hroot : Measurable root := (measurable_pi_apply []).comp harray
  let : IsProbabilityMeasure (μ.map root) := (Measure.isProbabilityMeasure_map_iff hroot.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff harray.aemeasurable).mpr inferInstance
  let D (w : Ω) : ℕ → N6.DrivingArray := fun j u => N6.drivingArray hξ w (u ++ [j])
  have hD : Measurable D := measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp harray
  let Φ (z : N6.KilledDriver × (ℕ → N6.DrivingArray)) :=
    (z.1, fun i => if active z.1 i then z.2 (select z.1 i) else empty)
  have hΦ : Measurable Φ := by
    have hEval : Measurable (fun z : (ℕ → N6.DrivingArray) × ℕ => z.1 z.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (hEval.comp (measurable_snd.prodMk ((hm i).comp measurable_fst))).ite
        (measurable_fst (ha i)) measurable_const)
  change μ.map (Φ ∘ (fun w => (root w, D w))) = _
  rw [← Measure.map_map hΦ (hroot.prodMk hD), N6.map_root_daughterArrays hξ]
  exact N6.map_prod_select_masked (μ.map root) Q select hm active ha hinj empty

/-- Both retained children of a split have the joint restart law on
the actual post-split history cylinder. The continuation and side
daughter occupy the two recorded binary slots. -/
theorem measure_ordinary_retained_split_restart_pair
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) {n cutoff : ℕ} {a : List Bool}
    (slot : Bool → Fin (A.explore m n).holes.length)
    (hs : ∀ i, RetainedSplitSlot A cutoff a i m n (slot i).val)
    (B : Bool → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        ∀ i, RetainedSplitSlot A cutoff a i u n (slot i).val ∧
          ∀ c, (A.explore u n).holes[(slot i).val]? = some c →
            ∃ v ∈ B i, IsFilling c v.toRootedMap} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ∏ i, boltzmannLaw q ((A.explore m n).holes[slot i].length / 2) (B i) := by
  have hn : Function.Injective slot := by
    intro i j h
    have H := (hs j).2
    rw [← h] at H
    have H' := congrArg (List.drop a.length) (Option.some.inj ((hs i).2.symm.trans H))
    simpa using H'
  let j : Bool ↪ Fin (A.explore m n).holes.length := ⟨slot, hn⟩
  have H := measure_ordinary_restart_selected_row hq A hp n j B hB
  refine Eq.trans ?_ H
  apply measure_congr
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
  let : Finite u.Dart := hu
  apply propext
  constructor
  · exact fun ⟨h, hf⟩ => ⟨h, fun i => (hf i).2⟩
  · exact fun ⟨h, hf⟩ => ⟨h, fun i =>
      ⟨((isHistoryStop_retainedSplitSlot A cutoff a i).invariant h).mp (hs i), hf i⟩⟩

end GrowthFragmentationMartingales.T68R
