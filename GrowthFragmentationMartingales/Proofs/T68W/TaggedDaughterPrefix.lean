/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBirthTransport

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

private theorem taggedBirth_history_transport
    {A : EdgePeelingAlgorithm} {m z u v : BMap} [Finite z.Dart]
    {birth slot count n j : ℕ} (hb : birth ≤ n)
    (hu : (A.explore z n).Same (A.explore u n))
    (hv : (A.explore z n).Same (A.explore v n))
    {M : List u.Dart → Prop} {V : List v.Dart → Prop}
    (T : FrontierMark A u M n) (U : FrontierMark A v V n)
    (hT : (A.explore u n).holes[j]? = some (T.hole n))
    (hU : (A.explore v n).holes[j]? = some (U.hole n)) :
    ((A.explore m birth).Same (A.explore u birth) ∧ TaggedDaughterBirth A M birth slot count) →
      ((A.explore m birth).Same (A.explore v birth) ∧ TaggedDaughterBirth A V birth slot count) := by
  intro ⟨hm,hmark⟩
  obtain ⟨f,hf⟩ := hu
  obtain ⟨f',hf'⟩ := hv
  obtain ⟨g,H,_⟩ := exists_peelHistoryMap_of_common_reference A hf hf'
  have he : (T.hole n).map g = U.hole n := by
    rw [H.holes n le_rfl,List.getElem?_map,hT,Option.map_some] at hU
    exact Option.some.inj hU
  have W (u : BMap) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u birth)
  have hu' : (A.explore z birth).Same (A.explore u birth) := ⟨f,finite_history_prefix_iso A hb hf⟩
  have hv' : (A.explore z birth).Same (A.explore v birth) := ⟨f',finite_history_prefix_iso A hb hf'⟩
  exact ⟨same_trans (W m) (same_trans (W m) hm (same_symm (W z) (W u) hu')) hv',
    (tagged_daughterBirth_iff_of_terminal H T U he hb).mp hmark⟩

/-- The extra observation on the infinite prefix is its specified birth
history and birth slot, with the next hit at or after that birth. -/
@[expose] def InfiniteDaughterPrefix (A : EdgePeelingAlgorithm) (ℓ : ℕ) (m u : BMap)
    (birth slot count i : ℕ) : Prop :=
  (A.explore m birth).Same (A.explore u birth) ∧
    TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count ∧
    ∃ n ≥ birth, InfiniteWatchAt A ℓ (count+i) n u

/-- The analogous extra observation on the pointed prefix. -/
@[expose] def PointedDaughterPrefix (A : EdgePeelingAlgorithm) (m : BMap) (u : PMap)
    (birth slot count i : ℕ) : Prop :=
  (A.explore m birth).Same (A.explore u.map birth) ∧
    TaggedDaughterBirth A (fun d => u.pt ∈ fillingVertices d) birth slot count ∧
    ∃ n ≥ birth, PointedWatchAt A (count+i) n u

/-- The tagged infinite step bound summed over the whole selected
daughter prefix and its marked birth history. The sequence x uses
the absolute watch indices, with the daughter born at index count. -/
theorem measure_infinite_daughter_prefix_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ) (y : ℕ) :
    let k := count+i
    μ {u | (InfiniteDaughterPrefix A ℓ m u birth slot count i ∧
      ∀ r ≤ k, A.perimInf u r = x r) ∧ A.perimInf u (k+1) = y} ≤
      μ {u | InfiniteDaughterPrefix A ℓ m u birth slot count i ∧
        ∀ r ≤ k, A.perimInf u r = x r} * perimeterAtom .infinite q γ (x k) y := by
  let k := count+i
  apply measure_infinite_prefix_with_history_le hq A hA hℓ hμ k x y
  intro a u v hu hv hU
  have H := hU.transport hu.1 hv.1 hv.2
  have move {u v : BMap} (hu : u ∈ a.goodCylinder) (hv : v ∈ a.goodCylinder)
      (hU : InfiniteWatchAt A ℓ k a.1 u) :
      InfiniteDaughterPrefix A ℓ m u birth slot count i →
        InfiniteDaughterPrefix A ℓ m v birth slot count i := by
    rintro ⟨hbM,hmark,j,hb,hj⟩
    have he := hU.time_eq hj
    have hba : birth ≤ a.1 := he.symm ▸ hb
    let T := infiniteFrontierMark A hu.2.approx hu.2.frontier a.1
    let V := infiniteFrontierMark A hv.2.approx hv.2.frontier a.1
    let : Finite (Quotient.out a.2.1.val).Dart := allMapClasses_out_finite _
    have hlook (w : BMap) (hw : w ∈ a.goodCylinder)
        (W : FrontierMark A w (fun d => (w.inside d).Infinite) a.1) :
        (A.explore w a.1).holes[a.2.2.val]? = some (W.hole a.1) := by
      have hh := matchingHole_lookup A a.1 hw.1.1 a.2.2
      exact hh.trans (congrArg some (W.unique _ le_rfl _ (List.mem_of_getElem? hh) (hw.1.2 _ hh)))
    obtain ⟨h₁,h₂⟩ := taggedBirth_history_transport hba hu.1.1 hv.1.1 T V
      (hlook u hu T) (hlook v hv V) ⟨hbM,hmark⟩
    exact ⟨h₁,h₂,a.1,hba,(hU.transport hu.1 hv.1 hv.2).1⟩
  exact ⟨move hu hv hU,move hv hu H.1⟩

/-- The exact positive pointed transition summed over the selected
daughter prefix and its marked birth history. -/
theorem measure_pointed_daughter_prefix_pos_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (ℓ : ℕ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ)
    (hp : 0 < x (count+i)) {y : ℕ} (hy : 0 < y) :
    let k := count+i
    pointedBoltzmannLaw q ℓ {u | (PointedDaughterPrefix A m u birth slot count i ∧
      ∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k+1) = y} =
      pointedBoltzmannLaw q ℓ {u | PointedDaughterPrefix A m u birth slot count i ∧
        ∀ r ≤ k, A.perimPointed u r = x r} * perimeterAtom .pointed q γ (x k) y := by
  let k := count+i
  apply measure_pointed_prefix_with_history_pos_eq hq A hA ℓ k x hp hy
  intro a u v hu hv hU
  let : Finite u.map.Dart := hu.2
  let : Finite v.map.Dart := hv.2
  have H := hU.transport hA hu.1 hv.1
  have move {u v : PMap} (hu : u ∈ a.finiteCylinder) (hv : v ∈ a.finiteCylinder)
      (hU : PointedWatchAt A k a.1 u) :
      PointedDaughterPrefix A m u birth slot count i →
        PointedDaughterPrefix A m v birth slot count i := by
    rintro ⟨hbM,hmark,j,hb,hj⟩
    have he := hU.time_eq hj
    have hba : birth ≤ a.1 := he.symm ▸ hb
    let : Finite u.map.Dart := hu.2
    let : Finite v.map.Dart := hv.2
    have ht := matchingHole_lookup A a.1 hu.1.1 a.2.2
    have hv' := matchingHole_lookup A a.1 hv.1.1 a.2.2
    let T := pointedFrontierMark A u (List.mem_of_getElem? ht) (hu.1.2 _ ht)
    let V := pointedFrontierMark A v (List.mem_of_getElem? hv') (hv.1.2 _ hv')
    have hT := T.unique a.1 le_rfl _ (List.mem_of_getElem? ht) (hu.1.2 _ ht)
    have hV := V.unique a.1 le_rfl _ (List.mem_of_getElem? hv') (hv.1.2 _ hv')
    let : Finite (Quotient.out a.2.1.val).Dart := allMapClasses_out_finite _
    obtain ⟨h₁,h₂⟩ := taggedBirth_history_transport hba hu.1.1 hv.1.1 T V
      (ht.trans (congrArg some hT)) (hv'.trans (congrArg some hV)) ⟨hbM,hmark⟩
    exact ⟨h₁,h₂,a.1,hba,(hU.transport hA hu.1 hv.1).1⟩
  exact ⟨move hu hv hU,move hv hu H.1⟩

end GrowthFragmentationMartingales.T68W
