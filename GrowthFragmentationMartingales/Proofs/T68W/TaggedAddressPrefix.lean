/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryReadout

public section

open MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- The address recorded at the nominated birth slot in a retained history. -/
@[expose] noncomputable def retainedSlotLabel (A : EdgePeelingAlgorithm) (m : BMap)
    (cutoff birth slot : ℕ) : Option (List Bool) :=
  ((retainedAddresses A m cutoff birth)[slot]?).bind Prod.snd

/-- The address at a birth slot is observable from a finite history cylinder. -/
theorem retainedSlotLabel_eq_of_same (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart]
    {birth : ℕ} (H : (A.explore m birth).Same (A.explore u birth)) (cutoff slot : ℕ) :
    retainedSlotLabel A u cutoff birth slot = retainedSlotLabel A m cutoff birth slot := by
  obtain ⟨f,hf⟩ := H
  rw [retainedSlotLabel,retainedSlotLabel,
    retainedAddresses_map_of_history_iso A cutoff hf birth le_rfl,List.getElem?_map]
  cases (retainedAddresses A m cutoff birth)[slot]? <;> rfl

/-- Adding the actual retained address to an infinite tagged birth
cylinder preserves the conditional transition bound for its prefix. -/
theorem measure_infinite_taggedAddress_prefix_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (m : BMap) [Finite m.Dart] (birth slot count cutoff i : ℕ) (u : List Bool)
    (hu : retainedSlotLabel A m cutoff birth slot = some u) (x : ℕ → ℕ) (y : ℕ) :
    let k := count+i
    let H := {v | (A.explore m birth).Same (A.explore v birth) ∧
      TaggedDaughterBirth A (fun d => (v.inside d).Infinite) birth slot count ∧
      retainedSlotLabel A v cutoff birth slot = some u ∧
      ∀ r ≤ k, A.perimInf v r = x r}
    μ (H ∩ {v | A.perimInf v (k+1) = y}) ≤ μ H * perimeterAtom .infinite q γ (x k) y := by
  dsimp only
  have he : {v | (A.explore m birth).Same (A.explore v birth) ∧
      TaggedDaughterBirth A (fun d => (v.inside d).Infinite) birth slot count ∧
      retainedSlotLabel A v cutoff birth slot = some u ∧
      ∀ r ≤ count+i, A.perimInf v r = x r} =
    {v | (A.explore m birth).Same (A.explore v birth) ∧
      TaggedDaughterBirth A (fun d => (v.inside d).Infinite) birth slot count ∧
      ∀ r ≤ count+i, A.perimInf v r = x r} := by
    ext v
    exact ⟨fun ⟨hs,hb,_,hx⟩ => ⟨hs,hb,hx⟩,fun ⟨hs,hb,hx⟩ =>
      ⟨hs,hb,(retainedSlotLabel_eq_of_same A hs cutoff slot).trans hu,hx⟩⟩
  rw [he]
  exact measure_infinite_taggedBirth_prefix_le hq A hA hℓ hμ m birth slot count i x y

/-- Adding the actual retained address to a live pointed tagged birth
cylinder preserves the exact prefix transition, including absorption. -/
theorem measure_pointed_taggedAddress_prefix_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (m : BMap) [Finite m.Dart] (birth slot count cutoff i : ℕ) (u : List Bool)
    (hu : retainedSlotLabel A m cutoff birth slot = some u)
    (x : ℕ → ℕ) (hp : 0 < x (count+i)) (y : ℕ) :
    let k := count+i
    let H := {v | (A.explore m birth).Same (A.explore v.map birth) ∧
      TaggedDaughterBirth A (fun d => v.pt ∈ fillingVertices d) birth slot count ∧
      retainedSlotLabel A v.map cutoff birth slot = some u ∧
      ∀ r ≤ k, A.perimPointed v r = x r}
    pointedBoltzmannLaw q ℓ (H ∩ {v | A.perimPointed v (k+1) = y}) =
      pointedBoltzmannLaw q ℓ H * perimeterAtom .pointed q γ (x k) y := by
  dsimp only
  have he : {v | (A.explore m birth).Same (A.explore v.map birth) ∧
      TaggedDaughterBirth A (fun d => v.pt ∈ fillingVertices d) birth slot count ∧
      retainedSlotLabel A v.map cutoff birth slot = some u ∧
      ∀ r ≤ count+i, A.perimPointed v r = x r} =
    {v | (A.explore m birth).Same (A.explore v.map birth) ∧
      TaggedDaughterBirth A (fun d => v.pt ∈ fillingVertices d) birth slot count ∧
      ∀ r ≤ count+i, A.perimPointed v r = x r} := by
    ext v
    exact ⟨fun ⟨hs,hb,_,hx⟩ => ⟨hs,hb,hx⟩,fun ⟨hs,hb,hx⟩ =>
      ⟨hs,hb,(retainedSlotLabel_eq_of_same A hs cutoff slot).trans hu,hx⟩⟩
  rw [he]
  exact measure_pointed_taggedBirth_prefix_eq hq A hA hℓ m birth slot count i x hp y

end GrowthFragmentationMartingales.T68W
