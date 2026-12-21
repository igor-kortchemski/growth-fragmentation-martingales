/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterAbsorption

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

private theorem ae_infiniteDaughterPrefix_iff
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (m : BMap) (birth slot count i : ℕ) :
    ∀ᵐ u ∂μ, InfiniteDaughterPrefix A ℓ m u birth slot count i ↔
      (A.explore m birth).Same (A.explore u birth) ∧
        TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count := by
  filter_upwards [ae_infiniteWatchGood hq A hℓ hμ] with u hu
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨hs,hb⟩ => ⟨hs,hb,?_⟩⟩
  obtain ⟨a,_,hn⟩ := exists_infiniteWatchIndex A hA hu (k := count+i)
  obtain ⟨hgood,hk,hh⟩ := hn
  let T := infiniteFrontierMark A hgood.approx hgood.frontier a.1
  have hba := taggedBirth_le_hit hb T (show count ≤ T.peels a.1 from hk ▸ Nat.le_add_right _ _) hh
  exact ⟨a.1,hba,hgood,hk,hh⟩

private theorem ae_pointedDaughterPrefix_iff
    {q : ℕ → NNReal} (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (ℓ : ℕ)
    (m : BMap) (birth slot count i : ℕ) :
    ∀ᵐ u ∂pointedBoltzmannLaw q ℓ, 0 < A.perimPointed u (count+i) →
      (PointedDaughterPrefix A m u birth slot count i ↔
        (A.explore m birth).Same (A.explore u.map birth) ∧
          TaggedDaughterBirth A (fun d => u.pt ∈ fillingVertices d) birth slot count) := by
  filter_upwards [ae_perimeter_pointedBoltzmann q ℓ,ae_pointedBoltzmann_finiteDart q ℓ] with u hu hf hp
  let : Finite u.map.Dart := hf
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨he,hb⟩ => ⟨he,hb,?_⟩⟩
  obtain ⟨a,ha,hn⟩ := exists_pointedWatchIndex hA u hu hp
  obtain ⟨r,b,d,hbm,hmark,hseq,hr,hd,hdb,hfirst⟩ := hn
  let T := pointedFrontierMark A u hbm hmark
  have hTb := T.unique a.1 le_rfl b hbm hmark
  have hh : d ∈ T.hole a.1 := hTb ▸ hdb
  have hk := pointedWatchAt_index_eq hA
    (show PointedWatchAt A (count+i) a.1 u from ⟨r,b,d,hbm,hmark,hseq,hr,hd,hdb,hfirst⟩)
    (pointedWatchAt_for_trace T hh hd)
  have hba := taggedBirth_le_hit hb T (hk ▸ Nat.le_add_right _ _) ⟨d,hh,hd⟩
  exact ⟨a.1,hba,r,b,d,hbm,hmark,hseq,hr,hd,hdb,hfirst⟩

/-- Prefix transitions under the infinite law, intersected with the
actual tagged birth history. The sequence uses absolute indices and
the first index of the daughter is count. -/
theorem measure_infinite_taggedBirth_prefix_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ) (y : ℕ) :
    let k := count+i
    let H := {u | (A.explore m birth).Same (A.explore u birth) ∧
      TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count ∧
      ∀ r ≤ k, A.perimInf u r = x r}
    μ (H ∩ {u | A.perimInf u (k+1) = y}) ≤ μ H * perimeterAtom .infinite q γ (x k) y := by
  dsimp only
  let k := count+i
  let H := {u | (A.explore m birth).Same (A.explore u birth) ∧
    TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count ∧
    ∀ r ≤ k, A.perimInf u r = x r}
  let H' := {u | InfiniteDaughterPrefix A ℓ m u birth slot count i ∧
    ∀ r ≤ k, A.perimInf u r = x r}
  have he : H' =ᵐ[μ] H := by
    filter_upwards [ae_infiniteDaughterPrefix_iff hq A hA hℓ hμ m birth slot count i] with u hu
    exact propext (by simp only [H,H',Set.mem_ofPred_eq,hu,and_assoc])
  have he' : (H' ∩ {u | A.perimInf u (k+1) = y}) =ᵐ[μ]
      (H ∩ {u | A.perimInf u (k+1) = y}) := by
    filter_upwards [he] with u hu
    exact propext ((Iff.of_eq hu).and Iff.rfl)
  have Hstep := measure_infinite_daughter_prefix_le hq A hA hℓ hμ m birth slot count i x y
  change μ (H' ∩ {u | A.perimInf u (k+1) = y}) ≤ _ at Hstep
  rw [measure_congr he',measure_congr he] at Hstep
  exact Hstep

/-- The live pointed daughter prefix has the exact transition mass
after intersection with its actual marked birth history, including
the transition into the cemetery state. -/
theorem measure_pointed_taggedBirth_prefix_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ)
    (hp : 0 < x (count+i)) (y : ℕ) :
    let k := count+i
    let H := {u | (A.explore m birth).Same (A.explore u.map birth) ∧
      TaggedDaughterBirth A (fun d => u.pt ∈ fillingVertices d) birth slot count ∧
      ∀ r ≤ k, A.perimPointed u r = x r}
    pointedBoltzmannLaw q ℓ (H ∩ {u | A.perimPointed u (k+1) = y}) =
      pointedBoltzmannLaw q ℓ H * perimeterAtom .pointed q γ (x k) y := by
  dsimp only
  let k := count+i
  let H := {u | (A.explore m birth).Same (A.explore u.map birth) ∧
    TaggedDaughterBirth A (fun d => u.pt ∈ fillingVertices d) birth slot count ∧
    ∀ r ≤ k, A.perimPointed u r = x r}
  let H' := {u | PointedDaughterPrefix A m u birth slot count i ∧
    ∀ r ≤ k, A.perimPointed u r = x r}
  have he : H' =ᵐ[pointedBoltzmannLaw q ℓ] H := by
    filter_upwards [ae_pointedDaughterPrefix_iff (q := q) A hA ℓ m birth slot count i] with u h
    apply propext
    exact ⟨fun ⟨hu,hx⟩ => by
      obtain ⟨hb,hm⟩ := (h ((hx k le_rfl).symm ▸ hp)).mp hu
      exact ⟨hb,hm,hx⟩,fun ⟨hb,hm,hx⟩ =>
      ⟨(h ((hx k le_rfl).symm ▸ hp)).mpr ⟨hb,hm⟩,hx⟩⟩
  have he' : (H' ∩ {u | A.perimPointed u (k+1) = y}) =ᵐ[pointedBoltzmannLaw q ℓ]
      (H ∩ {u | A.perimPointed u (k+1) = y}) := by
    filter_upwards [he] with u hu
    exact propext ((Iff.of_eq hu).and Iff.rfl)
  have Hstep := measure_pointed_daughter_prefix_eq hq A hA hℓ m birth slot count i x hp y
  change pointedBoltzmannLaw q ℓ (H' ∩ {u | A.perimPointed u (k+1) = y}) = _ at Hstep
  rw [measure_congr he',measure_congr he] at Hstep
  exact Hstep

end GrowthFragmentationMartingales.T68W
