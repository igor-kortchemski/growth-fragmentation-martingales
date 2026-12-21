/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterBirthLaw

public section

open Function MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

/-- Row normalization upgrades the infinite tagged-birth prefix bound
to the exact transition mass on its birth history. -/
theorem measure_infinite_taggedBirth_prefix_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ) (y : ℕ) :
    let k := count+i
    let H := {u | (A.explore m birth).Same (A.explore u birth) ∧
      TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count ∧
      ∀ r ≤ k, A.perimInf u r = x r}
    μ (H ∩ {u | A.perimInf u (k+1) = y}) = μ H * perimeterAtom .infinite q γ (x k) y := by
  let k := count+i
  let H := {u | (A.explore m birth).Same (A.explore u birth) ∧
    TaggedDaughterBirth A (fun d => (u.inside d).Infinite) birth slot count ∧
    ∀ r ≤ k, A.perimInf u r = x r}
  let B (y : ℕ) := {u | A.perimInf u (k+1) = y}
  let f (y : ℕ) := μ (H ∩ B y)
  let g (y : ℕ) := μ H * perimeterAtom .infinite q γ (x k) y
  let : IsProbabilityMeasure μ := hμ.1
  have hm (y : ℕ) : NullMeasurableSet (B y) (μ.restrict H) :=
    (aemeasurable_perimInf hq A hA hℓ hμ (k+1)).restrict.nullMeasurableSet_preimage
      (measurableSet_singleton y)
  have hd : Pairwise (AEDisjoint (μ.restrict H) on B) :=
    fun a b hab => (Set.disjoint_left.mpr fun w (ha : A.perimInf w (k+1) = a)
      (hb : A.perimInf w (k+1) = b) => hab (ha.symm.trans hb) : Disjoint (B a) (B b)).aedisjoint
  have hU : (⋃ y, B y) = univ := by ext w; simp [B]
  have hF : (∑' y, f y) = μ H := by
    have Hs := measure_iUnion₀ hd hm
    simp only [Measure.restrict_apply₀ (hm _),inter_comm _ H] at Hs
    rw [hU,Measure.restrict_apply MeasurableSet.univ,univ_inter] at Hs
    exact Hs.symm
  have hG : (∑' y, g y) = μ H := by
    simp only [g,ENNReal.tsum_mul_left,perimeterAtom_doob_tsum hq
      (by decide : PerimeterRule.infinite ≠ .largest),mul_one]
  have hle (y : ℕ) : f y ≤ g y :=
    measure_infinite_taggedBirth_prefix_le hq A hA hℓ hμ m birth slot count i x y
  change f y = g y
  refine le_antisymm (hle y) (le_of_not_gt fun h => ?_)
  have hh := ENNReal.tsum_lt_tsum (hF.trans_ne (measure_ne_top μ H)) hle h
  rw [hF,hG] at hh
  exact lt_irrefl _ hh

end GrowthFragmentationMartingales.T68W
