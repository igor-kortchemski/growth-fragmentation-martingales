/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterPrefix

public section

open Function MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

/-- At each live pointed daughter prefix the exact transition also
includes its cemetery mass. -/
theorem measure_pointed_daughter_prefix_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (m : BMap) (birth slot count i : ℕ) (x : ℕ → ℕ)
    (hp : 0 < x (count+i)) (y : ℕ) :
    let k := count+i
    pointedBoltzmannLaw q ℓ {u | (PointedDaughterPrefix A m u birth slot count i ∧
      ∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k+1) = y} =
      pointedBoltzmannLaw q ℓ {u | PointedDaughterPrefix A m u birth slot count i ∧
        ∀ r ≤ k, A.perimPointed u r = x r} * perimeterAtom .pointed q γ (x k) y := by
  by_cases hy : 0 < y
  · exact measure_pointed_daughter_prefix_pos_eq hq A hA ℓ m birth slot count i x hp hy
  have hy : y = 0 := by omega
  subst y
  let k := count+i
  let μ := pointedBoltzmannLaw q ℓ
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hℓ (N12.partWpt_pos hq hℓ) (N12.partWpt_finite hq hℓ)
  let H := {u | PointedDaughterPrefix A m u birth slot count i ∧
    ∀ r ≤ k, A.perimPointed u r = x r}
  let B (y : ℕ) := {u | u ∈ H ∧ A.perimPointed u (k+1) = y}
  let f (y : ℕ) := μ (B y)
  let g (y : ℕ) := μ H * perimeterAtom .pointed q γ (x k) y
  have hpos (y : ℕ) : f (y+1) = g (y+1) :=
    measure_pointed_daughter_prefix_pos_eq hq A hA ℓ m birth slot count i x hp (Nat.succ_pos y)
  have he : (⋃ y, B y) = H := by ext w; simp [B]
  have hd : Pairwise (Disjoint on B) :=
    fun _ _ hab => Set.disjoint_left.mpr fun w ha hb => hab (ha.2.symm.trans hb.2)
  have hf : (∑' y : ℕ, f y) = μ H := by
    rw [← measure_iUnion hd (fun _ => by trivial),he]
  have hg : (∑' y : ℕ, g y) = μ H := by
    simp only [g,ENNReal.tsum_mul_left,perimeterAtom_doob_tsum hq
      (by decide : PerimeterRule.pointed ≠ .largest),mul_one]
  have hc : f 0 + (∑' y : ℕ, g (y+1)) = g 0 + (∑' y : ℕ, g (y+1)) := by
    calc
      _ = f 0 + (∑' y : ℕ, f (y+1)) := congrArg (f 0 + ·) (tsum_congr hpos).symm
      _ = μ H := (tsum_eq_zero_add' (f := f) ENNReal.summable).symm.trans hf
      _ = _ := hg.symm.trans (tsum_eq_zero_add' (f := g) ENNReal.summable)
  have ht : (∑' y : ℕ, g (y+1)) ≠ ⊤ := by
    intro ht
    have H := tsum_eq_zero_add' (f := g) ENNReal.summable
    rw [hg,ht,add_top] at H
    exact measure_ne_top μ _ H
  exact (ENNReal.add_left_inj ht).mp hc

end GrowthFragmentationMartingales.T68W
