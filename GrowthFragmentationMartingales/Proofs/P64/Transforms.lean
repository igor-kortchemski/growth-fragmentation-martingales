/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import GrowthFragmentationMartingales.Proofs.P63.FiniteEquiv

@[expose] public section

open MeasureTheory Set BGW BGW.StableTrees BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P64

/-- The probability generating function of the number of leaves of one mobile tree. -/
noncomputable def leafTransform (μ : PMF ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree, s ^ t.degreeCount 0 * treeWeight μ t

/-- For an ordered forest, the leaf-count transform is a power of the single-tree
transform, since the total leaf count is the sum of the coordinate counts. -/
theorem forestLeafMass_transform {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (s : ℝ≥0∞) :
    let μ := P61.mobileOffspring q γ hq
    (∑' j, s ^ j * P61.forestLeafMass μ ℓ j) = leafTransform μ s ^ ℓ := by
  intro μ
  have hmass (j : ℕ) : P61.forestLeafMass μ ℓ j = ∑' f : Fin ℓ → PlaneTree,
      if (∑ i, (f i).degreeCount 0) = j then ∏ i, treeWeight μ (f i) else 0 := by
    have h := (LeafLimitsGeneral.LocalLattice.psi_eq_markedForest
      (P61.mobileOffspring_critical hq) (P61.mobileOffspring_one_ne_one hq) j ℓ).symm
    change P61.forestLeafMass μ ℓ j = _ at h
    rw [h, psi_eq_forestLeafSetWeight, forestLeafSetWeight]
    simp only [mem_singleton_iff, ite_and]
    rw [tsum_forest_eq_tsum_fin]
    simp only [forestLeafCount, List.map_ofFn, List.sum_ofFn, List.prod_ofFn,
      Function.comp_apply]
    rfl
  simp_rw [hmass, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  have hsum (f : Fin ℓ → PlaneTree) :
      (∑' j, s ^ j * (if (∑ i, (f i).degreeCount 0) = j
          then ∏ i, treeWeight μ (f i) else 0)) =
        ∏ i, s ^ (f i).degreeCount 0 * treeWeight μ (f i) := by
    rw [tsum_eq_single (∑ i, (f i).degreeCount 0)]
    · simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    · intro j hj
      simp [Ne.symm hj]
  simp_rw [hsum]
  rw [P63.tsum_fin_product (α := fun _ : Fin ℓ => PlaneTree)
    (fun _ t => s ^ t.degreeCount 0 * treeWeight μ t)]
  simp [leafTransform]

/-- The size-biased volume transform in a disk is determined by the mobile forest. -/
theorem markedVolumeTransform_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℝ≥0∞) :
    (∑' j : ℕ, (j + 1 : ℝ≥0∞) * s ^ j * partW q ℓ (j + 1)) / partWfull q ℓ =
      ENNReal.ofReal (fDown q γ ℓ) * leafTransform (P61.mobileOffspring q γ hq) s ^ ℓ := by
  let C := (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ
  have hC : partWpt q ℓ = C := by
    have hg : 0 < γ := hq.2.2.1
    rw [P61.pointedTotal hq hℓ, ← P61.boundary_coefficient]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  rw [P63.ofReal_fDown_eq hq hℓ, hC]
  have hterm (j : ℕ) : (j + 1 : ℝ≥0∞) * s ^ j * partW q ℓ (j + 1) =
      C * (s ^ j * P61.forestLeafMass (P61.mobileOffspring q γ hq) ℓ j) := by
    calc
      _ = s ^ j * (((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1)) := by push_cast; ac_rfl
      _ = _ := by rw [P61.pointedCoeff q c γ θ hq ℓ hℓ j]; unfold C; ac_rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, forestLeafMass_transform hq]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The generating function of the number of leaves satisfies the critical
offspring recursion when evaluated at the mobile offspring law. -/
theorem leafTransform_eq_offspring (μ : PMF ℕ) (s : ℝ≥0∞) :
    leafTransform μ s = μ 0 * s + ∑' k : ℕ, μ (k + 1) * leafTransform μ s ^ (k + 1) := by
  let E : (Σ k : ℕ, Fin k → PlaneTree) ≃ PlaneTree :=
    List.equivSigmaTuple.symm.trans PlaneTree.equivChildren.symm
  have hE (k : ℕ) (y : Fin k → PlaneTree) : E ⟨k, y⟩ = PlaneTree.node (List.ofFn y) := rfl
  have hc (k : ℕ) (y : Fin k → PlaneTree) :
      (E ⟨k, y⟩).degreeCount 0 = (if k = 0 then 1 else 0) + ∑ i, (y i).degreeCount 0 := by
    simp only [hE, PlaneTree.degreeCount, PlaneTree.degrees_node, List.count_cons,
      List.length_ofFn, List.count_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      beq_iff_eq, add_comm]
  have hw (k : ℕ) (y : Fin k → PlaneTree) :
      treeWeight μ (E ⟨k, y⟩) = μ k * ∏ i, treeWeight μ (y i) := by
    rw [hE]
    exact PlaneTree.weight_node_ofFn _ _
  conv_lhs => rw [leafTransform, ← E.tsum_eq, ENNReal.tsum_sigma']
  have hh (k : ℕ) (y : Fin k → PlaneTree) :
      s ^ (E ⟨k, y⟩).degreeCount 0 * treeWeight μ (E ⟨k, y⟩) =
        (μ k * s ^ (if k = 0 then 1 else 0 : ℕ)) *
          ∏ i, s ^ (y i).degreeCount 0 * treeWeight μ (y i) := by
    rw [hc, hw, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ac_rfl
  simp_rw [hh, ENNReal.tsum_mul_left]
  have hs (k : ℕ) : (∑' y : Fin k → PlaneTree, ∏ i, s ^ (y i).degreeCount 0 * treeWeight μ (y i)) =
      leafTransform μ s ^ k := by
    rw [P63.tsum_fin_product (α := fun _ : Fin k => PlaneTree)
      (fun _ x => s ^ x.degreeCount 0 * treeWeight μ x)]
    simp [leafTransform]
  simp_rw [hs]
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp

/-- At parameter one, the leaf transform of the critical mobile law has mass one. -/
theorem leafTransform_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    leafTransform (P61.mobileOffspring q γ hq) 1 = 1 := by
  have h := forestLeafMass_transform hq 1 1
  simpa only [one_pow, one_mul, pow_one, P61.forestLeafMass_tsum hq] using h.symm

end GrowthFragmentationMartingales.P64
