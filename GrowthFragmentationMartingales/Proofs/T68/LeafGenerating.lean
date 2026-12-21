/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.Partition
public import GrowthFragmentationMartingales.Proofs.P63.FiniteLaw

@[expose] public section

open scoped ENNReal NNReal
open BGW BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont

namespace GrowthFragmentationMartingales.T68

/-- The generating series of the number of leaves of a finite offspring tree. -/
noncomputable def leafGF (μ : PMF ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree, treeWeight μ t * s ^ t.degreeCount 0

private theorem leafCount_node (ts : PlaneForest) :
    (PlaneTree.node ts).degreeCount 0 = (if ts.length = 0 then 1 else 0) +
      forestLeafCount ts := by
  have hc (us : PlaneForest) : List.count 0 (List.map PlaneTree.degrees us).flatten =
      (us.map fun t => List.count 0 t.degrees).sum := by
    induction us with
    | nil => simp
    | cons u us ih => simp [List.count_append, ih]
  simp only [PlaneTree.degreeCount, PlaneTree.degrees_node, List.count_cons, hc, forestLeafCount]
  by_cases h : ts.length = 0 <;> simp [h, Nat.add_comm]

private theorem tsum_forest_weighted (μ : PMF ℕ) (s : ℝ≥0∞) (ℓ : ℕ) :
    (∑' ts : PlaneForest, if ts.length = ℓ then
      (ts.map (treeWeight μ)).prod * s ^ forestLeafCount ts else 0) = leafGF μ s ^ ℓ := by
  rw [tsum_forest_eq_tsum_fin]
  calc
    _ = ∑' f : Fin ℓ → PlaneTree, ∏ i, treeWeight μ (f i) * s ^ (f i).degreeCount 0 := by
      apply tsum_congr
      intro f
      simp only [forestLeafCount, List.map_ofFn, List.sum_ofFn, List.prod_ofFn,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply]
    _ = _ := by
      simpa [leafGF] using P63.tsum_fin_product (α := fun _ : Fin ℓ => PlaneTree)
        (fun _ t => treeWeight μ t * s ^ t.degreeCount 0)

theorem forestLeafMass_gf {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (s : ℝ≥0∞) :
    let μ := P61.mobileOffspring q γ hq
    (∑' j : ℕ, P61.forestLeafMass μ ℓ j * s ^ j) = leafGF μ s ^ ℓ := by
  intro μ
  have hh (j : ℕ) : P61.forestLeafMass μ ℓ j = forestLeafSetWeight μ {j} ℓ := by
    rw [← psi_eq_forestLeafSetWeight]
    exact (LeafLimitsGeneral.LocalLattice.psi_eq_markedForest
      (P61.mobileOffspring_critical hq) (P61.mobileOffspring_one_ne_one hq) j ℓ).symm
  simp_rw [hh, forestLeafSetWeight, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, ← tsum_forest_weighted]
  apply tsum_congr
  intro ts
  rw [tsum_eq_single (forestLeafCount ts)]
  · by_cases ht : ts.length = ℓ <;> simp [ht]
  · intro j hj
    simp [Ne.symm hj]

/-- The root is either a leaf, which supplies the mark, or an ordered list of
positive length whose subtrees carry the remaining marks. -/
theorem leafGF_eq (μ : PMF ℕ) (s : ℝ≥0∞) :
    leafGF μ s = μ 0 * s + ∑' k : ℕ, μ (k + 1) * leafGF μ s ^ (k + 1) := by
  conv_lhs =>
    unfold leafGF
    rw [← PlaneTree.equivChildren.symm.tsum_eq, ← List.equivSigmaTuple.symm.tsum_eq,
      ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
    · change treeWeight μ (PlaneTree.node (List.ofFn _)) *
          s ^ (PlaneTree.node (List.ofFn _)).degreeCount 0 = μ 0 * s
      simp [treeWeight, PlaneTree.weight_node, leafCount_node, forestLeafCount]
    · intro f hf
      exact False.elim (hf (Subsingleton.elim _ _))
  · apply tsum_congr
    intro k
    change (∑' f : Fin (k + 1) → PlaneTree, treeWeight μ (PlaneTree.node (List.ofFn f)) *
      s ^ (PlaneTree.node (List.ofFn f)).degreeCount 0) = _
    rw [← tsum_forest_weighted μ s (k + 1), tsum_forest_eq_tsum_fin, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro f
    simp only [treeWeight, PlaneTree.weight_node, List.length_ofFn,
      leafCount_node, Nat.succ_ne_zero, ite_false, zero_add]
    ac_rfl

end GrowthFragmentationMartingales.T68
