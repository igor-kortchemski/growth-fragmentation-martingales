/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.PointedTransport
public import GrowthFragmentationMartingales.Proofs.P61.MarkedTrees
public import GrowthFragmentationMartingales.Proofs.P61.MobileWeights
public import GrowthFragmentationMartingales.Proofs.P61.MobileMarkedWeights
public import GrowthFragmentationMartingales.Proofs.P61.Reduction

@[expose] public section

open BGW BGW.RandomMaps BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P61

/-- At fixed edge count and leaf count, the remaining comparison after rerooting
and the face-to-internal-vertex correspondence is the bridge-count identity. -/
def MarkedMobileCounting : Prop :=
  ∀ (q : ℕ → ℝ≥0) (ℓ m j : ℕ), 0 < ℓ → 0 < m →
    (∑' M : OrientedRootedPointedBipartiteMap m, ∑' F, markedFaceTerm q ℓ (j + 1) M F) =
      2 * (Nat.card (LabelBridge ℓ) : ℝ≥0∞) *
        ∑' T : MarkedTree m, markedTreeWeight (shapeMass q) ℓ j T

private theorem twice_bridge_card {ℓ : ℕ} (hℓ : 0 < ℓ) :
    2 * Nat.card (LabelBridge ℓ) = Nat.choose (2 * ℓ) ℓ := by
  rw [card_labelBridge hℓ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  have hs : (k + k + 1).choose k = (k + k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (show k ≤ k + k + 1 by omega)]
    congr 1
    omega
  rw [show 2 * k.succ - 1 = k + k + 1 by omega, show k.succ - 1 = k by omega,
    show 2 * k.succ = (k + k + 1) + 1 by omega]
  rw [show ((k + k + 1) + 1).choose k.succ = (k + k + 1).choose k +
    (k + k + 1).choose (k + 1) from Nat.choose_succ_succ _ _, ← hs, two_mul]

/-- At fixed size the exponential tilt multiplies the weight by the leaf atom
once per component. -/
theorem forestLeafWeight_tilt {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ m j : ℕ) :
    forestLeafWeight (shapeMass q) ℓ m j =
      ENNReal.ofReal (1 / (4 * γ)) ^ ℓ * forestLeafWeight (mobileOffspring q γ hq) ℓ m j := by
  classical
  let a := ENNReal.ofReal (4 * γ)
  let z := ENNReal.ofReal (1 / (4 * γ))
  have hγ := hq.2.2.1
  have haz : z * a = 1 := by
    dsimp [a, z]
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_one]
  rw [forestLeafWeight, forestLeafWeight, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ts
  split
  · rename_i h
    have ht : PlaneTree.weight (mobileOffspring q γ hq) =
        (fun t => a * t.weight (shapeMass q)) := funext (mobileOffspring_treeWeight hq)
    change (ts.map (PlaneTree.weight (shapeMass q))).prod =
      z ^ ℓ * (ts.map (PlaneTree.weight (mobileOffspring q γ hq))).prod
    rw [ht, List.prod_map_mul, List.prod_eq_pow_length (ts.map (fun _ => a)) a (by simp)]
    rw [List.length_map, h.1, ← mul_assoc, ← mul_pow, haz, one_pow, one_mul]
  · rw [mul_zero]

/-- The outstanding marked-mobile sum suffices for the prescribed-face coefficient,
including the size shift for the distinguished vertex. -/
theorem pointedCoeff_of_markedMobileCounting (hcount : MarkedMobileCounting)
    (q : ℕ → ℝ≥0) (c γ θ : ℝ) (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) =
      (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ *
        forestLeafMass (mobileOffspring q γ hq) ℓ j := by
  let C := (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞)
  let z := ENNReal.ofReal (1 / (4 * γ))
  let μ := mobileOffspring q γ hq
  have hh (m : ℕ) : ((j + 1 : ℕ) : ℝ≥0∞) * partWEdges q ℓ (j + 1) m =
      C * z ^ ℓ * forestLeafWeight μ ℓ m j := by
    by_cases hm : m = 0
    · subst m
      have hwZero : partWEdges q ℓ (j + 1) 0 = 0 := by
        unfold partWEdges
        apply ENNReal.tsum_eq_zero.mpr
        intro x
        let R := Quotient.out (x : Quotient BMap.isoSetoid)
        have : Finite R.Dart := (mapClass_out_constraints x).1
        have : Nonempty R.Dart := ⟨R.root⟩
        exact ite_eq_right (by simpa using (Nat.card_pos : 0 < Nat.card R.Dart).ne')
      rw [hwZero, mul_zero]
      have hfZero : forestLeafWeight μ ℓ 0 j = 0 := by
        unfold forestLeafWeight
        apply ENNReal.tsum_eq_zero.mpr
        intro t
        exact ite_eq_right (fun h => by have := PlaneForest.length_le_size t; omega)
      rw [hfZero, mul_zero]
    · have hD := markedFace_doubleCount (m := m) q ℓ (j + 1)
      rw [sum_prescribedFaceTerm q ℓ (j + 1) m, hcount q ℓ m j hℓ (Nat.pos_of_ne_zero hm),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hD
      have hB : 2 * (Nat.card (LabelBridge ℓ) : ℝ≥0∞) = C := by
        change _ = (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞)
        exact_mod_cast twice_bridge_card hℓ
      rw [hB, mul_assoc (2 : ℝ≥0∞), mul_assoc (2 : ℝ≥0∞)] at hD
      have hc := (ENNReal.mul_right_inj (a := 2) (by norm_num) (by simp)).mp hD
      have ht := sum_markedTreeWeight (shapeMass q) hℓ m j
      have hEq : C * ((m : ℝ≥0∞) * forestLeafWeight (shapeMass q) ℓ m j) =
          (m : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * partWEdges q ℓ (j + 1) m) := by
        rw [← ht]
        exact (show C * ((ℓ : ℝ≥0∞) * _) = (ℓ : ℝ≥0∞) * (C * _) by ac_rfl).trans hc
      have hEq' : (m : ℝ≥0∞) * (C * forestLeafWeight (shapeMass q) ℓ m j) =
          (m : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * partWEdges q ℓ (j + 1) m) := by
        rwa [mul_left_comm]
      rw [← (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)).mp hEq',
        forestLeafWeight_tilt hq, ← mul_assoc]
  rw [← partWEdges_tsum q ℓ (j + 1), ← ENNReal.tsum_mul_left, tsum_congr hh,
    ENNReal.tsum_mul_left, ← forestLeafMass_eq_tsum_size hq]

/-- The marked-mobile bridge-count identity is sufficient for Proposition 6.1. -/
theorem proposition6_1_of_markedMobileCounting (h : MarkedMobileCounting) : Proposition6_1 :=
  proposition6_1_of_pointedCoeff (pointedCoeff_of_markedMobileCounting h)

/-- At fixed edge and vertex counts, the BDG/JS correspondence and the bridge
multiplicities give the marked mobile sum. -/
theorem markedMobileCounting : MarkedMobileCounting := by
  intro q ℓ m j hℓ hm
  rw [sum_faces_mobile q ℓ m j hm]
  exact sum_labelled_mobile_marks q ℓ m j hℓ

/-- The pointed coefficient with the outer face prescribed. -/
theorem pointedCoeff (q : ℕ → ℝ≥0) (c γ θ : ℝ) (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) =
      (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ *
        forestLeafMass (mobileOffspring q γ hq) ℓ j :=
  pointedCoeff_of_markedMobileCounting markedMobileCounting q c γ θ hq ℓ hℓ j

/-- The pointed partition function in `eq:egalbullet`. -/
theorem pointedTotal {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWpt q ℓ = ENNReal.ofReal (hDown ℓ * γ ^ (-(ℓ : ℤ))) :=
  pointedTotal_of_pointedCoeff hq hℓ (pointedCoeff q c γ θ hq ℓ hℓ)

end GrowthFragmentationMartingales.P61
