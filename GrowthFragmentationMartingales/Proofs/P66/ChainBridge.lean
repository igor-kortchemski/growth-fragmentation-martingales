/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestRows

public section

open Function Set MeasureTheory PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Once a candidate row is normalized, an upper bound on each continuation
cylinder identifies its exact mass. This avoids separate existence results
for the individual one-step cylinder shapes. -/
theorem isChain_of_prefix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : ∀ i, Measurable (X i)) (hstart : ∀ᵐ ω ∂μ, X 0 ω = n)
    (hupper : ∀ (k : ℕ) (x : ℕ → ℕ+) (y : ℕ+),
      μ {ω | (∀ i ≤ k, X i ω = x i) ∧ X (k + 1) ω = y} ≤
        μ {ω | ∀ i ≤ k, X i ω = x i} * p (x k) y) :
    SelfSimilarMarkovChains.IsChain p n X μ := by
  refine ⟨hX, hstart, ?_⟩
  intro k x
  let H : Set Ω := {ω | ∀ i ≤ k, X i ω = x i}
  let B (y : ℕ+) : Set Ω := H ∩ X (k + 1) ⁻¹' {y}
  have hH : MeasurableSet H := by
    have he : H = ⋂ i : ℕ, ⋂ (_ : i ≤ k), X i ⁻¹' {x i} := by
      ext ω
      simp [H]
    rw [he]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hX i (measurableSet_singleton _)))
  have hb (y : ℕ+) : MeasurableSet (B y) :=
    hH.inter (hX (k + 1) (measurableSet_singleton _))
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have he : (⋃ y : ℕ+, B y) = H := by
    ext ω
    simp [B]
  have hsum : (∑' y : ℕ+, μ (B y)) = μ H := by
    rw [← measure_iUnion hd hb, he]
  have htotal : (∑' y : ℕ+, μ H * p (x k) y) = μ H := by
    rw [ENNReal.tsum_mul_left, (p (x k)).tsum_coe, mul_one]
  have hB (y : ℕ+) : μ (B y) = μ H * p (x k) y := by
    apply le_antisymm (hupper k x y)
    by_contra! h
    have hh := ENNReal.tsum_lt_tsum (hsum.trans_ne (measure_ne_top μ H))
      (hupper k x) h
    rw [hsum, htotal] at hh
    exact (lt_irrefl _ hh)
  have hlast : {ω | ∀ i ≤ k + 1, X i ω = x i} = B (x (k + 1)) := by
    ext ω
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
    · intro h i hi
      by_cases hi' : i ≤ k
      · exact h.1 i hi'
      · have : i = k + 1 := by omega
        subst i
        exact h.2
  rw [hlast, hB]

/-- The initial distinguished perimeter is the half-perimeter of the map,
uniformly over the selection rule. -/
theorem distHalfPerim_zero (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) :
    A.distHalfPerim m pick 0 = m.perimeter / 2 := by
  simp [EdgePeelingAlgorithm.distHalfPerim, EdgePeelingAlgorithm.distSeq, length_boundary]

/-- A missing distinguished cycle stays missing at all subsequent steps. -/
theorem distSeq_none_of_le (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) {i j : ℕ} (hij : i ≤ j)
    (hi : (A.distSeq m pick i).2 = none) : (A.distSeq m pick j).2 = none := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ hj =>
    rw [EdgePeelingAlgorithm.distSeq]
    cases he : A.distSeq m pick j with
    | mk k o =>
      have ho : o = none := by simpa only [he] using hj
      subst o
      rfl

end GrowthFragmentationMartingales.P66
