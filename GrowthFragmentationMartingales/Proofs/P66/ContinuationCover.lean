/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.OrdinaryContinuation

public section

open Function Set MeasureTheory
open scoped ENNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- Sum continuation bounds over countably many old cylinders, which can
have multiple representatives. Distinct cylinders must be disjoint. -/
theorem measure_le_mul_of_continuation_cover {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} {H B : Set Ω} {r : ℝ≥0∞}
    (C : I → Set Ω) (hC : ∀ i, NullMeasurableSet (C i) μ)
    (hpair : ∀ i j, C i = C j ∨ Disjoint (C i) (C j))
    (hsub : ∀ i, C i ⊆ H) (hcover : B ≤ᵐ[μ] ⋃ i, C i)
    (hbound : ∀ i, μ (B ∩ C i) ≤ μ (C i) * r) :
    μ B ≤ μ H * r := by
  let J := Set.range C
  let : Countable J := (Set.countable_range C).to_subtype
  have hd : Pairwise (Disjoint on (fun j : J => j.val)) := by
    intro i j hij
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    rcases hpair a b with hab | hab
    · exact (hij (Subtype.ext (ha.symm.trans (hab.trans hb)))).elim
    · change Disjoint i.val j.val
      rw [← ha, ← hb]
      exact hab
  have hj (j : J) : NullMeasurableSet j.val μ := by
    obtain ⟨i, hi⟩ := j.property
    exact hi ▸ hC i
  have hbj (j : J) : μ (B ∩ j.val) ≤ μ j.val * r := by
    obtain ⟨i, hi⟩ := j.property
    exact hi ▸ hbound i
  have he : (⋃ i, C i) = ⋃ j : J, j.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨C i, mem_range_self i⟩, hi⟩
    · intro hw
      obtain ⟨⟨S, i, rfl⟩, hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i, hi⟩
  have hB : B ≤ᵐ[μ] ⋃ j : J, B ∩ j.val := by
    rw [he] at hcover
    filter_upwards [hcover] with w hw hwB
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hw hwB)
    exact mem_iUnion.mpr ⟨j, hwB, hj⟩
  have hH : (⋃ j : J, j.val) ⊆ H := by
    rw [← he]
    exact iUnion_subset hsub
  calc
    μ B ≤ μ (⋃ j : J, B ∩ j.val) := measure_mono_ae hB
    _ ≤ ∑' j : J, μ (B ∩ j.val) := measure_iUnion_le _
    _ ≤ ∑' j : J, μ j.val * r := ENNReal.tsum_le_tsum hbj
    _ = μ (⋃ j : J, j.val) * r := by
      rw [ENNReal.tsum_mul_right, measure_iUnion₀ (fun i j hij => (hd hij).aedisjoint) hj]
    _ ≤ μ H * r := by gcongr

end GrowthFragmentationMartingales.P66
