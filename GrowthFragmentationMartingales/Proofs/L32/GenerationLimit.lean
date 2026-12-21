/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Population
public import Mathlib.MeasureTheory.PiSystem

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private def through (n : ℕ) : Set (ℝ × ℕ) := {p | p.2 ≤ n}

private theorem measurableSet_through (n : ℕ) : MeasurableSet (through n) :=
  measurableSet_le measurable_snd measurable_const

/-- Observe only generations at most `n` at each time. -/
@[expose] noncomputable def truncateGenerations (n : ℕ) (X : ℝ≥0 → Measure (ℝ × ℕ))
    (t : ℝ≥0) : Measure (ℝ × ℕ) :=
  (X t).restrict {p | p.2 ≤ n}

theorem truncateGenerations_apply (n : ℕ) (X : ℝ≥0 → Measure (ℝ × ℕ)) (s : ℝ≥0) :
    truncateGenerations n X s = (X s).restrict {p | p.2 ≤ n} := rfl

theorem truncateGenerations_zero_apply (X : ℝ≥0 → Measure (ℝ × ℕ)) (s : ℝ≥0) :
    truncateGenerations 0 X s = (X s).restrict {p | p.2 = 0} := by
  unfold truncateGenerations
  congr 1
  ext p
  exact Nat.le_zero

theorem measurable_truncateGenerations (n : ℕ) : Measurable (truncateGenerations n) := by
  apply Measurable.of_eval
  intro t
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [truncateGenerations, Measure.restrict_apply hS]
  exact (Measure.measurable_coe (hS.inter (measurableSet_through n))).comp (measurable_pi_apply t)

private theorem truncateGenerations_comp {m n : ℕ} (hmn : m ≤ n) :
    truncateGenerations m ∘ truncateGenerations n = truncateGenerations m := by
  funext X t
  exact Measure.restrict_restrict_of_subset fun p hp => (show p.2 ≤ m from hp).trans hmn

private theorem eq_iSup_truncateGenerations (X : ℝ≥0 → Measure (ℝ × ℕ)) (t : ℝ≥0)
    {S : Set (ℝ × ℕ)} (hS : MeasurableSet S) :
    X t S = ⨆ n, truncateGenerations n X t S := by
  simp only [truncateGenerations, Measure.restrict_apply hS]
  have hmono : Monotone (fun n => S ∩ through n) := by
    intro m n hmn p hp
    exact ⟨hp.1, (show p.2 ≤ m from hp.2).trans hmn⟩
  have he : (⋃ n, S ∩ through n) = S := by
    ext p
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => h.choose_spec.1, fun h => ⟨p.2, h, (show p.2 ≤ p.2 from le_rfl)⟩⟩
  change X t S = ⨆ n, X t (S ∩ through n)
  rw [← hmono.measure_iUnion, he]

/-- Equality in law of all generation truncations implies equality of full
enriched path laws. This applies to finite measures restricted to past events. -/
theorem eq_law_of_truncateGenerations
    {P Q : Measure (ℝ≥0 → Measure (ℝ × ℕ))} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n, P.map (truncateGenerations n) = Q.map (truncateGenerations n)) : P = Q := by
  let m n := (inferInstance : MeasurableSpace (ℝ≥0 → Measure (ℝ × ℕ))).comap (truncateGenerations n)
  have hm : Monotone m := by
    intro i j hij
    change MeasurableSpace.comap (truncateGenerations i) inferInstance ≤
      MeasurableSpace.comap (truncateGenerations j) inferInstance
    rw [← truncateGenerations_comp hij, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_truncateGenerations i).comap_le
  have he : (⨆ n, m n) = (inferInstance : MeasurableSpace (ℝ≥0 → Measure (ℝ × ℕ))) := by
    apply le_antisymm (iSup_le fun n => (measurable_truncateGenerations n).comap_le)
    change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun X : ℝ≥0 → Measure (ℝ × ℕ) => X t)
      inferInstance) ≤ _
    rw [iSup_le_iff]
    intro t
    apply Measurable.comap_le
    apply Measure.measurable_of_measurable_coe
    intro S hS
    rw [show (fun X : ℝ≥0 → Measure (ℝ × ℕ) => X t S) =
        (fun X => ⨆ n, truncateGenerations n X t S) from
      funext fun X => eq_iSup_truncateGenerations X t hS]
    apply Measurable.iSup
    intro n
    have hcut : Measurable[⨆ n, m n] (truncateGenerations n) :=
      Measurable.of_comap_le (le_iSup m n)
    exact (Measure.measurable_coe hS).comp ((measurable_pi_apply t).comp hcut)
  refine ext_of_generate_finite (⋃ n, {S | MeasurableSet[m n] S})
    (he.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet m).symm)
    (isPiSystem_iUnion_of_monotone _ (fun n => @MeasurableSpace.isPiSystem_measurableSet _ (m n))
      (fun _ _ hij => hm hij)) ?_ ?_
  · intro S hS
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hS
    obtain ⟨U, hU, rfl⟩ := hn
    have hh := congrArg (fun M : Measure (ℝ≥0 → Measure (ℝ × ℕ)) => M U) (h n)
    rwa [Measure.map_apply (measurable_truncateGenerations n) hU,
      Measure.map_apply (measurable_truncateGenerations n) hU] at hh
  · have hh := congrArg (fun M : Measure (ℝ≥0 → Measure (ℝ × ℕ)) => M univ) (h 0)
    simpa only [Measure.map_apply (measurable_truncateGenerations 0) MeasurableSet.univ,
      preimage_univ] using hh

end GrowthFragmentationMartingales.N6
