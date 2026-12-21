/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.GenHistory

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

abbrev EnrichedHistory (t : ℝ≥0) := Iic t → Measure (ℝ × ℕ)

/-- Forget generations above `n` in every observation of the history. -/
noncomputable def truncateHistory {t : ℝ≥0} (n : ℕ) (H : EnrichedHistory t) : EnrichedHistory t :=
  fun s => (H s).restrict {p | p.2 ≤ n}

theorem measurable_truncateHistory (t : ℝ≥0) (n : ℕ) :
    Measurable (truncateHistory (t := t) n) := by
  apply Measurable.of_eval
  intro s
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [truncateHistory, Measure.restrict_apply hA]
  exact (Measure.measurable_coe (hA.inter (measurableSet_le measurable_snd measurable_const))).comp
    (measurable_pi_apply s)

theorem truncateHistory_truncateHistory {t : ℝ≥0} {n m : ℕ} (hnm : n ≤ m) (H : EnrichedHistory t) :
    truncateHistory n (truncateHistory m H) = truncateHistory n H := by
  funext s
  simp only [truncateHistory]
  rw [Measure.restrict_restrict (measurableSet_le measurable_snd measurable_const),
    inter_eq_left.mpr (fun _ hp => hp.trans hnm)]

/-- A measure on enriched histories is determined by its finite-generation restrictions. -/
theorem eq_measure_of_truncateHistory {t : ℝ≥0} {P Q : Measure (EnrichedHistory t)}
    (hfin : P univ ≠ ⊤)
    (h : ∀ n S, MeasurableSet S → P (truncateHistory n ⁻¹' S) = Q (truncateHistory n ⁻¹' S)) :
    P = Q := by
  let m (n : ℕ) := MeasurableSpace.comap (truncateHistory (t := t) n) inferInstance
  have hm : Monotone m := by
    intro n k hnk
    change MeasurableSpace.comap (truncateHistory (t := t) n) inferInstance ≤
      MeasurableSpace.comap (truncateHistory (t := t) k) inferInstance
    rw [show truncateHistory (t := t) n = truncateHistory n ∘ truncateHistory k from
      funext fun H => (truncateHistory_truncateHistory hnk H).symm, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_truncateHistory t n).comap_le
  have he : (⨆ n, m n) = (inferInstance : MeasurableSpace (EnrichedHistory t)) := by
    refine le_antisymm (iSup_le fun n => (measurable_truncateHistory t n).comap_le) ?_
    have hEval (s : Iic t) : Measurable[⨆ n, m n] (fun H : EnrichedHistory t => H s) := by
      apply Measure.measurable_of_measurable_coe
      intro S hS
      have heq (H : EnrichedHistory t) : H s S = ⨆ n : ℕ, truncateHistory n H s S := by
        simp only [truncateHistory, Measure.restrict_apply hS]
        have hU : (⋃ n : ℕ, S ∩ {p : ℝ × ℕ | p.2 ≤ n}) = S := by
          ext p
          exact ⟨fun hp => (mem_iUnion.mp hp).choose_spec.1, fun hp => mem_iUnion.mpr ⟨p.2, hp, show p.2 ≤ p.2 from le_rfl⟩⟩
        conv_lhs => rw [← hU]
        exact Monotone.measure_iUnion (fun i j hij => inter_subset_inter_right _ (fun _ hp => hp.trans hij))
      have hn (n : ℕ) : Measurable[⨆ k, m k] (fun H => truncateHistory n H s S) := by
        have ht : Measurable[⨆ k, m k, inferInstance] (truncateHistory (t := t) n) :=
          Measurable.of_comap_le (le_iSup m n)
        have hProj : Measurable (fun H : EnrichedHistory t => H s S) :=
          (Measure.measurable_coe hS).comp (measurable_pi_apply s)
        exact hProj.comp ht
      change Measurable[⨆ k, m k] (fun H : EnrichedHistory t => H s S)
      rw [show (fun H : EnrichedHistory t => H s S) =
        fun H => ⨆ n, truncateHistory n H s S from funext heq]
      exact Measurable.iSup hn
    exact iSup_le fun s : Iic t => (hEval s).comap_le
  let G (n : ℕ) := {S : Set (EnrichedHistory t) | MeasurableSet[m n] S}
  let C := ⋃ n, G n
  have hC : IsPiSystem C := by
    intro S hS T hT _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hS
    obtain ⟨k, hk⟩ := mem_iUnion.mp hT
    exact mem_iUnion.mpr ⟨max n k, ((hm (le_max_left n k)) S hn).inter ((hm (le_max_right n k)) T hk)⟩
  have hgen : (inferInstance : MeasurableSpace (EnrichedHistory t)) = MeasurableSpace.generateFrom C := by
    rw [← he, ← MeasurableSpace.iSup_generateFrom]
    apply congrArg iSup
    funext n
    exact (@MeasurableSpace.generateFrom_measurableSet _ (m n)).symm
  apply Measure.ext_of_generateFrom_of_cover_subset (T := {univ}) hgen hC
  · intro S hS
    subst S
    exact mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (m 0)⟩
  · exact countable_singleton _
  · simp
  · simpa
  · intro S hS
    obtain ⟨n, hn⟩ := mem_iUnion.mp hS
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hn
    exact h n A hA

/-- Nonnegative countable sums commute with increasing limits. -/
theorem iSup_tsum_monotone {I : Type*} (F : ℕ → I → ℝ≥0∞)
    (hF : ∀ i, Monotone (fun n => F n i)) :
    (⨆ n, ∑' i, F n i) = ∑' i, ⨆ n, F n i := by
  classical
  apply le_antisymm
  · exact iSup_le fun n => ENNReal.tsum_le_tsum fun i => le_iSup (fun n => F n i) n
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have he : (∑ i ∈ s, ⨆ n, F n i) = ⨆ n, ∑ i ∈ s, F n i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi, ih]
        exact ENNReal.iSup_add_iSup_of_monotone (hF i)
          (fun n m hnm => Finset.sum_le_sum fun j _ => hF j hnm)
    rw [he]
    exact iSup_le fun n => le_iSup_of_le n (ENNReal.sum_le_tsum s)

end GrowthFragmentationMartingales.N20
