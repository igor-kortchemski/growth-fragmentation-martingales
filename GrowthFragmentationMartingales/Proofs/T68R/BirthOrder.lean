/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutoffMatching

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- Sorting finitely many matched times is eventually stable whenever
the limiting times are distinct. The finite order may use any
tie-breaking convention at the discrete times. -/
theorem eventually_sort_eq_of_tendsto_times {I : Type*} (F : Finset I)
    {r : I → I → Prop} [DecidableRel r] [IsTrans I r] [Std.Antisymm r] [Std.Total r]
    (rₙ : ℕ → I → I → Prop) [∀ n, DecidableRel (rₙ n)] [∀ n, IsTrans I (rₙ n)]
    [∀ n, Std.Antisymm (rₙ n)] [∀ n, Std.Total (rₙ n)]
    {t : I → ℝ≥0} {tₙ : ℕ → I → ℝ≥0}
    (hsep : Set.InjOn t (↑F : Set I))
    (hr : ∀ i ∈ F, ∀ j ∈ F, r i j → t i ≤ t j)
    (hrₙ : ∀ n i, i ∈ F → ∀ j ∈ F, tₙ n i < tₙ n j → rₙ n i j)
    (ht : ∀ i ∈ F, Tendsto (fun n => tₙ n i) atTop (𝓝 (t i))) :
    ∀ᶠ n in atTop, F.sort (rₙ n) = F.sort r := by
  have H (i : I) (hi : i ∈ F) (j : I) (hj : j ∈ F) :
      ∀ᶠ n in atTop, i ≠ j → r i j → rₙ n i j := by
    by_cases h : i ≠ j ∧ r i j
    · have hlt : t i < t j := (hr i hi j hj h.2).lt_of_ne (fun he => h.1 (hsep hi hj he))
      exact ((ht i hi).eventually_lt (ht j hj) hlt).mono fun n hn _ _ => hrₙ n i hi j hj hn
    · exact Eventually.of_forall fun _ hi' hj' => (h ⟨hi', hj'⟩).elim
  have H' : ∀ᶠ n in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j → r i j → rₙ n i j := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    exact H i hi
  filter_upwards [H'] with n hn
  let l := F.sort r
  have hl : l.Nodup := F.sort_nodup r
  have hs : l.Pairwise (rₙ n) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have H := List.pairwise_iff_getElem.mp (F.pairwise_sort r) i j hi hj hij
    have hi' : l[i] ∈ F := (F.mem_sort r).mp (List.getElem_mem hi)
    have hj' : l[j] ∈ F := (F.mem_sort r).mp (List.getElem_mem hj)
    exact hn l[i] hi' l[j] hj' (fun he =>
      hij.ne (hl.getElem_inj_iff.mp he)) H
  have H := (List.toFinset_sort (rₙ n) hl).mpr hs
  simpa [l] using H

end GrowthFragmentationMartingales.T68R
