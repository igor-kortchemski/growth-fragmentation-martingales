/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace GrowthFragmentationMartingales.N17

private theorem exists_start_lt {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0))
    {t : ℝ≥0} (ht : 0 < t) : ∃ n, τ n < t :=
  (hτ.eventually (Iio_mem_nhds ht)).exists

/-- Glue paths given on progressively earlier positive-time tails and set the
value at zero to zero. The first covering tail can be selected measurably. -/
noncomputable def glueEntrance (τ : ℕ → ℝ≥0) (p : ℕ → Path)
    (hτ : Tendsto τ atTop (𝓝 0)) : Path :=
  open Classical in
  fun t => if ht : 0 < t then p (Nat.find (exists_start_lt hτ ht)) t else 0

@[simp] theorem glueEntrance_zero (τ : ℕ → ℝ≥0) (p : ℕ → Path)
    (hτ : Tendsto τ atTop (𝓝 0)) : glueEntrance τ p hτ 0 = 0 := by
  simp [glueEntrance]

/-- On each covered tail the glued path equals the prescribed path, provided
the tails agree on overlaps. -/
theorem glueEntrance_eq {τ : ℕ → ℝ≥0} {p : ℕ → Path}
    (hτ : Tendsto τ atTop (𝓝 0))
    (hcompat : ∀ n m t, τ n < t → τ m < t → p n t = p m t)
    {n : ℕ} {t : ℝ≥0} (ht : τ n < t) : glueEntrance τ p hτ t = p n t := by
  have ht₀ := (show 0 ≤ τ n from zero_le).trans_lt ht
  classical
  rw [glueEntrance, dite_eq_left ht₀]
  exact hcompat _ _ _ (Nat.find_spec (exists_start_lt hτ ht₀)) ht

/-- At every deterministic time, gluing measurable cut times and measurable
evaluations gives a measurable evaluation. -/
theorem measurable_glueEntrance {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → ℕ → ℝ≥0} {p : Ω → ℕ → Path}
    (hτ : ∀ w, Tendsto (τ w) atTop (𝓝 0))
    (hcut : ∀ n, Measurable (fun w => τ w n))
    (hp : ∀ n t, Measurable (fun w => p w n t)) (t : ℝ≥0) :
    Measurable (fun w => glueEntrance (τ w) (p w) (hτ w) t) := by
  classical
  by_cases ht : 0 < t
  · simp only [glueEntrance, dite_eq_left ht]
    exact Measurable.find (fun n => hp n t)
      (fun n => measurableSet_lt (hcut n) measurable_const)
      (fun w => exists_start_lt (hτ w) ht)
  · simpa only [glueEntrance, dite_eq_right ht] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))

/-- Compatible càdlàg tails yield a càdlàg entrance path when the tails are
uniformly small near the origin. -/
theorem isCadlag_glueEntrance {τ : ℕ → ℝ≥0} {p : ℕ → Path}
    (hτ : Tendsto τ atTop (𝓝 0)) (hp : ∀ n, IsCadlag (p n))
    (hcompat : ∀ n m t, τ n < t → τ m < t → p n t = p m t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ n t, τ n < t → t < δ → |p n t| < ε) :
    IsCadlag (glueEntrance τ p hτ) := by
  let Z := glueEntrance τ p hτ
  have hnear (t : ℝ≥0) (ht : 0 < t) :
      ∃ n, Z t = p n t ∧ Z =ᶠ[𝓝 t] p n := by
    obtain ⟨n, hn⟩ := exists_start_lt hτ ht
    refine ⟨n, glueEntrance_eq hτ hcompat hn, ?_⟩
    have he : ∀ᶠ u in 𝓝 t, u ∈ Ioi (τ n) := Ioi_mem_nhds hn
    exact he.mono fun _ hs => glueEntrance_eq hτ hcompat hs
  have hzero : Tendsto Z (𝓝[>] 0) (𝓝 (Z 0)) := by
    rw [show Z 0 = 0 from glueEntrance_zero τ p hτ]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hsmall ε hε
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht htδ
    obtain ⟨n, hn⟩ := exists_start_lt hτ ht
    rw [show Z t = p n t from glueEntrance_eq hτ hcompat hn, Real.dist_eq, sub_zero]
    exact hbound n t hn htδ
  refine ⟨?_, ?_⟩
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨n, hn, he⟩ := hnear t ht
      change Tendsto Z (𝓝[>] t) (𝓝 (Z t))
      rw [hn]
      exact ((hp n).isRightContinuous t).tendsto.congr'
        (he.filter_mono nhdsWithin_le_nhds).symm
    · have he : t = 0 := le_antisymm (le_of_not_gt ht) (show 0 ≤ t from zero_le)
      subst t
      exact hzero
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨n, _, he⟩ := hnear t ht
      obtain ⟨l, hl⟩ := (hp n).tendsto_nhdsLT t
      exact ⟨l, hl.congr' (he.filter_mono nhdsWithin_le_nhds).symm⟩
    · have he : t = 0 := le_antisymm (le_of_not_gt ht) (show 0 ≤ t from zero_le)
      subst t
      refine ⟨0, ?_⟩
      simp

end GrowthFragmentationMartingales.N17
