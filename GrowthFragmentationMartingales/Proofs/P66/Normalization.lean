/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import PlanarMapsGrowthFragmentations.Paths.LawMapping

public section

open Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

private theorem tendstoInLaw_affine {ι Ω Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ι → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : ι → Ω → ℝ≥0 → ℝ}
    {Z : Ω' → ℝ≥0 → ℝ} (h : TendstoInLaw l μ Y ν Z)
    {a b : ι → ℝ} (ha : Tendsto a l (𝓝 1)) (hb : Tendsto b l (𝓝 0)) :
    TendstoInLaw l μ (fun n ω t => a n * Y n ω t + b n) ν Z := by
  let z : ℝ × ℝ := (1, 0)
  have hconst : TendstoInLawJoint l μ Y (fun _ _ => z) ν Z (fun _ => z) := by
    refine ⟨fun n => ⟨(h.1 n).1, aemeasurable_const⟩, ⟨h.2.1.1, aemeasurable_const⟩,
      h.2.2.1, h.2.2.2.1, ?_⟩
    intro Φ hΦ hB hcont
    refine h.2.2.2.2 (fun p => Φ (p.1, z)) (hΦ.comp (measurable_fst.prodMk measurable_const))
      (let ⟨B, hB⟩ := hB; ⟨B, fun p => hB (p.1, z)⟩) ?_
    intro f g _ _ hf hg hfg _
    exact hcont f g (fun _ => z) z hf hg hfg tendsto_const_nhds
  have hmarks : TendstoInLawJoint l μ Y (fun n _ => (a n, b n)) ν Z (fun _ => z) := by
    apply hconst.slutsky (fun n => hconst.aePath n) (fun _ => aemeasurable_const)
    · intro T η hη
      refine tendsto_const_nhds.congr (fun _ => ?_)
      simp [not_lt.mpr hη.le]
    · intro η hη
      have hd : Tendsto (fun n => dist z (a n, b n)) l (𝓝 0) := by
        have hpair : Tendsto (fun n => (a n, b n)) l (𝓝 z) := ha.prodMk_nhds hb
        have hz : Tendsto (fun _ : ι => z) l (𝓝 z) := tendsto_const_nhds
        simpa only [dist_self] using hz.dist hpair
      apply tendsto_const_nhds.congr'
      filter_upwards [hd.eventually_lt_const hη] with n hn
      simp [not_lt.mpr hn.le]
  have hmap := hmarks.postcomp_mark (G := fun p : (ℝ × ℝ) × ℝ => p.1.1 * p.2 + p.1.2)
    (by fun_prop) (k := fun _ => ()) continuous_const
  simpa [TendstoInLaw, z] using hmap

/-- Subtracting the added unit of perimeter and changing the denominator from
`n + 1` to `n` preserve the limit. The hypothesis already uses the desired clock. -/
theorem tendstoInLaw_unshift_perimeter {ι Ω Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ι → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {P : ι → Ω → ℝ≥0 → ℕ} {Z : Ω' → ℝ≥0 → ℝ}
    (h : TendstoInLaw l μ (fun i ω t => ((P i ω t : ℝ) + 1) / ((n i : ℝ) + 1)) ν Z) :
    TendstoInLaw l μ (fun i ω t => (P i ω t : ℝ) / n i) ν Z := by
  have hinv : Tendsto (fun i => (n i : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have ha : Tendsto (fun i => ((n i : ℝ) + 1) / n i) l (𝓝 1) := by
    have hh := hinv.const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with i hi
    have hn' : 0 < (n i : ℝ) := by exact_mod_cast hi
    change 1 + (n i : ℝ)⁻¹ = ((n i : ℝ) + 1) / n i
    field_simp
  have hb : Tendsto (fun i => -(n i : ℝ)⁻¹) l (𝓝 0) := by simpa using hinv.neg
  have haffine := tendstoInLaw_affine h ha hb
  have hpath :
      (fun i ω t => (((n i : ℝ) + 1) / n i) * (((P i ω t : ℝ) + 1) / ((n i : ℝ) + 1)) +
        -(n i : ℝ)⁻¹) = (fun i ω t => (P i ω t : ℝ) / n i) := by
    funext i ω t
    by_cases hz : n i = 0
    · simp [hz]
    · have hpos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hpos' : 0 < (n i : ℝ) + 1 := by positivity
      field_simp [hpos.ne', hpos'.ne']
      ring
  rwa [hpath] at haffine

end GrowthFragmentationMartingales.P66
