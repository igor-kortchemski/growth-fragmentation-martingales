/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Approximation
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Synchronization

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Under a common coupling, coordinate convergence of a finite cutoff
population gives joint convergence if the common jumps of the limits have
a shared activation with the correct limiting jump sizes. The condition
includes the simultaneous jump of a mother and the birth of her daughter. -/
theorem tendstoInLaw_cutoff_of_shared_activation {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0 → I → ℝ} {Z : Ω → ℝ≥0 → I → ℝ}
    (hY : ∀ n, AEPath μ (Y n)) (hZ : AEPath μ Z)
    (h : ∀ᵐ w ∂μ, ∀ i, J1Tendsto (fun n t => Y n w t i) (fun t => Z w t i))
    (hshared : ∀ᵐ w ∂μ, ∀ (i j : I) (s : ℝ≥0), i ≠ j →
      drop (fun t => Z w t i) s ≠ 0 → drop (fun t => Z w t j) s ≠ 0 →
      ∃ z : ℕ → ℝ≥0, Tendsto z atTop (𝓝 s) ∧
        Tendsto (fun n => drop (fun t => Y n w t i) (z n)) atTop
          (𝓝 (drop (fun t => Z w t i) s)) ∧
        Tendsto (fun n => drop (fun t => Y n w t j) (z n)) atTop
          (𝓝 (drop (fun t => Z w t j) s))) :
    TendstoInLaw atTop (fun _ => μ) Y μ Z := by
  apply tendstoInLawJoint_of_ae_tendsto hY (fun _ => aemeasurable_const) hZ aemeasurable_const
  filter_upwards [h, hshared, ae_all_iff.mpr fun n => (hY n).2, hZ.2] with w hw hs hcy hcz
  refine ⟨?_, tendsto_const_nhds⟩
  apply Corollary19Node.j1Tendsto_pi_of_shared_activation
    (fun i n => (hcy n).continuous_comp (continuous_apply i))
    (fun i => hcz.continuous_comp (continuous_apply i)) hw
  intro i j s hij hi hj
  obtain ⟨z, hz, hzi, hzj⟩ := hs i j s hij hi hj
  let δ := min |drop (fun t => Z w t i) s| |drop (fun t => Z w t j) s| / 2
  have hδ : 0 < δ := half_pos (lt_min (abs_pos.mpr hi) (abs_pos.mpr hj))
  refine ⟨z, δ, hδ, hz, ?_⟩
  have hmin : δ < min |drop (fun t => Z w t i) s| |drop (fun t => Z w t j) s| :=
    half_lt_self (lt_min (abs_pos.mpr hi) (abs_pos.mpr hj))
  exact ((hzi.abs).eventually_const_lt (hmin.trans_le (min_le_left _ _))).and
    ((hzj.abs).eventually_const_lt (hmin.trans_le (min_le_right _ _)))

/-- For a finite generation, pairwise (J_1) convergence is enough at
the pairs which share limiting jumps. At such a jump the pair clock
provides one activation for both coordinates. -/
theorem j1Tendsto_cutoff_of_pairwise_births {I : Type*} [Fintype I] [Nonempty I]
    {Y : ℕ → ℝ≥0 → I → ℝ} {Z : ℝ≥0 → I → ℝ}
    (hY : ∀ i n, IsCadlag (fun t => Y n t i)) (hZ : ∀ i, IsCadlag (fun t => Z t i))
    (hcoord : ∀ i, J1Tendsto (fun n t => Y n t i) (fun t => Z t i))
    (hpair : ∀ i j, i ≠ j →
      (∃ t, drop (fun s => Z s i) t ≠ 0 ∧ drop (fun s => Z s j) t ≠ 0) →
      J1Tendsto (fun n t (b : Bool) => if b then Y n t j else Y n t i)
        (fun t (b : Bool) => if b then Z t j else Z t i)) :
    J1Tendsto Y Z := by
  apply Corollary19Node.j1Tendsto_pi_of_shared_activation hY hZ hcoord
  intro i j s hij hi hj
  obtain ⟨clock, hc, hp⟩ := hpair i j hij ⟨s, hi, hj⟩
  have H (b : Bool) :
      ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => if b then Y n (clock n t) j else Y n (clock n t) i)
        (fun t => if b then Z t j else Z t i) atTop (Iic T) := by
    intro T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hp T) (ε / 2) (half_pos hε)]
      with n hn t ht
    have H := (dist_pi_le_iff (half_pos hε).le).mp (hn t ht).le b
    exact H.trans_lt (half_lt_self hε)
  have Hi := Corollary19Node.tendsto_drop_of_clock (hY i) (hZ i)
    (by simpa only [Bool.false_eq_true, ite_false] using H false)
    (s := s) (z := fun n => clock n s) (Eventually.of_forall fun _ => rfl)
  have Hj := Corollary19Node.tendsto_drop_of_clock (hY j) (hZ j)
    (by simpa only [ite_true] using H true)
    (s := s) (z := fun n => clock n s) (Eventually.of_forall fun _ => rfl)
  let ε := min |drop (fun t => Z t i) s| |drop (fun t => Z t j) s| / 2
  have hpos : 0 < min |drop (fun t => Z t i) s| |drop (fun t => Z t j) s| :=
    lt_min (abs_pos.mpr hi) (abs_pos.mpr hj)
  have hlt : ε < min |drop (fun t => Z t i) s| |drop (fun t => Z t j) s| := half_lt_self hpos
  refine ⟨fun n => clock n s, ε, half_pos hpos, ?_, ?_⟩
  · simpa only [id_eq] using hc.tendsto_at s
  · exact (Hi.abs.eventually_const_lt (hlt.trans_le (min_le_left _ _))).and
      (Hj.abs.eventually_const_lt (hlt.trans_le (min_le_right _ _)))

end GrowthFragmentationMartingales.T68R
