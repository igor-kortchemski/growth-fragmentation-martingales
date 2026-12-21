/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EveRank
public import GrowthFragmentationMartingales.Proofs.S42.EveDecomposition
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N26

private theorem eveJumpTime_pos (e : Path) (j : ℕ) : 0 < eveJumpTime e j := by
  by_contra! h
  have he := le_antisymm h zero_le
  obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp (by rw [he]; exact ENNReal.zero_ne_top)
  have he₀ : s = 0 := ENNReal.coe_eq_zero.mp ((eveJumpTime_of_rank hs).symm.trans he)
  have hp := (discountedJump_pos_iff e s).mp hs.1
  rw [he₀, negJump_zero] at hp
  exact lt_irrefl _ hp

/-- Among the Eve daughters born by a fixed horizon, the total initial power
of the daughters born before a cut tends to zero as the cut tends to zero. -/
theorem tendsto_earlyDaughterWeight (e : Path) (t : ℝ≥0) (q : ℝ)
    (hJ : jumpPowerSum e q t ≠ ⊤) :
    Tendsto (fun b : ℝ≥0 => ∑' j, if eveJumpTime e j ≤ t ∧ eveJumpTime e j < b
      then birthWeight q (eveDaughterSize e j) else 0) (𝓝 0) (𝓝 0) := by
  classical
  let W (j : ℕ) := if eveJumpTime e j ≤ t then birthWeight q (eveDaughterSize e j) else 0
  have hW : (∑' j, W j) ≠ ⊤ := ne_top_of_le_ne_top hJ (tsum_eveDaughter_le_jumpPowerSum e q t)
  let F (b : ℝ≥0) (j : ℕ) := if eveJumpTime e j < b then W j else 0
  have hF (b : ℝ≥0) (j : ℕ) : F b j = if eveJumpTime e j ≤ t ∧ eveJumpTime e j < b
      then birthWeight q (eveDaughterSize e j) else 0 := by
    by_cases h : eveJumpTime e j < (b : ℝ≥0∞) <;> simp [F, W, h]
  have hconv := tendsto_lintegral_filter_of_dominated_convergence
    (μ := Measure.count) (l := 𝓝 (0 : ℝ≥0)) (F := F) (f := fun _ => 0) W
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun b => ae_of_all _ fun j => by
      by_cases h : eveJumpTime e j < (b : ℝ≥0∞) <;> simp [F, h])
    (by simpa only [lintegral_count] using hW)
    (ae_of_all _ fun j => by
      have h := ENNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0))
      have hlt : ∀ᶠ b : ℝ≥0 in 𝓝 0, (b : ℝ≥0∞) < eveJumpTime e j :=
        h.eventually (Iio_mem_nhds (by simpa using eveJumpTime_pos e j))
      exact tendsto_const_nhds.congr' (hlt.mono fun _ hb => (ite_eq_right hb.not_gt).symm))
  simpa only [lintegral_count, lintegral_zero, hF] using hconv

/-- Expected population power from daughters born before a cut, conditional
on a fixed Eve path and observed at time `t`. -/
theorem lintegral_earlyDaughterPopulation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q) (hk : c.kappa q ≤ 0)
    (hneg : c.levy (Iio 0) ≠ 0) (e : Path) (t b : ℝ≥0) :
    (∫⁻ w, ∑' j, if eveJumpTime e j ≤ t ∧ eveJumpTime e j < b then
      popSum α (eveDaughterSize e j) (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
        (t - (eveJumpTime e j).toNNReal) else 0 ∂μ) ≤
      ∑' j, if eveJumpTime e j ≤ t ∧ eveJumpTime e j < b then birthWeight q (eveDaughterSize e j)
      else 0 := by
  classical
  let F (j : ℕ) (w : Ω) := if eveJumpTime e j ≤ t ∧ eveJumpTime e j < b then
      popSum α (eveDaughterSize e j) (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
        (t - (eveJumpTime e j).toNNReal) else 0
  have hm (j : ℕ) : Measurable (F j) := by
    by_cases hj : eveJumpTime e j ≤ (t : ℝ≥0∞) ∧ eveJumpTime e j < (b : ℝ≥0∞)
    · simpa only [F, hj.1, hj.2, true_and, ite_true] using measurable_popSum (isCellDriving_subtree h [j]) α
        (eveDaughterSize e j) q (t - (eveJumpTime e j).toNNReal)
    · simp [F, hj]
  change (∫⁻ w, ∑' j, F j w ∂μ) ≤ _
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : eveJumpTime e j ≤ (t : ℝ≥0∞) ∧ eveJumpTime e j < (b : ℝ≥0∞)
  · simpa only [F, hj.1, hj.2, true_and, ite_true] using
      lintegral_popSum_le_sub (isCellDriving_subtree h [j]) hq hk hneg
        (eveDaughterSize e j) (t - (eveJumpTime e j).toNNReal)
  · simp [F, hj]

end GrowthFragmentationMartingales.N28
