/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.UniformTimeGrid

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ZeroAtInfty
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

/-- The first strict passage of the stable process translated by `x` below `a`,
capped at the observation horizon. -/
noncomputable def stableCappedPassage (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (T : ℝ≥0) (w : Ω) : ℝ≥0 :=
  (min (firstPassageBelow (x - a).toNNReal (stableCadlagPath hX w))
    (T : WithTop ℝ≥0)).untopD 0

private theorem coe_stableCappedPassage (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (T : ℝ≥0) (w : Ω) :
    (stableCappedPassage hX x a T w : WithTop ℝ≥0) =
      min (firstPassageBelow (x - a).toNNReal (stableCadlagPath hX w)) (T : WithTop ℝ≥0) := by
  have hn : min (firstPassageBelow (x - a).toNNReal (stableCadlagPath hX w))
      (T : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
  unfold stableCappedPassage
  rw [← hr]
  rfl

theorem measurable_stableCappedPassage (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (T : ℝ≥0) : Measurable (stableCappedPassage hX x a T) :=
  (((measurable_firstPassageBelow_uncurry.comp ((measurable_const (a := (x - a).toNNReal)).prodMk
    (measurable_stableCadlagPath hX))).min (measurable_const (a := (T : WithTop ℝ≥0)))).untopD _)

theorem stableCappedPassage_le (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (T : ℝ≥0) (w : Ω) : stableCappedPassage hX x a T w ≤ T := by
  rw [← WithTop.coe_le_coe, coe_stableCappedPassage]
  exact min_le_right _ _

private theorem lt_stableCappedPassage_iff (hX : IsStableProcess θ ρ C X μ) {x a : ℝ}
    (hax : a < x) (T t : ℝ≥0) {w : Ω}
    (hn : runningInfLoc (stableCadlagPath hX w) t ≠ a - x) :
    t < stableCappedPassage hX x a T w ↔
      t < T ∧ a < x + runningInfLoc (stableCadlagPath hX w) t := by
  let p := stableCadlagPath hX w
  have hc : -((x - a).toNNReal : ℝ) = a - x := by rw [Real.coe_toNNReal _ (by linarith)]; ring
  rw [← WithTop.coe_lt_coe, coe_stableCappedPassage, lt_min_iff]
  constructor
  · rintro ⟨hl, ht⟩
    refine ⟨WithTop.coe_lt_coe.mp ht, ?_⟩
    by_contra! hbad
    have hh : runningInfLoc p t < a - x := lt_of_le_of_ne (by linarith) hn
    obtain ⟨r, hrt, hr⟩ := exists_eval_lt_of_runningInfLoc_lt hh
    rw [← hc] at hr
    exact hl.not_ge ((firstPassageBelow_le_of_eval_lt hr).trans (WithTop.coe_le_coe.mpr hrt))
  · rintro ⟨ht, hi⟩
    refine ⟨lt_of_not_ge ?_, WithTop.coe_lt_coe.mpr ht⟩
    intro hp
    have hh := runningInfLoc_le_of_firstPassageBelow_le p hp
    rw [hc] at hh
    change a < x + runningInfLoc p t at hi
    linarith

theorem ae_uniformGridStop_eq_ceil (hX : IsStableProcess θ ρ C X μ) (hθ : 0 < θ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2) {x a : ℝ} (hax : a < x)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ w ∂μ, ∀ n : ℕ, lowerGridStop hX x a (uniformTime T n) (n + 1) w =
      uniformCeil T n (stableCappedPassage hX x a T w) := by
  have hn (n i : ℕ) : ∀ᵐ w ∂μ, runningInfLoc (stableCadlagPath hX w) (uniformTime T n i) ≠ a - x :=
    measure_eq_zero_iff_ae_notMem.mp
      (stable_runningInf_noAtoms_neg hX hθ hC hphase (uniformTime T n i) (sub_neg.mpr hax))
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hn n))] with w hw
  intro n
  apply eq_of_forall_lt_iff
  intro i
  rw [lt_lowerGridStop_iff hX x a (uniformTime T n) (uniformTime_mono T n),
    lt_uniformCeil_iff hT, NNReal.coe_lt_coe, lt_stableCappedPassage_iff hX hax T _ (hw n i)]
  have he : i < n + 1 ↔ uniformTime T n i < T := by
    calc
      i < n + 1 ↔ uniformTime T n i < uniformTime T n (n + 1) := by
        unfold uniformTime
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
          mul_lt_mul_iff_left₀ (show 0 < (uniformWidth T n : ℝ) by exact_mod_cast uniformWidth_pos hT n)]
        exact Nat.cast_lt.symm
      _ ↔ uniformTime T n i < T := by rw [uniformTime_end]
  rw [he]

/-- The capped passage occurs at the horizon on survival, and the stopped
size is at or below the barrier on the complementary event. -/
theorem ae_stableCappedPassage_cases (hX : IsStableProcess θ ρ C X μ) (hθ : 0 < θ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2) {x a : ℝ} (hax : a < x) (T : ℝ≥0) :
    ∀ᵐ w ∂μ, (w ∈ stableAlive hX (x - a) T ∧ stableCappedPassage hX x a T w = T) ∨
      (w ∉ stableAlive hX (x - a) T ∧ x + X w (stableCappedPassage hX x a T w) ≤ a) := by
  classical
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (stable_runningInf_noAtoms_neg hX hθ hC hphase T (sub_neg.mpr hax))] with w hw
  let p := stableCadlagPath hX w
  let b := firstPassageBelow (x - a).toNNReal p
  let τ := stableCappedPassage hX x a T w
  have hc : -((x - a).toNNReal : ℝ) = a - x := by rw [Real.coe_toNNReal _ (by linarith)]; ring
  by_cases hb : (T : WithTop ℝ≥0) < b
  · have hs : w ∈ stableAlive hX (x - a) T := by
      change 0 < x - a + runningInfLoc p T
      by_contra! hbad
      have hh : runningInfLoc p T < a - x := lt_of_le_of_ne (by linarith) hw
      obtain ⟨r, hrT, hr⟩ := exists_eval_lt_of_runningInfLoc_lt hh
      rw [← hc] at hr
      exact hb.not_ge ((firstPassageBelow_le_of_eval_lt hr).trans (WithTop.coe_le_coe.mpr hrT))
    have ht : τ = T := WithTop.coe_injective (by
      rw [coe_stableCappedPassage]; exact min_eq_right hb.le)
    exact Or.inl ⟨hs, ht⟩
  · have hb' : b ≤ (T : WithTop ℝ≥0) := le_of_not_gt hb
    have hs : w ∉ stableAlive hX (x - a) T := by
      have hh := runningInfLoc_le_of_firstPassageBelow_le p hb'
      rw [hc] at hh
      change ¬0 < x - a + runningInfLoc p T
      linarith
    have ht : b = (τ : WithTop ℝ≥0) := by
      rw [coe_stableCappedPassage]
      exact (min_eq_left hb').symm
    have hy := eval_le_of_firstPassageBelow_eq_coe ht
    rw [hc] at hy
    change X w τ ≤ a - x at hy
    exact Or.inr ⟨hs, by change x + X w τ ≤ a; linarith⟩

/-- At each fixed observation time the capped passage payoff is the live payoff
when the test vanishes at and below the lower barrier. -/
theorem ae_stableCappedPassage_payoff_eq (hX : IsStableProcess θ ρ C X μ) (hθ : 0 < θ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2) {x a : ℝ} (hax : a < x)
    (T : ℝ≥0) {f : ℝ → ℝ} (hf : ∀ y ≤ a, f y = 0) :
    ∀ᵐ w ∂μ, f (x + X w (stableCappedPassage hX x a T w)) =
      (stableAlive hX (x - a) T).indicator (fun z => f (x + X z T)) w := by
  filter_upwards [ae_stableCappedPassage_cases hX hθ hC hphase hax T] with w hw
  rcases hw with ⟨hs, ht⟩ | ⟨hs, hy⟩
  · rw [indicator_of_mem hs, ht]
  · rw [indicator_of_notMem hs, hf _ hy]

end GrowthFragmentationMartingales.P52
