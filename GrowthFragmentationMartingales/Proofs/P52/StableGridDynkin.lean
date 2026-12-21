/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableFeller
public import GrowthFragmentationMartingales.Proofs.P52.StableKernelRestart
public import Mathlib.Probability.Process.Stopping

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ZeroAtInfty
open BGW.Skorokhod BGW.Probability.Feller

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

/-- The real-valued restart identity for bounded measurable tests of the stable past and
the centered future. -/
theorem integral_stable_restart_bounded (hX : IsStableProcess θ ρ C X μ) (s : ℝ≥0)
    {G : (Iic s → ℝ) × DLoc → ℝ} (hG : Measurable G) {K : ℝ} (hK : ∀ p, ‖G p‖ ≤ K) :
    (∫ ω, G ((fun u : Iic s => X ω u), DLoc.shift s (stableCadlagPath hX ω)) ∂μ) =
      ∫ ω, ∫ ω', G ((fun u : Iic s => X ω u), stableCadlagPath hX ω') ∂μ ∂μ := by
  let Y (ω : Ω) (u : Iic s) := X ω u
  let R (ω : Ω) := DLoc.shift s (stableCadlagPath hX ω)
  let D := stableCadlagPath hX
  let := hX.isProbabilityMeasure
  have hY : Measurable Y := measurable_pi_iff.mpr fun u => hX.measurable u
  have hD : Measurable D := measurable_stableCadlagPath hX
  have hR : Measurable R := (measurable_stable_shift s).comp hD
  have hprod := (indepFun_stable_past_shift hX s).map_prod_eq_prod_map_map
    hY.aemeasurable hR.aemeasurable
  have hInt : Integrable G ((μ.map Y).prod (μ.map D)) :=
    (integrable_const K).mono' hG.aestronglyMeasurable (ae_of_all _ hK)
  change (∫ ω, G (Y ω, R ω) ∂μ) = ∫ ω, ∫ ω', G (Y ω, D ω') ∂μ ∂μ
  rw [← integral_map (hY.prodMk hR).aemeasurable hG.aestronglyMeasurable, hprod,
    stable_shift_cadlagLaw hX s, integral_prod _ hInt, integral_map hY.aemeasurable
      hInt.integral_prod_left.aestronglyMeasurable]
  congr 1
  funext ω
  exact integral_map hD.aemeasurable (hG.comp measurable_prodMk_left).aestronglyMeasurable

/-- At each step of a deterministic grid, a past event sees the exact stable convolution
transition as conditional one-step expectation. -/
theorem setIntegral_stable_step (hX : IsStableProcess θ ρ C X μ)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ)
    (f : C₀(ℝ, ℝ)) (x : ℝ) (s u : ℝ≥0) {B : Set (Iic s → ℝ)} (hB : MeasurableSet B) :
    let E := (fun w (r : Iic s) => X w r) ⁻¹' B
    (∫ w in E, f (x + X w (s + u)) ∂μ) = ∫ w in E, S.op u f (x + X w s) ∂μ := by
  let Y (w : Ω) (r : Iic s) := X w r
  let E := Y ⁻¹' B
  let v : Iic s := ⟨s, le_rfl⟩
  let H (p : (Iic s → ℝ) × DLoc) := B.indicator
    (fun z => f (x + z v + p.2.1 u)) p.1
  have hY : Measurable Y := measurable_pi_iff.mpr fun r => hX.measurable r
  have hm : Measurable (fun p : (Iic s → ℝ) × DLoc => p.1 v) :=
    (measurable_pi_apply v).comp measurable_fst
  have hH : Measurable H := by
    classical
    change Measurable ((Prod.fst ⁻¹' B).indicator (fun p : (Iic s → ℝ) × DLoc =>
      f (x + p.1 v + p.2.1 u)))
    exact (f.continuous.measurable.comp ((hm.const_add x).add
      ((DLoc.measurable_eval u).comp measurable_snd))).indicator (measurable_fst hB)
  have hbound (p : (Iic s → ℝ) × DLoc) : ‖H p‖ ≤ ‖f‖ := by
    by_cases hp : p.1 ∈ B
    · simp only [H, indicator_of_mem hp]
      exact f.toBCF.norm_coe_le_norm _
    · simp only [H, indicator_of_notMem hp, norm_zero, norm_nonneg]
  have hrestart := integral_stable_restart_bounded hX s hH hbound
  dsimp only
  rw [← integral_indicator (hY hB), ← integral_indicator (hY hB)]
  calc
    _ = ∫ w, H (Y w, DLoc.shift s (stableCadlagPath hX w)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases hw : w ∈ E
      · have hb : Y w ∈ B := hw
        rw [indicator_of_mem hw]
        simp only [H, indicator_of_mem hb]
        apply congrArg f
        change x + X w (s + u) = x + X w s + (X w (s + u) - X w s)
        ring
      · have hb : Y w ∉ B := hw
        rw [indicator_of_notMem hw]
        simp only [H, indicator_of_notMem hb]
    _ = ∫ w, ∫ w', H (Y w, stableCadlagPath hX w') ∂μ ∂μ := hrestart
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases hw : w ∈ E
      · have hb : Y w ∈ B := hw
        rw [indicator_of_mem hw, hS]
        simp only [H, indicator_of_mem hb]
        rfl
      · have hb : Y w ∉ B := hw
        rw [indicator_of_notMem hw]
        simp only [H, indicator_of_notMem hb, integral_zero]

/-- On any increasing deterministic grid, the payoff at a bounded stop equals the
initial payoff plus the sum of conditional transition increments before stopping. -/
theorem stable_grid_dynkin (hX : IsStableProcess θ ρ C X μ)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ)
    (f : C₀(ℝ, ℝ)) (x : ℝ) (v : ℕ → ℝ≥0) (hv : Monotone v) (hv0 : v 0 = 0)
    {N : ℕ} (τ : Ω → WithTop ℕ) (hτ : ∀ ω, τ ω ≤ N)
    (hpast : ∀ i : ℕ, ∃ B : Set (Iic (v i) → ℝ), MeasurableSet B ∧
      {w | (i : WithTop ℕ) < τ w} = (fun w (r : Iic (v i)) => X w r) ⁻¹' B) :
    (∫ w, stoppedValue (fun i w => f (x + X w (v i))) τ w ∂μ) =
      f x + ∑ i ∈ Finset.range (N + 1), ∫ w in {w | (i : WithTop ℕ) < τ w},
        (S.op (v (i + 1) - v i) f (x + X w (v i)) - f (x + X w (v i))) ∂μ := by
  classical
  let := hX.isProbabilityMeasure
  let M (i : ℕ) (w : Ω) := f (x + X w (v i))
  have hi (i : ℕ) : Integrable (M i) μ := (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp ((hX.measurable _).const_add x)).aestronglyMeasurable
    (ae_of_all _ fun _ => f.toBCF.norm_coe_le_norm _)
  let E (i : ℕ) := {w : Ω | (i : WithTop ℕ) < τ w}
  have hmE (i : ℕ) : MeasurableSet (E i) := by
    obtain ⟨B, hB, he⟩ := hpast i
    rw [show E i = _ from he]
    have hm : Measurable (fun w (r : Iic (v i)) => X w r) :=
      measurable_pi_iff.mpr fun r => hX.measurable r
    exact hm hB
  have H := stoppedValue_sub_eq_sum' (u := M) (τ := fun _ => (0 : WithTop ℕ)) (π := τ)
    (fun _ => bot_le) hτ
  have hM0 : (fun w => stoppedValue M (fun _ => (0 : WithTop ℕ)) w) = fun _ => f x := by
    funext w
    change f (x + X w (v 0)) = f x
    rw [hv0, hX.zero, add_zero]
  have htel (w : Ω) : stoppedValue M τ w =
      f x + ∑ i ∈ Finset.range (N + 1), (E i).indicator (M (i + 1) - M i) w := by
    have hh := congrFun H w
    have hzero : stoppedValue M (fun _ => 0) w = f x := congrFun hM0 w
    simp only [Pi.sub_apply, hzero, Finset.sum_apply, zero_le, true_and] at hh
    change stoppedValue M τ w - f x = ∑ i ∈ Finset.range (N + 1),
      (E i).indicator (M (i + 1) - M i) w at hh
    rw [← hh]
    ring
  change (∫ w, stoppedValue M τ w ∂μ) = _
  simp_rw [htel]
  have hconst : (∫ _ : Ω, f x ∂μ) = f x := by simp
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ =>
    ((hi (i + 1)).sub (hi i)).indicator (hmE i))), hconst, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hmE i)]
    have hSi : Integrable (fun w => S.op (v (i + 1) - v i) f (x + X w (v i))) μ :=
      (integrable_const ‖S.op (v (i + 1) - v i) f‖).mono'
        ((S.op _ f).continuous.measurable.comp ((hX.measurable _).const_add x)).aestronglyMeasurable
        (ae_of_all _ fun _ => (S.op (v (i + 1) - v i) f).toBCF.norm_coe_le_norm _)
    change (∫ w in E i, M (i + 1) w - M i w ∂μ) = _
    rw [integral_sub (hi (i + 1)).integrableOn (hi i).integrableOn,
      integral_sub hSi.integrableOn (hi i).integrableOn]
    congr 1
    obtain ⟨B, hB, he⟩ := hpast i
    change (∫ w in E i, M (i + 1) w ∂μ) =
      ∫ w in E i, S.op (v (i + 1) - v i) f (x + X w (v i)) ∂μ
    rw [show E i = _ from he, ← setIntegral_stable_step hX S hS f x _ _ hB,
      add_tsub_cancel_of_le (hv (Nat.le_succ i))]
  · intro i _
    exact ((hi (i + 1)).sub (hi i)).indicator (hmE i)

end GrowthFragmentationMartingales.P52
