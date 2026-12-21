/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private theorem invOne_add_remainder {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 + y)⁻¹ - (1 + x)⁻¹ + ((1 + x) ^ 2)⁻¹ * (y - x) =
      (y - x) ^ 2 / ((1 + y) * (1 + x) ^ 2) := by
  have hx' : (1 + x : ℝ) ≠ 0 := by positivity
  have hy' : (1 + y : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Each large downward increment from a bounded level incurs a
uniform positive cost in a bounded convex transform of the martingale. -/
theorem integral_count_large_martingale_drops_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hx : ∀ n, 0 ≤ᵐ[μ] X n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (N : ℕ) :
    (δ ^ 2 / (1 + M) ^ 3) *
      (∫ w, (((Finset.range N).filter
        (fun n => X n w ≤ M ∧ δ ≤ X n w - X (n + 1) w)).card : ℝ) ∂μ) ≤ 1 := by
  classical
  let f (n : ℕ) (w : Ω) : ℝ := (1 + X n w)⁻¹
  let g (n : ℕ) (w : Ω) : ℝ := ((1 + X n w) ^ 2)⁻¹
  let B (n : ℕ) (w : Ω) := f (n + 1) w - f n w + g n w * (X (n + 1) w - X n w)
  let a := δ ^ 2 / (1 + M) ^ 3
  have ha : 0 < a := by dsimp [a]; positivity
  have hF (n : ℕ) : Measurable (f n) := by
    exact (measurable_const.add ((hX.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl)).inv
  have hG (n : ℕ) : StronglyMeasurable[ℱ n] (g n) := by
    exact (((measurable_const.add (hX.stronglyMeasurable n).measurable).pow_const 2).inv).stronglyMeasurable
  have hfR (n : ℕ) : ∀ᵐ w ∂μ, 0 ≤ f n w ∧ f n w ≤ 1 := by
    filter_upwards [hx n] with w hw
    change 0 ≤ X n w at hw
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hgR (n : ℕ) : ∀ᵐ w ∂μ, ‖g n w‖ ≤ 1 := by
    filter_upwards [hx n] with w hw
    change 0 ≤ X n w at hw
    have H : (1 : ℝ) ≤ (1 + X n w) ^ 2 := one_le_pow₀ (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans H))]
    exact inv_le_one_of_one_le₀ H
  have hfI (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (1 : ℝ)).mono' (hF n).aestronglyMeasurable
      ((hfR n).mono fun _ h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have hgI (n j : ℕ) : Integrable (fun w => g n w * X j w) μ :=
    (hX.integrable j).bdd_mul ((hG n).mono (ℱ.le n)).aestronglyMeasurable (hgR n)
  have hmul (n : ℕ) :
      ∫ w, g n w * (X (n + 1) w - X n w) ∂μ = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (hgI n _) (hgI n _)]
    refine sub_eq_zero.mpr ?_
    have H := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hG n)
      (hX.integrable (n + 1)) 1 (hgR n)
    rw [← integral_condExp (ℱ.le n)]
    apply integral_congr_ae
    filter_upwards [H, hX.condExp_ae_eq (Nat.le_succ n)] with w hw hw'
    exact hw.trans (congrArg (g n w * ·) hw')
  have hBI (n : ℕ) : Integrable (B n) μ := by
    have H : Integrable (fun w => g n w * (X (n + 1) w - X n w)) μ := by
      simp only [mul_sub]
      exact (hgI n _).sub (hgI n _)
    exact ((hfI (n + 1)).sub (hfI n)).add H
  have hB (n : ℕ) : ∫ w, B n w ∂μ = (∫ w, f (n + 1) w ∂μ) - ∫ w, f n w ∂μ := by
    change (∫ w, (f (n + 1) w - f n w) + g n w * (X (n + 1) w - X n w) ∂μ) = _
    have H : Integrable (fun w => g n w * (X (n + 1) w - X n w)) μ := by
      simp only [mul_sub]
      exact (hgI n _).sub (hgI n _)
    calc
      _ = (∫ w, f (n + 1) w - f n w ∂μ) +
          ∫ w, g n w * (X (n + 1) w - X n w) ∂μ :=
        integral_add (f := fun w => f (n + 1) w - f n w)
          ((hfI (n + 1)).sub (hfI n)) H
      _ = _ := by
        rw [hmul, add_zero]
        exact integral_sub (hfI (n + 1)) (hfI n)

  let E (n : ℕ) := {w | X n w ≤ M ∧ δ ≤ X n w - X (n + 1) w}
  have he (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le ((hX.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl) measurable_const).inter
      (measurableSet_le measurable_const
        (((hX.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl).sub
          ((hX.stronglyMeasurable (n + 1)).measurable.mono (ℱ.le _) le_rfl)))
  have hlow (n : ℕ) : ∀ᵐ w ∂μ, (E n).indicator (fun _ => a) w ≤ B n w := by
    filter_upwards [hx n, hx (n + 1)] with w hxw hyw
    change 0 ≤ X n w at hxw
    change 0 ≤ X (n + 1) w at hyw
    simp only [B, f, g, invOne_add_remainder hxw hyw]
    by_cases hw : w ∈ E n
    · rw [indicator_of_mem hw]
      obtain ⟨h₁, h₂⟩ := hw
      have hY : X (n + 1) w ≤ M := by linarith
      have hden : 0 < (1 + X (n + 1) w) * (1 + X n w) ^ 2 := by positivity
      have hden' : (1 + X (n + 1) w) * (1 + X n w) ^ 2 ≤ (1 + M) ^ 3 := by
        calc
          _ ≤ (1 + M) * (1 + M) ^ 2 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
              (by positivity) (by positivity)
          _ = _ := by ring
      have hnum : δ ^ 2 ≤ (X (n + 1) w - X n w) ^ 2 := by
        calc
          _ ≤ (X n w - X (n + 1) w) ^ 2 := pow_le_pow_left₀ hδ.le h₂ _
          _ = _ := by ring
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hden hden').trans
        (div_le_div_of_nonneg_right hnum hden.le)
    · rw [indicator_of_notMem hw]
      positivity
  have hsumI : Integrable (fun w => ∑ n ∈ Finset.range N, B n w) μ :=
    integrable_finsetSum _ (fun n _ => hBI n)
  have hcount (w : Ω) :
      a * (((Finset.range N).filter (fun n => w ∈ E n)).card : ℝ) =
        ∑ n ∈ Finset.range N, (E n).indicator (fun _ => a) w := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w ∈ E n <;> simp [hw]
  have hcountI : Integrable (fun w =>
      a * (((Finset.range N).filter (fun n => w ∈ E n)).card : ℝ)) μ := by
    simp_rw [hcount]
    exact integrable_finsetSum _ (fun n _ => (integrable_const a).indicator (he n))
  have hs : ∫ w, (∑ n ∈ Finset.range N, B n w) ∂μ ≤ 1 := by
    rw [integral_finsetSum _ (fun n _ => hBI n)]
    simp_rw [hB]
    have H (N : ℕ) :
        (∑ n ∈ Finset.range N, ((∫ w, f (n + 1) w ∂μ) - ∫ w, f n w ∂μ)) =
          (∫ w, f N w ∂μ) - ∫ w, f 0 w ∂μ := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    rw [H]
    have h₀ : 0 ≤ ∫ w, f 0 w ∂μ := integral_nonneg_of_ae ((hfR 0).mono fun _ hw => hw.1)
    have hN : ∫ w, f N w ∂μ ≤ 1 := by
      simpa using integral_mono_ae (hfI N) (integrable_const (1 : ℝ))
        ((hfR N).mono fun _ hw => hw.2)
    linarith
  rw [← integral_const_mul]
  change (∫ w, a * (((Finset.range N).filter (fun n => w ∈ E n)).card : ℝ) ∂μ) ≤ 1
  refine (integral_mono_ae hcountI hsumI ?_).trans hs
  filter_upwards [ae_all_iff.mpr hlow] with w hw
  rw [hcount]
  exact Finset.sum_le_sum fun n _ => hw n

/-- The probability of more than `D` large downward increments from
bounded levels decays uniformly over all finite exploration times. -/
theorem measure_count_large_martingale_drops_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hx : ∀ n, 0 ≤ᵐ[μ] X n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (D : ℕ) :
    ENNReal.ofReal ((δ ^ 2 / (1 + M) ^ 3) * (D + 1)) *
      μ {w | ∃ N, D < ((Finset.range N).filter
        (fun n => X n w ≤ M ∧ δ ≤ X n w - X (n + 1) w)).card} ≤ 1 := by
  classical
  let a := δ ^ 2 / (1 + M) ^ 3
  have ha : 0 < a := by dsimp [a]; positivity
  let S (w : Ω) (n : ℕ) := X n w ≤ M ∧ δ ≤ X n w - X (n + 1) w
  let C (N : ℕ) (w : Ω) : ℝ := ((Finset.range N).filter (S w)).card
  let E (N : ℕ) := {w | (D + 1 : ℝ) ≤ C N w}
  have hC (N : ℕ) : Measurable (C N) := by
    have H (n : ℕ) : MeasurableSet {w | S w n} :=
      (measurableSet_le ((hX.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl) measurable_const).inter
        (measurableSet_le measurable_const
          (((hX.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl).sub
            ((hX.stronglyMeasurable (n + 1)).measurable.mono (ℱ.le _) le_rfl)))
    have heq : C N = fun w =>
        ∑ n ∈ Finset.range N, ({w | S w n} : Set Ω).indicator (fun _ => (1 : ℝ)) w := by
      funext w
      dsimp only [C]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hw : S w n <;> simp [S, Set.indicator, S] at hw ⊢
    rw [heq]
    exact Finset.measurable_sum _ fun n _ => measurable_const.indicator (H n)
  have hcI (N : ℕ) : Integrable (C N) μ :=
    (integrable_const (N : ℝ)).mono' (hC N).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [C]; positivity)]
      change ((((Finset.range N).filter (S w)).card : ℝ)) ≤ N
      exact_mod_cast (Finset.card_filter_le (Finset.range N) (S w)).trans_eq (Finset.card_range _))
  have hbound (N : ℕ) : ENNReal.ofReal (a * (D + 1)) * μ (E N) ≤ 1 := by
    have hF : Measurable (fun w : Ω => ENNReal.ofReal (a * C N w)) :=
      (measurable_const.mul (hC N)).ennreal_ofReal
    have H := mul_meas_ge_le_lintegral (μ := μ) hF (ENNReal.ofReal (a * (D + 1)))
    have hsub : E N ⊆ {w | ENNReal.ofReal (a * (D + 1)) ≤ ENNReal.ofReal (a * C N w)} :=
      fun w hw => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw ha.le)
    refine (mul_le_mul_right (measure_mono hsub) _).trans (H.trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hcI N).const_mul a)
      (ae_of_all _ fun w => mul_nonneg ha.le (by dsimp [C]; positivity)), integral_const_mul]
    exact (ENNReal.ofReal_le_ofReal (integral_count_large_martingale_drops_le hX hx hδ hM N)).trans_eq
      ENNReal.ofReal_one
  have hmE : Monotone E := by
    intro N P hNP w hw
    exact hw.trans (by
      change (((Finset.range N).filter (S w)).card : ℝ) ≤
        (((Finset.range P).filter (S w)).card : ℝ)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (S w) (Finset.range_mono hNP)))
  have heq : {w | ∃ N, D < ((Finset.range N).filter
        (fun n => X n w ≤ M ∧ δ ≤ X n w - X (n + 1) w)).card} = ⋃ N, E N := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    refine exists_congr fun N => ?_
    change D < ((Finset.range N).filter (S w)).card ↔
      (D + 1 : ℝ) ≤ (((Finset.range N).filter (S w)).card : ℝ)
    constructor
    · intro hd
      exact_mod_cast (Nat.succ_le_of_lt hd)
    · intro hd
      exact Nat.lt_of_succ_le (by exact_mod_cast hd)
  rw [heq, hmE.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hbound


end GrowthFragmentationMartingales.T68R
