/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.BranchBounds
public import GrowthFragmentationMartingales.Proofs.Shift.Integrability

public section

open MeasureTheory Set Filter Topology

namespace GrowthFragmentationMartingales.P52

/-- A power bound near zero and an exponential bound at infinity. -/
@[expose] def HalfLineBounds (f : ℝ → ℝ) (order decay : ℝ) : Prop :=
  ∃ C > (0 : ℝ), (∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ C * t ^ order) ∧
    ∀ t ∈ Ici (1 : ℝ), ‖f t‖ ≤ C * Real.exp (-decay * t)

namespace HalfLineBounds

theorem mono {f : ℝ → ℝ} {a b p q : ℝ} (hf : HalfLineBounds f a p) (hab : b ≤ a) (hpq : q ≤ p) :
    HalfLineBounds f b q := by
  obtain ⟨C, hC, h₀, htail⟩ := hf
  exact ⟨C, hC,
    fun t ht => (h₀ t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hab) hC.le),
    fun t ht => (htail t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hpq)
        (zero_le_one.trans ht))) hC.le)⟩

theorem const_mul {f : ℝ → ℝ} {a p : ℝ} (hf : HalfLineBounds f a p) (k : ℝ) :
    HalfLineBounds (fun t => k * f t) a p := by
  obtain ⟨C, hC, h₀, htail⟩ := hf
  refine ⟨(‖k‖ + 1) * C, by positivity, ?_, ?_⟩
  · intro t ht
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (by linarith [norm_nonneg k]) (h₀ t ht) (norm_nonneg _)
      (by positivity)
  · intro t ht
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (by linarith [norm_nonneg k]) (htail t ht) (norm_nonneg _)
      (by positivity)

theorem add {f g : ℝ → ℝ} {a p : ℝ} (hf : HalfLineBounds f a p) (hg : HalfLineBounds g a p) :
    HalfLineBounds (fun t => f t + g t) a p := by
  obtain ⟨C, hC, h₀, htail⟩ := hf
  obtain ⟨D, hD, k₀, ktail⟩ := hg
  refine ⟨C + D, add_pos hC hD, ?_, ?_⟩
  · intro t ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₀ t ht) (k₀ t ht))
  · intro t ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (htail t ht) (ktail t ht))

theorem mul {f g : ℝ → ℝ} {a b p q : ℝ} (hf : HalfLineBounds f a p) (hg : HalfLineBounds g b q) :
    HalfLineBounds (fun t => f t * g t) (a + b) (p + q) := by
  obtain ⟨C, hC, h₀, htail⟩ := hf
  obtain ⟨D, hD, k₀, ktail⟩ := hg
  refine ⟨C * D, mul_pos hC hD, ?_, ?_⟩
  · intro t ht
    rw [norm_mul, Real.rpow_add ht.1]
    calc
      _ ≤ (C * t ^ a) * (D * t ^ b) := mul_le_mul (h₀ t ht) (k₀ t ht)
        (norm_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg ht.1.le _))
      _ = _ := by ring
  · intro t ht
    rw [norm_mul, show -(p + q) * t = -p * t + -q * t by ring, Real.exp_add]
    calc
      _ ≤ (C * Real.exp (-p * t)) * (D * Real.exp (-q * t)) :=
        mul_le_mul (htail t ht) (ktail t ht) (norm_nonneg _) (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = _ := by ring

theorem integrableOn {f : ℝ → ℝ} {a p : ℝ} (hf : HalfLineBounds f a p) (hm : Measurable f)
    (ha : -1 < a) (hp : 0 < p) : IntegrableOn f (Ioi 0) := by
  obtain ⟨C, hC, h₀, htail⟩ := hf
  rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun t : ℝ => t ^ a) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)
    exact (hi.const_mul C).mono' hm.aestronglyMeasurable <|
      (ae_restrict_mem measurableSet_Ioo).mono h₀
  · have hi : IntegrableOn (fun t : ℝ => Real.exp (-p * t)) (Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 1)
    exact (hi.const_mul C).mono' hm.aestronglyMeasurable <|
      (ae_restrict_mem measurableSet_Ici).mono htail

theorem tendsto_zero {f : ℝ → ℝ} {a p : ℝ} (hf : HalfLineBounds f a p) (ha : 0 < a) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, h₀, _⟩ := hf
  apply squeeze_zero_norm' (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one) |>.mono h₀)
  have ht : Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ a)) :=
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).continuousWithinAt
  simpa only [Real.zero_rpow ha.ne', mul_zero] using ht.const_mul C

theorem tendsto_top {f : ℝ → ℝ} {a p : ℝ} (hf : HalfLineBounds f a p) (hp : 0 < p) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, _, htail⟩ := hf
  apply squeeze_zero_norm' (eventually_ge_atTop (1 : ℝ) |>.mono htail)
  have ht : Tendsto (fun t : ℝ => Real.exp (-p * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
  simpa only [mul_zero] using ht.const_mul C

end HalfLineBounds

theorem branchProfile_halfLineBounds {p a g d j α : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : 0 ≤ a + 1 - g - d) (hg : g ∈ Ioo (0 : ℝ) 1) (_hd : 0 ≤ d)
    (hj : 0 ≤ j) (hα₁ : 1 < α) (hα : g + d < α) :
    HalfLineBounds (branchProfile p a g d j) (1 - α - j) (p + j) := by
  obtain ⟨C, hC, h₀, htail⟩ := branchProfile_bounds hp ha hk hg hj hα₁ hα
  exact ⟨C, hC,
    fun t ht => (Real.norm_of_nonneg (branchProfile_nonneg ht.1)).trans_le (h₀ t ht),
    fun t ht => (Real.norm_of_nonneg (branchProfile_nonneg (zero_lt_one.trans_le ht))).trans_le (htail t ht)⟩

theorem branchFirst_halfLineBounds {p a g d δ α : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : 0 ≤ a + 1 - g - d) (hg : g ∈ Ioo (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα₁ : 1 < α) (hα : g + d < α) :
    HalfLineBounds (branchFirst p a g d δ) (-α) p := by
  have h₀ := branchProfile_halfLineBounds hp ha hk hg hd (j := 0) le_rfl hα₁ hα
  have h₁ := branchProfile_halfLineBounds hp ha hk hg hd (j := 1) zero_le_one hα₁ hα
  exact ((h₀.mono (by linarith) (by linarith)).const_mul (p - δ)).add
    ((h₁.mono (by linarith) (by linarith)).const_mul d)

theorem branchDensity_halfLineBounds {p a g d δ α : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : 0 ≤ a + 1 - g - d) (hg : g ∈ Ioo (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα₁ : 1 < α) (hα : g + d < α) :
    HalfLineBounds (branchDensity p a g d δ) (-α - 1) p := by
  have h₀ := branchProfile_halfLineBounds hp ha hk hg hd (j := 0) le_rfl hα₁ hα
  have h₁ := branchProfile_halfLineBounds hp ha hk hg hd (j := 1) zero_le_one hα₁ hα
  have h₂ := branchProfile_halfLineBounds hp ha hk hg hd (j := 2) (by norm_num) hα₁ hα
  exact (((h₀.mono (by linarith) (by linarith)).const_mul (p * (p - δ))).add
      ((h₁.mono (by linarith) (by linarith)).const_mul (d * (2 * p + 1 - δ)))).add
    ((h₂.mono (by linarith) (by linarith)).const_mul (d * (d + 1)))

end GrowthFragmentationMartingales.P52
