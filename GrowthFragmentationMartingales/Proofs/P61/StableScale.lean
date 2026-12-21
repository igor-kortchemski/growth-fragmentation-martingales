/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.TailSum
public import BGW.StableTrees.Attraction.StableDomainTail
public import BGW.StableTrees.Attraction.LaplaceExpansion
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

open Asymptotics Filter MeasureTheory Set BGW.Analysis.RegularVariation
open BGW.StableTrees BGW.StableTrees.Attraction
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P61

/-- Extend the discrete tail ratio by taking the integer part of its argument. -/
noncomputable def offspringTailRatio (μ : PMF ℕ) (a : ℝ) (x : ℝ) : ℝ :=
  (μ.toMeasure (Ici ⌊x⌋₊)).toReal * (⌊x⌋₊ : ℝ) ^ a

private theorem offspringTailRatio_at_nat (μ : PMF ℕ) (a : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (μ.toMeasure (Ici j)).toReal = (j : ℝ) ^ (-a) * offspringTailRatio μ a j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [offspringTailRatio, Nat.floor_natCast, Real.rpow_neg hj'.le]
  have hpow : 0 < (j : ℝ) ^ a := Real.rpow_pos_of_pos hj' _
  field_simp

private theorem offspringTailRatio_measurable (μ : PMF ℕ) (a : ℝ) :
    Measurable (offspringTailRatio μ a) :=
  (measurable_of_countable (fun n : ℕ => (μ.toMeasure (Ici n)).toReal * (n : ℝ) ^ a)).comp
    Nat.measurable_floor

private theorem offspringTailRatio_nonneg (μ : PMF ℕ) (a x : ℝ) :
    0 ≤ offspringTailRatio μ a x := by unfold offspringTailRatio; positivity

theorem mobileOffspring_tailRatio_limit {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    Tendsto (offspringTailRatio (mobileOffspring q γ hq) (θ + 1 / 2)) atTop
      (𝓝 (2 * c / √Real.pi / (θ + 1 / 2))) := by
  let μ := mobileOffspring q γ hq
  let a := θ + 1 / 2
  let C := 2 * c / √Real.pi / a
  have hc := hq.2.1
  have ha : 0 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hpos : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-a) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have h := (isEquivalent_iff_tendsto_one hpos).mp (mobileOffspring_tail hq)
  have ht := h.const_mul C
  rw [mul_one] at ht
  change Tendsto (fun x : ℝ => (μ.toMeasure (Ici ⌊x⌋₊)).toReal * (⌊x⌋₊ : ℝ) ^ a) atTop (𝓝 C)
  apply (ht.comp tendsto_nat_floor_atTop).congr'
  filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_gt_atTop (0 : ℕ))] with x hx
  have hx' : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast hx
  change C * ((μ.toMeasure (Ici ⌊x⌋₊)).toReal / (C * (⌊x⌋₊ : ℝ) ^ (-a))) =
    (μ.toMeasure (Ici ⌊x⌋₊)).toReal * (⌊x⌋₊ : ℝ) ^ a
  rw [Real.rpow_neg hx'.le]
  have hpow := Real.rpow_pos_of_pos hx' a
  field_simp

/-- The offspring law of the mobiles is in the domain of attraction of the stable law. -/
theorem mobileOffspring_stableDomain {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ b, StableDomain (mobileOffspring q γ hq) (θ + 1 / 2) b := by
  let μ := mobileOffspring q γ hq
  let a := θ + 1 / 2
  let C := 2 * c / √Real.pi / a
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have hc := hq.2.1
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : SlowlyVarying (offspringTailRatio μ a) := by
    intro t ht
    have h : Tendsto (offspringTailRatio μ a) atTop (𝓝 C) := mobileOffspring_tailRatio_limit hq
    have hr := (h.comp (tendsto_id.const_mul_atTop ht)).div h hC.ne'
    rw [div_self hC.ne'] at hr
    exact hr.congr fun _ => rfl
  exact exists_stableDomain_of_tail (mobileOffspring_critical hq)
    (mobileOffspring_one_ne_one hq) ⟨ha₁, ha₂.le⟩ (offspringTailRatio_measurable μ a)
    (fun x _ => offspringTailRatio_nonneg μ a x) hL (fun _ => offspringTailRatio_at_nat μ a)

/-- The strict step tail has the same power-law coefficient as the inclusive offspring tail. -/
theorem mobileOffspring_stepTail {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    let a := θ + 1 / 2
    let ν := BGW.StableTrees.stepLaw (mobileOffspring q γ hq)
    (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) ~[atTop]
      fun x => (2 * c / √Real.pi / a) * x ^ (-a) := by
  intro a ν
  let μ := mobileOffspring q γ hq
  let C := 2 * c / √Real.pi / a
  have hc := hq.2.1
  have ha : 0 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : Tendsto (offspringTailRatio μ a) atTop (𝓝 C) := mobileOffspring_tailRatio_limit hq
  have hEqL := (isEquivalent_const_iff_tendsto hC.ne').mpr
    (hL.comp TailTransfer.tendsto_floorShift_atTop)
  have heFloor := isEquivalent_of_tendsto_one TailTransfer.tendsto_floorShift_div
  have hpow : (fun x : ℝ => TailTransfer.floorShift x ^ (-a)) ~[atTop]
      fun x => x ^ (-a) := by
    have hplus : TailTransfer.floorShift ~[atTop] fun x : ℝ => max 0 x :=
      heFloor.trans (EventuallyEq.isEquivalent (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using (max_eq_right hx).symm))
    exact (hplus.rpow (show 0 ≤ (fun x : ℝ => max 0 x) by intro x; exact le_max_left _ _)).trans
      (EventuallyEq.isEquivalent (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        change (max 0 x) ^ (-a) = x ^ (-a)
        rw [max_eq_right hx]))
  apply (EventuallyEq.isEquivalent ?_).trans (hEqL.mul hpow)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change (BGW.StableTrees.stepLaw μ).real {z : ℤ | x < (z : ℝ)} =
    offspringTailRatio μ a (TailTransfer.floorShift x) * TailTransfer.floorShift x ^ (-a)
  rw [TailTransfer.stepLaw_tail_eq_rpow (fun _ => offspringTailRatio_at_nat μ a) hx, mul_comm]

open LaplaceExpansion

/-- The exact multiplicative constant of the offspring walk's canonical stable norming. -/
theorem mobileOffspring_norming {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    let a := θ + 1 / 2
    (norming (BGW.StableTrees.stepLaw (mobileOffspring q γ hq)) a) ~[atTop]
      fun n : ℕ => (2 * c / √Real.pi * Real.Gamma (-a)) ^ (1 / a) * (n : ℝ) ^ (1 / a) := by
  intro a
  let μ := mobileOffspring q γ hq
  let ν := BGW.StableTrees.stepLaw μ
  let C := 2 * c / √Real.pi / a
  let G := -Real.Gamma (1 - a)
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have hc := hq.2.1
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : 0 < G := (negGamma_eq ha₁ ha₂).2.2
  have hCG : C * G = 2 * c / √Real.pi * Real.Gamma (-a) := by
    dsimp [C, G]
    rw [(negGamma_eq ha₁ ha₂).1]
    field_simp
  have hL : SlowlyVarying (offspringTailRatio μ a) := by
    intro t ht
    have h : Tendsto (offspringTailRatio μ a) atTop (𝓝 C) := mobileOffspring_tailRatio_limit hq
    have hr := (h.comp (tendsto_id.const_mul_atTop ht)).div h hC.ne'
    rw [div_self hC.ne'] at hr
    exact hr.congr fun _ => rfl
  have hT := TailTransfer.isRegVaryAtTop_stepLaw_tail (offspringTailRatio_measurable μ a)
    (fun x _ => offspringTailRatio_nonneg μ a x) hL (fun _ => offspringTailRatio_at_nat μ a)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepLaw μ
  have hb : Tendsto (tailNorming ν a) atTop atTop := tailNorming_tendsto_atTop ha₁ ha₂ hT
  have hlim := canonical_mul_tail_tendsto ha₁ ha₂ hT (lam := 1) one_pos
  simp only [Real.one_rpow, div_one] at hlim
  have he : (fun n : ℕ => (n : ℝ) * G *
      ν.real {z : ℤ | tailNorming ν a n < (z : ℝ)}) ~[atTop]
      fun n => (n : ℝ) * G * (C * tailNorming ν a n ^ (-a)) :=
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) * G)).mul
      ((mobileOffspring_stepTail hq).comp_tendsto hb)
  have hscale := he.tendsto_nhds hlim
  have hratio : (fun n : ℕ => C * G * (n : ℝ)) ~[atTop] fun n => tailNorming ν a n ^ a := by
    apply isEquivalent_of_tendsto_one
    apply hscale.congr'
    filter_upwards [hb.eventually_gt_atTop 0] with n hn
    change (n : ℝ) * G * (C * tailNorming ν a n ^ (-a)) =
      C * G * (n : ℝ) / tailNorming ν a n ^ a
    rw [Real.rpow_neg hn.le, div_eq_mul_inv]
    ring
  have hroot := hratio.symm.rpow (r := 1 / a)
    (show 0 ≤ (fun n : ℕ => C * G * (n : ℝ)) by intro n; positivity)
  have hz : norming ν a = tailNorming ν a :=
    norming_eq_tailNorming (stepLaw_lt_neg_one μ) ha₁ ha₂ hT
  change norming ν a ~[atTop] _
  rw [hz, ← hCG]
  refine (EventuallyEq.isEquivalent ?_).trans (hroot.trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards [hb.eventually_gt_atTop 0] with n hn
    change tailNorming ν a n = (tailNorming ν a n ^ a) ^ (1 / a)
    rw [← Real.rpow_mul hn.le, mul_one_div, div_self (by linarith : a ≠ 0), Real.rpow_one]
  · filter_upwards with n
    exact Real.mul_rpow (mul_nonneg hC.le hG.le) (Nat.cast_nonneg n)

end GrowthFragmentationMartingales.P61
