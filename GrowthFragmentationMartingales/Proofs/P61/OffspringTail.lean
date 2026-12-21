/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.Offspring
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic

@[expose] public section

open Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P61

private theorem cast_centralBinom (n : ℕ) :
    (Nat.choose (2 * n) n : ℝ) = ((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 := by
  apply (eq_div_iff (by positivity)).mpr
  rw [pow_two, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
  exact_mod_cast (show (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at h)

private theorem wallis_mul_hDown_sq (n : ℕ) :
    (2 * (n : ℝ) + 1) * Real.Wallis.W n * hDown n ^ 2 = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio, hDown, cast_centralBinom]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2n : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  rw [pow_mul, show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]

/-- The central binomial factor has its usual inverse-square-root equivalent. -/
theorem hDown_equivalent :
    (fun n : ℕ => hDown n) ~[atTop]
      fun n => (1 / √Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hπ := Real.pi_pos
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0))
    have ht : Tendsto (fun n : ℕ => (2 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 ((2 : ℝ)⁻¹)) := by
      simpa using (tendsto_const_nhds.add h :
        Tendsto (fun n : ℕ => 2 + (n : ℝ)⁻¹) atTop (𝓝 (2 + 0))).inv₀ (by norm_num)
    convert ht.congr' _ using 1
    · norm_num
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
      have hden' : 0 < 2 + (n : ℝ)⁻¹ := by positivity
      field_simp
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) * hDown n ^ 2) atTop (𝓝 (1 / Real.pi)) := by
    have ht := hn.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
    have hlim : (1 / 2 : ℝ) / (Real.pi / 2) = 1 / Real.pi := by ring
    rw [hlim] at ht
    apply ht.congr
    intro n
    change (n : ℝ) / (2 * (n : ℝ) + 1) / Real.Wallis.W n = _
    rw [div_div]
    apply (div_eq_iff (mul_ne_zero (by positivity) (Real.Wallis.W_pos n).ne')).mpr
    calc
      _ = (n : ℝ) * ((2 * (n : ℝ) + 1) * Real.Wallis.W n * hDown n ^ 2) := by
        rw [wallis_mul_hDown_sq, mul_one]
      _ = _ := by ac_rfl
  apply isEquivalent_of_tendsto_one
  have ht := ((Real.continuous_sqrt.tendsto _).comp hsq).const_mul (√Real.pi)
  have hc : √Real.pi * √(1 / Real.pi) = 1 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, mul_one_div, div_self (by positivity)]
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ hDown n := by unfold hDown; positivity
  change √Real.pi * √((n : ℝ) * hDown n ^ 2) =
    hDown n / (1 / √Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ)))
  rw [Real.sqrt_mul hn'.le, Real.sqrt_sq hd, Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow]
  field_simp

private theorem two_mul_choose_odd (k : ℕ) :
    2 * (2 * k + 1).choose (k + 1) = (2 * (k + 1)).choose (k + 1) := by
  have hs : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (show k ≤ 2 * k + 1 by omega)]
    congr 1
    omega
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, show (2 * k + 1 + 1).choose (k + 1) =
    (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) from Nat.choose_succ_succ _ _,
    hs, two_mul]

/-- At positive indices the tilted atom is the product of the central binomial factor
and the weight with its exponential decay removed. -/
theorem mobileMass_toReal_succ (q : ℕ → ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    (mobileMass q γ (k + 1)).toReal =
      2 * hDown (k + 1) * (q (k + 1) : ℝ) / γ ^ k := by
  have hc : 2 * (Nat.choose (2 * k + 1) (k + 1) : ℝ) =
      (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by exact_mod_cast two_mul_choose_odd k
  rw [mobileMass, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity),
    hDown, ← hc, div_pow, one_pow, mul_pow, pow_succ (4 : ℝ)]
  field_simp
  ring

/-- The offspring mass has a power-law point tail, with index `θ + 1/2`. -/
theorem mobileOffspring_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    (fun k : ℕ => (mobileOffspring q γ hq k).toReal) ~[atTop]
      fun k => (2 * c / √Real.pi) * (k : ℝ) ^ (-(θ + 1 / 2 + 1)) := by
  have hγ := hq.2.2.1
  have hqTail := hq.2.2.2.2.2.1
  have hprod := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ))).mul
    ((hDown_equivalent.mul hqTail).div (IsEquivalent.refl (u := fun k : ℕ => γ ^ (k - 1))))
  apply (Filter.EventuallyEq.isEquivalent ?_).trans (hprod.trans (Filter.EventuallyEq.isEquivalent ?_))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change (mobileMass q γ (j + 1)).toReal = 2 * (hDown (j + 1) * (q (j + 1) : ℝ) / γ ^ (j + 1 - 1))
    rw [mobileMass_toReal_succ q hγ, Nat.add_sub_cancel]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show -(θ + 1 / 2 + 1) = -(1 / 2 : ℝ) + (-θ - 1) by ring, Real.rpow_add hk']
    field_simp

theorem mobileOffspring_eventually_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) : ∀ᶠ k : ℕ in atTop, 0 < mobileOffspring q γ hq k := by
  have hc := hq.2.1
  have hpos := (mobileOffspring_equivalent hq).eventually_pos (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity)
  exact hpos.mono fun _ hk => pos_iff_ne_zero.mpr fun h => by simp [h] at hk

theorem mobileOffspring_one_ne_one {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) : mobileOffspring q γ hq 1 ≠ 1 := by
  intro h
  have h' := (PMF.apply_eq_one_iff _ _).mp h
  have hzero := (PMF.apply_pos_iff _ _).mp (mobileOffspring_zero_pos hq)
  simp [h'] at hzero

open BGW.StableTrees.LeafConditioning

/-- Two consecutive positive offspring atoms force span one in leaf time. -/
theorem mobileOffspring_leafSpan {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    arithFactor (mobileOffspring q γ hq) {0} = 1 := by
  let μ := mobileOffspring q γ hq
  let d := arithFactor μ {0}
  have hc := mobileOffspring_critical hq
  have hne := mobileOffspring_one_ne_one hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (mobileOffspring_eventually_pos hq)
  have hdvd (k : ℕ) (hk : N ≤ k) (hk0 : k ≠ 0) : (d : ℤ) ∣ (k : ℤ) - 1 :=
    GeneralA.Arithmetic.arithFactor_dvd hc hne ⟨k, (hN k hk).ne', Or.inr ⟨by simpa, rfl⟩⟩
  have h1 := dvd_sub (hdvd (N + 2) (by omega) (by omega)) (hdvd (N + 1) (by omega) (by omega))
  have hone : (d : ℤ) ∣ (1 : ℤ) := by
    convert h1 using 1
    push_cast
    ring
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity : 0 ≤ (d : ℤ)) hone

end GrowthFragmentationMartingales.P61
