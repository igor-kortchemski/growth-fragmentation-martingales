/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section


open Filter Asymptotics Set Topology
open scoped Real

namespace GrowthFragmentationMartingales.N12

theorem Gamma_mul_prod_range {a : ℝ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) :
    Real.Gamma a * ∏ j ∈ Finset.range n, (a + j) = Real.Gamma (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hn : a + (n : ℝ) ≠ 0 := by
      intro h
      apply ha n
      linarith
    rw [mul_comm, ← Real.Gamma_add_one hn]
    congr 1
    push_cast
    ring

theorem gamma_ratio_formula {a b : ℝ} (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m)
    {n : ℕ} (hn : 0 < n) :
    Real.Gamma ((n + 1 : ℕ) + a) / Real.Gamma ((n + 1 : ℕ) + b) =
      (Real.Gamma a / Real.Gamma b) * (n : ℝ) ^ (a - b) *
        (Real.GammaSeq b n / Real.GammaSeq a n) := by
  have hprod_a : ∏ j ∈ Finset.range (n + 1), (a + j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    intro hzero
    apply ha j
    linarith
  have hprod_b : ∏ j ∈ Finset.range (n + 1), (b + j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    intro hzero
    apply hb j
    linarith
  have hGa : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  have hGb : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero hb
  have hSa : Real.GammaSeq a n ≠ 0 := by
    rw [Real.GammaSeq]
    exact div_ne_zero (mul_ne_zero ((Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _).ne')
      (by exact_mod_cast (Nat.factorial_ne_zero n))) hprod_a
  have hSb : Real.GammaSeq b n ≠ 0 := by
    rw [Real.GammaSeq]
    exact div_ne_zero (mul_ne_zero ((Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _).ne')
      (by exact_mod_cast (Nat.factorial_ne_zero n))) hprod_b
  rw [show ((n + 1 : ℕ) : ℝ) + a = a + (n + 1 : ℕ) by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + b = b + (n + 1 : ℕ) by push_cast; ring,
    ← Gamma_mul_prod_range ha (n + 1), ← Gamma_mul_prod_range hb (n + 1),
    Real.GammaSeq, Real.GammaSeq]
  field_simp [hGa, hGb, hSa, hSb, hprod_a, hprod_b]
  rw [Real.rpow_sub (by exact_mod_cast hn : (0 : ℝ) < n)]
  field_simp [(Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) a).ne']


theorem gamma_ratio_succ_div_formula {a b : ℝ} (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) {n : ℕ} (hn : 0 < n) :
    (Real.Gamma ((n + 1 : ℕ) + a) / Real.Gamma ((n + 1 : ℕ) + b)) /
        ((n : ℝ) ^ (a - b)) =
      (Real.Gamma a / Real.Gamma b) * (Real.GammaSeq b n / Real.GammaSeq a n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gamma_ratio_formula ha hb hn]
  field_simp [(Real.rpow_pos_of_pos hn' (a - b)).ne']

theorem gamma_ratio_succ_isEquivalent {a b : ℝ} (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) :
    (fun n : ℕ => Real.Gamma ((n + 1 : ℕ) + a) / Real.Gamma ((n + 1 : ℕ) + b)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (a - b) := by
  apply isEquivalent_of_tendsto_one
  have hGa : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  have hGb : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero hb
  have hS : Tendsto (fun n => Real.GammaSeq b n / Real.GammaSeq a n) atTop
      (𝓝 (Real.Gamma b / Real.Gamma a)) :=
    (Real.GammaSeq_tendsto_Gamma b).div (Real.GammaSeq_tendsto_Gamma a) hGa
  have hlim : Tendsto (fun n : ℕ =>
      (Real.Gamma a / Real.Gamma b) * (Real.GammaSeq b n / Real.GammaSeq a n)) atTop
      (𝓝 ((Real.Gamma a / Real.Gamma b) * (Real.Gamma b / Real.Gamma a))) :=
    tendsto_const_nhds.mul hS
  have hone : (Real.Gamma a / Real.Gamma b) * (Real.Gamma b / Real.Gamma a) = 1 := by
    field_simp [hGa, hGb]
  rw [hone] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (gamma_ratio_succ_div_formula ha hb hn).symm

private lemma natCast_add_isEquivalent (c : ℝ) :
    (fun n : ℕ => (n : ℝ) + c) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  convert (tendsto_natCast_div_add_atTop c).inv₀ one_ne_zero using 1
  · ext n
    simp [Pi.div_apply]
  · norm_num

theorem gamma_ratio_isEquivalent {a b : ℝ} (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) :
    (fun n : ℕ => Real.Gamma (n + a) / Real.Gamma (n + b)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (a - b) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - b) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _).ne'
  rw [isEquivalent_iff_tendsto_one hz, ← tendsto_add_atTop_iff_nat 1]
  change Tendsto ((fun n : ℕ => Real.Gamma ((n + 1 : ℕ) + a) /
    Real.Gamma ((n + 1 : ℕ) + b)) /
    (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (a - b)))) atTop (𝓝 1)
  rw [← isEquivalent_iff_tendsto_one (Eventually.of_forall fun n : ℕ =>
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) _).ne')]
  exact (gamma_ratio_succ_isEquivalent ha hb).trans (by
    convert ((natCast_add_isEquivalent 1).rpow (fun n => Nat.cast_nonneg n)
      (r := a - b)).symm using 1
    ext n
    norm_num)

end GrowthFragmentationMartingales.N12
