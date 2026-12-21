/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Weights.ExplicitBasics
public import GrowthFragmentationMartingales.Proofs.Weights.GammaRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section

open Filter Set
open scoped ENNReal Real Topology

namespace GrowthFragmentationMartingales.N18

/-- Legendre duplication cancels the factorial of the odd upper binomial index. -/
private theorem choose_div_gamma (k : ℕ) :
    (Nat.choose (2 * k + 1) (k + 1) : ℝ) / (4 : ℝ) ^ k /
        Real.Gamma ((k : ℝ) + 3 / 2) =
      2 / (√Real.pi * Real.Gamma ((k : ℝ) + 2)) := by
  have hchoose : (Nat.choose (2 * k + 1) (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) *
      (Nat.factorial k : ℝ) = (Nat.factorial (2 * k + 1) : ℝ) := by
    exact_mod_cast (show (2 * k + 1).choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial k =
      Nat.factorial (2 * k + 1) by
      simpa only [show 2 * k + 1 - (k + 1) = k by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * k + 1) (k := k + 1) (by omega))
  have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1)
  rw [show (k : ℝ) + 1 + 1 / 2 = k + 3 / 2 by ring,
    show 2 * ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show 1 - (((2 * k + 1 : ℕ) : ℝ) + 1) = -((2 * k + 1 : ℕ) : ℝ) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    pow_succ, pow_mul, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, ← hchoose] at hdup
  have hfour : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hg : Real.Gamma ((k : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg₂ : Real.Gamma ((k : ℝ) + 2) = (Nat.factorial (k + 1) : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  rw [hg₂]
  field_simp [hfour, hg, Real.pi_pos]
  field_simp [hfour] at hdup
  linear_combination -hdup

private theorem gamma_ratio_hasSum {a b : ℝ} (ha : 0 < a) (hab : a + 1 < b) :
    HasSum (fun n : ℕ => Real.Gamma (n + a) / Real.Gamma (n + b))
      (Real.Gamma a / Real.Gamma (b - 1) / (b - 1 - a)) := by
  let F (n : ℕ) := Real.Gamma (n + a) / Real.Gamma (n + (b - 1))
  have hb : 0 < b - 1 := by linarith
  have hd : 0 < b - 1 - a := by linarith
  have hf : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - (b - 1))) atTop (𝓝 0) := by
      simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop
    exact (N12.gamma_ratio_isEquivalent (fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith)
      (fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith)).symm.tendsto_nhds hpow
  have hstep (n : ℕ) :
      Real.Gamma (n + a) / Real.Gamma (n + b) = (F n - F (n + 1)) / (b - 1 - a) := by
    have hx : 0 < (n : ℝ) + a := by positivity
    have hy : 0 < (n : ℝ) + (b - 1) := by positivity
    have hb' : (n : ℝ) + b = ((n : ℝ) + (b - 1)) + 1 := by ring
    simp only [F, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + a = ((n : ℝ) + a) + 1 by ring,
      show (n : ℝ) + 1 + (b - 1) = n + b by ring,
      Real.Gamma_add_one hx.ne', hb', Real.Gamma_add_one hy.ne']
    field_simp [hd.ne', hy.ne', (Real.Gamma_pos_of_pos hy).ne']
    ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => div_nonneg
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + a)).le
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      0 < (n : ℝ) + b)).le) _).mpr
  simp_rw [hstep, ← Finset.sum_div, Finset.sum_range_sub']
  simpa [F] using (tendsto_const_nhds.sub hf).div_const (b - 1 - a)

private theorem normalized_term {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) (n : ℕ) :
    (Nat.choose (2 * (n + 1) + 1) ((n + 1) + 1) : ℝ) *
        (explicitWeight θ ((n + 1) + 1) : ℝ) *
        (1 / (4 * explicitGamma θ)) ^ (n + 1) =
      ((1 - (3 / 2 - θ)) / Real.Gamma (3 / 2 - θ)) *
        (Real.Gamma ((n : ℝ) + (3 / 2 - θ)) / Real.Gamma ((n : ℝ) + 3)) := by
  have ha : 0 < 3 / 2 - θ := sub_pos.mpr hθ.2
  have hneg : 1 / 2 - θ < 0 := sub_neg.mpr hθ.1
  have hγ := N12.explicitGamma_pos hθ
  have hC := N12.explicitC_pos hθ
  have hΓ := Real.Gamma_add_one hneg.ne
  rw [show 1 / 2 - θ + 1 = 3 / 2 - θ by ring] at hΓ
  have hΓ₀ : Real.Gamma (1 / 2 - θ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hΓ
    exact (Real.Gamma_pos_of_pos ha).ne' hΓ
  have hnum : (((n + 1) + 1 : ℕ) : ℝ) - θ - 1 / 2 = (n : ℝ) + (3 / 2 - θ) := by
    push_cast
    ring
  have hden : 1 / 2 + (((n + 1) + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) + 3 / 2) := by
    push_cast
    ring
  rw [explicitWeight, ite_eq_left (by omega), Real.coe_toNNReal, hnum, hden,
    Nat.add_sub_cancel]
  calc
    _ = ((Nat.choose (2 * (n + 1) + 1) ((n + 1) + 1) : ℝ) / (4 : ℝ) ^ (n + 1) /
        Real.Gamma (((n + 1 : ℕ) : ℝ) + 3 / 2)) *
        (explicitC θ * Real.Gamma ((n : ℝ) + (3 / 2 - θ))) := by
      have hp : explicitGamma θ ^ (n + 1) ≠ 0 := pow_ne_zero _ hγ.ne'
      rw [div_pow, one_pow, mul_pow]
      field_simp [hp]
    _ = _ := by
      rw [choose_div_gamma, show (((n + 1 : ℕ) : ℝ) + 2) = n + 3 by push_cast; ring]
      have hs := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hconst : 2 * explicitC θ / √Real.pi =
          (1 - (3 / 2 - θ)) / Real.Gamma (3 / 2 - θ) := by
        apply (eq_div_iff (Real.Gamma_pos_of_pos ha).ne').mpr
        have hc : 2 * explicitC θ / √Real.pi = -1 / Real.Gamma (1 / 2 - θ) := by
          unfold explicitC
          field_simp [hs, hΓ₀]
        rw [hc, hΓ]
        calc
          _ = -(1 / 2 - θ) * (Real.Gamma (1 / 2 - θ) / Real.Gamma (1 / 2 - θ)) := by ring
          _ = _ := by rw [div_self hΓ₀, mul_one]; ring
      rw [← hconst]
      field_simp [hs, (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 3)).ne']
  · rw [hnum, hden]
    exact div_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hγ.le _))
      (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + (3 / 2 - θ))).le)
      (Real.Gamma_pos_of_pos (by positivity)).le

/-- The generating-function and derivative sums for `eq:explicite` at its critical radius. -/
theorem criticalSeries {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    (∑' k : ℕ, (Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) *
      (explicitWeight θ (k + 1) : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * explicitGamma θ)) ^ k) =
        ENNReal.ofReal (1 - 4 * explicitGamma θ) ∧
    (∑' k : ℕ, (Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) *
      (explicitWeight θ (k + 1) : ℝ≥0∞) * (k : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * explicitGamma θ)) ^ (k + 1)) = 1 := by
  let a : ℝ := 3 / 2 - θ
  let A : ℝ := (1 - a) / Real.Gamma a
  let R (b : ℝ) (n : ℕ) := Real.Gamma (n + a) / Real.Gamma (n + b)
  have ha : 0 < a := sub_pos.mpr hθ.2
  have ha' : a < 1 := by dsimp [a]; linarith [hθ.1]
  have hg := Real.Gamma_pos_of_pos ha
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr ha'.le) hg.le
  have hγ := N12.explicitGamma_pos hθ
  have hZ : 1 / (4 * explicitGamma θ) = 2 - a := by
    have hd : 0 < 4 * θ + 2 := by linarith [hθ.1]
    unfold explicitGamma a
    field_simp [hd.ne']
    ring
  have hγ' : 4 * explicitGamma θ = 1 / (2 - a) := by
    rw [← hZ, one_div_div, div_one]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (↑(1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hs2 : HasSum (R 2) (Real.Gamma a / (1 - a)) := by
    simpa only [R, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, div_one] using
      gamma_ratio_hasSum ha (show a + 1 < 2 by linarith)
  have hs3 : HasSum (R 3) (Real.Gamma a / (2 - a)) := by
    simpa only [R, show (3 : ℝ) - 1 = 2 by norm_num, hG2, div_one] using
      gamma_ratio_hasSum ha (show a + 1 < 3 by linarith)
  have hstep (n : ℕ) : R 2 n - R 3 n = R 3 n * ((n : ℝ) + 1) := by
    have hp : 0 < (n : ℝ) + 2 := by positivity
    dsimp [R]
    rw [show (n : ℝ) + 3 = ((n : ℝ) + 2) + 1 by ring, Real.Gamma_add_one hp.ne']
    field_simp [hp.ne', (Real.Gamma_pos_of_pos hp).ne']
    ring
  have hsum : HasSum (fun n => A * R 3 n) (1 - 4 * explicitGamma θ) := by
    convert hs3.mul_left A using 1
    rw [hγ']
    dsimp [A]
    have hd : 2 - a ≠ 0 := by linarith
    field_simp [hd, hg.ne']
    ring
  have hderiv : HasSum (fun n => A * R 3 n * ((n : ℝ) + 1) * (2 - a)) 1 := by
    convert ((hs2.sub hs3).mul_left A).mul_right (2 - a) using 1
    · ext n
      simp only [hstep]
      ring
    · dsimp [A]
      have hd : 2 - a ≠ 0 := by linarith
      have hd' : 1 - a ≠ 0 := by linarith
      field_simp [hd, hd', hg.ne']
      ring
  have hR (n : ℕ) : 0 ≤ R 3 n := div_nonneg
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + a)).le
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 3)).le
  have hw : explicitWeight θ 1 = 0 := by norm_num [explicitWeight]
  have hZ₀ : 0 ≤ 1 / (4 * explicitGamma θ) := by positivity
  have hZ₁ : 0 ≤ 2 - a := hZ ▸ hZ₀
  constructor
  · rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [hw, ENNReal.coe_zero, mul_zero, zero_mul, zero_add]
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal (A * R 3 n) := by
        apply tsum_congr
        intro n
        rw [← normalized_term hθ n, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul
          (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow hZ₀]
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hA (hR n)) hsum.summable,
          hsum.tsum_eq]
  · rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [hw, ENNReal.coe_zero, mul_zero, zero_mul, zero_add]
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal (A * R 3 n * ((n : ℝ) + 1) * (2 - a)) := by
        apply tsum_congr
        intro n
        rw [← normalized_term hθ n, ← hZ, pow_succ]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hZ₀,
          ← Nat.cast_add_one, ENNReal.ofReal_natCast]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (mul_nonneg (mul_nonneg hA (hR n)) (by positivity)) hZ₁)
          hderiv.summable, hderiv.tsum_eq, ENNReal.ofReal_one]

end GrowthFragmentationMartingales.N18
