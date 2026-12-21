/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Enumeration
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.LinearCombination

public section

open Set PlanarMapsGrowthFragmentations PowerSeries Finset Filter Topology
open BGW.RandomMaps

namespace GrowthFragmentationMartingales.C67

/-! Local verification of the perimeter-at-least-two series used in the
endpoint case of Corollary 6.7 (cor:area). The public enumeration theorem
identifies its coefficients with triangulation counts. -/

noncomputable section

private def innerVertexFixedPointStep (u : ℤ⟦X⟧) : ℤ⟦X⟧ := X * (1 + 4 * u)^3 - 2 * u^2

private def innerVertexFixedPointIter : ℕ → ℤ⟦X⟧
  | 0 => 0
  | n + 1 => innerVertexFixedPointStep (innerVertexFixedPointIter n)

private theorem simpleBoundary_step_sub (u w : ℤ⟦X⟧) :
    innerVertexFixedPointStep u - innerVertexFixedPointStep w = (u - w) * (X * (4 * ((1 + 4 * u)^2 +
      (1 + 4 * u) * (1 + 4 * w) + (1 + 4 * w)^2)) - 2 * (u + w)) := by
  unfold innerVertexFixedPointStep
  ring

private theorem simpleBoundary_X_dvd_step {u : ℤ⟦X⟧} (hu : X ∣ u) : X ∣ innerVertexFixedPointStep u := by
  unfold innerVertexFixedPointStep
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow hu two_ne_zero) _)

private theorem simpleBoundary_X_dvd_iter (n : ℕ) : X ∣ innerVertexFixedPointIter n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih => exact simpleBoundary_X_dvd_step ih

private theorem simpleBoundary_step_contract {u w : ℤ⟦X⟧} {n : ℕ} (hu : X ∣ u) (hw : X ∣ w)
    (h : X^n ∣ u - w) : X^(n + 1) ∣ innerVertexFixedPointStep u - innerVertexFixedPointStep w := by
  rw [simpleBoundary_step_sub, pow_succ]
  exact mul_dvd_mul h (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_add hu hw) _))

private theorem simpleBoundary_iter_succ_sub (n : ℕ) : X^n ∣ innerVertexFixedPointIter (n + 1) - innerVertexFixedPointIter n := by
  induction n with
  | zero => simp
  | succ n ih => exact simpleBoundary_step_contract (simpleBoundary_X_dvd_iter _) (simpleBoundary_X_dvd_iter _) ih

private theorem simpleBoundary_iter_sub_of_le {n m : ℕ} (h : n ≤ m) :
    X^n ∣ innerVertexFixedPointIter m - innerVertexFixedPointIter n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h1 : X^n ∣ innerVertexFixedPointIter (m + 1) - innerVertexFixedPointIter m :=
      (pow_dvd_pow X hnm).trans (simpleBoundary_iter_succ_sub m)
    have h2 := dvd_add h1 ih
    rwa [sub_add_sub_cancel] at h2

private def innerVertexFixedPoint : ℤ⟦X⟧ := mk fun k => coeff k (innerVertexFixedPointIter (k + 1))

private theorem simpleBoundary_innerVertexFixedPoint_sub_iter (n : ℕ) : X^n ∣ innerVertexFixedPoint - innerVertexFixedPointIter n := by
  rw [X_pow_dvd_iff]
  intro i hi
  have h := (X_pow_dvd_iff.mp (simpleBoundary_iter_sub_of_le (show i + 1 ≤ n by omega))) i (by omega)
  rw [map_sub] at h ⊢
  rw [innerVertexFixedPoint, coeff_mk]
  linarith

private theorem simpleBoundary_X_dvd_innerVertexFixedPoint : X ∣ innerVertexFixedPoint := by
  have h := dvd_add (pow_one (X : ℤ⟦X⟧) ▸ simpleBoundary_innerVertexFixedPoint_sub_iter 1) (simpleBoundary_X_dvd_iter 1)
  rwa [sub_add_cancel] at h

private theorem simpleBoundary_step_innerVertexFixedPoint : innerVertexFixedPointStep innerVertexFixedPoint = innerVertexFixedPoint := by
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  have h1 : X^(n + 1) ∣ innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPointStep (innerVertexFixedPointIter n) :=
    simpleBoundary_step_contract simpleBoundary_X_dvd_innerVertexFixedPoint (simpleBoundary_X_dvd_iter n) (simpleBoundary_innerVertexFixedPoint_sub_iter n)
  have h3 := dvd_sub h1 (simpleBoundary_innerVertexFixedPoint_sub_iter (n + 1))
  have h4 : innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPointStep (innerVertexFixedPointIter n) - (innerVertexFixedPoint - innerVertexFixedPointIter (n + 1)) =
      innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPoint := by
    rw [show innerVertexFixedPointIter (n + 1) = innerVertexFixedPointStep (innerVertexFixedPointIter n) from rfl]
    ring
  rw [h4] at h3
  exact X_pow_dvd_iff.mp h3 n (Nat.lt_succ_self n)

private def innerVertexSeries : ℤ⟦X⟧ := 1 + 4 * innerVertexFixedPoint

private theorem simpleBoundary_innerVertexFixedPoint_eq : innerVertexFixedPoint = X * (1 + 4 * innerVertexFixedPoint)^3 - 2 * innerVertexFixedPoint^2 := by
  have h := simpleBoundary_step_innerVertexFixedPoint
  unfold innerVertexFixedPointStep at h
  exact h.symm

private theorem simpleBoundary_innerVertexSeries_sq : innerVertexSeries^2 = 1 + 8 * X * innerVertexSeries^3 := by
  have h := simpleBoundary_innerVertexFixedPoint_eq
  simp only [innerVertexSeries]
  linear_combination 8 * h

private theorem simpleBoundary_constantCoeff_innerVertexFixedPoint : constantCoeff innerVertexFixedPoint = 0 := by
  obtain ⟨c, hc⟩ := simpleBoundary_X_dvd_innerVertexFixedPoint
  rw [hc, map_mul, constantCoeff_X, zero_mul]

private theorem simpleBoundary_constantCoeff_innerVertexSeries : constantCoeff innerVertexSeries = 1 := by
  simp [innerVertexSeries, simpleBoundary_constantCoeff_innerVertexFixedPoint]

private theorem simpleBoundary_coeff_zero_innerVertexSeries_pow (m : ℕ) : coeff 0 (innerVertexSeries^m) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, simpleBoundary_constantCoeff_innerVertexSeries, one_pow]

private theorem simpleBoundary_innerVertexSeries_ne_zero : innerVertexSeries ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff h
  rw [simpleBoundary_constantCoeff_innerVertexSeries, map_zero] at h1
  exact one_ne_zero h1

private theorem simpleBoundary_two_ne_zero : (2 : ℤ⟦X⟧) ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at h1
  exact two_ne_zero h1

private theorem simpleBoundary_deriv_innerVertexSeries :
    d⁄dX innerVertexSeries * (1 - 4 * X * innerVertexSeries^3) = 4 * innerVertexSeries^4 := by
  have h8 : d⁄dX (8 : ℤ⟦X⟧) = 0 := by rw [← map_ofNat PowerSeries.C 8, derivative_C]
  have h := congrArg (d⁄dX) simpleBoundary_innerVertexSeries_sq
  simp only [derivative_pow, map_add, Derivation.leibniz, derivative_X,
    derivative_one, smul_eq_mul, h8] at h
  push_cast at h
  have h2 : innerVertexSeries * (2 * (d⁄dX innerVertexSeries * (1 - 12 * X * innerVertexSeries) - 4 * innerVertexSeries^2)) = 0 := by
    linear_combination h
  have h4 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left simpleBoundary_innerVertexSeries_ne_zero)).resolve_left
    simpleBoundary_two_ne_zero
  linear_combination innerVertexSeries^2 * h4 - d⁄dX innerVertexSeries * simpleBoundary_innerVertexSeries_sq

private theorem simpleBoundary_deriv_innerVertexSeries_pow (m : ℕ) :
    C ((m : ℤ) + 3) * d⁄dX (innerVertexSeries^m) =
      C (4 * (m : ℤ)) * (X * d⁄dX (innerVertexSeries^(m + 3)) + C ((m : ℤ) + 3) * innerVertexSeries^(m + 3)) := by
  rw [derivative_pow, derivative_pow]
  simp only [map_add, map_mul, map_natCast, map_ofNat]
  rcases m with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 3 - 1 = n + 3 by omega]
    push_cast
    linear_combination ((n : ℤ⟦X⟧) + 4) * ((n : ℤ⟦X⟧) + 1) * innerVertexSeries^n * simpleBoundary_deriv_innerVertexSeries

private def innerVertexSeriesPowCoeff (m k : ℕ) : ℤ := coeff k (innerVertexSeries^m)

private theorem innerVertexSeriesPowCoeff_zero (m : ℕ) : innerVertexSeriesPowCoeff m 0 = 1 := simpleBoundary_coeff_zero_innerVertexSeries_pow m

private theorem innerVertexSeriesPowCoeff_succ (m k : ℕ) :
    ((m : ℤ) + 3) * ((k : ℤ) + 1) * innerVertexSeriesPowCoeff m (k + 1) =
      4 * (m : ℤ) * ((m : ℤ) + k + 3) * innerVertexSeriesPowCoeff (m + 3) k := by
  have h := congrArg (coeff k) (simpleBoundary_deriv_innerVertexSeries_pow m)
  rw [coeff_C_mul, coeff_C_mul, map_add, coeff_C_mul, coeff_derivative] at h
  have hX : coeff k (X * d⁄dX (innerVertexSeries^(m + 3))) = (k : ℤ) * coeff k (innerVertexSeries^(m + 3)) := by
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring
  rw [hX] at h
  unfold innerVertexSeriesPowCoeff
  linear_combination h

private theorem innerVertexSeriesPowCoeff_closed (k : ℕ) : ∀ m : ℕ,
    innerVertexSeriesPowCoeff (m + 1) k * (k.factorial : ℤ) * ((m + 1 + k).doubleFactorial : ℤ) =
      ((m : ℤ) + 1) * 4^k * ((m + 3 * k - 1).doubleFactorial : ℤ) := by
  induction k with
  | zero =>
    intro m
    rw [innerVertexSeriesPowCoeff_zero]
    rcases m with _ | m
    · simp
    · rw [show m + 1 + 1 + 0 = m + 2 by omega, show m + 1 + 3 * 0 - 1 = m by omega,
        Nat.doubleFactorial_add_two, Nat.factorial_zero]
      push_cast
      ring
  | succ k ih =>
    intro m
    have hrec := innerVertexSeriesPowCoeff_succ (m + 1) k
    have hih := ih (m + 3)
    rw [show m + 3 + 1 = m + 1 + 3 by omega, show m + 3 + 1 + k = (m + k + 2) + 2 by omega,
      show m + 3 + 3 * k - 1 = m + 3 * (k + 1) - 1 by omega,
      Nat.doubleFactorial_add_two] at hih
    rw [show m + 1 + (k + 1) = m + k + 2 by omega, Nat.factorial_succ]
    have hpos : ((m : ℤ) + 4) * ((m : ℤ) + k + 4) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    push_cast at hrec hih ⊢
    linear_combination ((k.factorial : ℤ) * ((m + k + 2).doubleFactorial : ℤ) *
      ((m : ℤ) + k + 4)) * hrec + 4 * ((m : ℤ) + 1) * ((m : ℤ) + k + 4) * hih

private theorem innerVertexSeriesPowCoeff_pos (m k : ℕ) : 0 < innerVertexSeriesPowCoeff (m + 1) k := by
  have h := innerVertexSeriesPowCoeff_closed k m
  have hr : 0 < ((m : ℤ) + 1) * 4^k * ((m + 3 * k - 1).doubleFactorial : ℤ) := by
    have := Nat.doubleFactorial_pos (m + 3 * k - 1)
    positivity
  rw [← h] at hr
  have hf : (0 : ℤ) < (k.factorial : ℤ) * ((m + 1 + k).doubleFactorial : ℤ) := by
    have := Nat.factorial_pos k
    have := Nat.doubleFactorial_pos (m + 1 + k)
    positivity
  rw [mul_assoc] at hr
  exact pos_of_mul_pos_left hr hf.le

private def boundarySeries (q : ℕ) : ℤ⟦X⟧ :=
  (catalan q : ℤ⟦X⟧) * innerVertexSeries ^ (2 * q + 1) -
    (catalan (q + 1) : ℤ⟦X⟧) * X * innerVertexSeries ^ (2 * q + 4)

private theorem boundarySeries_add_two (q : ℕ) : boundarySeries q =
    (catalan q : ℤ⟦X⟧) * innerVertexSeries^(2 * q + 1) -
      (catalan (q + 1) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * q + 4) := rfl

private def simpleBoundaryCoefficient (j p : ℕ) : ℤ := coeff j (boundarySeries (p - 2))

private theorem simpleBoundary_catalan_succ_mul (q : ℕ) :
    (catalan (q + 1) : ℤ) * ((q : ℤ) + 2) = 2 * (2 * (q : ℤ) + 1) * catalan q := by
  have e1 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom (q + 1))
  have e2 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom q)
  have e3 := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ q)
  push_cast at e1 e2 e3
  have h4 : ((q : ℤ) + 1) * ((catalan (q + 1) : ℤ) * ((q : ℤ) + 2) -
      2 * (2 * (q : ℤ) + 1) * catalan q) = 0 := by
    linear_combination ((q : ℤ) + 1) * e1 + e3 - 2 * (2 * (q : ℤ) + 1) * e2
  have h5 := (mul_eq_zero.mp h4).resolve_left (by positivity)
  linear_combination h5

private theorem simpleBoundary_choose_mul (q : ℕ) :
    ((q + 2 : ℕ) : ℤ) * ((2 * (q + 2)).choose (q + 2) : ℤ) =
      4 * (2 * (q : ℤ) + 1) * (2 * (q : ℤ) + 3) * catalan q := by
  have e1 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom (q + 1))
  have e4 := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ (q + 1))
  rw [Nat.centralBinom_eq_two_mul_choose (q + 1 + 1)] at e4
  have hc1 := simpleBoundary_catalan_succ_mul q
  push_cast at e1 e4 ⊢
  linear_combination e4 - 2 * (2 * (q : ℤ) + 3) * e1 + 2 * (2 * (q : ℤ) + 3) * hc1

private theorem simpleBoundaryCoefficient_succ_add_two (i q : ℕ) :
    simpleBoundaryCoefficient (i + 1) (q + 2) * ((i + 1).factorial : ℤ) * ((2 * q + i + 4).doubleFactorial : ℤ) =
      4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * ((q + 2 : ℕ) : ℤ) *
        ((2 * (q + 2)).choose (q + 2) : ℤ) := by
  have hQ : simpleBoundaryCoefficient (i + 1) (q + 2) = (catalan q : ℤ) * innerVertexSeriesPowCoeff (2 * q + 1) (i + 1) -
      (catalan (q + 1) : ℤ) * innerVertexSeriesPowCoeff (2 * q + 4) i := by
    simp only [simpleBoundaryCoefficient, show q + 2 - 2 = q by omega, boundarySeries_add_two, map_sub, mul_assoc, coeff_natCast_mul,
      coeff_succ_X_mul, innerVertexSeriesPowCoeff]
  have h1 := innerVertexSeriesPowCoeff_closed (i + 1) (2 * q)
  rw [show 2 * q + 1 + (i + 1) = 2 * q + i + 2 by omega,
    show 2 * q + 3 * (i + 1) - 1 = 2 * q + 3 * i + 2 by omega, Nat.factorial_succ] at h1
  have h2 := innerVertexSeriesPowCoeff_closed i (2 * q + 3)
  rw [show 2 * q + 3 + 1 = 2 * q + 4 by omega,
    show 2 * q + 4 + i = (2 * q + i + 2) + 2 by omega, Nat.doubleFactorial_add_two,
    show 2 * q + 3 + 3 * i - 1 = 2 * q + 3 * i + 2 by omega] at h2
  have hc1 := simpleBoundary_catalan_succ_mul q
  have hc2 := simpleBoundary_choose_mul q
  rw [hQ, show 2 * q + i + 4 = (2 * q + i + 2) + 2 by omega, Nat.doubleFactorial_add_two,
    Nat.factorial_succ]
  push_cast at h1 h2 hc2 ⊢
  linear_combination (catalan q : ℤ) * (2 * (q : ℤ) + i + 4) * h1 -
    (catalan (q + 1) : ℤ) * ((i : ℤ) + 1) * h2 -
    2 * 4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * ((i : ℤ) + 1) * hc1 -
    4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * hc2

private theorem simpleBoundary_natCast_div_eq {c : ℤ} {n d : ℕ} (hd : 0 < d) (h : c * d = n) :
    ((n / d : ℕ) : ℤ) = c := by
  have hc : 0 ≤ c := by
    by_contra hneg
    rw [not_le] at hneg
    have h1 : c * (d : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
    have h2 : (0 : ℤ) ≤ n := by positivity
    linarith
  obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
  have h' : c' * d = n := by exact_mod_cast h
  rw [← h', Nat.mul_div_cancel _ hd]

private theorem simpleBoundary_summable_of_fourth_ratio {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, f (n + 1)^4 * ((n : ℝ) + 2)^5 ≤ f n^4 * ((n : ℝ) + 1)^5) : Summable f := by
  have hbound : ∀ n : ℕ, f n^4 * ((n : ℝ) + 1)^5 ≤ f 0^4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc f (n + 1)^4 * (((n + 1 : ℕ) : ℝ) + 1)^5 = f (n + 1)^4 * ((n : ℝ) + 2)^5 := by
            push_cast; ring
        _ ≤ f n^4 * ((n : ℝ) + 1)^5 := h n
        _ ≤ f 0^4 := ih
  have hle : ∀ n : ℕ, f n ≤ (f 0^4)^((4 : ℝ)⁻¹) * (((n : ℝ) + 1)^((5 : ℝ) / 4))⁻¹ := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : f n^4 ≤ f 0^4 / ((n : ℝ) + 1)^5 := by
      rw [le_div_iff₀ (by positivity)]
      exact hbound n
    have h2 : f n = (f n^4)^((4 : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf n)]
      norm_num
    rw [h2]
    calc (f n^4)^((4 : ℝ)⁻¹) ≤ (f 0^4 / ((n : ℝ) + 1)^5)^((4 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (f 0^4)^((4 : ℝ)⁻¹) * (((n : ℝ) + 1)^((5 : ℝ) / 4))⁻¹ := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
          ← Real.rpow_natCast ((n : ℝ) + 1) 5, ← Real.rpow_mul hn.le]
        norm_num
  refine Summable.of_nonneg_of_le hf hle (Summable.mul_left _ ?_)
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 4 by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using hs

private theorem simpleBoundary_doubleFactorial_three_mul_add_five (k : ℕ) :
    (3 * k + 5).doubleFactorial =
      (3 * k + 5) * (3 * k + 3) * (3 * k + 1) * (3 * k - 1).doubleFactorial := by
  rcases k with _ | k
  · decide
  · rw [show 3 * (k + 1) + 5 = (3 * k + 2) + 2 + 2 + 2 by omega,
      show 3 * (k + 1) + 3 = (3 * k + 2) + 2 + 2 by omega,
      show 3 * (k + 1) + 1 = (3 * k + 2) + 2 by omega,
      show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
    ring

private theorem innerVertexSeriesPowCoeff_one_add_two (k : ℕ) :
    ((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3) * innerVertexSeriesPowCoeff 1 (k + 2) =
      16 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 3) * (3 * (k : ℤ) + 5) * innerVertexSeriesPowCoeff 1 k := by
  have h0 := innerVertexSeriesPowCoeff_closed k 0
  have h2 := innerVertexSeriesPowCoeff_closed (k + 2) 0
  simp only [Nat.cast_zero, zero_add] at h0 h2
  rw [show 1 + (k + 2) = (k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
    show 3 * (k + 2) - 1 = 3 * k + 5 by omega, simpleBoundary_doubleFactorial_three_mul_add_five,
    Nat.factorial_succ, Nat.factorial_succ] at h2
  rw [show 1 + k = k + 1 by omega] at h0
  have hpos : (0 : ℤ) < (k.factorial : ℤ) * ((k + 1).doubleFactorial : ℤ) := by
    have := Nat.factorial_pos k
    have := Nat.doubleFactorial_pos (k + 1)
    positivity
  apply mul_right_cancel₀ hpos.ne'
  push_cast at h0 h2 ⊢
  linear_combination h2 - 16 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 3) * (3 * (k : ℤ) + 5) * h0

private theorem simpleBoundary_poly_ratio (n e : ℕ) (he : e ≤ 1) :
    ((3 * ((2 * n + e : ℕ) : ℝ) + 1) * (3 * ((2 * n + e : ℕ) : ℝ) + 5))^4 * ((n : ℝ) + 2)^5 ≤
      (9 * (((2 * n + e : ℕ) : ℝ) + 2) * (((2 * n + e : ℕ) : ℝ) + 3))^4 * ((n : ℝ) + 1)^5 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · push_cast
    apply sub_nonneg.mp
    ring_nf
    positivity
  · push_cast
    apply sub_nonneg.mp
    ring_nf
    positivity

private theorem simpleBoundary_summable_innerVertexSeries {r : ℝ} (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable fun k : ℕ => (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k := by
  let b : ℕ → ℝ := fun k => (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k
  have hb0 (k : ℕ) : 0 ≤ b k := by
    have h1 : 0 < innerVertexSeriesPowCoeff 1 k := innerVertexSeriesPowCoeff_pos 0 k
    positivity
  have hrat (k : ℕ) : b (k + 2) * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
      b k * ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5)) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (innerVertexSeriesPowCoeff_one_add_two k)
    push_cast at h
    have hk : (0 : ℝ) < 3 * ((k : ℝ) + 1) := by positivity
    apply mul_left_cancel₀ hk.ne'
    simp only [b, pow_add]
    linear_combination r^k * r^2 * 27 * h + 432 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 3) *
      (3 * (k : ℝ) + 5) * (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k * hr2
  have hsub (e : ℕ) (he : e ≤ 1) : Summable fun n : ℕ => b (2 * n + e) := by
    apply simpleBoundary_summable_of_fourth_ratio (fun n => hb0 _)
    intro n
    set k := 2 * n + e with hk
    have hk2 : 2 * (n + 1) + e = k + 2 := by omega
    rw [hk2]
    have hD : (0 : ℝ) < 9 * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
    have hpoly := simpleBoundary_poly_ratio n e he
    rw [← hk] at hpoly
    have key : b (k + 2)^4 * ((n : ℝ) + 2)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 ≤
        b k^4 * ((n : ℝ) + 1)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 := by
      calc b (k + 2)^4 * ((n : ℝ) + 2)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 =
            (b (k + 2) * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3)))^4 * ((n : ℝ) + 2)^5 := by ring
        _ = b k^4 * (((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5))^4 * ((n : ℝ) + 2)^5) := by
            rw [hrat]; ring
        _ ≤ b k^4 * ((9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 * ((n : ℝ) + 1)^5) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  exact Summable.even_add_odd (by simpa using hsub 0 (by norm_num)) (hsub 1 le_rfl)

private def seriesEvalTerm (r : ℝ) (f : ℤ⟦X⟧) (j : ℕ) : ℝ := ((coeff j f : ℤ) : ℝ) * r^j

private theorem seriesEvalTerm_mul {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f * h)) (a * b) := by
  have hfn : Summable fun j => ‖seriesEvalTerm r f j‖ := summable_norm_iff.mpr hf.summable
  have hhn : Summable fun j => ‖seriesEvalTerm r h j‖ := summable_norm_iff.mpr hh.summable
  have hterm : seriesEvalTerm r (f * h) =
      fun n => ∑ kl ∈ antidiagonal n, seriesEvalTerm r f kl.1 * seriesEvalTerm r h kl.2 := by
    funext n
    simp only [seriesEvalTerm, coeff_mul, Int.cast_sum, Int.cast_mul, sum_mul]
    apply sum_congr rfl
    intro kl hkl
    rw [mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  rw [hterm]
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hfn hf.summable hhn hh.summable
  convert hsum.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hhn, hf.tsum_eq, hh.tsum_eq]

private theorem seriesEvalTerm_one (r : ℝ) : HasSum (seriesEvalTerm r 1) 1 := by
  have h : seriesEvalTerm r 1 = fun j => if j = 0 then 1 else 0 := by
    funext j
    by_cases hj : j = 0 <;> simp [seriesEvalTerm, coeff_one, hj]
  rw [h]
  exact hasSum_ite_eq 0 1

private theorem hasSum_seriesEvalTerm_innerVertexSeries_pow {r E : ℝ} (hE : HasSum (seriesEvalTerm r innerVertexSeries) E) (m : ℕ) :
    HasSum (seriesEvalTerm r (innerVertexSeries^m)) (E^m) := by
  induction m with
  | zero => simpa using seriesEvalTerm_one r
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact seriesEvalTerm_mul ih hE

private theorem seriesEvalTerm_X_mul {r a : ℝ} {f : ℤ⟦X⟧} (hf : HasSum (seriesEvalTerm r f) a) :
    HasSum (seriesEvalTerm r (X * f)) (r * a) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∑ i ∈ range 1, seriesEvalTerm r (X * f) i = 0 := by simp [seriesEvalTerm]
  rw [h0, sub_zero]
  convert hf.mul_left r using 1
  funext n
  simp only [seriesEvalTerm, coeff_succ_X_mul, pow_succ]
  ring

private theorem seriesEvalTerm_sub {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f - h)) (a - b) := by
  convert hf.sub hh using 1
  funext j
  simp [seriesEvalTerm, sub_mul]

private theorem seriesEvalTerm_add {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f + h)) (a + b) := by
  convert hf.add hh using 1
  funext j
  simp [seriesEvalTerm, add_mul]

private theorem seriesEvalTerm_natCast_mul {r a : ℝ} {f : ℤ⟦X⟧} (c : ℕ)
    (hf : HasSum (seriesEvalTerm r f) a) : HasSum (seriesEvalTerm r ((c : ℤ⟦X⟧) * f)) (c * a) := by
  convert hf.mul_left (c : ℝ) using 1
  funext j
  simp [seriesEvalTerm, mul_assoc]

private theorem simpleBoundary_sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc Real.sqrt 432 = Real.sqrt (12^2 * 3) := by norm_num
    _ = Real.sqrt (12^2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private theorem simpleBoundary_sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem simpleBoundary_sqrt_three_pos : 0 < Real.sqrt 3 := by positivity

private theorem simpleBoundary_r_mul : 12 * (1 / Real.sqrt 432) * Real.sqrt 3 = 1 := by
  rw [simpleBoundary_sqrt_432]
  have h := simpleBoundary_sqrt_three_pos.ne'
  field_simp

private theorem simpleBoundary_eval_innerVertexSeries :
    HasSum (seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries) (Real.sqrt 3) := by
  have hs := simpleBoundary_sqrt_three_pos
  have hs2 := simpleBoundary_sqrt_three_sq
  have h12 := simpleBoundary_r_mul
  have hrpos : 0 < 1 / Real.sqrt 432 := by positivity
  have hr2 : (1 / Real.sqrt 432)^2 = 1 / 432 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsum : Summable (seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries) := by
    convert simpleBoundary_summable_innerVertexSeries hrpos hr2 using 2 with k
    simp [seriesEvalTerm, innerVertexSeriesPowCoeff]
  obtain ⟨E, hE⟩ := hsum
  have h2 := hasSum_seriesEvalTerm_innerVertexSeries_pow hE 2
  rw [simpleBoundary_innerVertexSeries_sq, mul_assoc] at h2
  have h3 := seriesEvalTerm_add (seriesEvalTerm_one (1 / Real.sqrt 432))
    (seriesEvalTerm_natCast_mul 8 (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow hE 3)))
  push_cast at h3
  have hEq : E^2 = 1 + 8 * (1 / Real.sqrt 432 * E^3) := h2.unique h3
  have hE1 : 1 ≤ E := by
    have h0 : seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries 0 = 1 := by
      simp [seriesEvalTerm, coeff_zero_eq_constantCoeff_apply, simpleBoundary_constantCoeff_innerVertexSeries]
    rw [← h0]
    apply le_hasSum hE 0
    intro j _
    have h1 : 0 < innerVertexSeriesPowCoeff 1 j := innerVertexSeriesPowCoeff_pos 0 j
    simp only [innerVertexSeriesPowCoeff, pow_one] at h1
    simp only [seriesEvalTerm]
    positivity
  have hcube : (E - Real.sqrt 3)^2 * (2 * E + Real.sqrt 3) = 0 := by
    linear_combination (-3 * Real.sqrt 3) * hEq - 2 * E^3 * h12 + Real.sqrt 3 * hs2
  have hpos : 0 < 2 * E + Real.sqrt 3 := by linarith
  have hsq := (mul_eq_zero.mp hcube).resolve_right hpos.ne'
  have hEs : E = Real.sqrt 3 := by
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith
  rw [hEs] at hE
  exact hE

private theorem simpleBoundaryCoefficient_eq_krikun (j q : ℕ) :
    simpleBoundaryCoefficient j (q + 2) =
      (krikunSimpleBoundaryCoefficient j (q + 2) : ℤ) := by
  rw [krikunSimpleBoundaryCoefficient_def]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [simpleBoundaryCoefficient, boundarySeries_add_two, mul_assoc,
      simpleBoundary_constantCoeff_innerVertexSeries]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    symm
    apply simpleBoundary_natCast_div_eq (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.doubleFactorial_pos _))
    rw [show i + 1 - 1 = i by omega,
      show 2 * (q + 2) + 3 * (i + 1) - 5 = 2 * q + 3 * i + 2 by omega,
      show 2 * (q + 2) + (i + 1) - 1 = 2 * q + i + 4 by omega]
    have h := simpleBoundaryCoefficient_succ_add_two i q
    push_cast at h ⊢
    linear_combination h

end

/-- The inner-vertex generating parameter divided by its critical value. -/
noncomputable def triangleRatio (s : ℝ) : ℝ :=
  (∑' j, seriesEvalTerm (criticalWeight * s) innerVertexSeries j) / Real.sqrt 3

private theorem criticalWeight_eq : criticalWeight = 1 / Real.sqrt 432 := by
  rw [criticalWeight, simpleBoundary_sqrt_432]

private theorem inner_coeff_pos (j : ℕ) : 0 < coeff j innerVertexSeries := by
  simpa only [innerVertexSeriesPowCoeff, zero_add, pow_one] using innerVertexSeriesPowCoeff_pos 0 j

private theorem seriesEvalTerm_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ seriesEvalTerm (criticalWeight * s) innerVertexSeries j ∧
      seriesEvalTerm (criticalWeight * s) innerVertexSeries j ≤
        seriesEvalTerm criticalWeight innerVertexSeries j := by
  have hc : 0 < criticalWeight := by unfold criticalWeight; positivity
  have hj : 0 ≤ ((coeff j innerVertexSeries : ℤ) : ℝ) := by
    exact_mod_cast (inner_coeff_pos j).le
  simp only [seriesEvalTerm]
  refine ⟨mul_nonneg hj (pow_nonneg (mul_nonneg hc.le hs.1) _), mul_le_mul_of_nonneg_left ?_ hj⟩
  apply pow_le_pow_left₀ (mul_nonneg hc.le hs.1)
  exact mul_le_of_le_one_right hc.le hs.2

private theorem hasSum_triangleSeries {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasSum (seriesEvalTerm (criticalWeight * s) innerVertexSeries) (triangleRatio s * Real.sqrt 3) := by
  have hcrit := simpleBoundary_eval_innerVertexSeries
  rw [← criticalWeight_eq] at hcrit
  have h := (hcrit.summable.of_nonneg_of_le (fun j => (seriesEvalTerm_bounds hs j).1)
    (fun j => (seriesEvalTerm_bounds hs j).2)).hasSum
  change HasSum _ (triangleRatio s * Real.sqrt 3)
  rw [triangleRatio, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
  exact h

theorem triangleRatio_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < triangleRatio s := by
  have h := (hasSum_triangleSeries hs).summable
  unfold triangleRatio
  apply div_pos _ (by positivity)
  have he : seriesEvalTerm (criticalWeight * s) innerVertexSeries 0 = 1 := by
    simp [seriesEvalTerm, coeff_zero_eq_constantCoeff_apply, simpleBoundary_constantCoeff_innerVertexSeries]
  exact zero_lt_one.trans_le (he ▸ h.le_tsum 0 fun j _ => (seriesEvalTerm_bounds hs j).1)

theorem triangleRatio_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : triangleRatio s ≤ 1 := by
  apply (div_le_one₀ (by positivity : 0 < Real.sqrt 3)).mpr
  have hc := simpleBoundary_eval_innerVertexSeries
  rw [← criticalWeight_eq] at hc
  rw [← hc.tsum_eq]
  exact Summable.tsum_le_tsum (fun j => (seriesEvalTerm_bounds hs j).2)
    (hasSum_triangleSeries hs).summable hc.summable

theorem triangleRatio_one : triangleRatio 1 = 1 := by
  rw [triangleRatio, mul_one, criticalWeight_eq, simpleBoundary_eval_innerVertexSeries.tsum_eq,
    div_self (by positivity)]

theorem continuousOn_triangleRatio : ContinuousOn triangleRatio (Icc 0 1) := by
  unfold triangleRatio
  apply ContinuousOn.div_const
  have hc := simpleBoundary_eval_innerVertexSeries.summable
  rw [← criticalWeight_eq] at hc
  exact continuousOn_tsum (fun j => (show Continuous (fun s : ℝ =>
      seriesEvalTerm (criticalWeight * s) innerVertexSeries j) by
        unfold seriesEvalTerm
        fun_prop).continuousOn) hc fun j s hs => by
      rw [Real.norm_of_nonneg (seriesEvalTerm_bounds hs j).1]
      exact (seriesEvalTerm_bounds hs j).2

/-- The equation for the generating parameter at and below the critical
point, written with the squared critical deficit. -/
theorem triangleRatio_deficit {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - triangleRatio s) ^ 2 * (1 + 2 * triangleRatio s) =
      2 * (triangleRatio s) ^ 3 * (1 - s) := by
  have h := hasSum_triangleSeries hs
  have h2 := hasSum_seriesEvalTerm_innerVertexSeries_pow h 2
  rw [simpleBoundary_innerVertexSeries_sq, mul_assoc] at h2
  have h3 := seriesEvalTerm_add (seriesEvalTerm_one (criticalWeight * s))
    (seriesEvalTerm_natCast_mul 8 (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow h 3)))
  have he := h2.unique h3
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh : (triangleRatio s * Real.sqrt 3) ^ 3 =
      triangleRatio s ^ 3 * (3 * Real.sqrt 3) := by
    rw [mul_pow, pow_succ (Real.sqrt 3) 2, hsqrt]
  rw [mul_pow, hsqrt, hh, criticalWeight] at he
  have hterm : 8 * (1 / (12 * Real.sqrt 3) * s *
      (triangleRatio s ^ 3 * (3 * Real.sqrt 3))) = 2 * s * triangleRatio s ^ 3 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring
  norm_num only [Nat.cast_ofNat] at he
  rw [hterm] at he
  linear_combination -he

/-- The probability generating function of the inner volume of a Boltzmann
triangulation with boundary length p. -/
@[expose] noncomputable def triangleVolumePGF (p : ℕ) (s : ℝ) : ℝ :=
  (∑' j, (criticalWeight * s) ^ j * ((triangulations j p).ncard : ℝ)) / Z p

private theorem triangleVolumeSeries (q : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j => (criticalWeight * s) ^ j * ((triangulations j (q + 2)).ncard : ℝ))
      ((triangleRatio s * Real.sqrt 3) ^ (2 * q + 1) *
        ((catalan q : ℝ) - (catalan (q + 1) : ℝ) * ((triangleRatio s * Real.sqrt 3) ^ 2 - 1) / 8)) := by
  let G := triangleRatio s * Real.sqrt 3
  let z := criticalWeight * s
  have h := hasSum_triangleSeries hs
  have h2 := hasSum_seriesEvalTerm_innerVertexSeries_pow h 2
  rw [simpleBoundary_innerVertexSeries_sq, mul_assoc] at h2
  have h3 := seriesEvalTerm_add (seriesEvalTerm_one z)
    (seriesEvalTerm_natCast_mul 8 (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow h 3)))
  have he : G ^ 2 = 1 + (8 : ℝ) * (z * G ^ 3) := by simpa using h2.unique h3
  have hW := seriesEvalTerm_sub
    (seriesEvalTerm_natCast_mul (catalan q) (hasSum_seriesEvalTerm_innerVertexSeries_pow h (2 * q + 1)))
    (seriesEvalTerm_natCast_mul (catalan (q + 1))
      (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow h (2 * q + 4))))
  rw [← mul_assoc, ← boundarySeries_add_two] at hW
  have hcoeff (j : ℕ) :
      ((coeff j (boundarySeries q) : ℤ) : ℝ) = ((triangulations j (q + 2)).ncard : ℝ) := by
    rw [← show simpleBoundaryCoefficient j (q + 2) = coeff j (boundarySeries q) by
      simp [simpleBoundaryCoefficient], simpleBoundaryCoefficient_eq_krikun,
      Enumeration.ncard_triangulations, simpleBoundaryTriangulationCount_def,
      simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient, Int.cast_natCast]
  have hterms : seriesEvalTerm z (boundarySeries q) =
      fun j => z ^ j * ((triangulations j (q + 2)).ncard : ℝ) := by
    funext j
    rw [seriesEvalTerm, hcoeff, mul_comm]
  rw [hterms] at hW
  change HasSum _ (G ^ (2 * q + 1) *
    ((catalan q : ℝ) - (catalan (q + 1) : ℝ) * (G ^ 2 - 1) / 8))
  convert hW using 1
  change G ^ (2 * q + 1) * ((catalan q : ℝ) - (catalan (q + 1) : ℝ) * (G ^ 2 - 1) / 8) =
    (catalan q : ℝ) * G ^ (2 * q + 1) - (catalan (q + 1) : ℝ) * (z * G ^ (2 * q + 4))
  rw [show 2 * q + 4 = (2 * q + 1) + 3 by omega, pow_add, he]
  ring

/-- Exact ordinary volume transform in the square-root parameter. -/
theorem triangleVolumePGF_eq (q : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    triangleVolumePGF (q + 2) s =
      triangleRatio s ^ (2 * q + 1) *
        (1 + ((q : ℝ) + 1 / 2) * (1 - triangleRatio s ^ 2)) := by
  let r := triangleRatio s
  let C : ℝ := catalan q
  let D : ℝ := catalan (q + 1)
  have hc : 0 < C := by
    have h : 0 < q.centralBinom := Nat.choose_pos (by omega)
    rw [← succ_mul_catalan_eq_centralBinom] at h
    have hcat : 0 < catalan q := Nat.pos_of_ne_zero (fun hz => h.ne' (by simp [hz]))
    change (0 : ℝ) < (catalan q : ℝ)
    exact_mod_cast hcat
  have hratio : D * ((q : ℝ) + 2) = 2 * (2 * (q : ℝ) + 1) * C := by
    dsimp only [D, C]
    exact_mod_cast simpleBoundary_catalan_succ_mul q
  have h0 := triangleVolumeSeries q (s := 1) (by simp)
  simp only [mul_one, triangleRatio_one, one_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h0
  have hZ : Z (q + 2) = Real.sqrt 3 ^ (2 * q + 1) * (C - D / 4) := by
    unfold Z
    rw [h0.tsum_eq]
    ring
  have hden : 0 < C - D / 4 := by
    have hq : 0 < (q : ℝ) + 2 := by positivity
    apply pos_of_mul_pos_left (b := (q : ℝ) + 2) _ hq.le
    nlinarith
  rw [triangleVolumePGF, (triangleVolumeSeries q hs).tsum_eq, hZ, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  change (r ^ (2 * q + 1) * Real.sqrt 3 ^ (2 * q + 1) *
    (C - D * (r ^ 2 * 3 - 1) / 8)) /
      (Real.sqrt 3 ^ (2 * q + 1) * (C - D / 4)) = _
  rw [mul_assoc, mul_comm (Real.sqrt 3 ^ (2 * q + 1)), ← mul_assoc,
    mul_comm (Real.sqrt 3 ^ (2 * q + 1)), mul_div_mul_right _ _ (by positivity)]
  have hid : (C - D * (r ^ 2 * 3 - 1) / 8) =
      (C - D / 4) * (1 + ((q : ℝ) + 1 / 2) * (1 - r ^ 2)) := by
    linear_combination ((1 - r ^ 2) / 4) * hratio
  rw [hid, mul_comm (C - D / 4), ← mul_assoc, mul_div_cancel_right₀ _ hden.ne']

end GrowthFragmentationMartingales.C67
