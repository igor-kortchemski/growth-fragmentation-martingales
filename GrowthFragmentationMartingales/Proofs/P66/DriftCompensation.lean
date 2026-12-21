/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.GridDominance
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicExpansion

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The multiplier of a walk atom in the perimeter chain. -/
noncomputable def perimeterRatioWeight (q : ℕ → ℝ≥0) (γ : ℝ)
    (rule : PerimeterRule) (m k : ℕ) : ℝ :=
  splitFactor rule m k * (perimeterWeight rule q γ k / perimeterWeight rule q γ m)

/-- The cutoff convention of (A2). -/
noncomputable def truncatedLog (y : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator id (Real.log y)

/-- The compensated log test for the common walk law. -/
noncomputable def driftCompensand (q : ℕ → ℝ≥0) (γ : ℝ)
    (rule : PerimeterRule) (m k : ℕ) : ℝ :=
  perimeterRatioWeight q γ rule m k * truncatedLog (arrivalRatio m k) -
    2 * (hUp k / hUp m - 1)

private theorem abs_ratio_sub_one_of_comparison {w : ℕ → ℝ}
    (hp : ∀ j > 0, 0 < w j) (ha : AntitoneOn w (Ioi 0))
    (hcomp : ∀ a b : ℕ, 0 < a → a ≤ b → ((a : ℝ) / b) ^ 3 * w a ≤ w b)
    {m k : ℕ} (hm : 0 < m) (hk : m ≤ 2 * k) :
    |w k / w m - 1| ≤ 24 * |((k : ℝ) - m) / m| := by
  have hk₀ : 0 < k := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
  rcases le_total m k with h | h
  · have hh : (m : ℝ) ≤ k := by exact_mod_cast h
    have hz : w k / w m ≤ 1 := (div_le_one (hp _ hm)).mpr (ha hm hk₀ h)
    have hcomp' := (le_div_iff₀ (hp m hm)).mpr (hcomp m k hm h)
    let r := (m : ℝ) / k
    have hr : r ≤ 1 := (div_le_one hkR).mpr hh
    have hr₀ : 0 ≤ r := by dsimp [r]; positivity
    have hlin : 1 - r ^ 3 ≤ 3 * (1 - r) := by
      nlinarith [mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 2)]
    have hd : 1 - r ≤ ((k : ℝ) - m) / m := by
      dsimp [r]
      rw [← same_sub_div hkR.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hh) hmR hh
    rw [abs_of_nonpos (sub_nonpos.mpr hz), neg_sub,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hh) hmR.le)]
    linarith [div_nonneg (sub_nonneg.mpr hh) hmR.le]
  · have hh : (k : ℝ) ≤ m := by exact_mod_cast h
    have hh' : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk
    have hz : 1 ≤ w k / w m := (one_le_div (hp _ hm)).mpr (ha hk₀ hm h)
    let r := (k : ℝ) / m
    let W := w k / w m
    have hr : r ≤ 1 := (div_le_one hmR).mpr hh
    have hr₁ : 1 / 2 ≤ r := (le_div_iff₀ hmR).mpr (by linarith)
    have hcomp' : r ^ 3 * W ≤ 1 := by
      dsimp [r, W]
      rw [← mul_div_assoc]
      exact (div_le_one (hp _ hm)).mpr (hcomp k m hk₀ h)
    have hpow : (1 / 8 : ℝ) ≤ r ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr₁ 3
      norm_num at hh
      exact hh
    have hW : W ≤ 8 := by
      have := mul_le_mul_of_nonneg_right hpow (show 0 ≤ W from zero_le_one.trans hz)
      linarith
    have hlin : 1 - r ^ 3 ≤ 3 * (1 - r) := by
      nlinarith [mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 2)]
    have hlin' : W - 1 ≤ 24 * (1 - r) := calc
      _ ≤ (1 - r ^ 3) * W := by linarith
      _ ≤ (3 * (1 - r)) * 8 := mul_le_mul hlin hW (zero_le_one.trans hz)
        (by linarith)
      _ = _ := by ring
    have he : |((k : ℝ) - m) / m| = 1 - r := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hmR.le),
        ← neg_div, neg_sub, same_sub_div hmR.ne']
    rwa [abs_of_nonneg (sub_nonneg.mpr hz), he]

private theorem abs_perimeterRatioWeight_sub_one {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {m k : ℕ}
    (hm : 0 < m) (hk : m ≤ 2 * k) (hsmall : |((k : ℝ) - m) / m| ≤ 1 / 2) :
    |perimeterRatioWeight q γ rule m k - 1| ≤ 24 * |((k : ℝ) - m) / m| := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  cases rule with
  | infinite =>
    have h := hUp_ratio_linear_error hm hk
    let d := ((k : ℝ) - m) / m
    have he : |hUp k / hUp m - 1| ≤ d ^ 2 + |d| / 2 := by
      have hh := abs_add_le (hUp k / hUp m - 1 - d / 2) (d / 2)
      rw [sub_add_cancel, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
      linarith
    simp only [perimeterRatioWeight, splitFactor, one_mul, perimeterWeight]
    change |hUp k / hUp m - 1| ≤ 24 * |d|
    exact he.trans (by nlinarith [sq_abs d, mul_nonneg (abs_nonneg d) (sub_nonneg.mpr hsmall)])
  | largest =>
    unfold perimeterRatioWeight
    simp only [splitFactor, ite_eq_left hk, one_mul, perimeterWeight]
    apply abs_ratio_sub_one_of_comparison (fun j _ => tiltedPartition_pos hq j) _ _ hm hk
    · intro a ha b hb hab
      exact partWfull_mul_pow_antitoneOn hq ha hb hab
    · exact fun _ _ => tiltedPartition_comparison hq
  | pointed =>
    simp only [perimeterRatioWeight, splitFactor, one_mul, perimeterWeight]
    apply abs_ratio_sub_one_of_comparison (fun j _ => N12.hDown_pos j)
      (fun _ _ _ _ hab => hDown_antitone hab) _ hm hk
    intro a b ha hab
    have hbR : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
    have hr : (a : ℝ) / b ≤ 1 := (div_le_one hbR).mpr (by exact_mod_cast hab)
    have hr' : 0 ≤ (a : ℝ) / b := by positivity
    have hh := hUp_monotone hab
    rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown] at hh
    calc
      _ ≤ ((a : ℝ) / b) * hDown a := by
        apply mul_le_mul_of_nonneg_right _ (N12.hDown_pos _).le
        have hprod := mul_nonneg (sq_nonneg ((a : ℝ) / b)) (sub_nonneg.mpr hr)
        have hprod' := mul_nonneg hr' (sub_nonneg.mpr hr)
        nlinarith
      _ ≤ _ := by apply (mul_le_mul_iff_right₀ hbR).mp; field_simp; linarith

private theorem abs_rel_perimeter_ge_inv {m k : ℕ} (hm : 0 < m) (hkm : k ≠ m) :
    1 / (m : ℝ) ≤ |((k : ℝ) - m) / m| := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [abs_div, abs_of_pos hmR]
  apply div_le_div_of_nonneg_right _ hmR.le
  rcases lt_or_gt_of_ne hkm with h | h
  · have hh : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [neg_abs_le ((k : ℝ) - m)]
  · have hh : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [le_abs_self ((k : ℝ) - m)]

private theorem log_arrivalRatio_estimates {m k : ℕ} (hm : 0 < m) (hkm : k ≠ m)
    (hd : |((k : ℝ) - m) / m| ≤ 1 / 2) :
    let d := ((k : ℝ) - m) / m
    truncatedLog (arrivalRatio m k) = Real.log (arrivalRatio m k) ∧
      |Real.log (arrivalRatio m k)| ≤ 2 * |d| ∧
      |Real.log (arrivalRatio m k) - d| ≤ 3 * d ^ 2 := by
  dsimp only
  let d := ((k : ℝ) - m) / m
  let y := arrivalRatio m k
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm₁ : 0 < (m : ℝ) + 1 := by positivity
  have he : y - 1 = ((k : ℝ) - m) / ((m : ℝ) + 1) := by
    dsimp [y, arrivalRatio]
    field_simp
    ring
  have he' : y - 1 = d * ((m : ℝ) / (m + 1)) := by
    rw [he]
    dsimp [d]
    field_simp
  have hratio : (m : ℝ) / (m + 1) ≤ 1 := (div_le_one hm₁).mpr (by linarith)
  have heabs : |y - 1| ≤ |d| := by
    rw [he', abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / (m + 1))]
    exact mul_le_of_le_one_right (abs_nonneg _) hratio
  have hy : 1 / 2 ≤ y := by linarith [neg_abs_le (y - 1), heabs.trans hd]
  have hy₀ : 0 < y := by linarith
  have hlog := Real.log_le_sub_one_of_pos hy₀
  have hlog₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hy₀)
  rw [Real.log_inv] at hlog₁
  have hbound : y⁻¹ - 1 ≤ 2 * |d| := by
    rw [show y⁻¹ - 1 = (1 - y) / y by field_simp]
    apply (div_le_iff₀ hy₀).mpr
    have h := mul_nonneg (abs_nonneg d) (show 0 ≤ 2 * y - 1 by linarith)
    linarith [neg_abs_le (y - 1)]
  have hlogabs : |Real.log y| ≤ 2 * |d| := abs_le.mpr
    ⟨by linarith, by linarith [le_abs_self (y - 1), abs_nonneg d]⟩
  have htrunc : Real.log y ∈ Icc (-1 : ℝ) 1 := by
    exact abs_le.mp (hlogabs.trans (by linarith))
  have hlogquad : |Real.log y - (y - 1)| ≤ 2 * d ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub]
    have hh : y - 1 + (y⁻¹ - 1) = (y - 1) ^ 2 / y := by field_simp; ring
    have hp : (y - 1) ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) heabs 2
    calc
      _ ≤ y - 1 + (y⁻¹ - 1) := by linarith
      _ = (y - 1) ^ 2 / y := hh
      _ ≤ _ := (div_le_iff₀ hy₀).mpr (by
        nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 2 * y - 1 by linarith)])
  have hshift : |y - 1 - d| ≤ d ^ 2 := by
    rw [he', show d * ((m : ℝ) / (m + 1)) - d = -(d * (1 / ((m : ℝ) + 1))) by field_simp; ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / (m + 1))]
    have h := (one_div_le_one_div_of_le hmR (by linarith : (m : ℝ) ≤ m + 1)).trans
      (abs_rel_perimeter_ge_inv hm hkm)
    rw [← sq_abs d, pow_two]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have htri := abs_add_le (Real.log y - (y - 1)) (y - 1 - d)
  rw [show Real.log y - (y - 1) + (y - 1 - d) = Real.log y - d by ring] at htri
  refine ⟨indicator_of_mem htrunc _, hlogabs, ?_⟩
  linarith

/-- Harmonic subtraction makes the compensated first moment quadratic near
the origin for every perimeter rule, including the Cauchy case. -/
theorem driftCompensand_local_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {m k : ℕ} (hm : 0 < m)
    (hd : |((k : ℝ) - m) / m| ≤ 1 / 2) :
    |driftCompensand q γ rule m k| ≤ 53 * (((k : ℝ) - m) / m) ^ 2 := by
  by_cases he : k = m
  · subst k
    have hp : 0 < hUp m := by
      rw [P61.hUp_eq_two_mul_hDown]
      exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hm)) (N12.hDown_pos _)
    have hy : arrivalRatio m m = 1 := by unfold arrivalRatio; exact div_self (by positivity)
    simp [driftCompensand, hy, truncatedLog, div_self hp.ne']
  let d := ((k : ℝ) - m) / m
  let y := arrivalRatio m k
  let R := perimeterRatioWeight q γ rule m k
  let H := hUp k / hUp m - 1
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk : m ≤ 2 * k := by
    have hh := (le_div_iff₀ hmR).mp (abs_le.mp hd).1
    have hh' : (m : ℝ) ≤ 2 * (k : ℝ) := by linarith
    exact_mod_cast hh'
  obtain ⟨ht, hlog, herr⟩ := log_arrivalRatio_estimates hm he hd
  have hw := abs_perimeterRatioWeight_sub_one hq rule hm hk hd
  have hH := hUp_ratio_linear_error hm hk
  have hab : |(R - 1) * Real.log y| ≤ 48 * d ^ 2 := by
    rw [abs_mul]
    have hh := mul_le_mul hw hlog (abs_nonneg _) (by positivity : 0 ≤ 24 * |d|)
    change _ ≤ 48 * d ^ 2
    calc
      _ ≤ (24 * |d|) * (2 * |d|) := hh
      _ = _ := by rw [← sq_abs d]; ring
  have heq : R * Real.log y - 2 * H =
      (R - 1) * Real.log y + (Real.log y - d) - 2 * (H - d / 2) := by ring
  have htri := abs_add_le ((R - 1) * Real.log y + (Real.log y - d)) (-(2 * (H - d / 2)))
  rw [← sub_eq_add_neg, ← heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  change |R * truncatedLog y - 2 * H| ≤ 53 * d ^ 2
  rw [ht]
  exact htri.trans (by
    linarith [abs_add_le ((R - 1) * Real.log y) (Real.log y - d), hab, herr, hH])

/-- The compensated log test obeys the common quadratic envelope globally. -/
theorem driftCompensand_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ B : ℝ, 0 < B ∧ ∀ m k : ℕ, 2 ≤ m →
      |driftCompensand q γ rule m k| ≤
        B * min 1 ((((k : ℝ) - m) / m) ^ 2) * perimeterEnvelope (((k : ℝ) + 1) / m) := by
  obtain ⟨D, hD, hw⟩ := splitWeight_ratio_bound hq rule
  obtain ⟨E, hE, hU⟩ := splitWeight_ratio_bound hq .infinite
  let B := 53 + 4 * (D + 2 * E + 2)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro m k hm
  let y := ((k : ℝ) + 1) / m
  let d := ((k : ℝ) - m) / m
  have hm' : 0 < m := by omega
  have hy : 0 < y := by dsimp [y]; positivity
  have hy₁ : 1 ≤ perimeterEnvelope y := by
    rcases le_total 1 y with h | h
    · have hp := Real.rpow_le_rpow zero_le_one h (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [Real.one_rpow] at hp
      exact hp.trans (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))
    · have hp := Real.rpow_le_rpow_of_nonpos hy h (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.one_rpow] at hp
      exact hp.trans (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
  change |driftCompensand q γ rule m k| ≤ B * min 1 (d ^ 2) * perimeterEnvelope y
  by_cases hh : |d| ≤ 1 / 2
  · have hs : d ^ 2 ≤ 1 := by
      have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hh'
      linarith
    have hB' : 53 ≤ B := by dsimp [B]; linarith
    rw [min_eq_right hs]
    exact (driftCompensand_local_bound hq rule hm' hh).trans
      ((le_mul_of_one_le_right (by positivity) hy₁).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (sq_nonneg _))
          (zero_le_one.trans hy₁)))
  · have hsmall : (1 / 4 : ℝ) ≤ min 1 (d ^ 2) := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_of_not_ge hh) 2
      rw [sq_abs] at hp
      exact le_min (by norm_num) (by linarith)
    have hR : 0 ≤ perimeterRatioWeight q γ rule m k := by
      have hγ := hq.2.2.1
      have hweight (j : ℕ) : 0 ≤ perimeterWeight rule q γ j := by
        cases rule with
        | infinite => rw [perimeterWeight, P61.hUp_eq_two_mul_hDown]; positivity [N12.hDown_pos j]
        | pointed => exact (N12.hDown_pos j).le
        | largest => exact (tiltedPartition_pos hq j).le
      have hs : 0 ≤ splitFactor rule m k := by
        cases rule <;> unfold splitFactor <;> split_ifs <;> norm_num
      exact mul_nonneg hs (div_nonneg (hweight _) (hweight _))
    have hU₀ : 0 ≤ hUp k / hUp m := by
      rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown]
      positivity [N12.hDown_pos k, N12.hDown_pos m]
    have hL : |truncatedLog (arrivalRatio m k)| ≤ 1 := by
      by_cases hg : Real.log (arrivalRatio m k) ∈ Icc (-1 : ℝ) 1
      · exact (by rw [truncatedLog, indicator_of_mem hg]; exact abs_le.mpr hg)
      · rw [truncatedLog, indicator_of_notMem hg, abs_zero]
        exact zero_le_one
    have htri := abs_add_le (hUp k / hUp m) (-1)
    rw [abs_of_nonneg hU₀, abs_neg, abs_one, ← sub_eq_add_neg] at htri
    have hU₁ := hU m k hm
    simp only [splitFactor, one_mul, perimeterWeight] at hU₁
    have htrip := abs_add_le (perimeterRatioWeight q γ rule m k * truncatedLog (arrivalRatio m k))
      (-(2 * (hUp k / hUp m - 1)))
    rw [← sub_eq_add_neg, ← driftCompensand, abs_mul, abs_of_nonneg hR, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htrip
    have hterm : |driftCompensand q γ rule m k| ≤ (D + 2 * E + 2) * perimeterEnvelope y := by
      have hr := hw m k hm
      change perimeterRatioWeight q γ rule m k ≤ D * perimeterEnvelope y at hr
      have hp := mul_le_of_le_one_right hR hL
      dsimp only [y] at *
      nlinarith
    apply hterm.trans
    have hB' : 4 * (D + 2 * E + 2) ≤ B := by dsimp [B]; linarith
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hy₁)
    have h := mul_le_mul hB' hsmall (by norm_num) hB.le
    linarith

end GrowthFragmentationMartingales.P66
