/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.AtomEnvelope
public import GrowthFragmentationMartingales.Proofs.P66.RatioGrid
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- An integrable upper envelope in the ratio coordinate for bounded tests
that vanish quadratically at the ratio one. -/
noncomputable def gridEnvelope (θ x : ℝ) : ℝ :=
  if x < 1 / 2 then x ^ (-(1 / 2) : ℝ)
  else if x ≤ 3 then |x - 1| ^ min 0 (1 - θ)
  else x ^ (-θ - 1 / 2)

private theorem gridEnvelope_nonneg {θ x : ℝ} (hx : 0 ≤ x) : 0 ≤ gridEnvelope θ x := by
  unfold gridEnvelope
  split_ifs <;> positivity

theorem abs_grid_div_sub_one {x : ℝ} (hx : 0 ≤ x)
    {m : ℕ} (hm : 0 < m) (hne : ratioGrid m x ≠ m) :
    |x - 1| / 2 ≤ |(ratioGrid m x : ℝ) / m - 1| := by
  let k := ratioGrid m x
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hh⟩ := (Nat.floor_eq_iff (mul_nonneg hmR.le hx)).mp (show ratioGrid m x = k from rfl)
  have hlo : (k : ℝ) / m ≤ x := (div_le_iff₀ hmR).mpr (by simpa [mul_comm] using hl)
  have hhi : x < ((k : ℝ) + 1) / m := (lt_div_iff₀ hmR).mpr (by simpa [mul_comm] using hh)
  have hdiff : 1 / (m : ℝ) ≤ |(k : ℝ) / m - 1| := by
    rcases lt_or_gt_of_ne hne with hk | hk
    · have h : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hmR).mpr (by linarith)))]
      apply (div_le_iff₀ hmR).mpr
      rw [neg_sub, sub_mul, div_mul_cancel₀ _ hmR.ne']
      linarith
    · have h : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hmR).mpr (by linarith)))]
      apply (div_le_iff₀ hmR).mpr
      rw [sub_mul, div_mul_cancel₀ _ hmR.ne']
      linarith
  have herr : |x - (k : ℝ) / m| ≤ 1 / m := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    rw [add_div] at hhi
    linarith
  have htri := abs_add_le (x - (k : ℝ) / m) ((k : ℝ) / m - 1)
  rw [show x - (k : ℝ) / m + ((k : ℝ) / m - 1) = x - 1 by ring] at htri
  linarith

private theorem rpow_div_two {x r : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ r = (2 : ℝ) ^ (-r) * x ^ r := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem middle_bound {θ d s : ℝ} (hθ : 0 < θ) (hd : 0 < d)
    (hs : 0 < s) (hds : s / 2 ≤ d) (hs₂ : s ≤ 2) :
    d ^ (-θ - 1) * min 1 (d ^ 2) ≤ (2 : ℝ) ^ (-min 0 (1 - θ)) *
      s ^ min 0 (1 - θ) := by
  let r := min 0 (1 - θ)
  have hr : r ≤ 0 := min_le_left _ _
  have hr' : r ≤ 1 - θ := min_le_right _ _
  have ht := Real.rpow_le_rpow_of_nonpos (half_pos hs) hds hr
  rw [rpow_div_two hs.le] at ht
  rcases le_total d 1 with h | h
  · have hsq : d ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hsq, ← Real.rpow_two, ← Real.rpow_add hd, show -θ - 1 + 2 = 1 - θ by ring]
    exact (Real.rpow_le_rpow_of_exponent_ge hd h hr').trans ht
  · have hz : d ^ (-θ - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h (by linarith : -θ - 1 ≤ 0)
    have h₁ : 1 ≤ (2 : ℝ) ^ (-r) * s ^ r := by
      rw [← rpow_div_two hs.le]
      simpa using Real.rpow_le_rpow_of_nonpos (half_pos hs) (by linarith : s / 2 ≤ 1) hr
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hd.le _) (min_le_left _ _)).trans (hz.trans h₁)

private theorem envelope_small {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    perimeterEnvelope y ≤ 2 * x ^ (-(1 / 2) : ℝ) := by
  have hp := Real.rpow_le_rpow (hx.le.trans hxy) hy (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hm := Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h1 := Real.rpow_le_rpow_of_nonpos hx (hxy.trans hy) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  unfold perimeterEnvelope
  simp only [Real.one_rpow] at hp h1
  linarith

private theorem envelope_middle {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 4) :
    perimeterEnvelope y ≤ (4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hy₀ : 0 ≤ y := by linarith
  exact add_le_add (Real.rpow_le_rpow hy₀ hy (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (hx.trans hxy) (by norm_num))

private theorem envelope_large {x y : ℝ} (hx : 3 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    perimeterEnvelope y ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) + 1) * x ^ (1 / 2 : ℝ) := by
  have hy₀ : 0 ≤ y := by linarith
  have hp := Real.rpow_le_rpow hy₀ hy (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ x)] at hp
  have hm := Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : 1 ≤ y)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h1 := Real.rpow_le_rpow zero_le_one (by linarith : 1 ≤ x) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  unfold perimeterEnvelope
  simp only [Real.one_rpow] at hm h1
  rw [add_mul, one_mul]
  linarith

/-- The constant in the common grid bound, depending only on the power index. -/
noncomputable def gridEnvelopeConstant (θ : ℝ) : ℝ :=
  (2 : ℝ) ^ (θ + 1) * 2 * (2 : ℝ) ^ (θ + 1) +
    (2 : ℝ) ^ (-min 0 (1 - θ)) * ((4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ)) +
    (4 : ℝ) ^ (θ + 1) * ((2 : ℝ) ^ (1 / 2 : ℝ) + 1)

theorem envelope_product_bound {θ x y d : ℝ} (hθ : 0 < θ)
    (hx : 0 < x) (h1 : x ≠ 1) (hd : 0 < d) (hds : |x - 1| / 2 ≤ d)
    (hxy : x ≤ y) (hy : y ≤ x + 1 / 2) :
    d ^ (-θ - 1) * min 1 (d ^ 2) * perimeterEnvelope y ≤
      gridEnvelopeConstant θ * gridEnvelope θ x := by
  let p := -θ - 1
  let U := (2 : ℝ) ^ (θ + 1)
  let V := (2 : ℝ) ^ (-min 0 (1 - θ))
  let W := (4 : ℝ) ^ (θ + 1)
  let M := (4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ)
  let L := (2 : ℝ) ^ (1 / 2 : ℝ) + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hE : 0 ≤ perimeterEnvelope y := by
    unfold perimeterEnvelope
    exact add_nonneg (Real.rpow_nonneg (hx.le.trans hxy) _) (Real.rpow_nonneg (hx.le.trans hxy) _)
  have hs : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
  change _ ≤ (U * 2 * U + V * M + W * L) * gridEnvelope θ x
  by_cases hsmall : x < 1 / 2
  · have hb : (1 / 4 : ℝ) ≤ d := by
      have hh := neg_abs_le (x - 1)
      linarith
    have hc : d ^ p ≤ U * U := by
      have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) hb hp
      dsimp [p, U] at *
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2),
        Real.one_rpow, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hh
      simpa only [show -(-θ - 1) = θ + 1 by ring] using hh
    have he := envelope_small hx hxy (by linarith : y ≤ 1)
    rw [gridEnvelope, ite_eq_left hsmall]
    calc
      _ ≤ (U * U) * (2 * x ^ (-(1 / 2) : ℝ)) := by
        apply mul_le_mul _ he hE (by positivity)
        exact (mul_le_of_le_one_right (Real.rpow_nonneg hd.le _) (min_le_left _ _)).trans hc
      _ = (U * 2 * U) * x ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hV hM, mul_nonneg hW hL, mul_nonneg (mul_nonneg hU (by norm_num : (0 : ℝ) ≤ 2)) hU]) (Real.rpow_nonneg hx.le _)
  · by_cases hm : x ≤ 3
    · have hbound := middle_bound hθ hd hs hds (abs_le.mpr ⟨by linarith, by linarith⟩)
      have he := envelope_middle (le_of_not_gt hsmall) hxy (by linarith : y ≤ 4)
      rw [gridEnvelope, ite_eq_right hsmall, ite_eq_left hm]
      calc
        _ ≤ (V * |x - 1| ^ min 0 (1 - θ)) * M :=
          mul_le_mul hbound he hE (mul_nonneg hV (Real.rpow_nonneg (abs_nonneg _) _))
        _ = (V * M) * |x - 1| ^ min 0 (1 - θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hW hL, mul_nonneg (mul_nonneg hU (by norm_num : (0 : ℝ) ≤ 2)) hU]) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hx₃ := lt_of_not_ge hm
      have hb : x / 4 ≤ d := by linarith [le_abs_self (x - 1)]
      have hc : d ^ p ≤ W * x ^ p := by
        have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 4) hb hp
        rw [Real.div_rpow hx.le (by norm_num), div_eq_mul_inv, mul_comm,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at hh
        simpa [W, p, show -(-θ - 1) = θ + 1 by ring] using hh
      have he := envelope_large hx₃ hxy (by linarith : y ≤ 2 * x)
      rw [gridEnvelope, ite_eq_right hsmall, ite_eq_right hm]
      calc
        _ ≤ (W * x ^ p) * (L * x ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul _ he hE (by positivity)
          exact (mul_le_of_le_one_right (Real.rpow_nonneg hd.le _) (min_le_left _ _)).trans hc
        _ = (W * L) * x ^ (-θ - 1 / 2) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hx, show p + 1 / 2 = -θ - 1 / 2 by dsimp [p]; ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hV hM, mul_nonneg hW hL, mul_nonneg (mul_nonneg hU (by norm_num : (0 : ℝ) ≤ 2)) hU]) (Real.rpow_nonneg hx.le _)

/-- Uniform domination of every scaled grid test in the quadratic class. -/
theorem scaledGridAtom_test_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {F : ℝ → ℝ}
    {B : ℝ} (hB : 0 < B) (hF : ∀ y, 0 < y → ‖F y‖ ≤ B * min 1 ((y - 1) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 0 < x → x ≠ 1 →
      ‖scaledGridAtom rule q γ θ m x * F (arrivalRatio m (ratioGrid m x))‖ ≤ C * gridEnvelope θ x := by
  obtain ⟨A, hA, ha⟩ := perimeterAtom_scaled_bound hq rule
  let K := (2 : ℝ) ^ (θ + 1) * 2 * (2 : ℝ) ^ (θ + 1) +
    (2 : ℝ) ^ (-min 0 (1 - θ)) * ((4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ)) +
    (4 : ℝ) ^ (θ + 1) * ((2 : ℝ) ^ (1 / 2 : ℝ) + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨A * B * K, by positivity, ?_⟩
  intro m hm x hx hx₁
  let k := ratioGrid m x
  let d := |(k : ℝ) / m - 1|
  let y := ((k : ℝ) + 1) / m
  have hm' : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  have ht : 0 < arrivalRatio m k := by unfold arrivalRatio; positivity
  have hs := hF _ ht
  by_cases he : k = m
  · have hzero : F (arrivalRatio m k) = 0 := by
      rw [he, show arrivalRatio m m = 1 by unfold arrivalRatio; exact div_self (by positivity)] at hs ⊢
      simpa using hs
    rw [hzero, mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (gridEnvelope_nonneg hx.le)
  · have hd : 0 < d := by
      apply abs_pos.mpr
      intro h
      have h' := (div_eq_iff hmR.ne').mp (sub_eq_zero.mp h)
      exact he (by exact_mod_cast (by simpa using h' : (k : ℝ) = m))
    have hds := abs_grid_div_sub_one hx.le hm' he
    obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff (mul_nonneg hmR.le hx.le)).mp
      (show ratioGrid m x = k from rfl)
    have hxy : x ≤ y := (lt_div_iff₀ hmR).mpr (by simpa [mul_comm] using hhi) |>.le
    have hy : y ≤ x + 1 / 2 := by
      have h₁ : (k : ℝ) / m ≤ x := (div_le_iff₀ hmR).mpr (by simpa [mul_comm] using hlo)
      have h₂ : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast hm)
      dsimp [y]
      rw [add_div]
      linarith
    have hsq : (arrivalRatio m k - 1) ^ 2 ≤ d ^ 2 := by
      have hm₁ : 0 < (m : ℝ) + 1 := by positivity
      have heq : arrivalRatio m k - 1 = ((k : ℝ) - m) / ((m : ℝ) + 1) := by
        unfold arrivalRatio
        field_simp
        ring
      have hd' : d = |(k : ℝ) - m| / m := by
        dsimp only [d]
        rw [← abs_of_pos hmR, ← abs_div, abs_of_pos hmR, sub_div, div_self hmR.ne']
      have habs : |arrivalRatio m k - 1| ≤ d := by
        rw [heq, abs_div, abs_of_pos hm₁, hd']
        exact div_le_div_of_nonneg_left (abs_nonneg _) hmR (by linarith)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have htest := hs.trans (mul_le_mul_of_nonneg_left (min_le_min_left 1 hsq) hB.le)
    have ha' := ha m k hm he
    have hb := envelope_product_bound (θ := θ) (by linarith [hq.2.2.2.1]) hx hx₁ hd hds hxy hy
    rw [norm_mul, Real.norm_of_nonneg (by unfold scaledGridAtom; positivity)]
    calc
      _ ≤ (A * d ^ (-θ - 1) * perimeterEnvelope y) * (B * min 1 (d ^ 2)) :=
        mul_le_mul ha' htest (norm_nonneg _) (by
          unfold perimeterEnvelope
          positivity)
      _ = A * B * (d ^ (-θ - 1) * min 1 (d ^ 2) * perimeterEnvelope y) := by ring
      _ ≤ _ := by
        rw [mul_assoc (A * B) K]
        exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- The three regions of the common ratio envelope have integrable powers
throughout the weight class. -/
theorem integrableOn_gridEnvelope {θ : ℝ} (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 3 / 2) :
    IntegrableOn (gridEnvelope θ) (Ioi 0) := by
  let r := min 0 (1 - θ)
  have hr : -1 < r := lt_min (by norm_num) (by linarith)
  have ha : IntegrableOn (gridEnvelope θ) (Ioo 0 (1 / 2)) := by
    have hh := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (by norm_num : -1 < -(1 / 2 : ℝ))
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hh).congr_fun
      _ measurableSet_Ioo
    intro x hx
    change x ^ (-(1 / 2) : ℝ) = gridEnvelope θ x
    rw [gridEnvelope, ite_eq_left hx.2]
  have hb : IntegrableOn (gridEnvelope θ) (Icc (1 / 2) 3) := by
    have hp : IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 2 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2) hr)).congr_fun _ measurableSet_Icc
      intro x hx
      change x ^ r = |x| ^ r
      rw [abs_of_nonneg hx.1]
    have hn : IntervalIntegrable (fun x : ℝ => |x| ^ r) volume (-(1 / 2)) 0 := by
      have hsmall : IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 (1 / 2) := by
        apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hp).mono_set
          (Icc_subset_Icc_right (by norm_num))
      simpa only [neg_zero, abs_neg] using
        ((IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ r)).mp hsmall).symm
    have ht := (hn.trans hp).comp_sub_right 1
    have ht' : IntervalIntegrable (fun x : ℝ => |x - 1| ^ r) volume (1 / 2) 3 := by
      convert ht using 1 <;> norm_num
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp ht').congr_fun
      _ measurableSet_Icc
    intro x hx
    change |x - 1| ^ r = gridEnvelope θ x
    rw [gridEnvelope, ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hx.2]
  have hd : IntegrableOn (gridEnvelope θ) (Ioi 3) := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 / 2 < -1)
      (by norm_num : (0 : ℝ) < 3)).congr_fun _ measurableSet_Ioi
    intro x hx
    have hx' : 3 < x := hx
    change x ^ (-θ - 1 / 2) = gridEnvelope θ x
    rw [gridEnvelope, ite_eq_right (show ¬x < 1 / 2 by linarith), ite_eq_right (not_le_of_gt hx')]
  have he : Ioo (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 3 ∪ Ioi 3 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Icc, mem_Ioi]
    grind
  rw [← he]
  exact (ha.union hb).union hd

end GrowthFragmentationMartingales.P66
