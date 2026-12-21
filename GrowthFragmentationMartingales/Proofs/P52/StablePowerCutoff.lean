/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableFeller
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public section

open Set Filter
open scoped ContDiff Topology ZeroAtInfty
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

/-- A positive-side power, extended by zero to nonpositive sizes. -/
@[expose] noncomputable def killedPower (q x : ℝ) : ℝ := (max 0 x) ^ q

private noncomputable def lowerCutoffPower (q d M x : ℝ) : ℝ :=
  Real.smoothTransition (x / d - 1) * (Real.smoothTransition (2 - x / M) * x ^ q)

private theorem lowerCutoffPower_smooth (q : ℝ) {d M : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (lowerCutoffPower q d M) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have hl : ContDiff ℝ ∞ (fun y : ℝ => y / d - 1) := by fun_prop
    have hu : ContDiff ℝ ∞ (fun y : ℝ => 2 - y / M) := by fun_prop
    exact (Real.smoothTransition.contDiffAt.comp x hl.contDiffAt).mul
      ((Real.smoothTransition.contDiffAt.comp x hu.contDiffAt).mul
        (Real.contDiffAt_rpow_const_of_ne hx.ne'))
  · have hloc : lowerCutoffPower q d M =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show x < d by linarith)] with y hy
      unfold lowerCutoffPower
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hd).mpr
        (by simpa using hy.le))), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hloc

private theorem lowerCutoffPower_support (q : ℝ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    HasCompactSupport (lowerCutoffPower q d M) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := d) (b := 2 * M)) isClosed_Icc
  intro x hx
  by_cases hl : d ≤ x
  · have hu : 2 * M < x := lt_of_not_ge (fun h => hx ⟨hl, h⟩)
    unfold lowerCutoffPower
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hM).mpr hu.le)),
      zero_mul, mul_zero]
  · unfold lowerCutoffPower
    rw [Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by simpa using (le_of_not_ge hl)))), zero_mul]

/-- Compact smooth approximations of the killed power, with shrinking lower cutoff
and expanding upper cutoff. -/
noncomputable def stablePowerTest (q : ℝ) (n : ℕ) : C₀(ℝ, ℝ) where
  toFun := lowerCutoffPower q ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
  continuous_toFun := (lowerCutoffPower_smooth q (by positivity)).continuous
  zero_at_infty' := (lowerCutoffPower_support q (by positivity) (by positivity)).is_zero_at_infty

theorem stablePowerTest_mem_core (q : ℝ) (n : ℕ) : stablePowerTest q n ∈ levyCore :=
  mem_levyCore_of_mem_levyTestSet _ ⟨lowerCutoffPower_smooth q (by positivity),
    lowerCutoffPower_support q (by positivity) (by positivity)⟩

private theorem lowerCutoffPower_eq_zero (q : ℝ) {d M x : ℝ} (hd : 0 < d) (hx : x ≤ d) :
    lowerCutoffPower q d M x = 0 := by
  unfold lowerCutoffPower
  rw [Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by simpa using hx))), zero_mul]

theorem stablePowerTest_bounds (q : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ stablePowerTest q n x ∧ stablePowerTest q n x ≤ killedPower q x := by
  let M := (n : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  change 0 ≤ lowerCutoffPower q M⁻¹ M x ∧ lowerCutoffPower q M⁻¹ M x ≤ killedPower q x
  by_cases hx : 0 ≤ x
  · have hz := Real.rpow_nonneg hx q
    unfold lowerCutoffPower killedPower
    rw [max_eq_right hx]
    constructor
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (Real.smoothTransition.nonneg _) hz)
    · exact (mul_le_of_le_one_left (mul_nonneg (Real.smoothTransition.nonneg _) hz)
        (Real.smoothTransition.le_one _)).trans (mul_le_of_le_one_left hz (Real.smoothTransition.le_one _))
  · rw [lowerCutoffPower_eq_zero q (inv_pos.mpr hM) ((le_of_not_ge hx).trans (inv_nonneg.mpr hM.le))]
    simp [killedPower, Real.rpow_nonneg (le_max_left 0 x)]

private theorem lowerCutoffPower_eq {q d M x : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hx : 2 * d ≤ x) (hx' : x ≤ M) :
    lowerCutoffPower q d M x = x ^ q := by
  unfold lowerCutoffPower
  rw [Real.smoothTransition.one_of_one_le (by
        have h := (le_div_iff₀ hd).mpr hx
        linarith),
    Real.smoothTransition.one_of_one_le (by
        have h := (div_le_iff₀ hM).mpr (show x ≤ 1 * M by simpa using hx')
        linarith), one_mul, one_mul]

theorem stablePowerTest_eventuallyEq {q x : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, (stablePowerTest q n : ℝ → ℝ) =ᶠ[𝓝 x] killedPower q := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 2 * (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using hnat.inv_tendsto_atTop.const_mul (2 : ℝ)
  filter_upwards [hi.eventually (gt_mem_nhds (half_pos hx)), hnat.eventually (eventually_gt_atTop (x + 1))]
    with n hn hm
  have hloc : Ioo (x / 2) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hloc] with y hy
  rw [killedPower, max_eq_right (by linarith [hy.1])]
  exact lowerCutoffPower_eq (by positivity) (by positivity) (hn.le.trans hy.1.le) (hy.2.le.trans hm.le)

theorem stablePowerTest_tendsto {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Tendsto (fun n => stablePowerTest q n x) atTop (𝓝 (killedPower q x)) := by
  by_cases hx : 0 < x
  · exact tendsto_const_nhds.congr' ((stablePowerTest_eventuallyEq (q := q) hx).mono
      fun _ h => h.eq_of_nhds.symm)
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rw [killedPower, max_eq_left hx', Real.zero_rpow hq.ne']
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (lowerCutoffPower_eq_zero q (by positivity) (hx'.trans (by positivity))).symm

private noncomputable def upperProfile (q x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x) * x ^ q

private theorem upperProfile_smooth (q : ℝ) : ContDiffOn ℝ ∞ (upperProfile q) (Ioi 0) := by
  intro x hx
  have ha : ContDiff ℝ ∞ (fun x : ℝ => 2 - x) := by fun_prop
  exact ((Real.smoothTransition.contDiffAt.comp x ha.contDiffAt).mul
    (Real.contDiffAt_rpow_const_of_ne (show 0 < x from hx).ne')).contDiffWithinAt

private theorem upperProfile_bounds (q : ℝ) :
    ∃ B > 0, ∀ x ≥ 1, ‖deriv (upperProfile q) x‖ ≤ B ∧ ‖deriv (deriv (upperProfile q)) x‖ ≤ B := by
  have h₁ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (upperProfile_smooth q) |>.2
  have h₂ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h₁ |>.2
  have hsub : Icc (1 : ℝ) 3 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans_le hx.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h₁.continuousOn.mono hsub)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (h₂.continuousOn.mono hsub)
  let K := max 1 (max B D)
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  by_cases hx' : x ≤ 3
  · exact ⟨(hB _ ⟨hx, hx'⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hD _ ⟨hx, hx'⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have he : upperProfile q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (show 2 < x by linarith)] with y hy
      simp only [upperProfile, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - y ≤ 0), zero_mul]
    simp only [he.deriv_eq, he.deriv.deriv_eq, deriv_const', norm_zero]
    exact ⟨(zero_lt_one.trans_le (le_max_left _ _)).le, (zero_lt_one.trans_le (le_max_left _ _)).le⟩

private theorem deriv_scaledProfile (q : ℝ) {M : ℝ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    deriv (fun y => M ^ q * upperProfile q (y / M)) x =
      (M ^ q / M) * deriv (upperProfile q) (x / M) := by
  have h := (upperProfile_smooth q).differentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0)
    |>.differentiableAt (Ioi_mem_nhds (div_pos hx hM))
  have hd := (h.hasDerivAt.comp x ((hasDerivAt_id x).div_const M)).const_mul (M ^ q)
  simp only [Function.comp_def, id_eq] at hd
  rw [hd.deriv]
  ring

private theorem deriv2_scaledProfile (q : ℝ) {M : ℝ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y => M ^ q * upperProfile q (y / M))) x =
      (M ^ q / M ^ 2) * deriv (deriv (upperProfile q)) (x / M) := by
  have he : deriv (fun y => M ^ q * upperProfile q (y / M)) =ᶠ[𝓝 x]
      fun y => (M ^ q / M) * deriv (upperProfile q) (y / M) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_scaledProfile q hM hy
  rw [he.deriv_eq]
  have h₁ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (upperProfile_smooth q) |>.2
  have h := h₁.differentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0)
    |>.differentiableAt (Ioi_mem_nhds (div_pos hx hM))
  have hd := (h.hasDerivAt.comp x ((hasDerivAt_id x).div_const M)).const_mul (M ^ q / M)
  simp only [Function.comp_def, id_eq] at hd
  rw [hd.deriv]
  ring

/-- On every positive half-line, the smooth approximations have uniformly bounded
first and second derivatives once the lower cutoff is below that half-line. -/
theorem stablePowerTest_deriv_bounds {q : ℝ} (hq : q < 1) {a : ℝ} (ha : 0 < a) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ x ≥ a,
      ‖deriv (stablePowerTest q n) x‖ ≤ K ∧ ‖deriv (deriv (stablePowerTest q n)) x‖ ≤ K := by
  obtain ⟨B, hB, hprofile⟩ := upperProfile_bounds q
  let K := max B (max (‖q‖ * a ^ (q - 1)) (‖q * (q - 1)‖ * a ^ (q - 2)))
  refine ⟨K, hB.trans_le (le_max_left _ _), ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 2 * (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using hnat.inv_tendsto_atTop.const_mul (2 : ℝ)
  filter_upwards [hi.eventually (gt_mem_nhds ha)] with n hn
  let M := (n : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
  intro x hx
  have hx0 := ha.trans_le hx
  have hl : 2 * M⁻¹ < x := hn.trans_le hx
  by_cases hu : x < M
  · have he : (stablePowerTest q n : ℝ → ℝ) =ᶠ[𝓝 x] fun y => y ^ q := by
      filter_upwards [Ioo_mem_nhds hl hu] with y hy
      exact lowerCutoffPower_eq (inv_pos.mpr hM) hM hy.1.le hy.2.le
    rw [he.deriv_eq, he.deriv.deriv_eq, Real.deriv_rpow_const, Real.deriv_rpow_const',
      deriv_const_mul_field, Real.deriv_rpow_const, ← mul_assoc, show q - 1 - 1 = q - 2 by ring]
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    rw [← norm_mul q (q - 1)]
    exact ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (show q - 1 ≤ 0 by linarith)) (norm_nonneg _)).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (show q - 2 ≤ 0 by linarith)) (norm_nonneg _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have he : (stablePowerTest q n : ℝ → ℝ) =ᶠ[𝓝 x]
        fun y => M ^ q * upperProfile q (y / M) := by
      filter_upwards [lt_mem_nhds hl] with y hy
      have hy0 : 0 ≤ y := (mul_nonneg (by norm_num) (inv_nonneg.mpr hM.le)).trans hy.le
      change lowerCutoffPower q M⁻¹ M y = _
      unfold lowerCutoffPower upperProfile
      rw [Real.smoothTransition.one_of_one_le (by
        rw [div_inv_eq_mul]
        have hh := mul_lt_mul_of_pos_right hy hM
        rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one] at hh
        linarith), one_mul,
        Real.div_rpow hy0 hM.le]
      have hMq := (Real.rpow_pos_of_pos hM q).ne'
      field_simp [hMq]
    rw [he.deriv_eq, he.deriv.deriv_eq, deriv_scaledProfile q hM hx0, deriv2_scaledProfile q hM hx0]
    have hm₀ : 1 ≤ x / M := (one_le_div hM).mpr (le_of_not_gt hu)
    obtain ⟨h₁, h₂⟩ := hprofile _ hm₀
    -- Scale each derivative by a nonpositive power of the outer cutoff.
    have hs₁ : M ^ q / M = M ^ (q - 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one M]
      rw [← Real.rpow_sub hM]
    have hs₂ : M ^ q / M ^ 2 = M ^ (q - 2) := by rw [← Real.rpow_two M, ← Real.rpow_sub hM]
    rw [hs₁, hs₂]
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hM.le _)]
    have hb (r : ℝ) (hr : r ≤ 0) : M ^ r ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hM₁ hr
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (hb (q - 1) (by linarith))).trans (h₁.trans (le_max_left _ _)),
      (mul_le_of_le_one_left (norm_nonneg _) (hb (q - 2) (by linarith))).trans (h₂.trans (le_max_left _ _))⟩

end GrowthFragmentationMartingales.P52
