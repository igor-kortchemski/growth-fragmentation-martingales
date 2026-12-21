/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-sided exponential moments and the mean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

private noncomputable def expQuotient (q x : ℝ) : ℝ := (Real.exp (q * x) - 1) / q

private lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [← Real.exp_add] at hm
  simp only [neg_add_cancel, Real.exp_zero] at hm
  nlinarith

private lemma hasDerivAt_exp_mul (x : ℝ) :
    HasDerivAt (fun q : ℝ => Real.exp (q * x)) x 0 := by
  have hid : HasDerivAt (fun q : ℝ => q * x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  simpa using hid.exp

private lemma expQuotient_tendsto (x : ℝ) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝[≠] 0)) : Tendsto (fun n => expQuotient (q n) x) atTop (𝓝 x) := by
  have h := (hasDerivAt_exp_mul x).tendsto_slope.comp hq
  apply h.congr'
  exact Eventually.of_forall fun n => by simp [expQuotient, slope, div_eq_inv_mul]

private lemma expQuotient_tendsto_right (x : ℝ) :
    Tendsto (fun q => expQuotient q x) (𝓝[>] 0) (𝓝 x) := by
  have h := (hasDerivAt_exp_mul x).tendsto_slope
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun q hq => by simp [hq.ne']
  apply (h.mono_left (nhdsWithin_mono _ hsub)).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp [expQuotient, slope, div_eq_inv_mul]

private lemma expQuotient_nonneg {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    0 ≤ expQuotient q x := by
  apply div_nonneg _ hq.le
  linarith [Real.one_le_exp (mul_nonneg hq.le hx)]

private lemma abs_expQuotient_le {q a x : ℝ} (hq : 0 < q) (hqa : q ≤ a) :
    |expQuotient q x| ≤ |x| + |x| * Real.exp (a * x) := by
  rcases le_total 0 x with hx | hx
  · have he : Real.exp (q * x) - 1 ≤ q * x * Real.exp (q * x) := by
      convert exp_sub_one_le_mul_exp (q * x) using 1
    have hle : expQuotient q x ≤ x * Real.exp (q * x) := by
      rw [expQuotient, div_le_iff₀ hq]
      nlinarith
    rw [abs_of_nonneg (expQuotient_nonneg hq hx), abs_of_nonneg hx]
    calc
      expQuotient q x ≤ x * Real.exp (q * x) := hle
      _ ≤ x * Real.exp (a * x) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hqa hx)) hx
      _ ≤ x + x * Real.exp (a * x) := by
        nlinarith [mul_nonneg hx (Real.exp_nonneg (a * x))]
  · have he : 1 - Real.exp (q * x) ≤ -(q * x) := by
      linarith [Real.add_one_le_exp (q * x)]
    have hle : -expQuotient q x ≤ -x := by
      have heq : -expQuotient q x = (1 - Real.exp (q * x)) / q := by
        dsimp [expQuotient]
        ring
      rw [heq, div_le_iff₀ hq]
      nlinarith
    rw [abs_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg _ hq.le
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq.le hx)]),
      abs_of_nonpos hx]
    calc
      -expQuotient q x ≤ -x := hle
      _ ≤ -x + -x * Real.exp (a * x) := by
        nlinarith [mul_nonneg (neg_nonneg.mpr hx) (Real.exp_nonneg (a * x))]

private lemma pos_expQuotient_le {q a x : ℝ} (hq : 0 < q) (hqa : q ≤ a) :
    max (expQuotient q x) 0 ≤ |x| * Real.exp (a * x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (expQuotient_nonneg hq hx), abs_of_nonneg hx]
    have he : Real.exp (q * x) - 1 ≤ q * x * Real.exp (q * x) := by
      convert exp_sub_one_le_mul_exp (q * x) using 1
    rw [expQuotient, div_le_iff₀ hq]
    apply he.trans
    have hm : Real.exp (q * x) ≤ Real.exp (a * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqa hx)
    nlinarith [mul_le_mul_of_nonneg_left hm hx]
  · rw [max_eq_right (by
      apply div_nonpos_of_nonpos_of_nonneg _ hq.le
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq.le hx)])]
    positivity

private lemma integral_expQuotient {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (hint : Integrable (fun ω => Real.exp (q * X ω)) μ) :
    ∫ ω, expQuotient q (X ω) ∂μ = (mgf X μ q - 1) / q := by
  simp only [expQuotient]
  rw [integral_div, integral_sub hint (integrable_const 1)]
  simp [mgf]

private lemma integrable_expQuotient {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q a : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a)
    (hint : Integrable (fun ω => Real.exp (a * X ω)) μ) :
    Integrable (fun ω => expQuotient q (X ω)) μ := by
  exact ((integrable_exp_mul_of_nonneg_of_le hint hq hqa).sub (integrable_const 1)).div_const q

private lemma slope_mgf_zero_eq_integral {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (_hq : q ≠ 0)
    (hint : Integrable (fun ω => Real.exp (q * X ω)) μ) :
    slope (mgf X μ) 0 q = ∫ ω, expQuotient q (X ω) ∂μ := by
  rw [integral_expQuotient hint]
  simp [slope, div_eq_inv_mul]

private lemma integrable_weighted_exp {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun ω => Real.exp (a * X ω)) μ) :
    Integrable (fun ω => |X ω| * Real.exp ((a / 2) * X ω)) μ := by
  have hsub : Ioo (0 : ℝ) a ⊆ interior (integrableExpSet X μ) := by
    apply interior_maximal _ isOpen_Ioo
    intro q hq
    exact integrable_exp_mul_of_nonneg_of_le hint hq.1.le hq.2.le
  convert integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet
    (hsub ⟨half_pos ha, half_lt_self ha⟩) (p := 1) zero_le_one using 1
  funext ω
  simp

/-- A finite right derivative of the mgf at zero forces the first absolute moment to exist. -/
theorem integrable_of_hasDerivWithinAt_mgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X)
    {a d : ℝ} (ha : 0 < a) (hint : Integrable (fun ω => Real.exp (a * X ω)) μ)
    (hder : HasDerivWithinAt (mgf X μ) d (Ici 0) 0) : Integrable X μ := by
  let q : ℕ → ℝ := fun n => a / (2 * (n + 2))
  have hq_pos (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq_le (n : ℕ) : q n ≤ a / 2 := by
    dsimp [q]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    calc
      a / (2 * (n + 2)) = (a / 2) / (n + 2) := by field_simp
      _ ≤ (a / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
      _ = a / 2 := div_one _
  have hq_top : Tendsto q atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q
    · have hn : Tendsto (fun n : ℕ => (2 : ℝ) * (n + 2)) atTop atTop :=
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)
      exact tendsto_const_nhds.div_atTop hn
    · exact Eventually.of_forall hq_pos
  have hq_ne_top : Tendsto q atTop (𝓝[≠] 0) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q
      (tendsto_nhds_of_tendsto_nhdsWithin hq_top)
      (Eventually.of_forall fun n => by simp [(hq_pos n).ne'])
  have hQint (n : ℕ) : Integrable (fun ω => expQuotient (q n) (X ω)) μ :=
    integrable_expQuotient (hq_pos n).le ((hq_le n).trans (half_le_self ha.le)) hint
  have hGint := integrable_weighted_exp ha hint
  let G : Ω → ℝ := fun ω => |X ω| * Real.exp ((a / 2) * X ω)
  change Integrable G μ at hGint
  have hPle (n : ℕ) : ∫ ω, max (expQuotient (q n) (X ω)) 0 ∂μ ≤ ∫ ω, G ω ∂μ := by
    apply integral_mono (hQint n).pos_part hGint
    intro ω
    exact pos_expQuotient_le (hq_pos n) (hq_le n)
  have hslope : Tendsto (slope (mgf X μ) 0) (𝓝[Ioi 0] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hder.Ioi_of_Ici
  have hq_nhds : Tendsto q atTop (𝓝[Ioi 0] 0) := hq_top
  have htotal : Tendsto (fun n => ∫ ω, expQuotient (q n) (X ω) ∂μ) atTop (𝓝 d) := by
    apply (hslope.comp hq_nhds).congr'
    exact Eventually.of_forall fun n => slope_mgf_zero_eq_integral (hq_pos n).ne'
      (integrable_exp_mul_of_nonneg_of_le hint (hq_pos n).le
        ((hq_le n).trans (half_le_self ha.le)))
  have htotal_bounded : ∀ᶠ n in atTop, |∫ ω, expQuotient (q n) (X ω) ∂μ| ≤ |d| + 1 := by
    filter_upwards [htotal.eventually (Ioo_mem_nhds (show d - 1 < d by linarith)
      (show d < d + 1 by linarith))] with n hn
    rw [abs_le]
    constructor
    · linarith [neg_abs_le d]
    · linarith [le_abs_self d]
  let N : ℕ → Ω → ℝ := fun n ω => max (-expQuotient (q n) (X ω)) 0
  have hNint (n : ℕ) : Integrable (N n) μ := (hQint n).neg_part
  have hNnonneg (n : ℕ) : 0 ≤ᵐ[μ] N n := ae_of_all _ fun _ => le_max_right _ _
  have hN_lim : ∀ᵐ ω ∂μ, Tendsto (fun n => N n ω) atTop (𝓝 (max (-X ω) 0)) := by
    exact ae_of_all _ fun ω => ((expQuotient_tendsto (X ω) hq_ne_top).neg).max
      tendsto_const_nhds
  have hN_enorm_bound : ∀ᶠ n in atTop, ∫⁻ ω, ‖N n ω‖ₑ ∂μ ≤
      ENNReal.ofReal ((∫ ω, G ω ∂μ) + |d| + 1) := by
    filter_upwards [htotal_bounded] with n hn
    have hsplit : (∫ ω, expQuotient (q n) (X ω) ∂μ) =
        (∫ ω, max (expQuotient (q n) (X ω)) 0 ∂μ) - ∫ ω, N n ω ∂μ := by
      rw [← integral_sub (hQint n).pos_part (hQint n).neg_part]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        rcases le_total 0 (expQuotient (q n) (X ω)) with hω | hω <;> simp [hω]
    have hreal : ∫ ω, N n ω ∂μ ≤ (∫ ω, G ω ∂μ) + |d| + 1 := by
      have htotal'' := (abs_le.mp hn).1
      change (∫ ω, max (-expQuotient (q n) (X ω)) 0 ∂μ) ≤ _
      linarith [hPle n]
    calc
      (∫⁻ ω, ‖N n ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (N n ω) ∂μ := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          change ‖N n ω‖ₑ = ENNReal.ofReal (N n ω)
          rw [← ofReal_norm, Real.norm_of_nonneg (le_max_right _ _)]
      _ = ENNReal.ofReal (∫ ω, N n ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hNint n) (hNnonneg n)).symm
      _ ≤ ENNReal.ofReal ((∫ ω, G ω ∂μ) + |d| + 1) := ENNReal.ofReal_le_ofReal hreal
  have hliminf_ne_top : liminf (fun n => ∫⁻ ω, ‖N n ω‖ₑ ∂μ) atTop ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact liminf_le_of_frequently_le' hN_enorm_bound.frequently
  have hneg : Integrable (fun ω => max (-X ω) 0) μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hNint n).1) hN_lim, ?_⟩
    apply lt_of_le_of_lt _ hliminf_ne_top.lt_top
    calc
      ∫⁻ ω, ‖max (-X ω) 0‖ₑ ∂μ =
          ∫⁻ ω, liminf (fun n => ‖N n ω‖ₑ) atTop ∂μ :=
        lintegral_congr_ae (hN_lim.mono fun ω hω => hω.enorm.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ‖N n ω‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hNint n).aemeasurable.enorm
  have hpos : Integrable (fun ω => max (X ω) 0) μ := by
    apply hGint.mono' (hX.max measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      rcases le_total 0 (X ω) with hω | hω
      · rw [max_eq_left hω]
        have he : 1 ≤ Real.exp ((a / 2) * X ω) := Real.one_le_exp (by positivity)
        change X ω ≤ |X ω| * Real.exp ((a / 2) * X ω)
        rw [abs_of_nonneg hω]
        nlinarith [abs_nonneg (X ω)]
      · rw [max_eq_right hω]
        positivity
  exact (hpos.sub hneg).congr (ae_of_all _ fun ω => by
    rcases le_total 0 (X ω) with hω | hω <;> simp [hω])

/-- The right derivative of the mgf at zero is the first moment. -/
theorem hasDerivWithinAt_mgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X)
    {a : ℝ} (ha : 0 < a) (hint : Integrable (fun ω => Real.exp (a * X ω)) μ)
    (hXint : Integrable X μ) :
    HasDerivWithinAt (mgf X μ) (∫ ω, X ω ∂μ) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici]
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  have hGint := integrable_weighted_exp ha hint
  have hlim : Tendsto (fun q => ∫ ω, expQuotient q (X ω) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, X ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ω => |X ω| + |X ω| * Real.exp ((a / 2) * X ω))
    · exact Eventually.of_forall fun q =>
        ((hX.const_mul q).exp.sub measurable_const).div_const q |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with q hq
      exact ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs] using abs_expQuotient_le (x := X ω) hq.1 hq.2.le
    · exact hXint.norm.add hGint
    · exact ae_of_all _ fun ω => expQuotient_tendsto_right (X ω)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (half_pos ha)] with q hq hqa
  exact (slope_mgf_zero_eq_integral hq.ne'
    (integrable_exp_mul_of_nonneg_of_le hint hq.le
      (hqa.2.le.trans (half_le_self ha.le)))).symm

end GrowthFragmentationMartingales.DriverLLN
