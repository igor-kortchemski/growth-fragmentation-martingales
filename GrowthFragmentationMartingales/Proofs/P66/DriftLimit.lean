/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LimitTests
public import GrowthFragmentationMartingales.Proofs.P66.DriftCompensation
public import GrowthFragmentationMartingales.Proofs.P66.WalkDrift
public import GrowthFragmentationMartingales.Proofs.P66.WalkTailLimit

@[expose] public section

open Filter MeasureTheory Set SelfSimilarMarkovChains
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- The density of the common step law in ratio coordinates. -/
noncomputable def walkRatioDensity (c θ x : ℝ) : ℝ :=
  if 1 < x then c * (x - 1) ^ (-θ - 1)
  else c / Real.cos ((1 + θ) * Real.pi) * (1 - x) ^ (-θ - 1)

/-- The drift limit in the package cutoff convention. The last term is the
contribution of jumps of the walk below the allowed perimeter states. -/
noncomputable def perimeterDrift (rule : PerimeterRule) (c θ : ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ),
    ratioJumpDensity rule c θ x * truncatedLog x -
      2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1)) +
    2 * ((c / Real.cos ((1 + θ) * Real.pi)) / θ)

private theorem stepLaw_nonneg {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (z : ℤ) : 0 ≤ stepLaw q γ z := by
  have hγ := hq.2.2.1
  unfold stepLaw
  split <;> positivity

private theorem abs_ratio_eq_natAbs {m k : ℕ} (hm : 0 < (m : ℝ)) :
    |((k : ℝ) - m) / m| = (((k : ℤ) - m).natAbs : ℝ) / m := by
  have hh : |((k : ℤ) - m)| = ((((k : ℤ) - m).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
  rw [abs_div, abs_of_pos hm]
  congr 1
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hh

private theorem tendsto_walkGridAtom {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) (hh : x ≠ 1 / 2) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ (θ + 1) * stepLaw q γ ((ratioGrid m x : ℤ) - m)) atTop
      (𝓝 (walkRatioDensity c θ x)) := by
  have hr := tendsto_perimeterWeight_ratio hq .infinite hx (tendsto_ratioGrid_div hx.le)
  have he : x ^ perimeterWeightExponent θ .infinite ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have ht := (tendsto_scaledGridAtom hq .infinite hx h1 hh).div hr he
  have ht' : ratioJumpDensity .infinite c θ x / x ^ perimeterWeightExponent θ .infinite =
      walkRatioDensity c θ x := by
    unfold ratioJumpDensity walkRatioDensity
    split_ifs <;> simp [limitSplitFactor, mul_div_cancel_right₀ _ he]
  rw [ht'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (Ioi_mem_nhds (Real.rpow_pos_of_pos hx _))]
    with m hm hratio
  change 0 < perimeterWeight .infinite q γ (ratioGrid m x) / perimeterWeight .infinite q γ m at hratio
  change scaledGridAtom .infinite q γ θ m x /
    (perimeterWeight .infinite q γ (ratioGrid m x) / perimeterWeight .infinite q γ m) = _
  rw [scaledGridAtom, toReal_perimeterAtom hq .infinite hm, splitFactor, one_mul, ← mul_assoc,
    mul_div_cancel_right₀ _ hratio.ne']
  exact PerimeterRule.noConfusion

private theorem truncatedLog_continuousAt {x : ℝ} (hx : 0 < x)
    (hn : x ≠ Real.exp (-1)) (hp : x ≠ Real.exp 1) : ContinuousAt truncatedLog x := by
  have hn' : Real.log x ≠ -1 := fun h => hn (by rw [← Real.exp_log hx, h])
  have hp' : Real.log x ≠ 1 := fun h => hp (by rw [← Real.exp_log hx, h])
  have hfront : Real.log x ∉ frontier (Icc (-1 : ℝ) 1) := by
    rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    simpa using ⟨hn', hp'⟩
  exact (continuous_id.continuousOn.continuousAt_indicator hfront).comp
    (Real.continuousAt_log hx.ne')

private theorem tendsto_compensated_grid {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {x : ℝ} (hx : 0 < x)
    (h1 : x ≠ 1) (hh : x ≠ 1 / 2) (hn : x ≠ Real.exp (-1)) (hp : x ≠ Real.exp 1) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ (θ + 1) * stepLaw q γ ((ratioGrid m x : ℤ) - m) *
      driftCompensand q γ rule m (ratioGrid m x)) atTop
        (𝓝 (ratioJumpDensity rule c θ x * truncatedLog x -
          2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1))) := by
  have hA := tendsto_scaledGridAtom hq rule hx h1 hh
  have hL := (truncatedLog_continuousAt hx hn hp).tendsto.comp (tendsto_arrivalRatio_grid hx.le)
  have hV := (tendsto_walkGridAtom hq hx h1 hh).const_mul 2
  have hH := (tendsto_perimeterWeight_ratio hq .infinite hx (tendsto_ratioGrid_div hx.le)).sub
    tendsto_const_nhds (b := (1 : ℝ))
  have ht := (hA.mul hL).sub (hV.mul hH)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  dsimp only [scaledGridAtom, driftCompensand]
  rw [toReal_perimeterAtom hq rule hm]
  change _ - 2 * _ * (hUp (ratioGrid m x) / hUp m - 1) = _
  unfold perimeterRatioWeight
  simp only [Function.comp_apply]
  ring

private theorem walkGrid_compensand_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 0 < x → x ≠ 1 →
      ‖(m : ℝ) ^ (θ + 1) * stepLaw q γ ((ratioGrid m x : ℤ) - m) *
        driftCompensand q γ rule m (ratioGrid m x)‖ ≤ B * gridEnvelope θ x := by
  obtain ⟨A, hA, ha⟩ := stepLaw_abs_bound hq
  obtain ⟨D, hD, hd⟩ := driftCompensand_bound hq rule
  let K := gridEnvelopeConstant θ
  have hK : 0 < K := by dsimp [K, gridEnvelopeConstant]; positivity
  refine ⟨A * D * K, by positivity, ?_⟩
  intro m hm x hx hx₁
  let k := ratioGrid m x
  let d := |((k : ℝ) - m) / m|
  let y := ((k : ℝ) + 1) / m
  have hm' : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hy₀ : 0 < y := by dsimp [y]; positivity
  have hE : 0 ≤ perimeterEnvelope y := by unfold perimeterEnvelope; positivity
  have hw := hd m k hm
  rw [← sq_abs (((k : ℝ) - m) / m)] at hw
  change |driftCompensand q γ rule m k| ≤ D * min 1 (d ^ 2) * perimeterEnvelope y at hw
  by_cases he : k = m
  · have hd₀ : d = 0 := by simp [d, he]
    rw [hd₀] at hw
    simp only [zero_pow (by decide : 2 ≠ 0), min_eq_right zero_le_one, mul_zero, zero_mul,
      abs_nonpos_iff] at hw
    rw [hw, mul_zero, norm_zero]
    apply mul_nonneg (by positivity)
    unfold gridEnvelope
    split_ifs <;> positivity
  · have hd₀ : 0 < d := by
      dsimp only [d]
      rw [abs_ratio_eq_natAbs hmR]
      exact div_pos (by exact_mod_cast (Int.natAbs_pos.mpr (by omega : (k : ℤ) - m ≠ 0))) hmR
    have hds := abs_grid_div_sub_one hx.le hm' he
    have hds' : |x - 1| / 2 ≤ d := by
      dsimp [d]
      rw [sub_div, div_self hmR.ne']
      exact hds
    obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff (mul_nonneg hmR.le hx.le)).mp
      (show ratioGrid m x = k from rfl)
    have hxy : x ≤ y := ((lt_div_iff₀ hmR).mpr (by simpa [mul_comm] using hhi)).le
    have hy : y ≤ x + 1 / 2 := by
      have h₁ : (k : ℝ) / m ≤ x := (div_le_iff₀ hmR).mpr (by simpa [mul_comm] using hlo)
      have h₂ : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast hm)
      dsimp [y]
      rw [add_div]
      linarith
    have hp : (m : ℝ) ^ (θ + 1) * stepLaw q γ ((k : ℤ) - m) ≤ A * d ^ (-θ - 1) := by
      calc
        _ ≤ (m : ℝ) ^ (θ + 1) * (A * (((k : ℤ) - m).natAbs : ℝ) ^ (-θ - 1)) :=
          mul_le_mul_of_nonneg_left (ha _ (by omega)) (by positivity)
        _ = _ := by
          dsimp only [d]
          rw [abs_ratio_eq_natAbs hmR, Real.div_rpow (by positivity) hmR.le,
            show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hmR.le, div_inv_eq_mul]
          ring
    have hb := envelope_product_bound (θ := θ) (by linarith [hq.2.2.2.1]) hx hx₁ hd₀ hds' hxy hy
    change ‖(m : ℝ) ^ (θ + 1) * stepLaw q γ ((k : ℤ) - m) * driftCompensand q γ rule m k‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (stepLaw_nonneg hq _)),
      Real.norm_eq_abs]
    calc
      _ ≤ (A * d ^ (-θ - 1)) * (D * min 1 (d ^ 2) * perimeterEnvelope y) :=
        mul_le_mul hp hw (abs_nonneg _) (by positivity)
      _ = (A * D) * (d ^ (-θ - 1) * min 1 (d ^ 2) * perimeterEnvelope y) := by ring
      _ ≤ _ := by rw [mul_assoc (A * D) K]; exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem tsum_driftCompensand {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {m : ℕ} (hm : 0 < m) :
    (∑' k : ℕ, stepLaw q γ ((k : ℤ) - m) * driftCompensand q γ rule m k) +
      2 * (∑' j : ℕ, stepLaw q γ (Int.negSucc (m + j))) =
      ∫ x in Icc (-1 : ℝ) 1, x ∂jumpLaw (perimeterKernel hq rule) (Nat.succPNat m) := by
  let f := (Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ)
  have hf : Measurable f := measurable_id.indicator measurableSet_Icc
  have hfB (x : ℝ) : ‖f x‖ ≤ 1 := by
    by_cases h : x ∈ Icc (-1 : ℝ) 1
    · dsimp only [f]
      rw [indicator_of_mem h, id, Real.norm_eq_abs]
      exact abs_le.mpr h
    · simp [f, indicator_of_notMem h]
  let a (k : ℕ) := (perimeterAtom rule q γ m k).toReal * f (Real.log (arrivalRatio m k))
  let b (k : ℕ) := stepLaw q γ ((k : ℤ) - m) * (hUp k / hUp m - 1)
  have hb := hUp_compensator_hasSum hq hm
  have ha₀ : Summable (fun k : ℕ => (perimeterAtom rule q γ m k).toReal) := by
    have hh := shiftedPerimeterAtom_tsum hq rule (Nat.succPNat m)
    rw [← Equiv.pnatEquivNat.symm.tsum_eq] at hh
    apply ENNReal.summable_toReal
    simpa [shiftedPerimeterAtom] using hh.trans_ne ENNReal.one_ne_top
  have ha : Summable a := by
    apply ha₀.of_norm_bounded
    intro k
    dsimp only [a]
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hfB _)
  have he (k : ℕ) : stepLaw q γ ((k : ℤ) - m) * driftCompensand q γ rule m k = a k - 2 * b k := by
    dsimp only [driftCompensand, a, b]
    rw [toReal_perimeterAtom hq rule hm]
    unfold perimeterRatioWeight
    change _ = _ * truncatedLog (arrivalRatio m k) - _
    ring
  simp_rw [he]
  rw [(ha.hasSum.sub (hb.mul_left 2)).tsum_eq, sub_add_cancel,
    ← integral_indicator measurableSet_Icc]
  exact (integral_jumpLaw_eq_tsum hq rule hf hfB m).symm

/-- The compensated first moments converge in the cutoff convention of (A2). -/
theorem truncated_first_moment_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    Tendsto (fun n : ℕ+ => shiftedScale θ n *
      ∫ x in Icc (-1 : ℝ) 1, x ∂jumpLaw (perimeterKernel hq rule) n) atTop
      (𝓝 (perimeterDrift rule c θ)) := by
  let G (m : ℕ) (x : ℝ) := (m : ℝ) ^ (θ + 1) * stepLaw q γ ((ratioGrid m x : ℤ) - m) *
    driftCompensand q γ rule m (ratioGrid m x)
  let H (x : ℝ) := ratioJumpDensity rule c θ x * truncatedLog x -
    2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1)
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨B, hB, hbound⟩ := walkGrid_compensand_bound hq rule
  have hg (m : ℕ) : Measurable (G m) :=
    (measurable_of_countable (fun k : ℕ => (m : ℝ) ^ (θ + 1) * stepLaw q γ ((k : ℤ) - m) *
      driftCompensand q γ rule m k)).comp (measurable_ratioGrid m)
  have hi : IntegrableOn (fun x => B * gridEnvelope θ x) (Ioi 0) :=
    (integrableOn_gridEnvelope hq.2.2.2.1 hq.2.2.2.2.1).const_mul B
  have hdom (m : ℕ) (hm : 2 ≤ m) : ∀ᵐ x ∂μ, ‖G m x‖ ≤ B * gridEnvelope θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1] with x hx h1
    exact hbound m hm x hx h1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => G m x) atTop (𝓝 (H x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1, μ.ae_ne (1 / 2),
      μ.ae_ne (Real.exp (-1)), μ.ae_ne (Real.exp 1)] with x hx h1 hh hn hp
    exact tendsto_compensated_grid hq rule hx h1 hh hn hp
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun x => B * gridEnvelope θ x) (Eventually.of_forall fun m => (hg m).aestronglyMeasurable)
    ((eventually_ge_atTop (2 : ℕ)).mono hdom) hi hlim
  have ht := hDCT.add ((tendsto_stepLaw_negative_tail hq).const_mul 2)
  have hparam : Tendsto (fun n : ℕ+ => (n : ℕ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (b + 1))]
      with n hn
    omega
  apply (ht.comp hparam).congr'
  filter_upwards [hparam.eventually (eventually_ge_atTop 2)] with n hn
  let m := (n : ℕ) - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : Nat.succPNat m = n := by
    apply Subtype.ext
    change m + 1 = (n : ℕ)
    dsimp [m]
    have := n.pos
    omega
  let g (k : ℕ) := (m : ℝ) ^ (θ + 1) * stepLaw q γ ((k : ℤ) - m) * driftCompensand q γ rule m k
  have hg' : IntegrableOn (G m) (Ioi 0) := hi.mono' (hg m).aestronglyMeasurable (hdom m hn)
  have hI : (∫ x in Ioi (0 : ℝ), G m x) =
      (m : ℝ) ^ θ * ∑' k : ℕ, stepLaw q γ ((k : ℤ) - m) * driftCompensand q γ rule m k := by
    change (∫ x in Ioi (0 : ℝ), g ⌊(m : ℝ) * x⌋₊) = _
    rw [integral_grid_Ioi hmR g hg', ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [g]
    rw [Real.rpow_add hmR, Real.rpow_one]
    field_simp
  have hscale : shiftedScale θ (n : ℕ) = (m : ℝ) ^ θ := by
    have hc := congrArg PNat.val he
    change m + 1 = (n : ℕ) at hc
    rw [← hc, shiftedScale_succ θ hm]
  have hmoment := tsum_driftCompensand hq rule hm
  rw [he] at hmoment
  change (∫ x in Ioi (0 : ℝ), G m x) +
      2 * ((m : ℝ) ^ θ * ∑' j : ℕ, stepLaw q γ (Int.negSucc (m + j))) =
    shiftedScale θ (n : ℕ) * ∫ x in Icc (-1 : ℝ) 1, x ∂jumpLaw (perimeterKernel hq rule) n
  rw [hI, hscale, ← hmoment, mul_add, mul_left_comm ((m : ℝ) ^ θ) 2]

/-- Both moment conditions hold with the explicit compensated drift and no
Gaussian component. -/
theorem a2_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    A2 (perimeterKernel hq rule) (shiftedScale θ) (perimeterJumpMeasure rule c θ)
      (perimeterDrift rule c θ) 0 :=
  ⟨truncated_first_moment_perimeterKernel hq rule, by
    simpa using truncated_second_moment_perimeterKernel hq rule⟩

end GrowthFragmentationMartingales.P66
