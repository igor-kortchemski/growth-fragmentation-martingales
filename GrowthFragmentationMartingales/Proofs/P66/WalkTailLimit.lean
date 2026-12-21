/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.RatioGrid
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Measure

public section

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- Limit of the missing negative tail in the upper harmonic identity. -/
theorem tendsto_stepLaw_negative_tail {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ θ * ∑' j : ℕ, stepLaw q γ (Int.negSucc (m + j)))
      atTop (𝓝 ((c / Real.cos ((1 + θ) * Real.pi)) / θ)) := by
  let a := c / Real.cos ((1 + θ) * Real.pi)
  let r := -θ - 1
  let u (j : ℕ) := stepLaw q γ (Int.negSucc j)
  let G (m : ℕ) (x : ℝ) := (m : ℝ) ^ (θ + 1) * u (m + ratioGrid m x)
  have ht : 0 < θ := by linarith [hq.2.2.2.1]
  have hr : r < -1 := by dsimp [r]; linarith
  have he : u ~[atTop] fun j => a * (j : ℝ) ^ r := by
    apply (stepLaw_neg_equivalent hq).congr_left
    exact Eventually.of_forall fun j => by
      change stepLaw q γ (-(j : ℤ) - 1) = stepLaw q γ (Int.negSucc j)
      rw [show Int.negSucc j = -(j : ℤ) - 1 by omega]
  obtain ⟨C, hC, hbound⟩ := power_upper_bound he
  have hg (m : ℕ) : Measurable (G m) :=
    (measurable_of_countable (fun k : ℕ => (m : ℝ) ^ (θ + 1) * u (m + k))).comp
      (measurable_ratioGrid m)
  have hdom (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
      ‖G m x‖ ≤ C * 2 ^ (-r) * (1 + x) ^ r := by
    let j := m + ratioGrid m x
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hj : 0 < j := hm.trans_le (Nat.le_add_right _ _)
    have h₁ : (1 + x) / 2 ≤ (j : ℝ) / m := by
      have hh := Nat.lt_floor_add_one ((m : ℝ) * x)
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
      apply (le_div_iff₀ hmR).mpr
      dsimp [j]
      rw [Nat.cast_add]
      change (m : ℝ) * x < (ratioGrid m x : ℝ) + 1 at hh
      nlinarith [Nat.cast_nonneg (α := ℝ) (ratioGrid m x)]
    have hu : 0 ≤ u j := by
      have hγ := hq.2.2.1
      unfold u stepLaw
      split <;> positivity
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + x) / 2) h₁ (hr.le.trans (by norm_num))
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)] at hp
    change ‖(m : ℝ) ^ (θ + 1) * u j‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (m : ℝ) ^ (θ + 1) * (C * (j : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left (hbound j hj) (by positivity)
      _ = C * ((j : ℝ) / m) ^ r := by
        rw [Real.div_rpow (by positivity) hmR.le]
        have hh : r = -(θ + 1) := by dsimp [r]; ring
        rw [hh, Real.rpow_neg hmR.le, div_inv_eq_mul]
        ring
      _ ≤ C * ((1 + x) ^ r / (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hp hC.le
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hInt : IntegrableOn (fun x : ℝ => (1 + x) ^ r) (Ioi 0) := by
    have h := integrableOn_Ioi_rpow_of_lt hr (c := 1) zero_lt_one
    have hp := measurePreserving_add_left (volume : Measure ℝ) 1
    have heq : (fun x : ℝ => 1 + x) ⁻¹' Ioi 1 = Ioi 0 := by ext x; simp
    rw [← heq]
    exact (hp.integrableOn_comp_preimage (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding).mpr h
  have hlimit {x : ℝ} (hx : 0 < x) : Tendsto (fun m => G m x) atTop (𝓝 (a * (1 + x) ^ r)) := by
    have hfrac : Tendsto (fun m : ℕ => ((m + ratioGrid m x : ℕ) : ℝ) / m) atTop (𝓝 (1 + x)) := by
      apply ((tendsto_ratioGrid_div hx.le).const_add 1).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_add, add_div, div_self hmR.ne']
    have hidx : Tendsto (fun m : ℕ => m + ratioGrid m x) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun _ hb => hb.trans (Nat.le_add_right _ _)
    have hh := tendsto_rescaled_power he (by positivity : 0 < 1 + x) hidx hfrac
    simpa only [G, r, show -(-θ - 1) = θ + 1 by ring] using hh
  have hD := hInt.const_mul (C * (2 : ℝ) ^ (-r))
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun x => C * (2 : ℝ) ^ (-r) * (1 + x) ^ r)
    (Eventually.of_forall fun m => (hg m).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℕ)).mono fun m hm =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hdom m hm hx)
    hD ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hlimit hx)
  have htarget : (∫ x in Ioi (0 : ℝ), a * (1 + x) ^ r) = a / θ := by
    rw [integral_const_mul]
    have hp := measurePreserving_add_left (volume : Measure ℝ) 1
    have heq : (fun x : ℝ => 1 + x) ⁻¹' Ioi 1 = Ioi 0 := by ext x; simp
    have hh := hp.setIntegral_preimage_emb (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
      (fun x : ℝ => x ^ r) (Ioi 1)
    rw [heq, integral_Ioi_rpow_of_lt hr zero_lt_one] at hh
    rw [hh]
    dsimp [r]
    rw [Real.one_rpow, show -θ - 1 + 1 = -θ by ring, neg_div_neg_eq]
    rw [one_div, div_eq_mul_inv a θ]
  rw [htarget] at hDCT
  apply hDCT.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hi : IntegrableOn (G m) (Ioi 0) := hD.mono' (hg m).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hdom m hm hx)
  change (∫ x in Ioi (0 : ℝ), (m : ℝ) ^ (θ + 1) * u (m + ⌊(m : ℝ) * x⌋₊)) = _
  rw [integral_grid_Ioi hmR (fun j => (m : ℝ) ^ (θ + 1) * u (m + j)) hi,
    ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Real.rpow_add hmR, Real.rpow_one]
  field_simp
  rfl

end GrowthFragmentationMartingales.P66
