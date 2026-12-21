/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.EndpointDensity
public import GrowthFragmentationMartingales.Proofs.T68.WalkMoments

public section

open Filter
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68

private noncomputable def diskMix (q : ℕ → ℝ≥0) (γ : ℝ) (l : ℕ) : ℝ :=
  stepLaw q γ (Int.negSucc l) / hDown l

private theorem diskMix_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (l : ℕ) :
    diskMix q γ l = ∑' j : ℕ, (((j : ℝ) + 1) *
      offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2) *
        ((j : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + j + 1))) := by
  rw [diskMix, negative_eq_kernel hq, ← tsum_div_const]
  apply tsum_congr
  intro j
  rw [kernel_eq]
  field_simp [(N12.hDown_pos l).ne']

private theorem diskMix_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (l : ℕ) :
    0 < diskMix q γ l := by
  have hw : 0 < (partWfull q l).toReal := by
    cases l with
    | zero => simp [partWfull]
    | succ l =>
      have hh := N12.partWpos hq (Nat.succ_pos l)
      exact ENNReal.toReal_pos hh.ne' (N12.partWfinite hq (Nat.succ_pos l)).ne
  unfold diskMix stepLaw
  have hn : ¬ (0 : ℤ) ≤ Int.negSucc l := by omega
  have he : (-1 - Int.negSucc l).toNat = l := by omega
  rw [ite_eq_right hn, he]
  exact div_pos (mul_pos (mul_pos (by norm_num) hw) (zpow_pos hq.2.2.1 _)) (N12.hDown_pos l)

private theorem term_ratio_bound (l m j : ℕ) :
    (j : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + j + 1)) ≤
      (max 1 (((l : ℝ) + 1) / ((m : ℝ) + 1))) ^ 2 *
        ((j : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + j + 1))) := by
  let R := max 1 (((l : ℝ) + 1) / ((m : ℝ) + 1))
  have hR : 1 ≤ R := le_max_left ..
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hl : 0 < (l : ℝ) + 1 := by positivity
  have ha : (l : ℝ) + 1 ≤ R * ((m : ℝ) + 1) :=
    (div_le_iff₀ hm).mp (le_max_right ..)
  have hb : (l : ℝ) + j + 1 ≤ R * ((m : ℝ) + j + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) j)]
  have hprod := mul_le_mul ha hb (show 0 ≤ (l : ℝ) + j + 1 by positivity)
    (mul_nonneg hR0 hm.le)
  change _ ≤ R ^ 2 * _
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) j)]

private theorem diskMix_summable {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (l : ℕ) :
    Summable (fun j : ℕ => (((j : ℝ) + 1) *
      offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2) *
        ((j : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + j + 1)))) := by
  let a (j : ℕ) := ((j : ℝ) + 1) * offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2
  have ha (j : ℕ) : 0 ≤ a j := by unfold a offspringProb; positivity
  have hs : Summable a := ((mean_succ _ (P61.mobileOffspring_critical hq)).div_const _).summable
  let b (j : ℕ) := (j : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + j + 1))
  have hb (j : ℕ) : 0 ≤ b j := by unfold b; positivity
  have hb' (j : ℕ) : b j ≤ 1 := by
    unfold b
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) j]
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (hb j))
    (fun j => mul_le_of_le_one_right (ha j) (hb' j)) hs

private theorem diskMix_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (l m : ℕ) :
    diskMix q γ m ≤ (max 1 (((l : ℝ) + 1) / ((m : ℝ) + 1))) ^ 2 * diskMix q γ l := by
  rw [diskMix_eq hq m, diskMix_eq hq l, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (diskMix_summable hq m) ((diskMix_summable hq l).mul_left _)
  intro j
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (term_ratio_bound l m j) (by unfold offspringProb; positivity)

private theorem tendsto_succ_ratio {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => ((k p : ℝ) + 1) / ((p : ℝ) + 1)) atTop (𝓝 1) := by
  have hi := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have H := (hk.add hi).div (hi.const_add 1) (by norm_num)
  simp only [add_zero, one_div, inv_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  change ((k p : ℝ) / p + (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹) = _
  field_simp [hp'.ne']

/-- The ordinary disk density has unit endpoint ratio on relative perimeter
windows, by comparing the positive rational kernels in the disk formula. -/
theorem tendsto_partWfull_endpoint_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k : ℕ → ℕ}
    (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => (partWfull q (k p)).toReal * γ ^ (k p) /
      ((partWfull q p).toReal * γ ^ p)) atTop (𝓝 1) := by
  let r (p : ℕ) := ((k p : ℝ) + 1) / ((p : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 1) := tendsto_succ_ratio hk
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl : Tendsto (fun p => ((max 1 (r p)) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using (((hconst.max hr).pow 2).inv₀ (by norm_num))
  have hu : Tendsto (fun p => (max 1 (r p)⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (hconst.max (hr.inv₀ one_ne_zero)).pow 2
  have hm : Tendsto (fun p => diskMix q γ (k p) / diskMix q γ p) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro p
      have hp := diskMix_pos hq p
      have hR : 0 < (max 1 (r p)) ^ 2 := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
      change ((max 1 (r p)) ^ 2)⁻¹ ≤ diskMix q γ (k p) / diskMix q γ p
      rw [inv_eq_one_div, div_le_div_iff₀ hR hp]
      simpa only [one_mul, mul_comm, r] using diskMix_le hq (k p) p
    · intro p
      apply (div_le_iff₀ (diskMix_pos hq p)).mpr
      simpa only [r, inv_div] using diskMix_le hq p (k p)
  have H := hm.mul (tendsto_hDown_endpoint_ratio hk)
  simp only [mul_one] at H
  apply H.congr
  intro p
  have hh (l : ℕ) : stepLaw q γ (Int.negSucc l) =
      2 * γ * ((partWfull q l).toReal * γ ^ l) := by
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc l := by omega
    have hidx : (-1 - Int.negSucc l).toNat = l := by omega
    have hexp : -(Int.negSucc l) = ((l + 1 : ℕ) : ℤ) := by omega
    simp only [stepLaw, ite_eq_right hneg, hidx, hexp, zpow_natCast, pow_succ]
    ring
  unfold diskMix
  rw [hh, hh]
  have hn : (partWfull q p).toReal ≠ 0 := by
    intro hz
    have H := diskMix_pos hq p
    rw [diskMix, hh, hz, zero_mul, mul_zero, zero_div] at H
    exact (lt_irrefl 0) H
  field_simp [(N12.hDown_pos p).ne', (N12.hDown_pos (k p)).ne', hq.2.2.1.ne', hn]

end GrowthFragmentationMartingales.T68
