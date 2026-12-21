/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- Kernel of the limiting integral for the disk partition series. -/
noncomputable def stieltjesKernel (r x : ℝ) : ℝ := x ^ r / (1 + x)

theorem integrableOn_stieltjesKernel {r : ℝ} (hr : -1 < r) (hr' : r < 0) :
    IntegrableOn (stieltjesKernel r) (Ioi 0) := by
  have hp : r + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  apply (Real.integrableOn_rpowIntegrand₀₁_Ioi hp (x := 1) zero_le_one).congr_fun _ measurableSet_Ioi
  intro x hx
  change Real.rpowIntegrand₀₁ (r + 1) x 1 = _
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp hx.le zero_le_one,
    add_sub_cancel_right, mul_one, add_comm x 1]
  rfl

private theorem gridMap (s : ℝ) (hs : 0 < s) :
    (volume.restrict (Ici (0 : ℝ))).map (fun x : ℝ => ⌊s * x⌋₊) =
      ENNReal.ofReal s⁻¹ • (Measure.count : Measure ℕ) := by
  have hm : Measurable (fun x : ℝ => ⌊s * x⌋₊) :=
    (show Monotone (fun x : ℝ => ⌊s * x⌋₊) from
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hs.le)).measurable
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply hm (measurableSet_singleton k), Measure.restrict_apply
    (hm (measurableSet_singleton k)), Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have hset : (fun x : ℝ => ⌊s * x⌋₊) ⁻¹' {k} ∩ Ici 0 =
      Ico ((k : ℝ) / s) (((k : ℝ) + 1) / s) := by
    ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      have hh := (Nat.floor_eq_iff (mul_nonneg hs.le hx₀)).mp hx
      exact ⟨(div_le_iff₀ hs).mpr (by simpa [mul_comm] using hh.1),
        (lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hh.2)⟩
    · intro hx
      have hx₀ := (div_nonneg (Nat.cast_nonneg k) hs.le).trans hx.1
      refine ⟨(Nat.floor_eq_iff (mul_nonneg hs.le hx₀)).mpr ⟨?_, ?_⟩, hx₀⟩
      · simpa [mul_comm] using (div_le_iff₀ hs).mp hx.1
      · simpa [mul_comm] using (lt_div_iff₀ hs).mp hx.2
  rw [hset, Real.volume_Ico]
  congr 1
  field_simp
  ring

private theorem integral_grid_Ioi {s : ℝ} (hs : 0 < s) (g : ℕ → ℝ)
    (hg : IntegrableOn (fun x : ℝ => g ⌊s * x⌋₊) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), g ⌊s * x⌋₊) = s⁻¹ * ∑' k : ℕ, g k := by
  have heq : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (Ici 0) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici
  have hm : Measurable (fun x : ℝ => ⌊s * x⌋₊) :=
    (show Monotone (fun x : ℝ => ⌊s * x⌋₊) from
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hs.le)).measurable
  change Integrable _ (volume.restrict (Ioi (0 : ℝ))) at hg
  rw [heq] at hg ⊢
  have hgi := (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
    hm.aemeasurable).mpr hg
  rw [← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    integral_countable hgi, gridMap s hs]
  simp only [Measure.real, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
  rw [tsum_mul_left]

/-- The Stieltjes sums of a nonnegative sequence with a power-law point tail
converge after rescaling to the Stieltjes integral of that power law. -/
theorem tendsto_stieltjes_sum {u : ℕ → ℝ} {a r : ℝ}
    (hu : ∀ k, 0 ≤ u k) (h : u ~[atTop] fun k => a * (k : ℝ) ^ r)
    (hr : -1 < r) (hr' : r < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-r) *
      ∑' k : ℕ, u (k + 1) / ((n : ℝ) + k + 1)) atTop
      (𝓝 (a * ∫ x in Ioi (0 : ℝ), stieltjesKernel r x)) := by
  let G (n k : ℕ) := (n : ℝ) ^ (-r) * u (k + 1) / (1 + ((k + 1 : ℕ) : ℝ) / n)
  obtain ⟨C, hC, hbound⟩ := power_upper_bound h
  have hg (n : ℕ) : Measurable (fun x : ℝ => G n ⌊(n : ℝ) * x⌋₊) :=
    (measurable_of_countable (G n)).comp
      (show Monotone (fun x : ℝ => ⌊(n : ℝ) * x⌋₊) from
        fun _ _ hxy => Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))).measurable
  have hmono : AntitoneOn (stieltjesKernel r) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    unfold stieltjesKernel
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos hx hxy hr'.le)
      (by positivity) (by linarith)
  have heq (n k : ℕ) (hn : 0 < n) :
      G n k = (u (k + 1) / ((k + 1 : ℕ) : ℝ) ^ r) *
        stieltjesKernel r (((k + 1 : ℕ) : ℝ) / n) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    unfold G stieltjesKernel
    rw [Real.div_rpow hk.le hn'.le, Real.rpow_neg hn'.le]
    field_simp [(Real.rpow_pos_of_pos hn' r).ne', (Real.rpow_pos_of_pos hk r).ne']
  have hdom (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Ioi 0) :
      ‖G n ⌊(n : ℝ) * x⌋₊‖ ≤ C * stieltjesKernel r x := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let k := ⌊(n : ℝ) * x⌋₊
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hf : x ≤ ((k + 1 : ℕ) : ℝ) / n := by
      apply (le_div_iff₀ hn').mpr
      simpa only [k, mul_comm, Nat.cast_add, Nat.cast_one] using
        (Nat.lt_floor_add_one ((n : ℝ) * x)).le
    have hu' : u (k + 1) / ((k + 1 : ℕ) : ℝ) ^ r ≤ C :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hk _)).mpr (hbound _ (by omega))
    rw [heq n k hn, Real.norm_of_nonneg (by unfold stieltjesKernel; positivity [hu (k + 1)])]
    exact mul_le_mul hu' (hmono hx (div_pos hk hn') hf)
      (by unfold stieltjesKernel; positivity) hC.le
  have hnorm : Tendsto (fun k : ℕ => u k / (k : ℝ) ^ r) atTop (𝓝 a) := by
    apply (h.div (IsEquivalent.refl (u := fun k : ℕ => (k : ℝ) ^ r))).symm.tendsto_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hk) r).ne').symm
  have hlim {x : ℝ} (hx : x ∈ Ioi 0) :
      Tendsto (fun n : ℕ => G n ⌊(n : ℝ) * x⌋₊) atTop (𝓝 (a * stieltjesKernel r x)) := by
    have ht : Tendsto (fun n : ℕ => ⌊(n : ℝ) * x⌋₊) atTop atTop :=
      (tendsto_nat_floor_mul_atTop x hx).congr (fun n : ℕ => by rw [mul_comm x])
    have hfrac : Tendsto (fun n : ℕ => (⌊(n : ℝ) * x⌋₊ : ℝ) / n) atTop (𝓝 x) :=
      ((tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop).congr
        (fun n : ℕ => by
          change (⌊x * (n : ℝ)⌋₊ : ℝ) / n = _
          rw [mul_comm x])
    have hfrac' : Tendsto (fun n : ℕ => ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 x) := by
      have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using hfrac.add hi
    have hx' : 0 < x := hx
    have hc : ContinuousAt (stieltjesKernel r) x := by
      unfold stieltjesKernel
      exact (continuousAt_id.rpow_const (Or.inl hx.ne')).div (by fun_prop) (by linarith)
    apply (((hnorm.comp ((tendsto_add_atTop_nat 1).comp ht))).mul (hc.tendsto.comp hfrac')).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (heq n _ hn).symm
  have hD : IntegrableOn (fun x => C * stieltjesKernel r x) (Ioi 0) :=
    (integrableOn_stieltjesKernel hr hr').const_mul C
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun x => C * stieltjesKernel r x) (Eventually.of_forall fun n => (hg n).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hdom n hn hx)
    hD ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hlim hx)
  rw [integral_const_mul] at hDCT
  apply hDCT.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : IntegrableOn (fun x : ℝ => G n ⌊(n : ℝ) * x⌋₊) (Ioi 0) :=
    hD.mono' (hg n).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hdom n hn hx)
  change (∫ x in Ioi (0 : ℝ), G n ⌊(n : ℝ) * x⌋₊) = _
  rw [integral_grid_Ioi hn' (G n) hi, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp only [G]
  push_cast
  field_simp [hn'.ne']
  ring

end GrowthFragmentationMartingales.P66
