/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Instances.ENNReal.Lemmas

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P52

@[expose] noncomputable def powerMoment (q : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (y ^ q) ∂ν

private theorem lintegral_time_Ici (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ici (0 : ℝ), f t) = ⨆ n : ℕ, ∫⁻ t in Icc (0 : ℝ) n, f t := by
  let A (n : ℕ) := Icc (0 : ℝ) (n : ℝ)
  have he : (⋃ n, A n) = Ici 0 := by
    ext x
    simp only [A, mem_iUnion, mem_Icc, mem_Ici]
    constructor
    · exact fun ⟨_, hx, _⟩ => hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, hn⟩
  rw [← he, setLIntegral_iUnion_of_directed f
    (show Monotone A from fun _ _ h => Icc_subset_Icc_right (Nat.cast_le.mpr h)).directed_le]

private theorem powerMoment_le_low_add_high {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {q v θ R : ℝ} (hθ : 0 < θ) (hv : q < v) (hR : 0 < R) :
    powerMoment q ν ≤ ENNReal.ofReal (R ^ θ) * powerMoment (q - θ) ν +
      ENNReal.ofReal (R ^ (q - v)) * powerMoment v ν := by
  let F (y : ℝ) := ENNReal.ofReal (R ^ θ) * ENNReal.ofReal (y ^ (q - θ))
  let G (y : ℝ) := ENNReal.ofReal (R ^ (q - v)) * ENNReal.ofReal (y ^ v)
  have hF : Measurable F := measurable_const.mul ((measurable_id.pow_const _).ennreal_ofReal)
  have hG : Measurable G := measurable_const.mul ((measurable_id.pow_const _).ennreal_ofReal)
  unfold powerMoment
  have hqM : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ (q - θ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hvM : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ v)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_const_mul _ hqM, ← lintegral_const_mul _ hvM]
  change (∫⁻ y, ENNReal.ofReal (y ^ q) ∂ν) ≤ (∫⁻ y, F y ∂ν) + ∫⁻ y, G y ∂ν
  rw [← lintegral_add_left hF G]
  apply lintegral_mono_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with y hy
  have hy₀ : 0 < y := not_le.mp hy
  by_cases hyR : y ≤ R
  · apply le_trans _ le_self_add
    unfold F
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      y ^ q = y ^ θ * y ^ (q - θ) := by rw [← Real.rpow_add hy₀]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy₀.le hyR hθ.le)
        (Real.rpow_nonneg hy₀.le _)
  · apply le_trans _ le_add_self
    unfold G
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      y ^ q = y ^ (q - v) * y ^ v := by rw [← Real.rpow_add hy₀]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge hyR) (by linarith)) (Real.rpow_nonneg hy₀.le _)

/-- The infinite-time occupation moment follows from the stopped power balance
and a uniform bound at a strictly higher power. The tail bound forces the
terminal moment to vanish in the balance. -/
theorem power_occupation_of_stopped_balance {K : ℝ≥0 → Measure ℝ} {a q v θ : ℝ}
    (ha : 0 < a) (hv : q < v) (hθ : 0 < θ) (hK : ∀ t, K t (Iic 0) = 0)
    (hbound : ∀ t : ℝ≥0, powerMoment v (K t) ≤ 1)
    (hbalance : ∀ T : ℝ≥0, powerMoment q (K T) + ENNReal.ofReal a *
      (∫⁻ t in Icc (0 : ℝ) (T : ℝ), powerMoment (q - θ) (K t.toNNReal)) = 1) :
    (∫⁻ t in Ici (0 : ℝ), powerMoment (q - θ) (K t.toNNReal)) = ENNReal.ofReal (1 / a) := by
  let A := ENNReal.ofReal a
  let N (t : ℝ) := powerMoment (q - θ) (K t.toNNReal)
  let U := ∫⁻ t in Ici (0 : ℝ), N t
  have hA₀ : A ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hA₁ : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hUle : A * U ≤ 1 := by
    unfold U
    rw [lintegral_time_Ici, ENNReal.mul_iSup]
    apply iSup_le
    intro n
    have hh := hbalance (n : ℝ≥0)
    rw [NNReal.coe_natCast] at hh
    exact (le_add_self : A * (∫⁻ t in Icc (0 : ℝ) n, N t) ≤ _).trans_eq hh
  have hU : A * U = 1 := by
    by_contra hn
    have hlt : A * U < 1 := lt_of_le_of_ne hUle hn
    let d : ℝ≥0∞ := (1 - A * U)
    have hd : 0 < d := tsub_pos_of_lt hlt
    have hd₁ : d ≤ 1 := tsub_le_self
    have hdtop : d ≠ ⊤ := ne_of_lt (hd₁.trans_lt ENNReal.one_lt_top)
    have hdle (t : ℝ≥0) : d ≤ powerMoment q (K t) := by
      apply tsub_le_iff_right.mpr
      rw [← hbalance t]
      apply add_le_add_right
      gcongr
      exact lintegral_mono_set Icc_subset_Ici_self
    have hdreal : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hdtop
    have hsmall : ∀ᶠ R : ℝ in atTop, R ^ (q - v) < d.toReal / 2 := by
      have hh := tendsto_rpow_neg_atTop (sub_pos.mpr hv)
      rw [show -(v - q) = q - v by ring] at hh
      exact hh.eventually (gt_mem_nhds (half_pos hdreal))
    obtain ⟨R, hR, hRv⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
    let D : ℝ≥0∞ := ENNReal.ofReal (R ^ θ)
    let E : ℝ≥0∞ := ENNReal.ofReal (d.toReal / 2)
    have hE : E < d := by
      rw [← ENNReal.ofReal_toReal hdtop, ENNReal.ofReal_lt_ofReal_iff hdreal]
      linarith
    have hD₀ : D ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR θ)).ne'
    have hD₁ : D ≠ ⊤ := ENNReal.ofReal_ne_top
    have hN (t : ℝ) : (d - E) / D ≤ N t := by
      apply (ENNReal.div_le_iff_le_mul (.inl hD₀) (.inl hD₁)).mpr
      rw [mul_comm]
      apply tsub_le_iff_right.mpr
      calc
        d ≤ powerMoment q (K t.toNNReal) := hdle _
        _ ≤ D * N t + ENNReal.ofReal (R ^ (q - v)) * powerMoment v (K t.toNNReal) :=
          powerMoment_le_low_add_high (hK _) hθ hv hR
        _ ≤ D * N t + E := by
          apply add_le_add_right
          exact (mul_le_of_le_one_right' (hbound _)).trans (ENNReal.ofReal_le_ofReal hRv.le)
    have hUtop : U = ⊤ := by
      have hh := lintegral_mono (μ := volume.restrict (Ici (0 : ℝ))) hN
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici,
        ENNReal.mul_top (ENNReal.div_ne_zero.mpr ⟨(tsub_pos_of_lt hE).ne', hD₁⟩)] at hh
      exact top_le_iff.mp hh
    exact (not_le_of_gt ENNReal.one_lt_top) (by simpa only [hUtop, ENNReal.mul_top hA₀] using hUle)
  change U = _
  calc
    U = A⁻¹ * (A * U) := (ENNReal.inv_mul_cancel_left hA₀ hA₁).symm
    _ = ENNReal.ofReal (1 / a) := by
      rw [hU, mul_one, show A = ENNReal.ofReal a from rfl, ← ENNReal.ofReal_inv_of_pos ha, one_div]

end GrowthFragmentationMartingales.P52
