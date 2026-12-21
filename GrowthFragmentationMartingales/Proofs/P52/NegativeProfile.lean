/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ProfileLimits
public import GrowthFragmentationMartingales.Proofs.P52.Symmetry

@[expose] public section

open Set Filter Topology

namespace GrowthFragmentationMartingales.P52

/-- The normalized negative-jump profile from the differentiated Beta convolution. -/
noncomputable def negativeBetaProfile (β γ h x : ℝ) : ℝ :=
  let c := β + h
  let a := c + γ
  let b := 1 - γ
  (c * betaProfile a b h x +
    (2 * c + 1 - β) * x * betaProfile (a + 1) b (h + 1) x +
    (h + 1) * x ^ 2 * betaProfile (a + 2) b (h + 2) x) /
      (c * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)))

/-- The normalized profile tends to one at the left endpoint. -/
theorem tendsto_negativeBetaProfile_zero {β γ h : ℝ}
    (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (negativeBetaProfile β γ h) (𝓝[>] 0) (𝓝 1) := by
  let c := β + h
  let a := c + γ
  let b := 1 - γ
  have hc : 0 < c := add_pos hβ hh.1
  have ha : 0 < a := add_pos hc hγ.1
  have hb : 0 < b := sub_pos.mpr hγ.2
  have hG : 0 < Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (add_pos ha hb))
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ := (tendsto_betaProfile_zero ha hb hh.1.le).const_mul c
  have h₁ := (ht.const_mul (2 * c + 1 - β)).mul
    (tendsto_betaProfile_zero (a := a + 1) (d := h + 1) (by linarith) hb (by linarith [hh.1]))
  have h₂ := ((ht.pow 2).const_mul (h + 1)).mul
    (tendsto_betaProfile_zero (a := a + 2) (d := h + 2) (by linarith) hb (by linarith [hh.1]))
  have H := ((h₀.add h₁).add h₂).div_const
    (c * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)))
  unfold negativeBetaProfile
  simpa only [c, a, b, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, div_self (mul_ne_zero hc.ne' hG.ne')] using H

private theorem scaled_betaProfile_fractional {a b d r x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ r * betaProfile a b d (1 - x) =
      x ^ (r + b - d) * betaProfile b a (a + b - d) (1 - x) := by
  rw [betaProfile_fractional (show 1 - x ∈ Ioo (0 : ℝ) 1 from
    ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩),
    sub_sub_cancel, ← mul_assoc, ← Real.rpow_add hx.1,
    show r + (b - d) = r + b - d by ring]

private theorem tendsto_negative_terms_one {β γ h : ℝ}
    (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    let a := β + h + γ
    let b := 1 - γ
    let r := 1 + γ + h
    Tendsto (fun x => x ^ r * betaProfile a b h (1 - x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => x ^ r * betaProfile (a + 1) b (h + 1) (1 - x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => x ^ r * betaProfile (a + 2) b (h + 2) (1 - x)) (𝓝[>] 0)
      (𝓝 (Real.Gamma b * Real.Gamma (1 + γ + h) / Real.Gamma (2 + h))) := by
  dsimp only
  have hb : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hpow (j : ℝ) :
      (fun x => x ^ (1 + γ + h) * betaProfile (β + h + γ + j) (1 - γ) (h + j) (1 - x)) =ᶠ[𝓝[>] 0]
        fun x => x ^ (2 - j) * betaProfile (1 - γ) (β + h + γ + j) (β + 1) (1 - x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [scaled_betaProfile_fractional hx,
      show 1 + γ + h + (1 - γ) - (h + j) = 2 - j by ring,
      show β + h + γ + j + (1 - γ) - (h + j) = β + 1 by ring]
  refine ⟨?_, ?_, ?_⟩
  · apply (tendsto_scaled_betaProfile_one_zero (m := 1) (d := β + 1) (r := 2)
      (b := β + h + γ) hb (by linarith [hγ.1, hh.1]) (by norm_num) (by linarith) (by norm_num)).congr'
    simpa only [add_zero, sub_zero] using (hpow 0).symm
  · apply (tendsto_scaled_betaProfile_one_zero (m := 0) (d := β + 1) (r := 1)
      (b := β + h + γ + 1) hb (by linarith [hγ.1, hh.1]) le_rfl (by linarith) zero_lt_one).congr'
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using (hpow 1).symm
  · have hm := tendsto_betaProfile_one (a := 1 - γ) (b := β + h + γ + 2) (d := β + 1)
      hb (by linarith [hγ.1, hh.1]) (by linarith)
    rw [show β + h + γ + 2 - (β + 1) = 1 + γ + h by ring,
      show 1 - γ + (1 + γ + h) = 2 + h by ring] at hm
    apply hm.congr'
    simpa only [sub_self, Real.rpow_zero, one_mul] using (hpow 2).symm

/-- The leading constant of the normalized negative-jump profile at the right endpoint. -/
theorem tendsto_negativeBetaProfile_one {β γ h : ℝ}
    (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x => x ^ (1 + γ + h) * negativeBetaProfile β γ h (1 - x)) (𝓝[>] 0)
      (𝓝 (Real.Gamma (β + h) * Real.Gamma (1 + γ + h) /
        (Real.Gamma (1 + h) * Real.Gamma (β + h + γ)))) := by
  let c := β + h
  let a := c + γ
  let b := 1 - γ
  let D := c * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))
  have hc : 0 < c := add_pos hβ hh.1
  have ha : 0 < a := add_pos hc hγ.1
  have hb : 0 < b := sub_pos.mpr hγ.2
  have ht : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hid.const_sub (1 : ℝ)
    simpa only [sub_zero, id_eq] using h
  obtain ⟨h₀, h₁, h₂⟩ := tendsto_negative_terms_one hβ hγ hh
  have h₀' := h₀.const_mul c
  have h₁' := (ht.const_mul (2 * c + 1 - β)).mul h₁
  have h₂' := ((ht.pow 2).const_mul (h + 1)).mul h₂
  have H := ((h₀'.add h₁').add h₂').div_const D
  simp only [mul_zero, zero_add, add_zero, one_pow, mul_one] at H
  have htarget :
      (h + 1) * (Real.Gamma b * Real.Gamma (1 + γ + h) / Real.Gamma (2 + h)) / D =
        Real.Gamma c * Real.Gamma (1 + γ + h) / (Real.Gamma (1 + h) * Real.Gamma a) := by
    have hd : 0 < h + 1 := by linarith [hh.1]
    have hΓ : Real.Gamma (2 + h) = (h + 1) * Real.Gamma (1 + h) := by
      rw [show 2 + h = (h + 1) + 1 by ring, Real.Gamma_add_one hd.ne', add_comm h 1]
    unfold D
    rw [show a + b = c + 1 by dsimp [a, b]; ring, Real.Gamma_add_one hc.ne', hΓ]
    field_simp [hc.ne', hd.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hc).ne',
      (Real.Gamma_pos_of_pos hb).ne', (Real.Gamma_pos_of_pos (show 0 < 1 + h by linarith)).ne']
  change Tendsto _ _ (𝓝 ((h + 1) *
    (Real.Gamma b * Real.Gamma (1 + γ + h) / Real.Gamma (2 + h)) / D)) at H
  rw [htarget] at H
  apply H.congr'
  filter_upwards with x
  dsimp only [negativeBetaProfile, D, a, b, c]
  ring

/-- Pointwise symmetry of the tilted negative-jump density forces β̂ = 1 and
the shift in Proposition 5.2 (prop:hyper). -/
theorem hyper_parameters_of_negativeBetaProfile_symmetry {β γ h w : ℝ}
    (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1,
      x ^ (β + h - 1 - w) * negativeBetaProfile β γ h x =
        (1 - x) ^ (β + h - 1 - w) * negativeBetaProfile β γ h (1 - x)) :
    β = 1 ∧ w = 1 + (γ + h) + h :=
  hyper_parameters_of_symmetric_profile hβ hγ.1 hh.1
    (tendsto_negativeBetaProfile_zero hβ hγ hh) (tendsto_negativeBetaProfile_one hβ hγ hh) hs

end GrowthFragmentationMartingales.P52
