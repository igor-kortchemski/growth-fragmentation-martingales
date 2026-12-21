/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableReduction
public import Mathlib.Data.Fin.VecNotation

public section

open MeasureTheory Set BigOperators

namespace GrowthFragmentationMartingales.P52

theorem compensated_beta_three {a c b : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : -2 < b) (hb₀ : b ≠ 0) (hb₁ : b ≠ -1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) *
        ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) +
          (c - a) * (1 - t) ^ c) =
      Real.Gamma b * (Real.Gamma a / Real.Gamma (b + a) +
        (a - c - 1) * Real.Gamma c / Real.Gamma (b + c) +
        (c - a) * Real.Gamma (c + 1) / Real.Gamma (b + (c + 1))) := by
  let aa : Fin 3 → ℝ := ![a, c, c + 1]
  let cc : Fin 3 → ℝ := ![1, a - c - 1, c - a]
  have hpos : ∀ i ∈ Finset.univ, 0 < aa i := by
    intro i _
    fin_cases i <;> simp [aa] <;> linarith
  have h₀ : ∑ i, cc i = 0 := by
    simp [cc, Fin.sum_univ_succ]
    ring
  have h₁ : ∑ i, cc i * (aa i - 1) = 0 := by
    simp [cc, aa, Fin.sum_univ_succ]
    ring
  have h := KappaTheta.integral_compensated_beta Finset.univ aa cc hpos h₀ h₁ hb hb₀ hb₁
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, aa, cc, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul, add_sub_cancel_right] at h
  simpa only [add_assoc, div_eq_mul_inv] using h

theorem integrableOn_compensated_beta_three {a c b : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : -2 < b) :
    IntegrableOn (fun t => t ^ (b - 1) *
      ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) +
        (c - a) * (1 - t) ^ c)) (Ioo (0 : ℝ) 1) := by
  let aa : Fin 3 → ℝ := ![a, c, c + 1]
  let cc : Fin 3 → ℝ := ![1, a - c - 1, c - a]
  have hpos : ∀ i ∈ Finset.univ, 0 < aa i := by
    intro i _
    fin_cases i <;> simp [aa] <;> linarith
  have h₀ : ∑ i, cc i = 0 := by
    simp [cc, Fin.sum_univ_succ]
    ring
  have h₁ : ∑ i, cc i * (aa i - 1) = 0 := by
    simp [cc, aa, Fin.sum_univ_succ]
    ring
  have h := KappaTheta.integrableOn_compensated_beta Finset.univ aa cc hpos h₀ h₁ hb
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, aa, cc, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul, add_sub_cancel_right, add_assoc] using h

/-- Subtracting the constant at the singular endpoint continues a difference of Beta
integrals to the strip `-1 < b < 0`. -/
theorem integral_beta_sub {a c b : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb₁ : -1 < b) (hb₀ : b < 0) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * ((1 - t) ^ (a - 1) - (1 - t) ^ (c - 1)) =
      KappaTheta.gammaBeta a b - KappaTheta.gammaBeta c b := by
  let T (t : ℝ) := t ^ (b - 1) *
    ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) + (c - a) * (1 - t) ^ c)
  let R (t : ℝ) := t ^ ((b + 1) - 1) * (1 - t) ^ (c - 1)
  have hT : IntegrableOn T (Ioo 0 1) :=
    integrableOn_compensated_beta_three ha hc (by linarith)
  have hR : IntegrableOn R (Ioo 0 1) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (u := ((b + 1 : ℝ) : ℂ)) (v := (c : ℂ))
        (by simp; linarith) (by simpa using hc))
    refine hi.re.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    dsimp only [R]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), ← Complex.ofReal_mul]
    rfl
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      t ^ (b - 1) * ((1 - t) ^ (a - 1) - (1 - t) ^ (c - 1)) = T t + (c - a) * R t := by
    dsimp only [T, R]
    rw [show (1 - t) ^ c = (1 - t) ^ (c - 1) * (1 - t) by
      conv_rhs => arg 2; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add (sub_pos.mpr ht.2)]
      congr 1
      ring,
      show t ^ (b + 1 - 1) = t ^ (b - 1) * t by
        conv_rhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]
        congr 1
        ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add hT (hR.const_mul _),
    integral_const_mul]
  dsimp only [T, R]
  rw [compensated_beta_three ha hc (by linarith) hb₀.ne (by linarith),
    KappaTheta.integral_beta_rpow (by linarith : 0 < b + 1) hc,
    KappaTheta.gammaBeta, KappaTheta.gammaBeta,
    Real.Gamma_add_one hc.ne', Real.Gamma_add_one hb₀.ne,
    show b + (c + 1) = b + 1 + c by ring, add_comm b a, add_comm b c]
  have hrec (x : ℝ) : (Real.Gamma x)⁻¹ = x * (Real.Gamma (x + 1))⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [← Complex.ofReal_add, ← Complex.ofReal_one, Complex.Gamma_ofReal] using
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x : ℂ)
  simp only [div_eq_mul_inv]
  rw [show b + 1 + c = c + b + 1 by ring, hrec (c + b)]
  ring

/-- The positive-jump integral on a power after full linear compensation, for 1 < θ < 2. -/
theorem integral_stable_power_positive {θ u : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (hu : u < θ) :
    ∫ x in Ioi (1 : ℝ), (x ^ u - 1 - u * (x - 1)) * (x - 1) ^ (-θ - 1) =
      KappaTheta.gammaBeta (θ - u) (-θ) := by
  rw [KappaTheta.integral_Ioi_one_inv]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-θ - 1) *
        (t ^ (θ - u - 1) + (u - 1) * t ^ (θ - 1) - u * t ^ (θ - 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.1.ne'],
        Real.div_rpow (sub_nonneg.mpr ht.2.le) ht.1.le, Real.inv_rpow ht.1.le,
        ← Real.rpow_two (t⁻¹), Real.inv_rpow ht.1.le,
        ← Real.rpow_neg ht.1.le, ← Real.rpow_neg ht.1.le]
      have h₁ : t ^ (θ - u - 1) = t ^ (-2 : ℝ) * t ^ (-u) / t ^ (-θ - 1) := by
        rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]
        congr 1
        ring
      have h₂ : t ^ (θ - 1) = t ^ (-2 : ℝ) / t ^ (-θ - 1) := by
        rw [← Real.rpow_sub ht.1]
        congr 1
        ring
      have h₃ : t ^ (θ - 2) = t ^ (θ - 1) * t⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]
        congr 1
        ring
      rw [h₁, h₃, h₂]
      field_simp [ht.1.ne']
      ring
    _ = ∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) *
        ((1 - t) ^ (θ - u - 1) + (u - 1) * (1 - t) ^ (θ - 1) -
          u * (1 - t) ^ (θ - 2)) := by
      have he := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => (1 - t) ^ (-θ - 1) *
          (t ^ (θ - u - 1) + (u - 1) * t ^ (θ - 1) - u * t ^ (θ - 2))) (a := 0) (b := 1) 1
      simpa only [sub_self, sub_zero, sub_sub_cancel, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo] using he.symm
    _ = _ := by
      have h := compensated_beta_three (a := θ - u) (c := θ - 1) (b := -θ)
        (sub_pos.mpr hu) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show θ - u - (θ - 1) - 1 = -u by ring,
        show θ - 1 - (θ - u) = u - 1 by ring, show θ - 1 + 1 = θ by ring,
        show -θ + (θ - 1) = -1 by ring, neg_add_cancel,
        Real.Gamma_zero, show Real.Gamma (-1) = 0 by simpa using Real.Gamma_neg_nat_eq_zero 1,
        div_zero, div_zero, add_zero, add_zero] at h
      rw [KappaTheta.gammaBeta, add_comm (θ - u) (-θ)]
      have hp (t : ℝ) :
          (1 - t) ^ (θ - u - 1) + (u - 1) * (1 - t) ^ (θ - 1) - u * (1 - t) ^ (θ - 2) =
            (1 - t) ^ (θ - u - 1) + -u * (1 - t) ^ (θ - 1 - 1) +
              (u - 1) * (1 - t) ^ (θ - 1) := by
        rw [show θ - 1 - 1 = θ - 2 by ring]
        ring
      simp_rw [hp]
      rw [h, div_eq_mul_inv, ← mul_assoc, mul_comm (Real.Gamma (-θ))]

/-- Stable negative jumps remaining positive, with subtraction of the linear term. -/
@[expose] noncomputable def stableNegativeBeta (θ u t : ℝ) : ℝ :=
  t ^ (-θ - 1) * ((1 - t) ^ u - 1 + u * t)

theorem integral_stableNegativeBeta {θ u : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hθ₁ : θ ≠ 1) (hu : -1 < u) :
    (∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta θ u t) - 1 / θ =
      KappaTheta.gammaBeta (1 + u) (-θ) + u / (1 - θ) := by
  have h := compensated_beta_three (a := 1 + u) (c := 1) (b := -θ) (by linarith)
    zero_lt_one (by linarith) (by linarith) (by simpa using hθ₁)
  have he : (∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta θ u t) =
      Real.Gamma (-θ) * (Real.Gamma (1 + u) / Real.Gamma (-θ + (1 + u)) +
        (u - 1) / Real.Gamma (1 - θ) - u / Real.Gamma (2 - θ)) := by
    convert h using 1
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      simp only [stableNegativeBeta, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      ring
    · rw [show 1 + u - 1 - 1 = u - 1 by ring, show 1 - (1 + u) = -u by ring,
        show -θ + 1 = 1 - θ by ring, show -θ + (1 + 1) = 2 - θ by ring,
        Real.Gamma_one, show Real.Gamma (1 + 1) = 1 by norm_num [Real.Gamma_add_one]]
      ring
  rw [he, KappaTheta.gammaBeta, add_comm (1 + u) (-θ)]
  have hg₁ : Real.Gamma (1 - θ) = -θ * Real.Gamma (-θ) := by
    rw [show 1 - θ = -θ + 1 by ring, Real.Gamma_add_one (by linarith : -θ ≠ 0)]
  have hg₂ : Real.Gamma (2 - θ) = (1 - θ) * Real.Gamma (1 - θ) := by
    rw [show 2 - θ = (1 - θ) + 1 by ring, Real.Gamma_add_one (by exact sub_ne_zero.mpr hθ₁.symm : 1 - θ ≠ 0)]
  have hg₀ : Real.Gamma (-θ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hg₁
    rw [hg₁, mul_zero] at hg₂
    exact (Real.Gamma_pos_of_pos (sub_pos.mpr hθ₂)).ne' hg₂
  rw [hg₂, hg₁]
  field_simp [hg₀, hθ.ne', sub_ne_zero.mpr hθ₁.symm]
  ring

/-- The sum of the negative-jump integral for jumps staying positive and its exit tail. -/
theorem integral_stable_power_negative {θ u : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (hu : -1 < u) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) * ((1 - t) ^ u - 1 + u * t)) +
      (-1 / θ + u / (θ - 1)) = KappaTheta.gammaBeta (1 + u) (-θ) := by
  have he := integral_stableNegativeBeta (θ := θ) (u := u) (by linarith) hθ₂ hθ₁.ne' hu
  dsimp only [stableNegativeBeta] at he
  rw [show (1 - θ) = -(θ - 1) by ring, div_neg] at he
  rw [neg_div]
  linarith

/-- The exit tail for the negative stable jumps under full linear compensation. -/
theorem integral_stable_power_exit {θ u : ℝ} (hθ : 1 < θ) :
    ∫ t in Ioi (1 : ℝ), (-1 + u * t) * t ^ (-θ - 1) = -1 / θ + u / (θ - 1) := by
  have hn : -θ - 1 < -1 := by linarith
  have hn' : -θ < -1 := by linarith
  have he (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      (-1 + u * t) * t ^ (-θ - 1) = -t ^ (-θ - 1) + u * t ^ (-θ) := by
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have he : t * t ^ (-θ - 1) = t ^ (-θ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht₀, show 1 + (-θ - 1) = -θ by ring]
    rw [add_mul, mul_assoc u, he]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add]
  · rw [integral_neg, integral_const_mul, integral_Ioi_rpow_of_lt hn zero_lt_one,
      integral_Ioi_rpow_of_lt hn' zero_lt_one]
    rw [Real.one_rpow, Real.one_rpow, show -θ - 1 + 1 = -θ by ring,
      show -θ + 1 = -(θ - 1) by ring, div_neg, div_neg, neg_neg]
    ring
  · exact (integrableOn_Ioi_rpow_of_lt hn zero_lt_one).neg
  · exact (integrableOn_Ioi_rpow_of_lt hn' zero_lt_one).const_mul u

/-- Reflection combines the positive and negative power integrals of the stable jump
kernel. The exponent u is allowed to be negative provided the value at the lower
end of the killed kernel is integrable. -/
theorem stable_power_gamma {θ h u : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1)
    (hu₀ : -1 < u) (huθ : u < θ) :
    KappaTheta.densityConstant θ *
      (Real.sin (Real.pi * (θ - h)) * KappaTheta.gammaBeta (θ - u) (-θ) +
        Real.sin (Real.pi * h) * KappaTheta.gammaBeta (1 + u) (-θ)) =
      Real.sin (Real.pi * (u - h)) / Real.pi *
        Real.Gamma (θ - u) * Real.Gamma (1 + u) := by
  have hΓ₁ : Real.Gamma (1 - (-u)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (1 - (1 + u - θ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp only [KappaTheta.gammaBeta, show θ - u + -θ = -u by ring,
    show 1 + u + -θ = 1 + u - θ by ring]
  rw [inv_gamma_reflect hΓ₁, inv_gamma_reflect hΓ₂,
    show 1 - (-u) = 1 + u by ring, show 1 - (1 + u - θ) = θ - u by ring,
    mul_neg, Real.sin_neg, show Real.pi * (1 + u - θ) = Real.pi - Real.pi * (θ - u) by ring,
    Real.sin_pi_sub]
  have htrig (a b d : ℝ) :
      Real.sin (a - d) * Real.sin b - Real.sin d * Real.sin (a - b) =
        Real.sin a * Real.sin (b - d) := by
    simp only [Real.sin_sub]
    ring
  calc
    _ = -(KappaTheta.densityConstant θ * Real.Gamma (-θ)) *
        (Real.sin (Real.pi * (θ - h)) * Real.sin (Real.pi * u) -
          Real.sin (Real.pi * h) * Real.sin (Real.pi * (θ - u))) / Real.pi *
        Real.Gamma (θ - u) * Real.Gamma (1 + u) := by ring
    _ = _ := by
      rw [densityConstant_mul_gamma_neg hθ₀ hθ₂ hθ₁, neg_neg,
        show Real.pi * (θ - h) = Real.pi * θ - Real.pi * h by ring,
        show Real.pi * (θ - u) = Real.pi * θ - Real.pi * u by ring, htrig,
        show Real.pi * u - Real.pi * h = Real.pi * (u - h) by ring]
      have hsin := sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁
      rw [← mul_assoc, inv_mul_cancel₀ hsin, one_mul]

/-- The compensated power integrals of the positive and negative stable jump kernels
at unit size. The negative-jump tail includes the jump to the cemetery. -/
noncomputable def stablePowerIntegral (θ h u : ℝ) : ℝ :=
  KappaTheta.densityConstant θ *
    (Real.sin (Real.pi * (θ - h)) *
      (∫ x in Ioi (1 : ℝ), (x ^ u - 1 - u * (x - 1)) * (x - 1) ^ (-θ - 1)) +
      Real.sin (Real.pi * h) *
        ((∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) * ((1 - t) ^ u - 1 + u * t)) +
          (∫ t in Ioi (1 : ℝ), (-1 + u * t) * t ^ (-θ - 1))))

theorem stablePowerIntegral_eq_gamma {θ h u : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (hu₀ : -1 < u) (huθ : u < θ) :
    stablePowerIntegral θ h u =
      Real.sin (Real.pi * (u - h)) / Real.pi *
        Real.Gamma (θ - u) * Real.Gamma (1 + u) := by
  rw [stablePowerIntegral, integral_stable_power_positive hθ₁ hθ₂ huθ,
    integral_stable_power_exit hθ₁, integral_stable_power_negative hθ₁ hθ₂ hu₀]
  exact stable_power_gamma (by linarith) hθ₂ hθ₁.ne' hu₀ huθ

/-- Substitution of the positive conditioning exponent gives the required upper Gamma quotient. -/
theorem stablePowerIntegral_upper {θ h q : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (hh : 0 < h) (hq : q ∈ Ioo (0 : ℝ) (θ - h)) :
    stablePowerIntegral θ h (q + h) = hyperPhi 1 (θ - h) h q := by
  rw [stablePowerIntegral_eq_gamma hθ₁ hθ₂ (by linarith [hq.1]) (by linarith [hq.2]),
    hyperPhi_one_eq_sin, add_sub_cancel_right,
    show θ - (q + h) = θ - h - q by ring, show 1 + (q + h) = 1 + h + q by ring]

/-- Substitution of the continuous-absorption exponent gives the lower-spine Gamma quotient. -/
theorem stablePowerIntegral_lower {θ q : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (hq : q ∈ Ioo (0 : ℝ) (θ + 1 / 2)) :
    stablePowerIntegral θ (1 / 2) (q - 1 / 2) = lowerSpineExponent θ q := by
  rw [stablePowerIntegral_eq_gamma hθ₁ hθ₂ (by linarith [hq.1]) (by linarith [hq.2])]
  change _ = -(Real.Gamma (θ + 1 / 2 - q) / Real.Gamma (1 - q)) *
    (Real.Gamma (1 / 2 + q) / Real.Gamma q)
  rw [← kappaTheta_lower_shift, kappaTheta,
    show Real.pi * (q - 1 / 2 - 1 / 2) = Real.pi * q - Real.pi by ring,
    Real.sin_sub_pi,
    show Real.pi * (θ + 1 / 2 + q - θ) = Real.pi * q + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two,
    show θ - (q - 1 / 2) = 1 + 2 * θ - (θ + 1 / 2 + q) by ring,
    show 1 + (q - 1 / 2) = θ + 1 / 2 + q - θ by ring]
  ring

end GrowthFragmentationMartingales.P52
