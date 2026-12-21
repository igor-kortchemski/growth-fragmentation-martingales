/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Stable.Phase
public import GrowthFragmentationMartingales.Proofs.Stable.SubordinatorFourier
public import BGW.StableTrees.StableConvolution
public import BGW.StableTrees.IndexOne.CharFun
public import BGW.StableTrees.IndexOne.Existence

public section

open MeasureTheory ProbabilityTheory BGW.StableTrees BGW.StableTrees.IndexOne
open scoped NNReal

namespace GrowthFragmentationMartingales.N10

/-- Above index one use BGW's compensated one-sided law. Below index one use the subordinator. -/
theorem exists_oneSidedMarginal {θ : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1)
    (t : ℝ≥0) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ u : ℝ,
      charFun (Q : Measure ℝ) u =
        Complex.exp ((if θ < 1 then -(t : ℝ) else (t : ℝ)) *
          (-(u * Complex.I)) ^ (θ : ℂ)) := by
  rcases hθ₁.lt_or_gt with hlt | hgt
  · obtain ⟨Q, hQ⟩ := exists_subordinatorMarginal hθ hlt t t.coe_nonneg
    exact ⟨Q, fun u => by simpa [hlt, neg_mul] using charFun_subordinator hθ hQ u⟩
  · exact ⟨stableMarginalFamily θ t, fun u => by
      simpa only [ite_eq_right hgt.not_gt] using charFun_stableMarginalFamily ⟨hgt, hθ₂.le⟩ t u⟩

private theorem sin_index_pos {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    0 < Real.sin (Real.pi * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ)
    (by simpa using mul_lt_mul_of_pos_left hθ₁ Real.pi_pos)

private theorem sin_index_neg {θ : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2) :
    Real.sin (Real.pi * θ) < 0 := by
  have h := sin_index_pos (θ := θ - 1) (by linarith) (by linarith)
  rw [mul_sub, mul_one, Real.sin_sub_pi] at h
  linarith

/-- The stable characteristic function at positive frequencies, for all indices other than one. -/
theorem exists_stableMarginal_of_ne_one {θ ρ C : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hθ₁ : θ ≠ 1) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp : θ * ρ ≤ 1)
    (hm : θ * (1 - ρ) ≤ 1) (hC : 0 < C) (t : ℝ≥0) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ u : ℝ, 0 < u →
      charFun (Q : Measure ℝ) u =
        Complex.exp (-(((t : ℝ) * C * u ^ θ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ)))) := by
  let a := Real.pi * θ / 2
  let b := Real.pi * θ * (1 / 2 - ρ)
  have hminus : a - b = Real.pi * θ * ρ := by dsimp [a, b]; ring
  have hplus : a + b = Real.pi * θ * (1 - ρ) := by dsimp [a, b]; ring
  have hdouble : 2 * a = Real.pi * θ := by dsimp [a]; ring
  have hw := stable_phase_weights_nonneg hθ hρ hρ₁ hp hm
  let k := (t : ℝ) * C / |Real.sin (2 * a)|
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let tp : ℝ≥0 := ⟨k * Real.sin (a - b), mul_nonneg hk (by rw [hminus]; exact hw.1)⟩
  let tm : ℝ≥0 := ⟨k * Real.sin (a + b), mul_nonneg hk (by rw [hplus]; exact hw.2)⟩
  obtain ⟨P, hP⟩ := exists_oneSidedMarginal hθ hθ₂ hθ₁ tp
  obtain ⟨M, hM⟩ := exists_oneSidedMarginal hθ hθ₂ hθ₁ tm
  let R := (M : Measure ℝ).map ((-1 : ℝ) * ·)
  have : IsProbabilityMeasure R := inferInstance
  refine ⟨⟨(P : Measure ℝ).conv R, inferInstance⟩, fun u hu => ?_⟩
  change charFun ((P : Measure ℝ).conv R) u = _
  rw [charFun_conv, show charFun R u = charFun (M : Measure ℝ) (-u) by
    simpa [R] using (charFun_map_mul (μ := (M : Measure ℝ)) (-1) u), hP, hM, ← Complex.exp_add]
  rw [show -((↑(-u) : ℂ) * Complex.I) = u * Complex.I by push_cast; ring,
    cpow_mul_I_of_pos hu, cpow_neg_mul_I_of_pos hu]
  have hsigned (r : ℝ) :
      ((if θ < 1 then -(k * r) else k * r) : ℝ) = -((t : ℝ) * C / Real.sin (2 * a)) * r := by
    rcases hθ₁.lt_or_gt with hlt | hgt
    · simp [hlt, k, abs_of_pos (hdouble ▸ sin_index_pos hθ hlt), neg_mul]
    · simp [hgt.not_gt, k, abs_of_neg (hdouble ▸ sin_index_neg hgt hθ₂), div_neg, neg_mul]
  have ha : (a : ℂ) = Real.pi * θ / 2 := by dsimp [a]; push_cast; rfl
  have hb : (b : ℂ) = Real.pi * θ * (1 / 2 - ρ) := by dsimp [b]; push_cast; rfl
  rw [← ha, ← hb]
  change Complex.exp (((if θ < 1 then -(k * Real.sin (a - b)) else k * Real.sin (a - b) : ℝ) : ℂ) *
      ((u ^ θ : ℝ) * Complex.exp (-(Complex.I * (a : ℝ)))) +
    ((if θ < 1 then -(k * Real.sin (a + b)) else k * Real.sin (a + b) : ℝ) : ℂ) *
      ((u ^ θ : ℝ) * Complex.exp (Complex.I * (a : ℝ)))) =
      Complex.exp (-(((t : ℝ) * C * u ^ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (b : ℝ)))
  rw [hsigned, hsigned]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
  have hsin : Real.sin (2 * a) ≠ 0 := by
    rw [hdouble]
    exact hθ₁.lt_or_gt.elim (fun h => (sin_index_pos hθ h).ne')
      (fun h => (sin_index_neg h hθ₂).ne)
  have hsin' : (Real.sin (2 * a) : ℂ) ≠ 0 := by exact_mod_cast hsin
  calc
    _ = -(↑(t : ℝ) * ↑C * ↑(u ^ θ)) / ↑(Real.sin (2 * a)) *
        ((Real.sin (a - b) : ℂ) * Complex.exp (-(Complex.I * (a : ℝ))) +
          (Real.sin (a + b) : ℂ) * Complex.exp (Complex.I * (a : ℝ))) := by ring
    _ = _ := by rw [stable_phase_sum]; field_simp [hsin']

/-- The symmetric convolution of the two reflected index-one laws cancels the logarithmic
terms in their characteristic exponents. A translation supplies the prescribed drift. -/
theorem exists_stableMarginal_one (ρ C : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hC : 0 < C)
    (t : ℝ≥0) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ u : ℝ, 0 < u →
      charFun (Q : Measure ℝ) u =
        Complex.exp (-(((t : ℝ) * C * u ^ (1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi * 1 * (1 / 2 - ρ)))) := by
  let b := Real.pi * (1 / 2 - ρ)
  have hb₁ : -(Real.pi / 2) < b := by dsimp [b]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hρ₁)]
  have hb₂ : b < Real.pi / 2 := by dsimp [b]; nlinarith [mul_pos Real.pi_pos hρ]
  let r := (t : ℝ) * C * Real.cos b / Real.pi
  have hr : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg (mul_nonneg (mul_nonneg t.coe_nonneg hC.le)
      (Real.cos_pos_of_mem_Ioo ⟨hb₁, hb₂⟩).le) Real.pi_pos.le
  let d := -((t : ℝ) * C * Real.sin b)
  let μ : Measure ℝ := stableLawOne
  let P := μ.map (r * ·)
  let M := μ.map ((-r) * ·)
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stableLawOne : Measure ℝ))
  have : IsProbabilityMeasure P := inferInstance
  have : IsProbabilityMeasure M := inferInstance
  refine ⟨⟨(P.conv M).map (fun x => x + d), inferInstance⟩, ?_⟩
  intro u hu
  change charFun ((P.conv M).map (fun x => x + d)) u = _
  rw [charFun_map_add_const, charFun_conv, show charFun P u = charFun μ (r * u) from
    charFun_map_mul _ _, show charFun M u = charFun μ (-r * u) from charFun_map_mul _ _]
  have hμ := charFun_of_isStableOneLaw isStableOneLaw_stableLawOne
  change charFun (stableLawOne : Measure ℝ) (r * u) *
    charFun (stableLawOne : Measure ℝ) (-r * u) * _ = _
  rw [hμ, hμ, stableOneCF, stableOneCF, ← Complex.exp_add, ← Complex.exp_add]
  rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hr hu.le), Real.rpow_one]
  rw [mul_one, show Complex.I * (Real.pi * (1 / 2 - (ρ : ℂ))) = (b : ℂ) * Complex.I by
    dsimp [b]
    push_cast
    ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.inner_apply]
  congr 1
  dsimp [r, d]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

end GrowthFragmentationMartingales.N10
