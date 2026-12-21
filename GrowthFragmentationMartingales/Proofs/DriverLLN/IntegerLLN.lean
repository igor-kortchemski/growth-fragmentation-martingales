/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.LocalUniqueness
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Moments
public import Mathlib.Probability.StrongLaw

/-!
# Stationary increments and the integer-time strong law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) (ζ : Ω → ℝ≥0∞) (μ : Measure Ω)

/-- Fixed-duration increments of a driver are stationary. -/
theorem identDistrib_increment (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => η ω t - η ω s) (fun ω => η ω (t - s)) μ μ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hX : Measurable (fun ω => η ω t - η ω s) := (h.measurable t).sub (h.measurable s)
  have hY : Measurable (fun ω => η ω (t - s)) := h.measurable (t - s)
  apply identDistrib_of_mgf_eqOn_Ioo hr hX hY
    (fun q hq => integrable_exp_increment c η ζ μ h hkill hst hq.1.le (hfin q hq))
    (fun q hq => integrable_exp_marginal c η ζ μ h hkill (t - s) hq.1.le (hfin q hq))
  intro q hq
  rw [mgf_increment c η ζ μ h hkill hst hq.1.le (hfin q hq),
    mgf_marginal c η ζ μ h hkill (t - s) hq.1.le (hfin q hq), NNReal.coe_sub hst]

/-- The unit increments of a driver are independent and identically distributed. -/
theorem iIndepFun_unitIncrement (h : IsDriver c η ζ μ) :
    iIndepFun (fun i : ℕ => fun ω => η ω (i + 1) - η ω i) μ := by
  have ht : Monotone (fun i : ℕ => (i : ℝ≥0)) := fun _ _ hij => by simpa using hij
  simpa only [Nat.cast_add, Nat.cast_one] using h.indep.nat ht

/-- Integrability and stationarity give the strong law for the integer-time marginals. -/
theorem tendsto_nat_div (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hint : Integrable (fun ω => η ω 1) μ)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo 0 r, c.Psi q ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => η ω n / (n : ℝ)) atTop (𝓝 (∫ ω, η ω 1 ∂μ)) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun i ω => η ω (i + 1) - η ω i
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := by
    have hi := identDistrib_increment c η ζ μ h hkill hr hfin
      (s := (i : ℝ≥0)) (t := (i + 1 : ℕ)) (by simp)
    simpa [X, h.zero] using hi
  have hint0 : Integrable (X 0) μ := by simpa [X, h.zero] using hint
  have hpair : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ := fun _ _ hij =>
    (iIndepFun_unitIncrement c η ζ μ h).indepFun hij
  have hlim := strong_law_ae_real X hint0 hpair hid
  have hsum (ω : Ω) (n : ℕ) : ∑ i ∈ Finset.range n, X i ω = η ω n := by
    induction n with
    | zero => simp [h.zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [X, Nat.cast_add, Nat.cast_one]
      ring
  filter_upwards [hlim] with ω hω
  have hω' := hω.congr' (Eventually.of_forall fun n => by rw [hsum])
  simpa only [X, Nat.cast_zero, zero_add, Nat.cast_one, h.zero, sub_zero] using hω'

/-- Every fixed-time marginal is integrable, with mean scaled by the right derivative at zero. -/
theorem integrable_marginal_and_integral_eq (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0) {d a : ℝ} (ha : 0 < a)
    (hfin_a : c.Psi a ≠ ⊤) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hfin : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤) (t : ℝ≥0) :
    Integrable (fun ω => η ω t) μ ∧ (∫ ω, η ω t ∂μ) = t * d := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hintExp := integrable_exp_marginal c η ζ μ h hkill t ha.le hfin_a
  have hmgf : (fun q => mgf (fun ω => η ω t) μ q) =ᶠ[𝓝[Ici 0] 0]
      (fun q => Real.exp (t * (c.Psi q).toReal)) := by
    rw [eventually_nhdsWithin_iff] at hfin
    have hfin' : ∀ᶠ q in 𝓝[Ici 0] 0, c.Psi q ≠ ⊤ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hfin] with q hq hq0
      by_cases hqeq : q = 0
      · simp [hqeq, hzero]
      · exact hq (lt_of_le_of_ne hq0 (Ne.symm hqeq))
    filter_upwards [hfin', self_mem_nhdsWithin] with q hq hq0
    simpa using mgf_marginal c η ζ μ h hkill t hq0 hq
  have hmgf_d : HasDerivWithinAt (mgf (fun ω => η ω t) μ) (t * d) (Ici 0) 0 := by
    have hinner : HasDerivWithinAt (fun q => (t : ℝ) * (c.Psi q).toReal) (t * d) (Ici 0) 0 :=
      hder.const_mul (t : ℝ)
    have he' : HasDerivWithinAt (fun q => Real.exp ((t : ℝ) * (c.Psi q).toReal))
        (Real.exp ((t : ℝ) * (c.Psi 0).toReal) * (t * d)) (Ici 0) 0 :=
      hinner.exp
    rw [hzero] at he'
    simp only [EReal.toReal_zero, mul_zero, Real.exp_zero, one_mul] at he'
    exact he'.congr_of_eventuallyEq hmgf (by rw [hzero]; simp)
  have hXint := integrable_of_hasDerivWithinAt_mgf_zero (h.measurable t) ha hintExp hmgf_d
  refine ⟨hXint, ?_⟩
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hasDerivWithinAt_mgf_zero (h.measurable t) ha hintExp hXint) hmgf_d

/-- The derivative of the Laplace exponent at zero is the mean of the unit marginal. -/
theorem integral_marginal_one_eq (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0) {d a : ℝ} (ha : 0 < a)
    (hfin_a : c.Psi a ≠ ⊤) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hfin : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤) :
    (∫ ω, η ω 1 ∂μ) = d := by
  simpa using (integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfin_a hder hfin 1).2

end GrowthFragmentationMartingales.DriverLLN
