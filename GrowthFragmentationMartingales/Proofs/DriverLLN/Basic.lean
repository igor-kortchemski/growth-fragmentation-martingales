/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.CellSystem
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Elementary consequences of the driver interface
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) (ζ : Ω → ℝ≥0∞) (μ : Measure Ω)

/-- The increment Laplace identity, without the deterministic initial value or killing rate. -/
theorem mgf_increment (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {s t : ℝ≥0} (hst : s ≤ t) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    mgf (fun ω => η ω t - η ω s) μ q = Real.exp (((t : ℝ) - s) * (c.Psi q).toReal) := by
  simpa [hkill] using h.laplace s t hst q hq hfin

/-- The one-dimensional Laplace identity at time `t`. -/
theorem mgf_marginal (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (t : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    mgf (fun ω => η ω t) μ q = Real.exp (t * (c.Psi q).toReal) := by
  simpa [h.zero] using mgf_increment c η ζ μ h hkill (s := 0) zero_le hq hfin

/-- Finiteness of the Laplace exponent gives a genuine exponential moment. -/
theorem integrable_exp_marginal (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (t : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    Integrable (fun ω => Real.exp (q * η ω t)) μ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  by_contra hn
  have hm := mgf_marginal c η ζ μ h hkill t hq hfin
  exact Real.exp_ne_zero _ (hm.symm.trans (integral_undef hn))

/-- Finiteness of the Laplace exponent gives a genuine exponential moment of an increment. -/
theorem integrable_exp_increment (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {s t : ℝ≥0} (hst : s ≤ t) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    Integrable (fun ω => Real.exp (q * (η ω t - η ω s))) μ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  by_contra hn
  have hm := mgf_increment c η ζ μ h hkill hst hq hfin
  exact Real.exp_ne_zero _ (hm.symm.trans (integral_undef hn))

/-- A driver with zero killing rate has infinite lifetime almost surely. -/
theorem ae_lifetime_eq_top (h : IsDriver c η ζ μ) (hkill : c.killing = 0) :
    ∀ᵐ ω ∂μ, ζ ω = ⊤ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hfinite (n : ℕ) : ∀ᵐ ω ∂μ, ((n : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    have hm := h.lifetime_gt n
    rw [hkill] at hm
    simp only [NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at hm
    apply ae_iff.mpr
    have hc : {ω | ¬((n : ℝ≥0) : ℝ≥0∞) < ζ ω} =
        {ω | ((n : ℝ≥0) : ℝ≥0∞) < ζ ω}ᶜ := by
      ext ω
      simp
    rw [hc, measure_compl (measurableSet_lt measurable_const h.measurable_lifetime)
      (measure_ne_top _ _), hm]
    simp
  filter_upwards [ae_all_iff.2 hfinite] with ω hω
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
  have hle : (r : ℝ≥0∞) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hn.le
  exact hle.trans (hω n).le

/-- A nonzero right derivative supplies a small positive exponent with finite Laplace exponent. -/
theorem exists_pos_psi_ne_top_of_deriv {d : ℝ} (hd : 0 < d) (hzero : c.Psi 0 = 0)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∃ q : ℝ, 0 < q ∧ c.Psi q ≠ ⊤ := by
  have hn := hder.Ioi_of_Ici.eventually_ne (c := (c.Psi 0).toReal) hd.ne'
  rw [hzero] at hn
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at hn
  obtain ⟨q, hq, hq0⟩ := (hn.and self_mem_nhdsWithin).exists
  refine ⟨q, hq0, fun htop => ?_⟩
  simp [htop] at hq

/-- Finiteness of a nonzero right derivative propagates to a whole right neighbourhood. -/
theorem eventually_psi_ne_top_of_deriv {d : ℝ} (hd : d ≠ 0) (hzero : c.Psi 0 = 0)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤ := by
  have hn := hder.Ioi_of_Ici.eventually_ne (c := (c.Psi 0).toReal) hd
  rw [hzero] at hn
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at hn
  filter_upwards [hn] with q hq htop
  simp [htop] at hq

/-- A small interval on which the Laplace exponent is finite. -/
theorem exists_psi_ne_top_Ioo_of_deriv {d : ℝ} (hd : d ≠ 0) (hzero : c.Psi 0 = 0)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤ := by
  obtain ⟨r, hr, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (eventually_psi_ne_top_of_deriv c hd hzero hder)
  exact ⟨r, hr, hsub⟩

end GrowthFragmentationMartingales.DriverLLN
