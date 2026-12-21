/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N2Shift

/-- Admissibility supplies the positive finite strip for the Esscher change of law. -/
theorem exists_esscher_strip {c : Characteristics} {w : ℝ} (h : c.IsAdmissible w) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤ := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h.2.2.1
  refine ⟨(b - w) / 2, by linarith [hab.2], fun q hq => ?_⟩
  apply (psi_ne_top_iff c (q + w)).mpr
  exact largeMoment_ne_top_of_kappa_ne_top (hsub ⟨by linarith [hab.1, hq.1], by linarith [hab.2, hq.2]⟩)

/-- The normalized distribution of one logarithmic daughter mark. -/
@[expose] noncomputable def daughterMarkLaw (c : Characteristics) (w : ℝ) : Measure ℝ :=
  (daughterLevy c w univ)⁻¹ • daughterLevy c w

theorem isProbabilityMeasure_daughterMarkLaw {c : Characteristics} {w : ℝ}
    (hroot : c.IsRoot w) (hneg : c.levy (Iio 0) ≠ 0) :
    IsProbabilityMeasure (daughterMarkLaw c w) := by
  obtain ⟨hpos, hfin⟩ := daughterLevy_rate_pos_lt_top hroot hneg
  exact ⟨by rw [daughterMarkLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩

/-- The switch time law with negative exponent `a` and rate `-a`. -/
@[expose] noncomputable def switchTimeLaw (a : ℝ) : Measure ℝ≥0 :=
  (lebNN.restrict (Ioi 0)).withDensity
    (fun s => ENNReal.ofReal (-a) * ENNReal.ofReal (Real.exp (s * a)))

theorem switchTimeLaw_Ioi {a : ℝ} (ha : a < 0) (t : ℝ≥0) :
    switchTimeLaw a (Ioi t) = ENNReal.ofReal (Real.exp (t * a)) := by
  rw [switchTimeLaw, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi zero_le)]
  have he : (∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) =
      ENNReal.ofReal (-(Real.exp (a * t) / a)) := by
    have himage : ((↑) : ℝ≥0 → ℝ) '' Ioi t = Ioi (t : ℝ) := by
      ext s
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact NNReal.coe_lt_coe.mpr hr
      · intro hs
        exact ⟨⟨s, t.2.trans hs.le⟩, NNReal.coe_lt_coe.mp hs, rfl⟩
    rw [show (∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) =
      ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioi t, ENNReal.ofReal (Real.exp (s * a)) from
        setLIntegral_subtype measurableSet_Ici (Ioi t) (fun s : ℝ => ENNReal.ofReal (Real.exp (s * a))),
      himage, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    · simp [mul_comm _ a, integral_exp_mul_Ioi ha, neg_div]
    · simpa only [IntegrableOn, mul_comm _ a] using integrableOn_exp_mul_Ioi ha (t : ℝ)
  rw [lintegral_const_mul _ (by fun_prop), he, ← ENNReal.ofReal_mul (neg_nonneg.mpr ha.le)]
  congr 1
  rw [mul_comm (t : ℝ) a]
  field_simp [ha.ne]

theorem isProbabilityMeasure_switchTimeLaw {a : ℝ} (ha : a < 0) :
    IsProbabilityMeasure (switchTimeLaw a) := by
  constructor
  rw [← show switchTimeLaw a (Ioi 0) = switchTimeLaw a univ from by
    rw [switchTimeLaw, withDensity_apply _ measurableSet_Ioi, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Ioi, inter_self, Measure.restrict_univ]]
  simp [switchTimeLaw_Ioi ha]

/-- Admissibility supplies an Esscher mother on an actual probability space. -/
theorem exists_esscher_driver {c : Characteristics} {w : ℝ} (h : c.IsAdmissible w) :
    ∃ (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + w) ≠ ⊤)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞),
      IsDriver (esscherCharacteristics c w h.2.1 (h.2.2.2.1.symm ▸ EReal.zero_ne_top) hexp)
        ξ ζ μ := by
  obtain ⟨r, hr, hstrip⟩ := exists_esscher_strip h
  let hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + w) ≠ ⊤ :=
    ⟨r, hr, (psi_ne_top_iff c (r + w)).mp (hstrip r ⟨hr.le, le_rfl⟩)⟩
  exact ⟨hexp, exists_driver _⟩

/-- The normalized first-switch segment law is a product of the waiting time, Esscher
mother path and logarithmic daughter mark. -/
theorem birthBiasedSegmentIntegral_eq_switchLaw {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w r : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    birthBiasedSegmentIntegral μ ξ ζ w H =
      ∫⁻ s, ∫⁻ v, ∫⁻ z, H ((s, N4.preJumpPath (η v) s), z)
        ∂daughterMarkLaw c w ∂ν ∂switchTimeLaw (c.Psi w).toReal := by
  let hroot' : c.IsRoot w := ⟨hw.le, hroot⟩
  obtain ⟨hpos, hlt⟩ := daughterLevy_rate_pos_lt_top hroot' hneg
  let m := daughterLevy c w univ
  have hm : m = ENNReal.ofReal (-(c.Psi w).toReal) := daughterLevy_rate hroot'
  have hinv : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  rw [birthBiasedSegmentIntegral_eq_esscher hw (hroot.symm ▸ EReal.zero_ne_top) hr hstrip hξ hη hH,
    switchTimeLaw,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  change _ = (ENNReal.ofReal (-(c.Psi w).toReal) * ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal))) *
    ∫⁻ v, ∫⁻ z, H ((s, N4.preJumpPath (η v) s), z) ∂daughterMarkLaw c w ∂ν
  rw [← hm]
  simp only [daughterMarkLaw, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hinv, mul_comm m, mul_assoc, ← mul_assoc m,
    ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]


end GrowthFragmentationMartingales.N13
