/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.LowerMoments
public import Mathlib.MeasureTheory.Function.UniformIntegrable

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N19 N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_genLimit (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) :
    Measurable (fun w => genLimit α x (ξ w) (ζ w) q) :=
  Measurable.liminf fun n => measurable_genSum h α x q (n + 1)

/-- The nonnegative genealogical martingale converges to the frozen limit at every positive root. -/
theorem ae_genMartingale_tendsto_genLimit (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) :
    ∀ᵐ w ∂μ, genLimit α x (ξ w) (ζ w) q ≠ ⊤ ∧
      Tendsto (fun n => genMartingale α x (ξ w) (ζ w) q n) atTop (𝓝 (genLimit α x (ξ w) (ζ w) q)) := by
  filter_upwards [ae_genSum_tendsto h hq hneg hx α] with w ⟨z, hz, ht⟩
  have he : Tendsto (fun n => genMartingale α x (ξ w) (ζ w) q n) atTop (𝓝 z) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hZ : genLimit α x (ξ w) (ζ w) q = z := he.liminf_eq
  rw [hZ]
  exact ⟨hz, he⟩

/-- The lower-root genealogical martingale converges in `L¹`. -/
theorem tendsto_genMartingale_l1_lower (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∫⁻ w, ‖(genMartingale α x (ξ w) (ζ w) m n).toReal -
      (genLimit α x (ξ w) (ζ w) m).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, 1 < r ∧ r < p / m := by
    exact exists_between ((lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1))
  obtain ⟨C, hC, hbound⟩ := lintegral_generationBirthMass_rpow_bdd h ha hm hr hrp α hx
  let B (n : ℕ) (w : Ω) := genMartingale α x (ξ w) (ζ w) m n
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  let f (n : ℕ) (w : Ω) := (B n w).toReal
  let g (w : Ω) := (Z w).toReal
  have hB (n : ℕ) : Measurable (B n) := measurable_genSum h α x m (n + 1)
  have hZ : Measurable Z := measurable_genLimit h α x m
  have hb (n : ℕ) : (∫⁻ w, B n w ^ r ∂μ) ≤ C := by
    change (∫⁻ w, genSum α x (ξ w) (ζ w) m (n + 1) ^ r ∂μ) ≤ C
    rw [lintegral_congr_ae ((ae_generationBirthMass_eq_genSum h α m).mono fun w hw =>
      congrArg (· ^ r) (hw x (n + 1)).symm)]
    exact hbound (n + 1)
  have hfin (n : ℕ) : ∀ᵐ w ∂μ, B n w < ⊤ := by
    apply ae_lt_top (hB n)
    rw [show (∫⁻ w, B n w ∂μ) = _ from lintegral_genSum h hroot ha.1 hx α (n + 1)]
    exact ENNReal.ofReal_ne_top
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr₀
  have hg : Integrable g μ := integrable_toReal_of_lintegral_ne_top hZ.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_genLimit_le h hroot ha.1 hx α))
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := (hB n).ennreal_toReal.aestronglyMeasurable
  have hui : UnifIntegrable f 1 μ := by
    apply unifIntegrable_iff.mpr
    intro ε hε
    have hpos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
    have hT := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (ENNReal.rpow_ne_top_of_nonneg hinv.le hC.ne) hpos
    obtain ⟨δ, hδ, hδ'⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
      (hT.eventually (eventually_le_nhds hε))
    refine ⟨δ, hδ, fun n s hs => ?_⟩
    have he : (∫⁻ w in s, ‖f n w‖ₑ ∂μ) = ∫⁻ w in s, B n w ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (hfin n)] with w hw
      exact (Real.enorm_of_nonneg ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hw.ne)
    have hmean := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict s)
      (f := fun w => B n w ^ r) (g := fun _ => 1) ((hB n).pow_const _).aemeasurable
      measurable_const.aemeasurable hinv.le hpos.le (by ring)
    have hh : (∫⁻ w in s, B n w ∂μ) ≤
        (∫⁻ w in s, B n w ^ r ∂μ) ^ r⁻¹ * μ s ^ (1 - r⁻¹) := by
      simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hr₀.ne', ENNReal.rpow_one, ENNReal.one_rpow,
        mul_one, lintegral_one, Measure.restrict_apply_univ] using hmean
    rw [eLpNorm_one_eq_lintegral_enorm ((hf n).mono_measure Measure.restrict_le_self), he]
    refine hh.trans ((mul_le_mul' ?_ (ENNReal.rpow_le_rpow hs hpos.le)).trans (hδ' (by simp)))
    exact ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans (hb n)) hinv.le
  have hae : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w)) := by
    filter_upwards [ae_genMartingale_tendsto_genLimit h (α := α) hroot ha.1 hx] with w hw
    exact (ENNReal.continuousAt_toReal hw.1).tendsto.comp hw.2
  have hl := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf (memLp_one_iff_integrable.mpr hg) hui hae
  have he (n : ℕ) : eLpNorm (f n - g) 1 μ = ∫⁻ w, ‖f n w - g w‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_enorm ((hf n).sub hg.aestronglyMeasurable)
  simpa only [he, f, B, g, Z] using hl

/-- The lower-root genealogical limit retains the initial mean. -/
theorem lintegral_genLimit_lower (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) :
    (∫⁻ w, genLimit α x (ξ w) (ζ w) m ∂μ) = ENNReal.ofReal (x ^ m) := by
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let B (n : ℕ) (w : Ω) := genMartingale α x (ξ w) (ζ w) m n
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  have hB (n : ℕ) : Measurable (B n) := measurable_genSum h α x m (n + 1)
  have hZ : Measurable Z := measurable_genLimit h α x m
  have hmean (n : ℕ) : (∫⁻ w, B n w ∂μ) = ENNReal.ofReal (x ^ m) :=
    lintegral_genSum h hroot ha.1 hx α (n + 1)
  have hfin (n : ℕ) : (∫⁻ w, B n w ∂μ) ≠ ⊤ := (hmean n).trans_ne ENNReal.ofReal_ne_top
  have hz : (∫⁻ w, Z w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_genLimit_le h hroot ha.1 hx α)
  have hi (n : ℕ) : Integrable (fun w => (B n w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hB n).aemeasurable (hfin n)
  have hIz := integrable_toReal_of_lintegral_ne_top hZ.aemeasurable hz
  have hl := tendsto_genMartingale_l1_lower h (α := α) ha hm hx
  have hb (n : ℕ) : edist (∫ w, (B n w).toReal ∂μ) (∫ w, (Z w).toReal ∂μ) ≤
      ∫⁻ w, ‖(B n w).toReal - (Z w).toReal‖ₑ ∂μ := by
    rw [edist_eq_enorm_sub, ← integral_sub (hi n) hIz]
    exact enorm_integral_le_lintegral_enorm _
  have ht : Tendsto (fun n => ∫ w, (B n w).toReal ∂μ) atTop (𝓝 (∫ w, (Z w).toReal ∂μ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) hb
  have ht' : Tendsto (fun n => ∫ w, (B n w).toReal ∂μ) atTop (𝓝 ((ENNReal.ofReal (x ^ m)).toReal)) := by
    have he (n : ℕ) : (∫ w, (B n w).toReal ∂μ) = (ENNReal.ofReal (x ^ m)).toReal := by
      rw [integral_toReal (hB n).aemeasurable (ae_lt_top (hB n) (hfin n)), hmean n]
    simp_rw [he]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique ht ht'
  rw [integral_toReal hZ.aemeasurable (ae_lt_top hZ hz)] at he
  exact (ENNReal.toReal_eq_toReal_iff' hz ENNReal.ofReal_ne_top).mp he

end GrowthFragmentationMartingales.N26
