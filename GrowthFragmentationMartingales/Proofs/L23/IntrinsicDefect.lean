/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.PositivePair

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N5 N6
open N22 (expWeight weightedLogTail)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The two log-tail defects have finite integrals, and the total-tail excess
has strictly larger integral than the excess from counting daughter tails. -/
theorem lintegral_intrinsicDefects_lt (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    let r := p / q
    let F := weightedLogTail (unitLimitLaw μ ξ ζ α q) r
    let L := largestContributionTail μ ξ ζ α q r
    let S := sumContributionTails μ ξ ζ α q r
    (∫⁻ t : ℝ, S t - L t) < ∫⁻ t : ℝ, F t - L t ∧
      (∫⁻ t : ℝ, F t - L t) ≠ ⊤ := by
  let := (h.isDriver []).isProbabilityMeasure
  let r := p / q
  let D := unitLimitLaw μ ξ ζ α q
  let : IsProbabilityMeasure D := by unfold D unitLimitLaw; infer_instance
  let Z := Measure.infinitePi (fun _ : ℕ => D)
  let Q := μ.prod Z
  let A (j : ℕ) (w : Ω) := birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j]
  let X (j : ℕ) (v : Ω × (ℕ → ℝ≥0∞)) := A j v.1 * v.2 j
  let W (w : Ω) := genLimit α 1 (ξ w) (ζ w) q
  have hr : 1 < r := (lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1)
  have hroot : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  have hA (j : ℕ) : Measurable (A j) := measurable_birthWeight h α 1 q [j]
  have hX (j : ℕ) : Measurable (X j) :=
    ((hA j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have htransport {f : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ w, f (fun j => daughterContribution ξ ζ α q j w) ∂μ) =
        ∫⁻ v, f (fun j => X j v) ∂Q :=
    lintegral_daughterFamily_prod h α q hf
  have hW : AEMeasurable W μ := aemeasurable_genLimit h α 1 q
  have hWmean : (∫⁻ w, W w ∂μ) = 1 := lintegral_unit_genLimit_eq_one h hm had α
  have hDtransport {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ y, f y ∂D) = ∫⁻ w, f (W w) ∂μ := lintegral_map' hf.aemeasurable hW
  have hZtransport (j : ℕ) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ v, f (v j) ∂Z) = ∫⁻ w, f (W w) ∂μ := by
    rw [← lintegral_map hf (measurable_pi_apply j),
      show Z.map (fun v => v j) = D from Measure.infinitePi_map_eval _ _, hDtransport hf]
  have hTmean : (∫⁻ v, ∑' j, X j v ∂Q) = 1 := by
    rw [← htransport (f := fun z => ∑' j, z j) (Measurable.tsum measurable_pi_apply)]
    have he : W =ᵐ[μ] fun w => ∑' j, daughterContribution ξ ζ α q j w :=
      ae_genLimit_eq_weighted_subtree_limits h hm had α
    exact (lintegral_congr_ae he.symm).trans hWmean
  have hTfin : ∀ᵐ v ∂Q, (∑' j, X j v) ≠ ⊤ :=
    (ae_lt_top (Measurable.tsum hX) (by rw [hTmean]; exact ENNReal.one_ne_top)).mono
      (fun _ hv => hv.ne)
  have hAe : ∀ᵐ w ∂μ, (∑' j, A j w) = driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ := by
    simpa only [ENNReal.rpow_one, one_mul] using
      ae_sum_daughter_birthWeight_rpow h hroot had.1 α (r := 1) zero_lt_one
  have hAmean : (∫⁻ w, ∑' j, A j w ∂μ) = 1 :=
    (lintegral_congr_ae hAe).trans (lintegral_driverJumpPowerSum_top (h.isDriver []) hroot had.1)
  have hAfin : (∫⁻ w, (∑' j, A j w) ^ r ∂μ) ≠ ⊤ := by
    rw [lintegral_congr_ae (hAe.mono fun w hw => congrArg (· ^ r) hw)]
    exact (lintegral_driverJumpPowerSum_critical_lt_top (h.isDriver []) hm had).ne
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hAsub : (∫⁻ w, ∑' j, A j w ^ s ∂μ) < 1 := by
    rw [lintegral_congr_ae (ae_sum_daughter_birthWeight_rpow h hroot had.1 α (zero_lt_one.trans hs))]
    exact lintegral_driverJumpPowerSum_lt_one (h.isDriver []) had hm
      (by simpa using mul_lt_mul_of_pos_right hs hm.1) ((lt_div_iff₀ hm.1).mp hsr)
  obtain ⟨i, j, hij, hApos⟩ := exists_positive_pair_of_subcritical hA hs hAmean hAsub
  have hDpos : 0 < D (Ioi 0) := by
    by_contra! hbad
    have hz' : ∀ᵐ y ∂D, ¬ 0 < y :=
      ae_iff.mpr (by simpa only [Ioi, not_not] using nonpos_iff_eq_zero.mp hbad)
    have hz : id =ᵐ[D] fun _ => 0 :=
      hz'.mono (fun _ hh => nonpos_iff_eq_zero.mp (not_lt.mp hh))
    have hh : (∫⁻ y, id y ∂D) = 0 := (lintegral_congr_ae hz).trans lintegral_zero
    rw [hDtransport measurable_id] at hh
    change (∫⁻ w, W w ∂μ) = 0 at hh
    rw [hWmean] at hh
    exact one_ne_zero hh
  have hXpos : 0 < Q {v | 0 < X i v ∧ 0 < X j v} :=
    positive_pair_prod hDpos hij hApos
  let K := max 1 (∫⁻ w, W w ^ (r - 1) ∂μ)
  have hKfin : K ≠ ⊤ := by
    apply (max_lt (ENNReal.one_lt_top) ?_).ne
    exact lintegral_unit_genLimit_rpow_lt_top h hm had α (sub_pos.mpr hr) (by linarith)
  have hmix := lintegral_mixed_family_lt_top hA (ν := Z) (B := fun j v => v j)
    measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ y => y) (fun _ => measurable_id))
    hr (fun j => (hZtransport j measurable_id).trans hWmean) (le_max_left 1 _) hKfin
    (fun _ j => (hZtransport j (measurable_id.pow_const _)).trans_le (le_max_right 1 _)) hAfin
  have hdef := lintegral_logTail_defects_lt_of_mixed hr hX hTfin hmix hij hXpos
  have hprofiles (t : ℝ) :
      ((∫⁻ v, logTailIndicator r t (∑' j, X j v) ∂Q) =
        weightedLogTail D r t) ∧
      ((∫⁻ v, logTailIndicator r t (⨆ j, X j v) ∂Q) =
        largestContributionTail μ ξ ζ α q r t) ∧
      ((∫⁻ v, ∑' j, logTailIndicator r t (X j v) ∂Q) =
        sumContributionTails μ ξ ζ α q r t) := by
    have hL : Measurable (logTailIndicator r t) :=
      (measurable_logTailIndicator r).comp (measurable_const.prodMk measurable_id)
    exact ⟨(htransport (hL.comp (Measurable.tsum measurable_pi_apply))).symm.trans
      (logTailIndicator_daughter_excesses h hm had α t).1,
      (htransport (hL.comp (Measurable.iSup measurable_pi_apply))).symm.trans
        (logTailIndicator_daughter_excesses h hm had α t).2.1,
      (htransport (Measurable.tsum fun j => hL.comp (measurable_pi_apply j))).symm.trans
        (logTailIndicator_daughter_excesses h hm had α t).2.2⟩
  dsimp only at hdef ⊢
  simpa only [(hprofiles _).1, (hprofiles _).2.1, (hprofiles _).2.2] using hdef

end GrowthFragmentationMartingales.N19
