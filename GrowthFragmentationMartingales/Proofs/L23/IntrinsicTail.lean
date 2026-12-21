/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.IntrinsicDefect
public import GrowthFragmentationMartingales.Proofs.L23.SpineNonLattice
public import GrowthFragmentationMartingales.Proofs.L23.Unsmoothing

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N22 (expWeight weightedLogTail firstLadderLaw beforeAscentOccupation belowThrough
  isProbabilityMeasure_firstLadderLaw ae_exists_firstAscent isFiniteMeasure_beforeAscentOccupation
  firstLadderLaw_Ioi_compl integrable_firstLadderLaw)
open BGW.Probability

/-- The signed renewal equation for the intrinsic limit gives a strictly positive
limit for its weighted log tail. -/
theorem tendsto_unitLimit_weightedLogTail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    (α : ℝ) (hnon : ¬ IsLatticeProcess (fun w => ξ w []) μ) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun t => (weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q) t).toReal) atTop (𝓝 C) := by
  let := (h.isDriver []).isProbabilityMeasure
  let r := p / q
  let D := unitLimitLaw μ ξ ζ α q
  let : IsProbabilityMeasure D := by unfold D unitLimitLaw; infer_instance
  let ν : ProbabilityMeasure ℝ := ⟨spineIncrementLaw μ ξ ζ α q p,
    isProbabilityMeasure_spineIncrementLaw h hm had α⟩
  let F := weightedLogTail D r
  let S := sumContributionTails μ ξ ζ α q r
  let L := largestContributionTail μ ξ ζ α q r
  let gp (t : ℝ) := (F t - L t).toReal
  let gm (t : ℝ) := (S t - L t).toReal
  have hr : 1 < r := (lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1)
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  let b := r - s
  have hb : 0 < b := sub_pos.mpr hsr
  obtain ⟨hC, hρ, hbound⟩ := weightedLogTail_sumContributionTails_bounds h hm had α hs hsr
  let M := ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ^ s ∂μ
  have hF : Measurable F := N22.measurable_weightedLogTail D r
  have hS : Measurable S := measurable_sumContributionTails α q r
  have hL : Measurable L := measurable_largestContributionTail α q r
  have hfin (t : ℝ) : M * expWeight (b * t) ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hgp (t : ℝ) : F t - L t ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin t) (tsub_le_self.trans (hbound t).1)
  have hgm (t : ℝ) : S t - L t ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin t) (tsub_le_self.trans (hbound t).2)
  have hgp' (t : ℝ) : ENNReal.ofReal (gp t) = F t - L t := ENNReal.ofReal_toReal (hgp t)
  have hgm' (t : ℝ) : ENNReal.ofReal (gm t) = S t - L t := ENNReal.ofReal_toReal (hgm t)
  have hI : (∫⁻ t : ℝ, S t - L t) < ∫⁻ t : ℝ, F t - L t ∧
      (∫⁻ t : ℝ, F t - L t) ≠ ⊤ := lintegral_intrinsicDefects_lt h hm had α
  have hNfin := ne_top_of_le_ne_top hI.2 hI.1.le
  have hPint : Integrable gp := integrable_toReal_of_lintegral_ne_top (hF.sub hL).aemeasurable hI.2
  have hNint : Integrable gm := integrable_toReal_of_lintegral_ne_top (hS.sub hL).aemeasurable hNfin
  have hmass : 0 < (∫ t, gp t) - (∫ t, gm t) := by
    rw [show (∫ t, gp t) = (∫⁻ t, F t - L t).toReal from
      integral_toReal (hF.sub hL).aemeasurable (ae_of_all _ fun t => (hgp t).lt_top),
      show (∫ t, gm t) = (∫⁻ t, S t - L t).toReal from
      integral_toReal (hS.sub hL).aemeasurable (ae_of_all _ fun t => (hgm t).lt_top)]
    exact sub_pos.mpr ((ENNReal.toReal_lt_toReal hNfin hI.2).mpr hI.1)
  have hmean : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤ := by
    have hh : Integrable id (ν : Measure ℝ) := (spineIncrementLaw_positive_mean h hm had α).1
    refine (lintegral_mono fun y : ℝ => ENNReal.ofReal_le_ofReal (Real.le_norm_self y)).trans_lt ?_
    exact (hasFiniteIntegral_iff_norm id).mp hh.hasFiniteIntegral
  have heq (t : ℝ) : F t + ENNReal.ofReal (gm t) =
      ENNReal.ofReal (gp t) + ∫⁻ y, F (t - y) ∂(ν : Measure ℝ) := by
    rw [hgm', hgp']
    exact weightedLogTail_two_defect_equation h hm had α t
  have hFbound (t : ℝ) : F t ≤ M * expWeight (b * t) := (hbound t).1
  have hNbound (t : ℝ) : ENNReal.ofReal (gm t) ≤ M * expWeight (b * t) := by
    rw [hgm']
    exact tsub_le_self.trans (hbound t).2
  have hlim := tendsto_smoothTail_of_signed_equation ν hb hρ hmean
    (spineIncrementLaw_compl_lattice_pos h hm had α hnon) hF
    (hF.sub hL).ennreal_toReal (hS.sub hL).ennreal_toReal hPint hNint
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    hC hFbound hNbound heq
  let H := firstLadderLaw ν
  let O := beforeAscentOccupation ν
  let _ : IsProbabilityMeasure H :=
    isProbabilityMeasure_firstLadderLaw ν (ae_exists_firstAscent ν hb.le hρ)
  let _ : IsFiniteMeasure O := isFiniteMeasure_beforeAscentOccupation ν hb.le hρ
  have hH : 0 < ∫ y, y ∂H := by
    have hae : ∀ᵐ y ∂H, 0 < y := ae_iff.mpr (firstLadderLaw_Ioi_compl ν)
    have hh := integrable_firstLadderLaw ν hb.le hρ hmean
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hy => hy.le) hh]
    have he : Function.support (fun x : ℝ => x) =ᵐ[H] univ :=
      hae.mono fun y hy => by simp [Function.support, hy.ne']
    rw [measure_congr he, measure_univ]
    simp
  have hO : 0 < O.real univ := by
    have hmass' : 1 ≤ O univ := by
      dsimp only [O]
      rw [beforeAscentOccupation, Measure.sum_apply _ MeasurableSet.univ]
      have hzero : (belowThrough 0 : Set (ℕ → ℝ)) = univ := by
        ext z
        simp [belowThrough, RealWalk.partialSum]
      refine le_trans ?_ (ENNReal.le_tsum (a := 0))
      simp [Measure.map_apply (RealWalk.measurable_partialSum 0) MeasurableSet.univ, hzero]
    exact ENNReal.toReal_pos (zero_lt_one.trans_le hmass').ne' (measure_ne_top O _)
  have hanti : Antitone (fun t : ℝ => D (Ioi (expWeight t))) := fun _ _ ht =>
    measure_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht)))
  exact ⟨_, mul_pos (mul_pos hmass hO) (inv_pos.mpr hH),
    tendsto_weightedTail_of_smoothTail hanti (zero_lt_one.trans hr).le
      (smoothTail_ne_top hb.le hC hFbound) (fun _ => measure_ne_top D _) hlim⟩

end GrowthFragmentationMartingales.N19
