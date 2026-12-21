/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.SpineCramer
public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityTail

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N5 N13
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath

/-- The canonical spine has the positive power-law tail once the clock and lifetime
moments and the sampled Cramér change of law have been verified. -/
theorem tendsto_spine_survival_of_moments {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hnon : ¬ IsLatticeProcess (fun f : ZeroDriver => f.1.1) Q)
    {α β a : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ha : a < 0)
    (hprob : IsProbabilityMeasure (tiltedLogMultiplier (spineCutLaw Q α a) β))
    (hmean : Integrable id (tiltedLogMultiplier (spineCutLaw Q α a) β))
    (hfin : ∀ᵐ f ∂Q, lampertiTotal α f.1.1 ⊤ < ⊤)
    (hsmall : ∀ p ∈ Ioo (0 : ℝ) β, (∫⁻ y, y ^ p ∂spineLifetimeLaw Q α) < ⊤)
    (hclock : (∫⁻ p, p.2 ^ β ∂spineCutLaw Q α a) < ⊤) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun t : ℝ≥0 => (Q {f | (t : ℝ≥0∞) < lampertiTotal α f.1.1 ⊤}).toReal / (t : ℝ) ^ (-β))
      atTop (𝓝 C) := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  let M := spineCutLaw Q α a
  let D := spineLifetimeLaw Q α
  let L (f : ZeroDriver) := lampertiTotal α f.1.1 ⊤
  let B (p : ℝ≥0 × ZeroDriver) := (-α * p.2.1.1 p.1, clock (-α) p.2.1.1 p.1)
  have hL : Measurable L :=
    (measurable_dloc_lampertiTotal α).comp (measurable_const.prodMk measurable_subtype_coe)
  have hB : Measurable B := measurable_spineCutData h α
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 h.isProbabilityMeasure
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hDfin : ∀ᵐ i ∂D, i < ⊤ := (ae_map_iff hL.aemeasurable measurableSet_Iio).mpr hfin
  have hMfin : ∀ᵐ p ∂M, p.2 < ⊤ := by
    have hm : MeasurableSet {p : ℝ × ℝ≥0∞ | p.2 < ⊤} :=
      measurableSet_lt measurable_snd measurable_const
    exact (ae_map_iff hB.aemeasurable hm).mpr
      (ae_of_all _ fun p => (clock_ne_top (h.cadlag p.2) p.1).lt_top)
  have hMpos : ∀ᵐ p ∂M, 0 < p.2 := by
    have hm : MeasurableSet {p : ℝ × ℝ≥0∞ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    apply (ae_map_iff hB.aemeasurable hm).mpr
    have hs : ∀ᵐ s ∂switchTimeLaw a, 0 < s := by
      have he : switchTimeLaw a (Ioi 0) = 1 := by rw [switchTimeLaw_Ioi ha]; simp
      change Ioi (0 : ℝ≥0) ∈ ae (switchTimeLaw a)
      exact (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr he
    apply (Measure.ae_prod_iff_ae_ae (p := fun v : ℝ≥0 × ZeroDriver => 0 < (B v).2)
      (hm.preimage hB)).mpr
    filter_upwards [hs] with s hs'
    apply ae_of_all
    intro f
    change 0 < clock (-α) f.1.1 s
    rw [← clock_zero (γ := -α) (y := f.1.1)]
    exact strictMono_clock (h.cadlag f) hs'
  have hnon0 : 0 < (M.map Prod.fst) {z | z ≠ 0} := by
    rw [show M.map Prod.fst = sampledIncrementLaw Q (-α) a from map_spineCutLaw_fst h α ha]
    refine (sampledIncrementLaw_nonArithmetic h hnon (neg_ne_zero.mpr hα) ha 1 zero_lt_one).trans_le
      (measure_mono ?_)
    exact fun z hz he => hz ⟨0, by simp [he]⟩
  have hw : Measurable (fun z => expWeight (β * z)) := by unfold expWeight; fun_prop
  have hac : M.map Prod.fst ≪ tiltedLogMultiplier M β :=
    withDensity_absolutelyContinuous' hw.aemeasurable
      (ae_of_all _ fun z => (by simp [expWeight, Real.exp_pos] : expWeight (β * z) ≠ 0))
  have hnonTilt (b : ℝ) (hb : 0 < b) :
      0 < tiltedLogMultiplier M β (range fun k : ℤ => (k : ℝ) * b)ᶜ := by
    refine pos_iff_ne_zero.mpr fun hz => (ne_of_gt ?_) (hac hz)
    rw [show M.map Prod.fst = sampledIncrementLaw Q (-α) a from map_spineCutLaw_fst h α ha]
    exact sampledIncrementLaw_nonArithmetic h hnon (neg_ne_zero.mpr hα) ha b hb
  let b := β / 2
  have hb : 0 < b := half_pos hβ
  have hbβ : b < β := half_lt_self hβ
  have hstep := tiltedLogMultiplier_contraction M hb hbβ hprob hnon0
  have hmean' : (∫⁻ y, ENNReal.ofReal y ∂tiltedLogMultiplier M β) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (le_abs_self y)) ?_
    exact (hasFiniteIntegral_iff_norm id).mp hmean.2
  have hA : (∫⁻ p, expWeight (β * p.1) ∂M) < ⊤ := by
    have hW : Measurable (fun z => expWeight (β * z)) := by unfold expWeight; fun_prop
    rw [← lintegral_map hW measurable_fst]
    have he := withDensity_apply (μ := M.map Prod.fst) (fun z => expWeight (β * z)) MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    rw [← he]
    change tiltedLogMultiplier M β univ < ⊤
    let _ : IsProbabilityMeasure (tiltedLogMultiplier M β) := hprob
    exact measure_lt_top _ _
  have hdefpos := lintegral_perpetuityDefect_pos M D hMfin hMpos hDfin hβ
  have hdeffin := lintegral_perpetuityDefect_lt_top M D hMfin hDfin hβ hA hclock
    (fun hp => hsmall _ ⟨sub_pos.mpr hp, by linarith⟩)
  obtain ⟨C, hC, ht⟩ := tendsto_perpetuity_tail M D hβ hb hbβ
    (spineLifetimeLaw_perpetuityTail h α ha) hprob hstep hmean' hnonTilt
    (hsmall _ ⟨sub_pos.mpr hbβ, by linarith⟩) hdefpos hdeffin
  refine ⟨C, hC, ht.congr fun t => ?_⟩
  change (Q.map L (Ioi (t : ℝ≥0∞))).toReal / _ = _
  rw [Measure.map_apply hL measurableSet_Ioi]
  rfl

end GrowthFragmentationMartingales.N22
