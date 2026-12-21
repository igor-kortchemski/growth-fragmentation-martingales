/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.PopulationSubcritical
public import GrowthFragmentationMartingales.Proofs.Area.RealTime

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N22 N26

/-- At a subcritical exponent the mean population power is nonincreasing. -/
theorem antitone_lintegral_popSum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x q : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (h : IsCellDriving c ξ ζ μ) :
    Antitone (fun t => ∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let F (t : ℝ≥0) (w : Ω) := popSum α x (ξ w) (ζ w) q t
  have hm (t : ℝ≥0) : Measurable (F t) := measurable_popSum h α x q t
  have hfin (t : ℝ≥0) : (∫⁻ w, F t w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [birthWeight, hx]) (lintegral_popSum_le_sub h hq hk hc.1 x t)
  intro s t hst
  obtain ⟨hit, hcond, _⟩ := condExp_popSum_of_mean_bound (α := α) (w := q) hc hx h
    (fun z hz d => by
      simpa only [meanPopSum, birthWeight, hz, ite_true] using
        lintegral_popSum_le_sub (α := α) h hq hk hc.1 z d) hst
  have his : Integrable (fun w => (F s w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hm s).aemeasurable (hfin s)
  have he : (∫ w, (F t w).toReal ∂μ) ≤ ∫ w, (F s w).toReal ∂μ := by
    rw [← integral_condExp (popFiltration_le_enrichedAt (α := α) (x := x)
      (ξ := ξ) (ζ := ζ) (s := s) le_rfl |>.trans (enrichedFiltration_le h α x s))]
    exact integral_mono_ae integrable_condExp his hcond
  rw [integral_toReal (hm t).aemeasurable (ae_lt_top (hm t) (hfin t)),
    integral_toReal (hm s).aemeasurable (ae_lt_top (hm s) (hfin s))] at he
  exact (ENNReal.toReal_le_toReal (hfin t) (hfin s)).mp he

/-- Near a fixed physical time on its right, a finite set of labels captures
all but an arbitrarily small expected population power. The estimate applies
at critical endpoints as well. -/
theorem eventually_lintegral_popTail_lt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x q : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hq : 0 < q)
    (hk : c.kappa q ≤ 0) (h : IsCellDriving c ξ ζ μ) (t : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ S : Finset Ulam, ∀ᶠ r in 𝓝[>] t,
      (∫⁻ w, ∑' u : Ulam, if u ∈ S then 0 else birthWeight q (cellAt α x (ξ w) (ζ w) u r) ∂μ) < ε := by
  classical
  let W (r : ℝ≥0) (u : Ulam) (w : Ω) := birthWeight q (cellAt α x (ξ w) (ζ w) u r)
  have hm (r : ℝ≥0) (u : Ulam) : Measurable (W r u) :=
    (measurable_birthWeight q).comp (measurable_cellAt h α x u r)
  let a (r : ℝ≥0) := ∫⁻ w, popSum α x (ξ w) (ζ w) q r ∂μ
  have ha : a t < ⊤ :=
    (lintegral_popSum_le_sub h hq.le hk hc.1 x t).trans_lt (by simp [birthWeight, hx])
  have hsum (r : ℝ≥0) : a r = ∑' u, ∫⁻ w, W r u w ∂μ := by
    change (∫⁻ w, popSum α x (ξ w) (ζ w) q r ∂μ) = _
    rw [← lintegral_tsum (fun u => (hm r u).aemeasurable)]
    exact lintegral_congr fun w => by simp only [popSum, W, birthWeight]
  by_cases hsmall : a t < ε
  · refine ⟨∅, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with r hr
    have hab := antitone_lintegral_popSum (α := α) hc hx hq.le hk h (show t ≤ r from hr.le)
    change (∫⁻ w, ∑' u : Ulam, if u ∈ (∅ : Finset Ulam) then 0 else W r u w ∂μ) < ε
    simp only [Finset.notMem_empty, ite_false]
    rw [lintegral_tsum (fun u => (hm r u).aemeasurable), ← hsum]
    exact hab.trans_lt hsmall
  have hcut : a t - ε < a t := ENNReal.sub_lt_self ha.ne (hε.trans_le (le_of_not_gt hsmall)).ne' hε.ne'
  have hcut' : a t - ε < ⨆ S : Finset Ulam, ∑ u ∈ S, ∫⁻ w, W t u w ∂μ := by
    rwa [← ENNReal.tsum_eq_iSup_sum, ← hsum]
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp hcut'
  let B (r : ℝ≥0) := ∑ u ∈ S, ∫⁻ w, min (W r u w) (W t u w) ∂μ
  have hB (u : Ulam) : Tendsto (fun r => ∫⁻ w, min (W r u w) (W t u w) ∂μ)
      (𝓝[>] t) (𝓝 (∫⁻ w, W t u w ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (W t u)
    · exact Eventually.of_forall fun r => (hm r u).min (hm t u)
    · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => min_le_right _ _
    · exact ne_top_of_le_ne_top ha.ne (hsum t ▸ ENNReal.le_tsum (f := fun u => ∫⁻ w, W t u w ∂μ) u)
    · refine ae_of_all _ fun w => ?_
      have ht : Tendsto (fun r => W r u w) (𝓝[>] t) (𝓝 (W t u w)) :=
        tendsto_birthWeight_cellAt_nhdsGT hx.le (fun v => (h.isDriver v).cadlag w) hq u t
      simpa only [min_self] using ht.min (tendsto_const_nhds (x := W t u w))
  have hBl : Tendsto B (𝓝[>] t) (𝓝 (∑ u ∈ S, ∫⁻ w, W t u w ∂μ)) :=
    tendsto_finsetSum _ (fun u _ => hB u)
  refine ⟨S, ?_⟩
  filter_upwards [hBl.eventually (Ioi_mem_nhds hS), self_mem_nhdsWithin (s := Ioi t)] with r hr hr'
  have htot := antitone_lintegral_popSum (α := α) hc hx hq.le hk h (show t ≤ r from le_of_lt hr')
  let T (u : Ulam) := if u ∈ S then 0 else ∫⁻ w, W r u w ∂μ
  have htail : B r + ∑' u, T u ≤ a r := by
    rw [hsum]
    calc
      _ = ∑' u, ((if u ∈ S then (∫⁻ w, min (W r u w) (W t u w) ∂μ) else 0) + T u) := by
        let Y (u : Ulam) := if u ∈ S then (∫⁻ w, min (W r u w) (W t u w) ∂μ) else 0
        have hY : (∑' u, Y u) = B r := by
          rw [tsum_eq_sum (f := Y) (s := S) (fun u hu => ite_eq_right hu)]
          exact Finset.sum_congr rfl fun u hu => ite_eq_left hu
        change B r + ∑' u, T u = ∑' u, (Y u + T u)
        rw [ENNReal.tsum_add, hY]
      _ ≤ _ := ENNReal.tsum_le_tsum fun u => by
        by_cases hu : u ∈ S
        · simp only [hu, ite_true, T, add_zero]
          exact lintegral_mono fun _ => min_le_left _ _
        · simp [hu, T]
  have hR : (∫⁻ w, ∑' u : Ulam, if u ∈ S then 0 else W r u w ∂μ) = ∑' u, T u := by
    rw [lintegral_tsum]
    · apply tsum_congr
      intro u
      by_cases hu : u ∈ S <;> simp [hu, T]
    · intro u
      by_cases hu : u ∈ S
      · simp [hu]
      · simpa only [hu, ite_false] using (hm r u).aemeasurable
  change (∫⁻ w, ∑' u : Ulam, if u ∈ S then 0 else W r u w ∂μ) < ε
  rw [hR]
  by_contra! hbad
  have ht' : B r + ε ≤ a t := (add_le_add_right hbad (B r)).trans (htail.trans htot)
  exact hr.not_ge (ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top ha.ne (le_of_not_gt hsmall)) ht')

end GrowthFragmentationMartingales.N28
