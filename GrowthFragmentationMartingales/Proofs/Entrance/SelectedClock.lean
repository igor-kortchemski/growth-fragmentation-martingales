/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.UniformClock

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock)
open BGW.Probability (convPow)

namespace GrowthFragmentationMartingales.N17

/-- The selected window on the original driver with its independent trigger
stream discards, with uniformly small probability, more than `δ` units of
physical time. The two errors are the reference passage clock and the lower
tail of the sum of the retained heights. -/
theorem exists_uniform_selectedStreamWindow_clock_bound {c c' : Characteristics} {ωp α : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hα : α < 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b → x ≤ b →
      ∀ {δ : ℝ≥0}, 0 < δ → ∀ k : ℕ,
        let ν := triggerStreamLaw (expMeasure 1)
        let T (p : Ω × (ℕ → ℝ)) := driverCycleCut (N4.driverPath hy p.1) p.2
          (selectedStreamWindowStart k (-Real.log x) (N4.driverPath hy p.1, p.2))
        (μ.prod ν) {p | δ ≤ N5.eventTime α x (y p.1) (T p)} ≤
          ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞) +
            convPow (renewalStepLaw μ y) k (Iio (-Real.log b)) := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ν := triggerStreamLaw (expMeasure 1)
  let ρ := μ.prod ν
  let P := (μ.map (N4.driverPath hy)).prod ν
  obtain ⟨C, hC, hclock⟩ := exists_uniform_preWindowClock_tail_bound hc hs hy hα
  refine ⟨C, hC, fun {x b} hx hb hxb {δ} hδ k => ?_⟩
  let a := Real.log b - Real.log x
  let L := -Real.log b
  let l := -Real.log x
  let Ξ (p : Ω × (ℕ → ℝ)) : DriverStreamState := (N4.driverPath hy p.1, p.2)
  let n (p : Ω × (ℕ → ℝ)) := selectedStreamWindowStart k l (Ξ p)
  let T (p : Ω × (ℕ → ℝ)) := driverCycleCut (Ξ p).1 p.2 (n p)
  let U (w : Ω) := (upperPassage a (y w)).toNNReal
  let E : Set Ω := {w | δ ≤ N5.eventTime α x (y w) (U w)}
  let B : Set DriverStreamState := {p | l - L < driverStreamHeight (selectedStreamWindowStart k l p) p}
  have hl : L ≤ l := neg_le_neg (Real.log_le_log hx hxb)
  have heq : l - L = a := by
    dsimp [l, L, a]
    ring
  have hd := shifted_driver_tendsto_atTop hc hs hy
  have hU : ∀ᵐ w ∂μ, (U w : ℝ≥0∞) ≤ upperPassage a (y w) :=
    hd.mono fun _ hw => (ENNReal.coe_toNNReal (upperPassage_lt_top hw.2).ne).le
  have he := hclock hx hb hδ hU
  have hmU : Measurable U := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_const hy.measurable hy.cadlag)
  have hcU : Measurable (fun w => clock (-α) (y w) (U w)) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock hy.cadlag hy.measurable
      (-α)).comp (measurable_id.prodMk hmU)
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (hcU.ennreal_toNNReal.div measurable_const)
  have he' : ρ (Prod.fst ⁻¹' E) = μ E := by
    rw [← Measure.map_apply measurable_fst hE, Measure.map_fst_prod, measure_univ, one_smul]
  have hΞ : Measurable Ξ := (N4.measurable_driverPath hy).prodMap measurable_id
  have hmap : ρ.map Ξ = P := by
    change (μ.prod ν).map (Prod.map (N4.driverPath hy) id) = (μ.map (N4.driverPath hy)).prod ν
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ ν (N4.measurable_driverPath hy) measurable_id).symm
  have hbad : ρ (Ξ ⁻¹' B) ≤ convPow (renewalStepLaw μ y) k (Iio L) :=
    (Measure.le_map_apply hΞ.aemeasurable B).trans
      (hmap ▸ measure_selectedStreamWindow_high_start_le hc hs hy hlat k hl)
  have htrigger : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
    have hz : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with t ht
    exact (lt_of_not_ge ht).le
  have htr' : ∀ᵐ a ∂ν, ∀ i, 0 ≤ a i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).quasiMeasurePreserving.ae
      htrigger
  have htr : ∀ᵐ p ∂ρ, ∀ i, 0 ≤ p.2 i :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae htr' 
  have hsub : ∀ᵐ p ∂ρ, δ ≤ N5.eventTime α x (y p.1) (T p) →
      p ∈ (Prod.fst ⁻¹' E) ∪ (Ξ ⁻¹' B) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd, htr] with p hp ht hpδ
    by_cases h : Ξ p ∈ B
    · exact Or.inr h
    · apply Or.inl
      have hh : y p.1 (T p) ≤ a := by
        have hH := driverStreamHeight_eq_at_cut (Ξ p) (hy.zero p.1) (n p)
        change ¬ l - L < driverStreamHeight (n p) (Ξ p) at h
        rw [heq, hH] at h
        exact le_of_not_gt h
      have hcut := coe_driverCycleCut_le_upperPassage (Ξ p).1 p.2
        (hy.zero p.1) hp.2 ht (n p) hh
      have hc' : (T p : ℝ≥0∞) ≤ upperPassage a (y p.1) := hcut
      have hfin := (upperPassage_lt_top (a := a) hp.2).ne
      have hle : T p ≤ U p.1 := ENNReal.coe_le_coe.mp
        (by simpa only [U, ENNReal.coe_toNNReal hfin] using hc')
      exact hpδ.trans ((N5.eventTime_strictMono (hy.cadlag p.1) hx).monotone hle)
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add (he'.trans_le he) hbad))


/-- For sufficiently many retained cycles, the discarded clock is small in
probability uniformly for all sufficiently small initial masses. -/
theorem eventually_small_selectedStreamWindow_clock {c c' : Characteristics} {ωp α : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hα : α < 0)
    {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      let T (p : Ω × (ℕ → ℝ)) := driverCycleCut (N4.driverPath hy p.1) p.2
        (selectedStreamWindowStart k (-Real.log x) (N4.driverPath hy p.1, p.2))
      (μ.prod (triggerStreamLaw (expMeasure 1))) {p | δ ≤ N5.eventTime α x (y p.1) (T p)} ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_selectedStreamWindow_clock_bound hc hs hy hlat hα
  have ht : Tendsto (fun b : ℝ => ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun b : ℝ => b ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (neg_ne_zero.mpr hα.ne)] using
        (Real.continuousAt_rpow_const 0 (-α) (Or.inr (neg_nonneg.mpr hα.le))).continuousWithinAt.tendsto
    have he : Tendsto (fun b : ℝ => ENNReal.ofReal (b ^ (-α))) (𝓝[>] 0) (𝓝 0) := by
      change Tendsto (ENNReal.ofReal ∘ fun b : ℝ => b ^ (-α)) (𝓝[>] 0) (𝓝 0)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    rw [show (fun b : ℝ => ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞)) =
        (fun b : ℝ => ENNReal.ofReal (b ^ (-α)) * (C * (δ : ℝ≥0∞)⁻¹)) by
      funext b
      rw [div_eq_mul_inv, mul_assoc]]
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const he
      (Or.inr (ENNReal.mul_ne_top hC.ne (ENNReal.inv_ne_top.mpr (by simpa using hδ.ne'))))
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨b, hb', hb⟩ := ((ht.eventually (Iio_mem_nhds hhalf)).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let V := renewalStepLaw μ y
  let _ : IsProbabilityMeasure V := hν
  obtain ⟨q, hq, hqbound⟩ := exists_geom_convPow_Iic V hpos
  have hgeom : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (-Real.log b)) * q ^ k)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-Real.log b)))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgeom.eventually (Iio_mem_nhds hhalf))
  refine ⟨K, fun k hk => ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with x hx hxb
  have he : convPow V k (Iio (-Real.log b)) ≤ ε / 2 :=
    ((measure_mono Iio_subset_Iic_self).trans (hqbound _ _)).trans (hK k hk).le
  exact (hbound hx hb hxb.le hδ k).trans ((add_le_add hb'.le he).trans_eq (ENNReal.add_halves ε))

end GrowthFragmentationMartingales.N17
