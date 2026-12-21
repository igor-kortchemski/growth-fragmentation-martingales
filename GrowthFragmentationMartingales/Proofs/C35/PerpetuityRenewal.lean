/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.RenewalSmoothing
public import GrowthFragmentationMartingales.Proofs.C35.ExponentialSplit

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

noncomputable def expWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp t)

private theorem measurable_expWeight : Measurable expWeight :=
  Real.measurable_exp.ennreal_ofReal

private theorem expWeight_add (t u : ℝ) : expWeight (t + u) = expWeight t * expWeight u := by
  rw [expWeight, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

/-- The exponentially weighted tail on the logarithmic scale. -/
noncomputable def weightedLogTail (D : Measure ℝ≥0∞) (β : ℝ) (t : ℝ) : ℝ≥0∞ :=
  expWeight (β * t) * D (Ioi (expWeight t))

theorem measurable_weightedLogTail (D : Measure ℝ≥0∞) (β : ℝ) :
    Measurable (weightedLogTail D β) := by
  have hm : Antitone (fun t : ℝ => D (Ioi (expWeight t))) := by
    intro x y hxy
    exact measure_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxy)))
  have hw : Measurable (fun t : ℝ => expWeight (β * t)) :=
    measurable_expWeight.comp (measurable_const.mul measurable_id)
  exact hw.mul hm.measurable

/-- The log-multiplier law weighted by its Cramér exponential. -/
noncomputable def tiltedLogMultiplier (M : Measure (ℝ × ℝ≥0∞)) (β : ℝ) : Measure ℝ :=
  (M.map Prod.fst).withDensity (fun z => expWeight (β * z))

/-- The tail contribution of the product with an independent copy of the lifetime. -/
noncomputable def productTail (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, D {i | expWeight t < expWeight p.1 * i} ∂M

/-- The tail contribution after adding the elapsed clock to the product. -/
noncomputable def perpetuityTail (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, D {i | expWeight t < p.2 + expWeight p.1 * i} ∂M

/-- The multiplier contribution is the convolution of the weighted log-tail with the
exponentially tilted log-multiplier law. -/
theorem lintegral_weightedLogTail_tiltedLogMultiplier
    (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞) (β t : ℝ) :
    (∫⁻ z, weightedLogTail D β (t - z) ∂tiltedLogMultiplier M β) =
      expWeight (β * t) * productTail M D t := by
  have hW : Measurable (fun z => expWeight (β * z)) :=
    measurable_expWeight.comp (measurable_const.mul measurable_id)
  have hF : Measurable (fun z => weightedLogTail D β (t - z)) :=
    (measurable_weightedLogTail D β).comp (measurable_const.sub measurable_id)
  have htail (z : ℝ) : {i | expWeight t < expWeight z * i} = Ioi (expWeight (t - z)) := by
    ext i
    change expWeight t < expWeight z * i ↔ expWeight (t - z) < i
    rw [← show expWeight z * expWeight (t - z) = expWeight t by
      rw [← expWeight_add]; congr 1; ring]
    exact ENNReal.mul_lt_mul_iff_right ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      ENNReal.ofReal_ne_top
  rw [tiltedLogMultiplier, lintegral_withDensity_eq_lintegral_mul _ hW hF,
    lintegral_map (hW.mul hF) measurable_fst]
  have hP : Measurable (fun p : ℝ × ℝ≥0∞ => D {i | expWeight t < expWeight p.1 * i}) := by
    simp_rw [htail]
    have hm : Monotone (fun z : ℝ => D (Ioi (expWeight (t - z)))) := by
      intro x y hxy
      exact measure_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))))
    exact hm.measurable.comp measurable_fst
  rw [productTail, ← lintegral_const_mul _ hP]
  apply lintegral_congr
  intro p
  change expWeight (β * p.1) * (expWeight (β * (t - p.1)) * D (Ioi (expWeight (t - p.1)))) =
    expWeight (β * t) * D {i | expWeight t < expWeight p.1 * i}
  rw [htail, ← mul_assoc, ← expWeight_add]
  congr 2
  ring

/-- The exponential weighting of the excess perpetuity tail gives a nonnegative renewal
defect. This is the renewal equation for the weighted tail. -/
theorem weightedLogTail_renewal_equation
    (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    (β : ℝ) (hlaw : ∀ t, D (Ioi (expWeight t)) = perpetuityTail M D t) (t : ℝ) :
    weightedLogTail D β t =
      expWeight (β * t) * (perpetuityTail M D t - productTail M D t) +
        ∫⁻ z, weightedLogTail D β (t - z) ∂tiltedLogMultiplier M β := by
  have hle : productTail M D t ≤ perpetuityTail M D t :=
    lintegral_mono fun p => measure_mono fun i h => by
      change expWeight t < p.2 + expWeight p.1 * i
      exact (show expWeight t < expWeight p.1 * i from h).trans_le le_add_self
  rw [lintegral_weightedLogTail_tiltedLogMultiplier, ← mul_add, tsub_add_cancel_of_le hle,
    weightedLogTail, hlaw]

open N5 N13 BGW.Skorokhod
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiRestart

/-- The probability law of the unkilled Lamperti lifetime under the canonical driver. -/
noncomputable def spineLifetimeLaw (Q : Measure ZeroDriver) (α : ℝ) : Measure ℝ≥0∞ :=
  Q.map (fun f => lampertiTotal α f.1.1 ⊤)

/-- The joint law of the log multiplier and the elapsed clock at an independent
exponential time of rate `-a`. -/
noncomputable def spineCutLaw (Q : Measure ZeroDriver) (α a : ℝ) : Measure (ℝ × ℝ≥0∞) :=
  ((switchTimeLaw a).prod Q).map (fun p => (-α * p.2.1.1 p.1, clock (-α) p.2.1.1 p.1))

theorem measurable_spineCutData {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) :
    Measurable (fun p : ℝ≥0 × ZeroDriver => (-α * p.2.1.1 p.1, clock (-α) p.2.1.1 p.1)) := by
  have hZ : Measurable (fun p : ℝ≥0 × ZeroDriver => p.2.1.1 p.1) :=
    DLoc.measurable_eval₂.comp
      ((measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst)
  have hC : Measurable (fun p : ℝ≥0 × ZeroDriver => clock (-α) p.2.1.1 p.1) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock h.cadlag h.measurable
      (-α)).comp measurable_swap
  exact (hZ.const_mul (-α)).prodMk hC

/-- The lifetime law tested against an arbitrary nonnegative measurable function. -/
theorem lintegral_spineLifetimeLaw_perpetuity {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) {a : ℝ} (ha : a < 0) {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y, G y ∂spineLifetimeLaw Q α) =
      ∫⁻ p, ∫⁻ i, G (p.2 + expWeight p.1 * i) ∂spineLifetimeLaw Q α ∂spineCutLaw Q α a := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  let L (f : ZeroDriver) := lampertiTotal α f.1.1 ⊤
  let D := spineLifetimeLaw Q α
  let B (p : ℝ≥0 × ZeroDriver) := (-α * p.2.1.1 p.1, clock (-α) p.2.1.1 p.1)
  have hL : Measurable L :=
    (measurable_dloc_lampertiTotal α).comp (measurable_const.prodMk measurable_subtype_coe)
  have hB : Measurable B := measurable_spineCutData h α
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 h.isProbabilityMeasure
  have htest : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ≥0∞ =>
      G (q.1.2 + expWeight q.1.1 * q.2)) :=
    hG.comp (measurable_fst.snd.add ((measurable_expWeight.comp measurable_fst.fst).mul measurable_snd))
  have hF := htest.lintegral_prod_right' (ν := D)
  change (∫⁻ y, G y ∂Q.map L) = ∫⁻ p, ∫⁻ i, G (p.2 + expWeight p.1 * i) ∂D
    ∂((switchTimeLaw a).prod Q).map B
  rw [lintegral_map hG hL, lintegral_lampertiTotal_exponential_split h α ha hG,
    lintegral_map hF hB]
  have hTon := lintegral_prod (μ := switchTimeLaw a) (ν := Q) (fun p => ∫⁻ i, G ((B p).2 + expWeight (B p).1 * i) ∂D)
    (hF.comp hB).aemeasurable
  rw [hTon]
  refine lintegral_congr fun s => lintegral_congr fun f => ?_
  have hfactor : (timeFactor (-α) f.1.1 s : ℝ≥0∞) = expWeight (-α * f.1.1 s) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hfactor]
  exact (lintegral_map (hG.comp (measurable_const.add (measurable_const.mul measurable_id))) hL).symm

/-- The perpetuity identity for the canonical spine lifetime and its exponential cut law. -/
theorem spineLifetimeLaw_perpetuityTail {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) {a : ℝ} (ha : a < 0) (t : ℝ) :
    spineLifetimeLaw Q α (Ioi (expWeight t)) =
      perpetuityTail (spineCutLaw Q α a) (spineLifetimeLaw Q α) t := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  let L (f : ZeroDriver) := lampertiTotal α f.1.1 ⊤
  let D := spineLifetimeLaw Q α
  let B (p : ℝ≥0 × ZeroDriver) := (-α * p.2.1.1 p.1, clock (-α) p.2.1.1 p.1)
  have hL : Measurable L :=
    (measurable_dloc_lampertiTotal α).comp (measurable_const.prodMk measurable_subtype_coe)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 h.isProbabilityMeasure
  have hB : Measurable B := measurable_spineCutData h α
  let S := Ioi (expWeight t)
  let F (p : ℝ × ℝ≥0∞) := D {i | expWeight t < p.2 + expWeight p.1 * i}
  have hgeom : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ≥0∞ =>
      q.1.2 + expWeight q.1.1 * q.2) :=
    measurable_fst.snd.add ((measurable_expWeight.comp measurable_fst.fst).mul measurable_snd)
  have hF : Measurable F :=
    measurable_measure_prodMk_left ((measurableSet_lt measurable_const hgeom))
  have hG : Measurable (S.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioi
  calc
    _ = ∫⁻ f, S.indicator 1 (L f) ∂Q := by
      change D S = _
      rw [← lintegral_indicator_one measurableSet_Ioi]
      exact lintegral_map hG hL
    _ = ∫⁻ s, ∫⁻ f, ∫⁻ g, S.indicator 1
        (clock (-α) f.1.1 s + (timeFactor (-α) f.1.1 s : ℝ≥0∞) * L g)
        ∂Q ∂Q ∂switchTimeLaw a := lintegral_lampertiTotal_exponential_split h α ha hG
    _ = ∫⁻ s, ∫⁻ f, F (B (s, f)) ∂Q ∂switchTimeLaw a := by
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro f
      have hfactor : (timeFactor (-α) f.1.1 s : ℝ≥0∞) = expWeight (-α * f.1.1 s) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
      have htest : Measurable (fun i => S.indicator 1 ((B (s, f)).2 + expWeight (B (s, f)).1 * i)) :=
        hG.comp (measurable_const.add (measurable_const.mul measurable_id))
      rw [hfactor]
      change (∫⁻ g, S.indicator 1 ((B (s, f)).2 + expWeight (B (s, f)).1 * L g) ∂Q) = _
      rw [← lintegral_map htest hL]
      let Z := {i : ℝ≥0∞ | expWeight t < (B (s, f)).2 + expWeight (B (s, f)).1 * i}
      have hZ : MeasurableSet Z := measurableSet_lt measurable_const
        (show Measurable (fun i : ℝ≥0∞ => (B (s, f)).2 + expWeight (B (s, f)).1 * i) by fun_prop)
      change _ = D Z
      rw [← lintegral_indicator_one hZ]
      apply lintegral_congr
      intro i
      by_cases hi : i ∈ Z
      · have hi' : (B (s, f)).2 + expWeight (B (s, f)).1 * i ∈ S := hi
        rw [indicator_of_mem hi, indicator_of_mem hi']
        rfl
      · have hi' : (B (s, f)).2 + expWeight (B (s, f)).1 * i ∉ S := hi
        rw [indicator_of_notMem hi, indicator_of_notMem hi']
    _ = _ := by
      change _ = ∫⁻ p, F p ∂((switchTimeLaw a).prod Q).map B
      have htest : Measurable (fun p => F (B p)) := hF.comp hB
      rw [lintegral_map hF hB, lintegral_prod _ htest.aemeasurable]


/-- The weighted logarithmic tail of the Lamperti lifetime satisfies the renewal equation
with the tilt of the canonical log multiplier. -/
theorem spineLifetime_weightedLogTail_renewal_equation {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α β : ℝ) {a : ℝ} (ha : a < 0) (t : ℝ) :
    let M := spineCutLaw Q α a
    let D := spineLifetimeLaw Q α
    weightedLogTail D β t =
      expWeight (β * t) * (perpetuityTail M D t - productTail M D t) +
        ∫⁻ z, weightedLogTail D β (t - z) ∂tiltedLogMultiplier M β :=
  weightedLogTail_renewal_equation _ _ β (spineLifetimeLaw_perpetuityTail h α ha) t


end GrowthFragmentationMartingales.N22
