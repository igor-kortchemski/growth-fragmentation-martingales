/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SpineSplit

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Skorokhod N4 N5 N6 N13
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.LampertiRestart

private theorem clock_driverPrefix (α : ℝ) (s : ℝ≥0) (f : DLoc) :
    clock (-α) (driverPrefix s f).1 s = clock (-α) f.1 s := by
  unfold clock
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hrs : r.toNNReal ≤ s := by
    exact_mod_cast (show (r.toNNReal : ℝ) ≤ s by
      rw [Real.coe_toNNReal _ hr.1.le]
      exact hr.2)
  change ENNReal.ofReal (Real.exp (-α * f.1 (min r.toNNReal s))) = _
  rw [min_eq_left hrs]

private theorem measurable_clockMultiplier (α : ℝ) :
    Measurable (fun p : DLoc × ℝ≥0 => ((timeFactor (-α) p.1.1 p.2 : ℝ≥0) : ℝ≥0∞)) := by
  have h := (DLoc.measurable_eval₂.const_mul (-α)).exp.ennreal_ofReal
  convert h using 1
  funext p
  rw [← ENNReal.ofReal_coe_nnreal]
  exact congrArg ENNReal.ofReal rfl

/-- At deterministic driver time, the centered future contributes an independent copy of the
lifetime. The elapsed clock and the multiplier retain their joint law. -/
theorem lintegral_lampertiTotal_split {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) (s : ℝ≥0) {H : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ f, H (clock (-α) f.1.1 s, timeFactor (-α) f.1.1 s, lampertiTotal α f.1.1 ⊤) ∂Q) =
      ∫⁻ f, ∫⁻ g, H (clock (-α) f.1.1 s, timeFactor (-α) f.1.1 s,
        clock (-α) f.1.1 s + (timeFactor (-α) f.1.1 s : ℝ≥0∞) * lampertiTotal α g.1.1 ⊤) ∂Q ∂Q := by
  let _ := h.isProbabilityMeasure
  let P (f : ZeroDriver) := driverPrefix s f.1
  let U (f : ZeroDriver) := motherShift s f
  let K (p : DLoc × ZeroDriver) :=
    let b := clock (-α) p.1.1 s
    let a : ℝ≥0∞ := timeFactor (-α) p.1.1 s
    H (b, a, b + a * lampertiTotal α p.2.1.1 ⊤)
  have hP : Measurable P := (measurable_driverPrefix s).comp measurable_subtype_coe
  have hU : Measurable U := measurable_motherShift.comp (measurable_const.prodMk measurable_id)
  have hK : Measurable K := by
    have hb := (measurable_dloc_clock (-α) s).comp (measurable_fst : Measurable (Prod.fst : DLoc × ZeroDriver → DLoc))
    have ha := (measurable_clockMultiplier α).comp
      ((measurable_fst : Measurable (Prod.fst : DLoc × ZeroDriver → DLoc)).prodMk (measurable_const (a := s)))
    have hL := (measurable_dloc_lampertiTotal α).comp
      ((measurable_const (a := (⊤ : ℝ≥0∞))).prodMk (measurable_subtype_coe.comp (measurable_snd :
        Measurable (Prod.snd : DLoc × ZeroDriver → ZeroDriver))))
    exact hH.comp (hb.prodMk (ha.prodMk (hb.add (ha.mul hL))))
  have he (f : ZeroDriver) : K (P f, U f) =
      H (clock (-α) f.1.1 s, timeFactor (-α) f.1.1 s, lampertiTotal α f.1.1 ⊤) := by
    have hclock := clock_driverPrefix α s f.1
    have hfactor : timeFactor (-α) (P f).1 s = timeFactor (-α) f.1.1 s := by
      unfold timeFactor
      congr 3
      change f.1.1 (min s s) = f.1.1 s
      rw [min_self]
    dsimp only [K]
    rw [hfactor, hclock]
    have hr := lampertiTotal_restart (α := α) f.1.2 (a := s) ENNReal.coe_lt_top
    rw [ENNReal.top_sub_coe] at hr
    exact congrArg (fun y => H (clock (-α) f.1.1 s, timeFactor (-α) f.1.1 s, y))
      (show clock (-α) f.1.1 s + (timeFactor (-α) f.1.1 s : ℝ≥0∞) *
        lampertiTotal α (U f).1.1 ⊤ = lampertiTotal α f.1.1 ⊤ from hr.symm)
  calc
    _ = ∫⁻ f, K (P f, U f) ∂Q := lintegral_congr (fun f => (he f).symm)
    _ = ∫⁻ p, K p ∂(Q.map P).prod Q := by
      rw [← map_motherPrefix_shift h s, lintegral_map hK (hP.prodMk hU)]
    _ = ∫⁻ f, ∫⁻ g, K (P f, g) ∂Q ∂Q := by
      rw [lintegral_prod _ hK.aemeasurable, lintegral_map hK.lintegral_prod_right' hP]
    _ = _ := by
      apply lintegral_congr
      intro f
      apply lintegral_congr
      intro g
      dsimp only [K]
      rw [show clock (-α) (P f).1 s = _ from clock_driverPrefix α s f.1]
      have hfactor : timeFactor (-α) (P f).1 s = timeFactor (-α) f.1.1 s := by
        unfold timeFactor
        congr 3
        change f.1.1 (min s s) = f.1.1 s
        rw [min_self]
      rw [hfactor]

/-- At an independent exponential time the lifetime has the perpetuity law
`B + A I'`, with the independent lifetime copy `I'` and the joint cut data `(B,A)`. -/
theorem lintegral_lampertiTotal_exponential_split {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) {a : ℝ} (ha : a < 0) {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ f, G (lampertiTotal α f.1.1 ⊤) ∂Q) =
      ∫⁻ s, ∫⁻ f, ∫⁻ g, G
        (clock (-α) f.1.1 s + (timeFactor (-α) f.1.1 s : ℝ≥0∞) * lampertiTotal α g.1.1 ⊤)
        ∂Q ∂Q ∂switchTimeLaw a := by
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have he (s : ℝ≥0) := lintegral_lampertiTotal_split h α s
    (H := fun p => G p.2.2) (hG.comp (measurable_snd.comp measurable_snd))
  simp_rw [← he, lintegral_const, measure_univ, mul_one]

end GrowthFragmentationMartingales.N22
