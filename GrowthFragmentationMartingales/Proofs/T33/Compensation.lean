/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Predictable

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N13

open N4 (preJumpPath)

private theorem measurable_time_preJumpPath :
    Measurable (fun p : ℝ≥0 × Path => (p.1, preJumpPath p.2 p.1)) :=
  measurable_fst.prodMk (Measurable.of_eval fun r =>
    ((measurable_pi_apply r).comp measurable_snd).ite
      (measurableSet_lt measurable_const measurable_fst) measurable_const)

private noncomputable def historyJumpMeasure (f : DLoc) : Measure ((ℝ≥0 × Path) × ℝ) :=
  Measure.sum fun s : jumpTimes f.1 =>
      Measure.dirac ((s.1, preJumpPath f.1 s.1), signedJump f.1 s.1)

private theorem measurable_historyJumpMeasure : Measurable historyJumpMeasure := by
  have hD : Measurable (fun f : DLoc => f.1) :=
    Measurable.of_eval fun t => DLoc.measurable_eval t
  have hj : Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
    DLoc.measurable_eval₂.sub
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2)
  exact BGW.StableTrees.measurable_sum_dirac_at_jumps
      (P := fun p => p.2 ∈ jumpTimes p.1.1)
      (F := fun p => ((p.2, preJumpPath p.1.1 p.2), signedJump p.1.1 p.2))
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_eq_fun hj measurable_const).compl)
      ((measurable_time_preJumpPath.comp
        (measurable_snd.prodMk (hD.comp measurable_fst))).prodMk hj)
      (fun _ _ hs => ⟨hs.1, sub_ne_zero.mp hs.2⟩)

private noncomputable def before (H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞) (l : ℝ≥0∞) (p : (ℝ≥0 × Path) × ℝ) :=
  if (p.1.1 : ℝ≥0∞) < l then H p else 0

private theorem measurable_before {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hH : Measurable H)
    (l : ℝ≥0∞) : Measurable (before H l) := hH.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst.fst) measurable_const)
    measurable_const

private noncomputable def historyIntegral (H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞)
    (p : ℝ≥0∞ × DLoc) := ∫⁻ m, before H p.1 m ∂historyJumpMeasure p.2

private theorem measurable_historyIntegral {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞}
    (hH : Measurable H) : Measurable (historyIntegral H) := by
  let cut (r : ℚ) : ℝ≥0∞ := (Real.toNNReal (r : ℝ) : ℝ≥0∞)
  let V (l : ℝ≥0∞) (r : ℚ) (m : (ℝ≥0 × Path) × ℝ) :=
    if cut r < l then before H (cut r) m else 0
  have hV (l : ℝ≥0∞) (r : ℚ) : Measurable (V l r) := by
    by_cases hr : cut r < l <;> simp [V, hr, measurable_before hH]
  have hdir (l : ℝ≥0∞) : Directed (· ≤ ·) (V l) := by
    have hcompare {a b : ℚ} (hab : cut a ≤ cut b) (hb : cut b < l) : V l a ≤ V l b := by
      intro m
      by_cases hm : (m.1.1 : ℝ≥0∞) < cut a
      · simp [V, before, hab.trans_lt hb, hb, hm, hm.trans_le hab]
      · simp [V, before, hm]
    intro a b
    by_cases ha : cut a < l
    · by_cases hb : cut b < l
      · rcases le_total (cut a) (cut b) with hab | hba
        · exact ⟨b, hcompare hab hb, le_rfl⟩
        · exact ⟨a, le_rfl, hcompare hba ha⟩
      · exact ⟨a, le_rfl, fun m => by simp [V, hb]⟩
    · exact ⟨b, fun m => by simp [V, ha], le_rfl⟩
  have hsup (l : ℝ≥0∞) (m : (ℝ≥0 × Path) × ℝ) : before H l m = ⨆ r, V l r m := by
    apply le_antisymm
    · by_cases hm : (m.1.1 : ℝ≥0∞) < l
      · obtain ⟨r, _, hmr, hrl⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hm
        exact le_iSup_of_le r (by
          simp [V, before, hm, show (m.1.1 : ℝ≥0∞) < cut r from hmr, show cut r < l from hrl])
      · simp [before, hm]
    · refine iSup_le fun r => ?_
      by_cases hr : cut r < l
      · by_cases hm : (m.1.1 : ℝ≥0∞) < cut r
        · simp [V, before, hr, hm, hm.trans hr]
        · simp [V, before, hr, hm]
      · simp [V, hr]
  have he (p : ℝ≥0∞ × DLoc) :
      historyIntegral H p = ⨆ r, if cut r < p.1 then (∫⁻ m, before H (cut r) m ∂historyJumpMeasure p.2) else 0 := by
    unfold historyIntegral
    conv_lhs => arg 2; intro m; rw [hsup]
    rw [lintegral_iSup_directed_of_measurable (hV p.1) (hdir p.1)]
    refine iSup_congr fun r => ?_
    by_cases hr : cut r < p.1 <;> simp [V, hr]
  rw [show historyIntegral H = _ from funext he]
  exact Measurable.iSup fun r =>
    ((Measure.measurable_lintegral (measurable_before hH (cut r))).comp (measurable_historyJumpMeasure.comp measurable_snd)).ite
      (measurableSet_lt measurable_const measurable_fst) measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- Compensation of a test of the strict history and the signed mark, restricted to live jumps.
Independent killing becomes the survival factor at the deterministic integration time. -/
theorem compensation_preJumpPath_killed (hξ : IsDriver c ξ ζ μ)
    {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v, ∑' s : jumpTimes (ξ v),
      if (s.1 : ℝ≥0∞) < ζ v then
        H ((s.1, preJumpPath (ξ v) s.1), signedJump (ξ v) s.1) else 0 ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (-(c.killing * s))) *
        (∫⁻ v, ∫⁻ y, H ((s, preJumpPath (ξ v) s), y) ∂c.levy ∂μ) ∂lebNN := by
  let := hξ.isProbabilityMeasure
  let := N4.sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  let Z := N4.driverPath hξ
  have hZ : Measurable Z := N4.measurable_driverPath hξ
  have hζ := hξ.measurable_lifetime
  have hy : Measurable ξ := Measurable.of_eval hξ.measurable
  have hind : IndepFun ζ Z μ := by
    apply indep_of_indep_of_le hξ.indepFun_lifetime le_rfl
    change MeasurableSpace.comap Z (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap ξ inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun f : Path => f t) ∘ ξ) inferInstance ≤
      MeasurableSpace.comap ξ inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
  let B (p : ℝ≥0 × Ω) := ∫⁻ y, H ((p.1, preJumpPath (ξ p.2) p.1), y) ∂c.levy
  have hB : Measurable B :=
    (hH.comp ((measurable_time_preJumpPath.comp
      (measurable_fst.fst.prodMk (hy.comp measurable_fst.snd))).prodMk
        measurable_snd)).lintegral_prod_right'
  let D (p : ℝ≥0∞ × ℝ≥0) : ℝ≥0∞ :=
    if (p.2 : ℝ≥0∞) < p.1 then ∫⁻ v, B (p.2, v) ∂μ else 0
  have hD' : Measurable D :=
    (hB.lintegral_prod_right'.comp measurable_snd).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_fst)
      measurable_const
  have hsum (l : ℝ≥0∞) (v : Ω) :
      historyIntegral H (l, Z v) = ∑' s : jumpTimes (ξ v),
        if (s.1 : ℝ≥0∞) < l then
          H ((s.1, preJumpPath (ξ v) s.1), signedJump (ξ v) s.1) else 0 := by
    change (∫⁻ m, before H l m ∂historyJumpMeasure (Z v)) = _
    rw [historyJumpMeasure, lintegral_sum_measure]
    exact tsum_congr fun _ => lintegral_dirac' _ (measurable_before hH l)
  have hfixed (l : ℝ≥0∞) :
      (∫⁻ y, historyIntegral H (l, y) ∂μ.map Z) = ∫⁻ s in Ioi (0 : ℝ≥0), D (l, s) ∂lebNN := by
    let H' (p : (ℝ≥0 × Path) × ℝ) :=
      if (p.1.1 : ℝ≥0∞) < l then H p else 0
    have hH' : Measurable H' := hH.ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst.fst) measurable_const)
      measurable_const
    have hAl : Measurable (fun y : DLoc => historyIntegral H (l, y)) :=
      (measurable_historyIntegral hH).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hAl hZ,
      lintegral_congr (hsum l), N4.compensation_preJumpPath hξ hH']
    apply lintegral_congr
    intro s
    by_cases hs : (s : ℝ≥0∞) < l <;> simp [H', D, B, hs]
  calc
    _ = ∫⁻ v, historyIntegral H (ζ v, Z v) ∂μ := lintegral_congr fun v => (hsum (ζ v) v).symm
    _ = ∫⁻ p, historyIntegral H p ∂(μ.map ζ).prod (μ.map Z) := by
      rw [← hind.map_prod_eq_prod_map_map hζ.aemeasurable hZ.aemeasurable]
      exact (lintegral_map (measurable_historyIntegral hH) (hζ.prodMk hZ)).symm
    _ = ∫⁻ l, ∫⁻ s in Ioi (0 : ℝ≥0), D (l, s) ∂lebNN ∂μ.map ζ := by
      rw [lintegral_prod _ (measurable_historyIntegral hH).aemeasurable]
      simp_rw [hfixed]
    _ = ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ l, D (l, s) ∂μ.map ζ ∂lebNN :=
      lintegral_lintegral_swap hD'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      have hDs : Measurable (fun l : ℝ≥0∞ => D (l, s)) :=
        hD'.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_map hDs hζ]
      change (∫⁻ v, D (ζ v, s) ∂μ) = _
      rw [show (fun v => D (ζ v, s)) =
        {v | (s : ℝ≥0∞) < ζ v}.indicator (fun _ => ∫⁻ v, B (s, v) ∂μ) from by
          funext v
          by_cases hv : (s : ℝ≥0∞) < ζ v <;> simp [D, hv],
        lintegral_indicator (measurableSet_lt measurable_const hζ), lintegral_const,
        Measure.restrict_apply_univ, hξ.lifetime_gt, mul_comm]

end GrowthFragmentationMartingales.N13
