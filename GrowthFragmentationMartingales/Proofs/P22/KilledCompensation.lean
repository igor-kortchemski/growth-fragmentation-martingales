/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.LevyMoments

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpMeasure jumpTimes signedJump
  measurable_jumpMeasure lintegral_jumpMeasure)

namespace GrowthFragmentationMartingales.N5

local notation "Mark" => ℝ≥0 × ℝ × ℝ

private noncomputable def before (z : ℝ≥0∞) (H : Mark → ℝ≥0∞) (p : Mark) : ℝ≥0∞ :=
  if (p.1 : ℝ≥0∞) < z then H p else 0

private theorem measurable_before {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : ℝ≥0∞ × Mark => before p.1 H p.2) :=
  (hH.comp measurable_snd).ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.fst) measurable_fst)
    measurable_const

/-- A lifetime-truncated jump integral is jointly measurable in the path and the lifetime. -/
private theorem measurable_killed_jumpIntegral {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : ℝ≥0∞ × DLoc => ∫⁻ m, before p.1 H m ∂jumpMeasure p.2) := by
  classical
  let cut (r : ℚ) : ℝ≥0∞ := (Real.toNNReal (r : ℝ) : ℝ≥0∞)
  let W (r : ℚ) (m : Mark) := if (m.1 : ℝ≥0∞) < cut r then H m else 0
  have hW (r : ℚ) : Measurable (W r) := (measurable_before hH).comp
    (measurable_const.prodMk measurable_id)
  let V (z : ℝ≥0∞) (r : ℚ) (m : Mark) := if cut r < z then W r m else 0
  have hV (z : ℝ≥0∞) (r : ℚ) : Measurable (V z r) := by
    by_cases hr : cut r < z <;> simp [V, hr, hW]
  have hdir (z : ℝ≥0∞) : Directed (· ≤ ·) (V z) := by
    intro a b
    have hcompare {a b : ℚ} (h : cut a ≤ cut b) (hb : cut b < z) : V z a ≤ V z b := by
      intro m
      by_cases hm : (m.1 : ℝ≥0∞) < cut a
      · simp [V, W, h.trans_lt hb, hb, hm, hm.trans_le h]
      · simp [V, W, hm]
    by_cases ha : cut a < z
    · by_cases hb : cut b < z
      · rcases le_total (cut a) (cut b) with hab | hba
        · exact ⟨b, hcompare hab hb, le_rfl⟩
        · exact ⟨a, le_rfl, hcompare hba ha⟩
      · exact ⟨a, le_rfl, fun m => by simp [V, hb]⟩
    · exact ⟨b, fun m => by simp [V, ha], le_rfl⟩
  have hsup (z : ℝ≥0∞) (m : Mark) : before z H m = ⨆ r, V z r m := by
    apply le_antisymm
    · by_cases hm : (m.1 : ℝ≥0∞) < z
      · obtain ⟨r, _, hmr, hrz⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hm
        exact le_iSup_of_le r (by simp [before, V, W, hm, show (m.1 : ℝ≥0∞) < cut r from hmr, show cut r < z from hrz])
      · simp [before, hm]
    · refine iSup_le fun r => ?_
      by_cases hrz : cut r < z
      · by_cases hmr : (m.1 : ℝ≥0∞) < cut r
        · simp [V, W, before, hrz, hmr, hmr.trans hrz]
        · simp [V, W, hrz, hmr]
      · simp [V, hrz]
  have he (p : ℝ≥0∞ × DLoc) :
      (∫⁻ m, before p.1 H m ∂jumpMeasure p.2) =
        ⨆ r, if cut r < p.1 then (∫⁻ m, W r m ∂jumpMeasure p.2) else 0 := by
    simp_rw [hsup]
    rw [lintegral_iSup_directed_of_measurable (hV p.1) (hdir p.1)]
    refine iSup_congr fun r => ?_
    by_cases hr : cut r < p.1 <;> simp [V, hr]
  simp_rw [he]
  refine Measurable.iSup fun r => ?_
  exact ((Measure.measurable_lintegral (hW r)).comp
    (measurable_jumpMeasure.comp measurable_snd)).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

/-- The sum of any measurable mark weight over the jumps strictly before a lifetime. -/
theorem measurable_killed_jumpSum {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : ℝ≥0∞ × DLoc => ∑' s : jumpTimes p.2.1,
      if (s.1 : ℝ≥0∞) < p.1 then H (s.1, Function.leftLim p.2.1 s.1, signedJump p.2.1 s.1)
      else 0) := by
  convert measurable_killed_jumpIntegral hH using 1
  funext p
  have hm : Measurable (before p.1 H) :=
    (measurable_before hH).comp (measurable_const.prodMk measurable_id)
  exact (lintegral_jumpMeasure p.2 hm).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

/-- Compensation with independent killing, using the strict survival condition at a jump. -/
theorem compensation_killed (hξ : IsDriver c ξ ζ μ) {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ w, ∑' s : jumpTimes (ξ w),
        (if (s.1 : ℝ≥0∞) < ζ w then H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1)
          else 0) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, ∫⁻ z,
        (if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, z) else 0) ∂c.levy ∂μ ∂lebNN := by
  let := hξ.isProbabilityMeasure
  let := N4.sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  let Z := N4.driverPath hξ
  have hZ : Measurable Z := N4.measurable_driverPath hξ
  have hζ := hξ.measurable_lifetime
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
    exact MeasurableSpace.comap_mono (show Measurable (fun f : Path => f t) from measurable_pi_apply t).comap_le
  let A (p : ℝ≥0∞ × DLoc) := ∫⁻ m, before p.1 H m ∂jumpMeasure p.2
  have hA : Measurable A := measurable_killed_jumpIntegral hH
  let B (p : ℝ≥0∞ × ℝ≥0 × DLoc) := ∫⁻ z, before p.1 H (p.2.1, p.2.2.1 p.2.1, z) ∂c.levy
  have hB : Measurable B := by
    unfold B
    refine Measurable.lintegral_prod_right' (f := fun p : (ℝ≥0∞ × ℝ≥0 × DLoc) × ℝ =>
      before p.1.1 H (p.1.2.1, p.1.2.2.1 p.1.2.1, p.2)) ?_
    exact (measurable_before hH).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        ((DLoc.measurable_eval₂.comp
          (measurable_fst.snd.snd.prodMk measurable_fst.snd.fst)).prodMk measurable_snd)))
  have hfixed (l : ℝ≥0∞) :
      (∫⁻ y, A (l, y) ∂μ.map Z) =
        ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ y, B (l, s, y) ∂μ.map Z ∂lebNN := by
    have hAl : Measurable (fun y : DLoc => A (l, y)) :=
      hA.comp (measurable_const.prodMk measurable_id)
    have hBls (s : ℝ≥0) : Measurable (fun y : DLoc => B (l, s, y)) :=
      hB.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_map hAl hZ]
    simp_rw [lintegral_map (hBls _) hZ]
    have htest : Measurable (before l H) :=
      (measurable_before hH).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ w, ∫⁻ m, before l H m ∂jumpMeasure (Z w) ∂μ) = _
    simp_rw [lintegral_jumpMeasure _ htest]
    exact N4.compensation hξ htest
  have hBswap : Measurable (fun p : ℝ≥0∞ × ℝ≥0 => ∫⁻ y, B (p.1, p.2, y) ∂μ.map Z) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (ℝ≥0∞ × ℝ≥0) × DLoc =>
      B (p.1.1, p.1.2, p.2)) ?_
    exact hB.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  calc
    _ = ∫⁻ w, A (ζ w, Z w) ∂μ := by
      apply lintegral_congr
      intro w
      have htest : Measurable (before (ζ w) H) :=
        (measurable_before hH).comp (measurable_const.prodMk measurable_id)
      exact (lintegral_jumpMeasure (Z w) htest).symm
    _ = ∫⁻ p, A p ∂(μ.map ζ).prod (μ.map Z) := by
      rw [← hind.map_prod_eq_prod_map_map hζ.aemeasurable hZ.aemeasurable]
      exact (lintegral_map hA (hζ.prodMk hZ)).symm
    _ = ∫⁻ l, ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ y, B (l, s, y) ∂μ.map Z ∂lebNN ∂μ.map ζ := by
      rw [lintegral_prod _ hA.aemeasurable]
      simp_rw [hfixed]
    _ = ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ l, ∫⁻ y, B (l, s, y) ∂μ.map Z ∂μ.map ζ ∂lebNN :=
      lintegral_lintegral_swap hBswap.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      have hBs : Measurable (fun p : ℝ≥0∞ × DLoc => B (p.1, s, p.2)) :=
        hB.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      rw [← lintegral_prod _ hBs.aemeasurable,
        ← hind.map_prod_eq_prod_map_map hζ.aemeasurable hZ.aemeasurable]
      exact lintegral_map hBs (hζ.prodMk hZ)

end GrowthFragmentationMartingales.N5
