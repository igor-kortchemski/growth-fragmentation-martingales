/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableKernel

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

/-- The stable path restart identity at a deterministic time, for a test
depending on its entire observed past and centered future. -/
theorem lintegral_stable_restart (hX : IsStableProcess θ ρ C X μ) (s : ℝ≥0)
    {G : (Iic s → ℝ) × DLoc → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, G ((fun u : Iic s => X ω u), DLoc.shift s (stableCadlagPath hX ω)) ∂μ) =
      ∫⁻ ω, ∫⁻ ω', G ((fun u : Iic s => X ω u), stableCadlagPath hX ω') ∂μ ∂μ := by
  let Y (ω : Ω) (u : Iic s) := X ω u
  let R (ω : Ω) := DLoc.shift s (stableCadlagPath hX ω)
  let D := stableCadlagPath hX
  let := hX.isProbabilityMeasure
  have hY : Measurable Y := measurable_pi_iff.mpr fun u => hX.measurable u
  have hD : Measurable D := measurable_stableCadlagPath hX
  have hR : Measurable R := (measurable_stable_shift s).comp hD
  have hprod := (indepFun_stable_past_shift hX s).map_prod_eq_prod_map_map
    hY.aemeasurable hR.aemeasurable
  change (∫⁻ ω, G (Y ω, R ω) ∂μ) = ∫⁻ ω, ∫⁻ ω', G (Y ω, D ω') ∂μ ∂μ
  rw [← lintegral_map hG (hY.prodMk hR), hprod, stable_shift_cadlagLaw hX s,
    lintegral_prod _ hG.aemeasurable]
  have hpart : Measurable (fun p => ∫⁻ z, G (p, z) ∂μ.map D) := hG.lintegral_prod_right'
  rw [lintegral_map hpart hY]
  apply lintegral_congr
  intro w
  exact lintegral_map (hG.comp measurable_prodMk_left) hD

noncomputable def pastInf {s : ℝ≥0} (f : Iic s → ℝ) : ℝ :=
  ⨅ q : ℚ, if h : 0 ≤ q ∧ (q : ℝ) ≤ (s : ℝ) then f ⟨Real.toNNReal q, by
    have hq : 0 ≤ (q : ℝ) := by exact_mod_cast h.1
    change Real.toNNReal q ≤ s
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq]
    exact h.2⟩ else f ⟨s, le_rfl⟩

theorem measurable_pastInf (s : ℝ≥0) : Measurable (pastInf (s := s)) := by
  unfold pastInf
  apply Measurable.iInf
  intro q
  split_ifs
  all_goals exact measurable_pi_apply _

theorem pastInf_eq (p : DLoc) (s : ℝ≥0) :
    pastInf (fun u : Iic s => p.1 u) = runningInfLoc p s := by
  rw [runningInfLoc_eq_iInf_rat]
  unfold pastInf
  congr 1

private theorem stableWeight_add (p : DLoc) (e : ℝ) {x : ℝ} (hx : 0 < x) (s t : ℝ≥0) :
    stableWeight e x (s + t) p =
      stableWeight e x s p * stableWeight e (x + p.1 s) t (DLoc.shift s p) := by
  have hs : runningInfLoc p s ≤ p.1 s := runningInfLoc_le_eval p s ⟨s, le_rfl⟩
  have ht : runningInfLoc (DLoc.shift s p) t ≤ p.1 (s + t) - p.1 s :=
    runningInfLoc_le_eval (DLoc.shift s p) t ⟨t, le_rfl⟩
  let y := x + p.1 s
  have he : x + runningInfLoc p (s + t) =
      min (x + runningInfLoc p s) (y + runningInfLoc (DLoc.shift s p) t) := by
    rw [runningInfLoc_add, add_min]
    dsimp [y]
    exact congrArg (min (x + runningInfLoc p s)) (add_assoc _ _ _).symm
  have hcond : 0 < x + runningInfLoc p (s + t) ↔
      0 < x + runningInfLoc p s ∧ 0 < y + runningInfLoc (DLoc.shift s p) t := by
    rw [he, lt_min_iff]
  unfold stableWeight
  by_cases ha : 0 < x + runningInfLoc p s
  · have hy : 0 < y := by dsimp [y]; linarith
    by_cases hb : 0 < y + runningInfLoc (DLoc.shift s p) t
    · rw [ite_eq_left (hcond.mpr ⟨ha, hb⟩), ite_eq_left ha, ite_eq_left hb]
      have hlast : 0 ≤ y + (p.1 (s + t) - p.1 s) := by linarith
      have hratio : ((x + p.1 s) / x) * ((y + (p.1 (s + t) - p.1 s)) / y) =
          (x + p.1 (s + t)) / x := by
        dsimp only [y] at *
        field_simp [hy.ne']
        ring
      change ENNReal.ofReal (((x + p.1 (s + t)) / x) ^ e) =
        ENNReal.ofReal ((y / x) ^ e) * ENNReal.ofReal (((y + (p.1 (s + t) - p.1 s)) / y) ^ e)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
        ← Real.mul_rpow (div_nonneg hy.le hx.le) (div_nonneg hlast hy.le), hratio]
    · rw [ite_eq_right (fun h => hb (hcond.mp h).2), ite_eq_left ha, ite_eq_right hb, mul_zero]
  · rw [ite_eq_right (fun h => ha (hcond.mp h).1), ite_eq_right ha, zero_mul]

/-- The survival-weighted stable transition measures satisfy Chapman–Kolmogorov.
Conservativity or a subprobability bound is a separate condition on the chosen power. -/
theorem stableWeightedLaw_add (hX : IsStableProcess θ ρ C X μ)
    (e : ℝ) {x : ℝ} (hx : 0 < x) (s t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    stableWeightedLaw hX e (s + t) x B =
      ∫⁻ y, stableWeightedLaw hX e t y B ∂stableWeightedLaw hX e s x := by
  let f : ℝ → ℝ≥0∞ := B.indicator 1
  let Y (ω : Ω) (u : Iic s) := X ω u
  let v : Iic s := ⟨s, le_rfl⟩
  let w (a : Iic s → ℝ) : ℝ≥0∞ :=
    if 0 < x + pastInf a then ENNReal.ofReal (((x + a v) / x) ^ e) else 0
  let G (p : (Iic s → ℝ) × DLoc) : ℝ≥0∞ :=
    w p.1 * (stableWeight e (x + p.1 v) t p.2 * f (x + p.1 v + p.2.1 t))
  have hf : Measurable f := measurable_const.indicator hB
  have hw : Measurable w := by
    unfold w
    have hv : Measurable (fun a : Iic s → ℝ => a v) := measurable_pi_apply v
    have ha : Measurable (fun a : Iic s → ℝ => x + a v) := measurable_const.add hv
    have hb : Measurable (fun a : Iic s → ℝ => ((x + a v) / x) ^ e) :=
      (ha.div_const x).pow_const e
    exact Measurable.ite (measurableSet_lt measurable_const ((measurable_pastInf s).const_add x))
      hb.ennreal_ofReal measurable_const
  have hG : Measurable G := by
    have hz₀ : Measurable (fun p : (Iic s → ℝ) × DLoc => p.1 v) :=
      (measurable_pi_apply v).comp measurable_fst
    have hz : Measurable (fun p : (Iic s → ℝ) × DLoc => x + p.1 v) := hz₀.const_add x
    have hW : Measurable (fun p : (Iic s → ℝ) × DLoc => stableWeight e (x + p.1 v) t p.2) :=
      (measurable_stableWeight e).comp ((measurable_const.prodMk hz).prodMk measurable_snd)
    exact (hw.comp measurable_fst).mul
      (hW.mul (hf.comp (hz.add ((DLoc.measurable_eval t).comp measurable_snd))))
  have hwY (ω : Ω) : w (Y ω) = stableWeight e x s (stableCadlagPath hX ω) := by
    have hI : pastInf (Y ω) = runningInfLoc (stableCadlagPath hX ω) s :=
      pastInf_eq (stableCadlagPath hX ω) s
    dsimp only [w, stableWeight]
    rw [hI]
    rfl
  have hrow (y : ℝ) : stableWeightedLaw hX e t y B =
      ∫⁻ ω, stableWeight e y t (stableCadlagPath hX ω) * f (y + X ω t) ∂μ := by
    rw [← lintegral_stableWeightedLaw hX e t y hf]
    exact (lintegral_indicator_one hB).symm
  have htest (r : ℝ≥0) : Measurable (fun y => stableWeightedLaw hX e r y B) :=
    (Measure.measurable_coe hB).comp ((measurable_stableWeightedLaw hX e).comp
      (measurable_prodMk_left (x := r)))
  rw [← lintegral_indicator_one hB, lintegral_stableWeightedLaw hX e (s + t) x hf,
    lintegral_stableWeightedLaw hX e s x (htest t)]
  calc
    _ = ∫⁻ ω, G (Y ω, DLoc.shift s (stableCadlagPath hX ω)) ∂μ := by
      apply lintegral_congr
      intro ω
      dsimp only [G]
      rw [hwY ω, stableWeight_add _ e hx]
      have hY : Y ω v = X ω s := rfl
      rw [hY]
      have he : x + X ω s + (DLoc.shift s (stableCadlagPath hX ω)).1 t = x + X ω (s + t) := by
        change x + X ω s + (X ω (s + t) - X ω s) = _
        ring
      rw [he, mul_assoc]
      rfl
    _ = ∫⁻ ω, ∫⁻ ω', G (Y ω, stableCadlagPath hX ω') ∂μ ∂μ := lintegral_stable_restart hX s hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      let y := x + X ω s
      have hh : Measurable (fun ω' => stableWeight e y t (stableCadlagPath hX ω') *
          f (y + X ω' t)) :=
        ((measurable_stableWeight e).comp
          ((measurable_const (a := (t, y))).prodMk (measurable_stableCadlagPath hX))).mul
          (hf.comp ((hX.measurable t).const_add y))
      rw [hrow y, ← lintegral_const_mul _ hh]
      apply lintegral_congr
      intro ω'
      exact congrArg (fun a => a * _) (hwY ω)

end GrowthFragmentationMartingales.P52
