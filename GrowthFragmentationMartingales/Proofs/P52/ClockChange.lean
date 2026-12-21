/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ClockCutTransport
public import GrowthFragmentationMartingales.Proofs.L32.CellStopping
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.P52

open N6 (BeforeCut driverPast clockCut clockCut_lt measurable_clockCut clockCut_lt_killing_iff)
open N5

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {c d : Characteristics}
  {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}

private theorem map_cut_density_eq {B : Type*} [MeasurableSpace B] {Y : Ω → B}
    (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d ξ ζ ν)
    (hτ : Measurable τ) (hY : Measurable Y)
    (hbefore : ∀ S : Set B, MeasurableSet S → BeforeCut ξ τ (Y ⁻¹' S))
    (w : ℝ) {W : B → ℝ≥0∞} (hW : Measurable W)
    (hW₀ : ∀ x, W x ≠ 0) (hW₁ : ∀ x, W x ≠ ⊤)
    (hweight : ∀ ω, τ ω < ζ ω → W (Y ω) = ENNReal.ofReal (Real.exp (w * ξ ω (τ ω).toNNReal)))
    (hdet : ∀ a : ℝ≥0, ∀ G : (Iic a → ℝ) → ℝ≥0∞, Measurable G →
      (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
        ENNReal.ofReal (Real.exp (w * ξ ω a)) * G (driverPast ξ a ω) ∂μ) =
      ∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, G (driverPast ξ a ω) ∂ν) :
    (((μ.restrict {v | τ v < ζ v}).map Y).withDensity W) =
      (ν.restrict {v | τ v < ζ v}).map Y := by
  let E := {v | τ v < ζ v}
  let P := (μ.restrict E).map Y
  let Q := (ν.restrict E).map Y
  have hE : MeasurableSet E := measurableSet_lt hτ hξ.measurable_lifetime
  have hrestrict (a : ℝ≥0) (S : Set (Iic a → ℝ)) (hS : MeasurableSet S) :
      (∫⁻ ω in driverPast ξ a ⁻¹' S ∩ {v | (a : ℝ≥0∞) < ζ v},
        ENNReal.ofReal (Real.exp (w * ξ ω a)) ∂μ) =
        ν (driverPast ξ a ⁻¹' S ∩ {v | (a : ℝ≥0∞) < ζ v}) := by
    let V := driverPast ξ a ⁻¹' S
    have hm : Measurable (driverPast ξ a) := measurable_pi_iff.mpr fun s => hξ.measurable s
    have he := hdet a (S.indicator 1) (measurable_const.indicator hS)
    have hV : MeasurableSet V := hm hS
    change (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
      ENNReal.ofReal (Real.exp (w * ξ ω a)) * V.indicator 1 ω ∂μ) =
      ∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, V.indicator 1 ω ∂ν at he
    have hleft (ω : Ω) : ENNReal.ofReal (Real.exp (w * ξ ω a)) * V.indicator 1 ω =
        V.indicator (fun v => ENNReal.ofReal (Real.exp (w * ξ v a))) ω := by
      by_cases hw : ω ∈ V <;> simp [hw]
    simp_rw [hleft] at he
    rw [lintegral_indicator hV, lintegral_indicator hV, Measure.restrict_restrict hV,
      Measure.restrict_restrict hV] at he
    simpa only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] using he
  have hreverse (a : ℝ≥0) (S : Set (Iic a → ℝ)) (hS : MeasurableSet S) :
      (∫⁻ ω in driverPast ξ a ⁻¹' S ∩ {v | (a : ℝ≥0∞) < ζ v},
        ENNReal.ofReal (Real.exp (-w * ξ ω a)) ∂ν) =
        μ (driverPast ξ a ⁻¹' S ∩ {v | (a : ℝ≥0∞) < ζ v}) := by
    let V := driverPast ξ a ⁻¹' S
    let F (f : Iic a → ℝ) := ENNReal.ofReal (Real.exp (-w * f ⟨a, le_rfl⟩))
    have hm : Measurable (driverPast ξ a) := measurable_pi_iff.mpr fun s => hξ.measurable s
    have hV : MeasurableSet V := hm hS
    have hV' : Measurable (fun f : Iic a → ℝ => f ⟨a, le_rfl⟩) := measurable_pi_apply _
    have hF : Measurable F := (hV'.const_mul (-w)).exp.ennreal_ofReal
    have he := hdet a (S.indicator F) (hF.indicator hS)
    change (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
      ENNReal.ofReal (Real.exp (w * ξ ω a)) *
        V.indicator (fun v => ENNReal.ofReal (Real.exp (-w * ξ v a))) ω ∂μ) =
      ∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
        V.indicator (fun v => ENNReal.ofReal (Real.exp (-w * ξ v a))) ω ∂ν at he
    have hleft (ω : Ω) : ENNReal.ofReal (Real.exp (w * ξ ω a)) *
          V.indicator (fun v => ENNReal.ofReal (Real.exp (-w * ξ v a))) ω =
        V.indicator (fun v => ENNReal.ofReal (Real.exp (w * ξ v a)) *
          ENNReal.ofReal (Real.exp (-w * ξ v a))) ω := by
      by_cases hw : ω ∈ V
      · rw [indicator_of_mem hw, indicator_of_mem hw]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]
    simp_rw [hleft] at he
    rw [lintegral_indicator hV, lintegral_indicator hV, Measure.restrict_restrict hV,
      Measure.restrict_restrict hV] at he
    have hmul (ω : Ω) : ENNReal.ofReal (Real.exp (w * ξ ω a)) *
        ENNReal.ofReal (Real.exp (-w * ξ ω a)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    simp_rw [hmul, lintegral_one, Measure.restrict_apply_univ] at he
    exact he.symm
  have hdom (S : Set B) (hS : MeasurableSet S) : P.withDensity W S ≤ Q S := by
    dsimp only [P, Q]
    rw [withDensity_apply W hS, Measure.restrict_map hY hS, Measure.restrict_restrict (hY hS),
      lintegral_map hW hY, Measure.map_apply hY hS, Measure.restrict_apply (hY hS)]
    rw [setLIntegral_congr_fun ((hY hS).inter hE) (fun ω hω => hweight ω hω.2)]
    exact lintegral_cut_density_le hξ hτ (hY hS) (hbefore S hS) w hrestrict
  have hdom' (S : Set B) (hS : MeasurableSet S) : Q.withDensity (fun x => (W x)⁻¹) S ≤ P S := by
    dsimp only [P, Q]
    have hi : Measurable (fun x => (W x)⁻¹) := hW.inv
    rw [withDensity_apply _ hS, Measure.restrict_map hY hS, Measure.restrict_restrict (hY hS),
      lintegral_map hi hY, Measure.map_apply hY hS, Measure.restrict_apply (hY hS)]
    have he (ω : Ω) (hω : ω ∈ Y ⁻¹' S ∩ E) :
        (W (Y ω))⁻¹ = ENNReal.ofReal (Real.exp (-w * ξ ω (τ ω).toNNReal)) := by
      rw [hweight ω hω.2, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]
    rw [setLIntegral_congr_fun ((hY hS).inter hE) he]
    exact lintegral_cut_density_le hη hτ (hY hS) (hbefore S hS) (-w) hreverse
  change P.withDensity W = Q
  apply le_antisymm (Measure.le_iff.mpr hdom)
  have he : (Q.withDensity (fun x => (W x)⁻¹)).withDensity W = Q := by
    change (Q.withDensity W⁻¹).withDensity W = Q
    rw [← withDensity_mul Q hW.inv hW, show W⁻¹ * W = 1 by
      funext x
      exact ENNReal.inv_mul_cancel (hW₀ x) (hW₁ x), withDensity_one]
  refine he.ge.trans ?_
  apply Measure.le_iff.mpr
  intro S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  exact lintegral_mono' (Measure.restrict_mono (subset_refl _)
    (Measure.le_iff.mpr hdom')) le_rfl

private theorem prefix_measurable_past (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap (driverPast ξ a)]
      (fun w => driverPrefix a (N4.driverPath hξ w)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro s
  rw [MeasurableSpace.comap_comp]
  let r : Iic a := ⟨min s a, min_le_right _ _⟩
  change MeasurableSpace.comap ((fun f : Iic a → ℝ => f r) ∘ driverPast ξ a) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le

private theorem beforeCut_clockCut (hξ : IsDriver c ξ ζ μ) {α x : ℝ}
    (hx : 0 < x) (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B) :
    BeforeCut ξ (fun w => clockCut (-α) (clockScale α x * t) (ξ w))
      ((fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B) := by
  intro a
  suffices hm : MeasurableSet[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] ((fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B ∩
        {w | clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞)}) by
    obtain ⟨D, hD, he⟩ := hm
    exact ⟨D, hD, he.symm⟩
  let f (w : Ω) := driverPrefix a (N4.driverPath hξ w)
  have hf := prefix_measurable_past hξ a
  let C := {w | ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (f w).1 a}
  have hC : MeasurableSet[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] C :=
    measurableSet_lt measurable_const ((measurable_dloc_clock _ _).comp hf)
  let Y (w : Ω) (s : Iic t) := cellProcess α x (f w).1 ⊤ s
  have hY : Measurable[(inferInstance : MeasurableSpace (Iic a → ℝ)).comap
      (driverPast ξ a)] Y := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Y (⨆ s : Iic t,
      MeasurableSpace.comap (fun f : Iic t → ℝ => f s) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_dloc_cellProcess hx α s).comp (measurable_const.prodMk hf)).comap_le
  rw [show (fun w (s : Iic t) => cellProcess α x (ξ w) ⊤ s) ⁻¹' B ∩
      {w | clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞)} = Y ⁻¹' B ∩ C by
    ext w
    have hc : w ∈ C ↔ clockCut (-α) (clockScale α x * t) (ξ w) < (a : ℝ≥0∞) := by
      change ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (f w).1 a ↔ _
      rw [clock_driverPrefix (N4.driverPath hξ w) le_rfl, clockCut_lt (hξ.cadlag w)]
      rfl
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ← hc]
    by_cases hw : w ∈ C
    · have he (s : Iic t) : cellProcess α x (ξ w) ⊤ s = Y w s := by
        apply cellProcess_eq_prefix hx (N4.driverPath hξ w) _ ENNReal.coe_lt_top
        have hh : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) (ξ w) a :=
          (clockCut_lt (hξ.cadlag w)).mp (hc.mp hw)
        exact (ENNReal.coe_le_coe.mpr (by gcongr; exact s.2)).trans_lt hh
      simp only [hw, and_true, funext he]
    · simp [hw]]
  exact (hY hB).inter hC

/-- The Esscher change of measure at the inverse Lamperti clock, including
the entire physical history through the observation time on the live event. -/
theorem map_cellPast_esscher (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d ξ ζ ν)
    {α x : ℝ} (hx : 0 < x) (w : ℝ) (t : ℝ≥0)
    (hdet : ∀ a : ℝ≥0, ∀ G : (Iic a → ℝ) → ℝ≥0∞, Measurable G →
      (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
        ENNReal.ofReal (Real.exp (w * ξ ω a)) * G (driverPast ξ a ω) ∂μ) =
      ∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, G (driverPast ξ a ω) ∂ν) :
    let E := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let Y (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ w) else 1
    ((μ.restrict E).map Y).withDensity W = (ν.restrict E).map Y := by
  let τ (v : Ω) := clockCut (-α) (clockScale α x * t) (ξ v)
  have hE : {v | 0 < cellProcess α x (ξ v) (ζ v) t} = {v | τ v < ζ v} := by
    ext v
    exact (cellProcess_pos_iff (hξ.cadlag v) hx t).trans
      (clockCut_lt_killing_iff (hξ.cadlag v)).symm
  dsimp only
  rw [hE]
  refine map_cut_density_eq (τ := τ) hξ hη (measurable_clockCut hξ _ _)
    ?_ (fun S hS => beforeCut_clockCut hξ hx t hS) w ?_ ?_ ?_ ?_ hdet
  · exact measurable_pi_iff.mpr fun s => (measurable_dloc_cellProcess hx α s).comp
      ((measurable_const (a := ⊤)).prodMk (N4.measurable_driverPath hξ))
  · have hm : Measurable (fun f : Iic t → ℝ => f ⟨t, le_rfl⟩) := measurable_pi_apply _
    exact Measurable.ite (measurableSet_lt measurable_const hm)
      ((hm.div_const x).pow_const w).ennreal_ofReal measurable_const
  · intro f
    split_ifs with h
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos h hx) _)).ne'
    · exact one_ne_zero
  · intro f
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.one_ne_top
  · intro v hv
    have hclock : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) <
        PlanarMapsGrowthFragmentations.lifetime (-α) (ξ v) := by
      have hh : τ v < (⊤ : ℝ≥0∞) := hv.trans_le le_top
      rwa [clockCut_lt_killing_iff (hξ.cadlag v), lampertiTotal_top] at hh
    change (if 0 < cellProcess α x (ξ v) ⊤ t then
      ENNReal.ofReal ((cellProcess α x (ξ v) ⊤ t / x) ^ w) else 1) = _
    dsimp only [τ]
    rw [cellProcess_eq_inverse (hξ.cadlag v) hx, lampertiTotal_top, ite_eq_left hclock,
      ite_eq_left (mul_pos hx (Real.exp_pos _)), clockCut, ite_eq_left hclock, ENNReal.toNNReal_coe,
      mul_div_cancel_left₀ _ hx.ne', ← Real.exp_mul, mul_comm w]

end GrowthFragmentationMartingales.P52
