/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.PopulationPowerTest
public import GrowthFragmentationMartingales.Proofs.S42.RankedPopulation
public import GrowthFragmentationMartingales.Proofs.S42.SurvivalTilt
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.Lemma4_3
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

private noncomputable def powerProfile (q : ℝ) (u : ℝ≥0∞) : ℝ :=
  1 / (1 + u.toReal ^ min 1 (1 / q))

private theorem measurable_powerProfile (q : ℝ) : Measurable (powerProfile q) :=
  measurable_const.div (measurable_const.add (measurable_id.ennreal_toReal.pow_const _))

private theorem powerProfile_pos (q : ℝ) (u : ℝ≥0∞) : 0 < powerProfile q u := by
  unfold powerProfile
  exact one_div_pos.mpr (by positivity)

private theorem powerProfile_le_one (q : ℝ) (u : ℝ≥0∞) : powerProfile q u ≤ 1 := by
  unfold powerProfile
  have hn := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := u)) (min 1 (1 / q))
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem integrable_powerProfile {A : Type*} [MeasurableSpace A] {M : Measure A}
    [IsFiniteMeasure M] (q : ℝ) {v : A → ℝ≥0∞} (hv : AEMeasurable v M) :
    Integrable (fun a => powerProfile q (v a)) M := by
  apply (integrable_const (1 : ℝ)).mono ((measurable_powerProfile q).comp_aemeasurable hv).aestronglyMeasurable
  exact ae_of_all _ fun a => by
    change ‖powerProfile q (v a)‖ ≤ ‖(1 : ℝ)‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg (powerProfile_pos q (v a)).le, norm_one]
      using powerProfile_le_one q (v a)

private theorem powerTest_eq_of_power {a : ℕ → ℝ} {M : ℝ≥0∞} {q : ℝ}
    (h : ENNReal.ofReal (∑' k, |a k| ^ q) = M) :
    populationPowerTest q (fun _ => a) = powerProfile q M := by
  unfold populationPowerTest powerProfile lqDist
  simp only [Pi.zero_apply, sub_zero, ← h, ENNReal.toReal_ofReal
    (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]

private theorem ae_popSum_ne_top_tilted {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hα : α ≤ 0)
    (h : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ ω P) (t : ℝ≥0) :
    ∀ᵐ p ∂P, popSum α x (ξ p.1) (ζ p.1) ω t ≠ ⊤ := by
  let v (w : Ω) := popSum α x (ξ w) (ζ w) ω t
  let A := {w | v w = ⊤}
  have hA : MeasurableSet[enrichedFiltration α x ξ ζ t] A :=
    measurableSet_eq_fun ((N26.measurable_popSum_popFiltration α x ω t).mono
      (N26.popFiltration_le_enrichedAt le_rfl) le_rfl) measurable_const
  have hbound := lintegral_popSum_le_sub (α := α) h hc.2.1.le hc.2.2.2.1.le hc.1 x t
  rw [N20.birthWeight, ite_eq_left hx] at hbound
  have hfinite := ae_lt_top (N26.measurable_popSum h α x ω t)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hAz : μ A = 0 := (measure_eq_zero_iff_ae_notMem (μ := μ) (s := A)).mpr
    (hfinite.mono fun _ hw => ne_of_lt hw)
  have he := tilted_measure_popEvent hc hx hα h hP t hA
  rw [Measure.restrict_eq_zero.mpr hAz, lintegral_zero_measure] at he
  change ∀ᵐ p ∂P, p ∉ (Prod.fst ⁻¹' A)
  exact (measure_eq_zero_iff_ae_notMem (μ := P)).mp
    ((mul_eq_zero.mp he).resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne')

private theorem exists_small_powerProfile {q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ u : ℝ≥0∞, u ≠ ⊤ → (K : ℝ≥0∞) < u → powerProfile q u ≤ d := by
  let r := min 1 (1 / q)
  have hr : 0 < r := lt_min one_pos (one_div_pos.mpr hq)
  let K : ℝ≥0 := ((1 / d) ^ (1 / r)).toNNReal
  have hK : 0 < K := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (one_div_pos.mpr hd) _)
  have hKr : (K : ℝ) ^ r = 1 / d := by
    rw [show (K : ℝ) = (1 / d) ^ (1 / r) from
      Real.coe_toNNReal _ (Real.rpow_nonneg (one_div_pos.mpr hd).le _),
      ← Real.rpow_mul (one_div_pos.mpr hd).le, one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨K, hK, fun u hu hKu => ?_⟩
  have hu' : (K : ℝ) ≤ u.toReal := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hu hKu.le
  have hp : (K : ℝ) ^ r ≤ u.toReal ^ r := Real.rpow_le_rpow K.2 hu' hr.le
  rw [hKr] at hp
  change 1 / (1 + u.toReal ^ r) ≤ d
  apply (div_le_iff₀ (by positivity)).mpr
  have hpu := (div_le_iff₀ hd).mp hp
  nlinarith only [hpu, hd]

private theorem integral_powerProfile_le {A : Type*} [MeasurableSpace A] {M : Measure A}
    [IsProbabilityMeasure M] {q d : ℝ} (hd : 0 ≤ d) {K : ℝ≥0}
    {v : A → ℝ≥0∞} (hv : Measurable v) (hfin : ∀ᵐ a ∂M, v a ≠ ⊤)
    (hK : ∀ u : ℝ≥0∞, u ≠ ⊤ → (K : ℝ≥0∞) < u → powerProfile q u ≤ d) :
    (∫ a, powerProfile q (v a) ∂M) ≤ d + (M {a | v a ≤ (K : ℝ≥0∞)}).toReal := by
  let S := {a | v a ≤ (K : ℝ≥0∞)}
  have hS : MeasurableSet S := measurableSet_le hv measurable_const
  let g : A → ℝ := S.indicator (fun _ => 1)
  have hg : Integrable g M := (integrable_const (1 : ℝ)).indicator hS
  have he : (∫ a, g a ∂M) = (M S).toReal := by
    rw [integral_indicator_const 1 hS, smul_eq_mul, mul_one]
    rfl
  calc
    _ ≤ ∫ a, d + g a ∂M := integral_mono_ae (integrable_powerProfile q hv.aemeasurable)
      ((integrable_const d).add hg) (hfin.mono fun a ha => by
        change powerProfile q (v a) ≤ d + g a
        by_cases hs : a ∈ S
        · rw [show g a = 1 from indicator_of_mem hs _]
          exact (powerProfile_le_one q (v a)).trans (le_add_of_nonneg_left hd)
        · rw [show g a = 0 from indicator_of_notMem hs _, add_zero]
          exact hK _ ha (lt_of_not_ge hs))
    _ = _ := by
      rw [integral_add (integrable_const d) hg, he]
      simp [S]

/-- The convergence of Corollary 4.4 implies a uniform positive probability
of bounded upper-root power under the tilt for small starting masses. -/
theorem eventual_tilted_small_power (h44 : Corollary4_4)
    {c c' : Characteristics} {ω α : ℝ} (hc : c.IsAdmissible ω)
    (hα : α < 0) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ)
    {P : ℝ → Measure (Ω × (ℕ → ℕ))} (hP : ∀ x, 0 < x → IsTiltedLaw α x ξ ζ μ ω (P x))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} {Z : Ω₀ → Path} {ξ₀ : Ω₀ → Ulam → Path}
    {ζ₀ : Ω₀ → Ulam → ℝ≥0∞} (hZ : IsEntranceLaw c' α Z μ₀) (h₀ : IsCellDriving c ξ₀ ζ₀ μ₀)
    (hi : IndepFun Z (fun w => (ξ₀ w, ζ₀ w)) μ₀) :
    ∃ K δ : ℝ≥0, 0 < K ∧ 0 < δ ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (δ : ℝ≥0∞) ≤ P x {p | popSum α x (ξ p.1) (ζ p.1) ω 1 ≤ (K : ℝ≥0∞)} := by
  have hω := hc.2.1
  have hk := hc.2.2.2.1
  have hnl := spineNonLattice_of_levy_Ioi_eq_zero hc hn
  have hE := lemma4_3_proof c c' ω α hc hα hnl hs Ω₀ μ₀ Z ξ₀ ζ₀ hZ h₀ hi 1 ω hω hk.le
  let _ := hZ.1
  let v₀ (w : Ω₀) := popSumE α (Z w) (ξ₀ w) (ζ₀ w) ω 1
  obtain ⟨F, hF, hFe⟩ := exists_dloc_version hZ.2.1 hZ.2.2.1
  let G (p : DLoc × N6.DrivingArray) :=
    N20.birthWeight ω (p.1.1 1) + eveTail α ω 1 p.1 p.2
  have hG : Measurable G :=
    ((N20.measurable_birthWeight ω).comp ((DLoc.measurable_eval 1).comp measurable_fst)).add
      (measurable_eveTail α ω 1)
  let W (w : Ω₀) : DLoc × N6.DrivingArray := (F w, N6.drivingArray h₀ w)
  have hW : Measurable W := hF.prodMk (N6.measurable_drivingArray h₀)
  have hv₀ : AEMeasurable v₀ μ₀ := by
    refine ⟨G ∘ W, hG.comp hW, hFe.mono fun w hw => ?_⟩
    change popSumE α (Z w) (ξ₀ w) (ζ₀ w) ω 1 =
      N20.birthWeight ω ((F w).1 1) + eveTail α ω 1 (F w) (N6.drivingArray h₀ w)
    rw [popSumE_eq, eveTail, show (F w).1 = Z w from hw]
    rfl
  let m := ∫ w, powerProfile ω (v₀ w) ∂μ₀
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun w => (powerProfile_pos ω (v₀ w)).le)
      (integrable_powerProfile ω hv₀)).mpr
    have he : Function.support (fun w => powerProfile ω (v₀ w)) = univ :=
      eq_univ_of_forall fun w => (powerProfile_pos ω (v₀ w)).ne'
    rw [he, measure_univ]
    exact zero_lt_one
  have hlim := h44 c c' ω α ω hc hα hn hω hk.le hs Ω μ ξ ζ h P hP
    Ω₀ μ₀ Z ξ₀ ζ₀ hZ h₀ hi 1 (fun _ => 1) (populationPowerTest ω)
    (measurable_populationPowerTest ω)
    ⟨1, fun a => by rw [abs_of_pos (populationPowerTest_pos ω a)]; exact populationPowerTest_le_one ω a⟩
    ⟨1, fun a b ha hb => by simpa only [one_mul] using populationPowerTest_lipschitz hω a b ha hb⟩
  have he₀ : (∫ w, populationPowerTest ω (fun _ => rankedAtom (popE α (Z w) (ξ₀ w) (ζ₀ w) 1)) ∂μ₀) = m := by
    apply integral_congr_ae
    filter_upwards [hE] with w hw
    exact powerTest_eq_of_power (rankedAtom_popE_power α (Z w) (ξ₀ w) (ζ₀ w) 1 hω hw.ne).2
  rw [he₀] at hlim
  obtain ⟨K, hK, hsmall⟩ := exists_small_powerProfile hω (show 0 < m / 4 by positivity)
  let δ : ℝ≥0 := (m / 4).toNNReal
  have hδ : 0 < δ := Real.toNNReal_pos.mpr (by positivity)
  refine ⟨K, δ, hK, hδ, ?_⟩
  filter_upwards [hlim.eventually (eventually_gt_nhds (show m / 2 < m by linarith)),
    self_mem_nhdsWithin] with x hx hx₀
  have hxpos : 0 < x := hx₀
  let _ := N21.isProbabilityMeasure_of_isTiltedLaw h hxpos
    (show c.IsRoot ω from ⟨hω.le, hk⟩) hc.1 (hP x hxpos)
  let v (p : Ω × (ℕ → ℕ)) := popSum α x (ξ p.1) (ζ p.1) ω 1
  have hv : Measurable v := (N26.measurable_popSum h α x ω 1).comp measurable_fst
  have hfin := ae_popSum_ne_top_tilted hc hxpos hα.le h (hP x hxpos) 1
  have he : (∫ p, populationPowerTest ω (fun _ => rankedAtom (pop α x (ξ p.1) (ζ p.1) 1)) ∂P x) =
      ∫ p, powerProfile ω (v p) ∂P x := by
    apply integral_congr_ae
    filter_upwards [hfin] with p hp
    exact powerTest_eq_of_power (rankedAtom_pop_power α x (ξ p.1) (ζ p.1) 1 hω hp).2
  change m / 2 < (∫ p, populationPowerTest ω (fun _ => rankedAtom (pop α x (ξ p.1) (ζ p.1) 1)) ∂P x) at hx
  rw [he] at hx
  have hle := integral_powerProfile_le (show 0 ≤ m / 4 by positivity) hv hfin hsmall
  have hprob : (δ : ℝ) ≤ (P x {p | v p ≤ (K : ℝ≥0∞)}).toReal := by
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith only [hx, hle]
  exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)).mp (by simpa only [ENNReal.coe_toReal] using hprob)

end GrowthFragmentationMartingales.N28
