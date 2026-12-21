/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SpineGenerations

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N5 N6 N2Shift

/-- Under the normalized spine law, the slice with switch count `n` has the
same observation integral as the power-weighted generation `n`. -/
theorem weightedGeneration_eq_spineGeneration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Q : Measure ZeroDriver} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {w r : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio 0) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsCellDriving c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    weightedGeneration hξ α w x t n f =
      spineGeneration Q (daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg)
        (neg_pos.mpr (N5.root_psi_toReal_neg ⟨hw.le, hroot⟩ hneg)) α x t n f := by
  let hroot' : c.IsRoot w := ⟨hw.le, hroot⟩
  let J := daughterMarkProbability c w hroot' hneg
  let Hrate : 0 < -(c.Psi w).toReal := neg_pos.mpr (N5.root_psi_toReal_neg hroot' hneg)
  change weightedGeneration hξ α w x t n f = spineGeneration Q J Hrate α x t n f
  induction n generalizing x t with
  | zero =>
    rw [weightedGeneration_zero hξ α w x t hf, spineGeneration_zero hη J Hrate hx t hf, neg_neg,
      lintegral_live_relativePower_eq_esscher hw hroot hneg hx hr hstrip (hξ.isDriver []) hη t hf hf1]
    let H (s : ℝ≥0) (y : ZeroDriver) (_ : ℝ) :=
      if t < eventTime α x y.1.1 s then f (cellProcess α x y.1.1 ⊤ t) else 0
    have he := lintegral_switchTime_daughterMark Q hroot' hneg H
    have hJ : IsProbabilityMeasure (daughterMarkLaw c w) := isProbabilityMeasure_daughterMarkLaw hroot' hneg
    simp only [H, lintegral_const, measure_univ, mul_one] at he
    rw [he]
    apply lintegral_congr
    intro s
    congr 1
    apply lintegral_congr
    intro v
    by_cases h : t < eventTime α x v.1.1 s <;> simp [h]
  | succ n ih =>
    rw [weightedGeneration_succ hw hroot hneg hx hr hstrip hξ hη t n hf,
      spineGeneration_succ hη J Hrate hx t n hf, neg_neg]
    let H (s : ℝ≥0) (y : ZeroDriver) (z : ℝ) :=
      if eventTime α x y.1.1 s ≤ t then
        spineGeneration Q J Hrate α (x * Real.exp (y.1.1 s + z)) (t - eventTime α x y.1.1 s) n f
      else 0
    change _ = ∫⁻ s, ∫⁻ y, ∫⁻ z, H s y z ∂daughterMarkLaw c w ∂Q ∂switchTimeLaw (c.Psi w).toReal
    rw [lintegral_switchTime_daughterMark Q hroot' hneg H]
    apply lintegral_congr
    intro s
    congr 1
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro z
    unfold H
    by_cases h : eventTime α x y.1.1 s ≤ t
    · simp only [h, ite_true]
      exact ih (by positivity) _
    · simp [h]

private theorem weighted_bounded {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w α x : ℝ} (hc : c.IsAdmissible w) (hs : c'.IsShiftOf c w) (hx : 0 < x)
    (hξ : IsCellDriving c ξ ζ μ) (hη : IsDriver c' η ζ' ν)
    (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) :
    (∫⁻ v, ∑' u : Ulam, if 0 < cellAt α x (ξ v) (ζ v) u t then
      relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
      else 0 ∂μ) =
    ∫⁻ v, if 0 < cellProcess α x (η v) (ζ' v) t then f (cellProcess α x (η v) (ζ' v) t)
      else 0 ∂ν := by
  let hw := hc.2.1
  let hroot := hc.2.2.2.1
  let hroot' : c.IsRoot w := ⟨hw.le, hroot⟩
  obtain ⟨r, hr, hstrip⟩ := exists_esscher_strip hc
  obtain ⟨hexp, E, m, P, φ, l, hφ⟩ := exists_esscher_driver hc
  let _ : MeasurableSpace E := m
  let Q := P.map (fun v => (⟨N4.driverPath hφ v, hφ.zero v⟩ : ZeroDriver))
  have hk : (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp).killing = 0 := rfl
  have hQ : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q := isDriver_zeroDriver_top hφ hk
  let rate := -(c.Psi w).toReal
  let Hrate : 0 < rate := neg_pos.mpr (N5.root_psi_toReal_neg hroot' hc.1)
  let J := daughterMarkProbability c w hroot' hc.1
  let M := Q.prod (markedSwitchLaw J)
  have hM : IsMarkedDriver c w (markedSpinePath (fun f : ZeroDriver => f.1.1) rate)
      (fun p => switchCount rate p.2.1) M :=
    isMarkedDriver_markedSpine hw hroot hc.1 hQ
  let hD := isDriver_of_isMarkedDriver hroot hs hM
  have hsum (n : ℕ) : weightedGeneration hξ α w x t n f = spineGeneration Q J Hrate α x t n f :=
    weightedGeneration_eq_spineGeneration hw hroot hc.1 hr hstrip hξ hQ α n hf hf1 hx t
  rw [← tsum_weightedGeneration hξ α w x t hf]
  simp_rw [hsum, spineGeneration]
  have hSlice (n : ℕ) : Measurable (fun p : SpinePoint => spineSlice Hrate α x t n f p) :=
    measurable_spineSlice Hrate α n measurable_const measurable_const measurable_id hf
  have hSumSlices := lintegral_tsum (μ := M)
    (fun n => (hSlice n).aemeasurable)
  change (∑' n : ℕ, ∫⁻ p, spineSlice Hrate α x t n f p ∂M) = _
  rw [← hSumSlices]
  simp_rw [tsum_spineSlice]
  let F (p : KilledDriver) :=
    let z := cellProcess α x p.1.1 p.2 t
    if 0 < z then f z else 0
  have hm : Measurable (fun p : KilledDriver => cellProcess α x p.1.1 p.2 t) :=
    measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α
  have hF : Measurable F :=
    (hf.comp hm).ite (measurableSet_lt measurable_const hm) measurable_const
  have hDM : Measurable (fun p : SpinePoint => (N4.driverPath hD p, (⊤ : ℝ≥0∞))) :=
    (N4.measurable_driverPath hD).prodMk measurable_const
  have hDν : Measurable (fun v => (N4.driverPath hη v, ζ' v)) :=
    (N4.measurable_driverPath hη).prodMk hη.measurable_lifetime
  change (∫⁻ p, F (N4.driverPath hD p, ⊤) ∂M) = ∫⁻ v, F (N4.driverPath hη v, ζ' v) ∂ν
  rw [← lintegral_map hF hDM, shiftedKilledDriverLaw_eq hroot hs hs hD hη, lintegral_map hF hDν]

private theorem lintegral_eq_of_bounded {P Q : Measure ℝ}
    (h : ∀ (f : ℝ → ℝ≥0∞), Measurable f → (∀ y, f y ≤ 1) →
      (∫⁻ z, f z ∂P) = ∫⁻ z, f z ∂Q) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂P) = ∫⁻ z, f z ∂Q := by
  let g (n : ℕ) (x : ℝ) := min (f x) (n + 1 : ℝ≥0∞)
  have hg (n : ℕ) : Measurable (g n) := hf.min measurable_const
  have hmon : Monotone g := fun n m hn x => min_le_min_left _ (by gcongr)
  have hs (x : ℝ) : (⨆ n, g n x) = f x := by
    change (⨆ n : ℕ, f x ⊓ (n + 1 : ℝ≥0∞)) = f x
    have he : (⨆ n : ℕ, (n + 1 : ℝ≥0∞)) = ⊤ := by
      apply top_unique
      rw [← ENNReal.iSup_natCast]
      exact iSup_mono fun n => le_self_add
    apply le_antisymm (iSup_le fun n => inf_le_left)
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    have hat : a < (⨆ n : ℕ, (n + 1 : ℝ≥0∞)) := he.symm ▸ (ha.trans_le le_top)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hat
    exact le_iSup_of_le n (le_inf ha.le hn.le)
  have hEq (n : ℕ) : (∫⁻ z, g n z ∂P) = ∫⁻ z, g n z ∂Q := by
    let a : ℝ≥0∞ := n + 1
    have ha₀ : a ≠ 0 := by unfold a; positivity
    have haf : a ≠ ⊤ := by simp [a]
    have hk : Measurable (fun x => a⁻¹ * g n x) := (hg n).const_mul _
    have hb (x : ℝ) : a⁻¹ * g n x ≤ 1 := by
      rw [← ENNReal.inv_mul_cancel ha₀ haf]
      exact mul_le_mul_right (show g n x ≤ a from min_le_right _ _) _
    have he := congrArg (fun z : ℝ≥0∞ => a * z) (h _ hk hb)
    simp only [lintegral_const_mul _ (hg n), ← mul_assoc, ENNReal.mul_inv_cancel ha₀ haf, one_mul] at he
    exact he
  simp_rw [← hs]
  rw [lintegral_iSup hg hmon, lintegral_iSup hg hmon]
  exact iSup_congr hEq

private theorem lintegral_popBias {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α w x : ℝ) (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ.bind (fun v => pop α x (ξ v) (ζ v) t)).withDensity (relativePower x w)) =
      ∫⁻ v, ∑' u : Ulam, if 0 < cellAt α x (ξ v) (ζ v) u t then
        relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
        else 0 ∂μ := by
  let F (z : ℝ) := relativePower x w z * f z
  have hF : Measurable F := (measurable_relativePower x w).mul hf
  have hm : Measurable (fun v => pop α x (ξ v) (ζ v) t) :=
    (Measure.measurable_map _ measurable_fst).comp ((measurable_enrichedPop hξ α x).eval)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_relativePower x w) hf]
  change (∫⁻ z, F z ∂μ.bind (fun v => pop α x (ξ v) (ζ v) t)) = _
  rw [Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro v
  rw [pop, lintegral_map hF measurable_fst, enrichedPop, lintegral_sum_measure]
  apply tsum_congr
  intro u
  by_cases hu : 0 < cellAt α x (ξ v) (ζ v) u t
  · rw [ite_eq_left hu, ite_eq_left hu]
    exact lintegral_dirac' _ (hF.comp measurable_fst)
  · simp [hu]

/-- The count-slice identity summed over generations and extended from bounded observables. -/
theorem weightedManyToOne_proof : WeightedManyToOne := by
  intro c c' w α x hc hs hx Ω _ μ ξ ζ hξ Ω' _ ν η ζ' hη t f hf
  let X (v : Ω') := cellProcess α x (η v) (ζ' v) t
  let P := (μ.bind (fun v => pop α x (ξ v) (ζ v) t)).withDensity (relativePower x w)
  let Q := (ν.restrict {v | 0 < X v}).map X
  have hX : Measurable X :=
    measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hη)
      hη.measurable_lifetime measurable_const α
  have hQ {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
      (∫⁻ z, F z ∂Q) = ∫⁻ v, if 0 < X v then F (X v) else 0 ∂ν := by
    rw [lintegral_map hF hX, ← lintegral_indicator (measurableSet_lt measurable_const hX)]
    rfl
  have hEq : ∀ (F : ℝ → ℝ≥0∞), Measurable F → (∀ y, F y ≤ 1) →
      (∫⁻ z, F z ∂P) = ∫⁻ z, F z ∂Q := by
    intro F hF hF1
    rw [lintegral_popBias hξ α w x t hF, hQ hF]
    exact weighted_bounded hc hs hx hξ hη t hF hF1
  have he := lintegral_eq_of_bounded hEq hf
  rwa [lintegral_popBias hξ α w x t hf, hQ hf] at he

end GrowthFragmentationMartingales.N13
