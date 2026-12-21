/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedLaw
public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer
public import GrowthFragmentationMartingales.Proofs.T47.SpineLaw

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N21.T47

open N13 (SpinePoint ZeroDriver markedSwitchLaw daughterMarkProbability spineDriver
  markedSpinePath switchCount gapLaw)

/-- At a positive root with a finite right strip, the tagged path and its
generation have the law of the Lamperti path of any corresponding marked
driver. -/
theorem lintegral_taggedPath_eq_spinePath_of_root
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics} {w α : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : Ω' → Path} {N : Ω' → ℝ≥0 → ℕ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ a ∈ Icc 0 r, c.kappa (a + w) ≠ ⊤)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α 1 ξ ζ μ w P)
    (hη : IsMarkedDriver c w η N ν)
    {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P) =
      ∫⁻ v, G (spinePath α (η v) (N v)) ∂ν := by
  let hξ := h.isDriver []
  let := hξ.isProbabilityMeasure
  let hw' : c.IsRoot w := ⟨hw.le, hroot⟩
  let T := N20.taggedRowTrajectory hξ α 1 hw' hneg
  let Y (d : ℕ → Ulam → Ω) (u : Ulam) := ξ (d u.length u) []
  let L (d : ℕ → Ulam → Ω) (u : Ulam) := ζ (d u.length u) []
  let split (r : ℕ → TagRow Ω) := (fun i => (r i).1, fun i => (r i).2)
  have hsplit : Measurable split :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  let P' := T.map split
  have hPsplit : P' = T.map split := rfl
  have h' := N20.isCellDriving_ordinaryRows hξ
  have hP' : IsTiltedLaw α 1 Y L _ w P' := isTiltedLaw_splitTrajectory hξ α one_pos hw' hneg
  have hobs : (∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P) =
      ∫⁻ p, G (taggedPath α 1 (Y p.1) (L p.1) p.2) ∂P' :=
    lintegral_taggedSide_eq_of_isCellDriving one_pos hw' hneg h h' hP hP'
      (hG.comp measurable_fst)
  obtain ⟨E, hE, hEe⟩ := exists_measurable_cadlag_eval
  have hrow :
      (∫⁻ p, G (taggedPath α 1 (Y p.1) (L p.1) p.2) ∂P') =
        ∫⁻ r, G (concatPath E (rowSegment hξ α 1 r)) ∂T := by
    let F (p : (ℕ → Ulam → Ω) × (ℕ → ℕ)) := G (taggedPath α 1 (Y p.1) (L p.1) p.2)
    have hTag : Measurable (fun p : (ℕ → Ulam → Ω) × (ℕ → ℕ) =>
        taggedPath α 1 (Y p.1) (L p.1) p.2) := measurable_taggedPath h'
    have hm : Measurable F := hG.comp hTag
    change (∫⁻ p, F p ∂T.map split) = _
    rw [lintegral_map hm hsplit]
    have hfin := ae_leafAncestor_birthTime_ne_top h' hP'
    rw [hPsplit] at hfin
    have hfin' := ae_of_ae_map hsplit.aemeasurable hfin
    apply lintegral_congr_ae
    filter_upwards [hfin'] with r hr
    exact congrArg G (concatPath_eq_taggedPath_rows hξ α 1 r hEe hr).symm
  have hψ (a : ℝ) (ha : a ∈ Icc 0 r) : c.Psi (a + w) ≠ ⊤ :=
    (N2Shift.psi_ne_top_iff c (a + w)).mpr
      (N2Shift.largeMoment_ne_top_of_kappa_ne_top (hstrip a ha))
  let hexp : ∃ a : ℝ, 0 < a ∧ N2Shift.largeMoment c (a + w) ≠ ⊤ :=
    ⟨r, hr, (N2Shift.psi_ne_top_iff c (r + w)).mp (hψ r ⟨hr.le, le_rfl⟩)⟩
  obtain ⟨EΩ, m, W, φ, l, hφ⟩ :=
    exists_driver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
  let _ : MeasurableSpace EΩ := m
  let Q := W.map (fun v => (⟨N4.driverPath hφ v, hφ.zero v⟩ : ZeroDriver))
  have hk : (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp).killing = 0 := rfl
  have hQ : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q := N13.isDriver_zeroDriver_top hφ hk
  let := hQ.isProbabilityMeasure
  let rate := -(c.Psi w).toReal
  let hr' : 0 < rate := neg_pos.mpr (N5.root_psi_toReal_neg hw' hneg)
  let J := daughterMarkProbability c w hw' hneg
  let M := Q.prod (markedSwitchLaw J)
  have hMark : IsMarkedDriver c w (markedSpinePath (fun f : ZeroDriver => f.1.1) rate)
      (fun p => switchCount rate p.2.1) M :=
    N13.isMarkedDriver_markedSpine hw hroot hneg hQ
  rw [hobs, hrow, lintegral_concat_row_eq_spine one_pos hw hroot hneg hr hψ hξ hQ hE hG]
  change (∫⁻ p, G (concatPath E (spineSegment rate α (1, p))) ∂M) = _
  calc
    _ = ∫⁻ p, G (spinePath α ((spineDriver hr' p).1) (switchCount rate p.2.1)) ∂M := by
      have hgap : M.map (fun p : SpinePoint => p.2.1) = (gapLaw : Measure _) := by
        change M.map (Prod.fst ∘ Prod.snd) = _
        rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul, markedSwitchLaw, Measure.map_fst_prod, measure_univ, one_smul]
      have hgood := N13.ae_gapLaw_good
      rw [← hgap] at hgood
      have hgood' := ae_of_ae_map (measurable_snd.fst : Measurable (fun p : SpinePoint => p.2.1)).aemeasurable hgood
      apply lintegral_congr_ae
      filter_upwards [hgood'] with p hp
      rw [concatPath_eq_spinePath hEe hr' α p hp]
    _ = _ := lintegral_spinePath_eq hr (fun a ha => hstrip a (Ioo_subset_Icc_self ha)) hMark hη α hG

end GrowthFragmentationMartingales.N21.T47
