/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedObservation
public import GrowthFragmentationMartingales.Proofs.T42.TaggedMeasurable
public import GrowthFragmentationMartingales.Proofs.T42.RowReadback
public import GrowthFragmentationMartingales.Proofs.T42.RowProjection
public import GrowthFragmentationMartingales.Proofs.T42.ConcatenatedLaw

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N21

open N13 (SpinePoint ZeroDriver markedSwitchLaw daughterMarkProbability spineDriver
  markedSpinePath switchCount gapLaw)

/-- The tagged path with its generation has the Lamperti marked-spine law,
the first clause of Theorem 4.2 (T2). -/
theorem lintegral_taggedPath_eq_spinePath
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics} {w α : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : Ω' → Path} {N : Ω' → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible w) (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α 1 ξ ζ μ w P)
    (hη : IsMarkedDriver c w η N ν)
    {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P) =
      ∫⁻ v, G (spinePath α (η v) (N v)) ∂ν := by
  let hξ := h.isDriver []
  let := hξ.isProbabilityMeasure
  let hw := hc.2.1
  let hroot := hc.2.2.2.1
  let hw' : c.IsRoot w := ⟨hw.le, hroot⟩
  let T := N20.taggedRowTrajectory hξ α 1 hw' hc.1
  let Y (d : ℕ → Ulam → Ω) (u : Ulam) := ξ (d u.length u) []
  let L (d : ℕ → Ulam → Ω) (u : Ulam) := ζ (d u.length u) []
  let split (r : ℕ → TagRow Ω) := (fun i => (r i).1, fun i => (r i).2)
  have hsplit : Measurable split :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  let P' := T.map split
  have hPsplit : P' = T.map split := rfl
  have h' := N20.isCellDriving_ordinaryRows hξ
  have hP' : IsTiltedLaw α 1 Y L _ w P' := isTiltedLaw_splitTrajectory hξ α one_pos hw' hc.1
  obtain ⟨A, hA, hAe⟩ := exists_taggedPath_observation α
  have hG' : Measurable (G ∘ A) := hG.comp hA
  have hs : P.map (observe α 1 ξ ζ) = P'.map (observe α 1 Y L) :=
    map_taggedCells_eq_of_isCellDriving one_pos hw' hc.1 h h' hP hP'
  have hobs : (∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P) =
      ∫⁻ p, G (taggedPath α 1 (Y p.1) (L p.1) p.2) ∂P' := by
    calc
      _ = ∫⁻ p, (G ∘ A) (observe α 1 ξ ζ p) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
        rw [Function.comp_apply, observe, hAe 1 (ξ p.1) (ζ p.1) p.2 (fun u => (h.isDriver u).cadlag _) hp]
      _ = ∫⁻ p, (G ∘ A) (observe α 1 Y L p) ∂P' := by
        rw [← lintegral_map hG' (measurable_observe h α 1), hs,
          lintegral_map hG' (measurable_observe h' α 1)]
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_leafAncestor_birthTime_ne_top h' hP'] with p hp
        rw [Function.comp_apply, observe, hAe 1 (Y p.1) (L p.1) p.2 (fun u => (h'.isDriver u).cadlag _) hp]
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
  obtain ⟨r, hr, hstrip⟩ := N13.exists_esscher_strip hc
  obtain ⟨hexp, EΩ, m, W, φ, l, hφ⟩ := N13.exists_esscher_driver hc
  let _ : MeasurableSpace EΩ := m
  let Q := W.map (fun v => (⟨N4.driverPath hφ v, hφ.zero v⟩ : ZeroDriver))
  have hk : (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp).killing = 0 := rfl
  have hQ : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q := N13.isDriver_zeroDriver_top hφ hk
  let := hQ.isProbabilityMeasure
  let rate := -(c.Psi w).toReal
  let hr' : 0 < rate := neg_pos.mpr (N5.root_psi_toReal_neg hw' hc.1)
  let J := daughterMarkProbability c w hw' hc.1
  let M := Q.prod (markedSwitchLaw J)
  have hMark : IsMarkedDriver c w (markedSpinePath (fun f : ZeroDriver => f.1.1) rate)
      (fun p => switchCount rate p.2.1) M :=
    N13.isMarkedDriver_markedSpine hw hroot hc.1 hQ
  rw [hobs, hrow, lintegral_concat_row_eq_spine one_pos hw hroot hc.1 hr hstrip hξ hQ hE hG]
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
    _ = _ := lintegral_spinePath_eq hc hMark hη α hG

end GrowthFragmentationMartingales.N21
