/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SpineSplit

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N5

/-- At the first switch the stopped mother history and switch mark can be tested
jointly with an independent restarted spine. -/
theorem lintegral_spine_first_restart {rate : ℝ} (hr : 0 < rate)
    (J : ProbabilityMeasure ℝ) {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {H : ℝ≥0 × DLoc × ℝ × SpinePoint → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, H (firstSwitch rate p.2.1, driverPrefix (firstSwitch rate p.2.1) p.1.1,
      p.2.2 0, spineTail rate p) ∂Q.prod (markedSwitchLaw J)) =
      ∫⁻ s, ∫⁻ f, ∫⁻ z, ∫⁻ p, H (s, driverPrefix s f.1, z, p)
        ∂Q.prod (markedSwitchLaw J) ∂(J : Measure ℝ) ∂Q ∂switchTimeLaw (-rate) := by
  let S := switchTimeLaw (-rate)
  let M := markedSwitchLaw J
  let J' := (J : Measure ℝ)
  let := h.isProbabilityMeasure
  let : IsProbabilityMeasure S := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
  let W (p : (ℝ≥0 × ℝ) × SpinePoint) :=
    H (p.1.1, driverPrefix p.1.1 p.2.1.1, p.1.2, motherShift p.1.1 p.2.1, p.2.2)
  have hW : Measurable W :=
    hH.comp (measurable_fst.fst.prodMk
      ((measurable_motherPrefix.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
        (measurable_fst.snd.prodMk
          ((measurable_motherShift.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
          measurable_snd.snd))))
  let P (p : SpinePoint) := ((firstSwitch rate p.2.1, p.2.2 0),
    (p.1, RealWalk.shift 1 p.2.1, RealWalk.shift 1 p.2.2))
  have hP : Measurable P := by
    exact (((measurable_firstSwitch rate).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk (measurable_fst.prodMk
        (((RealWalk.measurable_shift 1).comp measurable_snd.fst).prodMk
          ((RealWalk.measurable_shift 1).comp measurable_snd.snd)))
  let V (p : (ℝ≥0 × ℝ) × (DLoc × SpinePoint)) := H (p.1.1, p.2.1, p.1.2, p.2.2)
  have hV : Measurable V := hH.comp (measurable_fst.fst.prodMk
    (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  calc
    _ = ∫⁻ p, W p ∂(S.prod J').prod (Q.prod M) := by
      change (∫⁻ p, W (P p) ∂Q.prod M) = _
      rw [← lintegral_map hW hP, map_spineInputs_first hr J Q]
    _ = ∫⁻ q, ∫⁻ f, ∫⁻ u, W (q, f, u) ∂M ∂Q ∂S.prod J' := by
      rw [lintegral_prod _ hW.aemeasurable]
      apply lintegral_congr
      intro q
      exact lintegral_prod _ (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ q, ∫⁻ f, ∫⁻ p, V (q, driverPrefix q.1 f.1, p)
          ∂Q.prod M ∂Q ∂S.prod J' := by
      apply lintegral_congr
      intro q
      let g (f : ZeroDriver) := (driverPrefix q.1 f.1, motherShift q.1 f)
      have hg : Measurable g :=
        ((measurable_driverPrefix q.1).comp measurable_subtype_coe).prodMk
          (measurable_motherShift.comp (measurable_const.prodMk measurable_id))
      let K (p : (DLoc × ZeroDriver) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
        V (q, p.1.1, p.1.2, p.2)
      have hK : Measurable K :=
        hV.comp (measurable_const.prodMk
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      calc
        _ = ∫⁻ p, K (g p.1, p.2) ∂Q.prod M := by
          exact (lintegral_prod _ (hK.comp (hg.prodMap measurable_id)).aemeasurable).symm
        _ = ∫⁻ p, K p ∂((Q.map (fun f => driverPrefix q.1 f.1)).prod Q).prod M := by
          have hmap := Measure.map_prod_map Q M hg
            (measurable_id : Measurable (id : ((ℕ → ℝ) × (ℕ → ℝ)) → _))
          rw [Measure.map_id] at hmap
          rw [← map_motherPrefix_shift h q.1]
          change _ = ∫⁻ p, K p ∂(Q.map g).prod M
          rw [hmap]
          exact (lintegral_map hK (hg.prodMap measurable_id)).symm
        _ = _ := by
          let Qp := Q.map (fun f => driverPrefix q.1 f.1)
          have hpre : Measurable (fun f : ZeroDriver => driverPrefix q.1 f.1) :=
            (measurable_driverPrefix q.1).comp measurable_subtype_coe
          have hv : Measurable (fun p : DLoc × SpinePoint => V (q, p.1, p.2)) :=
            hV.comp (measurable_const.prodMk measurable_id)
          change (∫⁻ p, K p ∂(Qp.prod Q).prod M) = _
          have he := (measurePreserving_prodAssoc Qp Q M).lintegral_comp hv
          change (∫⁻ p, K p ∂(Qp.prod Q).prod M) =
            (∫⁻ p : DLoc × SpinePoint, V (q, p.1, p.2) ∂Qp.prod (Q.prod M)) at he
          rw [he, lintegral_prod _ hv.aemeasurable, lintegral_map hv.lintegral_prod_right' hpre]
    _ = _ := by
      let A (p : (ℝ≥0 × ℝ) × ZeroDriver) :=
        ∫⁻ u, H (p.1.1, driverPrefix p.1.1 p.2.1, p.1.2, u) ∂Q.prod M
      have hA : Measurable A := by
        have hK : Measurable (fun p : ((ℝ≥0 × ℝ) × ZeroDriver) × SpinePoint =>
            H (p.1.1.1, driverPrefix p.1.1.1 p.1.2.1, p.1.1.2, p.2)) :=
          hH.comp (measurable_fst.fst.fst.prodMk
            ((measurable_motherPrefix.comp
              (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
                (measurable_fst.fst.snd.prodMk measurable_snd)))
        exact hK.lintegral_prod_right' 
      change (∫⁻ q, ∫⁻ f, A (q, f) ∂Q ∂S.prod J') =
        ∫⁻ s, ∫⁻ f, ∫⁻ z, A ((s, z), f) ∂J' ∂Q ∂S
      rw [lintegral_prod _ hA.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro s
      exact lintegral_lintegral_swap (hA.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

end GrowthFragmentationMartingales.N13
