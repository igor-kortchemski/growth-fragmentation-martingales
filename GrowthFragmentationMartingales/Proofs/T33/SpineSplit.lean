/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SpineTime

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N4 N5 N6

private theorem measurePreserving_transpose_prod {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure A) (Q : Measure B) (R : Measure C) (S : Measure D)
    [SFinite P] [SFinite Q] [SFinite R] [SFinite S] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((P.prod Q).prod (R.prod S)) ((P.prod R).prod (Q.prod S)) := by
  have hmid : MeasurePreserving (fun p : B × (C × D) => (p.2.1, p.1, p.2.2))
      (Q.prod (R.prod S)) (R.prod (Q.prod S)) :=
    (measurePreserving_prodAssoc R Q S).comp
      (((Measure.measurePreserving_swap (μ := Q) (ν := R)).prod (MeasurePreserving.id S)).comp
        (measurePreserving_prodAssoc Q R S).symm)
  exact (measurePreserving_prodAssoc P R (Q.prod S)).symm.comp
    (((MeasurePreserving.id P).prod hmid).comp (measurePreserving_prodAssoc P Q (R.prod S)))

private theorem map_mark_head_tail (J : ProbabilityMeasure ℝ) :
    (RealWalk.iidLaw J : Measure _).map (fun m => (m 0, RealWalk.shift 1 m)) =
      (J : Measure _).prod (RealWalk.iidLaw J : Measure _) := by
  have hi := (RealWalk.indepFun_prefix_shift J 1).comp (measurable_pi_apply (0 : Fin 1))
    (measurable_id : Measurable (id : (ℕ → ℝ) → (ℕ → ℝ)))
  have he := hi.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (RealWalk.measurable_shift 1).aemeasurable
  change Measure.map (fun m => (m 0, RealWalk.shift 1 m)) (RealWalk.iidLaw J : Measure _) = _ at he
  rwa [RealWalk.map_coord, RealWalk.iidLaw_map_shift] at he

/-- The first waiting time and mark are independent of the two tail sequences,
and of the original mother path. -/
theorem map_spineInputs_first {rate : ℝ} (hr : 0 < rate) (J : ProbabilityMeasure ℝ)
    (Q : Measure ZeroDriver) [SFinite Q] :
    (Q.prod (markedSwitchLaw J)).map
      (fun p : SpinePoint => ((firstSwitch rate p.2.1, p.2.2 0),
        (p.1, RealWalk.shift 1 p.2.1, RealWalk.shift 1 p.2.2))) =
      ((switchTimeLaw (-rate)).prod (J : Measure ℝ)).prod (Q.prod (markedSwitchLaw J)) := by
  let G : Measure (ℕ → ℝ) := gapLaw
  let M : Measure (ℕ → ℝ) := RealWalk.iidLaw J
  let A (g : ℕ → ℝ) := (firstSwitch rate g, RealWalk.shift 1 g)
  let B (m : ℕ → ℝ) := (m 0, RealWalk.shift 1 m)
  have hA : Measurable A := (measurable_firstSwitch rate).prodMk (RealWalk.measurable_shift 1)
  have hB : Measurable B := (measurable_pi_apply 0).prodMk (RealWalk.measurable_shift 1)
  have hS := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
  let S := switchTimeLaw (-rate)
  let H : (ℕ → ℝ) × (ℕ → ℝ) → (ℝ≥0 × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
    fun p => ((firstSwitch rate p.1, p.2 0), (RealWalk.shift 1 p.1, RealWalk.shift 1 p.2))
  have hH : Measurable H := ((hA.fst.comp measurable_fst).prodMk (hB.fst.comp measurable_snd)).prodMk
    ((hA.snd.comp measurable_fst).prodMk (hB.snd.comp measurable_snd))
  have hmap : (G.prod M).map H = (S.prod (J : Measure ℝ)).prod (G.prod M) := by
    let T (p : (ℝ≥0 × (ℕ → ℝ)) × (ℝ × (ℕ → ℝ))) := ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hT : Measurable T := (measurePreserving_transpose_prod S G (J : Measure ℝ) M).measurable
    change (G.prod M).map (T ∘ Prod.map A B) = _
    rw [← Measure.map_map hT (hA.prodMap hB), ← Measure.map_prod_map G M hA hB]
    have h₁ : G.map A = S.prod G := map_firstSwitch_head_tail hr
    have h₂ : M.map B = (J : Measure ℝ).prod M := map_mark_head_tail J
    rw [h₁, h₂]
    exact (measurePreserving_transpose_prod S G (J : Measure ℝ) M).map_eq
  let R (p : ZeroDriver × ((ℝ≥0 × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)))) :=
    (p.2.1, p.1, p.2.2)
  have hR : MeasurePreserving R (Q.prod ((S.prod (J : Measure ℝ)).prod (G.prod M)))
      ((S.prod (J : Measure ℝ)).prod (Q.prod (G.prod M))) :=
    (measurePreserving_prodAssoc (S.prod (J : Measure ℝ)) Q (G.prod M)).comp
      (((Measure.measurePreserving_swap (μ := Q) (ν := S.prod (J : Measure ℝ))).prod
        (MeasurePreserving.id (G.prod M))).comp
        (measurePreserving_prodAssoc Q (S.prod (J : Measure ℝ)) (G.prod M)).symm)
  change (Q.prod (G.prod M)).map (R ∘ Prod.map id H) = _
  rw [← Measure.map_map hR.measurable (measurable_id.prodMap hH),
    ← Measure.map_prod_map _ _ measurable_id hH, Measure.map_id, hmap]
  exact hR.map_eq

/-- Centering the mother after a deterministic time gives another zero-start path. -/
@[expose] def motherShift (s : ℝ≥0) (f : ZeroDriver) : ZeroDriver :=
  ⟨DLoc.shift s f.1, by simp [DLoc.shift]⟩

theorem measurable_motherShift : Measurable (fun p : ℝ≥0 × ZeroDriver => motherShift p.1 p.2) :=
  (DLoc.measurable_shift.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk

theorem measurable_motherPrefix :
    Measurable (fun p : ℝ≥0 × ZeroDriver => driverPrefix p.1 p.2.1) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (DLoc.measurable_eval₂.comp
    ((measurable_subtype_coe.comp measurable_snd).prodMk
      (measurable_const.min measurable_fst))).comap_le

/-- The centered future and the mother stopped at a deterministic time factor,
and the centered future has the original driver law. -/
theorem map_motherPrefix_shift {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q) (s : ℝ≥0) :
    Q.map (fun f => (driverPrefix s f.1, motherShift s f)) =
      (Q.map (fun f => driverPrefix s f.1)).prod Q := by
  let := h.isProbabilityMeasure
  let P (f : ZeroDriver) := driverPrefix s f.1
  let A (f : ZeroDriver) (t : Iic s) := f.1.1 t
  let U (f : ZeroDriver) := motherShift s f
  let V (f : ZeroDriver) (t : ℝ≥0) := (U f).1.1 t
  have hP : Measurable P := (measurable_driverPrefix s).comp measurable_subtype_coe
  have hU : Measurable U := measurable_motherShift.comp (measurable_const.prodMk measurable_id)
  have hind : IndepFun P U Q := by
    apply indep_of_indep_of_le (indepFun_process_shift h s)
    · change MeasurableSpace.comap P
        (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ MeasurableSpace.comap A inferInstance
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      let r : Iic s := ⟨min t s, min_le_right _ _⟩
      change MeasurableSpace.comap ((fun x : Iic s → ℝ => x r) ∘ A) inferInstance ≤
        MeasurableSpace.comap A inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
    · change MeasurableSpace.comap U (MeasurableSpace.comap Subtype.val
        (inferInstance : MeasurableSpace DLoc)) ≤ MeasurableSpace.comap V inferInstance
      rw [MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono dloc_le_comap |>.trans_eq (MeasurableSpace.comap_comp)
  have hshift : Q.map U = Q := by
    have hcomap : (inferInstance : MeasurableSpace ZeroDriver) ≤
        (inferInstance : MeasurableSpace Path).comap (fun f : ZeroDriver => f.1.1) := by
      exact (MeasurableSpace.comap_mono dloc_le_comap).trans_eq (MeasurableSpace.comap_comp)
    ext S hS
    obtain ⟨B, hB, rfl⟩ := hcomap S hS
    have hvals : Measurable (fun f : ZeroDriver => f.1.1) := Measurable.of_eval h.measurable
    have he := congrArg (fun M => M B) (driverPathLaw_eq (isDriver_shift h s) h)
    rw [Measure.map_apply hU (hvals hB)]
    have hcomp : Measurable (fun f => (U f).1.1) := hvals.comp hU
    change Q.map (fun f => (U f).1.1) B = Q.map (fun f : ZeroDriver => f.1.1) B at he
    rw [Measure.map_apply hcomp hB, Measure.map_apply hvals hB] at he
    exact he
  exact (hind.map_prod_eq_prod_map_map hP.aemeasurable hU.aemeasurable).trans (by rw [hshift])

end GrowthFragmentationMartingales.N13
