/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CellRestartLaws
public import GrowthFragmentationMartingales.Proofs.T68P.CellFreezeLaw
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellPartition

/-!
Use the ordinary raw split selector for the area-tilted test on the
same parent history. Its complement uses the full freeze projection.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19 N21 T68R

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩

@[expose] noncomputable def cellHistoryWeight (α q b : ℝ) (e : ℕ → JumpCutIndex)
    (d : KilledDriver) (i : Option Bool) : ℝ≥0∞ :=
  match ordinaryRawSplitIndex e 1 b d with
  | none => if i = none then measurableFreezeWeight q b d else 0
  | some n => cellSplitWeight α q (jumpCutHistory (e n) d.1) i

theorem measurable_cellHistoryWeight (α q : ℝ) {b : ℝ} (hb : 0 < b)
    (e : ℕ → JumpCutIndex) (i : Option Bool) :
    Measurable (fun d => cellHistoryWeight α q b e d i) := by
  let G (z : KilledDriver × Option ℕ) :=
    match z.2 with
    | none => if i = none then measurableFreezeWeight q b z.1 else 0
    | some n => cellSplitWeight α q (jumpCutHistory (e n) z.1.1) i
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro n
    cases n with
    | none =>
      change Measurable (fun d => if i = none then measurableFreezeWeight q b d else 0)
      split_ifs
      · exact measurable_measurableFreezeWeight q b
      · exact measurable_const
    | some n =>
      exact (measurable_cellSplitWeight α q i).comp ((measurable_jumpCutHistory (e n)).comp measurable_fst)
  exact hG.comp (measurable_id.prodMk (measurable_ordinaryRawSplitIndex e 1 hb))

private theorem no_index_of_live_freeze {b : ℝ} (hb : 0 < b) (e : ℕ → JumpCutIndex)
    (d : KilledDriver) (hlive : (lowerPassageHistory (Real.log b) d.1).1 < d.2)
    (hno : FreezeNoRawSplit b (lowerPassageHistory (Real.log b) d.1)) :
    ordinaryRawSplitIndex e 1 b d = none := by
  cases h : ordinaryRawSplitIndex e 1 b d with
  | none => rfl
  | some n =>
    have H := (ordinaryRawSplitIndex_eq_some_iff e 1 b d n).mp h
    exact (not_freezeNoRawSplit_of_rawSplitCodeEvent H hb hlive hno).elim

set_option maxHeartbeats 800000 in
/-- The selected area-tilted test combines the no-split freeze and the
three channels on each of the countably coded first splits. -/
theorem lintegral_cellHistoryMixture
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (D : ℕ) {speed : ℝ≥0} (hv : 0 < speed)
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) q (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ q Ar Aμ)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := lowerPassageHistory (Real.log b) (d w).1
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (d w)
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let Z (w : Ω) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val
    (∀ᵐ w ∂μ,
      (0 < (H w).1 ∧ (H w).1 < ζ w []) ∧ RegularWatchCutoff b (g w) ∧
        jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
        ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∀ᵐ A ∂M,
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q * f (CadlagPath.ofFun (Z w)) ∂μ) =
      ∫⁻ w, ∑ i, cellHistoryWeight α q b e (d w) i *
        ∫⁻ z : RestartPathPair D,
          f (if (P w).1 = true then joinedRestartPath θ D (P w, z.1, z.2) else CadlagPath.ofFun (Z w))
          ∂(siblingPair (fun bit => cellFillingPathLaw θ speed D M (b / (P w).2.2.1 bit))
            (fun bit => cellFillingPathLaw θ speed D N (b / (P w).2.2.1 bit)) i : Measure _) ∂μ := by
  intro α d H P M N g Z hgood hM
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  let A := {w | (H w).1 < ζ w [] ∧ FreezeNoRawSplit b (H w)}
  let E (n : ℕ) := {w | RawSplitCodeEvent b e n (d w)}
  let J (w : Ω) := genLimit α 1 (ξ w) (ζ w) q * f (CadlagPath.ofFun (Z w))
  let V (w : Ω) :=
    ∑ i, cellHistoryWeight α q b e (d w) i *
      ∫⁻ z : RestartPathPair D,
        f (if (P w).1 = true then joinedRestartPath θ D (P w, z.1, z.2) else CadlagPath.ofFun (Z w))
        ∂(siblingPair (fun bit => cellFillingPathLaw θ speed D M (b / (P w).2.2.1 bit))
          (fun bit => cellFillingPathLaw θ speed D N (b / (P w).2.2.1 bit)) i : Measure _)
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_lowerPassageHistory _).comp hd.fst
  have hA : MeasurableSet A := (measurableSet_lt hH.fst hd.snd).inter
    (hH (measurableSet_freezeNoRawSplit hb))
  have hE (n : ℕ) : MeasurableSet (E n) := hd (measurableSet_rawSplitCodeEvent hb e n)
  have hpart (F : Ω → ℝ≥0∞) :
      (∫⁻ w, F w ∂μ) = (∫⁻ w in A, F w ∂μ) + ∑' n, ∫⁻ w in E n, F w ∂μ :=
    lintegral_eq_freeze_add_rawSplitSum (α := α) (hξ.isDriver []) e he hb F
      (hgood.mono fun _ h => ⟨h.1.2, h.2.2.2.1, h.2.1⟩)
  calc
    _ = (∫⁻ w in A, J w ∂μ) + ∑' n, ∫⁻ w in E n, J w ∂μ := hpart J
    _ = (∫⁻ w in A, V w ∂μ) + ∑' n, ∫⁻ w in E n, V w ∂μ := by
      congr 1
      · have hb' : (0 : ℝ) < b := hb
        have htest := setLIntegral_genLimit_mul_binary_at_freeze hξ hb' hm had (D + 1) speed hf
          (ae_restrict_of_ae (hgood.mono fun _ h =>
            ⟨h.1.1, h.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2⟩))
        refine htest.trans (lintegral_congr_ae ?_)
        filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hgood] with w hw hg
        have hi := no_index_of_live_freeze hb' e (d w) hw.1 hw.2
        have hflag : (P w).1 = false := by simp only [P, ordinaryCellParent, hi]
        have hweight := measurableFreezeWeight_eq_freezeCellWeight (α := α) (q := q) hb' (d w)
          hg.1.1 hg.1.2 hg.2.2.2.1 hg.2.1
        simp only [V, Fintype.sum_option, Fintype.sum_bool, cellHistoryWeight, hi, hflag,
          Bool.false_eq_true, Option.some_ne_none, ite_true, ite_false, zero_mul, add_zero,
          lintegral_const, measure_univ, mul_one]
        rw [hweight]
      · apply tsum_congr
        intro n
        have htest := setLIntegral_genLimit_mul_binary_at_rawSplit_fillingLaws hξ D₀ hm had hb e n D hv
          hAr hAμ f hf (ae_restrict_of_ae (hgood.mono fun _ h => h.2.2)) hM
        refine htest.trans (lintegral_congr_ae ?_)
        filter_upwards [ae_restrict_mem (hE n)] with w hw
        have hi := (ordinaryRawSplitIndex_eq_some_iff e 1 b (d w) n).mpr hw
        have hP : P w = rawSplitParent α speed one_pos (jumpCutHistory (e n) (d w).1) :=
          ordinaryCellParent_some θ speed e zero_lt_one hw
        simp only [V, cellHistoryWeight, hi, hP]
        rfl
    _ = _ := (hpart V).symm

private theorem measurable_lintegral_cellFillingJoin
    (θ : ℝ) (v : ℝ≥0) (D : ℕ) (b : ℝ)
    (M N : Measure DrivingArray) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    {f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun H : ℝ≥0 × DLoc => ∫⁻ z : RestartPathPair D,
      f (joinedRestartPath θ D (rawSplitParent (1 - θ) v one_pos H, z.1, z.2)) ∂
        ((cellFillingPathLaw θ v D M (b / switchMass 1 H) : Measure _).prod
          (cellFillingPathLaw θ v D N (b / switchBirthSize (1 - θ) one_pos H) : Measure _))) := by
  simp_rw [lintegral_joined_cellFillingPathLaw _ _ _ _ _ _ _ _ hf]
  have h : Measurable (fun z : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray) =>
      f (joinedRestartPath θ D (rawSplitParent (1 - θ) v one_pos z.1,
        movingUnitTreePath (1 - θ) v D (z.2.1, b / switchMass 1 z.1),
        movingUnitTreePath (1 - θ) v D (z.2.2, b / switchBirthSize (1 - θ) one_pos z.1)))) := by
    refine hf.comp ((measurable_joinedRestartPath θ D).comp ?_)
    exact ((measurable_rawSplitParent _ v one_pos).comp measurable_fst).prodMk
      (((measurable_movingUnitTreePath _ v D).comp (measurable_snd.fst.prodMk
        (measurable_const.div ((measurable_switchMass 1).comp measurable_fst)))).prodMk
        ((measurable_movingUnitTreePath _ v D).comp (measurable_snd.snd.prodMk
          (measurable_const.div ((measurable_switchBirthSize _ one_pos).comp measurable_fst)))))
  exact h.lintegral_prod_right'

set_option maxHeartbeats 600000 in
/-- Each of the selected cell tests is a.e. measurable on the ordinary
space, so the exact mixture can be transported through the coupling. -/
theorem aemeasurable_cellHistory_test
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {d : W → KilledDriver} (hd : Measurable d)
    (θ : ℝ) (v : ℝ≥0) (D : ℕ) {b : ℝ} (hb : 0 < b) (e : ℕ → JumpCutIndex)
    (M N : Measure DrivingArray) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    {Y : W → CadlagPath (cutoffAddresses (D + 1) → ℝ)} (hY : AEMeasurable Y μ)
    {f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (i : Option Bool) :
    let P (w : W) := ordinaryCellParent θ v e one_pos b (d w)
    AEMeasurable (fun w => ∫⁻ z : RestartPathPair D,
      f (if (P w).1 = true then joinedRestartPath θ D (P w, z.1, z.2) else Y w) ∂
        (siblingPair (fun bit => cellFillingPathLaw θ v D M (b / (P w).2.2.1 bit))
          (fun bit => cellFillingPathLaw θ v D N (b / (P w).2.2.1 bit)) i : Measure _)) μ := by
  intro P
  let M₀ := if i = some false then N else M
  let M₁ := if i = some true then N else M
  let : IsProbabilityMeasure M₀ := by dsimp only [M₀]; split_ifs <;> infer_instance
  let : IsProbabilityMeasure M₁ := by dsimp only [M₁]; split_ifs <;> infer_instance
  let G (z : W × Option ℕ) :=
    match z.2 with
    | none => f (hY.mk Y z.1)
    | some n =>
      let H := jumpCutHistory (e n) (d z.1).1
      ∫⁻ z : RestartPathPair D, f (joinedRestartPath θ D (rawSplitParent (1 - θ) v one_pos H, z.1, z.2))
        ∂((cellFillingPathLaw θ v D M₀ (b / switchMass 1 H) : Measure _).prod
          (cellFillingPathLaw θ v D M₁ (b / switchBirthSize (1 - θ) one_pos H) : Measure _))
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro n
    cases n with
    | none => exact hf.comp hY.measurable_mk
    | some n =>
      exact (measurable_lintegral_cellFillingJoin θ v D b M₀ M₁ hf).comp
        ((measurable_jumpCutHistory (e n)).comp hd.fst)
  let I := ordinaryRawSplitIndex e 1 b ∘ d
  have hI : Measurable I := (measurable_ordinaryRawSplitIndex e 1 hb).comp hd
  refine (hG.comp (measurable_id.prodMk hI)).aemeasurable.congr ?_
  filter_upwards [hY.ae_eq_mk] with w hw
  change G (w, I w) = _
  cases h : ordinaryRawSplitIndex e 1 b (d w) with
  | none =>
    have hflag : (P w).1 = false := by simp only [P, ordinaryCellParent, h]
    simp only [I, Function.comp_apply, G, h, hflag, Bool.false_eq_true, ite_false, lintegral_const,
      measure_univ, mul_one, hw]
  | some n =>
    have hP : P w = rawSplitParent (1 - θ) v one_pos (jumpCutHistory (e n) (d w).1) :=
      ordinaryCellParent_some θ v e one_pos ((ordinaryRawSplitIndex_eq_some_iff e 1 b (d w) n).mp h)
    simp only [I, Function.comp_apply, G, h, hP]
    change _ = ∫⁻ z : RestartPathPair D, f (joinedRestartPath θ D
      (rawSplitParent (1 - θ) v one_pos (jumpCutHistory (e n) (d w).1), z.1, z.2)) ∂_
    simp only [siblingPair, ProbabilityMeasure.toMeasure_prod]
    dsimp only [M₀, M₁]
    by_cases h₀ : i = some false <;> by_cases h₁ : i = some true <;>
      simp only [h₀, h₁, ite_true, ite_false] <;> rfl

set_option maxHeartbeats 1000000 in
/-- The area-tilted cell mixture is the law of the chronological
readout on any coupling carrying the ordinary cell family. -/
theorem cellFillingPathLaw_measure_apply_on_coupling
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (D : ℕ) {speed : ℝ≥0} (hv : 0 < speed)
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) q (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ q Ar Aμ)
    {W : Type} [MeasurableSpace W] {ρ : Measure W}
    {J : W → Ω} (hJ : MeasurePreserving J ρ μ)
    {S : Set (CadlagPath (cutoffAddresses (D + 1) → ℝ))} (hS : MeasurableSet S) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := lowerPassageHistory (Real.log b) (d w).1
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (d w)
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let Z (w : Ω) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val
    (∀ᵐ w ∂μ,
      (0 < (H w).1 ∧ (H w).1 < ζ w []) ∧ RegularWatchCutoff b (g w) ∧
        jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
        ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∀ᵐ A ∂M,
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    AEPath μ Z →
    (∀ᵐ A ∂M, RawUnitGood α b A) →
    (cellFillingPathLaw θ speed (D + 1) N b : Measure _) S =
      ∑ i, ∫⁻ w, cellHistoryWeight α q b e (d (J w)) i *
        ((siblingPair (fun bit => cellFillingPathLaw θ speed D M (b / (P (J w)).2.2.1 bit))
          (fun bit => cellFillingPathLaw θ speed D N (b / (P (J w)).2.2.1 bit)) i).map
          (fun z : RestartPathPair D =>
            if (P (J w)).1 = true then joinedRestartPath θ D (P (J w), z.1, z.2)
            else CadlagPath.ofFun (Z (J w))) : Measure _) S ∂ρ := by
  intro α d H P M N g Z hgood hM hZ hraw
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  let E := RestartPathPair D
  let Y (w : Ω) := CadlagPath.ofFun (Z w)
  let F (w : Ω) (z : E) :=
    if (P w).1 = true then joinedRestartPath θ D (P w, z.1, z.2) else Y w
  let Q (w : Ω) (i : Option Bool) :=
    siblingPair (fun bit => cellFillingPathLaw θ speed D M (b / (P w).2.2.1 bit))
      (fun bit => cellFillingPathLaw θ speed D N (b / (P w).2.2.1 bit)) i
  let f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  have hFu (w : Ω) : Measurable (F w) := by
    by_cases h : (P w).1 = true
    · have hJ' : Measurable ((joinedRestartPath θ D) ∘ fun z : E => (P w, z)) :=
        (measurable_joinedRestartPath θ D).comp (measurable_const.prodMk measurable_id)
      rw [show F w = (joinedRestartPath θ D) ∘ fun z : E => (P w, z) from
        funext fun _ => ite_eq_left h]
      exact hJ'
    · rw [show F w = fun _ : E => Y w from funext fun _ => ite_eq_right h]
      exact measurable_const
  have htest (w : Ω) (i : Option Bool) :
      ((Q w i).map (F w) : Measure _) S = ∫⁻ z, f (F w z) ∂(Q w i : Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map, ← lintegral_map hf (hFu w)]
    exact (lintegral_indicator_one hS).symm
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hweight (i : Option Bool) : Measurable (fun w => cellHistoryWeight α q b e (d w) i) :=
    (measurable_cellHistoryWeight α q hb e i).comp hd
  have hw (i : Option Bool) : AEMeasurable (fun w =>
      cellHistoryWeight α q b e (d w) i * ((Q w i).map (F w) : Measure _) S) μ := by
    simp_rw [htest]
    exact (hweight i).aemeasurable.mul
      (aemeasurable_cellHistory_test hd θ speed D hb e M N hZ.aemeasurable_ofFun hf i)
  have hmap := map_fst_areaTilted_eq_withDensity_genLimit hAr hAμ
  have hAC : Aμ.map Prod.fst ≪ μ := by
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  have hY := hZ.aemeasurable_ofFun.mono_ac hAC
  have hideal :
      (cellFillingPathLaw θ speed (D + 1) N b : Measure _) = (Aμ.map Prod.fst).map Y := by
    unfold cellFillingPathLaw
    rw [unitRestartObservationLaw_areaTilted_eq_jointLaw hξ speed (D + 1) hAr hAμ hraw,
      ProbabilityMeasure.toMeasure_map, toMeasure_jointLaw]
    have hcomp : AEMeasurable (Y ∘ Prod.fst) Aμ := hY.comp_quasiMeasurePreserving
      ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩
    let F (z : Ω × (ℕ → ℕ)) := (Y z.1, ())
    have hF : AEMeasurable F Aμ := hcomp.prodMk aemeasurable_const
    change (Aμ.map F).map Prod.fst = _
    have hp : (Aμ.map F).map Prod.fst = Aμ.map (Prod.fst ∘ F) :=
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF
    have hpush : (Aμ.map Prod.fst).map Y = Aμ.map (Y ∘ Prod.fst) :=
      AEMeasurable.map_map_of_aemeasurable hY measurable_fst.aemeasurable
    exact hp.trans hpush.symm
  calc
    _ = ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q * f (Y w) ∂μ := by
      rw [hideal, ← lintegral_indicator_one hS, lintegral_map' hf.aemeasurable hY, hmap]
      exact lintegral_withDensity_eq_lintegral_mul₀ (N26.measurable_genLimit hξ α 1 q).aemeasurable
        (hf.comp_aemeasurable hZ.aemeasurable_ofFun)
    _ = ∫⁻ w, ∑ i, cellHistoryWeight α q b e (d w) i *
        (∫⁻ z, f (F w z) ∂(Q w i : Measure E)) ∂μ :=
      lintegral_cellHistoryMixture hξ D₀ hm had hb e he D hv hAr hAμ f hf hgood hM
    _ = ∑ i, ∫⁻ w, cellHistoryWeight α q b e (d w) i * ((Q w i).map (F w) : Measure _) S ∂μ := by
      simp_rw [← htest]
      exact lintegral_finsetSum' _ fun i _ => hw i
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let integrand (w : Ω) := cellHistoryWeight α q b e (d w) i * ((Q w i).map (F w) : Measure _) S
      calc
        _ = ∫⁻ w, integrand w ∂ρ.map J := congrArg (fun M => ∫⁻ w, integrand w ∂M) hJ.map_eq.symm
        _ = _ := lintegral_map' (hJ.map_eq.symm ▸ hw i) hJ.measurable.aemeasurable

end GrowthFragmentationMartingales.T68P
