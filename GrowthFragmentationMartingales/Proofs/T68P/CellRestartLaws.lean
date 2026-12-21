/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.FreezeReadout
public import GrowthFragmentationMartingales.Proofs.T68P.GatedMixture
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Project the area-tilted test onto the stopped root history. At a live
split use the three restart channels, and at a freeze add the remaining
mother and the daughter born at the endpoint to the strict-prefix area.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19 N21 T68R

/-- The area assigned to each of the three tests of a live restart. -/
@[expose] noncomputable def cellSplitWeight (α q : ℝ) (H : ℝ≥0 × DLoc) :
    Option Bool → ℝ≥0∞
  | none => ∑' j, earlyBirthWeight α q one_pos H j
  | some false => N20.birthWeight q (switchMass 1 H)
  | some true => switchBirthWeight α q one_pos H

theorem measurable_cellSplitWeight (α q : ℝ) (i : Option Bool) :
    Measurable (fun H => cellSplitWeight α q H i) := by
  cases i with
  | none => exact Measurable.tsum (measurable_earlyBirthWeight α q one_pos)
  | some i =>
    cases i
    · exact (N20.measurable_birthWeight q).comp (measurable_switchMass 1)
    · exact measurable_switchBirthWeight α q one_pos

/-- Forget the unit coordinate in the fresh driving-array restart law. -/
@[expose] noncomputable def cellFillingPathLaw (θ : ℝ) (v : ℝ≥0) (D : ℕ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (b : ℝ) :
    ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ)) :=
  (unitRestartObservationLaw θ v D M b).map Prod.fst

theorem toMeasure_cellFillingPathLaw (θ : ℝ) (v : ℝ≥0) (D : ℕ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (b : ℝ) :
    (cellFillingPathLaw θ v D M b : Measure _) =
      M.map (fun A => movingUnitTreePath (1 - θ) v D (A, b)) := by
  rw [cellFillingPathLaw, ProbabilityMeasure.toMeasure_map,
    ← (measurePreserving_unitRestartObservationLaw θ v D M b).map_eq,
    Measure.map_map measurable_fst (measurePreserving_unitRestartObservationLaw θ v D M b).measurable]
  rfl

theorem lintegral_joined_cellFillingPathLaw
    (θ : ℝ) (v : ℝ≥0) (D : ℕ)
    (M N : Measure DrivingArray) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (b₀ b₁ : ℝ) (P : StoppedRestartParent)
    {f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : RestartPathPair D, f (joinedRestartPath θ D (P, z.1, z.2)) ∂
      (((cellFillingPathLaw θ v D M b₀ : Measure _).prod (cellFillingPathLaw θ v D N b₁)))) =
      ∫⁻ z, f (joinedRestartPath θ D (P,
        movingUnitTreePath (1 - θ) v D (z.1, b₀),
        movingUnitTreePath (1 - θ) v D (z.2, b₁))) ∂M.prod N := by
  let F (z : RestartPathPair D) := f (joinedRestartPath θ D (P, z.1, z.2))
  have hF : Measurable F := hf.comp
    ((measurable_joinedRestartPath θ D).comp (measurable_const.prodMk measurable_id))
  have h (b : ℝ) : Measurable (fun A => movingUnitTreePath (1 - θ) v D (A, b)) :=
    (measurable_movingUnitTreePath _ v D).comp (measurable_id.prodMk measurable_const)
  rw [toMeasure_cellFillingPathLaw, toMeasure_cellFillingPathLaw, Measure.map_prod_map M N (h b₀) (h b₁)]
  exact lintegral_map hF ((h b₀).prodMap (h b₁))

/-- The survivor and the daughter receive the area tilt one at a time
when conditioning on the first retained raw split. -/
theorem setLIntegral_genLimit_mul_binary_at_rawSplit_fillingLaws
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n D : ℕ)
    {speed : ℝ≥0} (hv : 0 < speed)
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) q (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ q Ar Aμ)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | RawSplitCodeEvent b e n (d w)}
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let path (w : Ω) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val
    (∀ᵐ w ∂μ.restrict E,
      jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
        ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∀ᵐ A ∂M,
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q * f (CadlagPath.ofFun (path w)) ∂μ) =
      ∫⁻ w in E, ∑ i, cellSplitWeight α q (H w) i *
        ∫⁻ z : RestartPathPair D, f (joinedRestartPath θ D
          (rawSplitParent α speed one_pos (H w), z.1, z.2)) ∂
          (siblingPair
            (fun bit => cellFillingPathLaw θ speed D M
              (b / (if bit then switchBirthSize α one_pos (H w) else switchMass 1 (H w))))
            (fun bit => cellFillingPathLaw θ speed D N
              (b / (if bit then switchBirthSize α one_pos (H w) else switchMass 1 (H w)))) i : Measure _) ∂μ := by
  intro α d H E M N g path hw hgood
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  let T (h : ℝ≥0 × DLoc) (z : DrivingArray × DrivingArray) := if SwitchTaggedLive α one_pos h then
    f (joinedRestartPath θ D (rawSplitParent α speed one_pos h,
      movingUnitTreePath α speed D (z.1, b / switchMass 1 h),
      movingUnitTreePath α speed D (z.2, b / switchBirthSize α one_pos h))) else 0
  let V (h : ℝ≥0 × DLoc) :=
    (∑' j, earlyBirthWeight α q one_pos h j) * (∫⁻ z, T h z ∂M.prod M) +
    N20.birthWeight q (switchMass 1 h) * (∫⁻ z, T h z ∂N.prod M) +
    switchBirthWeight α q one_pos h * (∫⁻ z, T h z ∂M.prod N)
  have hN_eq : N = M.withDensity (arrayBirthLimit α q) := map_areaTilted_drivingArray_eq_density hξ hAr hAμ
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := hd (measurableSet_rawSplitCodeEvent hb e n)
  have hT : Measurable (fun z : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray) => T z.1 z.2) := by
    apply Measurable.ite _ _ measurable_const
    · exact measurable_fst (measurableSet_switchTaggedLive α one_pos)
    · apply hf.comp
      apply (measurable_joinedRestartPath θ D).comp
      exact ((measurable_rawSplitParent α speed one_pos).comp measurable_fst).prodMk
        (((measurable_movingUnitTreePath α speed D).comp (measurable_snd.fst.prodMk
          (measurable_const.div ((measurable_switchMass 1).comp measurable_fst)))).prodMk
          ((measurable_movingUnitTreePath α speed D).comp (measurable_snd.snd.prodMk
            (measurable_const.div ((measurable_switchBirthSize α one_pos).comp measurable_fst)))))
  have hV : Measurable V := by
    change Measurable (fun h => cellSplitWeight α q h none * _ +
      cellSplitWeight α q h (some false) * _ + cellSplitWeight α q h (some true) * _)
    exact (((measurable_cellSplitWeight α q none).mul hT.lintegral_prod_right').add
      ((measurable_cellSplitWeight α q (some false)).mul hT.lintegral_prod_right')).add
      ((measurable_cellSplitWeight α q (some true)).mul hT.lintegral_prod_right')
  have htest := setLIntegral_genLimit_mul_binary_at_rawSplit hξ D₀ hm had hb e n D hv f hf hw hgood
  calc
    _ = ∫⁻ h, V h ∂(μ.restrict E).map H := by simpa only [V, T, E, RawSplitCodeEvent, H, M, α, d, path, hN_eq] using htest
    _ = ∫⁻ w in E, V (H w) ∂μ := lintegral_map hV hH
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hw, ae_restrict_mem hE] with w hw' hwE
      have hwE' : firstLiveJump e n (d w) ∧ FirstRetainedRawSplit 1 b (H w).1 (H w).2.1 := hwE
      have hgate := switchTaggedLive_of_firstRetainedRawSplit (α := α) one_pos (show 0 < (b : ℝ) from hb)
        hm.1.le (e n) (d w) hwE'.1.2 hw'.1 hwE'.2
      have hT_eq (z : DrivingArray × DrivingArray) : T (H w) z =
          f (joinedRestartPath θ D (rawSplitParent α speed one_pos (H w),
            movingUnitTreePath α speed D (z.1, b / switchMass 1 (H w)),
            movingUnitTreePath α speed D (z.2, b / switchBirthSize α one_pos (H w)))) :=
        ite_eq_left hgate
      have hn₀ : (none : Option Bool) ≠ some false := by decide
      have hn₁ : (none : Option Bool) ≠ some true := by decide
      simp only [V, hT_eq, Fintype.sum_option, Fintype.sum_bool, cellSplitWeight,
        siblingPair, hn₀, hn₁, Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true,
        ite_true, ite_false, ProbabilityMeasure.toMeasure_prod, lintegral_joined_cellFillingPathLaw _ _ _ _ _ _ _ _ hf]
      ac_rfl

end GrowthFragmentationMartingales.T68P
