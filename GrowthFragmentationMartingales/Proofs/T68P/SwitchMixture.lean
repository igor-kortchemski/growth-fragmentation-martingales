/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.SwitchArea
public import GrowthFragmentationMartingales.Proofs.T68P.WeightedRows
public import GrowthFragmentationMartingales.Proofs.T68P.WatchLimit

/-!
Weight the switch-tree product by the three area contributions. Integrate the
early rows under the ordinary law and put the area density on one restart
coordinate at a time.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19 N21 T68R

/-- Power of an early daughter at the stopping history, with zero for
ranks outside the strict prefix. -/
@[expose] noncomputable def earlyBirthWeight {x : ℝ} (α q : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) (j : ℕ) : ℝ≥0∞ :=
  if negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞) then
    N20.birthWeight q (negJumpSize (switchPrefix α hx H).1 j) else 0

theorem measurable_earlyBirthWeight {x : ℝ} (α q : ℝ) (hx : 0 < x) (j : ℕ) :
    Measurable (fun H => earlyBirthWeight α q hx H j) :=
  ((N20.measurable_birthWeight q).comp
    ((measurable_rankedNegJump_dloc j).2.comp (measurable_switchPrefix α hx))).ite
    (measurableSet_lt
      ((measurable_rankedNegJump_dloc j).1.comp (measurable_switchPrefix α hx))
      (measurable_coe_nnreal_ennreal.comp (measurable_switchAge α x))) measurable_const

theorem earlyRowsArea_eq_tsum {x : ℝ} (α q : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) (D : ℕ → DrivingArray) :
    earlyRowsArea α q hx H D =
      ∑' j, earlyBirthWeight α q hx H j * arrayBirthLimit α q (D j) := by
  apply tsum_congr
  intro j
  by_cases h : negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞)
  · simp [earlyBirthWeight, h]
  · simp [earlyBirthWeight, h]

theorem measurable_earlyRowsArea {x : ℝ} (α q : ℝ) (hx : 0 < x) :
    Measurable (fun p : (ℝ≥0 × DLoc) × (ℕ → DrivingArray) => earlyRowsArea α q hx p.1 p.2) := by
  simp_rw [earlyRowsArea_eq_tsum]
  exact Measurable.tsum fun j => ((measurable_earlyBirthWeight α q hx j).comp measurable_fst).mul
    ((measurable_arrayBirthLimit α q).comp ((measurable_pi_apply j).comp measurable_snd))

private def unitDaughters (A : DrivingArray) (j : ℕ) (u : Ulam) : KilledDriver := A (u ++ [j])

private noncomputable def unitDaughterArea (α q : ℝ) (A : DrivingArray) : ℝ≥0∞ :=
  daughterRowsArea α q 1 (A []) (unitDaughters A)

set_option maxHeartbeats 1000000 in
private theorem measurable_unitDaughterArea (α q : ℝ) : Measurable (unitDaughterArea α q) := by
  let T (A : DrivingArray) : ℝ × (KilledDriver × (ℕ → DrivingArray)) :=
    (1, A [], unitDaughters A)
  have hD : Measurable unitDaughters := by
    change Measurable (fun (A : DrivingArray) (j : ℕ) (u : Ulam) => A (u ++ [j]))
    exact measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u => measurable_pi_apply (u ++ [j])
  have hT : Measurable T := measurable_const.prodMk ((measurable_pi_apply []).prodMk hD)
  change Measurable ((fun z => daughterRowsArea α q z.1 z.2.1 z.2.2) ∘ T)
  exact (measurable_daughterRowsArea α q).comp hT

private theorem ae_unitDaughterArea_eq_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p)
    (had : c.IsAdmissible p) (α : ℝ) :
    unitDaughterArea α q =ᵐ[μ.map (drivingArray hξ)] arrayBirthLimit α q := by
  apply (ae_map_iff (measurable_drivingArray hξ).aemeasurable
    (measurableSet_eq_fun (measurable_unitDaughterArea α q) (measurable_arrayBirthLimit α q))).mpr
  exact (ae_genLimit_eq_daughterRowsArea hξ hm had α).symm.trans
    (ae_arrayBirthLimit_eq_genLimit hξ α q).symm

/-- Exact area-weighted switch-tree product for the joined finite-depth
readout at a selected raw split. The mother and daughter terms carry the unit
intrinsic areas of their respective restart arrays. -/
theorem lintegral_area_firstRetainedRawSplit_joinedPath
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p b : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    (hb : 0 < b) (e : ℕ → JumpCutIndex) (n D : ℕ) (speed : ℝ≥0)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit 1 b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    let J (z : SelectedSwitchRows) := if SwitchTaggedLive α one_pos z.1 then
      f (rawSwitchJoinedPath θ speed D one_pos b z) else 0
    (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q *
      J (H w, originalSwitchTrees α one_pos D₀ (e n) (d w)
        (fun j u => drivingArray hξ w (u ++ [j]))) ∂μ) =
    ∫⁻ z, (earlyRowsArea α q one_pos z.1 z.2.2.2 +
      switchBirthWeight α q one_pos z.1 * arrayBirthLimit α q z.2.2.1 +
      N20.birthWeight q (switchMass 1 z.1) * arrayBirthLimit α q z.2.1) * J z
      ∂(((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) := by
  intro α d H E M J
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let C (w : Ω) := originalSwitchTrees α one_pos D₀ (e n) (d w) (unitDaughters (drivingArray hξ w))
  let V := ((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))
  let B (z : SelectedSwitchRows) := earlyRowsArea α q one_pos z.1 z.2.2.2 +
    switchBirthWeight α q one_pos z.1 * arrayBirthLimit α q z.2.2.1
  let F (z : SelectedSwitchRows) := (B z +
    N20.birthWeight q (switchMass 1 z.1) * unitDaughterArea α q z.2.1) * J z
  have hroot : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit 1 hb))
  have hJ : Measurable J := (hf.comp (measurable_rawSwitchJoinedPath _ _ _ one_pos b)).ite
    (measurable_fst (measurableSet_switchTaggedLive _ one_pos)) measurable_const
  have hB : Measurable B := ((measurable_earlyRowsArea α q one_pos).comp
    (measurable_fst.prodMk measurable_snd.snd.snd)).add
    (((measurable_switchBirthWeight α q one_pos).comp measurable_fst).mul
      ((measurable_arrayBirthLimit α q).comp measurable_snd.snd.fst))
  have hF : Measurable F := (hB.add (((N20.measurable_birthWeight q).comp
    ((measurable_switchMass 1).comp measurable_fst)).mul
    ((measurable_unitDaughterArea α q).comp measurable_snd.fst))).mul hJ
  have hgate (R₀ : ℝ≥0 × DLoc) (R : KilledDriver) {A A' : SwitchSlot → DrivingArray}
      (h : ∀ k, switchActive (switchAge α 1 R₀) (switchPrefix α one_pos R₀).1
        (motherPath α (switchMass 1 R₀) R) k → A k = A' k) :
      F (R₀, switchTrees R A) = F (R₀, switchTrees R A') := by
    by_cases hlt : SwitchTaggedLive α one_pos R₀
    · have hJ' : J (R₀, switchTrees R A) = J (R₀, switchTrees R A') := by
        simp only [J, hlt, ite_true]
        rw [rawSwitchJoinedPath_switchTrees_congr θ speed D one_pos b R₀ R hlt h]
      have htag := h .tagged hlt
      have hearly : earlyRowsArea α q one_pos R₀ (fun j => A (.early j)) =
          earlyRowsArea α q one_pos R₀ (fun j => A' (.early j)) := by
        unfold earlyRowsArea
        apply tsum_congr
        intro j
        split_ifs with hj
        · exact congrArg (fun z => N20.birthWeight q _ * arrayBirthLimit α q z) (h (.early j) hj)
        · rfl
      have hlate : unitDaughterArea α q (assembleDrivers R (fun j => A (.late j))) =
          unitDaughterArea α q (assembleDrivers R (fun j => A' (.late j))) := by
        have hrows (B : SwitchSlot → DrivingArray) :
            unitDaughters (assembleDrivers R (fun j => B (.late j))) = fun j => B (.late j) := by
          funext j u
          exact assembleDrivers_append R (fun j => B (.late j)) u j
        simp only [unitDaughterArea, assembleDrivers_nil, hrows, daughterRowsArea]
        apply tsum_congr
        intro j
        by_cases hj : negJumpTime (motherPath α 1 R) j ≠ ⊤
        · have hs : 0 < switchMass 1 R₀ := mul_pos one_pos (Real.exp_pos _)
          have he := h (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hs R j).mpr hj)
          simpa only using congrArg (fun Z => N20.daughterBirthWeight α q 1 R j *
            arrayBirthLimit α q Z) he
        · simp only [daughterBirthWeight_eq_zero_of_negJumpTime_eq_top R (not_ne_iff.mp hj), zero_mul]
      have heq : B (R₀, switchTrees R A) = B (R₀, switchTrees R A') := by
        simp only [B, switchTrees, htag, hearly]
      change (B (R₀, switchTrees R A) + N20.birthWeight q (switchMass 1 R₀) *
        unitDaughterArea α q (assembleDrivers R (fun j => A (.late j)))) * J (R₀, switchTrees R A) = _
      rw [heq, hlate, hJ']
      rfl
    · simp [F, J, hlt]
  have hleft : (fun w => genLimit α 1 (ξ w) (ζ w) q * J (H w, C w)) =ᵐ[μ.restrict E]
      fun w => F (H w, C w) := by
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae (ae_genLimit_eq_daughterRowsArea hξ hm had α),
      ae_restrict_of_ae (ae_cell_jumpPowerSum_ne_top hξ hroot had.1 α 1)] with w he hg hp
    have hp' : jumpPowerSum (motherPath α 1 (d w)) q ⊤ ≠ ⊤ := hp []
    have hl := he.1.2
    have htag : ∃ j, negJumpTime (motherPath α 1 (d w)) j = (switchAge α 1 (H w) : ℝ≥0∞) := by
      obtain ⟨j, hj⟩ := switchTaggedLive_of_firstRetainedRawSplit
        (α := α) one_pos hb hroot.1 (e n) (d w) hl hp' he.2
      obtain ⟨a, ha⟩ := exists_equiv_switchPrefix one_pos hroot.1 (e n) (d w) hl hp'
      exact ⟨a ⟨j, hj.trans_ne ENNReal.coe_ne_top⟩, (ha ⟨j, hj.trans_ne ENNReal.coe_ne_top⟩).1.trans hj⟩
    rw [hg]
    exact congrArg (· * J (H w, C w)) (daughterRowsArea_eq_originalSwitchTrees one_pos hroot.1 D₀
      (e n) (d w) (unitDaughters (drivingArray hξ w)) hl hp' htag)
  change (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q * J (H w, C w) ∂μ.restrict E) = ∫⁻ z, _ ∂V
  refine (lintegral_congr_ae hleft).trans ?_
  have hprod : (∫⁻ w, F (H w, C w) ∂μ.restrict E) = ∫⁻ z, F z ∂V :=
    lintegral_firstRetainedRawSplit_switchTrees hξ D₀ one_pos hroot had.1 hb e n hF
      (fun H R _ _ h => hgate H R h)
  rw [hprod]
  apply lintegral_congr_ae
  have hmother : ∀ᵐ z ∂V, unitDaughterArea α q z.2.1 = arrayBirthLimit α q z.2.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
      (ae_unitDaughterArea_eq_limit hξ hm had α)
  filter_upwards [hmother] with z hz
  simp only [F, B, hz]

/-- The area-weighted unit restart array law is the projection of
the frozen area-tilted cell law. -/
theorem map_areaTilted_drivingArray_eq_density
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α q : ℝ} {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) q (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ q Ar P) :
    P.map (drivingArray hξ ∘ Prod.fst) =
      (μ.map (drivingArray hξ)).withDensity (arrayBirthLimit α q) := by
  let A := drivingArray hξ
  have hA := measurable_drivingArray hξ
  have hd := measurable_arrayBirthLimit α q
  have hmap := map_fst_areaTilted_eq_withDensity_genLimit (Ω := Ω) (α := α) hAr hP
  have he := withDensity_congr_ae (ae_arrayBirthLimit_eq_genLimit hξ α q).symm
  have hpres : MeasurePreserving A μ (μ.map A) := ⟨hA, rfl⟩
  calc
    _ = (P.map Prod.fst).map A := (Measure.map_map hA measurable_fst).symm
    _ = (μ.withDensity (arrayBirthLimit α q ∘ A)).map A :=
      congrArg (Measure.map A) (hmap.trans he)
    _ = _ := by
      simpa only [Function.id_comp, Measure.map_id] using
        (map_weighted_comp hpres aemeasurable_id hd.aemeasurable)

private theorem lintegral_earlyRowsArea_eq_birthWeights
    {x : ℝ} (hx : 0 < x) (α q : ℝ) (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (hM : ∫⁻ y, arrayBirthLimit α q y ∂M = 1) (H : ℝ≥0 × DLoc) :
    (∫⁻ D, earlyRowsArea α q hx H D ∂Measure.infinitePi (fun _ : ℕ => M)) =
      ∑' j, earlyBirthWeight α q hx H j := by
  let B := arrayBirthLimit α q
  simp_rw [earlyRowsArea_eq_tsum]
  have hB : Measurable B := measurable_arrayBirthLimit α q
  let W (j : ℕ) (D : ℕ → DrivingArray) := earlyBirthWeight α q hx H j * B (D j)
  have hW (j : ℕ) : Measurable (W j) := (hB.comp (measurable_pi_apply j)).const_mul _
  change (∫⁻ D, ∑' j, W j D ∂Measure.infinitePi (fun _ : ℕ => M)) = _
  rw [lintegral_tsum (fun j => (hW j).aemeasurable)]
  apply tsum_congr
  intro j
  change (∫⁻ D, earlyBirthWeight α q hx H j * B (D j) ∂Measure.infinitePi (fun _ : ℕ => M)) = _
  have hBj : Measurable (fun D : ℕ → DrivingArray => B (D j)) := hB.comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ hBj]
  have hmean : (∫⁻ D, B (D j) ∂Measure.infinitePi (fun _ : ℕ => M)) = 1 := by
    exact (lintegral_map hB (measurable_pi_apply j)).symm.trans (by
      rw [Measure.infinitePi_map_eval]; exact hM)
  rw [hmean, mul_one]

set_option maxHeartbeats 600000 in
/-- Integrating the early rows on the ordinary switch product leaves
their birth-power sum and the two singly area-tilted restart terms. -/
theorem lintegral_switchArea_threeTerm
    {x : ℝ} (hx : 0 < x) (α q : ℝ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (hM : ∫⁻ y, arrayBirthLimit α q y ∂M = 1)
    (H : ℝ≥0 × DLoc) {F : DrivingArray × DrivingArray → ℝ≥0∞} (hF : Measurable F) :
    let M' := M.withDensity (arrayBirthLimit α q)
    (∫⁻ z : DrivingArray × DrivingArray × (ℕ → DrivingArray),
      (earlyRowsArea α q hx H z.2.2 + switchBirthWeight α q hx H * arrayBirthLimit α q z.2.1 +
        N20.birthWeight q (switchMass x H) * arrayBirthLimit α q z.1) * F (z.1, z.2.1)
        ∂(M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) =
      (∑' j, earlyBirthWeight α q hx H j) * (∫⁻ z, F z ∂M.prod M) +
        N20.birthWeight q (switchMass x H) * (∫⁻ z, F z ∂M'.prod M) +
        switchBirthWeight α q hx H * (∫⁻ z, F z ∂M.prod M') := by
  intro M'
  let a := ∑' j, earlyBirthWeight α q hx H j
  let b := N20.birthWeight q (switchMass x H)
  let c := switchBirthWeight α q hx H
  let d := arrayBirthLimit α q
  let ρ := Measure.infinitePi (fun _ : ℕ => M)
  let e : ((DrivingArray × DrivingArray) × (ℕ → DrivingArray)) ≃ᵐ
      (DrivingArray × DrivingArray × (ℕ → DrivingArray)) := MeasurableEquiv.prodAssoc
  have he : ((M.prod M).prod ρ).map e = M.prod (M.prod ρ) := Measure.prodAssoc_prod
  let G (z : (DrivingArray × DrivingArray) × (ℕ → DrivingArray)) :=
    (earlyRowsArea α q hx H z.2 + c * d z.1.2 + b * d z.1.1) * F z.1
  have hE : Measurable (earlyRowsArea α q hx H) := by
    let pair (y : ℕ → DrivingArray) := (H, y)
    have hm : Measurable pair := measurable_const.prodMk measurable_id
    change Measurable ((fun z : (ℝ≥0 × DLoc) × (ℕ → DrivingArray) => earlyRowsArea α q hx z.1 z.2) ∘ pair)
    exact (measurable_earlyRowsArea α q hx).comp hm
  have hd : Measurable d := measurable_arrayBirthLimit α q
  have hG : Measurable G :=
    (((hE.comp measurable_snd).add ((hd.comp measurable_fst.snd).const_mul c)).add
      ((hd.comp measurable_fst.fst).const_mul b)).mul (hF.comp measurable_fst)
  let G' (z : DrivingArray × DrivingArray × (ℕ → DrivingArray)) :=
    (earlyRowsArea α q hx H z.2.2 + c * d z.2.1 + b * d z.1) * F (z.1, z.2.1)
  have hG' : Measurable G' := by
    change Measurable (G ∘ e.symm)
    exact hG.comp e.symm.measurable
  change (∫⁻ z, G' z ∂M.prod (M.prod ρ)) = _
  rw [← he, lintegral_map hG' e.measurable]
  change (∫⁻ z, G z ∂(M.prod M).prod ρ) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have ht (z : DrivingArray × DrivingArray) :
      (∫⁻ y, G (z, y) ∂ρ) = (a + b * d z.1 + c * d z.2) * F z := by
    let E := earlyRowsArea α q hx H
    let B (y : ℕ → DrivingArray) := E y + c * d z.2
    let C (y : ℕ → DrivingArray) := B y + b * d z.1
    have hB : Measurable B := hE.add measurable_const
    have hC : Measurable C := hB.add measurable_const
    have hBint : (∫⁻ y, B y ∂ρ) = a + c * d z.2 := by
      calc
        _ = (∫⁻ y, E y ∂ρ) + ∫⁻ _ : ℕ → DrivingArray, c * d z.2 ∂ρ :=
          lintegral_add_right E measurable_const
        _ = _ := by
          change (∫⁻ y, earlyRowsArea α q hx H y ∂ρ) + _ = _
          rw [lintegral_earlyRowsArea_eq_birthWeights hx α q M hM, lintegral_const, measure_univ,
            mul_one]
    have hCint : (∫⁻ y, C y ∂ρ) = a + b * d z.1 + c * d z.2 := by
      calc
        _ = (∫⁻ y, B y ∂ρ) + ∫⁻ _ : ℕ → DrivingArray, b * d z.1 ∂ρ :=
          lintegral_add_right B measurable_const
        _ = _ := by
          rw [hBint, lintegral_const, measure_univ, mul_one]
          ac_rfl
    change (∫⁻ y, C y * F z ∂ρ) = _
    rw [lintegral_mul_const _ hC, hCint]
  simp_rw [ht]
  exact lintegral_area_weighted_sibling_product M M hd hd hF a b c

set_option maxHeartbeats 600000 in
/-- The area-weighted joined path on a selected raw split is exactly
the ordinary sibling test with the early coefficient, plus the two
tests with a single area-weighted restart. -/
theorem lintegral_area_firstRetainedRawSplit_threeTerm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q p b : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    (hb : 0 < b) (e : ℕ → JumpCutIndex) (n D : ℕ) (speed : ℝ≥0)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit 1 b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    let M' := M.withDensity (arrayBirthLimit α q)
    let J (z : SelectedSwitchRows) := if SwitchTaggedLive α one_pos z.1 then
      f (rawSwitchJoinedPath θ speed D one_pos b z) else 0
    let T (H : ℝ≥0 × DLoc) (z : DrivingArray × DrivingArray) := if SwitchTaggedLive α one_pos H then
      f (joinedRestartPath θ D (rawSplitParent α speed one_pos H,
        movingUnitTreePath α speed D (z.1, b / switchMass 1 H),
        movingUnitTreePath α speed D (z.2, b / switchBirthSize α one_pos H))) else 0
    (∫⁻ w in E, genLimit α 1 (ξ w) (ζ w) q *
      J (H w, originalSwitchTrees α one_pos D₀ (e n) (d w)
        (fun j u => drivingArray hξ w (u ++ [j]))) ∂μ) =
      ∫⁻ h, (∑' j, earlyBirthWeight α q one_pos h j) * (∫⁻ z, T h z ∂M.prod M) +
        N20.birthWeight q (switchMass 1 h) * (∫⁻ z, T h z ∂M'.prod M) +
        switchBirthWeight α q one_pos h * (∫⁻ z, T h z ∂M.prod M') ∂(μ.restrict E).map H := by
  intro α d H E M M' J T
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  have hM : (∫⁻ A, arrayBirthLimit α q A ∂M) = 1 := by
    refine (lintegral_map (measurable_arrayBirthLimit α q) (measurable_drivingArray hξ)).trans ?_
    exact (lintegral_congr_ae (ae_arrayBirthLimit_eq_genLimit hξ α q)).trans
      (lintegral_unit_genLimit_eq_one hξ hm had α)
  have hJ : Measurable J := (hf.comp (measurable_rawSwitchJoinedPath θ speed D one_pos b)).ite
    (measurable_fst (measurableSet_switchTaggedLive α one_pos)) measurable_const
  let W (z : SelectedSwitchRows) := earlyRowsArea α q one_pos z.1 z.2.2.2 +
    switchBirthWeight α q one_pos z.1 * arrayBirthLimit α q z.2.2.1 +
    N20.birthWeight q (switchMass 1 z.1) * arrayBirthLimit α q z.2.1
  have hW : Measurable W :=
    (((measurable_earlyRowsArea α q one_pos).comp (measurable_fst.prodMk measurable_snd.snd.snd)).add
      (((measurable_switchBirthWeight α q one_pos).comp measurable_fst).mul
        ((measurable_arrayBirthLimit α q).comp measurable_snd.snd.fst))).add
      (((N20.measurable_birthWeight q).comp ((measurable_switchMass 1).comp measurable_fst)).mul
        ((measurable_arrayBirthLimit α q).comp measurable_snd.fst))
  have hsplit := lintegral_area_firstRetainedRawSplit_joinedPath (θ := θ) hξ D₀ hm had hb e n D speed f hf
  refine hsplit.trans ?_
  change (∫⁻ z, W z * J z ∂(((μ.restrict E).map H).prod
    (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))))) = _
  have hWJ : Measurable (fun z => W z * J z) := hW.mul hJ
  refine (lintegral_prod (fun z => W z * J z) hWJ.aemeasurable).trans ?_
  apply lintegral_congr
  intro h
  let fn (z : DrivingArray × DrivingArray) : SelectedSwitchRows := (h, z.1, z.2, fun _ => D₀)
  have hfn : Measurable fn := measurable_const.prodMk
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have ht : Measurable (T h) := by
    change Measurable (J ∘ fn)
    exact hJ.comp hfn
  exact lintegral_switchArea_threeTerm one_pos α q M hM h ht

end GrowthFragmentationMartingales.T68P
