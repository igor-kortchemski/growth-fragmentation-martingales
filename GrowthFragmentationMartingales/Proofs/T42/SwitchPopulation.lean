/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchTreeLaw
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Population with the drivers packaged in their càdlàg carriers. -/
@[expose] noncomputable def arrayPop (α z : ℝ) (D : DrivingArray) : ℝ≥0 → Measure ℝ :=
  pop α z (fun u => (D u).1.1) (fun u => (D u).2)

theorem measurable_arrayPop (α : ℝ) :
    Measurable (fun p : ℝ × DrivingArray => arrayPop α p.1 p.2) := by
  apply Measurable.of_eval
  intro t
  exact (Measure.measurable_map _ measurable_fst).comp
    (measurable_enrichedPop_eval_param measurable_fst
      (fun u => ((measurable_pi_apply u).comp measurable_snd).fst)
      (fun u => ((measurable_pi_apply u).comp measurable_snd).snd) α measurable_const)

/-- At a living cut, unused daughter rows cannot affect the assembled future. -/
theorem arrayPop_assembleDrivers_congr {α z : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α z R) j ≠ ⊤ → D j = D' j) :
    arrayPop α z (assembleDrivers R D) = arrayPop α z (assembleDrivers R D') := by
  funext t
  unfold arrayPop pop
  congr 1
  rw [enrichedPop_eq_assemblePopulation, enrichedPop_eq_assemblePopulation]
  simp only [assembleDrivers_nil, assembleDrivers_append]
  unfold assemblePopulation
  congr 1
  apply Measure.sum_congr
  intro j
  change daughterContribution α (negJumpTime (motherPath α z R) j)
    (negJumpSize (motherPath α z R) j) (D j) t =
    daughterContribution α (negJumpTime (motherPath α z R) j)
      (negJumpSize (motherPath α z R) j) (D' j) t
  by_cases hj : negJumpTime (motherPath α z R) j = ⊤
  · simp [daughterContribution, hj, ENNReal.coe_ne_top]
  · rw [h j hj]

/-- Initial-size population law on the evaluation σ-algebra. -/
@[expose] noncomputable def arrayPopMean (α : ℝ) (M : Measure DrivingArray)
    (F : (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ D, F (arrayPop α x D) ∂M

theorem measurable_arrayPopMean (α : ℝ) (M : Measure DrivingArray) [SFinite M]
    {F : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (arrayPopMean α M F) :=
  (hF.comp (measurable_arrayPop α)).lintegral_prod_right'

/-- The different prefix daughters have independent population tests when
their driver rows have the product law. -/
theorem lintegral_earlyPopulationProduct (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (α : ℝ) (J : Finset ℕ) (z : ℕ → ℝ) (H : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (hH : ∀ j, Measurable (H j)) (present : ℕ → Prop) :
    let F (j : ℕ) (D : DrivingArray) := open Classical in
      if present j then H j (arrayPop α (z j) D) else H j 0
    (∫⁻ D, ∏ j ∈ J, F j (D j) ∂(Measure.infinitePi fun _ : ℕ => M)) =
      ∏ j ∈ J, (open Classical in
        if present j then arrayPopMean α M (H j) (z j) else H j 0) := by
  classical
  let F (j : ℕ) (D : DrivingArray) :=
    if present j then H j (arrayPop α (z j) D) else H j 0
  have hF (j : ℕ) : Measurable (F j) := by
    by_cases hj : present j
    · simp only [F, hj, ite_true]
      exact (hH j).comp ((measurable_arrayPop α).comp (measurable_const.prodMk measurable_id))
    · simpa only [F, hj, ite_false] using (measurable_const (a := H j 0) :
        Measurable (fun _ : DrivingArray => H j 0))
  simp only
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun J _ (iIndepFun_infinitePi hF)
    (fun j => (hF j).comp (measurable_pi_apply j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [← lintegral_map (hF j) (measurable_pi_apply j), Measure.infinitePi_map_eval]
  by_cases hj : present j
  · simp [F, hj, arrayPopMean]
  · simp [F, hj, lintegral_const]

/-- Observation of the switch population, selected earlier populations and the
fresh tagged subtree. The test is supported on cuts with a tagged birth. -/
@[expose] noncomputable def switchPopulationTest {x : ℝ} (α : ℝ) (hx : 0 < x)
    (J : Finset ℕ) (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (p : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))) : ℝ≥0∞ :=
  let H := p.1
  let f := (switchPrefix α hx H).1
  let s := switchAge α x H
  open Classical in
  if ∃ k, negJumpTime f k = (s : ℝ≥0∞) then
    (T (H, p.2.2.1) * A (arrayPop α (switchMass x H) p.2.1)) *
      ∏ j ∈ J, if negJumpTime f j < (s : ℝ≥0∞) then
        B j (arrayPop α (negJumpSize f j) (p.2.2.2 j)) else B j 0
  else 0

theorem measurable_switchPopulationTest {x : ℝ} (α : ℝ) (hx : 0 < x) (J : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hA : Measurable A)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    Measurable (switchPopulationTest α hx J T A B) := by
  let P := (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))
  have hs : Measurable (fun p : P => (switchAge α x p.1 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_switchAge α x).comp measurable_fst)
  have ht (j : ℕ) : Measurable (fun p : P => negJumpTime (switchPrefix α hx p.1).1 j) :=
    (measurable_rankedNegJump_dloc j).1.comp ((measurable_switchPrefix α hx).comp measurable_fst)
  have hz (j : ℕ) : Measurable (fun p : P => negJumpSize (switchPrefix α hx p.1).1 j) :=
    (measurable_rankedNegJump_dloc j).2.comp ((measurable_switchPrefix α hx).comp measurable_fst)
  have htag : MeasurableSet {p : P | ∃ k, negJumpTime (switchPrefix α hx p.1).1 k =
      (switchAge α x p.1 : ℝ≥0∞)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (ht j) hs
  have hm : Measurable (fun p : P => A (arrayPop α (switchMass x p.1) p.2.1)) :=
    (hA.comp (measurable_arrayPop α)).comp
      (((measurable_switchMass x).comp measurable_fst).prodMk measurable_snd.fst)
  have hh (j : ℕ) : Measurable (fun p : P => B j (arrayPop α
      (negJumpSize (switchPrefix α hx p.1).1 j) (p.2.2.2 j))) :=
    ((hB j).comp (measurable_arrayPop α)).comp ((hz j).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd.snd))
  exact (((hT.comp (measurable_fst.prodMk measurable_snd.snd.fst)).mul hm).mul
    (J.measurable_prod fun j _ => (hh j).ite (measurableSet_lt (ht j) hs) measurable_const)).ite
      htag measurable_const

theorem switchPopulationTest_congr {x : ℝ} (α : ℝ) (hx : 0 < x) (J : Finset ℕ)
    (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (H : ℝ≥0 × DLoc) (R : KilledDriver) {D D' : SwitchSlot → DrivingArray}
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) :
    switchPopulationTest α hx J T A B (H, switchTrees R D) =
      switchPopulationTest α hx J T A B (H, switchTrees R D') := by
  classical
  by_cases hh : ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞)
  · have hm := arrayPop_assembleDrivers_congr R (fun j hj => h (.late j) hj)
    simp only [switchPopulationTest, switchTrees, hh, ite_true, h .tagged hh, hm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞)
    · rw [ite_eq_left hj, ite_eq_left hj, h (.early j) hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  · simp [switchPopulationTest, hh]

/-- Integrating the fresh side populations at fixed history factors their
tests into the laws at the observed sizes and the independent tagged test. -/
theorem lintegral_switchPopulationTest {x : ℝ} (α : ℝ) (hx : 0 < x)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (J : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hA : Measurable A)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) (H : ℝ≥0 × DLoc) :
    let f := (switchPrefix α hx H).1
    let s := switchAge α x H
    (∫⁻ D, switchPopulationTest α hx J T A B (H, D)
       ∂(M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) =
      (open Classical in
      if ∃ k, negJumpTime f k = (s : ℝ≥0∞) then
        ((∫⁻ D, T (H, D) ∂M) * arrayPopMean α M A (switchMass x H)) *
          ∏ j ∈ J, if negJumpTime f j < (s : ℝ≥0∞) then
            arrayPopMean α M (B j) (negJumpSize f j) else B j 0
      else 0) := by
  classical
  let f := (switchPrefix α hx H).1
  let s := switchAge α x H
  let C (D : DrivingArray) := T (H, D)
  let K (D : DrivingArray) := A (arrayPop α (switchMass x H) D)
  let P (D : ℕ → DrivingArray) :=
    ∏ j ∈ J, if negJumpTime f j < (s : ℝ≥0∞) then B j (arrayPop α (negJumpSize f j) (D j)) else B j 0
  have hC : Measurable C := hT.comp (measurable_const.prodMk measurable_id)
  have hK : Measurable K :=
    (hA.comp (measurable_arrayPop α)).comp (measurable_const.prodMk measurable_id)
  have hP : Measurable P := J.measurable_prod fun j _ => by
    by_cases hj : negJumpTime f j < (s : ℝ≥0∞)
    · simp only [hj, ite_true]
      exact ((hB j).comp (measurable_arrayPop α)).comp
        (measurable_const.prodMk (measurable_pi_apply j))
    · simp only [hj, ite_false]
      exact measurable_const
  dsimp only
  by_cases hp : ∃ k, negJumpTime f k = (s : ℝ≥0∞)
  · have hh := lintegral_earlyPopulationProduct M α J (negJumpSize f) B hB
      (fun j => negJumpTime f j < (s : ℝ≥0∞))
    have hp' : ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞) := hp
    simp only [switchPopulationTest, hp', ite_true]
    change (∫⁻ D, (C D.2.1 * K D.1) * P D.2.2 ∂(M.prod (M.prod _))) = _
    have hV : Measurable (fun D : DrivingArray × (ℕ → DrivingArray) => C D.1 * P D.2) :=
      (hC.comp measurable_fst).mul (hP.comp measurable_snd)
    simp_rw [show ∀ a b c : ℝ≥0∞, (a * b) * c = b * (a * c) from
      fun a b c => by rw [mul_comm a b, mul_assoc]]
    rw [lintegral_prod_mul hK.aemeasurable hV.aemeasurable,
      lintegral_prod_mul hC.aemeasurable hP.aemeasurable]
    change (∫⁻ D, K D ∂M) * ((∫⁻ D, C D ∂M) * ∫⁻ D, P D ∂(Measure.infinitePi fun _ : ℕ => M)) = _
    dsimp only at hh
    have hh' : (∫⁻ D, P D ∂(Measure.infinitePi fun _ : ℕ => M)) =
        ∏ j ∈ J, (if negJumpTime f j < (s : ℝ≥0∞) then
          arrayPopMean α M (B j) (negJumpSize f j) else B j 0) := by
      convert hh using 1
      · apply lintegral_congr
        intro D
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : negJumpTime f j < (s : ℝ≥0∞) <;> simp only [hj, ite_true, ite_false]
      · apply Finset.prod_congr rfl
        intro j _
        by_cases hj : negJumpTime f j < (s : ℝ≥0∞) <;> simp only [hj, ite_true, ite_false]
    rw [hh']
    congr 1
  · simp [switchPopulationTest, f, s, hp]

/-- Conditional finite-product identity at one enumerated switch. The early
families are indexed by their ranks in the stopped prefix. The arbitrary
tagged-subtree test can depend on that prefix. -/
theorem lintegral_liveSwitchPopulationProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) (J : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hA : Measurable A)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let U := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let R (w : Ω) := jumpRestart (e n) (d w)
    let s (w : Ω) := switchAge α x (H w)
    let before (w : Ω) := (switchPrefix α hx (H w)).1
    let after (w : Ω) := motherPath α (switchMass x (H w)) (R w)
    let time (w : Ω) := negJumpTime (motherPath α x (d w))
    let M := μ.map (drivingArray hξ)
    (∫⁻ p, switchPopulationTest α hx J T A B (H p.1, switchTrees (R p.1)
        (selectSwitchRows D₀ (s p.1) (before p.1) (after p.1) (time p.1) p.2))
      ∂((μ.restrict U).prod (Measure.infinitePi fun _ : ℕ => M))) =
    ∫⁻ H, (open Classical in
      if ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞) then
        ((∫⁻ D, T (H, D) ∂M) * arrayPopMean α M A (switchMass x H)) *
          ∏ j ∈ J,
            if negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞) then
              arrayPopMean α M (B j) (negJumpSize (switchPrefix α hx H).1 j) else B j 0
      else 0) ∂(μ.restrict U).map H := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  have hm := measurable_switchPopulationTest α hx J hT hA hB
  have he := lintegral_liveSwitchTrees hξ D₀ hx hq hneg e n hm
    (fun H R _ _ h => switchPopulationTest_congr α hx J T A B H R h)
  refine he.trans ?_
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr (lintegral_switchPopulationTest α hx M J hT hA hB)

theorem arrayPopMean_drivingArray_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α z : ℝ)
    {F : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hF : Measurable F) :
    arrayPopMean α (μ.map (drivingArray hξ)) F z =
      ∫⁻ w, F (pop α z (ξ w) (ζ w)) ∂μ := by
  have h : Measurable (fun D => F (arrayPop α z D)) :=
    (hF.comp (measurable_arrayPop α)).comp (measurable_const.prodMk measurable_id)
  unfold arrayPopMean
  rw [lintegral_map h (measurable_drivingArray hξ)]
  rfl

end GrowthFragmentationMartingales.N21
