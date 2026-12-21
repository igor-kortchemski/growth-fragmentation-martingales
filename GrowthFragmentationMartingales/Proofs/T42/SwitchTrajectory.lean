/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.NormalizedLabelLaw
public import GrowthFragmentationMartingales.Proofs.T42.TrajectorySideProduct
public import GrowthFragmentationMartingales.Proofs.T42.Concatenate

public section

open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal ProbabilityTheory
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- State and stopped history of one tagged generation. -/
abbrev SwitchStep := PositiveMass × SwitchHistory

/-- Next state read from the daughter birth. The default mass extends the map
to histories at which the birth weight vanishes. -/
@[expose] noncomputable def nextSwitchMass (α : ℝ) (p : SwitchStep) : PositiveMass :=
  ⟨if 0 < switchBirthSize α p.1.2 p.2 then switchBirthSize α p.1.2 p.2 else 1, by
    split_ifs with h
    · exact h
    · exact zero_lt_one⟩

theorem measurable_nextSwitchMass (α : ℝ) : Measurable (nextSwitchMass α) :=
  ((measurable_switchBirthSize_joint α).ite
    (measurableSet_lt measurable_const (measurable_switchBirthSize_joint α))
    measurable_const).subtype_mk

/-- The normalized history kernel, retaining its input mass as a coordinate. -/
noncomputable def switchStepKernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (α q : ℝ) :
    Kernel PositiveMass SwitchStep :=
  Kernel.id ×ₖ switchHistoryKernel hξ e α q

theorem isMarkovKernel_switchStepKernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsMarkovKernel (switchStepKernel hξ e α q) := by
  let := isMarkovKernel_switchHistoryKernel (α := α) hξ e he hq hneg
  unfold switchStepKernel
  infer_instance

/-- The transition after revealing a prefix starts from the daughter mass
of its last history. -/
noncomputable def switchHistoryTransition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (α q : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → SwitchStep) SwitchStep :=
  (switchStepKernel hξ e α q).comap (fun r : Finset.Iic n → SwitchStep =>
      nextSwitchMass α (r ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    ((measurable_nextSwitchMass α).comp (measurable_pi_apply _))

theorem isMarkovKernel_switchHistoryTransition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (n : ℕ) :
    IsMarkovKernel (switchHistoryTransition hξ e α q n) := by
  let := isMarkovKernel_switchStepKernel (α := α) hξ e he hq hneg
  unfold switchHistoryTransition
  infer_instance

/-- Iterate the normalized history kernel with the successive daughter
masses. This constructs the law of the measured histories. -/
noncomputable def switchHistoryTrajectory {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    Measure (ℕ → SwitchStep) :=
  letI (n : ℕ) := isMarkovKernel_switchHistoryTransition (α := α) hξ e he hq hneg n
  Kernel.trajMeasure (switchStepKernel hξ e α q x) (switchHistoryTransition hξ e α q)

theorem isProbabilityMeasure_switchHistoryTrajectory {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsProbabilityMeasure (switchHistoryTrajectory hξ e he α x hq hneg) := by
  let := isMarkovKernel_switchStepKernel (α := α) hξ e he hq hneg
  let (n : ℕ) := isMarkovKernel_switchHistoryTransition (α := α) hξ e he hq hneg n
  unfold switchHistoryTrajectory
  infer_instance

/-- Conditional integral of the next measured history, given the histories
through the current generation. -/
theorem lintegral_switchHistoryTrajectory_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (n : ℕ) {F : (Finset.Iic n → SwitchStep) × SwitchStep → ℝ≥0∞} (hF : Measurable F) :
    let M := switchHistoryTrajectory hξ e he α x hq hneg
    (∫⁻ r, F (frestrictLe n r, r (n + 1)) ∂M) =
      ∫⁻ r, ∫⁻ s, F (frestrictLe n r, s) ∂switchStepKernel hξ e α q (nextSwitchMass α (r n)) ∂M := by
  let := isMarkovKernel_switchStepKernel (α := α) hξ e he hq hneg
  let (n : ℕ) := isMarkovKernel_switchHistoryTransition (α := α) hξ e he hq hneg n
  let M := switchHistoryTrajectory hξ e he α x hq hneg
  change (∫⁻ r, F (frestrictLe n r, r (n + 1)) ∂M) = _
  rw [← lintegral_map hF ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  unfold M switchHistoryTrajectory
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' (measurable_frestrictLe n)]
  exact lintegral_congr fun r => by
    rw [switchHistoryTransition, Kernel.comap_apply]
    rfl

/-- Physical age and stopped path in a recorded generation. -/
@[expose] noncomputable def trajectoryPrefix (α : ℝ) (h : ℕ → SwitchStep) (n : ℕ) :
    ℝ≥0 × DLoc :=
  (switchAge α (h n).1.1 (h n).2, switchPrefix α (h n).1.2 (h n).2)

private theorem measurable_trajectoryPrefix (α : ℝ) (n : ℕ) :
    Measurable (fun h => trajectoryPrefix α h n) := by
  let F (p : SwitchStep) := (switchAge α p.1.1 p.2, switchPrefix α p.1.2 p.2)
  have hF : Measurable F := (measurable_switchAge_joint α).prodMk (measurable_switchPrefix_joint α)
  let get (h : ℕ → SwitchStep) := h n
  have hg : Measurable get := measurable_pi_apply n
  change Measurable (F ∘ get)
  exact hF.comp hg

/-- The P7 side rows are indexed by generation and the prefix row index. -/
@[expose] noncomputable def trajectoryLabelRow (α : ℝ) (h : ℕ → SwitchStep) (l : ℕ × ℕ) : ℕ × ℕ :=
  let p := trajectoryPrefix α h l.1
  (l.1, prefixSideRow p.1 p.2.1 l.2)

private theorem measurable_trajectoryLabelRow (α : ℝ) (l : ℕ × ℕ) :
    Measurable (fun h => trajectoryLabelRow α h l) := by
  let F (p : ℝ≥0 × DLoc) := (l.1, prefixSideRow p.1 p.2.1 l.2)
  have hF : Measurable F := measurable_const.prodMk (measurable_prefixSideRow_pair l.2)
  change Measurable (F ∘ fun h => trajectoryPrefix α h l.1)
  exact hF.comp (measurable_trajectoryPrefix α l.1)

/-- Zero is reserved for an absent label in the prefix index, independently
of the mother's side-row index. -/
@[expose] noncomputable def trajectoryLabelPresent (α : ℝ) (h : ℕ → SwitchStep) (l : ℕ × ℕ) : Prop :=
  let p := trajectoryPrefix α h l.1
  prefixSideIndex p.1 p.2.1 l.2 ≠ 0

private theorem measurableSet_trajectoryLabelPresent (α : ℝ) (l : ℕ × ℕ) :
    MeasurableSet {h | trajectoryLabelPresent α h l} := by
  let F (p : ℝ≥0 × DLoc) := prefixSideIndex p.1 p.2.1 l.2
  have hF : Measurable F := measurable_prefixSideIndex_pair l.2
  have hm : Measurable (F ∘ fun h => trajectoryPrefix α h l.1) :=
    hF.comp (measurable_trajectoryPrefix α l.1)
  exact (measurableSet_eq_fun hm measurable_const).compl

private theorem injOn_trajectoryLabelRow (α : ℝ) (h : ℕ → SwitchStep) :
    InjOn (trajectoryLabelRow α h) {l | trajectoryLabelPresent α h l} := by
  rintro ⟨n, j⟩ hj ⟨m, k⟩ hk he
  have hn : n = m := congrArg Prod.fst he
  subst m
  exact Prod.ext rfl (injOn_prefixSideRow _ _ hj hk (congrArg Prod.snd he))

/-- The starting mass of a labeled side population in a measured history. -/
@[expose] noncomputable def trajectoryLabelSize (α : ℝ) (h : ℕ → SwitchStep) (l : ℕ × ℕ) : ℝ :=
  let p := trajectoryPrefix α h l.1
  prefixLabelJumpSize p.1 p.2.1 l.2

private theorem measurable_trajectoryLabelSize (α : ℝ) (l : ℕ × ℕ) :
    Measurable (fun h => trajectoryLabelSize α h l) := by
  let F (p : ℝ≥0 × DLoc) := prefixLabelJumpSize p.1 p.2.1 l.2
  have hF : Measurable F := measurable_prefixLabelJumpSize_pair l.2
  change Measurable (F ∘ fun h => trajectoryPrefix α h l.1)
  exact hF.comp (measurable_trajectoryPrefix α l.1)

/-- Side population under the history law enriched with independent rows. -/
@[expose] noncomputable def trajectorySidePopulation (α : ℝ) (h : ℕ → SwitchStep)
    (D : (ℕ × ℕ) → DrivingArray) (l : ℕ × ℕ) : ℝ≥0 → Measure ℝ :=
  open Classical in
  if trajectoryLabelPresent α h l then
    arrayPop α (trajectoryLabelSize α h l) (D (trajectoryLabelRow α h l)) else 0

/-- Conditional finite-product identity along the entire history sequence.
Here the side populations use independent ordinary driving arrays, and the
test of the histories can see all generations. -/
theorem lintegral_trajectorySidePopulationProduct (α : ℝ)
    (P : Measure (ℕ → SwitchStep)) (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (S : Finset (ℕ × ℕ)) {G : (ℕ → SwitchStep) → ℝ≥0∞} (hG : Measurable G)
    {B : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ l, Measurable (B l)) :
    (∫⁻ p, G p.1 * ∏ l ∈ S, B l (trajectorySidePopulation α p.1 p.2 l)
      ∂(P.prod (Measure.infinitePi fun _ : ℕ × ℕ => M))) =
      ∫⁻ h, G h * ∏ l ∈ S, (open Classical in
        if trajectoryLabelPresent α h l then arrayPopMean α M (B l) (trajectoryLabelSize α h l)
        else B l 0) ∂P := by
  classical
  let F (l : ℕ × ℕ) (p : (ℕ → SwitchStep) × DrivingArray) :=
    B l (arrayPop α (trajectoryLabelSize α p.1 l) p.2)
  have hF (l : ℕ × ℕ) : Measurable (F l) :=
    ((hB l).comp (measurable_arrayPop α)).comp
      (((measurable_trajectoryLabelSize α l).comp measurable_fst).prodMk measurable_snd)
  have h := lintegral_history_selectedRowProduct P M S (measurable_trajectoryLabelRow α)
    (measurableSet_trajectoryLabelPresent α) (injOn_trajectoryLabelRow α) hF (fun l => B l 0) hG
  refine (lintegral_congr ?_).trans h
  intro p
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : trajectoryLabelPresent α p.1 l <;> simp [trajectorySidePopulation, F, hl]

/-- The measured physical path is obtained by concatenating the entire
history sequence. -/
theorem exists_measurable_trajectoryTaggedPath (α : ℝ) :
    ∃ E : Path × ℝ≥0 → ℝ, Measurable E ∧
      (∀ (f : DLoc) (t : ℝ≥0), E (f.1, t) = f.1 t) ∧
      Measurable (fun h : ℕ → SwitchStep =>
        concatPath E (fun n => switchBirthSegment α (h n).1.2 (h n).2)) := by
  obtain ⟨E, hE, hEe⟩ := exists_measurable_cadlag_eval
  exact ⟨E, hE, hEe, (measurable_concatPath hE).comp (measurable_pi_iff.mpr fun n =>
    (measurable_switchBirthSegment_joint α).comp (measurable_pi_apply n))⟩

/-- A zero starting size gives the cemetery population at every time. -/
theorem arrayPop_zero (α : ℝ) (D : DrivingArray) : arrayPop α 0 D = 0 := by
  let ξ := fun u => (D u).1.1
  let ζ := fun u => (D u).2
  have hc (u : Ulam) : cell α 0 ξ ζ u = 0 := by
    induction u with
    | nil =>
      funext t
      simp [cell, cellProcess]
    | cons j u ih =>
      have hz : negJumpSize (0 : Path) j = 0 := by
        classical
        unfold negJumpSize
        split_ifs with h
        · obtain ⟨t, ht⟩ := h
          have ht' := ht.1
          simp [negJump] at ht'
        · rfl
      funext t
      simp [cell, cellProcess, ih, hz]
  funext t
  change (enrichedPop α 0 ξ ζ t).map Prod.fst = 0
  have hpop : enrichedPop α 0 ξ ζ t = 0 := by
    unfold enrichedPop
    apply Measure.sum_eq_zero.mpr
    intro u
    have hu : cellAt α 0 ξ ζ u t = 0 := by simp [cellAt, hc u]
    simp [hu]
  rw [hpop, Measure.map_zero]

theorem arrayPopMean_zero (α : ℝ) (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (B : (ℝ≥0 → Measure ℝ) → ℝ≥0∞) : arrayPopMean α M B 0 = B 0 := by
  simp [arrayPopMean, arrayPop_zero]

private theorem trajectoryLabelSize_of_absent {α : ℝ} {h : ℕ → SwitchStep} {l : ℕ × ℕ}
    (hl : ¬ trajectoryLabelPresent α h l) : trajectoryLabelSize α h l = 0 := by
  unfold trajectoryLabelPresent at hl
  have he := not_ne_iff.mp hl
  unfold trajectoryLabelSize prefixLabelJumpSize
  dsimp only
  rw [he]

/-- For the measured history sequence with independent side rows, the finite
P7 product holds against every measurable test of its concatenated path. -/
theorem lintegral_trajectoryTaggedProduct (α : ℝ)
    (P : Measure (ℕ → SwitchStep)) (M : Measure DrivingArray) [IsProbabilityMeasure M]
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E)
    (S : Finset (ℕ × ℕ)) {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G)
    {B : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ l, Measurable (B l)) :
    let tag (h : ℕ → SwitchStep) :=
      concatPath E (fun n => switchBirthSegment α (h n).1.2 (h n).2)
    (∫⁻ p, G (tag p.1) * ∏ l ∈ S, B l (trajectorySidePopulation α p.1 p.2 l)
      ∂(P.prod (Measure.infinitePi fun _ : ℕ × ℕ => M))) =
      ∫⁻ h, G (tag h) * ∏ l ∈ S, arrayPopMean α M (B l) (trajectoryLabelSize α h l) ∂P := by
  classical
  let tag (h : ℕ → SwitchStep) :=
    concatPath E (fun n => switchBirthSegment α (h n).1.2 (h n).2)
  have ht : Measurable tag :=
    (measurable_concatPath hE).comp (measurable_pi_iff.mpr fun n =>
      (measurable_switchBirthSegment_joint α).comp (measurable_pi_apply n))
  refine (lintegral_trajectorySidePopulationProduct α P M S (hG.comp ht) hB).trans ?_
  apply lintegral_congr
  intro h
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : trajectoryLabelPresent α h l
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl, trajectoryLabelSize_of_absent hl, arrayPopMean_zero]

/-- The comparison trajectory satisfies the P7 product for all measurable
tests of its concatenated path, with ordinary growth-fragmentation laws at
the observed jump sizes. -/
theorem lintegral_switchHistoryTrajectory_taggedProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E)
    (S : Finset (ℕ × ℕ)) {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G)
    {B : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ l, Measurable (B l)) :
    let P := switchHistoryTrajectory (hξ.isDriver []) e he α x hq hneg
    let M := μ.map (drivingArray hξ)
    let tag (h : ℕ → SwitchStep) :=
      concatPath E (fun n => switchBirthSegment α (h n).1.2 (h n).2)
    (∫⁻ p, G (tag p.1) * ∏ l ∈ S, B l (trajectorySidePopulation α p.1 p.2 l)
      ∂(P.prod (Measure.infinitePi fun _ : ℕ × ℕ => M))) =
      ∫⁻ h, G (tag h) * ∏ l ∈ S, ∫⁻ w, B l (pop α (trajectoryLabelSize α h l) (ξ w) (ζ w)) ∂μ ∂P := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let P := switchHistoryTrajectory (hξ.isDriver []) e he α x hq hneg
  refine (lintegral_trajectoryTaggedProduct α P M hE S hG hB).trans ?_
  apply lintegral_congr
  intro h
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  exact arrayPopMean_drivingArray_eq hξ α (trajectoryLabelSize α h l) (hB l)

end GrowthFragmentationMartingales.N21
