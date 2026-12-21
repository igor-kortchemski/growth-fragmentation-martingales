/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Shift
public import Mathlib.Probability.Process.Predictable
import BGW.StableTrees.ExcursionMeasureIntensity

/-!
# Predictable compensation for driver jumps

Use the predictable rectangles of the raw canonical filtration. On each rectangle,
the event at the left endpoint is independent of the centered future, so the
unweighted jump intensity identifies the expected marked count.
-/


public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open BGW.StableTrees (measurable_leftLim_of_cadlag measurable_sum_dirac_at_jumps
  lebNN_singleton_zero sigmaFinite_lebNN)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N4

section

private noncomputable abbrev markedSigma : MeasurableSpace ((ℝ≥0 × DLoc) × ℝ) :=
  DLoc.rawFiltration.predictable.prod inferInstance

/-- The predictable time–path σ-algebra paired with the Borel σ-algebra on marks. -/
noncomputable local instance : MeasurableSpace ((ℝ≥0 × DLoc) × ℝ) :=
  DLoc.rawFiltration.predictable.prod inferInstance

private def predictableAtZero : Set (Set (ℝ≥0 × DLoc)) :=
    {S | ∃ A, MeasurableSet[DLoc.rawFiltration 0] A ∧ S = {0} ×ˢ A}

private def predictableTails : Set (Set (ℝ≥0 × DLoc)) :=
    {S | ∃ a A, MeasurableSet[DLoc.rawFiltration a] A ∧ S = Ioi a ×ˢ A}

private def predictableGenerators : Set (Set (ℝ≥0 × DLoc)) :=
  insert univ (predictableAtZero ∪ predictableTails)

private def markedGenerators : Set (Set ((ℝ≥0 × DLoc) × ℝ)) :=
  image2 (· ×ˢ ·) predictableGenerators {C : Set ℝ | MeasurableSet C}

private theorem predictableGenerators_generate :
    DLoc.rawFiltration.predictable = MeasurableSpace.generateFrom predictableGenerators := by
  unfold predictableGenerators
  rw [MeasurableSpace.generateFrom_insert_univ]
  rfl

private theorem markedGenerators_generate :
    markedSigma = MeasurableSpace.generateFrom markedGenerators := by
  have hs : IsCountablySpanning predictableGenerators :=
    ⟨fun _ => univ, fun _ => mem_insert _ _,
      eq_univ_of_forall fun p => mem_iUnion.mpr ⟨0, mem_univ p⟩⟩
  exact (@generateFrom_eq_prod _ _ DLoc.rawFiltration.predictable inferInstance
    predictableGenerators {C : Set ℝ | MeasurableSet C} predictableGenerators_generate.symm
    MeasurableSpace.generateFrom_measurableSet hs
    isCountablySpanning_measurableSet).symm

private theorem markedGenerators_pi : IsPiSystem markedGenerators := by
  have hpiTime : IsPiSystem (predictableAtZero ∪ predictableTails) := by
    intro S hS T hT hne
    rcases hS with ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩
    · rcases hT with ⟨B, hB, rfl⟩ | ⟨b, B, _, rfl⟩
      · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
      · obtain ⟨p, hp, hq⟩ := hne
        exact ((not_lt_of_ge (zero_le : 0 ≤ b)) ((mem_singleton_iff.mp hp.1) ▸ hq.1)).elim
    · rcases hT with ⟨B, _, rfl⟩ | ⟨b, B, hB, rfl⟩
      · obtain ⟨p, hp, hq⟩ := hne
        exact ((not_lt_of_ge (zero_le : 0 ≤ a)) ((mem_singleton_iff.mp hq.1) ▸ hp.1)).elim
      · exact Or.inr ⟨max a b, A ∩ B,
          (DLoc.rawFiltration.mono (le_max_left a b) _ hA).inter
            (DLoc.rawFiltration.mono (le_max_right a b) _ hB),
          by rw [prod_inter_prod, Ioi_inter_Ioi]⟩
  exact hpiTime.insert_univ.prod MeasurableSpace.isPiSystem_measurableSet

private theorem predictable_le_ambient :
    DLoc.rawFiltration.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × DLoc)) := by
  rw [predictableGenerators_generate]
  apply MeasurableSpace.generateFrom_le
  rintro _ (rfl | ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩)
  · exact MeasurableSet.univ
  · exact (measurableSet_singleton 0).prod (DLoc.rawFiltration.le 0 _ hA)
  · exact measurableSet_Ioi.prod (DLoc.rawFiltration.le a _ hA)

private def attachPath (q : DLoc × (ℝ≥0 × ℝ)) : (ℝ≥0 × DLoc) × ℝ :=
  ((q.2.1, q.1), q.2.2)

private theorem measurable_attachPath : Measurable attachPath :=
  ((measurable_snd.fst.prodMk measurable_fst).mono le_rfl predictable_le_ambient).prodMk
    measurable_snd.snd

private theorem measurable_attachPath_fixed (f : DLoc) :
    Measurable (fun p : ℝ≥0 × ℝ => attachPath (f, p)) :=
  measurable_attachPath.comp (measurable_const.prodMk measurable_id)

private noncomputable def markedJumpMeasure (f : DLoc) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  Measure.sum (fun s : jumpTimes f.1 => Measure.dirac
    (attachPath (f, (s, signedJump f.1 s))))

private theorem measurable_markedJumpMeasure : Measurable markedJumpMeasure := by
  have hj : Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
    DLoc.measurable_eval₂.sub
      (measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2)
  have hm : Measurable
      (fun p : DLoc × ℝ≥0 => attachPath (p.1, (p.2, signedJump p.1.1 p.2))) :=
    measurable_attachPath.comp (measurable_fst.prodMk (measurable_snd.prodMk hj))
  have hs : ∀ (f : DLoc) s, s ∈ jumpTimes f.1 → 0 < s ∧ f.1 s ≠ Function.leftLim f.1 s :=
    fun _ _ h => ⟨h.1, sub_ne_zero.mp h.2⟩
  exact @measurable_sum_dirac_at_jumps _ markedSigma
    (fun p => p.2 ∈ jumpTimes p.1.1)
    (fun p => attachPath (p.1, (p.2, signedJump p.1.1 p.2)))
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_eq_fun hj measurable_const).compl) hm hs

private theorem markedJumpMeasure_eq_map (f : DLoc) :
    markedJumpMeasure f = (jumpMarkMeasure f).map (fun p => attachPath (f, p)) := by
  ext1 S hS
  rw [Measure.map_apply (measurable_attachPath_fixed f) hS,
    jumpMarkMeasure_apply f (measurable_attachPath_fixed f hS),
    markedJumpMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro s
  rw [Measure.dirac_apply' _ hS]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path}
  {ζ : Ω → ℝ≥0∞} {c : Characteristics}

private noncomputable def driverLaw (hξ : IsDriver c ξ ζ μ) : Measure DLoc :=
  μ.map (driverPath hξ)

private noncomputable def meanMarkedJumpMeasure (hξ : IsDriver c ξ ζ μ) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  (driverLaw hξ).bind markedJumpMeasure

private noncomputable def markedCompensator (hξ : IsDriver c ξ ζ μ) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  ((driverLaw hξ).prod (lebNN.prod c.levy)).map attachPath

private theorem meanMarkedJumpMeasure_rect (hξ : IsDriver c ξ ζ μ) {D : Set ℝ≥0} {A : Set DLoc} {C : Set ℝ}
    (hS : MeasurableSet ((D ×ˢ A) ×ˢ C)) :
    meanMarkedJumpMeasure hξ ((D ×ˢ A) ×ˢ C) =
      ∫⁻ f, A.indicator 1 f * jumpMarkMeasure f (D ×ˢ C)
        ∂(driverLaw hξ) := by
  rw [meanMarkedJumpMeasure, Measure.bind_apply hS measurable_markedJumpMeasure.aemeasurable]
  apply lintegral_congr_ae
  exact ae_of_all _ fun f => by
    change markedJumpMeasure f _ = A.indicator 1 f * jumpMarkMeasure f (D ×ˢ C)
    rw [markedJumpMeasure_eq_map, Measure.map_apply (measurable_attachPath_fixed f) hS]
    by_cases hf : f ∈ A
    · rw [indicator_of_mem hf, Pi.one_apply, one_mul]
      congr 1
      ext p
      simp [attachPath, hf]
    · rw [indicator_of_notMem hf, zero_mul]
      have hz : (fun p : ℝ≥0 × ℝ => attachPath (f, p)) ⁻¹' ((D ×ˢ A) ×ˢ C) = ∅ := by
        ext p
        simp [attachPath, hf]
      rw [hz, measure_empty]

private theorem markedCompensator_rect (hξ : IsDriver c ξ ζ μ) {D : Set ℝ≥0} {A : Set DLoc} {C : Set ℝ}
    (hS : MeasurableSet ((D ×ˢ A) ×ˢ C)) :
    markedCompensator hξ ((D ×ˢ A) ×ˢ C) =
      (driverLaw hξ) A * (lebNN D * c.levy C) := by
  let : SigmaFinite lebNN := sigmaFinite_lebNN
  let := sigmaFinite_levyMeasure c
  rw [markedCompensator, Measure.map_apply measurable_attachPath hS]
  have he : attachPath ⁻¹' ((D ×ˢ A) ×ˢ C) = A ×ˢ (D ×ˢ C) := by
    ext p
    simp only [mem_preimage, attachPath, mem_prod]
    tauto
  rw [he, Measure.prod_prod, Measure.prod_prod]

private theorem meanMarkedJumpMeasure_window (hξ : IsDriver c ξ ζ μ)
    {a b : ℝ≥0} {A : Set DLoc} (hA : MeasurableSet[DLoc.rawFiltration a] A)
    {C : Set ℝ} (hC : MeasurableSet C) :
    meanMarkedJumpMeasure hξ ((Ioc a b ×ˢ A) ×ˢ C) =
      markedCompensator hξ ((Ioc a b ×ˢ A) ×ˢ C) := by
  have hs := (measurableSet_predictable_Ioc_prod a b hA).prod hC
  rw [meanMarkedJumpMeasure_rect hξ hs, markedCompensator_rect hξ hs, lebNN_Ioc]
  have hAm := DLoc.rawFiltration.le a _ hA
  rw [driverLaw, Measure.map_apply (measurable_driverPath hξ) hAm]
  have hm : Measurable (fun f => A.indicator 1 f * jumpMarkMeasure f (Ioc a b ×ˢ C)) :=
    (measurable_const.indicator hAm).mul
      ((Measure.measurable_coe (measurableSet_Ioc.prod hC)).comp measurable_jumpMarkMeasure)
  rw [lintegral_map hm (measurable_driverPath hξ)]
  exact mean_jumpMarkMeasure_past hξ a b hA hC

private def timeZeroSlice : Set ((ℝ≥0 × DLoc) × ℝ) :=
  (({0} : Set ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ univ

private def zeroMarkSlice : Set ((ℝ≥0 × DLoc) × ℝ) :=
  ((univ : Set ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ ({0} : Set ℝ)

private theorem markedMeasures_timeZero (hξ : IsDriver c ξ ζ μ) :
    meanMarkedJumpMeasure hξ timeZeroSlice = 0 ∧ markedCompensator hξ timeZeroSlice = 0 := by
  have hZ : MeasurableSet timeZeroSlice := (measurableSet_predictable_singleton_bot_prod
    (𝓕 := DLoc.rawFiltration) MeasurableSet.univ).prod MeasurableSet.univ
  unfold timeZeroSlice at hZ ⊢
  constructor
  · rw [meanMarkedJumpMeasure_rect hξ hZ]
    simp_rw [jumpMarkMeasure_apply _ ((measurableSet_singleton 0).prod MeasurableSet.univ)]
    have hz (f : DLoc) (s : jumpTimes f.1) :
        (({0} : Set ℝ≥0) ×ˢ (univ : Set ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞)
          (s.1, signedJump f.1 s.1) = 0 := by
      exact indicator_of_notMem (fun hs => s.2.1.ne' hs.1) _
    simp_rw [hz, tsum_zero, mul_zero, lintegral_zero]
  · have hzero : lebNN {0} = 0 := lebNN_singleton_zero
    rw [markedCompensator_rect hξ hZ, hzero, zero_mul, mul_zero]

private theorem markedMeasures_markZero (hξ : IsDriver c ξ ζ μ) :
    meanMarkedJumpMeasure hξ zeroMarkSlice = 0 ∧
      markedCompensator hξ zeroMarkSlice = 0 := by
  have hU : MeasurableSet[DLoc.rawFiltration.predictable]
      ((univ : Set ℝ≥0) ×ˢ (univ : Set DLoc)) := by
    rw [univ_prod_univ]
    exact MeasurableSet.univ
  have hN : MeasurableSet zeroMarkSlice := hU.prod (measurableSet_singleton 0)
  unfold zeroMarkSlice at hN ⊢
  constructor
  · rw [meanMarkedJumpMeasure_rect hξ hN]
    simp_rw [jumpMarkMeasure_apply _ (MeasurableSet.univ.prod (measurableSet_singleton 0))]
    have hz (f : DLoc) (s : jumpTimes f.1) :
        ((univ : Set ℝ≥0) ×ˢ ({0} : Set ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞)
          (s.1, signedJump f.1 s.1) = 0 := by
      exact indicator_of_notMem (fun hs => s.2.2 hs.2) _
    simp_rw [hz, tsum_zero, mul_zero, lintegral_zero]
  · rw [markedCompensator_rect hξ hN, c.levy_zero, mul_zero, mul_zero]

private noncomputable def truncLevel (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem truncLevel_pos (n : ℕ) : 0 < truncLevel n := by
  unfold truncLevel
  positivity

private def markBand (n : ℕ) : Set ℝ := {x | truncLevel n < |x|}

private theorem measurableSet_markBand (n : ℕ) : MeasurableSet (markBand n) :=
  measurableSet_lt measurable_const continuous_abs.measurable

private theorem measure_markBand_ne_top (c : Characteristics) (n : ℕ) :
    c.levy (markBand n) ≠ ⊤ := by
  let ε := min 1 (truncLevel n ^ 2)
  have he : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos (truncLevel_pos n))
  have hs : markBand n ⊆ {y | ε / 2 < min 1 (y ^ 2)} := by
    intro y hy
    have h := pow_le_pow_left₀ (truncLevel_pos n).le (show truncLevel n ≤ |y| from hy.le) 2
    have h' : ε ≤ min 1 (y ^ 2) := min_le_min_left 1 (by simpa only [sq_abs] using h)
    exact (show ε / 2 < ε by linarith).trans_le h'
  exact ((measure_mono hs).trans_lt ((N1.integrable_min_sq c).measure_gt_lt_top
    (by positivity : 0 < ε / 2))).ne

private noncomputable def jumpBox (n : ℕ) : Set ((ℝ≥0 × DLoc) × ℝ) :=
  (Ioc 0 (n + 1 : ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ markBand n

private theorem meanMarkedJumpMeasure_box (hξ : IsDriver c ξ ζ μ) (n : ℕ) :
    meanMarkedJumpMeasure hξ (jumpBox n) = markedCompensator hξ (jumpBox n) :=
  meanMarkedJumpMeasure_window hξ (a := 0) MeasurableSet.univ (measurableSet_markBand n)

private theorem meanMarkedJumpMeasure_box_ne_top (hξ : IsDriver c ξ ζ μ) (n : ℕ) :
    meanMarkedJumpMeasure hξ (jumpBox n) ≠ ⊤ := by
  have hB : MeasurableSet (jumpBox n) :=
    (measurableSet_predictable_Ioc_prod (𝓕 := DLoc.rawFiltration) 0 _
      MeasurableSet.univ).prod (measurableSet_markBand n)
  rw [meanMarkedJumpMeasure_box hξ]
  unfold jumpBox at hB ⊢
  rw [markedCompensator_rect hξ hB, lebNN_Ioc]
  have : IsProbabilityMeasure (driverLaw hξ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_driverPath hξ).aemeasurable).2
      hξ.isProbabilityMeasure
  exact ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_markBand_ne_top c n))

private def markedCover : Set (Set ((ℝ≥0 × DLoc) × ℝ)) :=
  insert timeZeroSlice (insert zeroMarkSlice (range jumpBox))

private theorem markedCover_spanning : ⋃₀ markedCover = univ := by
  apply eq_univ_of_forall
  rintro ⟨⟨s, f⟩, x⟩
  obtain rfl | hs := eq_or_lt_of_le (zero_le : 0 ≤ s)
  · exact mem_sUnion.mpr ⟨timeZeroSlice, mem_insert _ _, by simp [timeZeroSlice]⟩
  by_cases hx : x = 0
  · exact mem_sUnion.mpr ⟨zeroMarkSlice, mem_insert_of_mem _ (mem_insert _ _),
      by simp [zeroMarkSlice, hx]⟩
  have hlim : Tendsto truncLevel atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt tendsto_const_nhds (abs_pos.mpr hx)).exists
  obtain ⟨k, hk⟩ := exists_nat_ge s
  let j := max n k
  have hj : truncLevel j ≤ truncLevel n := by
    unfold truncLevel
    exact inv_anti₀ (by positivity) (by
      exact_mod_cast Nat.add_le_add_right (le_max_left n k) 1)
  have hjt : s ≤ (j + 1 : ℝ≥0) := hk.trans (by
    have hk' : (k : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast le_max_right n k
    exact hk'.trans (by simp))
  exact mem_sUnion.mpr ⟨jumpBox j,
    mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self j)),
    ⟨⟨⟨hs, hjt⟩, mem_univ _⟩, hj.trans_lt hn⟩⟩

private theorem meanMarkedJumpMeasure_inter_box (hξ : IsDriver c ξ ζ μ) (n : ℕ)
    {S : Set ((ℝ≥0 × DLoc) × ℝ)} (hS : S ∈ markedGenerators) :
    meanMarkedJumpMeasure hξ (S ∩ jumpBox n) =
      markedCompensator hξ (S ∩ jumpBox n) := by
  rcases hS with ⟨U, hU, C, hC, rfl⟩
  change MeasurableSet C at hC
  rcases hU with rfl | ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩
  · rw [jumpBox, prod_inter_prod, univ_inter]
    exact meanMarkedJumpMeasure_window hξ (a := 0) MeasurableSet.univ
      (hC.inter (measurableSet_markBand n))
  · have he : (({0} ×ˢ A) ×ˢ C) ∩ jumpBox n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz : p.1.1 = 0 := hp.1.1.1
      have hpos : 0 < p.1.1 := hp.2.1.1.1
      exact hpos.ne' hz
    simp only [he, measure_empty]
  · have hi : Ioi a ∩ Ioc 0 (n + 1 : ℝ≥0) = Ioc a (n + 1 : ℝ≥0) := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, zero_le.trans_lt h.1, h.2⟩⟩
    rw [jumpBox, prod_inter_prod, prod_inter_prod, inter_univ, hi]
    exact meanMarkedJumpMeasure_window hξ hA (hC.inter (measurableSet_markBand n))

private theorem meanMarkedJumpMeasure_eq (hξ : IsDriver c ξ ζ μ) :
    meanMarkedJumpMeasure hξ = markedCompensator hξ := by
  have hZ := markedMeasures_timeZero hξ
  have hN := markedMeasures_markZero hξ
  refine Measure.ext_of_generateFrom_of_cover markedGenerators_generate
    (((countable_range jumpBox).insert zeroMarkSlice).insert timeZeroSlice)
    markedGenerators_pi markedCover_spanning ?_ ?_ ?_
  · rintro _ (rfl | rfl | ⟨n, rfl⟩)
    · rw [hZ.1]
      exact ENNReal.zero_ne_top
    · rw [hN.1]
      exact ENNReal.zero_ne_top
    · exact meanMarkedJumpMeasure_box_ne_top hξ n
  · rintro _ (rfl | rfl | ⟨n, rfl⟩) S hS
    · rw [measure_mono_null inter_subset_right hZ.1, measure_mono_null inter_subset_right hZ.2]
    · rw [measure_mono_null inter_subset_right hN.1, measure_mono_null inter_subset_right hN.2]
    · exact meanMarkedJumpMeasure_inter_box hξ n hS
  · rintro _ (rfl | rfl | ⟨n, rfl⟩)
    · rw [hZ.1, hZ.2]
    · rw [hN.1, hN.2]
    · exact meanMarkedJumpMeasure_box hξ n

/-- Compensation for predictable tests of the canonical time and path, with a Borel signed mark. -/
theorem compensation_predictable (hξ : IsDriver c ξ ζ μ) {H : (ℝ≥0 × DLoc) × ℝ → ℝ≥0∞}
    (hH : @Measurable _ _ (DLoc.rawFiltration.predictable.prod inferInstance) _ H) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H ((s.1, driverPath hξ ω), signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ y, H ((s, driverPath hξ ω), y) ∂c.levy ∂lebNN ∂μ := by
  let := sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := sigmaFinite_lebNN
  calc
    _ = ∫⁻ p, H p ∂meanMarkedJumpMeasure hξ := by
      have hm : Measurable (fun f => ∫⁻ p, H p ∂markedJumpMeasure f) :=
        (Measure.measurable_lintegral hH).comp measurable_markedJumpMeasure
      rw [meanMarkedJumpMeasure, Measure.lintegral_bind
        measurable_markedJumpMeasure.aemeasurable hH.aemeasurable, driverLaw,
        lintegral_map hm (measurable_driverPath hξ)]
      apply lintegral_congr
      intro ω
      rw [markedJumpMeasure, lintegral_sum_measure]
      exact tsum_congr fun _ => (lintegral_dirac' _ hH).symm
    _ = ∫⁻ p, H p ∂markedCompensator hξ := by rw [meanMarkedJumpMeasure_eq hξ]
    _ = _ := by
      have hm : Measurable (fun f => ∫⁻ p, H (attachPath (f, p)) ∂lebNN.prod c.levy) :=
        (hH.comp measurable_attachPath).lintegral_prod_right'
      rw [markedCompensator, lintegral_map hH measurable_attachPath,
        lintegral_prod (fun p => H (attachPath p)) (hH.comp measurable_attachPath).aemeasurable,
        driverLaw, lintegral_map hm (measurable_driverPath hξ)]
      apply lintegral_congr
      intro ω
      exact lintegral_prod _ (hH.comp (measurable_attachPath_fixed (driverPath hξ ω))).aemeasurable

end

/-- The strict history as a coordinate path, padded with zero from the observation time onwards. -/
@[expose] noncomputable def preJumpPath (f : Path) (s : ℝ≥0) : Path :=
  fun r => if r < s then f r else 0

private theorem measurable_time_history :
    @Measurable _ _ DLoc.rawFiltration.predictable inferInstance
      (fun p : ℝ≥0 × DLoc => (p.1, preJumpPath p.2.1 p.1)) := by
  let : MeasurableSpace (ℝ≥0 × DLoc) := DLoc.rawFiltration.predictable
  apply Measurable.prodMk
  · apply measurable_of_Ioi
    intro r
    rw [show (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) ⁻¹' Ioi r = Ioi r ×ˢ univ by ext; simp]
    exact measurableSet_predictable_Ioi_prod (𝓕 := DLoc.rawFiltration) (i := r) MeasurableSet.univ
  · apply Measurable.of_eval
    intro r B hB
    have hm : Measurable[DLoc.rawFiltration r] (DLoc.eval r) := by
      apply Measurable.of_comap_le
      change MeasurableSpace.comap (DLoc.eval r) inferInstance ≤
        ⨆ t ≤ r, MeasurableSpace.comap (DLoc.eval t) inferInstance
      exact le_iSup_of_le r (le_iSup_of_le le_rfl le_rfl)
    have hcut : MeasurableSet (Ioi r ×ˢ (univ : Set DLoc)) :=
      measurableSet_predictable_Ioi_prod (𝓕 := DLoc.rawFiltration) (i := r) MeasurableSet.univ
    have htest : MeasurableSet (Ioi r ×ˢ (DLoc.eval r ⁻¹' B)) :=
      measurableSet_predictable_Ioi_prod (hm hB)
    by_cases hzero : (0 : ℝ) ∈ B
    · convert htest.union hcut.compl using 1
      ext p
      by_cases hp : r < p.1 <;> simp [preJumpPath, hp, DLoc.eval, hzero]
    · convert htest using 1
      ext p
      by_cases hp : r < p.1 <;> simp [preJumpPath, hp, DLoc.eval, hzero]

/-- Every measurable test of time, the whole strict pre-jump path, and the signed mark
has the Lévy compensation formula. -/
theorem compensation_preJumpPath {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics} (hξ : IsDriver c ξ ζ μ)
    {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H ((s.1, preJumpPath (ξ ω) s.1), signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ ω, ∫⁻ y, H ((s, preJumpPath (ξ ω) s), y) ∂c.levy ∂μ ∂lebNN := by
  let J (p : (ℝ≥0 × DLoc) × ℝ) := H ((p.1.1, preJumpPath p.1.2.1 p.1.1), p.2)
  have hJ : @Measurable _ _ (DLoc.rawFiltration.predictable.prod inferInstance) _ J :=
    hH.comp (measurable_time_history.prodMap measurable_id)
  have he := compensation_predictable hξ hJ
  change (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
    H ((s.1, preJumpPath (ξ ω) s.1), signedJump (ξ ω) s.1) ∂μ) =
      (∫⁻ ω, ∫⁻ s, ∫⁻ y, H ((s, preJumpPath (ξ ω) s), y) ∂c.levy ∂lebNN ∂μ) at he
  rw [he]
  have htime : lebNN.restrict (Ioi 0) = lebNN := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    have hzero : lebNN {0} = 0 := lebNN_singleton_zero
    simpa [not_lt, nonpos_iff_eq_zero] using hzero
  rw [htime]
  let := hξ.isProbabilityMeasure
  let := sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := sigmaFinite_lebNN
  have hpair : Measurable (fun p : Ω × ℝ≥0 => (p.2, preJumpPath (ξ p.1) p.2)) := by
    apply measurable_snd.prodMk
    apply Measurable.of_eval
    intro r
    exact ((hξ.measurable r).comp measurable_fst).ite
      (measurableSet_lt measurable_const measurable_snd) measurable_const
  have hme : Measurable (fun p : (Ω × ℝ≥0) × ℝ =>
      H ((p.1.2, preJumpPath (ξ p.1.1) p.1.2), p.2)) :=
    hH.comp (hpair.prodMap measurable_id)
  exact lintegral_lintegral_swap hme.lintegral_prod_right'.aemeasurable

end GrowthFragmentationMartingales.N4
