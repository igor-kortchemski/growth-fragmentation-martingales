/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.BirthClock
public import GrowthFragmentationMartingales.Proofs.T42.JumpCuts

public section

open Set Filter MeasureTheory
open BGW.Skorokhod
open BGW.StableTrees (lebNN sigmaFinite_lebNN)
open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Xi
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N21

variable {W : Type*} [MeasurableSpace W] {μ : Measure W}
  {c : Characteristics} {ξ : W → Path} {ζ : W → ℝ≥0∞}

/-- The physical time of a driver-time mark is jointly measurable. -/
theorem measurable_eventTime_driver (hξ : IsDriver c ξ ζ μ) (α x : ℝ) :
    Measurable (fun p : W × ℝ≥0 => eventTime α x (ξ p.1) p.2) :=
  (measurable_clock hξ.cadlag hξ.measurable (-α)).ennreal_toNNReal.div_const _

private theorem jumpCut_mem_jumpTimes {f : Path} (hf : IsCadlag f) (i : JumpCutIndex)
    (hi : jumpCut i f < ⊤) : (jumpCut i f).toNNReal ∈ jumpTimes f := by
  have hε : 0 < (i.2.val : ℝ) := by exact_mod_cast i.2.property
  have hcoe := (ENNReal.coe_toNNReal hi.ne).symm
  have hA := firstJumpAbove_attained hf (i.1 : ℝ≥0) hε hcoe
  refine ⟨zero_le.trans_lt hA.1, ?_⟩
  intro hzero
  have hsize := hA.2.1
  change (i.2.val : ℝ) < |signedJump f (jumpCut i f).toNNReal| at hsize
  rw [hzero, abs_zero] at hsize
  exact hε.not_gt hsize

private theorem lintegral_driverJump_at_eventTime_eq_zero
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, ∑' s : jumpTimes (ξ w),
      if eventTime α x (ξ w) s.1 = t then (1 : ℝ≥0∞) else 0 ∂μ) = 0 := by
  let _ := hξ.isProbabilityMeasure
  let _ : SigmaFinite lebNN := sigmaFinite_lebNN
  obtain ⟨B, hB, heB⟩ := N13.exists_measurable_eventTime_history α x
  let Q (p : (ℝ≥0 × Path) × ℝ) : ℝ≥0∞ := if B p.1 = t then 1 else 0
  have hQ : Measurable Q := measurable_const.ite
    (measurableSet_eq_fun (hB.comp measurable_fst) measurable_const) measurable_const
  have hB' (w : W) (s : ℝ≥0) : B (s, N4.preJumpPath (ξ w) s) =
      eventTime α x (ξ w) s := heB (N4.driverPath hξ w) s
  have h := N4.compensation_preJumpPath hξ hQ
  change (∫⁻ w, ∑' s : jumpTimes (ξ w),
      (if B (s.1, N4.preJumpPath (ξ w) s.1) = t then (1 : ℝ≥0∞) else 0) ∂μ) =
    ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, ∫⁻ _ : ℝ,
      (if B (s, N4.preJumpPath (ξ w) s) = t then (1 : ℝ≥0∞) else 0) ∂c.levy ∂μ ∂lebNN at h
  simp_rw [hB', lintegral_const] at h
  have htest : Measurable (fun p : ℝ≥0 × W =>
      (if eventTime α x (ξ p.2) p.1 = t then (1 : ℝ≥0∞) else 0) * c.levy univ) :=
    (measurable_const.ite
      (measurableSet_eq_fun ((measurable_eventTime_driver hξ α x).comp measurable_swap)
        measurable_const) measurable_const).mul_const _
  rw [lintegral_lintegral_swap htest.aemeasurable] at h
  have hzero (w : W) : (∫⁻ s in Ioi (0 : ℝ≥0),
      (if eventTime α x (ξ w) s = t then (1 : ℝ≥0∞) else 0) * c.levy univ ∂lebNN) = 0 := by
    apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    let D : Set ℝ≥0 := {s | eventTime α x (ξ w) s = t}
    have hD : D.Subsingleton := fun _ ha _ hb =>
      (eventTime_strictMono (hξ.cadlag w) hx).injective (ha.trans hb.symm)
    have hnull : (lebNN.restrict (Ioi (0 : ℝ≥0))) D = 0 := by
      by_cases h : D.Nonempty
      · obtain ⟨s, hs⟩ := h
        exact measure_mono_null (fun r hr => show r ∈ {s} from hD hr hs)
          (by
            have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
              MeasurableEmbedding.subtype_coe measurableSet_Ici
            rw [Measure.restrict_apply (measurableSet_singleton s)]
            apply measure_mono_null inter_subset_left
            rw [lebNN, BGW.Probability.lebNN, he.comap_apply]
            simp)
      · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with s hs
    change eventTime α x (ξ w) s ≠ t at hs
    rw [ite_eq_right hs, zero_mul]
  simpa only [hzero, lintegral_zero] using h

private theorem ae_notMem_of_lintegral_eq_zero {A : Set W} (hA : MeasurableSet A)
    {F : W → ℝ≥0∞} (hF : (∫⁻ w, F w ∂μ) = 0)
    (h : ∀ w ∈ A, 1 ≤ F w) : ∀ᵐ w ∂μ, w ∉ A := by
  apply measure_eq_zero_iff_ae_notMem.mp
  rw [← setLIntegral_one, ← lintegral_indicator hA]
  refine le_antisymm ((lintegral_mono fun w => ?_).trans_eq hF) bot_le
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]
    exact h w hw
  · rw [Set.indicator_of_notMem hw]
    exact bot_le

private theorem forbiddenSum_ge_one {f : Path} {α x : ℝ} {t s : ℝ≥0}
    (hs : s ∈ jumpTimes f) (ht : eventTime α x f s = t) :
    (1 : ℝ≥0∞) ≤ ∑' r : jumpTimes f, if eventTime α x f r.1 = t then 1 else 0 := by
  calc
    (1 : ℝ≥0∞) = (if eventTime α x f s = t then 1 else 0) := (ite_eq_left ht).symm
    _ ≤ _ := ENNReal.le_tsum (f := fun r : jumpTimes f =>
      if eventTime α x f r.1 = t then 1 else 0) ⟨s, hs⟩

private def forbiddenSelectorEvent (ξ : W → Path) (α x : ℝ) (t : ℝ≥0)
    (S : W → ℝ≥0∞) : Set W :=
  S ⁻¹' Iio (⊤ : ℝ≥0∞) ∩
    (fun w : W => (w, (S w).toNNReal)) ⁻¹'
      ((fun p : W × ℝ≥0 => eventTime α x (ξ p.1) p.2) ⁻¹' {t})

private theorem measurableSet_forbiddenSelectorEvent
    (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) (S : W → ℝ≥0∞) (hS : Measurable S) :
    MeasurableSet (forbiddenSelectorEvent ξ α x t S) := by
  unfold forbiddenSelectorEvent
  apply MeasurableSet.inter (hS measurableSet_Iio)
  apply (measurable_id.prodMk hS.ennreal_toNNReal)
  exact (measurable_eventTime_driver hξ α x) (measurableSet_singleton t)

private theorem ae_eventTime_of_jumpSelector_ne
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) (S : W → ℝ≥0∞) (hS : Measurable S)
    (hmem : ∀ w, S w < ⊤ → (S w).toNNReal ∈ jumpTimes (ξ w)) :
    ∀ᵐ w ∂μ, S w < ⊤ → eventTime α x (ξ w) (S w).toNNReal ≠ t := by
  have hD := measurableSet_forbiddenSelectorEvent hξ α x t S hS
  have hzero := lintegral_driverJump_at_eventTime_eq_zero hξ α hx t
  have H (w : W) (hw : w ∈ forbiddenSelectorEvent ξ α x t S) :
      (1 : ℝ≥0∞) ≤ ∑' r : jumpTimes (ξ w), if eventTime α x (ξ w) r.1 = t then 1 else 0 :=
    forbiddenSum_ge_one (hmem w hw.1) hw.2
  have ha := ae_notMem_of_lintegral_eq_zero hD hzero H
  exact ha.mono fun w hw hj ht => hw ⟨hj, ht⟩

/-- Each measurable driver jump code avoids a specified physical time
almost surely. -/
theorem ae_jumpCut_eventTime_ne (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) (i : JumpCutIndex) :
    ∀ᵐ w ∂μ, jumpCut i (ξ w) < ⊤ →
      eventTime α x (ξ w) (jumpCut i (ξ w)).toNNReal ≠ t :=
  ae_eventTime_of_jumpSelector_ne hξ α hx t (fun w => jumpCut i (ξ w))
    (measurable_jumpCut hξ.measurable hξ.cadlag i) fun w => jumpCut_mem_jumpTimes (hξ.cadlag w) i

/-- A deterministic physical time is almost surely distinct from
every Lamperti image of a driver jump. -/
theorem ae_no_driverJump_at_eventTime (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) :
    ∀ᵐ w ∂μ, ∀ s ∈ jumpTimes (ξ w), eventTime α x (ξ w) s ≠ t := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_jumpCut_eventTime_ne hξ α hx t i)] with w hw s hs
  have hj : ξ w s ≠ Function.leftLim (ξ w) s := fun h =>
    hs.2 (by simp only [signedJump, h, sub_self])
  obtain ⟨i, hi⟩ := exists_jumpCut_eq (hξ.cadlag w) hs.1 hj
  simpa only [hi, ENNReal.toNNReal_coe] using hw i (hi.symm ▸ ENNReal.coe_lt_top)

/-- A fresh driver's physical jump times avoid a countable family of
measurable dates read from an independent prior history. The clock
scale can also be chosen by that history. -/
theorem ae_prod_no_driverJump_at_independent_times
    (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {V I : Type*} [MeasurableSpace V] [Countable I]
    {ν : Measure V} [SFinite ν]
    (d : V → ℝ≥0) (hd : Measurable d)
    (t : I → V → ℝ≥0) (ht : ∀ i, Measurable (t i)) :
    ∀ᵐ z ∂ν.prod μ, ∀ i s, s ∈ jumpTimes (ξ z.2) →
      eventTime α 1 (ξ z.2) s ≠ d z.1 * t i z.1 := by
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  have H (i : I) (j : JumpCutIndex) : ∀ᵐ z ∂ν.prod μ,
      jumpCut j (ξ z.2) < ⊤ →
      eventTime α 1 (ξ z.2) (jumpCut j (ξ z.2)).toNNReal ≠ d z.1 * t i z.1 := by
    let S (w : W) := jumpCut j (ξ w)
    have hS : Measurable S := measurable_jumpCut hξ.measurable hξ.cadlag j
    let F (z : V × W) : (W × ℝ≥0) × ℝ≥0 :=
      ((z.2, (S z.2).toNNReal), d z.1 * t i z.1)
    have hF : Measurable F :=
      (measurable_snd.prodMk (hS.ennreal_toNNReal.comp measurable_snd)).prodMk
        ((hd.mul (ht i)).comp measurable_fst)
    have hEq : MeasurableSet {r : (W × ℝ≥0) × ℝ≥0 |
        eventTime α 1 (ξ r.1.1) r.1.2 = r.2} :=
      measurableSet_eq_fun ((measurable_eventTime_driver hξ α 1).comp measurable_fst) measurable_snd
    have h₀ : MeasurableSet {z : V × W | S z.2 < ⊤} :=
      measurableSet_Iio.preimage (hS.comp measurable_snd)
    have h₁ : MeasurableSet {z : V × W |
        eventTime α 1 (ξ z.2) (S z.2).toNNReal = d z.1 * t i z.1} := hF hEq
    have hm : MeasurableSet {z : V × W | S z.2 < ⊤ →
        eventTime α 1 (ξ z.2) (S z.2).toNNReal ≠ d z.1 * t i z.1} := by
      convert (h₀.inter h₁).compl using 1
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
      tauto
    exact (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun v =>
      ae_jumpCut_eventTime_ne hξ α zero_lt_one (d v * t i v) j)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (H i))] with z hz i s hs
  have hj : ξ z.2 s ≠ Function.leftLim (ξ z.2) s := fun h =>
    hs.2 (by simp only [signedJump, h, sub_self])
  obtain ⟨j, hj⟩ := exists_jumpCut_eq (hξ.cadlag z.2) hs.1 hj
  simpa only [hj, ENNReal.toNNReal_coe] using hz i j (hj.symm ▸ ENNReal.coe_lt_top)

/-- A jump of either sign while a cell is live is the image of a
strictly positive raw driver jump under its Lamperti clock. -/
theorem exists_driverJump_of_live_cell_jump {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    (hlive : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l)
    (hj : Function.leftLim (cellProcess α x y l) t ≠ cellProcess α x y l t) :
    ∃ r ∈ jumpTimes y, (r : ℝ≥0∞) < l ∧ eventTime α x y r = t := by
  let r := LampertiPath.inverseClock (-α) y (clockScale α x * t)
  have he : eventTime α x y r = t := eventTime_inverseClock hy hx hlive
  have hr : 0 < r := by
    by_contra! h
    have hr₀ : r = 0 := le_antisymm h bot_le
    rw [hr₀, eventTime_zero] at he
    exact ht.ne' he.symm
  have hl : (r : ℝ≥0∞) < l := by
    rw [← clock_lt_lampertiTotal_iff hy]
    exact (LampertiPath.clock_inverseClock hy (inverseClock_lt_lifetime hy hlive)).symm ▸ hlive
  have hne : signedJump y r ≠ 0 := by
    intro hh
    have h' : y r = Function.leftLim y r := sub_eq_zero.mp hh
    rw [← he, leftLim_cellProcess_eventTime hy hx hr hl, cellProcess_eventTime hy hx hl, h'] at hj
    exact hj rfl
  exact ⟨r, ⟨hr, hne⟩, hl, he⟩

/-- While both cells are live, independent restarted drivers almost
surely have disjoint physical jump times. -/
theorem ae_prod_no_simultaneous_live_cell_jumps
    (hξ : IsDriver c ξ ζ μ) {V : Type*} [MeasurableSpace V]
    {ν : Measure V} {c' : Characteristics} {ξ' : V → Path} {ζ' : V → ℝ≥0∞}
    (hξ' : IsDriver c' ξ' ζ' ν) (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ z ∂ν.prod μ, ∀ t : ℝ≥0, 0 < t →
      ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ' z.1) (ζ' z.1) →
      ((clockScale α y * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ z.2) (ζ z.2) →
      Function.leftLim (cellProcess α x (ξ' z.1) (ζ' z.1)) t =
          cellProcess α x (ξ' z.1) (ζ' z.1) t ∨
        Function.leftLim (cellProcess α y (ξ z.2) (ζ z.2)) t =
          cellProcess α y (ξ z.2) (ζ z.2) t := by
  let : IsProbabilityMeasure ν := hξ'.isProbabilityMeasure
  let J (i : JumpCutIndex) (v : V) := jumpCut i (ξ' v)
  let A (i : JumpCutIndex) :=
    (fun p : V × ℝ≥0 => eventTime α x (ξ' p.1) p.2) ∘
      (fun v : V => (v, (J i v).toNNReal))
  have hA (i : JumpCutIndex) : Measurable (A i) := by
    have hJ : Measurable (J i) := measurable_jumpCut hξ'.measurable hξ'.cadlag i
    have hp : Measurable (fun v : V => (v, (J i v).toNNReal)) :=
      measurable_id.prodMk hJ.ennreal_toNNReal
    exact (measurable_eventTime_driver hξ' α x).comp hp
  filter_upwards [ae_prod_no_driverJump_at_independent_times hξ α
    (fun _ : V => clockScale α y) measurable_const A hA] with z hz t ht hl₁ hl₂
  by_contra! hne
  obtain ⟨r, hr, _, hrtime⟩ := exists_driverJump_of_live_cell_jump
    (hξ'.cadlag z.1) hx ht hl₁ hne.1
  obtain ⟨s, hs, _, hstime⟩ := exists_driverJump_of_live_cell_jump
    (hξ.cadlag z.2) hy ht hl₂ hne.2
  have hr' : ξ' z.1 r ≠ Function.leftLim (ξ' z.1) r :=
    fun h => hr.2 (by simp only [signedJump, h, sub_self])
  obtain ⟨i, hi⟩ := exists_jumpCut_eq (hξ'.cadlag z.1) hr.1 hr'
  have hAeq : A i z.1 = t := by simpa only [A, J, Function.comp_apply, hi, ENNReal.toNNReal_coe] using hrtime
  apply hz i s hs
  rw [hAeq, ← hstime]
  unfold eventTime
  rw [clockScale, Real.one_rpow, Real.toNNReal_one, div_one]
  rw [mul_div_cancel₀ _ (clockScale_pos (α := α) hy).ne']

end GrowthFragmentationMartingales.T68R
