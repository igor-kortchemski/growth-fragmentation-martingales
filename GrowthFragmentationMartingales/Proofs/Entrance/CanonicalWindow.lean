/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FiniteWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.ObservationShift
public import BGW.ContinuumTrees.ExcursionCarrier

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

private theorem exists_windowDriver : ∃ K : Path → DLoc, Measurable K ∧
    ∀ f : DLoc, K f.1 = f := by
  let _ : Nonempty DLoc := ⟨⟨fun _ => 0, IsCadlag.const⟩⟩
  have hm : Measurable[(inferInstance : MeasurableSpace Path).comap
      (fun f : DLoc => f.1)] (id : DLoc → DLoc) :=
    dloc_measurableSpace_eq_comap ▸ measurable_id
  obtain ⟨K, hK, hEq⟩ := hm.exists_eq_measurable_comp
  exact ⟨K, hK, fun f => (congrFun hEq f).symm⟩

/-- A measurable càdlàg representative of a raw mark, with an arbitrary
càdlàg value off the image of canonical paths. -/
noncomputable def windowDriver : Path → DLoc := exists_windowDriver.choose

theorem measurable_windowDriver : Measurable windowDriver := exists_windowDriver.choose_spec.1

theorem windowDriver_coe (f : DLoc) : windowDriver f.1 = f :=
  exists_windowDriver.choose_spec.2 f

/-- Use one canonical càdlàg representative consistently for the clock
and for all observations of a stopped mark. -/
noncomputable def canonicalWindowEvaluations (α : ℝ) : WindowEvaluations α where
  time p := N5.eventTime α p.2.1 (windowDriver p.1).1 p.2.2
  value p := cellProcess α p.2.1 (windowDriver p.1).1 ⊤ p.2.2
  measurable_time := by
    obtain ⟨G, hG, hEq⟩ := exists_measurable_rawPath_eventTime α
    have he (p : Path × (ℝ × ℝ≥0)) : N5.eventTime α p.2.1 (windowDriver p.1).1 p.2.2 =
        G ((windowDriver p.1).1, p.2) := (hEq (windowDriver p.1) p.2.1 p.2.2).symm
    simp_rw [he]
    exact hG.comp (((measurable_pi_iff.mpr DLoc.measurable_eval).comp
      (measurable_windowDriver.comp measurable_fst)).prodMk measurable_snd)
  measurable_value := measurable_cellProcess_top (measurable_windowDriver.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    (fun p => p.2.1.2) (measurable_snd.comp measurable_snd) α
  time_eq f x t := by rw [windowDriver_coe]
  value_eq f x t := by rw [windowDriver_coe]

/-- Every finite window is càdlàg provided the central driver has an
unbounded clock. The complete cycles are needed only up to their cuts. -/
theorem isCadlag_canonicalFiniteWindow {α : ℝ} (n : ℕ) (q : CycleTuple CycleMark n)
    (f : DLoc) (hf : lampertiTotal α f.1 ⊤ = ⊤) (x : PositiveMass) :
    IsCadlag (fun t => finiteWindow (canonicalWindowEvaluations α) n (q, (f, (x, t)))) := by
  induction n generalizing x with
  | zero =>
      change IsCadlag (fun t => cellProcess α x (windowDriver f.1).1 ⊤ t)
      rw [windowDriver_coe]
      exact isCadlag_cellProcess_of_infiniteClock f.2 x.2 hf
  | succ n ih =>
      let y := windowDriver q.1.2.2
      let T := q.1.2.1.toNNReal
      let u := N5.eventTime α x y.1 T
      let X := nextMass q.1 x
      let P (t : ℝ≥0) := cellProcess α x y.1 ⊤ (min t u)
      let Q (t : ℝ≥0) := finiteWindow (canonicalWindowEvaluations α) n (q.2, (f, (X, t)))
      have hp : IsCadlag P := by
        apply N5.isCadlag_cellProcess_stop y.2 x.2
        rw [N5.cellProcess_eventTime y.2 x.2 ENNReal.coe_lt_top]
        exact mul_pos x.2 (Real.exp_pos _)
      have hq : IsCadlag (fun t => Q (t - u)) :=
        PlanarMapsGrowthFragmentations.isCadlag_comp_monotone (ih q.2 X)
          (continuous_id.sub continuous_const) (fun _ _ h => tsub_le_tsub_right h _)
      convert isCadlag_prependCycle hp hq u using 1
      funext t
      change (if t < u then cellProcess α x y.1 ⊤ t else Q (t - u)) =
        if t < u then P t else Q (t - u)
      by_cases ht : t < u
      · simp [ht, P, min_eq_left ht.le]
      · simp [ht]


theorem eventTime_mul_initial {α x m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (y : Path) (T : ℝ≥0) :
    N5.eventTime α (m * x) y T = N5.eventTime α x y T / (m ^ α).toNNReal := by
  have he : N5.clockScale α (m * x) = (m ^ α).toNNReal * N5.clockScale α x := by
    unfold N5.clockScale
    rw [Real.mul_rpow hm.le hx.le, Real.toNNReal_mul (Real.rpow_nonneg hm.le _)]
  rw [N5.eventTime, N5.eventTime, he, div_div, mul_comm]

/-- Dilation of the initial mass dilates the complete finite window,
including all its physical cut times. -/
theorem finiteWindow_mul_initial {α : ℝ} (n : ℕ) (q : CycleTuple CycleMark n)
    (f : DLoc) (x : PositiveMass) {m : ℝ} (hm : 0 < m) (t : ℝ≥0) :
    finiteWindow (canonicalWindowEvaluations α) n (q, (f, (⟨m * x, mul_pos hm x.2⟩, t))) =
      m * finiteWindow (canonicalWindowEvaluations α) n (q, (f, (x, (m ^ α).toNNReal * t))) := by
  induction n generalizing x t with
  | zero =>
      change cellProcess α (m * x) (windowDriver f.1).1 ⊤ t =
        m * cellProcess α x (windowDriver f.1).1 ⊤ ((m ^ α).toNNReal * t)
      exact cellProcess_mul_initial x.2 hm _ _ _
  | succ n ih =>
      let y := windowDriver q.1.2.2
      let T := q.1.2.1.toNNReal
      let u := N5.eventTime α x y.1 T
      let u' := N5.eventTime α (m * x) y.1 T
      let v := (m ^ α).toNNReal
      let x' : PositiveMass := ⟨m * x, mul_pos hm x.2⟩
      have hv : 0 < v := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hm _)
      have hd : u' = u / v := eventTime_mul_initial x.2 hm y.1 T
      have he : v * u' = u := by rw [hd, mul_div_cancel₀ _ hv.ne']
      have ht : t < u' ↔ v * t < u := by rw [← he, mul_lt_mul_iff_of_pos_left hv]
      change (if t < u' then cellProcess α (m * x) y.1 ⊤ t
        else finiteWindow (canonicalWindowEvaluations α) n
          (q.2, (f, (nextMass q.1 x', t - u')))) =
        m * (if v * t < u then cellProcess α x y.1 ⊤ (v * t)
          else finiteWindow (canonicalWindowEvaluations α) n
            (q.2, (f, (nextMass q.1 x, v * t - u))))
      by_cases h : t < u'
      · rw [ite_eq_left h, ite_eq_left (ht.mp h)]
        exact cellProcess_mul_initial x.2 hm _ _ _
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (ht.mpr h'))]
        have hmass : nextMass q.1 x' = ⟨m * nextMass q.1 x, mul_pos hm (nextMass q.1 x).2⟩ := by
          apply Subtype.ext
          change (m * x) * Real.exp (markTerminalValue q.1) = m * (x * Real.exp (markTerminalValue q.1))
          rw [mul_assoc]
        rw [hmass, ih q.2 (nextMass q.1 x) (t - u')]
        change _ * finiteWindow _ _ (_, (_, (_, v * (t - u')))) = _
        rw [mul_tsub, he]


/-- A window with central log mass `-r` and an initial mass obtained by
subtracting the complete retained heights. -/
@[expose] noncomputable def agedFiniteWindow (β : ℝ) (n : ℕ)
    (q : CycleTuple CycleMark n) (f : DLoc) (r : ℝ) : Path :=
  fun t => finiteWindow (canonicalWindowEvaluations (-β)) n
    (q, (f, (⟨Real.exp (-r - cycleTupleHeight markTerminalValue n q), Real.exp_pos _⟩, t)))

theorem measurable_agedFiniteWindow_eval (β : ℝ) (n : ℕ) :
    Measurable (fun p : CycleTuple CycleMark n × (DLoc × (ℝ × ℝ≥0)) =>
      agedFiniteWindow β n p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hd := measurable_cycleTupleHeight measurable_markTerminalValue n
  have hx : Measurable (fun p : CycleTuple CycleMark n × (DLoc × (ℝ × ℝ≥0)) =>
      Real.exp (-p.2.2.1 - cycleTupleHeight markTerminalValue n p.1)) :=
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).neg.sub
      (hd.comp measurable_fst)).exp
  exact (measurable_finiteWindow _ n).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (hx.subtype_mk.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

theorem measurable_agedFiniteWindow (β : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (fun p : CycleTuple CycleMark n × (DLoc × ℝ) =>
      agedFiniteWindow β n p.1 p.2.1 p.2.2 t) :=
  (measurable_agedFiniteWindow_eval β n).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const)))

theorem agedFiniteWindow_eq_dilation (β : ℝ) (n : ℕ) (q : CycleTuple CycleMark n)
    (f : DLoc) (r : ℝ) (t : ℝ≥0) :
    agedFiniteWindow β n q f r t =
      Real.exp (-r) * agedFiniteWindow β n q f 0 ((Real.exp (β * r)).toNNReal * t) := by
  have hm : Real.exp (-r - cycleTupleHeight markTerminalValue n q) =
      Real.exp (-r) * Real.exp (-0 - cycleTupleHeight markTerminalValue n q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hscale : Real.exp (-r) ^ (-β) = Real.exp (β * r) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  unfold agedFiniteWindow
  have hx : (⟨Real.exp (-r - cycleTupleHeight markTerminalValue n q), Real.exp_pos _⟩ : PositiveMass) =
      ⟨Real.exp (-r) * Real.exp (-0 - cycleTupleHeight markTerminalValue n q),
        mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩ := Subtype.ext hm
  rw [hx]
  let x : PositiveMass := ⟨Real.exp (-0 - cycleTupleHeight markTerminalValue n q), Real.exp_pos _⟩
  have he := finiteWindow_mul_initial (α := -β) n q f x (Real.exp_pos (-r)) t
  rw [hscale] at he
  exact he

/-- At each positive observation time, Lebesgue-almost every age gives a
continuity point of the time-parametrized retained window. -/
theorem ae_continuousAt_agedFiniteWindow {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (q : CycleTuple CycleMark n) (f : DLoc) (hf : lampertiTotal (-β) f.1 ⊤ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ r ∂(volume : Measure ℝ), ContinuousAt (agedFiniteWindow β n q f r) t := by
  have hc : IsCadlag (agedFiniteWindow β n q f 0) := isCadlag_canonicalFiniteWindow n q f hf _
  filter_upwards [ae_continuousAt_ageTime hc hβ ht] with r hr
  have he : agedFiniteWindow β n q f r =
      fun s => Real.exp (-r) * agedFiniteWindow β n q f 0 ((Real.exp (β * r)).toNNReal * s) :=
    funext (agedFiniteWindow_eq_dilation β n q f r)
  rw [he]
  have ht' : ContinuousAt (fun s : ℝ≥0 => (Real.exp (β * r)).toNNReal * s) t :=
    (continuous_const.mul continuous_id).continuousAt
  exact continuousAt_const.mul (hr.comp ht')


/-- Absolute time of the first retained cut, in the age-scaled assembly. -/
@[expose] noncomputable def backwardWindowCut {Ω : Type*} (β : ℝ) {y : Ω → Path}
    (hy : ∀ w, IsCadlag (y w)) (w : ℕ → Ω × ℝ) (r : ℝ) (n : ℕ) : ℝ≥0 :=
  pastClockCut (physicalCycleDuration (-β) (backwardInitialMass y w r)
    (fun i => ⟨y (w i).1, hy (w i).1⟩) (fun i => (w i).2)) n

/-- All absolute cuts scale with the age, including the sum of the discarded
backward durations. -/
theorem backwardWindowCut_eq_dilation {Ω : Type*} (β : ℝ) {y : Ω → Path}
    (hy : ∀ w, IsCadlag (y w)) (w : ℕ → Ω × ℝ) (r : ℝ) (n : ℕ) :
    backwardWindowCut β hy w r n =
      backwardWindowCut β hy w 0 n / (Real.exp (β * r)).toNNReal := by
  let v := (Real.exp (β * r)).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (Real.exp_pos _)
  let d (a : ℝ) := physicalCycleDuration (-β) (backwardInitialMass y w a)
    (fun i => (⟨y (w i).1, hy (w i).1⟩ : DLoc)) (fun i => (w i).2)
  have he (i : ℕ) : d r i = d 0 i / v := by
    have hm : backwardInitialMass y w r i =
        Real.exp (-r) * backwardInitialMass y w 0 i := by
      unfold backwardInitialMass
      rw [← Real.exp_add]
      congr 1
      ring
    change N5.eventTime (-β) (backwardInitialMass y w r i) (y (w i).1) _ = _
    rw [hm]
    have hx : 0 < backwardInitialMass y w 0 i := Real.exp_pos _
    rw [eventTime_mul_initial (α := -β) hx (Real.exp_pos (-r))]
    have hpow : Real.exp (-r) ^ (-β) = Real.exp (β * r) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    rw [hpow]
    rfl
  change (∑' j, (d r (j + n) : ℝ≥0∞)).toNNReal = (∑' j, (d 0 (j + n) : ℝ≥0∞)).toNNReal / v
  simp_rw [he, ENNReal.coe_div hv.ne', div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [← div_eq_mul_inv, ENNReal.toNNReal_div, ENNReal.toNNReal_coe, div_eq_mul_inv]

/-- View the retained finite window in absolute physical time, holding its
first value before its left boundary. -/
@[expose] noncomputable def absoluteBackwardWindow {Ω : Type*} (β : ℝ) {y : Ω → Path}
    (hy : ∀ w, IsCadlag (y w)) (w : ℕ → Ω × ℝ) (f : DLoc) (r : ℝ) (n : ℕ) : Path :=
  fun t => agedFiniteWindow β n (backwardWindowMarks y w n) f r
    (t - backwardWindowCut β hy w r n)

theorem absoluteBackwardWindow_eq_dilation {Ω : Type*} (β : ℝ) {y : Ω → Path}
    (hy : ∀ w, IsCadlag (y w)) (w : ℕ → Ω × ℝ) (f : DLoc) (r : ℝ) (n : ℕ) :
    absoluteBackwardWindow β hy w f r n = fun t =>
      Real.exp (-r) * absoluteBackwardWindow β hy w f 0 n ((Real.exp (β * r)).toNNReal * t) := by
  funext t
  let v := (Real.exp (β * r)).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (Real.exp_pos _)
  unfold absoluteBackwardWindow
  rw [agedFiniteWindow_eq_dilation β n (backwardWindowMarks y w n) f r,
    backwardWindowCut_eq_dilation β hy w r n, mul_tsub, mul_div_cancel₀ _ hv.ne']

theorem ae_continuousAt_absoluteBackwardWindow {Ω : Type*} {β : ℝ} (hβ : 0 < β)
    {y : Ω → Path} (hy : ∀ w, IsCadlag (y w)) (w : ℕ → Ω × ℝ) (f : DLoc)
    (hf : lampertiTotal (-β) f.1 ⊤ = ⊤) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ r ∂(volume : Measure ℝ), ContinuousAt (absoluteBackwardWindow β hy w f r n) t := by
  have hcad : IsCadlag (absoluteBackwardWindow β hy w f 0 n) :=
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone
      (isCadlag_canonicalFiniteWindow n (backwardWindowMarks y w n) f hf _)
      (continuous_id.sub continuous_const) (fun _ _ h => tsub_le_tsub_right h _)
  filter_upwards [ae_continuousAt_ageTime hcad hβ ht] with r hr
  rw [absoluteBackwardWindow_eq_dilation]
  have hc : ContinuousAt (fun s : ℝ≥0 => (Real.exp (β * r)).toNNReal * s) t :=
    (continuous_const.mul continuous_id).continuousAt
  exact continuousAt_const.mul (hr.comp hc)

end GrowthFragmentationMartingales.N17
