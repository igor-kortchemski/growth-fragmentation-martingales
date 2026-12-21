/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.RawWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.TriggerStream
public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardData

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

abbrev PositiveMass := Ioi (0 : ℝ)

/-- Measurable evaluations on raw marks, with their values on càdlàg paths. -/
structure WindowEvaluations (α : ℝ) where
  time : Path × (ℝ × ℝ≥0) → ℝ≥0
  value : Path × (PositiveMass × ℝ≥0) → ℝ
  measurable_time : Measurable time
  measurable_value : Measurable value
  time_eq : ∀ (f : DLoc) x t, time (f.1, (x, t)) = N5.eventTime α x f.1 t
  value_eq : ∀ (f : DLoc) (x : PositiveMass) t,
    value (f.1, (x, t)) = cellProcess α x f.1 ⊤ t

theorem windowEvaluations_nonempty (α : ℝ) : Nonempty (WindowEvaluations α) := by
  obtain ⟨T, hmT, hT⟩ := exists_measurable_rawPath_eventTime α
  obtain ⟨V, hmV, hV⟩ := exists_measurable_rawPath_cellProcess α
  exact ⟨⟨T, V, hmT, hmV, hT, hV⟩⟩

@[expose] noncomputable def nextMass (m : CycleMark) (x : PositiveMass) : PositiveMass :=
  ⟨x.1 * Real.exp (markTerminalValue m), mul_pos x.2 (Real.exp_pos _)⟩

/-- Concatenate the complete marks in chronological order, then run the
central driver. Each boundary uses the value of the next segment. -/
@[expose] noncomputable def finiteWindow {α : ℝ} (E : WindowEvaluations α) :
    (n : ℕ) → CycleTuple CycleMark n × (DLoc × (PositiveMass × ℝ≥0)) → ℝ
  | 0 => fun p => E.value (p.2.1.1, p.2.2)
  | n + 1 => fun p =>
      let m := p.1.1
      let x := p.2.2.1
      let t := p.2.2.2
      let u := E.time (m.2.2, (x, m.2.1.toNNReal))
      if t < u then E.value (m.2.2, (x, t))
      else finiteWindow E n (p.1.2, (p.2.1, (nextMass m x, t - u)))

theorem measurable_finiteWindow {α : ℝ} (E : WindowEvaluations α) (n : ℕ) :
    Measurable (finiteWindow E n) := by
  induction n with
  | zero =>
      exact E.measurable_value.comp (((measurable_pi_iff.mpr DLoc.measurable_eval).comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  | succ n ih =>
      let A := (CycleMark × CycleTuple CycleMark n) × (DLoc × (PositiveMass × ℝ≥0))
      let m (p : A) := p.1.1
      let x (p : A) := p.2.2.1
      let t (p : A) := p.2.2.2
      let u (p : A) := E.time ((m p).2.2, (x p, (m p).2.1.toNNReal))
      have hm : Measurable m := measurable_fst.comp measurable_fst
      have hx : Measurable x := measurable_fst.comp (measurable_snd.comp measurable_snd)
      have ht : Measurable t := measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hp : Measurable (fun p => (m p).2.2) := (measurable_snd.comp measurable_snd).comp hm
      have hu : Measurable u := E.measurable_time.comp (hp.prodMk
        ((measurable_subtype_coe.comp hx).prodMk (ENNReal.measurable_toNNReal.comp
          ((measurable_fst.comp measurable_snd).comp hm))))
      have hnext : Measurable (fun p => nextMass (m p) (x p)) :=
        ((measurable_subtype_coe.comp hx).mul
          (measurable_markTerminalValue.comp hm).exp).subtype_mk
      change Measurable (fun p : A => if t p < u p then E.value ((m p).2.2, (x p, t p))
        else finiteWindow E n (p.1.2, (p.2.1, (nextMass (m p) (x p), t p - u p))))
      exact (E.measurable_value.comp (hp.prodMk (hx.prodMk ht))).ite
        (measurableSet_lt ht hu) (ih.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (hnext.prodMk (ht.sub hu)))))

/-- The window read from a stream prefix is exactly the original cell run
from the beginning of that prefix. -/
theorem finiteWindow_splitDriverStreamPrefix {α : ℝ} (E : WindowEvaluations α)
    (n : ℕ) (p : DLoc × (ℕ → ℝ)) (x : PositiveMass) (t : ℝ≥0) :
    let v := splitDriverStreamPrefix n p
    finiteWindow E n (v.1, (v.2.1, (x, t))) = cellProcess α x p.1.1 ⊤ t := by
  induction n generalizing p x t with
  | zero => exact E.value_eq p.1 x t
  | succ n ih =>
      let a := p.2 0
      let T := (upperPassage a p.1.1).toNNReal
      let u := N5.eventTime α x p.1.1 T
      let m := passageMark a p.1.1
      let q := (splitDriverStream p).2
      let v := splitDriverStreamPrefix n q
      have htime : E.time (m.2.2, (x, T)) = u :=
        (E.time_eq (N5.driverPrefix T p.1) x T).trans (eventTime_passageMark α x p.1 a)
      change (if t < E.time (m.2.2, (x, T)) then E.value (m.2.2, (x, t))
        else finiteWindow E n (v.1, (v.2.1, (nextMass m x, t - E.time (m.2.2, (x, T)))))) = _
      rw [htime]
      by_cases ht : t < u
      · rw [ite_eq_left ht]
        exact (E.value_eq (N5.driverPrefix T p.1) x t).trans
          (cellProcess_eq_passageMark_before_cut x.2 p.1 a ht).symm
      · rw [ite_eq_right ht, ih q (nextMass m x) (t - u)]
        have hr := cellProcess_restart_splitDriverCycle (α := α) x.2 (p.1, a) (t - u)
        change cellProcess α x p.1.1 ⊤ (u + (t - u)) =
          cellProcess α (nextMass m x) q.1.1 ⊤ (t - u) at hr
        rw [add_tsub_cancel_of_le (le_of_not_gt ht)] at hr
        exact hr.symm


/-- Reverse the first `n` backward draws into chronological order. -/
@[expose] noncomputable def backwardWindowMarks {Ω : Type*} (y : Ω → Path)
    (w : ℕ → Ω × ℝ) : (n : ℕ) → CycleTuple CycleMark n
  | 0 => PUnit.unit
  | n + 1 => (passageMark (w n).2 (y (w n).1), backwardWindowMarks y w n)

/-- Mass at the left endpoint of the truncation retaining `n` backward cycles. -/
@[expose] noncomputable def backwardWindowMass {Ω : Type*} (y : Ω → Path)
    (w : ℕ → Ω × ℝ) (r : ℝ) (n : ℕ) : PositiveMass :=
  ⟨Real.exp (-r - ∑ i ∈ Finset.range n, cycleHeight y (w i)), Real.exp_pos _⟩

private theorem nextMass_backwardWindowMass {Ω : Type*} (y : Ω → Path)
    (w : ℕ → Ω × ℝ) (r : ℝ) (n : ℕ) :
    nextMass (passageMark (w n).2 (y (w n).1)) (backwardWindowMass y w r (n + 1)) =
      backwardWindowMass y w r n := by
  apply Subtype.ext
  change Real.exp _ * Real.exp (markTerminalValue (passageMark (w n).2 (y (w n).1))) = _
  rw [markTerminalValue_passageMark, ← Real.exp_add]
  change Real.exp (-r - (∑ i ∈ Finset.range (n + 1), cycleHeight y (w i)) +
    cycleHeight y (w n)) = Real.exp (-r - ∑ i ∈ Finset.range n, cycleHeight y (w i))
  rw [Finset.sum_range_succ]
  congr 1
  ring

/-- The equilibrium backward truncation and the finite measurable window
agree when their times are measured from the first retained cut. -/
theorem finiteWindow_backwardTruncation {α : ℝ} (E : WindowEvaluations α)
    {Ω : Type*} {y : Ω → Path} (hy : ∀ w, IsCadlag (y w))
    (w : ℕ → Ω × ℝ) (r : ℝ) (f : DLoc)
    (hs : (∑' n, (physicalCycleDuration α (backwardInitialMass y w r)
      (fun i => (⟨y (w i).1, hy (w i).1⟩ : DLoc)) (fun i => (w i).2) n : ℝ≥0∞)) < ⊤)
    (n : ℕ) (t : ℝ≥0) :
    let x := backwardInitialMass y w r
    let Y (i : ℕ) : DLoc := ⟨y (w i).1, hy (w i).1⟩
    let a (i : ℕ) := (w i).2
    let τ := pastClockCut (physicalCycleDuration α x Y a)
    let S := physicalCycleSegments α x Y a (Real.exp (-r)) f
    finiteWindow E n (backwardWindowMarks y w n, (f, (backwardWindowMass y w r n, t))) =
      cycleTails τ S n (τ n + t) := by
  dsimp only
  let x := backwardInitialMass y w r
  let Y (i : ℕ) : DLoc := ⟨y (w i).1, hy (w i).1⟩
  let a (i : ℕ) := (w i).2
  let d := physicalCycleDuration α x Y a
  let τ := pastClockCut d
  let S := physicalCycleSegments α x Y a (Real.exp (-r)) f
  change _ = cycleTails τ S n (τ n + t)
  induction n generalizing t with
  | zero =>
      rw [cycleTails]
      change E.value (f.1, (backwardWindowMass y w r 0, t)) =
        cellProcess α (Real.exp (-r)) f.1 ⊤ (τ 0 + t - τ 0)
      rw [E.value_eq, add_tsub_cancel_left]
      simp [backwardWindowMass]
  | succ n ih =>
      let m := passageMark (a n) (Y n).1
      let T := (upperPassage (a n) (Y n).1).toNNReal
      let X := backwardWindowMass y w r (n + 1)
      have hd : E.time (m.2.2, (X, T)) = d n :=
        (E.time_eq (N5.driverPrefix T (Y n)) X T).trans (eventTime_passageMark α X (Y n) (a n))
      have hnext : nextMass m X = backwardWindowMass y w r n :=
        nextMass_backwardWindowMass y w r n
      have hτ : τ n = d n + τ (n + 1) := pastClockCut_eq_add hs n
      have he : τ (n + 1) + t < τ n ↔ t < d n := by rw [hτ, add_comm (d n)]; simp
      have hsub : τ (n + 1) + t - τ n = t - d n := by
        rw [hτ, add_comm (d n), add_tsub_add_eq_tsub_left]
      change (if t < E.time (m.2.2, (X, T)) then E.value (m.2.2, (X, t))
        else finiteWindow E n (backwardWindowMarks y w n,
          (f, (nextMass m X, t - E.time (m.2.2, (X, T)))))) = _
      rw [hd, hnext, cycleTails, prependCycle]
      by_cases ht : t < d n
      · rw [ite_eq_left ht, ite_eq_left (he.mpr ht)]
        change E.value (m.2.2, (X, t)) =
          cellProcess α (X : ℝ) (Y n).1 ⊤ (τ (n + 1) + t - τ (n + 1))
        rw [add_tsub_cancel_left]
        exact (E.value_eq (N5.driverPrefix T (Y n)) X t).trans
          (cellProcess_eq_passageMark_before_cut X.2 (Y n) (a n) ht).symm
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (he.mp h)), ih]
        congr 1
        rw [hτ, add_comm (d n) (τ (n + 1)), add_assoc,
          add_tsub_cancel_of_le (le_of_not_gt ht)]

end GrowthFragmentationMartingales.N17
