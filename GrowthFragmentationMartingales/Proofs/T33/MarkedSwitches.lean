/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SwitchClock
public import GrowthFragmentationMartingales.Proofs.T33.ConditionalIncrements
public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod

namespace GrowthFragmentationMartingales.N13

/-- The gap and mark sequences are sampled independently. -/
noncomputable def markedSwitchLaw (J : ProbabilityMeasure ℝ) :
    Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (gapLaw : Measure _).prod (RealWalk.iidLaw J : Measure _)

instance (J : ProbabilityMeasure ℝ) : IsProbabilityMeasure (markedSwitchLaw J) := by
  unfold markedSwitchLaw
  infer_instance

/-- The compound Poisson path together with its counting process. -/
noncomputable def markedSwitchPath (rate : ℝ) (p : (ℕ → ℝ) × (ℕ → ℝ)) (t : ℝ≥0) : ℝ × ℝ :=
  let n := switchCount rate p.1 t
  (RealWalk.partialSum p.2 n, n)

theorem measurable_markedSwitchPath (rate : ℝ) :
    Measurable (fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ≥0 => markedSwitchPath rate p.1 p.2) := by
  have hn : Measurable (fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ≥0 => switchCount rate p.1.1 p.2) :=
    (measurable_switchCount rate).comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable (fun p : (ℕ → ℝ) × ℕ => RealWalk.partialSum p.1 p.2) :=
    measurable_from_prod_countable_left RealWalk.measurable_partialSum
  exact (hm.comp (measurable_fst.snd.prodMk hn)).prodMk
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn)

theorem markedSwitchPath_zero (rate : ℝ) (p : (ℕ → ℝ) × (ℕ → ℝ)) :
    markedSwitchPath rate p 0 = 0 := by
  simp [markedSwitchPath, switchCount_zero, RealWalk.partialSum]

theorem isCadlag_markedSwitchPath {rate : ℝ} (hr : 0 < rate) (p : (ℕ → ℝ) × (ℕ → ℝ)) :
    IsCadlag (markedSwitchPath rate p) :=
  isCadlag_switchCount_comp hr p.1 (fun n => (RealWalk.partialSum p.2 n, (n : ℝ)))

theorem markedSwitchPath_increment {rate : ℝ} (hr : 0 ≤ rate)
    (p : (ℕ → ℝ) × (ℕ → ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    markedSwitchPath rate p t - markedSwitchPath rate p s =
      let a := switchCount rate p.1 s
      let k := switchCount rate p.1 t - a
      (RealWalk.blockSum p.2 a k, (k : ℝ)) := by
  let a := switchCount rate p.1 s
  let b := switchCount rate p.1 t
  have hab : a ≤ b := monotone_switchCount hr p.1 hst
  have hsum : a + (b - a) = b := by omega
  change (RealWalk.partialSum p.2 b - RealWalk.partialSum p.2 a, (b : ℝ) - a) = _
  rw [← Nat.cast_sub hab]
  congr 1
  rw [← hsum, RealWalk.partialSum_add, add_sub_cancel_left]

private theorem iIndepFun_switchCount_natIncrements {rate : ℝ} (hr : 0 ≤ rate)
    {l : ℕ} (t : Fin (l + 1) → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun (i : Fin l) g => switchCount rate g (t i.succ) -
      switchCount rate g (t i.castSucc)) (gapLaw : Measure _) := by
  refine ((hasIndepIncrements_switchCount hr l t ht).comp (fun (_ : Fin l) (x : ℝ) => ⌊x⌋₊)
    (fun _ => Nat.measurable_floor)).congr (fun i => ae_of_all _ fun g => ?_)
  change ⌊(switchCount rate g (t i.succ) : ℝ) - (switchCount rate g (t i.castSucc) : ℝ)⌋₊ = _
  rw [← Nat.cast_sub (monotone_switchCount hr g (ht (Fin.castSucc_le_succ i))), Nat.floor_natCast]

private theorem markedSwitch_sectionLaw {rate : ℝ} (hr : 0 ≤ rate)
    (J : ProbabilityMeasure ℝ) (g : ℕ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    let k := switchCount rate g t - switchCount rate g s
    (RealWalk.iidLaw J : Measure _)
        ((fun m => markedSwitchPath rate (g, m) t - markedSwitchPath rate (g, m) s) ⁻¹' S) =
      (RealWalk.sumLaw J k : Measure ℝ) ((fun x => (x, (k : ℝ))) ⁻¹' S) := by
  dsimp only
  let a := switchCount rate g s
  let k := switchCount rate g t - a
  let f (z : ℝ) := (z, (k : ℝ))
  have hm : Measurable f := measurable_id.prodMk measurable_const
  have he (m : ℕ → ℝ) : markedSwitchPath rate (g, m) t - markedSwitchPath rate (g, m) s =
      f (RealWalk.blockSum m a k) := markedSwitchPath_increment hr (g, m) hst
  change _ = (RealWalk.sumLaw J k : Measure ℝ) (f ⁻¹' S)
  simp_rw [he]
  exact (Measure.map_apply (RealWalk.measurable_blockSum a k) (hm hS)).symm.trans
    (congrArg (fun M => M (f ⁻¹' S)) (RealWalk.iidLaw_map_blockSum J a k))

private theorem iIndepFun_markedSwitch_sections {rate : ℝ} (hr : 0 ≤ rate)
    (J : ProbabilityMeasure ℝ) (g : ℕ → ℝ) {l : ℕ} (t : Fin (l + 1) → ℝ≥0)
    (ht : Monotone t) :
    iIndepFun (fun (i : Fin l) m => markedSwitchPath rate (g, m) (t i.succ) -
      markedSwitchPath rate (g, m) (t i.castSucc)) (RealWalk.iidLaw J : Measure _) := by
  let a (i : Fin l) := switchCount rate g (t i.castSucc)
  let b (i : Fin l) := switchCount rate g (t i.succ)
  let k (i : Fin l) := b i - a i
  have hdisj (i j : Fin l) (hij : i < j) : a i + k i ≤ a j := by
    have hh : a i ≤ b i := monotone_switchCount hr g (ht (Fin.castSucc_le_succ i))
    rw [show a i + k i = b i from Nat.add_sub_of_le hh]
    exact monotone_switchCount hr g (ht (show i.succ ≤ j.castSucc from hij))
  have hi := (RealWalk.iIndepFun_blockSum J a k hdisj).comp
    (fun i x => (x, (k i : ℝ))) (fun _ => measurable_id.prodMk measurable_const)
  exact hi.congr (fun i => ae_of_all _ fun m =>
    (markedSwitchPath_increment hr (g, m) (ht (Fin.castSucc_le_succ i))).symm)

set_option maxHeartbeats 650000 in
/-- Marked increments over disjoint time intervals are independent. Conditionally
on the clock, the mark displacements are disjoint blocks of the iid mark sequence. -/
theorem hasIndepIncrements_markedSwitchPath {rate : ℝ} (hr : 0 ≤ rate)
    (J : ProbabilityMeasure ℝ) :
    HasIndepIncrements (fun t p => markedSwitchPath rate p t) (markedSwitchLaw J) := by
  intro l t ht
  let Y (i : Fin l) (p : (ℕ → ℝ) × (ℕ → ℝ)) :=
    markedSwitchPath rate p (t i.succ) - markedSwitchPath rate p (t i.castSucc)
  let k (i : Fin l) (g : ℕ → ℝ) := switchCount rate g (t i.succ) - switchCount rate g (t i.castSucc)
  have hcount (s : ℝ≥0) : Measurable (fun g => switchCount rate g s) :=
    (measurable_switchCount rate).comp (measurable_id.prodMk measurable_const)
  have hk (i : Fin l) : Measurable (k i) := (hcount _).sub (hcount _)
  have hp (s : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => markedSwitchPath rate p s) :=
    (measurable_markedSwitchPath rate).comp (measurable_id.prodMk measurable_const)
  have hY (i : Fin l) : Measurable (Y i) := (hp _).sub (hp _)
  have hi : iIndepFun k (gapLaw : Measure _) := iIndepFun_switchCount_natIncrements hr t ht
  have hc (g : ℕ → ℝ) : iIndepFun (fun i m => Y i (g, m)) (RealWalk.iidLaw J : Measure _) :=
    iIndepFun_markedSwitch_sections hr J g t ht
  have hh (i : Fin l) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      ∃ f : ℕ → ℝ≥0∞, Measurable f ∧ ∀ g,
        (RealWalk.iidLaw J : Measure _) ((fun m => Y i (g, m)) ⁻¹' S) = f (k i g) :=
    ⟨fun n => (RealWalk.sumLaw J n : Measure ℝ) ((fun x => (x, (n : ℝ))) ⁻¹' S),
      measurable_of_countable _, fun g => markedSwitch_sectionLaw hr J g (ht (Fin.castSucc_le_succ i)) hS⟩
  exact iIndepFun_of_conditional_sections hk hi hY hc hh

end GrowthFragmentationMartingales.N13
