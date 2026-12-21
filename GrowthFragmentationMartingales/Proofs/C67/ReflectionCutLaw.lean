/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionReassembly

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

theorem measurable_cutAssemblyMass (q : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ReflectionHistory × KilledDriver ×
      (DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray)) =>
      cutAssemblyMass q t p.1 p.2.1 p.2.2) := by
  let E := ReflectionHistory × KilledDriver × (DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray))
  have hk : Measurable (fun p : E => p.1) := measurable_fst
  have hd : Measurable (fun p : E => p.2.1) := measurable_snd.fst
  have hOldRow : Measurable (fun p : E => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have hMarkRow : Measurable (fun p : E => p.2.2.1) := measurable_snd.snd.fst
  have hFutureRow : Measurable (fun p : E => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have ho : Measurable (fun p : E => reflectionOrdinaryMass q t p.1 p.2.2.2.1) :=
    measurable_reflectionOrdinaryMass_param q t hk hOldRow
  have ha : Measurable (fun p : E => t - p.1.1) := measurable_const.sub hk.fst
  have hFuture : Measurable (fun p : E =>
      rootAssemblyMass q (reflectionSize p.1 0) (t - p.1.1) p.2.1 p.2.2.2.2) :=
    measurable_rootAssemblyMass_param q ((measurable_reflectionSize 0).comp hk) ha hd hFutureRow
  have hMark : Measurable (fun p : E =>
      reflectionMass q (reflectionSize p.1 1) (t - p.1.1) p.2.2.1) :=
    measurable_reflectionMass_param q ((measurable_reflectionSize 1).comp hk) ha hMarkRow
  have hAtom : Measurable (fun p : E => reflectionAtom q t p.1) :=
    (measurable_reflectionAtom q t).comp hk
  unfold cutAssemblyMass
  exact (hAtom.add ho).ite (measurableSet_lt measurable_const hk.fst) ((hFuture.add ho).add hMark)

/-- With the marked sample fixed, split the independent daughter array
at the marked time and read the full population power from the new rows. -/
theorem lintegral_cutAssemblyMass {r : ℝ} (hr : 0 < r) (p : SpinePoint)
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (ha : 0 < firstSwitch r p.2.1)
    (hn : Function.leftLim p.1.1.1 (firstSwitch r p.2.1) = p.1.1.1 (firstSwitch r p.2.1))
    (hm : p.2.2 0 < 0) {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (motherPath 0 1 (markedRoot hr p)) q ⊤ ≠ ⊤)
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν] (t : ℝ≥0)
    {H : ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    let N := Measure.infinitePi (fun _ : ℕ => ν)
    (∫⁻ D, H (rootAssemblyMass q 1 t (markedRoot hr p) D) ∂N) =
      ∫⁻ D, H (cutAssemblyMass q t (cutHistory r p) (markedRoot hr (spineTail r p)) D)
        ∂ν.prod (N.prod N) := by
  intro N
  let a := firstSwitch r p.2.1
  let d := markedRoot hr p
  let d' := markedRoot hr (spineTail r p)
  let f := motherPath 0 1 d
  let k := cutHistory r p
  let g := reflectionPrefixCell k
  have hb : ∀ s, negJump g s = if s < a then negJump f s else 0 := by
    intro s
    have he : g = fun u => cellProcess 0 1 p.1.1.1 ⊤ (min u a) :=
      funext (reflectionPrefixCell_cutHistory r p)
    rw [he]
    exact negJump_preReflection hr hg ha hn zero_lt_one s
  have hpval : k.2.1.1 a = p.1.1.1 a := by
    change (driverPrefix a p.1.1).1 a = _
    rw [driverPrefix.eq_def, BGW.StableTrees.stopLoc.eq_def]
    simp
  have hs : (f a, negJump f a) = (reflectionSize k 0, reflectionSize k 1) := by
    have hh := homogeneous_firstReflection_split hr hg ha hn hm (x := 1) zero_lt_one
    dsimp only at hh
    change (f a, negJump f a) =
      (Real.exp (k.2.1.1 a) * Real.exp (p.2.2 0),
       Real.exp (k.2.1.1 a) * (1 - Real.exp (p.2.2 0)))
    rw [hpval]
    simpa only [a, f, d, markedRoot, motherPath, one_mul] using hh
  have hlive : 0 < f a := (congrArg Prod.fst hs).trans_gt (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hj : 0 < negJump f a := (congrArg Prod.snd hs).trans_gt
    (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hm)))
  have hmeas : Measurable (H ∘ measurePopulationPower q) := hH.comp (measurable_measurePopulationPower q)
  have hold (D : ℕ → DrivingArray) :
      measurePopulationPower q (Measure.sum fun j : ℕ =>
        daughterContribution 0 (negJumpTime g j) (negJumpSize g j) (D j) t) =
        reflectionOrdinaryMass q t k D := by
    rw [measurePopulationPower_sum, reflectionOrdinaryMass]
    apply tsum_congr
    intro j
    exact measurePopulationPower_daughterContribution q _ _ _ _
  have hcut : restartedMother 0 1 a d = motherPath 0 (reflectionSize k 0) d' := by
    have hh := restartedMother_firstReflection hr hg 1
    dsimp only at hh
    rw [show reflectionSize k 0 = f a from (congrArg Prod.fst hs).symm]
    exact hh
  by_cases ht : t < a
  · have hf : f t = g t := by
      change cellProcess 0 1 (spineDriver hr p).1 ⊤ t = reflectionPrefixCell (cutHistory r p) t
      rw [reflectionPrefixCell_cutHistory, min_eq_left ht.le,
        homogeneous_cellProcess (spineDriver hr p).2 zero_lt_one,
        homogeneous_cellProcess p.1.1.2 zero_lt_one, spineDriver_before_first hr hg ht]
    have hbefore := lintegral_assemble_before_reflection hq hfin ht hb hj hf ν hmeas
    change (∫⁻ D, H (rootAssemblyMass q 1 t d D) ∂N) = _ at hbefore
    rw [hbefore]
    have hpoint (D : ℕ → DrivingArray) :
        (H ∘ measurePopulationPower q)
          (assemblePopulation 0 (negJumpTime g) (negJumpSize g) D (g t) t) =
        H (reflectionAtom q t k + reflectionOrdinaryMass q t k D) := by
      change H (measurePopulationPower q _) = _
      rw [assemblePopulation, measurePopulationPower_add, measurePopulationPower_rootAtom,
        hold, reflectionAtom, ite_eq_left (show t < k.1 from ht)]
    let B (D : ℕ → DrivingArray) := H (reflectionAtom q t k + reflectionOrdinaryMass q t k D)
    have hbo : Measurable (reflectionOrdinaryMass q t k) :=
      measurable_reflectionOrdinaryMass_param q t measurable_const measurable_id
    have hB : Measurable B := hH.comp (hbo.const_add (reflectionAtom q t k))
    have he (D : DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray)) :
        H (cutAssemblyMass q t k d' D) = B D.2.1 := by rw [cutAssemblyMass, ite_eq_left (show t < k.1 from ht)]
    have hMP : MeasurePreserving
        (fun D : DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray) => D.2.1)
        (ν.prod (N.prod N)) N :=
      (measurePreserving_fst (μ := N) (ν := N)).comp
        (measurePreserving_snd (μ := ν) (ν := N.prod N))
    calc
      _ = ∫⁻ D, B D ∂N := lintegral_congr hpoint
      _ = ∫⁻ D, B D.2.1 ∂ν.prod (N.prod N) := (hMP.lintegral_comp hB).symm
      _ = _ := lintegral_congr fun D => (he D).symm
  · have hat : a ≤ t := le_of_not_gt ht
    let s := t - a
    have ht' : a + s = t := add_tsub_cancel_of_le hat
    have hafter := lintegral_assemble_after_reflection zero_lt_one hq d hlive hfin g hb hj ν s hmeas
    dsimp only at hafter
    rw [hcut, ht'] at hafter
    change (∫⁻ D, H (rootAssemblyMass q 1 t d D) ∂N) = _ at hafter
    rw [hafter]
    let F (A : Option CutDaughter → DrivingArray) :=
      H (rootAssemblyMass q (reflectionSize k 0) s d' (fun j => A (some (.inr j))) +
        reflectionOrdinaryMass q t k (fun j => A (some (.inl j))) +
        reflectionMass q (reflectionSize k 1) s (A none))
    have hmA (i : Option CutDaughter) :
        Measurable (fun A : Option CutDaughter → DrivingArray => A i) := measurable_pi_apply i
    have hnext : Measurable (fun A : Option CutDaughter → DrivingArray =>
        rootAssemblyMass q (reflectionSize k 0) s d' (fun j => A (some (.inr j)))) :=
      measurable_rootAssemblyMass_param q measurable_const measurable_const measurable_const
        (Measurable.of_eval fun j => hmA (some (.inr j)))
    have hold' : Measurable (fun A : Option CutDaughter → DrivingArray =>
        reflectionOrdinaryMass q t k (fun j => A (some (.inl j)))) :=
      measurable_reflectionOrdinaryMass_param q t measurable_const
        (Measurable.of_eval fun j => hmA (some (.inl j)))
    have hnew : Measurable (fun A : Option CutDaughter → DrivingArray =>
        reflectionMass q (reflectionSize k 1) s (A none)) :=
      measurable_reflectionMass_param q measurable_const measurable_const (hmA none)
    have hF : Measurable F := hH.comp ((hnext.add hold').add hnew)
    have hpoint (A : Option CutDaughter → DrivingArray) :
        (H ∘ measurePopulationPower q)
          (assemblePopulation 0 (negJumpTime (motherPath 0 (reflectionSize k 0) d'))
            (negJumpSize (motherPath 0 (reflectionSize k 0) d')) (fun j => A (some (.inr j)))
            (motherPath 0 (reflectionSize k 0) d' s) s +
           (Measure.sum fun j : ℕ => daughterContribution 0
              (negJumpTime g j) (negJumpSize g j) (A (some (.inl j))) t) +
            daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (A none) t) = F A := by
      change H (measurePopulationPower q _) = _
      rw [measurePopulationPower_add, measurePopulationPower_add, hold,
        measurePopulationPower_daughterContribution, ite_eq_left (ENNReal.coe_le_coe.mpr hat),
        ENNReal.toNNReal_coe, show negJump f a = reflectionSize k 1 from congrArg Prod.snd hs,
        ← reflectionMass_scale]
      rfl
    let E := DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray)
    let R (D : E) (i : Option CutDaughter) := i.elim D.1 (Sum.elim D.2.1 D.2.2)
    have hMP : MeasurePreserving R (ν.prod (N.prod N)) (Measure.infinitePi fun _ => ν) :=
      measurePreserving_reflectionRows ν
    have hfinal (D : E) : F (R D) = H (cutAssemblyMass q t k d' D) := by
      rw [cutAssemblyMass, ite_eq_right (show ¬ t < k.1 from ht)]
      rfl
    calc
      _ = ∫⁻ A, F A ∂Measure.infinitePi (fun _ => ν) := lintegral_congr hpoint
      _ = ∫⁻ D, F (R D) ∂ν.prod (N.prod N) := (hMP.lintegral_comp hF).symm
      _ = _ := lintegral_congr hfinal

end GrowthFragmentationMartingales.C67
