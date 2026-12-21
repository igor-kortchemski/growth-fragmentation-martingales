/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionLaplace

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

abbrev ReflectionHistory := ℝ≥0 × DLoc × ℝ

/-- The residual mother, kept constant from the first marked cut. -/
noncomputable def reflectionPrefixCell (h : ReflectionHistory) : Path :=
  cellProcess 0 1 h.2.1.1 ⊤

/-- Birth times of the continuing mother, her marked daughter, and the
ordinary pre-cut daughters, in that order. -/
noncomputable def reflectionBirth (h : ReflectionHistory) : ℕ → ℝ≥0∞
  | 0 => h.1
  | 1 => h.1
  | j + 2 => negJumpTime (reflectionPrefixCell h) j

/-- At the marked split the residual size is allocated to the two
complementary branches. Ordinary daughters keep their pre-cut sizes. -/
noncomputable def reflectionSize (h : ReflectionHistory) : ℕ → ℝ
  | 0 => Real.exp (h.2.1.1 h.1) * Real.exp h.2.2
  | 1 => Real.exp (h.2.1.1 h.1) * (1 - Real.exp h.2.2)
  | j + 2 => negJumpSize (reflectionPrefixCell h) j

/-- The original mother is a terminal contribution when the observation
precedes the marked cut. -/
noncomputable def reflectionAtom (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory) : ℝ≥0∞ :=
  if t < h.1 then reflectionPower q (reflectionPrefixCell h t) else 0

noncomputable def reflectionAge (t : ℝ≥0) (h : ReflectionHistory) (i : ℕ) : ℝ≥0 :=
  t - (reflectionBirth h i).toNNReal

noncomputable def reflectionWeight (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory) (i : ℕ) : ℝ≥0∞ :=
  if reflectionBirth h i ≤ (t : ℝ≥0∞) then reflectionPower q (reflectionSize h i) else 0

theorem measurable_reflectionBirth (i : ℕ) : Measurable (fun h => reflectionBirth h i) := by
  rcases i with _ | _ | i
  · exact measurable_coe_nnreal_ennreal.comp measurable_fst
  · exact measurable_coe_nnreal_ennreal.comp measurable_fst
  · exact (measurable_ranked_cellProcess (x := fun _ : ReflectionHistory => 1)
      measurable_const measurable_snd.fst measurable_const 0 i).1

theorem measurable_reflectionSize (i : ℕ) : Measurable (fun h => reflectionSize h i) := by
  have hm : Measurable (fun h : ReflectionHistory => Real.exp (h.2.1.1 h.1)) :=
    (DLoc.measurable_eval₂.comp (measurable_snd.fst.prodMk measurable_fst)).exp
  rcases i with _ | _ | i
  · exact hm.mul measurable_snd.snd.exp
  · exact hm.mul (measurable_const.sub measurable_snd.snd.exp)
  · exact (measurable_ranked_cellProcess (x := fun _ : ReflectionHistory => 1)
      measurable_const measurable_snd.fst measurable_const 0 i).2

theorem measurable_reflectionAge (t : ℝ≥0) (i : ℕ) : Measurable (fun h => reflectionAge t h i) :=
  measurable_const.sub (measurable_reflectionBirth i).ennreal_toNNReal

theorem measurable_reflectionWeight (q : ℝ) (t : ℝ≥0) (i : ℕ) :
    Measurable (fun h => reflectionWeight q t h i) :=
  ((measurable_reflectionPower q).comp (measurable_reflectionSize i)).ite
    (measurableSet_le (measurable_reflectionBirth i) measurable_const) measurable_const

theorem measurable_reflectionAtom (q : ℝ) (t : ℝ≥0) :
    Measurable (reflectionAtom q t) :=
  ((measurable_reflectionPower q).comp
    (measurable_cellProcess_eval (x := fun _ : ReflectionHistory => 1)
      measurable_const measurable_snd.fst measurable_const measurable_const 0)).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem reflectionAge_le (t : ℝ≥0) (h : ReflectionHistory) (i : ℕ) :
    reflectionAge t h i ≤ t := tsub_le_self

/-- Independent unit populations issued from the cut history, with the
terminal mother contribution added when the cut still lies ahead. -/
noncomputable def reflectionCutMass (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory)
    (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  reflectionAtom q t h +
    ∑' i, reflectionWeight q t h i * reflectionMass q 1 (reflectionAge t h i) (D i)

theorem measurable_reflectionCutMass (q : ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (reflectionCutMass q t)) :=
  ((measurable_reflectionAtom q t).comp measurable_fst).add
    (Measurable.tsum fun i => ((measurable_reflectionWeight q t i).comp measurable_fst).mul
      ((measurable_reflectionMass q).comp (measurable_const.prodMk
        (((measurable_reflectionAge t i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))))

/-- Conditional mean over the continuing populations. -/
theorem lintegral_reflectionCutMass (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1)
    (t : ℝ≥0) (h : ReflectionHistory) :
    (∫⁻ D, reflectionCutMass q t h D ∂Measure.infinitePi (fun _ => ν)) =
      reflectionAtom q t h + ∑' i, reflectionWeight q t h i := by
  have hm (i : ℕ) : Measurable (fun D : ℕ → DrivingArray =>
      reflectionWeight q t h i * reflectionMass q 1 (reflectionAge t h i) (D i)) :=
    ((measurable_reflectionMass q).comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_pi_apply i)))).const_mul _
  unfold reflectionCutMass
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_reflectionBranchSum ν q hν (reflectionAge t h) (reflectionWeight q t h)]

/-- Reflect the logarithmic mark while retaining the time and residual path. -/
noncomputable def reflectHistory (h : ReflectionHistory) : ReflectionHistory :=
  (h.1, h.2.1, jumpMap h.2.2)

theorem measurable_reflectHistory : Measurable reflectHistory :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_jumpMap.comp measurable_snd.snd))

/-- The measured age, stopped residual driver, and first mark. -/
noncomputable def cutHistory (r : ℝ) (p : SpinePoint) : ReflectionHistory :=
  (firstSwitch r p.2.1, driverPrefix (firstSwitch r p.2.1) p.1.1, p.2.2 0)

theorem measurable_cutHistory (r : ℝ) : Measurable (cutHistory r) := by
  have ha : Measurable (fun p : SpinePoint => firstSwitch r p.2.1) :=
    (measurable_firstSwitch r).comp measurable_snd.fst
  exact ha.prodMk ((measurable_motherPrefix.comp (ha.prodMk measurable_fst)).prodMk
    ((measurable_pi_apply 0).comp measurable_snd.snd))

theorem reflectionPrefixCell_cutHistory (r : ℝ) (p : SpinePoint) (t : ℝ≥0) :
    reflectionPrefixCell (cutHistory r p) t =
      cellProcess 0 1 p.1.1.1 ⊤ (min t (firstSwitch r p.2.1)) := by
  unfold reflectionPrefixCell cutHistory
  dsimp only
  rw [homogeneous_cellProcess (driverPrefix _ _).2 zero_lt_one,
    homogeneous_cellProcess p.1.1.2 zero_lt_one, driverPrefix.eq_def, BGW.StableTrees.stopLoc.eq_def]

theorem reflectionAtom_reflect (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory) :
    reflectionAtom q t (reflectHistory h) = reflectionAtom q t h := by
  unfold reflectionAtom reflectionPrefixCell reflectHistory
  rfl

theorem reflectionAge_reflect (t : ℝ≥0) (h : ReflectionHistory) (i : ℕ) :
    reflectionAge t (reflectHistory h) i = reflectionAge t h (Equiv.swap 0 1 i) := by
  rcases i with _ | _ | i
  · simp [reflectionAge, reflectionBirth, reflectHistory]
  · simp [reflectionAge, reflectionBirth, reflectHistory]
  · have hs : Equiv.swap (0 : ℕ) 1 (i + 2) = i + 2 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [hs]
    unfold reflectionAge reflectionBirth reflectHistory
    rfl

theorem reflectionWeight_reflect (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory) (hy : h.2.2 < 0)
    (i : ℕ) :
    reflectionWeight q t (reflectHistory h) i = reflectionWeight q t h (Equiv.swap 0 1 i) := by
  have he := firstReflection_swap_ratios (z := Real.exp (h.2.1.1 h.1)) hy
  rcases i with _ | _ | i
  · simp only [Equiv.swap_apply_left, reflectionWeight, reflectionBirth, reflectionSize, reflectHistory]
    rw [show Real.exp (h.2.1.1 h.1) * Real.exp (jumpMap h.2.2) = _ from congrArg Prod.fst he]
    rfl
  · simp only [Equiv.swap_apply_right, reflectionWeight, reflectionBirth, reflectionSize, reflectHistory]
    rw [show Real.exp (h.2.1.1 h.1) * (1 - Real.exp (jumpMap h.2.2)) = _ from congrArg Prod.snd he]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rfl

/-- The two marked branches can exchange their independent rows without
changing the observable law of the population power. -/
theorem lintegral_reflectionCutMass_reflect (ν : Measure DrivingArray)
    [IsProbabilityMeasure ν] (q : ℝ) (t : ℝ≥0) (k : ReflectionHistory)
    (hy : k.2.2 < 0) {H : ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ D, H (reflectionCutMass q t (reflectHistory k) D) ∂Measure.infinitePi (fun _ => ν)) =
      ∫⁻ D, H (reflectionCutMass q t k D) ∂Measure.infinitePi (fun _ => ν) := by
  let e := Equiv.swap (0 : ℕ) 1
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  let R (D : ℕ → DrivingArray) := D ∘ e
  have hr : Measurable R := Measurable.of_eval (fun i => measurable_pi_apply (e i))
  have hmap : N.map R = N := Measure.map_infinitePi_infinitePi_of_inj e.injective
  let F (D : ℕ → DrivingArray) := H (reflectionCutMass q t k D)
  have hF : Measurable F := hH.comp
    ((measurable_reflectionCutMass q t).comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ D, F (R D) ∂N := by
      apply lintegral_congr
      intro D
      apply congrArg H
      rw [reflectionCutMass, reflectionCutMass, reflectionAtom_reflect]
      congr 1
      rw [← e.tsum_eq (fun i => reflectionWeight q t k i *
        reflectionMass q 1 (reflectionAge t k i) (R D i))]
      apply tsum_congr
      intro i
      rw [reflectionAge_reflect, reflectionWeight_reflect q t k hy]
      simp only [R, Function.comp_apply, e, Equiv.swap_apply_self]
    _ = _ := by
      rw [← lintegral_map hF hr, hmap]

end GrowthFragmentationMartingales.C67
