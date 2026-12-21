/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

theorem antitone_watchFreezeTime (f : Path) : Antitone (fun b => watchFreezeTime b f) := by
  intro a b hab
  unfold watchFreezeTime
  apply le_iInf
  intro t
  apply le_iInf
  intro ht
  exact watchFreezeTime_le_of_le (ht.trans hab)

/-- The freeze time in the original units is the normalized freeze
time times the physical time scale. -/
theorem watchFreezeTime_mul_scale (f : Path) (b : ℝ) {x d : ℝ≥0}
    (hx : 0 < x) (hd : 0 < d) :
    watchFreezeTime b (fun t => (x : ℝ) * f (t / d)) =
      (d : ℝ≥0∞) * watchFreezeTime (b / x) f := by
  let L := watchFreezeTime (b / x) f
  let R := watchFreezeTime b (fun t => (x : ℝ) * f (t / d))
  have hx' : 0 < (x : ℝ) := hx
  have hm (r : ℝ≥0) : (x : ℝ) * f (r / d) ≤ b ↔ f (r / d) ≤ b / x :=
    by rw [le_div_iff₀ hx', mul_comm (f (r / d))]
  apply le_antisymm
  · have H : R / (d : ℝ≥0∞) ≤ L := by
      unfold L watchFreezeTime
      apply le_iInf
      intro r
      apply le_iInf
      intro hr
      have hb : (x : ℝ) * f ((r * d) / d) ≤ b := by
        apply (hm (r * d)).mpr
        rwa [mul_div_cancel_right₀ _ hd.ne']
      have hR : R ≤ ((r * d : ℝ≥0) : ℝ≥0∞) := watchFreezeTime_le_of_le hb
      exact (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hd.ne') ENNReal.coe_ne_top).mpr
        (by simpa only [ENNReal.coe_mul] using hR)
    exact (ENNReal.div_le_iff' (ENNReal.coe_ne_zero.mpr hd.ne') ENNReal.coe_ne_top).mp H
  · unfold watchFreezeTime
    apply le_iInf
    intro r
    apply le_iInf
    intro hr
    have H : L ≤ ((r / d : ℝ≥0) : ℝ≥0∞) := watchFreezeTime_le_of_le ((hm r).mp hr)
    have H' : (d : ℝ≥0∞) * L ≤ (d : ℝ≥0∞) * ((r / d : ℝ≥0) : ℝ≥0∞) := by gcongr
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hd.ne'] at H'
    exact H'

/-- A possible freeze date of a fixed unit-size descendant, in the
original time units. The age `s` is the descendant's unit-size birth
time. -/
@[expose] noncomputable def scaledFreezeDate (β : ℝ) (b : ℝ≥0) (f : Path)
    (s x : ℝ≥0) : ℝ≥0∞ :=
  ((x ^ β : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) + watchFreezeTime ((b : ℝ) / x) f)

/-- At positive finite candidate dates, a larger restart mass delays
the freeze. The normalized cutoff decreases and the physical time
unit increases. -/
theorem scaledFreezeDate_lt (β : ℝ) (hβ : 0 < β) (b : ℝ≥0) (f : Path) (s : ℝ≥0)
    {x y : ℝ≥0} (hx : 0 < x) (hxy : x < y)
    (hpos : 0 < scaledFreezeDate β b f s x) (hfin : scaledFreezeDate β b f s y < ⊤) :
    scaledFreezeDate β b f s x < scaledFreezeDate β b f s y := by
  let F (z : ℝ≥0) : ℝ≥0∞ := (s : ℝ≥0∞) + watchFreezeTime ((b : ℝ) / z) f
  have hxy' : (x : ℝ) < y := hxy
  have hx' : 0 < (x : ℝ) := hx
  have hF : F x ≤ F y := by
    dsimp only [F]
    exact add_le_add_right (antitone_watchFreezeTime f (div_le_div_of_nonneg_left b.2 hx' hxy'.le)) _
  have hyβ : 0 < y ^ β := NNReal.rpow_pos (hx.trans hxy)
  have he : x ^ β < y ^ β := NNReal.rpow_lt_rpow hxy hβ
  have hFx : F x ≠ 0 := by
    intro h
    apply hpos.ne'
    change ((x ^ β : ℝ≥0) : ℝ≥0∞) * F x = 0
    rw [h, mul_zero]
  have hFy : F y ≠ ⊤ := by
    intro h
    apply hfin.ne
    change ((y ^ β : ℝ≥0) : ℝ≥0∞) * F y = ⊤
    rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hyβ.ne')]
  have hFx' : F x ≠ ⊤ := ne_of_lt (hF.trans_lt hFy.lt_top)
  have H : ((x ^ β : ℝ≥0) : ℝ≥0∞) * F x < ((y ^ β : ℝ≥0) : ℝ≥0∞) * F x :=
    (ENNReal.mul_lt_mul_iff_left hFx hFx').mpr (ENNReal.coe_lt_coe.mpr he)
  refine H.trans_le ?_
  change ((y ^ β : ℝ≥0) : ℝ≥0∞) * F x ≤ ((y ^ β : ℝ≥0) : ℝ≥0∞) * F y
  gcongr

/-- Holding the two unit-size driver paths fixed, two candidate freezes
at a positive finite date can coincide for at most one division of
the pre-split mass. Both thresholds are expressed in the original mass
units. -/
theorem subsingleton_splitMass_simultaneous_freeze
    (β : ℝ) (hβ : 0 < β) (b P : ℝ≥0) (f g : Path) (s t : ℝ≥0) :
    {x : ℝ≥0 | x ∈ Ioo 0 P ∧ 0 < scaledFreezeDate β b f s x ∧
      scaledFreezeDate β b f s x < ⊤ ∧
      scaledFreezeDate β b f s x = scaledFreezeDate β b g t (P - x)}.Subsingleton := by
  intro x hx y hy
  have H (a d : ℝ≥0) (ha : a ∈ Ioo 0 P) (hd : d ∈ Ioo 0 P)
      (ha₀ : 0 < scaledFreezeDate β b f s a) (hd₁ : scaledFreezeDate β b f s d < ⊤)
      (hea : scaledFreezeDate β b f s a = scaledFreezeDate β b g t (P - a))
      (hed : scaledFreezeDate β b f s d = scaledFreezeDate β b g t (P - d))
      (had : a < d) : False := by
    have H₁ := scaledFreezeDate_lt β hβ b f s ha.1 had ha₀ hd₁
    have H₂ := scaledFreezeDate_lt β hβ b g t (tsub_pos_of_lt hd.2)
      (tsub_lt_tsub_left_of_le hd.2.le had) (hed ▸ (ha₀.trans H₁))
      (hea ▸ (H₁.trans hd₁))
    exact H₁.not_gt (by rwa [← hed, ← hea] at H₂)
  rcases lt_trichotomy x y with h | h | h
  · exact (H x y hx.1 hy.1 hx.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2 h).elim
  · exact h
  · exact (H y x hy.1 hx.1 hy.2.1 hx.2.2.1 hy.2.2.2 hx.2.2.2 h).elim

/-- Freeze dates are measurable in the restart mass for a fixed unit
path, including infinite dates. -/
theorem measurable_scaledFreezeDate (β : ℝ) (hβ : 0 < β) (b : ℝ≥0) (f : Path) (s : ℝ≥0) :
    Measurable (scaledFreezeDate β b f s) := by
  have H : Continuous (fun x : ℝ≥0 => x ^ β) :=
    NNReal.continuous_rpow_const hβ.le
  exact (measurable_coe_nnreal_ennreal.comp H.measurable).mul
    (measurable_const.add ((antitone_watchFreezeTime f).measurable.comp
      (measurable_const.div continuous_subtype_val.measurable)))

/-- Conditional on the pre-split mass and the two unit-size paths,
simultaneous positive finite freeze dates occur on a null set of
negative driver jump marks for any atomless mark measure. -/
theorem measure_simultaneous_freeze_mark_eq_zero
    (ν : Measure ℝ) [NullSingletonClass ν]
    (β : ℝ) (hβ : 0 < β) (b : ℝ≥0) {P : ℝ≥0} (hP : 0 < P) (f g : Path) (s t : ℝ≥0) :
    let x (r : ℝ) := ((P : ℝ) * Real.exp r).toNNReal
    ν {r : ℝ | r < 0 ∧ 0 < scaledFreezeDate β b f s (x r) ∧
      scaledFreezeDate β b f s (x r) < ⊤ ∧
      scaledFreezeDate β b f s (x r) = scaledFreezeDate β b g t (P - x r)} = 0 := by
  intro x
  have hx (r : ℝ) : 0 < (P : ℝ) * Real.exp r := mul_pos hP (Real.exp_pos r)
  have hrange (r : ℝ) (hr : r < 0) : x r ∈ Ioo 0 P := by
    refine ⟨Real.toNNReal_pos.mpr (hx r), NNReal.coe_lt_coe.mp ?_⟩
    rw [Real.coe_toNNReal _ (hx r).le]
    exact mul_lt_of_lt_one_right hP (Real.exp_lt_one_iff.mpr hr)
  apply Set.Subsingleton.measure_zero
  intro r hr r' hr'
  have H := subsingleton_splitMass_simultaneous_freeze β hβ b P f g s t
    (show x r ∈ _ from ⟨hrange r hr.1, hr.2⟩) (show x r' ∈ _ from ⟨hrange r' hr'.1, hr'.2⟩)
  have he := congrArg NNReal.toReal H
  change (((P : ℝ) * Real.exp r).toNNReal : ℝ) = (((P : ℝ) * Real.exp r').toNNReal : ℝ) at he
  rw [Real.coe_toNNReal _ (hx r).le, Real.coe_toNNReal _ (hx r').le] at he
  exact Real.exp_injective (mul_left_cancel₀ (show (P : ℝ) ≠ 0 from (show 0 < (P : ℝ) from hP).ne') he)

end GrowthFragmentationMartingales.T68R
