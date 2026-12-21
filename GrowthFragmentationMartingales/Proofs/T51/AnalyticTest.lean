/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import Mathlib.Analysis.Analytic.Uniqueness

/-! The analytic identity and the killing functional for Theorem 5.1 (`thm:kappaphi`). -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GrowthFragmentationMartingales.T51

lemma analyticTest_eqOn {c : Characteristics} {w r : ℝ} {F G : ℝ → ℝ} (hr : 0 < r)
    (hF : c.AnalyticTest w r F) (hG : c.AnalyticTest w r G) :
    EqOn F G (Ioi (min w 2)) := by
  let z := w + r / 2
  have hz : z ∈ Ioo w (w + r) := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  apply hF.1.eqOn_of_preconnected_of_eventuallyEq hG.1 (convex_Ioi _).isPreconnected
    (z₀ := z) ((min_le_left w 2).trans_lt hz.1)
  filter_upwards [isOpen_Ioo.mem_nhds hz] with q hq
  exact (hF.2 q hq).symm.trans (hG.2 q hq)

/-- The compensated sum of both daughter powers in the ratio coordinate. -/
@[expose] noncomputable def splitKernel (q x : ℝ) : ℝ :=
  x ^ q + (1 - x) ^ q - 1 + q * (1 - x)

lemma splitKernel_killingCombination (x : ℝ) :
    15 * splitKernel 4 x - 6 * splitKernel 5 x - 10 * splitKernel 3 x = 0 := by
  simp only [splitKernel, ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast]
  ring

lemma killingCombination_eq {μ : Measure ℝ}
    (h3 : IntegrableOn (fun y => splitKernel 3 (Real.exp y)) (Iio 0) μ)
    (h4 : IntegrableOn (fun y => splitKernel 4 (Real.exp y)) (Iio 0) μ)
    (h5 : IntegrableOn (fun y => splitKernel 5 (Real.exp y)) (Iio 0) μ)
    (k s b : ℝ) :
    let F (q : ℝ) := -k + s * q ^ 2 / 2 + b * q +
      ∫ y in Iio 0, splitKernel q (Real.exp y) ∂μ
    15 * F 4 - 6 * F 5 - 10 * F 3 = k := by
  have h : (∫ y in Iio 0, (15 * splitKernel 4 (Real.exp y) -
      6 * splitKernel 5 (Real.exp y) - 10 * splitKernel 3 (Real.exp y)) ∂μ) = 0 := by
    simp only [splitKernel_killingCombination, integral_zero]
  rw [integral_sub (f := fun y => 15 * splitKernel 4 (Real.exp y) -
      6 * splitKernel 5 (Real.exp y)) ((h4.const_mul 15).sub (h5.const_mul 6))
      (h3.const_mul 10),
    integral_sub (h4.const_mul 15) (h5.const_mul 6), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  dsimp only
  linarith

lemma existsUnique_representation_iff {c : Characteristics} {r : ℝ}
    (hiff : ∀ w : ℝ, 0 ≤ w →
      ((∃ cL, c.IsLocallyLargestRep w cL) ↔ c.PassesTests w r))
    (huniq : ∀ w : ℝ, 0 ≤ w → ∀ c₁ c₂,
      c.IsLocallyLargestRep w c₁ → c.IsLocallyLargestRep w c₂ → c₁ = c₂) :
    (∃! p : Characteristics × ℝ, 0 ≤ p.2 ∧ c.IsLocallyLargestRep p.2 p.1) ↔
      ∃! w : ℝ, 0 ≤ w ∧ c.PassesTests w r := by
  constructor
  · rintro ⟨⟨cL, w⟩, ⟨hw, hrep⟩, hp⟩
    refine ⟨w, ⟨hw, (hiff w hw).mp ⟨cL, hrep⟩⟩, ?_⟩
    rintro u ⟨hu, ht⟩
    obtain ⟨dL, hd⟩ := (hiff u hu).mpr ht
    exact congrArg Prod.snd (hp (dL, u) ⟨hu, hd⟩)
  · rintro ⟨w, ⟨hw, ht⟩, hp⟩
    obtain ⟨cL, hrep⟩ := (hiff w hw).mpr ht
    refine ⟨(cL, w), ⟨hw, hrep⟩, ?_⟩
    rintro ⟨dL, u⟩ ⟨hu, hd⟩
    have huw := hp u ⟨hu, (hiff u hu).mp ⟨dL, hd⟩⟩
    subst u
    exact Prod.ext (huniq w hw dL cL hd hrep) rfl

end GrowthFragmentationMartingales.T51
