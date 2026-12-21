/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import GrowthFragmentationMartingales.Proofs.P22.CellJumps
public import GrowthFragmentationMartingales.Proofs.Jumps.Compensation
public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.Xi
  (jumpTimes signedJump jumpMeasure lintegral_jumpMeasure measurable_jumpMeasure)
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- A test with null Lévy sections is avoided by every jump of a driver.
The sections may depend measurably on the pre-jump position. -/
theorem ae_driver_jump_avoids_null_sections {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {A : Set (ℝ × ℝ)} (hm : MeasurableSet A)
    (hnull : ∀ a : ℝ, c.levy {z | (a, z) ∈ A} = 0) :
    ∀ᵐ w ∂μ, ∀ s ∈ jumpTimes (ξ w), (Function.leftLim (ξ w) s, signedJump (ξ w) s) ∉ A := by
  let B : Set (ℝ≥0 × ℝ × ℝ) := Prod.snd ⁻¹' A
  have hB : MeasurableSet B := measurable_snd hm
  let F : ℝ≥0 × ℝ × ℝ → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hB
  let G (w : Ω) := ∑' s : jumpTimes (ξ w), F (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1)
  have hG : Measurable G := by
    have H (w : Ω) : G w = ∫⁻ v, F v ∂jumpMeasure (N4.driverPath hξ w) :=
      by simpa only [G, N4.driverPath] using (lintegral_jumpMeasure (N4.driverPath hξ w) hF).symm
    rw [show G = _ from funext H]
    exact (Measure.measurable_lintegral hF).comp (measurable_jumpMeasure.comp (N4.measurable_driverPath hξ))
  have hz : (∫⁻ w, G w ∂μ) = 0 := by
    change (∫⁻ w, ∑' s : jumpTimes (ξ w),
      F (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1) ∂μ) = 0
    rw [N4.compensation hξ hF]
    have H (s : ℝ≥0) (w : Ω) : (∫⁻ z, F (s, ξ w s, z) ∂c.levy) = 0 := by
      have hA : MeasurableSet {z | (ξ w s, z) ∈ A} :=
        (measurable_const.prodMk measurable_id) hm
      change ∫⁻ z, B.indicator (fun _ => 1) (s, ξ w s, z) ∂c.levy = 0
      calc
        _ = ∫⁻ z, ({z | (ξ w s, z) ∈ A} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) z ∂c.levy := by
          apply lintegral_congr
          intro z
          by_cases h : (ξ w s, z) ∈ A <;> simp [B, h]
        _ = _ := (lintegral_indicator_one hA).trans (hnull _)
    simp_rw [H, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hG).mp hz] with w hw s hs ha
  have H := ENNReal.le_tsum (f := fun s : jumpTimes (ξ w) =>
    F (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1)) ⟨s, hs⟩
  change F (s, Function.leftLim (ξ w) s, signedJump (ξ w) s) ≤ G w at H
  rw [hw, show F (s, Function.leftLim (ξ w) s, signedJump (ξ w) s) = 1 from ite_eq_left ha] at H
  exact one_pos.not_ge H

/-- The locally largest cell's Lévy measure is atomless. -/
theorem noAtoms_kappaThetaCell_levy {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL) : NullSingletonClass cL.levy := by
  rw [(P66.kappaThetaCell_data hθ hL).2]
  constructor
  intro a
  rw [KappaTheta.levyMeasure, Measure.map_apply Real.measurable_log (measurableSet_singleton a)]
  unfold KappaTheta.ratioMeasure
  rw [Measure.add_apply]
  have H (s : Set ℝ) (hs : s ⊆ Ioi 0) (d : ℝ → ℝ≥0∞) :
      (((volume : Measure ℝ).restrict s).withDensity d) (Real.log ⁻¹' {a}) = 0 := by
    have hm := Real.measurable_log (measurableSet_singleton a)
    rw [withDensity_apply _ hm, Measure.restrict_restrict hm]
    have hn : (volume : Measure ℝ) (s ∩ Real.log ⁻¹' {a}) = 0 := by
      apply measure_mono_null (show s ∩ Real.log ⁻¹' {a} ⊆ {Real.exp a} from fun x hx => ?_)
        (measure_singleton _)
      exact (Real.exp_log (hs hx.1)).symm.trans (congrArg Real.exp (mem_singleton_iff.mp hx.2))
    rw [inter_comm, Measure.restrict_eq_zero.mpr hn, lintegral_zero_measure]
  rw [H (Ioo (1 / 2 : ℝ) 1) (fun x hx => (show (0 : ℝ) < 1 / 2 by norm_num).trans hx.1),
    H (Ioi (1 : ℝ)) (fun _ hx => zero_lt_one.trans hx), add_zero]

/-- At fixed positive starting size, a prescribed positive threshold
is almost surely neither the post-jump size nor the signed drop at a
live driver jump. -/
theorem ae_driver_lamperti_jump_values_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    [NullSingletonClass c.levy] {x : ℝ} (hx : 0 < x) (b : ℝ) :
    ∀ᵐ w ∂μ, ∀ s ∈ jumpTimes (ξ w),
      x * Real.exp (ξ w s) ≠ b ∧
        x * Real.exp (Function.leftLim (ξ w) s) - x * Real.exp (ξ w s) ≠ b := by
  let A (a z : ℝ) := x * Real.exp (a + z)
  have hmono (a : ℝ) : StrictMono (A a) := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (add_lt_add_right h a)) hx
  let B := {p : ℝ × ℝ | A p.1 p.2 = b ∨ x * Real.exp p.1 - A p.1 p.2 = b}
  have hB : MeasurableSet B := by
    have h₁ : Measurable (fun p : ℝ × ℝ => A p.1 p.2) := by dsimp [A]; fun_prop
    have h₂ : Measurable (fun p : ℝ × ℝ => x * Real.exp p.1 - A p.1 p.2) := by fun_prop
    exact (measurableSet_eq_fun h₁ measurable_const).union (measurableSet_eq_fun h₂ measurable_const)
  have hn (a : ℝ) : c.levy {z | (a, z) ∈ B} = 0 := by
    have h₁ : {z | A a z = b}.Subsingleton := fun u hu v hv => (hmono a).injective (hu.trans hv.symm)
    have h₂ : {z | x * Real.exp a - A a z = b}.Subsingleton := by
      intro u hu v hv
      apply (hmono a).injective
      change x * Real.exp a - A a u = b at hu
      change x * Real.exp a - A a v = b at hv
      linarith
    have H : {z | (a, z) ∈ B} = {z | A a z = b} ∪ {z | x * Real.exp a - A a z = b} := rfl
    rw [H]
    exact measure_union_null (h₁.measure_zero c.levy) (h₂.measure_zero c.levy)
  filter_upwards [ae_driver_jump_avoids_null_sections hξ hB hn] with w hw s hs
  have he : Function.leftLim (ξ w) s + signedJump (ξ w) s = ξ w s := by
    unfold signedJump
    ring
  simpa only [B, mem_ofPred_eq, A, he, not_or] using hw s hs

/-- For a fixed starting mass the physical-time births avoid equality
with the cutoff, both for the daughter and the continuing parent. -/
theorem ae_cellProcess_birth_values_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    [NullSingletonClass c.levy] (α : ℝ) {x : ℝ} (hx : 0 < x) (b : ℝ) :
    ∀ᵐ w ∂μ, ∀ t : ℝ≥0, 0 < negJump (cellProcess α x (ξ w) (ζ w)) t →
      cellProcess α x (ξ w) (ζ w) t ≠ b ∧ negJump (cellProcess α x (ξ w) (ζ w)) t ≠ b := by
  filter_upwards [ae_driver_lamperti_jump_values_ne hξ hx b] with w hw t ht
  have ht0 : 0 < t := by
    by_contra! h
    rw [le_antisymm h zero_le, N6.negJump_zero] at ht
    exact (lt_irrefl _) ht
  obtain ⟨s, hs0, hs, hj, rfl⟩ := N5.exists_eventTime_of_negJump_pos (hξ.cadlag w) hx ht0 ht
  obtain ⟨hvalue, hdrop⟩ := hw s ⟨hs0, hj.ne⟩
  have H := N5.cellProcess_eventTime (α := α) (hξ.cadlag w) hx hs
  rw [H]
  refine ⟨hvalue, ?_⟩
  rw [negJump, H, N5.leftLim_cellProcess_eventTime (hξ.cadlag w) hx hs0 hs]
  have hlt : x * Real.exp (ξ w s) < x * Real.exp (Function.leftLim (ξ w) s) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (sub_neg.mp hj)) hx
  simpa only [mul_pos hx (Real.exp_pos _), hlt, and_self, ite_true] using hdrop

private theorem cellProcess_age_zero_of_live {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hy0 : y 0 = 0) (hζ : 0 < ζ) (hx : 0 ≤ x) :
    cellProcess α x y ζ 0 = x := by
  rcases eq_or_lt_of_le hx with hzero | hx
  · rw [← hzero]
    simp [cellProcess]
  · have H := N5.cellProcess_eventTime (α := α) hy hx (s := 0)
      (by simpa only [ENNReal.coe_zero] using hζ)
    simpa only [N5.eventTime_zero, hy0, Real.exp_zero, mul_one] using H

/-- At the birth of a new cell, the cutoff test is the daughter's
birth mass test together with ancestral survival at that same jump. -/
theorem mem_retainedBirths_cons_iff {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {j : ℕ} {u : Ulam} {t : ℝ≥0}
    (hy : IsCadlag (y (j :: u))) (hy0 : y (j :: u) 0 = 0) (hζ : 0 < ζ (j :: u)) :
    j :: u ∈ retainedBirths α x b y ζ t ↔
      birthTime α x y ζ (j :: u) ≤ t ∧
        b < negJumpSize (cell α x y ζ u) j ∧
        cellRetainedAtAge α x y ζ b u (negJumpTime (cell α x y ζ u) j).toNNReal := by
  have he : cell α x y ζ (j :: u) 0 = negJumpSize (cell α x y ζ u) j :=
    cellProcess_age_zero_of_live hy hy0 hζ (by
      rcases N20.negJumpSize_eq_zero_or_pos (cell α x y ζ u) j with h | h
      · exact le_of_eq h.symm
      · exact h.le)
  rw [retainedBirths, mem_ofPred_eq, cellRetainedAtAge]
  refine ⟨fun ⟨_, ht, h, ha⟩ => ⟨ht, he ▸ h 0 le_rfl, ha⟩, ?_⟩
  exact fun ⟨ht, hd, ha⟩ => ⟨List.cons_ne_nil _ _, ht,
    fun s hs => by have h₀ : s = 0 := le_antisymm hs zero_le; rwa [h₀, he], ha⟩

/-- The locally largest normalization ensures that each positive
daughter birth mass is at most the post-jump mass of its parent.
The same driver condition works for every starting mass. -/
theorem ae_cellProcess_daughter_le_continuation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    (hc : c.levy (Iio (-Real.log 2)) = 0) :
    ∀ᵐ w ∂μ, ∀ (α x : ℝ) (t : ℝ≥0), 0 < x → 0 < negJump (cellProcess α x (ξ w) (ζ w)) t →
      negJump (cellProcess α x (ξ w) (ζ w)) t ≤ cellProcess α x (ξ w) (ζ w) t := by
  have H := ae_driver_jump_avoids_null_sections hξ
    (A := Prod.snd ⁻¹' Iio (-Real.log 2)) (measurable_snd measurableSet_Iio) (fun _ => hc)
  filter_upwards [H] with w hw α x t hx ht
  let r := t
  have hr : 0 < r := by
    by_contra! h
    have H := ht
    change 0 < negJump (cellProcess α x (ξ w) (ζ w)) r at H
    rw [le_antisymm h zero_le, N6.negJump_zero] at H
    exact (lt_irrefl _) H
  obtain ⟨s, hs0, hs, hj, he⟩ := N5.exists_eventTime_of_negJump_pos (hξ.cadlag w) hx hr ht
  have hm : -Real.log 2 ≤ signedJump (ξ w) s := le_of_not_gt (hw s ⟨hs0, hj.ne⟩)
  have he' : (1 / 2 : ℝ) ≤ Real.exp (signedJump (ξ w) s) := by
    have H := Real.exp_le_exp.mpr hm
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at H
    exact H
  change negJump (cellProcess α x (ξ w) (ζ w)) r ≤ cellProcess α x (ξ w) (ζ w) r
  rw [← he, N5.negJump_eventTime (hξ.cadlag w) hx hs0 hs, ite_eq_left hj,
    N5.cellProcess_eventTime (hξ.cadlag w) hx hs]
  have H : ξ w s = Function.leftLim (ξ w) s + signedJump (ξ w) s := by unfold signedJump; ring
  conv_rhs => rw [H, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hx.le (Real.exp_pos _).le)

end GrowthFragmentationMartingales.T68R
