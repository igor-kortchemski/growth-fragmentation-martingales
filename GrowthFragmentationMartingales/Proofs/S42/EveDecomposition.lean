/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EveSubtree
public import GrowthFragmentationMartingales.Proofs.S42.PopulationSubcritical

/-!
# `F_q(𝐗(t))` in the system with a given Eve path

`popSumE_eq`: `F_q(𝐗(t))` is the Eve term `e(t)^q` plus, for every daughter `[j]` of the Eve cell
born by time `t`, the population of her subtree, an ordinary cell system started from her size
and observed `t - b_j` after her birth. With the subcritical population bound this gives, for a
fixed Eve path, `E[F_q(𝐗(t))] ≤ e(t)^q + ∑_{b_j ≤ t} z_j^q` (`lintegral_popSumE_le`), the
conditional bound of the proof of Lemma 4.3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N6 N20 N26

/-- The size of the cell `u` at time `t` in the system with Eve path `e` (`0` before its birth). -/
noncomputable def cellAtE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam)
    (t : ℝ≥0) : ℝ :=
  open Classical in
  if birthTimeE α e y ζ u ≤ t then cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal) else 0

theorem popSumE_eq_tsum (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ)
    (t : ℝ≥0) :
    popSumE α e y ζ q t = ∑' u, birthWeight q (cellAtE α e y ζ u t) := by
  classical
  apply tsum_congr
  intro u
  unfold cellAtE
  by_cases hb : birthTimeE α e y ζ u ≤ t
  · by_cases hp : 0 < cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal)
    · simp [hb, hp, birthWeight]
    · simp [hb, hp, birthWeight]
  · simp [hb, birthWeight]

theorem cellAtE_nil (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    cellAtE α e y ζ [] t = e t := by
  simp [cellAtE, birthTimeE, cellE]

theorem cellAtE_daughter (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (j : ℕ)
    (u : Ulam) (t : ℝ≥0) :
    cellAtE α e y ζ (u ++ [j]) t =
      if eveJumpTime e j ≤ t then
        cellAt α (eveDaughterSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) u
          (t - (eveJumpTime e j).toNNReal)
      else 0 := by
  classical
  unfold cellAtE
  rw [birthTimeE_daughter, cellE_daughter]
  set b := eveJumpTime e j
  set d := birthTime α (eveDaughterSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) u
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · have hv : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hle : b.toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hv]
      exact hb
    obtain ⟨s, rfl⟩ : ∃ s, t = b.toNNReal + s := ⟨t - b.toNNReal, (add_tsub_cancel_of_le hle).symm⟩
    rw [ite_eq_left hb, add_tsub_cancel_left, cellAt]
    have he : b + d ≤ ((b.toNNReal + s : ℝ≥0) : ℝ≥0∞) ↔ d ≤ (s : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hv, ENNReal.add_le_add_iff_left hv]
    by_cases hd : d ≤ (s : ℝ≥0∞)
    · rw [ite_eq_left (he.mpr hd), ite_eq_left hd,
        ENNReal.toNNReal_add hv (ne_top_of_le_ne_top ENNReal.coe_ne_top hd),
        add_tsub_add_eq_tsub_left]
    · rw [ite_eq_right (mt he.mp hd), ite_eq_right hd]
  · rw [ite_eq_right hb, ite_eq_right]
    exact fun h => hb (le_self_add.trans h)

/-- `F_q(𝐗(t))` with Eve path `e`: the Eve term plus the populations of the subtrees of the Eve
daughters born by time `t`. -/
theorem popSumE_eq (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ)
    (t : ℝ≥0) :
    popSumE α e y ζ q t = birthWeight q (e t) +
      ∑' j, if eveJumpTime e j ≤ t then
        popSum α (eveDaughterSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) q
          (t - (eveJumpTime e j).toNNReal)
      else 0 := by
  classical
  rw [popSumE_eq_tsum, tsum_root_add_rows, cellAtE_nil]
  congr 1
  apply tsum_congr
  intro j
  simp only [cellAtE_daughter]
  by_cases hb : eveJumpTime e j ≤ (t : ℝ≥0∞)
  · simp only [hb, ite_true]
    rfl
  · simp [hb, birthWeight]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- **Conditional bound of Lemma 4.3.** For a fixed Eve path `e` and a subcritical power,
`E[F_q(𝐗(t))] ≤ e(t)^q + ∑_{b_j ≤ t} z_j^q`, `z_j` the sizes of the Eve daughters. -/
theorem lintegral_popSumE_le (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (e : Path) (t : ℝ≥0) :
    (∫⁻ w, popSumE α e (ξ w) (ζ w) q t ∂μ) ≤ birthWeight q (e t) +
      ∑' j, if eveJumpTime e j ≤ t then birthWeight q (eveDaughterSize e j) else 0 := by
  classical
  simp_rw [popSumE_eq]
  have hm (j : ℕ) : Measurable (fun w => if eveJumpTime e j ≤ t then
      popSum α (eveDaughterSize e j) (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
        (t - (eveJumpTime e j).toNNReal) else 0) := by
    by_cases hb : eveJumpTime e j ≤ (t : ℝ≥0∞)
    · simp only [hb, ite_true]
      exact measurable_popSum (isCellDriving_subtree h [j]) α _ q _
    · simp only [hb, ite_false]
      exact measurable_const
  have := (h.isDriver []).isProbabilityMeasure
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun j => (hm j).aemeasurable]
  gcongr with j
  by_cases hb : eveJumpTime e j ≤ (t : ℝ≥0∞)
  · simp only [hb, ite_true]
    exact lintegral_popSum_le_sub (isCellDriving_subtree h [j]) hq hk hneg _ _
  · simp [hb]

end GrowthFragmentationMartingales.N28
