/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.RankMeasurable
public import GrowthFragmentationMartingales.Proofs.L32.Subtree

public import GrowthFragmentationMartingales.Proofs.P22.Clock

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock measurable_inverseClock)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N6

open N5

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_clockScale {x : Ω → ℝ} (hx : Measurable x) (α : ℝ) :
    Measurable (fun w => clockScale α (x w)) :=
  measurable_real_toNNReal.comp (hx.pow_const α)

/-- Joint measurability of cell evaluation in the starting size, lifetime,
càdlàg driver, and evaluation time. -/
theorem measurable_cellProcess_eval {x : Ω → ℝ} {y : Ω → DLoc} {l : Ω → ℝ≥0∞}
    {s : Ω → ℝ≥0} (hx : Measurable x) (hy : Measurable y) (hl : Measurable l)
    (hs : Measurable s) (α : ℝ) :
    Measurable (fun w => cellProcess α (x w) (y w).1 (l w) (s w)) := by
  let u (w : Ω) := clockScale α (x w) * s w
  have hu : Measurable u := (measurable_clockScale hx α).mul hs
  have hτ : Measurable (fun w => inverseClock (-α) (y w).1 (u w)) :=
    (measurable_inverseClock (fun f : DLoc => f.2) DLoc.measurable_eval _).comp (hy.prodMk hu)
  let C := {w | 0 < x w ∧ (u w : ℝ≥0∞) < lampertiTotal α (y w).1 (l w)}
  have hC : MeasurableSet C := (measurableSet_lt measurable_const hx).inter
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp hu)
      ((measurable_dloc_lampertiTotal α).comp (hl.prodMk hy)))
  have he (w : Ω) : cellProcess α (x w) (y w).1 (l w) (s w) =
      if w ∈ C then x w * Real.exp ((y w).1 (inverseClock (-α) (y w).1 (u w))) else 0 := by
    by_cases hw : 0 < x w
    · rw [cellProcess_eq_inverse (y w).2 hw]
      simp only [C, mem_ofPred_eq, hw, true_and, u]
    · simp [cellProcess, C, hw]
  simp_rw [he]
  exact (hx.mul (DLoc.measurable_eval₂.comp (hy.prodMk hτ)).exp).ite hC measurable_const

theorem measurable_ranked_cellProcess {x : Ω → ℝ} {y : Ω → DLoc} {l : Ω → ℝ≥0∞}
    (hx : Measurable x) (hy : Measurable y) (hl : Measurable l) (α : ℝ) (j : ℕ) :
    Measurable (fun w => negJumpTime (cellProcess α (x w) (y w).1 (l w)) j) ∧
      Measurable (fun w => negJumpSize (cellProcess α (x w) (y w).1 (l w)) j) := by
  let r (w : Ω) (n : ℕ) := (localJumpTimeCover n (y w)).untopD 0
  have hr (n : ℕ) : Measurable (fun w => r w n) :=
    ((localJumpTimeCover_spec.1 n).untopD 0).comp hy
  let b (w : Ω) (n : ℕ) := eventTime α (x w) (y w).1 (r w n)
  have hb (n : ℕ) : Measurable (fun w => b w n) := by
    have hh := (measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      (hy.prodMk (hr n))
    exact hh.ennreal_toNNReal.div (measurable_clockScale hx α)
  let X (w : Ω) := cellProcess α (x w) (y w).1 (l w)
  have hmark (n : ℕ) : Measurable (fun w => negJump (X w) (b w n)) := by
    let ψ (w : Ω) := signedJump (y w).1 (r w n)
    let L (w : Ω) := Function.leftLim (y w).1 (r w n)
    let C := {w | (0 < x w ∧ 0 < r w n ∧ (r w n : ℝ≥0∞) < l w) ∧ ψ w < 0}
    have hL : Measurable L :=
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp
        (hy.prodMk (hr n))
    have hψ : Measurable ψ := (DLoc.measurable_eval₂.comp (hy.prodMk (hr n))).sub hL
    have hC : MeasurableSet C :=
      ((measurableSet_lt measurable_const hx).inter
        ((measurableSet_lt measurable_const (hr n)).inter
          (measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hr n)) hl))).inter
        (measurableSet_lt hψ measurable_const)
    have he (w : Ω) : negJump (X w) (b w n) =
        if w ∈ C then x w * Real.exp (L w) * (1 - Real.exp (ψ w)) else 0 := by
      classical
      by_cases hw : 0 < x w
      · by_cases hr0 : 0 < r w n
        · by_cases hrl : (r w n : ℝ≥0∞) < l w
          · dsimp only [X, b]
            rw [negJump_eventTime (y w).2 hw hr0 hrl]
            simp only [C, mem_ofPred_eq, hw, hr0, hrl, true_and, ψ, L]
          · have hz : X w (b w n) = 0 := by
              dsimp only [X, b]
              have hn : ¬ ((clockScale α (x w) * eventTime α (x w) (y w).1 (r w n) : ℝ≥0) :
                  ℝ≥0∞) < lampertiTotal α (y w).1 (l w) := by
                rw [clockScale_eventTime (y w).2 hw, clock_lt_lampertiTotal_iff (y w).2]
                exact hrl
              rw [cellProcess_eq_inverse (y w).2 hw, ite_eq_right hn]
            simp [C, hrl, negJump, hz]
        · have hz : r w n = 0 := le_antisymm (not_lt.mp hr0) zero_le
          simp [C, b, hz]
      · have hz : X w (b w n) = 0 := by simp [X, cellProcess, hw]
        simp [C, hw, negJump, hz]
    simp_rw [he]
    exact ((hx.mul hL.exp).mul (measurable_const.sub hψ.exp)).ite hC measurable_const
  refine measurable_rankedNegJump_of_cover hb hmark (fun w s hs => ?_) j
  have hxw : 0 < x w := by
    by_contra hn
    have hz : X w s = 0 := by simp [X, cellProcess, hn]
    simp [negJump, hz] at hs
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    simp at hs
  obtain ⟨a, ha0, _, hjump, he⟩ :=
    exists_eventTime_of_negJump_pos (y w).2 hxw hs0 hs
  obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 (y w) a ha0 (sub_ne_zero.mp hjump.ne)
  refine ⟨n, ?_⟩
  simpa only [b, r, hn, WithTop.untopD_coe] using he

section Parameters

variable {x : Ω → ℝ} {y : Ω → Ulam → DLoc} {l : Ω → Ulam → ℝ≥0∞}
variable (hx : Measurable x) (hy : ∀ u, Measurable fun w => y w u)
  (hl : ∀ u, Measurable fun w => l w u)
include hx hy hl

private theorem measurable_initialSize_param (α : ℝ) (u : Ulam) :
    Measurable (fun w => initialSize α (x w) (fun u' => (y w u').1) (l w) u) := by
  induction u with
  | nil => exact hx
  | cons j u ih =>
    have he (w : Ω) : cell α (x w) (fun u' => (y w u').1) (l w) u =
        cellProcess α (initialSize α (x w) (fun u' => (y w u').1) (l w) u) (y w u).1 (l w u) := by
      cases u <;> rfl
    simp only [initialSize, he]
    exact (measurable_ranked_cellProcess ih (hy u) (hl u) α j).2

private theorem measurable_birthTime_param (α : ℝ) (u : Ulam) :
    Measurable (fun w => birthTime α (x w) (fun u' => (y w u').1) (l w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    have he (w : Ω) : cell α (x w) (fun u' => (y w u').1) (l w) u =
        cellProcess α (initialSize α (x w) (fun u' => (y w u').1) (l w) u) (y w u).1 (l w u) := by
      cases u <;> rfl
    simp only [birthTime, he]
    exact ih.add (measurable_ranked_cellProcess (measurable_initialSize_param hx hy hl α u)
      (hy u) (hl u) α j).1

theorem measurable_cellAt_param (α : ℝ) (u : Ulam) {t : Ω → ℝ≥0} (ht : Measurable t) :
    Measurable (fun w => cellAt α (x w) (fun u' => (y w u').1) (l w) u (t w)) := by
  have he (w : Ω) : cell α (x w) (fun u' => (y w u').1) (l w) u =
      cellProcess α (initialSize α (x w) (fun u' => (y w u').1) (l w) u) (y w u).1 (l w u) := by
    cases u <;> rfl
  have hb := measurable_birthTime_param hx hy hl α u
  simp only [cellAt, he]
  exact (measurable_cellProcess_eval (measurable_initialSize_param hx hy hl α u)
    (hy u) (hl u) (ht.sub hb.ennreal_toNNReal) α).ite
      (measurableSet_le hb (measurable_coe_nnreal_ennreal.comp ht)) measurable_const

/-- Enriched-population evaluation is jointly measurable in the starting size,
driver data and observation time. -/
theorem measurable_enrichedPop_eval_param (α : ℝ) {t : Ω → ℝ≥0} (ht : Measurable t) :
    Measurable (fun w => enrichedPop α (x w) (fun u => (y w u).1) (l w) (t w)) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [enrichedPop, Measure.sum_apply _ hS]
  apply Measurable.tsum
  intro u
  let z (w : Ω) := cellAt α (x w) (fun u' => (y w u').1) (l w) u (t w)
  have hu : Measurable z := measurable_cellAt_param hx hy hl α u ht
  let M (w : Ω) : Measure (ℝ × ℕ) :=
    if 0 < z w then Measure.dirac (z w, u.length) else 0
  have hM : Measurable M :=
    (Measure.measurable_dirac.comp (hu.prodMk measurable_const)).ite
      (measurableSet_lt measurable_const hu) measurable_const
  exact (Measure.measurable_coe hS).comp hM

/-- Joint measurability on the evaluation σ-algebra of enriched population paths. -/
theorem measurable_enrichedPop_param (α : ℝ) :
    Measurable (fun w t => enrichedPop α (x w) (fun u => (y w u).1) (l w) t) :=
  Measurable.of_eval fun _ => measurable_enrichedPop_eval_param hx hy hl α measurable_const

end Parameters

variable {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {μ : Measure Ω}

theorem measurable_cellAt (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) (t : ℝ≥0) :
    Measurable (fun w => cellAt α x (ξ w) (ζ w) u t) :=
  measurable_cellAt_param (x := fun _ => x) (y := fun w v => N4.driverPath (h.isDriver v) w)
    (l := ζ) measurable_const (fun v => N4.measurable_driverPath (h.isDriver v))
    (fun v => (h.isDriver v).measurable_lifetime) α u measurable_const

theorem measurable_enrichedPop (h : IsCellDriving c ξ ζ μ) (α x : ℝ) :
    Measurable (fun w t => enrichedPop α x (ξ w) (ζ w) t) :=
  measurable_enrichedPop_param (x := fun _ => x) (y := fun w v => N4.driverPath (h.isDriver v) w)
    (l := ζ) measurable_const (fun v => N4.measurable_driverPath (h.isDriver v))
    (fun v => (h.isDriver v).measurable_lifetime) α

/-- Past events of the enriched population are events of the underlying space. -/
theorem enrichedFiltration_le (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) :
    enrichedFiltration α x ξ ζ t ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun s _ => (Measurable.eval (a := s) (measurable_enrichedPop h α x)).comap_le

end GrowthFragmentationMartingales.N6
