/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.Extinction

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N6

/-- The supremum of the individual lifetimes in generation `n`. -/
noncomputable def generationLifetime (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (n : ℕ) : ℝ≥0∞ :=
  ⨆ u : {u : Ulam // u.length = n}, cellLifetime α (initialSize α x y l u) (y u) (l u)

private theorem cell_age_lt_lifetime {α x : ℝ} {y : Path} {l : ℝ≥0∞} (hy : IsCadlag y)
    {t : ℝ≥0} (ht : 0 < cellProcess α x y l t) : (t : ℝ≥0∞) < cellLifetime α x y l := by
  have hx : 0 < x := by
    by_contra hn
    simp [cellProcess, hn] at ht
  have hscale : (clockScale α x : ℝ≥0∞) * ENNReal.ofReal (x ^ (-α)) = 1 := by
    change ENNReal.ofReal (x ^ α) * ENNReal.ofReal (x ^ (-α)) = 1
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hpos : 0 < ENNReal.ofReal (x ^ (-α)) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)
  have he := (cellProcess_pos_iff hy hx t).mp ht
  have hmul := ENNReal.mul_lt_mul_left hpos.ne' ENNReal.ofReal_ne_top he
  rw [ENNReal.coe_mul, mul_right_comm, hscale, one_mul, mul_comm (lampertiTotal α y l)] at hmul
  exact hmul

private theorem birthTime_le_sum_generationLifetime {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) (hu : birthTime α x y l u ≠ ⊤) :
    birthTime α x y l u ≤ ∑ j ∈ Finset.range u.length, generationLifetime α x y l j := by
  induction u with
  | nil => simp [birthTime]
  | cons j u ih =>
    rw [birthTime, ENNReal.add_ne_top] at hu
    have hτ : (↑(negJumpTime (cell α x y l u) j).toNNReal : ℝ≥0∞) =
        negJumpTime (cell α x y l u) j := ENNReal.coe_toNNReal hu.2
    have hpos := pos_at_negJumpTime hτ.symm
    rw [cell_eq_cellProcess] at hpos
    have hlt := cell_age_lt_lifetime (hy u) hpos
    rw [← cell_eq_cellProcess α x y l u, hτ] at hlt
    have hle : cellLifetime α (initialSize α x y l u) (y u) (l u) ≤
        generationLifetime α x y l u.length :=
      le_iSup (fun v : {v : Ulam // v.length = u.length} =>
        cellLifetime α (initialSize α x y l v) (y v) (l v)) ⟨u, rfl⟩
    rw [birthTime, List.length_cons, Finset.sum_range_succ]
    exact add_le_add (ih hu.1) (hlt.le.trans hle)

/-- Extinction is bounded by the sum of the suprema of the individual
lifetimes over the successive generations. -/
theorem extinctionTime_le_tsum_generationLifetime {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) :
    extinctionTime α x y l ≤ ∑' j, generationLifetime α x y l j := by
  let T := ∑' j, generationLifetime α x y l j
  by_contra! h
  change T < extinctionTime α x y l at h
  have hT : T ≠ ⊤ := ne_top_of_lt h
  have hT' : (T.toNNReal : ℝ≥0∞) = T := ENNReal.coe_toNNReal hT
  obtain ⟨u, hu⟩ := (lt_extinctionTime_iff (α := α) (x := x) (l := l) hy T.toNNReal).mp (by rwa [hT'])
  let b := birthTime α x y l u
  have hb : b ≤ T := by
    by_contra! hn
    have hn' : ¬ birthTime α x y l u ≤ (T.toNNReal : ℝ≥0∞) := by rw [hT']; exact hn.not_ge
    simp [cellAt, hn'] at hu
  have hb₀ : b ≠ ⊤ := ne_top_of_le_ne_top hT hb
  have hb' : (b.toNNReal : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb₀
  have hbt : b.toNNReal ≤ T.toNNReal := ENNReal.toNNReal_mono hT hb
  have hcell : 0 < cellProcess α (initialSize α x y l u) (y u) (l u) (T.toNNReal - b.toNNReal) := by
    rw [cellAt, ite_eq_left (hT'.symm ▸ hb), cell_eq_cellProcess] at hu
    exact hu
  have hage := cell_age_lt_lifetime (hy u) hcell
  have hle : cellLifetime α (initialSize α x y l u) (y u) (l u) ≤
      generationLifetime α x y l u.length :=
    le_iSup (fun v : {v : Ulam // v.length = u.length} =>
      cellLifetime α (initialSize α x y l v) (y v) (l v)) ⟨u, rfl⟩
  have ht := ENNReal.add_lt_add_left hb₀ (hage.trans_le hle)
  have he : b + (↑(T.toNNReal - b.toNNReal) : ℝ≥0∞) = T := by
    calc
      _ = (↑(b.toNNReal + (T.toNNReal - b.toNNReal)) : ℝ≥0∞) := by rw [ENNReal.coe_add, hb']
      _ = T := by rw [add_tsub_cancel_of_le hbt, hT']
  have hbnd := birthTime_le_sum_generationLifetime hy u hb₀
  rw [he] at ht
  apply (not_lt_of_ge (ENNReal.sum_le_tsum (Finset.range (u.length + 1)) : _ ≤ T))
  rw [Finset.sum_range_succ]
  exact ht.trans_le (add_le_add hbnd le_rfl)

end GrowthFragmentationMartingales.N28
