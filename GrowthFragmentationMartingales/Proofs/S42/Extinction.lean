/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling

/-!
# The extinction time

With càdlàg drivers, a cell is alive on an initial interval of its ages, open on the right. A
daughter is born at a time when her mother is alive. Hence the population cannot reappear: if
some cell is alive at time `t`, then at every earlier time some cell is alive
(`exists_alive_of_le`). So `ϵ > t` exactly when some cell is alive at `t`
(`lt_extinctionTime_iff`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N6 N20

theorem cellProcess_pos_of_le {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : 0 < cellProcess α x y ζ t) : 0 < cellProcess α x y ζ s := by
  have hx : 0 < x := by
    by_contra hx
    simp [cellProcess, hx] at ht
  rw [cellProcess_pos_iff hy hx] at ht ⊢
  refine lt_of_le_of_lt ?_ ht
  exact ENNReal.coe_le_coe.mpr (by gcongr)

theorem exists_cellProcess_pos_Ico {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    {t : ℝ≥0} (ht : 0 < cellProcess α x y ζ t) :
    ∃ u, t < u ∧ ∀ s, t ≤ s → s < u → 0 < cellProcess α x y ζ s := by
  have hx : 0 < x := by
    by_contra hx
    simp [cellProcess, hx] at ht
  have hopen : IsOpen {s : ℝ≥0 | ((clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ} :=
    isOpen_lt (ENNReal.continuous_coe.comp (continuous_const.mul continuous_id)) continuous_const
  have hmem : t ∈ {s : ℝ≥0 | ((clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ} :=
    (cellProcess_pos_iff hy hx t).mp ht
  obtain ⟨u, htu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hmem) ⟨t + 1, lt_add_one t⟩
  exact ⟨u, htu, fun s hts hsu => (cellProcess_pos_iff hy hx s).mpr (hsub ⟨hts, hsu⟩)⟩

theorem cell_eq_cellProcess (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α x y l u = cellProcess α (initialSize α x y l u) (y u) (l u) := by
  cases u <;> rfl

/-- A mother is alive when a daughter is born. -/
theorem pos_at_negJumpTime {f : Path} {j : ℕ} {r : ℝ≥0} (h : negJumpTime f j = r) :
    0 < f r := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (h ▸ ENNReal.coe_ne_top)
  have hsr : s = r := by
    have := negJumpTime_of_rank hs
    rw [h] at this
    exact (ENNReal.coe_inj.mp this).symm
  subst hsr
  by_contra hn
  have h0 := hs.1
  simp [negJump, hn] at h0

/-- If a cell is alive at time `t`, then some cell is alive at every earlier time. -/
theorem exists_alive_of_le {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) :
    ∀ t : ℝ≥0, 0 < cellAt α x y l u t → ∀ s ≤ t, ∃ v, 0 < cellAt α x y l v s := by
  classical
  induction u with
  | nil =>
    intro t ht s hst
    refine ⟨[], ?_⟩
    simp only [cellAt, birthTime, zero_le, ite_true, ENNReal.toNNReal_zero, tsub_zero] at ht ⊢
    rw [cell_eq_cellProcess] at ht ⊢
    exact cellProcess_pos_of_le (hy []) hst ht
  | cons j u ih =>
    intro t ht s hst
    have hb : birthTime α x y l (j :: u) ≤ t := by
      by_contra hb
      simp [cellAt, hb] at ht
    have hcell : 0 < cell α x y l (j :: u) (t - (birthTime α x y l (j :: u)).toNNReal) := by
      simpa [cellAt, hb] using ht
    have hbfin : birthTime α x y l (j :: u) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    by_cases hbs : birthTime α x y l (j :: u) ≤ s
    · refine ⟨j :: u, ?_⟩
      rw [cellAt, ite_eq_left hbs]
      rw [cell_eq_cellProcess] at hcell ⊢
      exact cellProcess_pos_of_le (hy _) (tsub_le_tsub_right hst _) hcell
    · -- the mother is alive at the birth time, which lies between `s` and `t`
      have hsplit : birthTime α x y l (j :: u) =
          birthTime α x y l u + negJumpTime (cell α x y l u) j := rfl
      have hufin : birthTime α x y l u ≠ ⊤ := by
        intro h
        rw [hsplit, h, top_add] at hbfin
        exact hbfin rfl
      have hrfin : negJumpTime (cell α x y l u) j ≠ ⊤ := by
        intro h
        rw [hsplit, h, add_top] at hbfin
        exact hbfin rfl
      set b := (birthTime α x y l (j :: u)).toNNReal with hbdef
      have hbt : b ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hbfin]
        exact hb
      have hsb : s ≤ b := by
        have : (s : ℝ≥0∞) < birthTime α x y l (j :: u) := lt_of_not_ge hbs
        rw [← ENNReal.coe_toNNReal hbfin] at this
        exact (ENNReal.coe_lt_coe.mp this).le
      have hmother : 0 < cellAt α x y l u b := by
        have hle : birthTime α x y l u ≤ (b : ℝ≥0∞) := by
          rw [ENNReal.coe_toNNReal hbfin, hsplit]
          exact le_self_add
        rw [cellAt, ite_eq_left hle]
        have he : b - (birthTime α x y l u).toNNReal = (negJumpTime (cell α x y l u) j).toNNReal := by
          rw [show b = (birthTime α x y l u).toNNReal + (negJumpTime (cell α x y l u) j).toNNReal
            from by rw [hbdef, hsplit, ENNReal.toNNReal_add hufin hrfin], add_tsub_cancel_left]
        rw [he]
        exact pos_at_negJumpTime (ENNReal.coe_toNNReal hrfin).symm
      exact ih b hmother s hsb

/-- **Extinction.** With càdlàg drivers, `ϵ > t` if and only if some cell is alive at `t`. -/
theorem lt_extinctionTime_iff {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (t : ℝ≥0) :
    (t : ℝ≥0∞) < extinctionTime α x y l ↔ ∃ u, 0 < cellAt α x y l u t := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hle : extinctionTime α x y l ≤ t :=
      iInf₂_le (f := fun (s : ℝ≥0) (_ : ∀ u, ¬ 0 < cellAt α x y l u s) => (s : ℝ≥0∞)) t
        fun u => not_lt.mpr (hn u)
    exact absurd h (not_lt.mpr hle)
  · rintro ⟨u, hu⟩
    have hb : birthTime α x y l u ≤ t := by
      by_contra hb
      simp [cellAt, hb] at hu
    have hbfin : birthTime α x y l u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    set b := (birthTime α x y l u).toNNReal
    have hbt : b ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hbfin]
      exact hb
    have hcell : 0 < cell α x y l u (t - b) := by simpa [cellAt, hb] using hu
    rw [cell_eq_cellProcess] at hcell
    obtain ⟨v, hv, hIco⟩ := exists_cellProcess_pos_Ico (hy u) hcell
    -- every time in `[t, b + v)` sees the cell `u` alive
    have hgt : t < b + v := by
      calc t = b + (t - b) := (add_tsub_cancel_of_le hbt).symm
        _ < b + v := (add_lt_add_iff_left b).mpr hv
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hgt) (le_iInf₂ fun s hs => ?_)
    by_contra hlt
    have hlt' : s < b + v := ENNReal.coe_lt_coe.mp (lt_of_not_ge hlt)
    rcases le_or_gt s t with hst | hts
    · obtain ⟨w, hw⟩ := exists_alive_of_le hy u t hu s hst
      exact hs w hw
    · apply hs u
      have hbs : birthTime α x y l u ≤ s := hb.trans (ENNReal.coe_le_coe.mpr hts.le)
      rw [cellAt, ite_eq_left hbs, cell_eq_cellProcess]
      refine hIco (s - b) (tsub_le_tsub_right hts.le b) ?_
      rw [tsub_lt_iff_left (hbt.trans hts.le)]
      exact hlt'

end GrowthFragmentationMartingales.N28
