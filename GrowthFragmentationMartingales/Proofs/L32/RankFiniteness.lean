/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

open N5

/-- Almost surely, every cell has finite jump-power sum at the root exponent.
The estimate applies simultaneously over the tree, including cells with a
random starting size. -/
theorem ae_cell_jumpPowerSum_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (α x : ℝ) :
    ∀ᵐ w ∂μ, ∀ u : Ulam, jumpPowerSum (cell α x (ξ w) (ζ w) u) q ⊤ ≠ ⊤ := by
  apply ae_all_iff.mpr
  intro u
  have hh : ∫⁻ w, driverJumpPowerSum q (ξ w u) (ζ w u) ⊤ ∂μ = 1 :=
    lintegral_driverJumpPowerSum_top (h.isDriver u) hq hneg
  have hm : Measurable (fun w => driverJumpPowerSum q (ξ w u) (ζ w u) ⊤) :=
    (measurable_driverJumpPowerSum q ⊤).comp
    ((h.isDriver u).measurable_lifetime.prodMk (N4.measurable_driverPath (h.isDriver u)))
  filter_upwards [ae_lt_top hm (by rw [hh]; exact ENNReal.one_ne_top)] with w hw
  let z := initialSize α x (ξ w) (ζ w) u
  have he : cell α x (ξ w) (ζ w) u = cellProcess α z (ξ w u) (ζ w u) := by
    cases u <;> rfl
  by_cases hz : 0 < z
  · rw [he, jumpPowerSum_top_eq_driver ((h.isDriver u).cadlag w) hz]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.ne
  · simp [he, cellProcess, hz, jumpPowerSum, negJump]

/-- Cutting off a cell's past can only decrease its remaining jump-power sum. -/
theorem jumpPowerSum_cellProcess_restart_le {α x q : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y l t) :
    let a := inverseClock (-α) y (clockScale α x * t)
    jumpPowerSum (cellProcess α (cellProcess α x y l t) (futurePath y a) (l - a)) q ⊤ ≤
      jumpPowerSum (cellProcess α x y l) q ⊤ := by
  classical
  dsimp only
  unfold jumpPowerSum
  refine ENNReal.summable.tsum_le_tsum_of_inj (fun s : ℝ≥0 => t + s)
    (fun _ _ h => add_left_cancel h) (fun _ _ => zero_le) ?_ ENNReal.summable
  intro s
  by_cases hs : 0 < s
  · have he := negJump_cellProcess_restart hy hx ht hs
    have ht' : 0 < t + s := by positivity
    simp only [hs, ht', le_top, true_and, he]
    exact le_rfl
  · simp [hs]

/-- The daughters born strictly after the cut and those born to the restarted
mother are in bijection on their realized ranks. -/
theorem exists_equiv_restart_ranks {α x q : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hq : 0 ≤ q) {t : ℝ≥0}
    (ht : 0 < cellProcess α x y l t) (hf : jumpPowerSum (cellProcess α x y l) q ⊤ ≠ ⊤) :
    let f := cellProcess α x y l
    let a := inverseClock (-α) y (clockScale α x * t)
    let g := cellProcess α (f t) (futurePath y a) (l - a)
    ∃ e : {j : ℕ // ∃ s, IsRankedNegJump g j s} ≃
        {j : ℕ // ∃ s > t, IsRankedNegJump f j s},
      ∀ j, negJumpTime f (e j) = (t : ℝ≥0∞) + negJumpTime g j ∧
        negJumpSize f (e j) = negJumpSize g j := by
  classical
  let f := cellProcess α x y l
  let a := inverseClock (-α) y (clockScale α x * t)
  let g := cellProcess α (f t) (futurePath y a) (l - a)
  let I := {j : ℕ // ∃ s, IsRankedNegJump g j s}
  let J := {j : ℕ // ∃ s > t, IsRankedNegJump f j s}
  have hg : jumpPowerSum g q ⊤ ≠ ⊤ :=
    ne_top_of_le_ne_top hf (jumpPowerSum_cellProcess_restart_le hy hx ht)
  let b (j : I) := j.2.choose
  have hb (j : I) : IsRankedNegJump g j (b j) := j.2.choose_spec
  have hb0 (j : I) : 0 < b j := by
    apply pos_of_ne_zero
    intro h
    have hh := (hb j).1
    rw [h, negJump_zero] at hh
    exact (lt_irrefl _) hh
  have hex (j : I) : ∃ k, IsRankedNegJump f k (t + b j) :=
    (existsUnique_rank_cellProcess_restart hy hx hq ht hf (hb j)).exists
  let R (j : I) : J := ⟨(hex j).choose, t + b j, lt_add_of_pos_right _ (hb0 j), (hex j).choose_spec⟩
  have hR (j : I) : IsRankedNegJump f (R j) (t + b j) := (hex j).choose_spec
  have hRi : Function.Injective R := by
    intro i j h
    have hh := hR j
    rw [← h] at hh
    have he := add_left_cancel (isRankedNegJump_unique (hR i) hh)
    apply Subtype.ext
    have hi := (hb i).2
    rw [he] at hi
    exact Nat.cast_inj.mp (hi.symm.trans (hb j).2)
  have hRs : Function.Surjective R := by
    intro j
    obtain ⟨u, htu, hu⟩ := j.2
    let s := u - t
    have hs : 0 < s := tsub_pos_of_lt htu
    have he : t + s = u := add_tsub_cancel_of_le htu.le
    have hp : 0 < negJump g s := by
      rw [← negJump_cellProcess_restart hy hx ht hs, he]
      exact hu.1
    obtain ⟨k, hk⟩ := exists_rank_of_jumpPowerSum_ne_top hq hg hp
    let i : I := ⟨k, s, hk⟩
    have hbi : b i = s := isRankedNegJump_unique (hb i) hk
    have hh := (hR i).2
    rw [hbi, he] at hh
    exact ⟨i, Subtype.ext (Nat.cast_inj.mp (hh.symm.trans hu.2))⟩
  refine ⟨Equiv.ofBijective R ⟨hRi, hRs⟩, fun j => ?_⟩
  change negJumpTime f (R j) = _ ∧ negJumpSize f (R j) = _
  rw [negJumpTime_of_rank (hR j), negJumpTime_of_rank (hb j), ENNReal.coe_add,
    negJumpSize_of_rank (hR j), negJumpSize_of_rank (hb j)]
  exact ⟨rfl, negJump_cellProcess_restart hy hx ht (hb0 j)⟩

end GrowthFragmentationMartingales.N6
