/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.GenMarginal
public import GrowthFragmentationMartingales.Proofs.T42.RankHistory
public import GrowthFragmentationMartingales.Proofs.T42.TiltedCylinder
public import GrowthFragmentationMartingales.Proofs.L32.PastPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N20

open N5 N6

/-- Evaluate a cell at an age measurable in a sigma-field carrying its deterministic evaluations. -/
theorem measurable_cell_history_eval {A : Type*} [MeasurableSpace A]
    {α : ℝ} {X : A → Path} (hX : ∀ s, Measurable (fun a => X a s))
    (hrealize : ∀ a, ∃ z y l, IsCadlag y ∧ X a = cellProcess α z y l)
    {s : A → ℝ≥0} (hs : Measurable s) : Measurable (fun a => X a (s a)) := by
  classical
  have hprefix (a : A) (t : ℝ≥0) (ht : 0 < X a t) : IsCadlag (fun r => X a (min r t)) := by
    obtain ⟨z, y, l, hy, he⟩ := hrealize a
    have hz : 0 < z := by by_contra hn; simp [he, cellProcess, hn] at ht
    rw [he] at ht ⊢
    exact N5.isCadlag_cellProcess_stop hy hz ht
  let cut (t : ℝ≥0) (a : A) : DLoc := if ht : 0 < X a t then
    ⟨fun r => X a (min r t), hprefix a t ht⟩ else ⟨0, IsCadlag.const⟩
  have he (t : ℝ≥0) (a : A) (r : ℝ≥0) :
      (cut t a).1 r = if 0 < X a t then X a (min r t) else 0 := by
    by_cases h : 0 < X a t <;> simp [cut, h]
  have hm (t : ℝ≥0) : Measurable (cut t) := N21.measurable_dloc_of_eval fun r => by
    simp only [he]
    exact (hX _).ite (measurableSet_lt measurable_const (hX _)) measurable_const
  let F (q : ℚ) (a : A) := if s a ≤ Real.toNNReal q then
    ENNReal.ofReal ((cut (Real.toNNReal q) a).1 (s a)) else 0
  have hF (q : ℚ) : Measurable (F q) :=
    ((DLoc.measurable_eval₂.comp ((hm (Real.toNNReal q)).prodMk hs)).ennreal_ofReal).ite
      (measurableSet_le hs measurable_const) measurable_const
  have hval (a : A) : (⨆ q : ℚ, F q a) = ENNReal.ofReal (X a (s a)) := by
    apply le_antisymm
    · apply iSup_le
      intro q
      by_cases hq : s a ≤ Real.toNNReal q
      · simp only [F, hq, ite_true, he, min_eq_left hq]
        split_ifs <;> simp
      · simp [F, hq]
    · by_cases hp : 0 < X a (s a)
      · obtain ⟨z, y, l, hy, hXeq⟩ := hrealize a
        have hz : 0 < z := by by_contra hn; simp [hXeq, cellProcess, hn] at hp
        let d := N5.clockScale α z
        let T := lampertiTotal α y l
        have hdiv {u : ℝ≥0} : (u : ℝ≥0∞) < T / d ↔ (↑(d * u) : ℝ≥0∞) < T := by
          rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (N5.clockScale_pos hz).ne'))
            (Or.inl ENNReal.coe_ne_top), ENNReal.coe_mul, mul_comm]
        have ht : (s a : ℝ≥0∞) < T / d :=
          hdiv.mpr ((N5.cellProcess_pos_iff hy hz _).mp (hXeq ▸ hp))
        obtain ⟨q, _, hsq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ht
        have hsq' := (ENNReal.coe_lt_coe.mp hsq).le
        have hqp : 0 < X a (Real.toNNReal q) :=
          hXeq.symm ▸ (N5.cellProcess_pos_iff hy hz _).mpr (hdiv.mp hq)
        exact le_trans (by simp [F, hsq', he, hqp]) (le_iSup (fun q => F q a) q)
      · simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hp)]
  have hnonneg (a : A) : 0 ≤ X a (s a) := by
    obtain ⟨z, y, l, _, h⟩ := hrealize a
    rw [h, cellProcess]
    split_ifs with hp
    · exact mul_nonneg hp.1.le (Real.exp_pos _).le
    · exact le_rfl
  have hall : Measurable (fun a => (⨆ q : ℚ, F q a).toReal) := (Measurable.iSup hF).ennreal_toReal
  simpa only [hval, ENNReal.toReal_ofReal (hnonneg _)] using hall

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {α x : ℝ}

private theorem realize_cell (h : IsCellDriving c ξ ζ μ) (u : Ulam) (w : Ω) :
    ∃ z y l, IsCadlag y ∧ cell α x (ξ w) (ζ w) u = cellProcess α z y l := by
  refine ⟨initialSize α x (ξ w) (ζ w) u, ξ w u, ζ w u, (h.isDriver u).cadlag w, ?_⟩
  cases u <;> rfl

/-- The birth time of a cell is determined by the generations strictly preceding it. -/
theorem measurable_birthTime_generation (h : IsCellDriving c ξ ζ μ) {n : ℕ} (u : Ulam)
    (hu : u.length ≤ n + 1) :
    Measurable[genFiltration α x ξ ζ n] (fun w => birthTime α x (ξ w) (ζ w) u) := by
  let m := genFiltration α x ξ ζ n
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    have hp : u.length ≤ n := Nat.le_of_succ_le_succ hu
    have hX (s : ℝ≥0) : Measurable[m] (fun w => cell α x (ξ w) (ζ w) u s) :=
      @N21.measurable_cell_eval_generation Ω mΩ α x ξ ζ n u hp s
    have hr := @N21.measurable_ranked_birth_of_cell_history Ω m α
      (fun w => cell α x (ξ w) (ζ w) u) hX (@realize_cell Ω mΩ μ c ξ ζ α x h u) j
    exact (ih (hp.trans (Nat.le_succ n))).add hr.1

/-- Absolute-time observations of cells up to generation `n` are `𝒢_n` observations. -/
theorem measurable_cellAt_generation (h : IsCellDriving c ξ ζ μ) {n : ℕ} {u : Ulam}
    (hu : u.length ≤ n) (t : ℝ≥0) :
    Measurable[genFiltration α x ξ ζ n] (fun w => cellAt α x (ξ w) (ζ w) u t) := by
  let m := genFiltration α x ξ ζ n
  have hb : Measurable[m] (fun w => birthTime α x (ξ w) (ζ w) u) :=
    @measurable_birthTime_generation Ω mΩ μ c ξ ζ α x h n u (hu.trans (Nat.le_succ n))
  have ht : Measurable[m] (fun w => t - (birthTime α x (ξ w) (ζ w) u).toNNReal) :=
    measurable_const.sub hb.ennreal_toNNReal
  exact (@measurable_cell_history_eval Ω m α _ (@N21.measurable_cell_eval_generation Ω mΩ α x ξ ζ n u hu)
    (@realize_cell Ω mΩ μ c ξ ζ α x h u) _ ht).ite (measurableSet_le hb measurable_const) measurable_const

/-- The enriched population restricted to cells of generation at most `n`. -/
@[expose] noncomputable def pastThrough (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) (w : Ω) (s : Iic t) : Measure (ℝ × ℕ) :=
  (enrichedPop α x (ξ w) (ζ w) s).restrict {p | p.2 ≤ n}

theorem measurable_pastThrough_generation (h : IsCellDriving c ξ ζ μ) (t : ℝ≥0) (n : ℕ) :
    Measurable[genFiltration α x ξ ζ n] (pastThrough α x ξ ζ t n) := by
  let m := genFiltration α x ξ ζ n
  apply Measurable.of_eval
  intro s
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hS : MeasurableSet {p : ℝ × ℕ | p.2 ≤ n} := measurableSet_le measurable_snd measurable_const
  have he (w : Ω) : pastThrough α x ξ ζ t n w s A = ∑' u : Ulam,
      if u.length ≤ n then if 0 < cellAt α x (ξ w) (ζ w) u s then
        Measure.dirac (cellAt α x (ξ w) (ζ w) u s, u.length) A else 0 else 0 := by
    classical
    rw [pastThrough, Measure.restrict_apply hA, enrichedPop, Measure.sum_apply _ (hA.inter hS)]
    apply tsum_congr
    intro u
    by_cases hs : 0 < cellAt α x (ξ w) (ζ w) u s <;>
      by_cases hu : u.length ≤ n <;>
      simp [hs, hu, Measure.dirac_apply' _ (hA.inter hS), Measure.dirac_apply' _ hA, Set.indicator]
  simp_rw [he]
  apply Measurable.tsum
  intro u
  by_cases hu : u.length ≤ n
  · simp only [hu, ite_true]
    have hX : Measurable[m] (fun w => cellAt α x (ξ w) (ζ w) u s) :=
      @measurable_cellAt_generation Ω mΩ μ c ξ ζ α x h n u hu s
    exact ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp
      (hX.prodMk measurable_const))).ite (measurableSet_lt measurable_const hX) measurable_const
  · simp only [hu, ite_false]
    exact measurable_const

end GrowthFragmentationMartingales.N20
