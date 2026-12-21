/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.RestartSeedRepresentation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations Topology
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

/-- Countably many vanishing bad-event estimates can be included in the
same representation as the peeling paths, for every starting index. -/
theorem exists_restart_input_coupling_avoiding
    {C D I : Type} [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace D] [StandardBorelSpace D] [Countable I]
    {μ : ℕ → Measure C} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure D} [IsProbabilityMeasure ν]
    {Y : ℕ → C → Path} {Z : D → Path} (h : TendstoInLaw atTop μ Y ν Z)
    (B : I → ℕ → Set C) (hB : ∀ i, Tendsto (fun n => μ n (B i n)) atTop (𝓝 0)) :
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    ∃ (X : ℕ → unitInterval × unitInterval → C) (L : unitInterval × unitInterval → D),
      (∀ n, MeasurePreserving (X n) P (μ n)) ∧ MeasurePreserving L P ν ∧
      ∀ᵐ w ∂P, J1Tendsto (fun n => Y n (X n w)) (Z (L w)) ∧
        ∀ i, ∀ᶠ n in atTop, X n w ∉ B i n := by
  intro P
  obtain ⟨e, he⟩ := exists_injective_nat I
  let E (j n : ℕ) := toMeasurable (μ n) (if hj : j ∈ range e then B hj.choose n else ∅)
  have hE (j n : ℕ) : MeasurableSet (E j n) := measurableSet_toMeasurable _ _
  have hlimit (j : ℕ) : Tendsto (fun n => μ n (E j n)) atTop (𝓝 0) := by
    by_cases hj : j ∈ range e
    · simpa only [E, dite_eq_left hj, measure_toMeasurable] using hB hj.choose
    · simp only [E, dite_eq_right hj, measure_toMeasurable, measure_empty]
      exact tendsto_const_nhds
  let weight (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hweight (j : ℕ) : 0 < weight j := by dsimp [weight]; positivity
  have hwone (j : ℕ) : weight j ≤ 1 := by dsimp [weight]; exact div_le_one_of_le₀ (by simp) (by positivity)
  have hwlim : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S' (n : ℕ) (c : C) := ⨆ j : ℕ, if c ∈ E j n then ENNReal.ofReal (weight j) else 0
  let S (n : ℕ) (c : C) := (S' n c).toReal
  have hbound n c : S' n c ≤ 1 := by
    apply iSup_le
    intro j
    split
    · simpa using ENNReal.ofReal_le_ofReal (hwone j)
    · exact bot_le
  have hS (n : ℕ) : Measurable (S n) := by
    exact (Measurable.iSup fun j =>
      measurable_const.ite (hE j n) measurable_const).ennreal_toReal
  have hSB (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => μ n {c | ε < dist (S n c) 0}) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hwlim.eventually_lt_const hε)
    have hsum : Tendsto (fun n => ∑ j ∈ Finset.range N, μ n (E j n)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum (Finset.range N) fun j _ => hlimit j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun n => ?_)
    refine (measure_mono (show {c | ε < dist (S n c) 0} ⊆ ⋃ j ∈ Finset.range N, E j n from ?_)).trans
      (measure_biUnion_finset_le _ _)
    intro c hc
    by_contra hn
    have H : S' n c ≤ ENNReal.ofReal ε := by
      refine iSup_le fun j => ?_
      split
      · rename_i hj
        have hle : N ≤ j := le_of_not_gt (fun h => hn (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr h, hj⟩))
        exact ENNReal.ofReal_le_ofReal (hN j hle).le
      · exact bot_le
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    change ε < dist (S n c) 0 at hc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hc
    exact hc.not_ge (by simpa only [ENNReal.toReal_ofReal hε.le] using H')
  have hjoint := (h.prodMk_const (fun n => (hS n).aemeasurable) hSB).map_mark
    (k := Prod.snd) continuous_snd measurable_snd
  obtain ⟨X, L, hX, hL, hconv⟩ := exists_restart_input_coupling_with_mark hjoint
  refine ⟨X, L, hX, hL, ?_⟩
  filter_upwards [hconv] with w ⟨hw, hmark⟩
  refine ⟨hw, fun i => ?_⟩
  filter_upwards [hmark.eventually_lt_const (hweight (e i))] with n hn
  intro hbad
  have hj : e i ∈ range e := ⟨i, rfl⟩
  have hcast : hj.choose = i := he hj.choose_spec
  have hbad' : X n w ∈ E (e i) n := by
    simp only [E, dite_eq_left hj, hcast]
    exact subset_toMeasurable _ _ hbad
  have hle : ENNReal.ofReal (weight (e i)) ≤ S' n (X n w) := by
    calc
      ENNReal.ofReal (weight (e i)) =
          (if X n w ∈ E (e i) n then ENNReal.ofReal (weight (e i)) else 0) :=
        (ite_eq_left hbad').symm
      _ ≤ S' n (X n w) :=
        le_iSup (fun j => if X n w ∈ E j n then ENNReal.ofReal (weight j) else 0) (e i)
  exact hn.not_ge (by
    simpa only [S, ENNReal.toReal_ofReal (hweight (e i)).le] using
      ENNReal.toReal_mono (ne_of_lt ((hbound n (X n w)).trans_lt ENNReal.one_lt_top)) hle)

end GrowthFragmentationMartingales.T68W
