/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import GrowthFragmentationMartingales.Proofs.L23.PowerDefect
public import GrowthFragmentationMartingales.Proofs.T68.PopulationFinite

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N20 N26 N28

/-- The subcritical lifetime supremum bound gives a summable family dominating
the upper-root size powers, simultaneously over all observation times. -/
theorem ae_summable_cellAt_power_dominator {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α x p : ℝ} (ha : c.IsAdmissible p) (hx : 0 ≤ x) :
    ∀ᵐ w ∂μ, ∃ d : Ulam → ℝ≥0∞, (∑' u, d u) < ⊤ ∧
      ∀ u t, ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ p) ≤ d u := by
  obtain ⟨q, hq, hκq⟩ := exists_subcritical_power ha.2 (a := 0) ha.2.1
  have hq₀ : 0 < q := (le_max_left _ _).trans_lt hq.1
  obtain ⟨r, hr, hκr⟩ := exists_subcritical_power ha.2 hq.2
  have hqr : q < r := (le_max_right _ _).trans_lt hr.1
  let D (w : Ω) (u : Ulam) := cellSupPower q (cell α x (ξ w) (ζ w) u)
  have hD : ∀ᵐ w ∂μ, (∑' u, D w u) ≠ ⊤ :=
    ae_tsum_cellSupPower_ne_top hq₀ hqr hκq hκr ha.1 h
  filter_upwards [hD] with w hw
  refine ⟨fun u => D w u ^ (p / q), ?_, fun u t => ?_⟩
  · have hr' : 1 ≤ p / q := (le_div_iff₀ hq₀).mpr (by simpa using hq.2.le)
    exact (N19.tsum_rpow_le_rpow_tsum (D w) hr').trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hr') hw)
  · let z := cellAt α x (ξ w) (ζ w) u t
    have hz : 0 ≤ z := cellAt_nonneg hx _ _ _ _
    have hb : birthWeight q z ≤ D w u := by
      unfold z cellAt
      split_ifs
      · exact birthWeight_le_cellSupPower hq₀ (isRightContinuous_cell_all
          (fun v => (h.isDriver v).cadlag w) u) _
      · simp [birthWeight]
    have hpos : 0 < p / q := div_pos ha.2.1 hq₀
    have he : birthWeight q z ^ (p / q) = ENNReal.ofReal (z ^ p) := by
      rcases hz.eq_or_lt with hz | hz
      · simp [← hz, birthWeight, ENNReal.zero_rpow_of_pos hpos, Real.zero_rpow ha.2.1.ne']
      · rw [birthWeight, ite_eq_left hz, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hz _),
          ← Real.rpow_mul hz.le, show q * (p / q) = p by field_simp]
    rw [← he]
    exact ENNReal.rpow_le_rpow hb hpos.le

/-- A fixed positive cutoff can retain only finitely many labels of the
ordinary continuous population, even if it is observed over all heights. -/
theorem ae_finite_labels_ever_above {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α x p : ℝ} (ha : c.IsAdmissible p) (hx : 0 ≤ x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ w ∂μ, {u : Ulam | ∃ t, δ ≤ cellAt α x (ξ w) (ζ w) u t}.Finite := by
  filter_upwards [ae_summable_cellAt_power_dominator h (α := α) ha hx] with w ⟨d, hd, hdom⟩
  refine (ENNReal.finite_const_le_of_tsum_ne_top hd.ne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ p)).ne').subset ?_
  rintro u ⟨t, ht⟩
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le ht ha.2.1.le)).trans (hdom u t)

/-- For each error tolerance one finite set of labels controls the
discarded power uniformly over all heights under the ordinary law. -/
theorem ae_exists_finset_cellAt_power_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α x p : ℝ} (ha : c.IsAdmissible p) (hx : 0 ≤ x) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Finset Ulam, ∀ t,
      (∑' u : {u : Ulam // u ∉ F}, ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ p)) ≤ ε := by
  filter_upwards [ae_summable_cellAt_power_dominator h (α := α) ha hx] with w ⟨d, hd, hdom⟩
  intro ε hε
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hd.ne).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨F, fun t => (ENNReal.tsum_le_tsum fun u : {u : Ulam // u ∉ F} => hdom u.val t).trans hF⟩

/-- The area bias preserves the simultaneous ordinary bounds for the
continuous population. -/
theorem ae_areaTilted_summable_cellAt_power_dominator {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α p r : ℝ} (ha : c.IsAdmissible p)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ r Ar P) :
    ∀ᵐ w ∂P, ∃ d : Ulam → ℝ≥0∞, (∑' u, d u) < ⊤ ∧
      ∀ u t, ENNReal.ofReal (cellAt α 1 (ξ w.1) (ζ w.1) u t ^ p) ≤ d u :=
  T68.ae_areaTilted_of_ae hP (ae_summable_cellAt_power_dominator h ha zero_le_one)

end GrowthFragmentationMartingales.T68R
