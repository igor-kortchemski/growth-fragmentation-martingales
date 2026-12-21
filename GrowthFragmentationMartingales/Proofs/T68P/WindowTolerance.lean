/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling

/-!
Use the diagonal window estimates at matched positive masses and a moving cutoff.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R T68W

private noncomputable def windowTol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- The countable good-window subsequence gives arbitrarily accurate
continuation masses for any matched siblings with strict cutoff margins. -/
theorem exists_eventually_good_window_tolerance_of_matched_masses
    {m : ℕ → BMap} {p K t : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (slot : ℕ → Bool → ℕ)
    {b : ℝ} (hb : 0 < b) (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {x : Bool → ℝ} (hx : ∀ i, b < x i)
    (hxlim : ∀ i, Tendsto (fun n => (daughterHalfPerim (m n) (t n + 1) (slot n i) 0 : ℝ) / p n)
      atTop (𝓝 (x i)))
    (hwin : ∀ k i, ∀ᶠ n in atTop,
      (1 / ((k : ℝ) + 1)) * p n ≤ daughterHalfPerim (m n) (t n + 1) (slot n i) 0 →
      (daughterHalfPerim (m n) (t n + 1) (slot n i) 0 : ℝ) ≤ ((k : ℝ) + 1) * p n →
      ¬ DaughterWindowBad (m n) (t n + 1) (slot n i) ((1 / ((k : ℝ) + 1)) * p n)) :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ᶠ n in atTop,
      δ * p n ≤ (K n : ℝ) + 1 ∧ ∀ i,
      (K n : ℝ) + δ * p n ≤ daughterHalfPerim (m n) (t n + 1) (slot n i) 0 ∧
        ¬ DaughterWindowBad (m n) (t n + 1) (slot n i) (δ * p n) := by
  intro ε hε
  have ht : Tendsto windowTol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have htol : ∀ᶠ k in atTop, windowTol k < ε ∧ windowTol k < b ∧
      windowTol k < x false - b ∧ windowTol k < x true - b ∧
      x false < (k : ℝ) + 1 ∧ x true < (k : ℝ) + 1 := by
    filter_upwards [ht.eventually_lt_const hε, ht.eventually_lt_const hb,
      ht.eventually_lt_const (sub_pos.mpr (hx false)), ht.eventually_lt_const (sub_pos.mpr (hx true)),
      hM.eventually_gt_atTop (x false), hM.eventually_gt_atTop (x true)] with k h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨k, hkε, hkb, hk₀, hk₁, hM₀, hM₁⟩ := htol.exists
  let δ := windowTol k
  refine ⟨δ, ⟨by unfold δ windowTol; positivity, hkε⟩, ?_⟩
  let B (i : Bool) (n : ℕ) := (daughterHalfPerim (m n) (t n + 1) (slot n i) 0 : ℝ) / p n
  let a (n : ℕ) := (K n : ℝ) / p n
  have hq (n : ℕ) : 0 < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
  have hkx (i : Bool) : δ < x i := hkb.trans (hx i)
  have hkb' (i : Bool) : b + δ < x i := by
    cases i
    · linarith only [hk₀]
    · linarith only [hk₁]
  have hMx (i : Bool) : x i < (k : ℝ) + 1 := by cases i <;> assumption
  have hR (i : Bool) : ∀ᶠ n in atTop, a n + δ < B i n ∧ δ < B i n ∧ B i n < (k : ℝ) + 1 := by
    have hgap := ((hxlim i).sub (hK.add (tendsto_const_nhds (x := δ)))).eventually_const_lt
      (sub_pos.mpr (hkb' i))
    filter_upwards [hgap, (hxlim i).eventually_const_lt (hkx i), (hxlim i).eventually_lt_const (hMx i)] with n hgap hl hu
    exact ⟨sub_pos.mp hgap, hl, hu⟩
  filter_upwards [hK.eventually_const_lt hkb, eventually_all.mpr hR,
    eventually_all.mpr (hwin k)] with n hn hR' hW
  have ha := (lt_div_iff₀ (hq n)).mp hn
  refine ⟨ha.le.trans (le_add_of_nonneg_right zero_le_one), fun i => ?_⟩
  have hD := (lt_div_iff₀ (hq n)).mp (hR' i).2.1
  have hU := (div_lt_iff₀ (hq n)).mp (hR' i).2.2
  have hG := (lt_div_iff₀ (hq n)).mp (hR' i).1
  change ((K n : ℝ) / p n + δ) * p n < _ at hG
  rw [add_mul, div_mul_cancel₀ _ (hq n).ne'] at hG
  exact ⟨hG.le, hW i hD.le hU.le⟩

end GrowthFragmentationMartingales.T68P
