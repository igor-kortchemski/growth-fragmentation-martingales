/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.TurnWindow

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Choose a shrinking tolerance when the exceptional probabilities vanish
at every fixed positive tolerance. -/
theorem exists_shrinking_window (F : ℕ → ℝ → ℝ≥0∞)
    (hmono : ∀ p, Antitone (F p)) (hbound : ∀ p r, F p r ≤ 1)
    (hlim : ∀ r > 0, Tendsto (fun p => F p r) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun p => F p (δ p)) atTop (𝓝 0) := by
  let G (p : ℕ) := {r : ℝ | 0 ≤ r ∧ F p r ≤ ENNReal.ofReal r}
  have hG (p : ℕ) : BddBelow (G p) := ⟨0, fun _ h => h.1⟩
  have hn (p : ℕ) : (G p).Nonempty := ⟨1, zero_le_one, by simpa using hbound p 1⟩
  have h0 (p : ℕ) : 0 ≤ sInf (G p) := le_csInf (hn p) (fun _ h => h.1)
  have hInf : Tendsto (fun p => sInf (G p)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (h0 p), ?_⟩
    intro b hb
    have hh : 0 < b / 2 := half_pos hb
    have HB : 0 < ENNReal.ofReal (b / 2) := ENNReal.ofReal_pos.mpr hh
    filter_upwards [(hlim _ hh).eventually (gt_mem_nhds HB)] with p hp
    exact (csInf_le (hG p) (show b / 2 ∈ G p from ⟨hh.le, hp.le⟩)).trans_lt (half_lt_self hb)
  let δ (p : ℕ) : ℝ := sInf (G p) + (p + 1 : ℝ)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have H := tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
    simpa only [zero_add, δ, Function.comp_apply] using hInf.add H
  have hUpper : Tendsto (fun p => ENNReal.ofReal (δ p)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hδ
  refine ⟨δ, hδ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => bot_le) ?_⟩
  intro p
  have hlt : sInf (G p) < δ p := lt_add_of_pos_right _ (by positivity)
  obtain ⟨r, hr, hrd⟩ := exists_lt_of_csInf_lt (hn p) hlt
  exact (hmono p hrd.le).trans (hr.2.trans (ENNReal.ofReal_le_ofReal hrd.le))

end GrowthFragmentationMartingales.T68
