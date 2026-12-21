/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SpineLaw
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)

namespace GrowthFragmentationMartingales.N21

/-- Each birth mark can be recovered from a rationally stopped live prefix.
This also gives measurability on the cell's evaluation sigma-field when the
whole cell fails to have a finite left limit at its lifetime. -/
theorem measurable_ranked_birth_of_cell_history {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} {X : Ω → Path} (hX : ∀ t, Measurable (fun w => X w t))
    (hrealize : ∀ w, ∃ z y l, IsCadlag y ∧ X w = cellProcess α z y l) (j : ℕ) :
    Measurable (fun w => negJumpTime (X w) j) ∧ Measurable (fun w => negJumpSize (X w) j) := by
  classical
  have hprefix (w : Ω) (t : ℝ≥0) (ht : 0 < X w t) : IsCadlag (fun r => X w (min r t)) := by
    obtain ⟨z, y, l, hy, he⟩ := hrealize w
    have hz : 0 < z := by
      by_contra hn
      simp [he, cellProcess, hn] at ht
    simp only [he] at ht ⊢
    exact N5.isCadlag_cellProcess_stop hy hz ht
  let cut (t : ℝ≥0) (w : Ω) : DLoc := if ht : 0 < X w t then
    ⟨fun r => X w (min r t), hprefix w t ht⟩ else ⟨0, IsCadlag.const⟩
  have hcut_eq (t : ℝ≥0) (w : Ω) (r : ℝ≥0) :
      (cut t w).1 r = if 0 < X w t then X w (min r t) else 0 := by
    by_cases h : 0 < X w t <;> simp [cut, h]
  have hcut (t : ℝ≥0) : Measurable (cut t) := measurable_dloc_of_eval fun r => by
    simp only [hcut_eq]
    exact (hX (min r t)).ite (measurableSet_lt measurable_const (hX t)) measurable_const
  let idx (n : ℕ) := (Encodable.decode₂ (ℚ × ℕ) n).getD (0, 0)
  let t (n : ℕ) : ℝ≥0 := Real.toNNReal (idx n).1
  let b (w : Ω) (n : ℕ) : ℝ≥0 :=
    if 0 < X w (t n) then min ((localJumpTimeCover (idx n).2 (cut (t n) w)).untopD 0) (t n) else 0
  have hb (n : ℕ) : Measurable (fun w => b w n) :=
    ((((localJumpTimeCover_spec.1 (idx n).2).untopD 0).comp (hcut (t n))).min
      measurable_const).ite (measurableSet_lt measurable_const (hX (t n))) measurable_const
  have hmark (w : Ω) (n : ℕ) : negJump (X w) (b w n) = negJump (cut (t n) w).1 (b w n) := by
    by_cases h : 0 < X w (t n)
    · have hle : b w n ≤ t n := by simp [b, h]
      rw [show (cut (t n) w).1 = (fun r => X w (min r (t n))) from
        funext fun r => by rw [hcut_eq, ite_eq_left h]]
      rw [N6.negJump_stop (hprefix w (t n) h), ite_eq_left hle]
    · simp [b, h, N6.negJump_zero]
  have hm (n : ℕ) : Measurable (fun w => negJump (X w) (b w n)) := by
    simp_rw [hmark]
    let F (w : Ω) := (cut (t n) w, b w n)
    have hF : Measurable F := (hcut _).prodMk (hb n)
    have hv := DLoc.measurable_eval₂.comp hF
    have hl := (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂
      fun f => f.2).comp hF
    exact (hl.sub hv).ite
      ((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv hl)) measurable_const
  apply N6.measurable_rankedNegJump_of_cover hb hm
  intro w s hs
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    simp [N6.negJump_zero] at hs
  have hsX : 0 < X w s := by
    unfold negJump at hs
    split_ifs at hs with h
    · exact h.1
    · exact (lt_irrefl _ hs).elim
  obtain ⟨q, hsq, hq⟩ : ∃ q : ℚ, s < Real.toNNReal q ∧ 0 < X w (Real.toNNReal q) := by
    obtain ⟨z, y, l, hy, he⟩ := hrealize w
    have hz : 0 < z := by
      by_contra hn
      simp [he, cellProcess, hn] at hsX
    let d := N5.clockScale α z
    let T := lampertiTotal α y l
    have hdiv {u : ℝ≥0} : (u : ℝ≥0∞) < T / d ↔ (↑(d * u) : ℝ≥0∞) < T := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (N5.clockScale_pos hz).ne'))
        (Or.inl ENNReal.coe_ne_top), ENNReal.coe_mul, mul_comm]
    have hs' : (s : ℝ≥0∞) < T / d :=
      hdiv.mpr ((N5.cellProcess_pos_iff hy hz s).mp (he ▸ hsX))
    obtain ⟨q, _, hsq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hs'
    exact ⟨q, ENNReal.coe_lt_coe.mp hsq, he.symm ▸ (N5.cellProcess_pos_iff hy hz _).mpr (hdiv.mp hq)⟩
  let u := Real.toNNReal (q : ℝ)
  have hc : 0 < negJump (cut u w).1 s := by
    rw [show (cut u w).1 = (fun r => X w (min r u)) from
      funext fun r => by rw [hcut_eq, ite_eq_left hq]]
    rwa [N6.negJump_stop (hprefix w u hq), ite_eq_left hsq.le]
  have hdiff : (cut u w).1 s ≠ Function.leftLim (cut u w).1 s := by
    intro he
    simp [negJump, he] at hc
  obtain ⟨i, hi⟩ := localJumpTimeCover_spec.2 (cut u w) s hs0 hdiff
  refine ⟨Encodable.encode (q, i), ?_⟩
  have hidx : idx (Encodable.encode (q, i)) = (q, i) := by
    dsimp only [idx]
    rw [Encodable.encodek₂]
    rfl
  simp only [b, t, hidx, hq, ite_true]
  rw [show Real.toNNReal (q : ℝ) = u from rfl, hi, WithTop.untopD_coe, min_eq_left hsq.le]

end GrowthFragmentationMartingales.N21
