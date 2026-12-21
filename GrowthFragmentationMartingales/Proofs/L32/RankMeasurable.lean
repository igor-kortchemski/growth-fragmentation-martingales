/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Path} {b : Ω → ℕ → ℝ≥0}

private def firstOccurrence (b : Ω → ℕ → ℝ≥0) (w : Ω) (n : ℕ) : Prop :=
  ∀ k : Fin n, b w k ≠ b w n

private def ahead (X : Ω → Path) (b : Ω → ℕ → ℝ≥0) (w : Ω) (n k : ℕ) : Prop :=
  firstOccurrence b w k ∧
    (negJump (X w) (b w n) < negJump (X w) (b w k) ∨
      (negJump (X w) (b w k) = negJump (X w) (b w n) ∧ b w n < b w k))

omit [MeasurableSpace Ω] in
private theorem count_ahead (w : Ω) (n : ℕ) (hn : 0 < negJump (X w) (b w n))
    (hcover : ∀ s, 0 < negJump (X w) s → ∃ k, b w k = s) :
    {k | ahead X b w n k}.encard =
      {s | negJump (X w) (b w n) < negJump (X w) s ∨
        (negJump (X w) s = negJump (X w) (b w n) ∧ b w n < s)}.encard := by
  classical
  let S := {k | ahead X b w n k}
  let T := {s | negJump (X w) (b w n) < negJump (X w) s ∨
    (negJump (X w) s = negJump (X w) (b w n) ∧ b w n < s)}
  have hinj : InjOn (b w) S := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.1 ⟨i, h⟩ hij).elim
    · exact h
    · exact (hi.1 ⟨j, h⟩ hij.symm).elim
  have he : b w '' S = T := by
    ext s
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk.2
    · intro hs
      have hp : 0 < negJump (X w) s :=
        hs.elim (fun h => hn.trans h) (fun h => h.1.symm ▸ hn)
      let k := Nat.find (hcover s hp)
      have hk : b w k = s := Nat.find_spec (hcover s hp)
      refine ⟨k, ⟨?_, ?_⟩, hk⟩
      · intro i hi
        exact Nat.find_min (hcover s hp) i.2 (hi.trans hk)
      · rw [hk]
        exact hs
  change S.encard = T.encard
  rw [← he, hinj.encard_image]

private theorem measurableSet_rank (hb : ∀ n, Measurable (fun w => b w n))
    (hm : ∀ n, Measurable (fun w => negJump (X w) (b w n)))
    (hcover : ∀ w s, 0 < negJump (X w) s → ∃ n, b w n = s) (j n : ℕ) :
    MeasurableSet {w | IsRankedNegJump (X w) j (b w n)} := by
  classical
  let N (w : Ω) := ∑' k : ℕ, if ahead X b w n k then (1 : ℝ≥0∞) else 0
  have hN : Measurable N := by
    apply Measurable.tsum
    intro k
    refine measurable_const.ite ?_ measurable_const
    have hfirst : MeasurableSet {w | firstOccurrence b w k} := by
      rw [show {w | firstOccurrence b w k} = ⋂ i : Fin k, {w | b w i = b w k}ᶜ by
        ext w
        simp [firstOccurrence]]
      exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (hb i) (hb k)).compl
    have hlt : MeasurableSet {w | b w n < b w k} := measurableSet_lt (hb n) (hb k)
    exact hfirst.inter ((measurableSet_lt (hm n) (hm k)).union
      ((measurableSet_eq_fun (hm k) (hm n)).inter hlt))
  have he : {w | IsRankedNegJump (X w) j (b w n)} =
      {w | 0 < negJump (X w) (b w n)} ∩ {w | N w = (j : ℝ≥0∞)} := by
    ext w
    change (_ ∧ _) ↔ _ ∧ _
    apply and_congr_right
    intro hp
    have hc : N w = ({k : ℕ | ahead X b w n k}.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : ℕ => (1 : ℝ≥0∞))]
      rfl
    change _ = _ ↔ N w = _
    rw [hc, count_ahead w n hp (hcover w)]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [he]
  exact (measurableSet_lt measurable_const (hm n)).inter (measurableSet_eq_fun hN measurable_const)

/-- Measurability of ranked birth times and sizes from a countable measurable cover
of the positive birth marks. The cover can list the same jump more than once. -/
theorem measurable_rankedNegJump_of_cover
    (hb : ∀ n, Measurable (fun w => b w n))
    (hm : ∀ n, Measurable (fun w => negJump (X w) (b w n)))
    (hcover : ∀ w s, 0 < negJump (X w) s → ∃ n, b w n = s) (j : ℕ) :
    Measurable (fun w => negJumpTime (X w) j) ∧
      Measurable (fun w => negJumpSize (X w) j) := by
  classical
  let C (n : ℕ) := {w | IsRankedNegJump (X w) j (b w n)}
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_rank hb hm hcover j n
  let T (w : Ω) := ⨅ n, if w ∈ C n then (b w n : ℝ≥0∞) else ⊤
  let V (w : Ω) := ⨆ n, if w ∈ C n then ENNReal.ofReal (negJump (X w) (b w n)) else 0
  have hT : Measurable T := Measurable.iInf fun n =>
    (measurable_coe_nnreal_ennreal.comp (hb n)).ite (hC n) measurable_const
  have hV : Measurable V := Measurable.iSup fun n => (hm n).ennreal_ofReal.ite (hC n) measurable_const
  have he (w : Ω) : negJumpTime (X w) j = T w ∧ negJumpSize (X w) j = (V w).toReal := by
    by_cases hw : ∃ s, IsRankedNegJump (X w) j s
    · obtain ⟨s, hs⟩ := hw
      obtain ⟨n, hn⟩ := hcover w s hs.1
      have hn' : w ∈ C n := by
        change IsRankedNegJump _ _ (b w n)
        rwa [hn]
      constructor
      · rw [negJumpTime_of_rank hs]
        apply le_antisymm
        · apply le_iInf
          intro k
          by_cases hk : w ∈ C k
          · rw [ite_eq_left hk, isRankedNegJump_unique hs hk]
          · rw [ite_eq_right hk]
            exact le_top
        · exact iInf_le_of_le n (by rw [ite_eq_left hn', hn])
      · rw [negJumpSize_of_rank hs, show V w = ENNReal.ofReal (negJump (X w) s) by
          apply le_antisymm
          · apply iSup_le
            intro k
            by_cases hk : w ∈ C k
            · rw [ite_eq_left hk, isRankedNegJump_unique hs hk]
            · rw [ite_eq_right hk]
              exact zero_le
          · exact le_iSup_of_le n (by rw [ite_eq_left hn', hn])]
        exact (ENNReal.toReal_ofReal hs.1.le).symm
    · have hnot (n : ℕ) : w ∉ C n := fun h => hw ⟨b w n, h⟩
      have ht : negJumpTime (X w) j = ⊤ := by
        apply top_unique
        exact le_iInf fun s => le_iInf fun hs => (hw ⟨s, hs⟩).elim
      exact ⟨by simp [ht, T, hnot], by simp [negJumpSize, hw, V, hnot]⟩
  constructor
  · rw [show (fun w => negJumpTime (X w) j) = T from funext fun w => (he w).1]
    exact hT
  · rw [show (fun w => negJumpSize (X w) j) = fun w => (V w).toReal from funext fun w => (he w).2]
    exact hV.ennreal_toReal

end GrowthFragmentationMartingales.N6
