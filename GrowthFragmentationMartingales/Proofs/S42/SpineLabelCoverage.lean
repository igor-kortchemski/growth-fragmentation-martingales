/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SpinePopulationReadback
public import GrowthFragmentationMartingales.Proofs.T42.SwitchLabels
public import BGW.Skorokhod.JumpDetection

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (jumpSize finite_setOf_jump_gt_cadlag)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N21

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
variable {ℓ : ℕ → ℕ} {n : ℕ}

theorem labelDaughter_some_spec {r j : ℕ}
    (h : labelDaughter α x y ζ ℓ n r = some j) :
    j ∈ labelSet α x y ζ ℓ n ∧ labelRank α x y ζ ℓ n j = r := by
  unfold labelDaughter at h
  split_ifs at h with hh
  · exact Option.some.inj h ▸ hh.choose_spec

private theorem labelRank_inj_of_eq {i j r : ℕ}
    (hfin : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n) ≠ ⊤)
    (hi : i ∈ labelSet α x y ζ ℓ n) (hj : j ∈ labelSet α x y ζ ℓ n)
    (hiR : labelRank α x y ζ ℓ n i = r) (hjR : labelRank α x y ζ ℓ n j = r) :
    i = j := by
  let f := cell α x y ζ (leafAncestor ℓ n)
  let z := taggedJumpSize α x y ζ ℓ n
  let A := labelSet α x y ζ ℓ n
  let P (k : ℕ) := {v ∈ A | z k < z v ∨ (z v = z k ∧ negJumpTime f k < negJumpTime f v)}
  have hlt {a b : ℕ} (h : b ∈ P a) : P b ⊂ P a := by
    refine Set.ssubset_iff_exists.mpr ⟨?_, b, h, ?_⟩
    · intro v hv
      rcases h with ⟨_, h | ⟨h, ht⟩⟩ <;> rcases hv with ⟨hv, hh | ⟨hh, ht'⟩⟩
      · exact ⟨hv, Or.inl (h.trans hh)⟩
      · exact ⟨hv, Or.inl (hh ▸ h)⟩
      · exact ⟨hv, Or.inl (h ▸ hh)⟩
      · exact ⟨hv, Or.inr ⟨hh.trans h, ht.trans ht'⟩⟩
    · simp [P]
  have hbad {a b : ℕ} (ha : (P a).encard = r) (hb : (P b).encard = r) (h : b ∈ P a) : False :=
    ((finite_of_encard_eq_coe hb).encard_lt_encard (hlt h)).ne (hb.trans ha.symm)
  rcases lt_trichotomy (z i) (z j) with h | h | h
  · exact (hbad hiR hjR ⟨hj, Or.inl h⟩).elim
  · rcases lt_trichotomy (negJumpTime f i) (negJumpTime f j) with ht | ht | ht
    · exact (hbad hiR hjR ⟨hj, Or.inr ⟨h.symm, ht⟩⟩).elim
    · exact rank_eq_of_time_eq (ne_top_of_le_ne_top hfin hi) ht
    · exact (hbad hjR hiR ⟨hi, Or.inr ⟨h, ht⟩⟩).elim
  · exact (hbad hjR hiR ⟨hi, Or.inl h⟩).elim

theorem taggedJumpSize_pos_of_mem {j : ℕ}
    (hfin : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n) ≠ ⊤)
    (hj : j ∈ labelSet α x y ζ ℓ n) : 0 < taggedJumpSize α x y ζ ℓ n j := by
  let f := cell α x y ζ (leafAncestor ℓ n)
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top hfin hj)
  unfold taggedJumpSize
  split_ifs with h
  · rw [negJumpTime_of_rank hs, ENNReal.toNNReal_coe]
    have hp := hs.1
    unfold negJump at hp
    split_ifs at hp with he
    · exact he.1
    · exact (lt_irrefl _ hp).elim
  · rw [negJumpSize_of_rank hs]
    exact hs.1

/-- At every finite switch all daughters through the switch have a unique
generation label. Local càdlàg regularity of the stopped mother suffices. -/
theorem existsUnique_labelDaughter_of_mem {j : ℕ}
    (hy : ∀ u, IsCadlag (y u))
    (hfin : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n) ≠ ⊤)
    (hj : j ∈ labelSet α x y ζ ℓ n) :
    ∃! r : ℕ, labelDaughter α x y ζ ℓ n r = some j := by
  classical
  let u := leafAncestor ℓ n
  let f := cell α x y ζ u
  let b := (negJumpTime f (ℓ n)).toNNReal
  let z := taggedJumpSize α x y ζ ℓ n
  let g : Path := fun s => f (min s b)
  have hz : 0 < z j := taggedJumpSize_pos_of_mem hfin hj
  have hb : (b : ℝ≥0∞) = negJumpTime f (ℓ n) := ENNReal.coe_toNNReal hfin
  have hf : 0 < f b := by
    have hself : ℓ n ∈ labelSet α x y ζ ℓ n := by
      change negJumpTime f (ℓ n) ≤ negJumpTime f (ℓ n)
      exact le_rfl
    have hh := taggedJumpSize_pos_of_mem hfin hself
    simpa only [taggedJumpSize, ite_true] using hh
  have hcell : f = cellProcess α (initialSize α x y ζ u) (y u) (ζ u) := by
    dsimp [f]
    cases u <;> rfl
  have hmass : 0 < initialSize α x y ζ u := by
    by_contra! h
    rw [hcell, cellProcess, ite_eq_right (not_and_of_not_left _ h.not_gt)] at hf
    exact (lt_irrefl _ hf)
  have hg : IsCadlag g := by
    change IsCadlag (fun s => f (min s b))
    rw [hcell]
    exact isCadlag_cellProcess_stop (hy u) hmass (hcell ▸ hf)
  let A := {i ∈ labelSet α x y ζ ℓ n | z j < z i ∨ (z i = z j ∧
    negJumpTime f j < negJumpTime f i)}
  let B := {s : ℝ≥0 | s ≤ b ∧ z j / 2 < jumpSize g s}
  have hB : B.Finite := finite_setOf_jump_gt_cadlag hg (half_pos hz) b
  let τ (i : ℕ) := (negJumpTime f i).toNNReal
  have ht (i : ℕ) (hi : i ∈ labelSet α x y ζ ℓ n) :
      negJumpTime f i ≠ ⊤ := ne_top_of_le_ne_top hfin hi
  have hmap : MapsTo τ (A \ {ℓ n}) B := by
    intro i hi
    have hle := hi.1.1
    have hne : i ≠ ℓ n := hi.2
    have hτ : τ i ≤ b := ENNReal.toNNReal_mono hfin hle
    obtain ⟨v, hv⟩ := negJumpTime_ne_top_iff.mp (ht i hle)
    have hτv : τ i = v := by
      change (negJumpTime f i).toNNReal = v
      rw [negJumpTime_of_rank hv, ENNReal.toNNReal_coe]
    have hsize : z i = negJump f (τ i) := by
      change taggedJumpSize α x y ζ ℓ n i = _
      rw [taggedJumpSize, ite_eq_right hne, hτv, negJumpSize_of_rank hv]
    have hd : 0 < negJump g (τ i) := by
      rw [negJump_stop hg, ite_eq_left hτ, ← hsize]
      exact taggedJumpSize_pos_of_mem hfin hle
    have he : negJump g (τ i) = jumpSize g (τ i) := by
      unfold negJump at hd ⊢
      split_ifs at hd with h
      · rw [ite_eq_left h, jumpSize, abs_of_nonpos (sub_nonpos.mpr h.2.le), neg_sub]
      · exact (lt_irrefl _ hd).elim
    refine ⟨hτ, ?_⟩
    rw [← he, negJump_stop hg, ite_eq_left hτ, ← hsize]
    exact (half_lt_self hz).trans_le (hi.1.2.elim le_of_lt (fun h => h.1.ge))
  have hinj : InjOn τ (A \ {ℓ n}) := by
    intro i hi k hk he
    apply rank_eq_of_time_eq (ht i hi.1.1)
    exact (ENNReal.coe_toNNReal (ht i hi.1.1)).symm.trans
      ((congrArg (fun s : ℝ≥0 => (s : ℝ≥0∞)) he).trans (ENNReal.coe_toNNReal (ht k hk.1.1)))
  have hA : A.Finite := ((hB.of_injOn hmap hinj).union (finite_singleton (ℓ n))).subset (by
    intro i hi
    by_cases h : i = ℓ n
    · exact Or.inr h
    · exact Or.inl ⟨hi, h⟩)
  obtain ⟨r, hr⟩ := hA.exists_encard_eq_coe
  have hR : labelRank α x y ζ ℓ n j = r := hr
  have hD : labelDaughter α x y ζ ℓ n r = some j := by
    unfold labelDaughter
    let h : ∃ k ∈ labelSet α x y ζ ℓ n, labelRank α x y ζ ℓ n k = r := ⟨j, hj, hR⟩
    rw [dite_eq_left h, labelRank_inj_of_eq hfin h.choose_spec.1 hj h.choose_spec.2 hR]
  refine ⟨r, hD, fun s hs => ?_⟩
  exact Nat.cast_inj.mp ((labelDaughter_some_spec hs).2.symm.trans hR)

end GrowthFragmentationMartingales.N28
