/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.RankFiniteness

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)

namespace GrowthFragmentationMartingales.N6

/-- At each positive time in a càdlàg stopped prefix, the left value of the
original path equals the left value of that prefix. -/
theorem leftLim_eq_stop_of_le {f : Path} {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (hf : IsCadlag (fun r => f (min r t))) :
    Function.leftLim f s = Function.leftLim (fun r => f (min r t)) s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply leftLim_eq_of_tendsto
  refine (hf.tendsto_nhdsLT_leftLim s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [min_eq_left ((show r < s from hr).le.trans hst)]

/-- Stopping a path with a càdlàg prefix preserves its birth marks through the cut. -/
theorem negJump_stop {f : Path} {t : ℝ≥0} (hf : IsCadlag (fun r => f (min r t))) (s : ℝ≥0) :
    negJump (fun r => f (min r t)) s = if s ≤ t then negJump f s else 0 := by
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst]
    by_cases hs : 0 < s
    · simp only [negJump, min_eq_left hst, leftLim_eq_stop_of_le hs hst hf]
    · have hzero : s = 0 := le_antisymm (not_lt.mp hs) zero_le
      simp only [hzero, negJump_zero]
  · have hts := lt_of_not_ge hst
    have hs := bot_le.trans_lt hts
    let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    have hlim : Function.leftLim (fun r => f (min r t)) s = f t := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(nhdsWithin_le_nhds : 𝓝[<] s ≤ 𝓝 s) (lt_mem_nhds hts)] with r hr
      rw [min_eq_right hr.le]
    simp [negJump, hst, hlim, min_eq_right hts.le]

/-- Ranking a càdlàg path's birth marks is measurable in the càdlàg path. -/
theorem measurable_rankedNegJump_dloc (j : ℕ) :
    Measurable (fun f : DLoc => negJumpTime f.1 j) ∧
      Measurable (fun f : DLoc => negJumpSize f.1 j) := by
  let b (f : DLoc) (n : ℕ) := (localJumpTimeCover n f).untopD 0
  have hb (n : ℕ) : Measurable (fun f => b f n) := (localJumpTimeCover_spec.1 n).untopD 0
  have hm (n : ℕ) : Measurable (fun f => negJump f.1 (b f n)) := by
    let v (f : DLoc) := f.1 (b f n)
    let w (f : DLoc) := Function.leftLim f.1 (b f n)
    have hv : Measurable v := DLoc.measurable_eval₂.comp (measurable_id.prodMk (hb n))
    have hw : Measurable w :=
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp
        (measurable_id.prodMk (hb n))
    exact (hw.sub hv).ite
      ((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv hw)) measurable_const
  refine measurable_rankedNegJump_of_cover hb hm (fun f s hs => ?_) j
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    simp at hs
  have hd : f.1 s ≠ Function.leftLim f.1 s := by
    intro he
    simp [negJump, he] at hs
  obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s hs0 hd
  exact ⟨n, by simp only [b, hn, WithTop.untopD_coe]⟩

/-- A rank is realized exactly when its birth time is finite. -/
theorem negJumpTime_ne_top_iff {f : Path} {j : ℕ} :
    negJumpTime f j ≠ ⊤ ↔ ∃ s, IsRankedNegJump f j s := by
  constructor
  · intro h
    by_contra hn
    exact h (top_unique (le_iInf fun s => le_iInf fun hs => (hn ⟨s, hs⟩).elim))
  · rintro ⟨s, hs⟩
    rw [negJumpTime_of_rank hs]
    exact ENNReal.coe_ne_top

/-- The ranks realized in a stopped prefix and the original ranks whose births
occur in that prefix are in bijection, with equal birth marks. -/
theorem exists_equiv_prefix_ranks {f : Path} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum f q ⊤ ≠ ⊤) {t : ℝ≥0}
    (hf : IsCadlag (fun r => f (min r t))) :
    let g : Path := fun r => f (min r t)
    ∃ e : {j : ℕ // negJumpTime g j ≠ ⊤} ≃ {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime g j ∧ negJumpSize f (e j) = negJumpSize g j := by
  classical
  let g : Path := fun r => f (min r t)
  let I := {j : ℕ // negJumpTime g j ≠ ⊤}
  let J := {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)}
  have hsum : jumpPowerSum g q ⊤ ≤ jumpPowerSum f q ⊤ := by
    apply ENNReal.tsum_le_tsum
    intro s
    rw [negJump_stop hf]
    by_cases hs : s ≤ t <;> simp [hs]
  let b (j : I) := (negJumpTime_ne_top_iff.mp j.2).choose
  have hb (j : I) : IsRankedNegJump g j (b j) := (negJumpTime_ne_top_iff.mp j.2).choose_spec
  have hbt (j : I) : b j ≤ t := by
    have h := (hb j).1
    rw [negJump_stop hf] at h
    split_ifs at h with h'
    · exact h'
    · exact (lt_irrefl _ h).elim
  have hex (j : I) : ∃ k, IsRankedNegJump f k (b j) := by
    apply exists_rank_of_jumpPowerSum_ne_top hq hfin
    have h := (hb j).1
    rwa [negJump_stop hf, ite_eq_left (hbt j)] at h
  let R (j : I) : J := ⟨(hex j).choose, by
    rw [negJumpTime_of_rank (hex j).choose_spec, ENNReal.coe_le_coe]
    exact hbt j⟩
  have hR (j : I) : IsRankedNegJump f (R j) (b j) := (hex j).choose_spec
  have hRi : Function.Injective R := by
    intro i j h
    have hh := hR j
    rw [← h] at hh
    have he := isRankedNegJump_unique (hR i) hh
    have hi := (hb i).2
    rw [he] at hi
    exact Subtype.ext (Nat.cast_inj.mp (hi.symm.trans (hb j).2))
  have hRs : Function.Surjective R := by
    intro j
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top j.2)
    have hst : s ≤ t := by
      have hh := j.2
      rwa [negJumpTime_of_rank hs, ENNReal.coe_le_coe] at hh
    have hp : 0 < negJump g s := by
      rw [negJump_stop hf, ite_eq_left hst]
      exact hs.1
    obtain ⟨k, hk⟩ := exists_rank_of_jumpPowerSum_ne_top hq (ne_top_of_le_ne_top hfin hsum) hp
    let i : I := ⟨k, negJumpTime_ne_top_iff.mpr ⟨s, hk⟩⟩
    have hh := (hR i).2
    rw [isRankedNegJump_unique (hb i) hk] at hh
    exact ⟨i, Subtype.ext (Nat.cast_inj.mp (hh.symm.trans hs.2))⟩
  refine ⟨Equiv.ofBijective R ⟨hRi, hRs⟩, fun j => ?_⟩
  change negJumpTime f (R j) = _ ∧ negJumpSize f (R j) = _
  rw [negJumpTime_of_rank (hR j), negJumpTime_of_rank (hb j),
    negJumpSize_of_rank (hR j), negJumpSize_of_rank (hb j), negJump_stop hf, ite_eq_left (hbt j)]
  exact ⟨rfl, rfl⟩

end GrowthFragmentationMartingales.N6
