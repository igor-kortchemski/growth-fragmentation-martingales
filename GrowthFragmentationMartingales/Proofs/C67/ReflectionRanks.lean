/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.FirstReflection
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks
public import GrowthFragmentationMartingales.Proofs.L32.CutDriverRows

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13

/-- A prefix containing exactly the jumps strictly before the cut inherits
their birth times and sizes, with its own ranks. -/
theorem exists_equiv_preReflection_ranks {f g : Path} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum f q ⊤ ≠ ⊤) {t : ℝ≥0}
    (hprefix : ∀ s, negJump g s = if s < t then negJump f s else 0) :
    ∃ e : {j : ℕ // negJumpTime g j ≠ ⊤} ≃ {j : ℕ // negJumpTime f j < (t : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime g j ∧ negJumpSize f (e j) = negJumpSize g j := by
  classical
  let I := {j : ℕ // negJumpTime g j ≠ ⊤}
  let J := {j : ℕ // negJumpTime f j < (t : ℝ≥0∞)}
  have hsum : jumpPowerSum g q ⊤ ≤ jumpPowerSum f q ⊤ := by
    apply ENNReal.tsum_le_tsum
    intro s
    rw [hprefix]
    by_cases hs : s < t <;> simp [hs]
  let b (j : I) := (negJumpTime_ne_top_iff.mp j.2).choose
  have hb (j : I) : IsRankedNegJump g j (b j) := (negJumpTime_ne_top_iff.mp j.2).choose_spec
  have hbt (j : I) : b j < t := by
    have h := (hb j).1
    rw [hprefix] at h
    split_ifs at h with h'
    · exact h'
    · exact (lt_irrefl _ h).elim
  have hex (j : I) : ∃ k, IsRankedNegJump f k (b j) := by
    apply exists_rank_of_jumpPowerSum_ne_top hq hfin
    have h := (hb j).1
    rwa [hprefix, ite_eq_left (hbt j)] at h
  let R (j : I) : J := ⟨(hex j).choose, by
    rw [negJumpTime_of_rank (hex j).choose_spec, ENNReal.coe_lt_coe]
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
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp ((j.2.trans_le le_top).ne)
    have hst : s < t := by
      have hh := j.2
      rwa [negJumpTime_of_rank hs, ENNReal.coe_lt_coe] at hh
    have hp : 0 < negJump g s := by
      rw [hprefix, ite_eq_left hst]
      exact hs.1
    obtain ⟨k, hk⟩ := exists_rank_of_jumpPowerSum_ne_top hq (ne_top_of_le_ne_top hfin hsum) hp
    let i : I := ⟨k, negJumpTime_ne_top_iff.mpr ⟨s, hk⟩⟩
    have hh := (hR i).2
    rw [isRankedNegJump_unique (hb i) hk] at hh
    exact ⟨i, Subtype.ext (Nat.cast_inj.mp (hh.symm.trans hs.2))⟩
  refine ⟨Equiv.ofBijective R ⟨hRi, hRs⟩, fun j => ?_⟩
  change negJumpTime f (R j) = _ ∧ negJumpSize f (R j) = _
  rw [negJumpTime_of_rank (hR j), negJumpTime_of_rank (hb j),
    negJumpSize_of_rank (hR j), negJumpSize_of_rank (hb j), hprefix, ite_eq_left (hbt j)]
  exact ⟨rfl, rfl⟩


theorem homogeneous_cellProcess {y : Path} (hy : IsCadlag y)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    cellProcess 0 x y ⊤ t = x * Real.exp (y t) := by
  simpa only [homogeneous_eventTime] using
    cellProcess_eventTime (α := 0) hy hx (s := t) ENNReal.coe_lt_top

/-- Before the marked cut, the ordinary births are exactly the jumps of
the stopped residual cell. The cut itself belongs to the two continuations. -/
theorem negJump_preReflection {r : ℝ} (hr : 0 < r) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (ha : 0 < firstSwitch r p.2.1)
    (hn : Function.leftLim p.1.1.1 (firstSwitch r p.2.1) = p.1.1.1 (firstSwitch r p.2.1))
    {x : ℝ} (hx : 0 < x) (s : ℝ≥0) :
    let a := firstSwitch r p.2.1
    let f := cellProcess 0 x (spineDriver hr p).1 ⊤
    let g (t : ℝ≥0) := cellProcess 0 x p.1.1.1 ⊤ (min t a)
    negJump g s = if s < a then negJump f s else 0 := by
  intro a f g
  let m := cellProcess 0 x p.1.1.1 ⊤
  have hm (t : ℝ≥0) : m t = x * Real.exp (p.1.1.1 t) := homogeneous_cellProcess p.1.1.2 hx t
  have hgc : IsCadlag g := by
    have hg' : g = fun t => x * Real.exp (p.1.1.1 (min t a)) := funext fun _ => hm _
    rw [hg']
    exact (BGW.StableTrees.isCadlag_stopLoc a p.1.1).continuous_comp
      (Real.continuous_exp.const_mul x)
  have he (t : ℝ≥0) (ht : t < a) : f t = m t := by
    change cellProcess 0 x (spineDriver hr p).1 ⊤ t = m t
    rw [homogeneous_cellProcess (spineDriver hr p).2 hx, hm, spineDriver_before_first hr hg ht]
  rw [show negJump g s = (if s ≤ a then negJump m s else 0) from negJump_stop hgc s]
  rcases lt_trichotomy s a with hs | rfl | hs
  · rw [ite_eq_left hs, ite_eq_left hs.le]
    by_cases h0 : s = 0
    · simp [h0, negJump_zero]
    · have hp := pos_iff_ne_zero.mpr h0
      let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
      have hleft : Function.leftLim f s = Function.leftLim m s := by
        apply leftLim_eq_of_tendsto
        have h := leftLim_cellProcess_eventTime (α := 0) p.1.1.2 hx
          (s := s) hp ENNReal.coe_lt_top
        rw [homogeneous_eventTime] at h
        rw [show Function.leftLim m s = _ from h]
        have ht := ((Real.continuous_exp.const_mul x).continuousAt.tendsto.comp
          (p.1.1.2.tendsto_nhdsLT_leftLim s))
        apply ht.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        change x * Real.exp (p.1.1.1 t) = f t
        exact (hm t).symm.trans (he t ((show t < s from ht).trans hs)).symm
      simp only [negJump, hleft, he s hs]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl]
    have h := leftLim_cellProcess_eventTime (α := 0) p.1.1.2 hx
      (s := a) ha ENNReal.coe_lt_top
    rw [homogeneous_eventTime, hn] at h
    have hh : Function.leftLim m a = m a := h.trans (hm a).symm
    simp [negJump, hh]
  · rw [ite_eq_right hs.not_ge, ite_eq_right hs.not_gt]

/-- The restarted mother at the first homogeneous cut is driven by the
centered residual path and the two remaining mark and gap sequences. -/
theorem restartedMother_firstReflection {r : ℝ} (hr : 0 < r) {p : SpinePoint}
    (hg : (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop)
    (x : ℝ) :
    let a := firstSwitch r p.2.1
    let d : KilledDriver := (spineDriver hr p, ⊤)
    restartedMother 0 x a d =
      cellProcess 0 (motherPath 0 x d a) (spineDriver hr (spineTail r p)).1 ⊤ := by
  intro a d
  let y := (spineDriver hr p).1
  have hy : IsCadlag y := (spineDriver hr p).2
  have hclock : PlanarMapsGrowthFragmentations.clock 0 y a = (a : ℝ≥0∞) := by
    simp [PlanarMapsGrowthFragmentations.clock]
  have hlife := PlanarMapsGrowthFragmentations.LampertiPath.clock_lt_lifetime (γ := 0) hy a
  rw [hclock] at hlife
  have hinv := PlanarMapsGrowthFragmentations.LampertiPath.inverseClock_clock (γ := 0) hy a
  rw [hclock, ENNReal.toNNReal_coe] at hinv
  have ha : (clockCut (-0) (clockScale 0 x * a) y).toNNReal = a := by
    simp only [clockScale, Real.rpow_zero, Real.toNNReal_one, one_mul, neg_zero]
    rw [clockCut, ite_eq_left hlife, ENNReal.toNNReal_coe, hinv]
  have he : motherRestartDriver 0 x a d = (spineDriver hr (spineTail r p), ⊤) := by
    change (DLoc.shift ((clockCut (-0) (clockScale 0 x * a) y).toNNReal) d.1,
      (⊤ : ℝ≥0∞) - ((clockCut (-0) (clockScale 0 x * a) y).toNNReal : ℝ≥0∞)) = _
    rw [ha, ENNReal.top_sub_coe]
    exact congrArg (fun z : DLoc => (z, (⊤ : ℝ≥0∞))) (spineDriver_shift_first hr hg)
  rw [restartedMother, he]
  rfl

end GrowthFragmentationMartingales.C67
