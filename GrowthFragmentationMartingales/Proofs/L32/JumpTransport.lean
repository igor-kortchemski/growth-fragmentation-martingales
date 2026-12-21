/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CellRestart
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

open N5

private theorem leftLim_stop (f : Path) {s : ℝ≥0} (hs : 0 < s)
    (hf : IsCadlag (fun r => f (min r s))) :
    Function.leftLim f s = Function.leftLim (fun r => f (min r s)) s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply leftLim_eq_of_tendsto
  refine (hf.tendsto_nhdsLT_leftLim s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [min_eq_left (le_of_lt (show r < s from hr))]

/-- Every positive age after the cut has the same daughter-birth mark in the
original and restarted cell paths. -/
theorem negJump_cellProcess_restart {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y l t)
    {s : ℝ≥0} (hs : 0 < s) :
    let a := inverseClock (-α) y (clockScale α x * t)
    negJump (cellProcess α x y l) (t + s) =
      negJump (cellProcess α (cellProcess α x y l t) (futurePath y a) (l - a)) s := by
  let a := inverseClock (-α) y (clockScale α x * t)
  let f := cellProcess α x y l
  let g := cellProcess α (f t) (futurePath y a) (l - a)
  change negJump f (t + s) = negJump g s
  have he (r : ℝ≥0) : f (t + r) = g r := cellProcess_restart hy hx ht r
  by_cases h : 0 < f (t + s)
  · have hy' : IsCadlag (futurePath y a) :=
      (PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hy
        (continuous_const.add continuous_id) (fun _ _ hle => add_le_add_right hle a)).sub IsCadlag.const
    have hf := isCadlag_cellProcess_stop hy hx h
    have hg := isCadlag_cellProcess_stop hy' ht (he s ▸ h)
    have hlim : Function.leftLim f (t + s) = Function.leftLim g s := by
      rw [leftLim_stop f (by positivity) hf, leftLim_stop g hs hg]
      have h' (r : ℝ≥0) : f (min (t + r) (t + s)) = (0 : ℝ) + g (min r s) := by
        rw [← add_min, zero_add]
        exact he _
      simpa only [zero_add] using BGW.StableTrees.leftLim_add_time_of_eq hf hg hs h'
    rw [negJump, negJump, he s, hlim]
  · have hg : ¬ 0 < g s := he s ▸ h
    rw [negJump, ite_eq_right (not_and_of_not_left _ h),
      negJump, ite_eq_right (not_and_of_not_left _ hg)]

/-- The birth mark at age zero vanishes, including for a restarted cell. -/
@[simp] theorem negJump_zero (f : Path) : negJump f 0 = 0 := by
  simp [negJump, leftLim_eq_of_isBot isBot_zero]

private def predecessors (f : Path) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | negJump f t < negJump f s ∨ (negJump f s = negJump f t ∧ t < s)}

private theorem predecessors_ssubset {f : Path} {s t : ℝ≥0} (hst : t ∈ predecessors f s) :
    predecessors f t ⊂ predecessors f s := by
  have hnot : t ∉ predecessors f t := by simp [predecessors]
  refine Set.ssubset_iff_exists.mpr ⟨?_, t, hst, hnot⟩
  · intro r hr
    rcases hst with hst | ⟨hst, hst'⟩ <;> rcases hr with hr | ⟨hr, hr'⟩
    · exact Or.inl (hst.trans hr)
    · exact Or.inl (hr ▸ hst)
    · exact Or.inl (hst ▸ hr)
    · exact Or.inr ⟨hr.trans hst, hst'.trans hr'⟩

/-- A ranked negative jump is unique. The finite cardinality is already part of
the rank predicate. -/
theorem isRankedNegJump_unique {f : Path} {j : ℕ} {s t : ℝ≥0}
    (hs : IsRankedNegJump f j s) (ht : IsRankedNegJump f j t) : s = t := by
  have hs' : (predecessors f s).encard = j := hs.2
  have ht' : (predecessors f t).encard = j := ht.2
  have hd {a b : ℝ≥0} (ha : (predecessors f a).encard = j)
      (hb : (predecessors f b).encard = j) (hab : b ∈ predecessors f a) : False :=
    ((finite_of_encard_eq_coe hb).encard_lt_encard (predecessors_ssubset hab)).ne
      (hb.trans ha.symm)
  rcases lt_trichotomy (negJump f s) (negJump f t) with h | h | h
  · exact (hd hs' ht' (Or.inl h)).elim
  · rcases lt_trichotomy s t with hst | hst | hst
    · exact (hd hs' ht' (Or.inr ⟨h.symm, hst⟩)).elim
    · exact hst
    · exact (hd ht' hs' (Or.inr ⟨h, hst⟩)).elim
  · exact (hd ht' hs' (Or.inl h)).elim

theorem negJumpTime_of_rank {f : Path} {j : ℕ} {s : ℝ≥0}
    (hs : IsRankedNegJump f j s) : negJumpTime f j = (s : ℝ≥0∞) := by
  apply le_antisymm
  · exact iInf_le_of_le s (iInf_le _ hs)
  · exact le_iInf fun t => le_iInf fun ht => by rw [isRankedNegJump_unique hs ht]

theorem negJumpSize_of_rank {f : Path} {j : ℕ} {s : ℝ≥0}
    (hs : IsRankedNegJump f j s) : negJumpSize f j = negJump f s := by
  classical
  rw [negJumpSize, ite_eq_left ⟨s, hs⟩, negJumpTime_of_rank hs, ENNReal.toNNReal_coe]

/-- A finite jump-power sum gives a finite rank to every positive birth mark. -/
theorem exists_rank_of_jumpPowerSum_ne_top {f : Path} {q : ℝ} (hq : 0 ≤ q)
    (hf : jumpPowerSum f q ⊤ ≠ ⊤) {s : ℝ≥0} (hs : 0 < negJump f s) :
    ∃ j : ℕ, IsRankedNegJump f j s := by
  let c := ENNReal.ofReal (negJump f s ^ q)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs q)).ne'
  let w (r : ℝ≥0) : ℝ≥0∞ :=
    if 0 < r ∧ (r : ℝ≥0∞) ≤ ⊤ ∧ 0 < negJump f r then ENNReal.ofReal (negJump f r ^ q) else 0
  have hw (r : predecessors f s) : c ≤ w r := by
    have hr : negJump f s ≤ negJump f r := r.2.elim le_of_lt (fun h => h.1.ge)
    have hpos := hs.trans_le hr
    have hr0 : 0 < r.val := by
      by_contra! h
      have hz : r.val = 0 := le_antisymm h bot_le
      simp only [hz, negJump_zero, lt_irrefl] at hpos
    dsimp only [w]
    rw [ite_eq_left ⟨hr0, le_top, hpos⟩]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs.le hr hq)
  have hfinite : (predecessors f s).Finite :=
    (ENNReal.finite_const_le_of_tsum_ne_top (a := w) hf hc).subset fun r hr => hw ⟨r, hr⟩
  obtain ⟨j, hj⟩ := hfinite.exists_encard_eq_coe
  exact ⟨j, hs, hj⟩

/-- After a positive age shift, every realized daughter rank of the restarted
cell has a unique matching original rank, preserving its size and absolute birth time. -/
theorem existsUnique_rank_cellProcess_restart {α x q : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hq : 0 ≤ q) {t : ℝ≥0}
    (ht : 0 < cellProcess α x y l t) (hf : jumpPowerSum (cellProcess α x y l) q ⊤ ≠ ⊤)
    {k : ℕ} {s : ℝ≥0}
    (hs : IsRankedNegJump
      (cellProcess α (cellProcess α x y l t)
        (futurePath y (inverseClock (-α) y (clockScale α x * t)))
        (l - (inverseClock (-α) y (clockScale α x * t) : ℝ≥0))) k s) :
    ∃! j : ℕ, IsRankedNegJump (cellProcess α x y l) j (t + s) := by
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    have hh := hs.1
    rw [negJump_zero] at hh
    exact (lt_irrefl _) hh
  have hm : 0 < negJump (cellProcess α x y l) (t + s) := by
    rw [negJump_cellProcess_restart hy hx ht hs0]
    exact hs.1
  obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq hf hm
  exact ⟨j, hj, fun k hk => Nat.cast_inj.mp (hk.2.symm.trans hj.2)⟩

end GrowthFragmentationMartingales.N6
