/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.StoppedMarks
public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardPath
public import GrowthFragmentationMartingales.Proofs.P22.CellJumps

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N28

open N17 N5

/-- A stopped Lamperti segment contributes at most the trigger mass to the
power `q` times the unweighted sum of its negative marks. -/
theorem jumpPowerSum_cell_to_passage_le {α x a q : ℝ} {f : Path}
    (hf : IsCadlag f) (hx : 0 < x) (hq : 0 ≤ q) (hT : upperPassage a f < ⊤) :
    jumpPowerSum (cellProcess α x f ⊤) q (eventTime α x f (upperPassage a f).toNNReal) ≤
      ENNReal.ofReal (x ^ q) * ENNReal.ofReal (Real.exp (q * a)) *
        markSumBefore q f (upperPassage a f) := by
  rw [jumpPowerSum_eq_driver hf hx, mul_assoc]
  apply mul_le_mul_right
  rw [markSumBefore, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro s
  have he : (eventTime α x f s.1 : ℝ≥0∞) ≤
      (eventTime α x f (upperPassage a f).toNNReal : ℝ≥0∞) ↔
      (s.1 : ℝ≥0∞) ≤ upperPassage a f := by
    rw [ENNReal.coe_le_coe, (eventTime_strictMono hf hx).le_iff_le, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal hT.ne]
  simp only [ENNReal.coe_lt_top, true_and, he]
  rcases lt_trichotomy (s.1 : ℝ≥0∞) (upperPassage a f) with hs | hs | hs
  · rw [ite_eq_left hs, ite_eq_left hs.le]
    gcongr
    exact leftLim_le_of_le_upperPassage hf s.2.1 hs.le
  · simp [hs, negativeMarkPower_upperPassage_eq_zero hf s.2.1 hs q]
  · simp [hs.not_ge, hs.not_gt]

/-- Local finiteness of the driver mark sum passes to the Lamperti path with
an infinite clock. -/
theorem jumpPowerSum_cell_lt_top {α x q : ℝ} {f : Path}
    (hf : IsCadlag f) (hx : 0 < x) (hq : 0 ≤ q) (hα : α ≤ 0)
    (hDrift : Tendsto f atTop atTop)
    (hmark : ∀ T : ℝ≥0, markSumBefore q f T < ⊤) (t : ℝ≥0) :
    jumpPowerSum (cellProcess α x f ⊤) q t < ⊤ := by
  let T := inverseClock (-α) f (clockScale α x * t)
  have he : eventTime α x f T = t := eventTime_inverseClock (ζ := ⊤) hf hx (by
    have hc : lampertiTotal α f ⊤ = ⊤ := by
      simpa only [neg_neg] using lampertiTotal_eq_top_of_tendsto (neg_nonneg.mpr hα) hDrift
    rw [hc]
    exact ENNReal.coe_lt_top)
  obtain ⟨a, ha⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := 0) (b := T))).bddAbove
  have hTa : (T : ℝ≥0∞) ≤ upperPassage a f := by
    rw [← not_lt, upperPassage_lt_iff]
    rintro ⟨s, hs, hav⟩
    exact hav.not_ge (ha ⟨s, ⟨zero_le, hs.le⟩, rfl⟩)
  have hfin := upperPassage_lt_top (a := a) hDrift
  have htime : t ≤ eventTime α x f (upperPassage a f).toNNReal :=
    he ▸ (eventTime_strictMono hf hx).monotone (ENNReal.toNNReal_mono hfin.ne hTa)
  refine lt_of_le_of_lt ?_ ((jumpPowerSum_cell_to_passage_le (α := α) hf hx hq hfin).trans_lt ?_)
  · unfold jumpPowerSum
    apply ENNReal.tsum_le_tsum
    intro s
    split
    · rename_i h
      rw [ite_eq_left ⟨h.1, h.2.1.trans (ENNReal.coe_le_coe.mpr htime), h.2.2⟩]
    · exact zero_le
  · rw [← ENNReal.coe_toNNReal hfin.ne]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (hmark _)

private theorem negJump_add_of_agree {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g)
    (b : ℝ≥0) {u : ℝ≥0} (hu : 0 < u)
    (h : ∀ r ∈ Ioc 0 u, f (b + r) = g r) : negJump f (b + u) = negJump g u := by
  let _ : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have ht : Tendsto (fun r : ℝ≥0 => b + r) (𝓝[<] u) (𝓝[<] (b + u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.add continuous_id).tendsto u).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iio u)] with r hr
    exact add_lt_add_right (show r < u from hr) b
  have hl := tendsto_nhds_unique ((hf.tendsto_nhdsLT_leftLim (b + u)).comp ht)
    ((hg.tendsto_nhdsLT_leftLim u).congr' (by
      filter_upwards [Ioo_mem_nhdsLT hu] with r hr
      exact (h r ⟨hr.1, hr.2.le⟩).symm))
  rw [negJump, negJump, h u ⟨hu, le_rfl⟩, hl]

private theorem jumpSum_window_le {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g)
    (b d : ℝ≥0) (t : ℝ≥0) (q : ℝ) (h : ∀ r ∈ Ioc b (b + d), f r = g (r - b)) :
    (∑' r : Ioc b (b + d), if (r.1 : ℝ≥0) ≤ t ∧ 0 < negJump f r.1
      then ENNReal.ofReal (negJump f r.1 ^ q) else 0) ≤ jumpPowerSum g q d := by
  let j (r : Ioc b (b + d)) : ℝ≥0 := r.1 - b
  have hj : Function.Injective j := by
    intro r s he
    apply Subtype.ext
    have := congrArg (b + ·) he
    simpa [j, add_comm b, tsub_add_cancel_of_le r.2.1.le, tsub_add_cancel_of_le s.2.1.le] using this
  refine le_trans (ENNReal.tsum_le_tsum (fun r => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hj _)
  have hr : 0 < j r := tsub_pos_of_lt r.2.1
  have hd : j r ≤ d := tsub_le_iff_right.mpr (by simpa [add_comm] using r.2.2)
  have hval : b + j r = r.1 := by
    change b + (r.1 - b) = r.1
    rw [add_comm, tsub_add_cancel_of_le r.2.1.le]
  have hneg : negJump f r.1 = negJump g (j r) := by
    rw [← hval]
    apply negJump_add_of_agree hf hg b hr
    intro u hu
    simpa [add_comm b] using h (b + u) ⟨lt_add_of_pos_right _ hu.1,
      add_le_add_right (hu.2.trans hd) _⟩
  by_cases hr' : r.1 ≤ t ∧ 0 < negJump f r.1
  · simp [hr', hneg, hr, hd, hneg ▸ hr'.2]
  · simp [hr']

/-- Summing over the disjoint pieces of a path whose cuts tend to zero. A
piece owns its right endpoint, so its left limit and the next initial value
together account for the jump at the joint. -/
theorem jumpPowerSum_le_sum_segments {f g₀ : Path} {g : ℕ → Path} {b : ℕ → ℝ≥0}
    (hf : IsCadlag f) (h₀ : IsCadlag g₀) (hg : ∀ n, IsCadlag (g n))
    (hb : StrictAnti b) (hlim : Tendsto b atTop (𝓝 0))
    (hcenter : ∀ r > b 0, f r = g₀ (r - b 0))
    (hpast : ∀ n, ∀ r ∈ Ioc (b (n + 1)) (b n), f r = g n (r - b (n + 1)))
    (q : ℝ) (t : ℝ≥0) :
    jumpPowerSum f q t ≤ jumpPowerSum g₀ q t +
      ∑' n, jumpPowerSum (g n) q ((b n - b (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  classical
  let F (r : ℝ≥0) := if r ≤ t ∧ 0 < negJump f r then ENNReal.ofReal (negJump f r ^ q) else 0
  let A := Ioc (b 0) (b 0 + t)
  let B (n : ℕ) := Ioc (b (n + 1)) (b n)
  have hA := jumpSum_window_le hf h₀ (b 0) t t q (fun r hr => hcenter r hr.1)
  have hB (n : ℕ) : (∑' r : B n, F r.1) ≤ jumpPowerSum (g n) q ((b n - b (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    have he : b (n + 1) + (b n - b (n + 1)) = b n := by
      rw [add_comm, tsub_add_cancel_of_le (hb (Nat.lt_succ_self n)).le]
    have h := jumpSum_window_le hf (hg n) (b (n + 1)) (b n - b (n + 1)) t q
      (fun r hr => hpast n r (he ▸ hr))
    have he' : Ioc (b (n + 1)) (b (n + 1) + (b n - b (n + 1))) = B n := by
      change Ioc _ _ = Ioc _ _
      rw [he]
    change (∑' r : Ioc (b (n + 1)) (b (n + 1) + (b n - b (n + 1))), F r.1) ≤ _ at h
    exact (congrArg (fun S : Set ℝ≥0 => ∑' r : S, F r.1) he') ▸ h
  have hpoint (r : ℝ≥0) :
      (if 0 < r then F r else 0) ≤ A.indicator F r + ∑' n, (B n).indicator F r := by
    by_cases hr : 0 < r
    · by_cases ht : r ≤ t ∧ 0 < negJump f r
      · rw [ite_eq_left hr]
        by_cases hb₀ : b 0 < r
        · have hmem : r ∈ A := ⟨hb₀, ht.1.trans (le_add_left le_rfl)⟩
          rw [indicator_of_mem hmem]
          exact le_self_add
        · have hex : ∃ n, b n < r := (hlim.eventually (Iio_mem_nhds hr)).exists
          let i := Nat.find hex
          have hi : b i < r := Nat.find_spec hex
          have hip : 0 < i := Nat.pos_of_ne_zero (fun hz => hb₀ (hz ▸ hi))
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
          have hlt : n < Nat.find hex := by change n < i; rw [hn]; exact Nat.lt_succ_self n
          have hmem : r ∈ B n := ⟨by change b n.succ < r; rwa [← hn], le_of_not_gt (Nat.find_min hex hlt)⟩
          exact (le_trans (by rw [indicator_of_mem hmem]) (ENNReal.le_tsum (f := fun k =>
            (B k).indicator F r) n)).trans le_add_self
      · simp [F, ht]
    · simp [hr]
  have hinit : jumpPowerSum f q t = ∑' r, if 0 < r then F r else 0 := by
    apply tsum_congr
    intro r
    by_cases hr : 0 < r <;> simp [F, hr]
  rw [hinit]
  refine (ENNReal.tsum_le_tsum hpoint).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_comm (f := fun r n => (B n).indicator F r),
    ← tsum_subtype A F]
  simp_rw [← tsum_subtype (B _) F]
  exact add_le_add hA (ENNReal.tsum_le_tsum hB)

end GrowthFragmentationMartingales.N28
