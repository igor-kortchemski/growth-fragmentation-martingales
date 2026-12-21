/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BinaryPath
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling

public section

open Set Filter PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

theorem lt_watchFreezeTime_iff {f : Path} (hf : IsRightContinuous f) (b : ℝ) (t : ℝ≥0) :
    (t : ℝ≥0∞) < watchFreezeTime b f ↔ ∀ s ≤ t, b < f s := by
  constructor
  · intro ht s hs
    exact lt_of_not_ge fun h =>
      ht.not_ge ((watchFreezeTime_le_of_le h).trans (ENNReal.coe_le_coe.mpr hs))
  · intro h
    have H := le_watchFreezeTime_of_forall_lt (fun s hs => h s hs.le)
    exact H.lt_of_ne (fun he => (h t le_rfl).not_ge (watchFreezeTime_attained hf he.symm))

/-- The absolute date at which the coordinate could be erased by its
own cutoff. The ancestral survival tests are fixed at its birth. -/
@[expose] noncomputable def cellFreezeDate (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (u : Ulam) : ℝ≥0∞ :=
  birthTime α x y ζ u + watchFreezeTime b (cell α x y ζ u)

private theorem cellRetainedAtAge_iff_freeze {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) :
    ∃ P : Prop, ∀ t, cellRetainedAtAge α x y ζ b u t ↔
      P ∧ (t : ℝ≥0∞) < watchFreezeTime b (cell α x y ζ u) := by
  have hf : IsRightContinuous (cell α x y ζ u) := by
    rw [N26.cell_eq_cellProcess']
    exact N26.tendsto_cellProcess_nhdsGT (hy u)
  cases u with
  | nil => exact ⟨True, fun t => by simpa only [true_and, cellRetainedAtAge] using (lt_watchFreezeTime_iff hf b t).symm⟩
  | cons j u =>
    refine ⟨cellRetainedAtAge α x y ζ b u (negJumpTime (cell α x y ζ u) j).toNNReal, fun t => ?_⟩
    simp only [cellRetainedAtAge, lt_watchFreezeTime_iff hf b t, and_comm]

/-- Outside its cutoff date, a retained coordinate is continuous
wherever the full coordinate is continuous. -/
theorem continuousAt_retainedCellAt_of_ne_freeze {α x b : ℝ} {y : Ulam → Path}
    {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (y u)) (u : Ulam) {t : ℝ≥0}
    (hc : ContinuousAt (cellAt α x y ζ u) t)
    (ht : (t : ℝ≥0∞) ≠ cellFreezeDate α x b y ζ u) :
    ContinuousAt (fun s => retainedCellAt α x b y ζ s u) t := by
  classical
  have hzero : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
  let B := birthTime α x y ζ u
  let R := watchFreezeTime b (cell α x y ζ u)
  obtain ⟨P, hP⟩ := cellRetainedAtAge_iff_freeze (α := α) (x := x) (ζ := ζ) hy (b := b) u
  have H (s : ℝ≥0) : retainedCellAt α x b y ζ s u =
      if P ∧ ((s - B.toNNReal : ℝ≥0) : ℝ≥0∞) < R then cellAt α x y ζ u s else 0 := by
    unfold retainedCellAt
    simp only [hP, B, R]
  by_cases hb : (t : ℝ≥0∞) < B
  · have hb' : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < B :=
      ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds hb)
    refine hzero.congr_of_eventuallyEq ?_
    filter_upwards [hb'] with s hs
    rw [H, cellAt, ite_eq_right hs.not_ge]
    split <;> rfl
  · have hB : B ≠ ⊤ := ne_of_lt ((le_of_not_gt hb).trans_lt ENNReal.coe_lt_top)
    have hle : B.toNNReal ≤ t := ENNReal.coe_le_coe.mp (by
      rw [ENNReal.coe_toNNReal hB]
      exact le_of_not_gt hb)
    have hne : ((t - B.toNNReal : ℝ≥0) : ℝ≥0∞) ≠ R := by
      intro hh
      apply ht
      change (t : ℝ≥0∞) = B + R
      calc
        (t : ℝ≥0∞) = (B.toNNReal : ℝ≥0∞) + ((t - B.toNNReal : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, add_tsub_cancel_of_le hle]
        _ = B + R := by rw [hh, ENNReal.coe_toNNReal hB]
    have hC : Continuous (fun s : ℝ≥0 => ((s - B.toNNReal : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hL := hC.continuousAt.eventually (Iio_mem_nhds hlt)
      by_cases hp : P
      · refine hc.congr_of_eventuallyEq ?_
        filter_upwards [hL] with s hs
        rw [H, ite_eq_left ⟨hp, hs⟩]
      · refine hzero.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        change retainedCellAt α x b y ζ s u = 0
        rw [H, ite_eq_right (not_and_of_not_left _ hp)]
    · have hL := hC.continuousAt.eventually (Ioi_mem_nhds hgt)
      refine hzero.congr_of_eventuallyEq ?_
      filter_upwards [hL] with s hs
      rw [H, ite_eq_right (fun h => hs.not_ge h.2.le)]

/-- A binary coordinate can jump only when a birth changes the
addressing, a cell jumps, or a cell is erased at its cutoff. -/
theorem leftLim_cellBinaryReadout_eq_of_no_candidate {α x b : ℝ} {y : Ulam → Path}
    {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (y u))
    {t : ℝ≥0} (ht : 0 < t) (hfin : (retainedBirths α x b y ζ t).Finite)
    (hbirth : ∀ u ∈ retainedBirthHistory α x b y ζ t, birthTime α x y ζ u ≠ (t : ℝ≥0∞))
    (hcell : ∀ u, ContinuousAt (cellAt α x y ζ u) t)
    (hfreeze : ∀ u, (t : ℝ≥0∞) ≠ cellFreezeDate α x b y ζ u)
    (a : List Bool) :
    Function.leftLim (fun s => cellBinaryReadout α x b y ζ s a) t =
      cellBinaryReadout α x b y ζ t a := by
  let L := retainedBirthHistory α x b y ζ t
  have hL : ∀ᶠ s in 𝓝[<] t, retainedBirthHistory α x b y ζ s = L := by
    have H : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, ∀ u ∈ L.toFinset, birthTime α x y ζ u ≤ (s : ℝ≥0∞) := by
      rw [Filter.eventually_all_finset]
      intro u hu
      have hu' := List.mem_toFinset.mp hu
      have hb₀ : birthTime α x y ζ u ≤ (t : ℝ≥0∞) :=
        ((mem_retainedBirthHistory hfin u).mp hu').2.1
      have hb := hb₀.lt_of_ne (hbirth u hu')
      exact ((ENNReal.continuous_coe.continuousAt.eventually (Ioi_mem_nhds hb)).filter_mono
        nhdsWithin_le_nhds).mono fun _ hs => hs.le
    filter_upwards [H, self_mem_nhdsWithin] with s hs hst
    rw [retainedBirthHistory_eq_filter (mem_Iio.mp hst).le hfin]
    exact List.filter_eq_self.mpr fun u hu => decide_eq_true (hs u (List.mem_toFinset.mpr hu))
  have hc : ContinuousAt (fun s => readBirthWord L (retainedCellAt α x b y ζ s) a) t := by
    unfold readBirthWord
    split
    · exact continuousAt_retainedCellAt_of_ne_freeze hy _ (hcell _) (hfreeze _)
    · exact continuousAt_const
  have H := hc.continuousWithinAt (s := Iio t)
  have he : (fun s => cellBinaryReadout α x b y ζ s a) =ᶠ[𝓝[<] t]
      (fun s => readBirthWord L (retainedCellAt α x b y ζ s) a) := by
    filter_upwards [hL] with s hs
    rw [cellBinaryReadout_eq_readBirthWord, hs]
  rw [cellBinaryReadout_eq_readBirthWord]
  exact leftLim_eq_of_tendsto
    (h := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩) (H.tendsto.congr' he.symm)

end GrowthFragmentationMartingales.T68R
