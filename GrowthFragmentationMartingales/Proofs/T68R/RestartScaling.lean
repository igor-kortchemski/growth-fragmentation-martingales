/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedCellRestart
public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport
public import Mathlib.Basic.Real.Pointwise

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology Classical Pointwise

namespace GrowthFragmentationMartingales.T68R

/-- All ancestral cutoff tests are preserved under scaling, with the
absolute cutoff divided by the restart mass. -/
theorem cellRetainedAtAge_scale (α x b : ℝ) {m : ℝ} (hm : 0 < m)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) (s : ℝ≥0) :
    cellRetainedAtAge α (m * x) y ζ b u s ↔
      cellRetainedAtAge α x y ζ (b / m) u ((m ^ α).toNNReal * s) := by
  let c := (m ^ α).toNNReal
  have hc : 0 < c := N28.scale_pos α hm
  let e := OrderIso.mulLeft₀ c hc
  have H (v : Ulam) (t : ℝ≥0) :
      (∀ r ≤ t, b < cell α (m * x) y ζ v r) ↔
        (∀ r ≤ c * t, b / m < cell α x y ζ v r) := by
    simp only [N28.cell_scale α hm, div_lt_iff₀ hm]
    simp only [mul_comm _ m]
    constructor
    · intro h r hr
      have hle : e.symm r ≤ t := (e.symm_apply_le).2 hr
      simpa only [show (m ^ α).toNNReal * e.symm r = r from e.apply_symm_apply r] using h (e.symm r) hle
    · intro h r hr
      exact h (c * r) (mul_le_mul_of_nonneg_left hr hc.le)
  induction u generalizing s with
  | nil => exact H [] s
  | cons j u ih =>
    simp only [cellRetainedAtAge, H, ih]
    have hj := (N28.negJumpTime_scale (cell α x y ζ u) hm hc j).1
    rw [← N28.cell_scale α hm x y ζ u] at hj
    have ht := congrArg ENNReal.toNNReal hj
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at ht
    rw [ht]

/-- A retained descendant uses the same relative cutoff at all
generations of a rescaled subtree. -/
theorem retainedCellAt_scale (α x b : ℝ) {m : ℝ} (hm : 0 < m)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) (s : ℝ≥0) :
    retainedCellAt α (m * x) b y ζ s u =
      m * retainedCellAt α x (b / m) y ζ ((m ^ α).toNNReal * s) u := by
  have ht := congrArg ENNReal.toNNReal (N28.birthTime_scale α hm x y ζ u)
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at ht
  unfold retainedCellAt
  rw [cellRetainedAtAge_scale α x b hm, mul_tsub, ht, N28.cellAt_scale α hm]
  split <;> simp_all only [mul_zero]

/-- A surviving mother restarts at its post-split size. At every
positive age the restarted negative jump is the actual later birth
mark of that mother. -/
theorem continuingMother_restart {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y ζ t) :
    let a := LampertiPath.inverseClock (-α) y (N5.clockScale α x * t)
    let g := cellProcess α (cellProcess α x y ζ t) (TailAtomless.futurePath y a) (ζ - a)
    (∀ s, cellProcess α x y ζ (t + s) = g s) ∧
      ∀ s > 0, negJump (cellProcess α x y ζ) (t + s) = negJump g s := by
  exact ⟨N6.cellProcess_restart hy hx ht, fun _ hs => N6.negJump_cellProcess_restart hy hx ht hs⟩

theorem retainedBirths_scale (α x b : ℝ) {m : ℝ} (hm : 0 < m)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (s : ℝ≥0) :
    retainedBirths α (m * x) b y ζ s =
      retainedBirths α x (b / m) y ζ ((m ^ α).toNNReal * s) := by
  let c := (m ^ α).toNNReal
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (N28.scale_pos α hm).ne'
  ext u
  have H : birthTime α (m * x) y ζ u ≤ ↑s ↔ birthTime α x y ζ u ≤ ↑(c * s) := by
    rw [← N28.birthTime_scale α hm x y ζ u, ENNReal.coe_mul]
    exact (ENNReal.mul_le_mul_iff_right hc ENNReal.coe_ne_top).symm
  have h := cellRetainedAtAge_scale α x b hm y ζ u 0
  rw [mul_zero] at h
  simp only [retainedBirths, mem_ofPred_eq, H, h, c]

private theorem birthKey_scale_le (α x : ℝ) {m : ℝ} (hm : 0 < m)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u v : Ulam) :
    birthKey α (m * x) y ζ u ≤ birthKey α (m * x) y ζ v ↔ birthKey α x y ζ u ≤ birthKey α x y ζ v := by
  let c := (m ^ α).toNNReal
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (N28.scale_pos α hm).ne'
  have H (a b : ℝ≥0∞) : (c : ℝ≥0∞) * a ≤ (c : ℝ≥0∞) * b ↔ a ≤ b :=
    ENNReal.mul_le_mul_iff_right hc ENNReal.coe_ne_top
  rw [birthKey, birthKey, birthKey, birthKey, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex,
    ← N28.birthTime_scale α hm x y ζ u, ← N28.birthTime_scale α hm x y ζ v]
  simp only [lt_iff_not_ge, le_antisymm_iff]
  exact or_congr (H _ _).not.symm (and_congr (and_congr (H _ _).symm (H _ _).symm) Iff.rfl)

/-- Binary labels and all retained levels scale together, with the
same order of births and the same tie order. -/
theorem cellBinaryReadout_scale (α x b : ℝ) {m : ℝ} (hm : 0 < m)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (s : ℝ≥0)
    (hf : (retainedBirths α x (b / m) y ζ ((m ^ α).toNNReal * s)).Finite) (a : List Bool) :
    cellBinaryReadout α (m * x) b y ζ s a =
      m * cellBinaryReadout α x (b / m) y ζ ((m ^ α).toNNReal * s) a := by
  let t := (m ^ α).toNNReal * s
  have hset := retainedBirths_scale α x b hm y ζ s
  have hfs : (retainedBirths α (m * x) b y ζ s).Finite := hset.symm ▸ hf
  have hword : retainedBirthHistory α (m * x) b y ζ s = retainedBirthHistory α x (b / m) y ζ t :=
    eq_retainedBirthHistory_of_spec hf _
      (retainedBirthHistory_nodup ..)
      ((retainedBirthHistory_pairwise ..).imp fun h => (birthKey_scale_le α x hm y ζ _ _).mp h)
      (fun u => (mem_retainedBirthHistory hfs u).trans (by rw [hset]))
  have hborn : bornLabels α (m * x) b y ζ s = bornLabels α x (b / m) y ζ t := by
    simp only [bornLabels, hword]
  have haddr (u : Ulam) : cellBirthAddress α (m * x) b y ζ s u =
      cellBirthAddress α x (b / m) y ζ t u := by simp only [cellBirthAddress, hword]
  by_cases h : ∃ u : bornLabels α (m * x) b y ζ s, cellBirthAddress α (m * x) b y ζ s u.val = a
  · obtain ⟨u, hu⟩ := h
    let v : bornLabels α x (b / m) y ζ t := ⟨u.val, hborn ▸ u.property⟩
    rw [← hu, cellBinaryReadout_at_address, haddr]
    change retainedCellAt α (m * x) b y ζ s u.val =
      m * cellBinaryReadout α x (b / m) y ζ t (cellBirthAddress α x (b / m) y ζ t v.val)
    rw [cellBinaryReadout_at_address]
    exact retainedCellAt_scale α x b hm y ζ u.val s
  · have h' : ¬ ∃ v : bornLabels α x (b / m) y ζ t, cellBirthAddress α x (b / m) y ζ t v.val = a := by
      rintro ⟨v, hv⟩
      exact h ⟨⟨v.val, hborn.symm ▸ v.property⟩, (haddr v.val).trans hv⟩
    rw [cellBinaryReadout, cellBinaryReadout, dite_eq_right h, dite_eq_right h', mul_zero]

/-- On a coupled sequence, a positive converging daughter mass gives
converging inherited thresholds. The stopped root path then converges
after converting from the daughter's units to the original units. -/
theorem j1Tendsto_stopped_restart_of_inherited_cutoff
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    (hfg : J1Tendsto f g) (α : ℝ) {x : ℕ → ℝ≥0} {z : ℝ≥0}
    (hz : 0 < z) (hx : Tendsto x atTop (𝓝 z))
    {bDrop bValue : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hDrop : Tendsto bDrop atTop (𝓝 b)) (hValue : Tendsto bValue atTop (𝓝 b))
    (hreg : RegularWatchCutoff (b / (z : ℝ)) g) (hstart : b / (z : ℝ) < g 0) :
    let F n (t : ℝ≥0) := if (t : ℝ≥0∞) < watchRetainedStop (bDrop n / (x n : ℝ)) (bValue n / (x n : ℝ)) (f n)
      then f n t else 0
    let G (t : ℝ≥0) := if (t : ℝ≥0∞) < watchRetainedStop (b / (z : ℝ)) (b / (z : ℝ)) g then g t else 0
    J1Tendsto (fun n t => (x n : ℝ) * F n (x n ^ α * t)) (fun t => (z : ℝ) * G (z ^ α * t)) := by
  intro F G
  have hz' : 0 < (z : ℝ) := hz
  have hx' := NNReal.continuous_coe.continuousAt.tendsto.comp hx
  have H := j1Tendsto_erased_at_watchRetainedStop hf hg hfg (div_pos hb hz') hreg hstart
    (hDrop.div hx' hz'.ne') (hValue.div hx' hz'.ne')
  exact (j1Tendsto_mul_scalar H (isCadlag_eraseAt hg _) hx').timeScale (NNReal.rpow_pos hz)
    ((NNReal.continuousAt_rpow_const (y := α) (Or.inl hz.ne')).tendsto.comp hx)

/-- Conditional on the original mother having survived through the cut,
the future survival tests are exactly those of the restarted mother. -/
theorem continuingMother_survival_iff {α x b : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0} (ht : 0 < cellProcess α x y ζ t)
    (hprefix : ∀ s ≤ t, b < cellProcess α x y ζ s) (s : ℝ≥0) :
    let a := LampertiPath.inverseClock (-α) y (N5.clockScale α x * t)
    let g := cellProcess α (cellProcess α x y ζ t) (TailAtomless.futurePath y a) (ζ - a)
    (∀ r ≤ t + s, b < cellProcess α x y ζ r) ↔ (∀ r ≤ s, b < g r) := by
  intro a g
  have he (r : ℝ≥0) : cellProcess α x y ζ (t + r) = g r := N6.cellProcess_restart hy hx ht r
  constructor
  · intro h r hr
    rw [← he r]
    exact h _ (add_le_add_right hr t)
  · intro h r hr
    by_cases hr' : r ≤ t
    · exact hprefix r hr'
    · obtain ⟨v, rfl⟩ := exists_add_of_le (le_of_not_ge hr')
      rw [he v]
      exact h v (le_of_add_le_add_left hr)

/-- The excluded cutoff values scale in the mass coordinate, including
the prefix infima and all three jump tests. -/
theorem regularWatchCutoff_mul {m b : ℝ} (hm : 0 < m) (f : Path) :
    RegularWatchCutoff b (fun t => m * f t) ↔ RegularWatchCutoff (b / m) f := by
  have hInf (T : ℝ≥0) : sInf ((fun t => m * f t) '' Iic T) = m * sInf (f '' Iic T) := by
    have H : (fun t => m * f t) '' Iic T = m • (f '' Iic T) := by
      rw [← Set.image_image]
      rfl
    rw [H, Real.sInf_smul_of_nonneg hm.le, smul_eq_mul]
  have hEq (v : ℝ) : m * v = b ↔ v = b / m := by
    rw [eq_div_iff hm.ne', mul_comm v m]
  have hl (t : ℝ≥0) : Function.leftLim (fun t => m * f t) t = m * Function.leftLim f t := by
    simpa only [one_mul] using N28.leftLim_scale f hm (show (0 : ℝ≥0) < 1 from zero_lt_one) t
  have hd (t : ℝ≥0) : drop (fun t => m * f t) t = m * drop f t := by
    rw [drop, hl, drop, mul_sub]
  have hEq' (v : ℝ) : b = m * v ↔ b / m = v := by rw [eq_comm (a := b), hEq, eq_comm]
  unfold RegularWatchCutoff
  have hInf' : b ∈ rationalPrefixInfima (fun t => m * f t) ↔ b / m ∈ rationalPrefixInfima f := by
    simp only [rationalPrefixInfima, mem_range, hInf, hEq]
  simp only [hInf', hl, hd, mul_right_inj' hm.ne', Ne, hEq']

/-- A deterministic sequence of absolute cutoffs can avoid the
exceptional levels of countably many random restarted unit paths,
even when the restart mass is random. -/
theorem exists_countable_bad_inherited_cutoffs {W I : Type*} [MeasurableSpace W] [Countable I]
    {μ : Measure W} [IsFiniteMeasure μ] {x : W → I → ℝ} {f : W → I → Path}
    (hx : ∀ i, Measurable (fun w => x w i)) (hf : ∀ i t, Measurable (fun w => f w i t))
    (hcad : ∀ᵐ w ∂μ, ∀ i, IsCadlag (f w i)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∉ B, ∀ᵐ w ∂μ, ∀ i,
      0 < x w i → RegularWatchCutoff (b / x w i) (f w i) := by
  obtain ⟨B, hB, hreg⟩ := exists_countable_badWatchCutoffs
    (f := fun w i t => x w i * f w i t) (fun i t => (hx i).mul (hf i t))
    (hcad.mono fun w h i => (h i).continuous_comp (continuous_const.mul continuous_id))
  exact ⟨B, hB, fun b hb => (hreg b hb).mono fun _ h i hpos =>
    (regularWatchCutoff_mul hpos _).mp (h i)⟩

/-- The restarted unit system uses cutoff `b / initialSize` at every
descendant of the selected daughter, on its scaled age clock. -/
theorem retainedCellAt_subtree_unit
    (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (v u : Ulam) (s : ℝ≥0)
    (hv : birthTime α x y ζ v ≠ ⊤) (hret : cellRetainedAtAge α x y ζ b v 0)
    (hm : 0 < N6.initialSize α x y ζ v) :
    let m := N6.initialSize α x y ζ v
    retainedCellAt α x b y ζ ((birthTime α x y ζ v).toNNReal + s) (u ++ v) =
      m * retainedCellAt α 1 (b / m) (fun w => y (w ++ v)) (fun w => ζ (w ++ v))
        ((m ^ α).toNNReal * s) u := by
  intro m
  rw [retainedCellAt_subtree α x b y ζ v u s hv hret]
  simpa only [mul_one] using retainedCellAt_scale α 1 b hm (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) u s

/-- Reindexing a later-born row of the continuing mother preserves
the cutoff tests of every descendant in that row. The jump time and
size correspondences are those of the restarted mother's rank map. -/
theorem cellRetainedAtAge_continuingMother_row
    {α x b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (hy : IsCadlag (y [])) (hx : 0 < x)
    (ht : 0 < cell α x y ζ [] t) (hprefix : ∀ s ≤ t, b < cell α x y ζ [] s)
    (hY : Y [] = TailAtomless.futurePath (y []) (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * t)))
    (hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * t) : ℝ≥0))
    {j k : ℕ} (hyRow : ∀ v, Y (v ++ [j]) = y (v ++ [k]))
    (hζRow : ∀ v, L (v ++ [j]) = ζ (v ++ [k]))
    (hsize : negJumpSize (cell α (cell α x y ζ [] t) Y L []) j = negJumpSize (cell α x y ζ []) k)
    (htime : negJumpTime (cell α x y ζ []) k =
      (t : ℝ≥0∞) + negJumpTime (cell α (cell α x y ζ [] t) Y L []) j)
    (hfin : negJumpTime (cell α (cell α x y ζ [] t) Y L []) j ≠ ⊤)
    (u : Ulam) (s : ℝ≥0) :
    cellRetainedAtAge α x y ζ b (u ++ [k]) s ↔
      cellRetainedAtAge α (cell α x y ζ [] t) Y L b (u ++ [j]) s := by
  let m := cell α x y ζ [] t
  have he (v : Ulam) : cell α x y ζ (v ++ [k]) = cell α m Y L (v ++ [j]) := by
    rw [N6.cell_subtree α x y ζ [k] v, N6.cell_subtree α m Y L [j] v,
      show (fun w => Y (w ++ [j])) = (fun w => y (w ++ [k])) from funext hyRow,
      show (fun w => L (w ++ [j])) = (fun w => ζ (w ++ [k])) from funext hζRow]
    have hk : N6.initialSize α x y ζ [k] = negJumpSize (cell α x y ζ []) k := rfl
    have hj : N6.initialSize α m Y L [j] = negJumpSize (cell α m Y L []) j := rfl
    rw [hk, hj, hsize]
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append, cellRetainedAtAge]
    have he0 : cell α x y ζ [k] = cell α m Y L [j] := he []
    rw [he0, htime, ENNReal.toNNReal_add ENNReal.coe_ne_top hfin, ENNReal.toNNReal_coe]
    apply and_congr_right
    intro _
    simpa only [cell, m, hY, hL] using
      (continuingMother_survival_iff hy hx ht hprefix (negJumpTime (cell α m Y L []) j).toNNReal)
  | cons i u ih =>
    rw [List.cons_append, List.cons_append, cellRetainedAtAge, cellRetainedAtAge]
    have hei : cell α x y ζ (i :: (u ++ [k])) = cell α m Y L (i :: (u ++ [j])) := he (i :: u)
    rw [hei, he u]
    exact and_congr_right (fun _ => ih _)

end GrowthFragmentationMartingales.T68R
