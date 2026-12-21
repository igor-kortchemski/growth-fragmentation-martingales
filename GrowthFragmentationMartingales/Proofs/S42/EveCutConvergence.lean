/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EarlyDaughters
public import GrowthFragmentationMartingales.Proofs.S42.PopulationRightTail

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N22 N26

/-- The daughters born strictly after a cut, indexed by their original Eve
ranks and evaluated at the advanced time. -/
noncomputable def cutEveSideCell (α : ℝ) (e : Path) (ξ : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (b t : ℝ≥0) (j : ℕ) (u : Ulam) : ℝ :=
  if (b : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (b + t : ℝ≥0) then
    cellAt α (eveDaughterSize e j) (fun v => ξ (v ++ [j])) (fun v => ζ (v ++ [j])) u
      (b + t - (eveJumpTime e j).toNNReal)
  else 0

/-- The late births that enter when advancing a fixed time by the cut have
vanishing total initial weight. -/
theorem tendsto_newDaughterWeight (e : Path) (t : ℝ≥0) (q : ℝ)
    (hJ : jumpPowerSum e q (t + 1 : ℝ≥0) ≠ ⊤) :
    Tendsto (fun b : ℝ≥0 => ∑' j, if (t : ℝ≥0∞) < eveJumpTime e j ∧
      eveJumpTime e j ≤ (t + b : ℝ≥0) then birthWeight q (eveDaughterSize e j) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let W (j : ℕ) := if eveJumpTime e j ≤ (t + 1 : ℝ≥0) then
    birthWeight q (eveDaughterSize e j) else 0
  have hW : (∑' j, W j) ≠ ⊤ := ne_top_of_le_ne_top hJ (tsum_eveDaughter_le_jumpPowerSum e q (t + 1))
  let F (b : ℝ≥0) (j : ℕ) := if (t : ℝ≥0∞) < eveJumpTime e j ∧
      eveJumpTime e j ≤ (t + b : ℝ≥0) then birthWeight q (eveDaughterSize e j) else 0
  have hb : ∀ᶠ b : ℝ≥0 in 𝓝[>] 0, b < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have he (j : ℕ) : Tendsto (fun b => F b j) (𝓝[>] 0) (𝓝 0) := by
    by_cases hj : (t : ℝ≥0∞) < eveJumpTime e j
    · have hcont : Continuous (fun b : ℝ≥0 => ((t + b : ℝ≥0) : ℝ≥0∞)) :=
        ENNReal.continuous_coe.comp (continuous_const.add continuous_id)
      have hlt : ∀ᶠ b : ℝ≥0 in 𝓝[>] 0, ((t + b : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j :=
        (hcont.continuousAt.continuousWithinAt).eventually (Iio_mem_nhds (by simpa only [add_zero] using hj))
      apply tendsto_const_nhds.congr'
      exact hlt.mono fun _ hr => (ite_eq_right (fun k => hr.not_ge k.2)).symm
    · simpa only [F, hj, false_and, ite_false] using tendsto_const_nhds
  have hconv := tendsto_lintegral_filter_of_dominated_convergence
    (μ := Measure.count) (l := 𝓝[>] (0 : ℝ≥0)) (F := F) (f := fun _ => 0) W
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (hb.mono fun b hr => ae_of_all _ fun j => by
      by_cases hj : (t : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (t + b : ℝ≥0)
      · have hk : eveJumpTime e j ≤ (t + 1 : ℝ≥0) :=
          hj.2.trans (ENNReal.coe_le_coe.mpr (add_le_add_right hr.le t))
        simp only [F, W, ite_eq_left hj, ite_eq_left hk, le_rfl]
      · simp only [F, ite_eq_right hj, zero_le])
    (by simpa only [lintegral_count] using hW)
    (ae_of_all _ he)
  simpa only [lintegral_count, lintegral_zero] using hconv

private theorem eveDaughterSize_nonneg (e : Path) (j : ℕ) : 0 ≤ eveDaughterSize e j := by
  by_cases h : eveJumpTime e j ≠ ⊤
  · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp h
    rw [eveDaughterSize_of_rank hs]
    exact ((discountedJump_pos_iff e s).mp hs.1).le
  · rw [eveDaughterSize_of_not_rank (fun he => h (eveJumpTime_ne_top_iff.mpr he))]

private theorem eveDaughterSize_pos_of_finite {e : Path} {j : ℕ} (h : eveJumpTime e j ≠ ⊤) :
    0 < eveDaughterSize e j := by
  obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp h
  rw [eveDaughterSize_of_rank hs]
  exact (discountedJump_pos_iff e s).mp hs.1

/-- For a fixed Eve path each side cell converges at a right cut, with the
original Eve rank retained. -/
theorem tendsto_cutEveSideCell {α : ℝ} (e : Path) {ξ : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (ξ u)) (t : ℝ≥0) (j : ℕ) (u : Ulam) :
    Tendsto (fun b => cutEveSideCell α e ξ ζ b t j u) (𝓝[>] 0)
      (𝓝 (cutEveSideCell α e ξ ζ 0 t j u)) := by
  let T := eveJumpTime e j
  have hpos : 0 < T := by
    by_cases h : T = ⊤
    · simp [h]
    · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp h
      have hp := (discountedJump_pos_iff e s).mp hs.1
      have hs₀ : 0 < s := pos_of_ne_zero (fun he => by simp only [he, negJump_zero, lt_irrefl] at hp)
      change 0 < eveJumpTime e j
      rw [eveJumpTime_of_rank hs]
      exact ENNReal.coe_pos.mpr hs₀
  unfold cutEveSideCell
  by_cases ht : T ≤ (t : ℝ≥0∞)
  · have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have ht' : T.toNNReal ≤ t := ENNReal.toNNReal_mono ENNReal.coe_ne_top ht
    have he : ∀ᶠ b : ℝ≥0 in 𝓝[>] 0, (b : ℝ≥0∞) < T :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds
        (by simpa only [ENNReal.coe_zero] using hpos)))
    have hshift : Tendsto (fun b : ℝ≥0 => b + (t - T.toNNReal)) (𝓝[>] 0) (𝓝[>] (t - T.toNNReal)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hm : Tendsto (fun b : ℝ≥0 => b + (t - T.toNNReal)) (𝓝 0)
            (𝓝 (0 + (t - T.toNNReal))) := (continuous_add_const _).continuousAt
        simpa only [zero_add] using hm.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with b hb
        exact lt_add_of_pos_left _ hb
    have H := (tendsto_cellAt_nhdsGT (α := α) (x := eveDaughterSize e j)
      (y := fun v => ξ (v ++ [j])) (l := fun v => ζ (v ++ [j])) (fun v => hy _) u
      (t - T.toNNReal)).comp hshift
    simp only [zero_add, ite_eq_left (show (↑(0 : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j ∧
      eveJumpTime e j ≤ (t : ℝ≥0∞) from ⟨ENNReal.coe_zero.symm ▸ hpos, ht⟩)]
    refine H.congr' ?_
    filter_upwards [he] with b hb
    have ht'' : T ≤ ((b + t : ℝ≥0) : ℝ≥0∞) := ht.trans
      (ENNReal.coe_le_coe.mpr (le_self_add (a := t) (b := b) |>.trans_eq (add_comm _ _)))
    rw [ite_eq_left (show (b : ℝ≥0∞) < eveJumpTime e j ∧
      eveJumpTime e j ≤ (b + t : ℝ≥0) from ⟨hb, ht''⟩), add_tsub_assoc_of_le ht']
    rfl
  · have hcont : Continuous (fun b : ℝ≥0 => ((b + t : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp (continuous_id.add continuous_const)
    have hlt : ∀ᶠ b : ℝ≥0 in 𝓝[>] 0, ((b + t : ℝ≥0) : ℝ≥0∞) < T :=
      (hcont.continuousAt.continuousWithinAt).eventually (Iio_mem_nhds (by simpa only [zero_add] using lt_of_not_ge ht))
    simp only [zero_add, show ¬ ((↑(0 : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (t : ℝ≥0∞)) from fun hh => ht hh.2, ite_false]
    exact tendsto_const_nhds.congr' (hlt.mono fun b hb => (ite_eq_right (fun hh => hb.not_ge hh.2)).symm)

/-- Adding the new daughters between the two times is the only possible increase
of the expected power of the cut population. -/
theorem lintegral_cutEveSideCell_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α q : ℝ} (hc : c.IsAdmissible ω) (hq : 0 < q) (hk : c.kappa q ≤ 0)
    (h : IsCellDriving c ξ ζ μ) (e : Path) (b t : ℝ≥0) :
    (∫⁻ w, ∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b t j u) ∂μ) ≤
      (∫⁻ w, ∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 t j u) ∂μ) +
        ∑' j, if (t : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (t + b : ℝ≥0) then
          birthWeight q (eveDaughterSize e j) else 0 := by
  classical
  let V (b : ℝ≥0) (j : ℕ) (w : Ω) :=
    if (b : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (b + t : ℝ≥0) then
      popSum α (eveDaughterSize e j) (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
        (b + t - (eveJumpTime e j).toNNReal) else 0
  have he (b : ℝ≥0) (j : ℕ) (w : Ω) :
      (∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b t j u)) = V b j w := by
    unfold V
    split_ifs with h
    · simp only [cutEveSideCell, h, and_self, ite_true, popSum, birthWeight]
    · simp only [cutEveSideCell, h, ite_false, birthWeight, lt_irrefl, tsum_zero]
  have hm (r : ℝ≥0) (j : ℕ) : Measurable (V r j) := by
    unfold V
    split_ifs
    · exact measurable_popSum (isCellDriving_subtree h [j]) α _ q _
    · exact measurable_const
  simp_rw [he, lintegral_tsum (fun j => (hm _ j).aemeasurable), ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hb : (b : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (b + t : ℝ≥0)
  · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hb.2
    have hz := eveDaughterSize_pos_of_finite hfin
    have hp : (↑(0 : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j :=
      (ENNReal.coe_le_coe.mpr (zero_le (a := b))).trans_lt hb.1
    by_cases ht : eveJumpTime e j ≤ (t : ℝ≥0∞)
    · rw [show (V b j) = _ from funext fun _ => ite_eq_left hb]
      have h₀ : V 0 j = fun w =>
          popSum α (eveDaughterSize e j) (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
            (t - (eveJumpTime e j).toNNReal) := funext fun w => by
        unfold V
        simp only [zero_add, ite_eq_left (show (↑(0 : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j ∧
          eveJumpTime e j ≤ (t : ℝ≥0∞) from ⟨hp, ht⟩)]
      rw [h₀]
      refine (antitone_lintegral_popSum hc hz hq.le hk (isCellDriving_subtree h [j]) ?_).trans
        (le_self_add (a := _) (b := _))
      exact tsub_le_tsub_right (by simpa only [add_comm] using le_self_add (a := t) (b := b)) _
    · have hbt : eveJumpTime e j ≤ (t + b : ℝ≥0) := by simpa only [add_comm] using hb.2
      rw [ite_eq_left ⟨lt_of_not_ge ht, hbt⟩]
      change (∫⁻ w, V b j w ∂μ) ≤ _
      simp only [V, ite_eq_left hb]
      exact (lintegral_popSum_le_sub (isCellDriving_subtree h [j]) hq.le hk hc.1 _ _).trans
        (le_add_left (le_refl _))
  · simp only [V, ite_eq_right hb, lintegral_zero, zero_le]

/-- A pointwise limit and an upper bound on the total integrals give convergence
of the integrated positive and negative differences. -/
theorem tendsto_lintegral_tsub_add_tsub_zero {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter I} [IsCountablyGenerated l] {F : I → Ω → ℝ≥0∞}
    {G : Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) (hG : Measurable G)
    (hfin : (∫⁻ w, G w ∂μ) ≠ ⊤)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun i => F i w) l (𝓝 (G w)))
    {B : I → ℝ≥0∞} (hB : Tendsto B l (𝓝 0))
    (hbound : ∀ᶠ i in l, (∫⁻ w, F i w ∂μ) ≤ (∫⁻ w, G w ∂μ) + B i) :
    Tendsto (fun i => ∫⁻ w, (F i w - G w) + (G w - F i w) ∂μ) l (𝓝 0) := by
  let M := ∫⁻ w, G w ∂μ
  let A (i : I) := ∫⁻ w, min (F i w) (G w) ∂μ
  have hA : Tendsto A l (𝓝 M) := by
    refine tendsto_lintegral_filter_of_dominated_convergence G
      (Eventually.of_forall fun i => (hF i).min hG)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => min_le_right _ _) hfin ?_
    exact hlim.mono fun w hw => by
      simpa only [min_self] using hw.min (tendsto_const_nhds (x := G w))
  have hdiff (i : I) :
      (∫⁻ w, (F i w - G w) + (G w - F i w) ∂μ) + (A i + A i) =
        (∫⁻ w, F i w ∂μ) + M := by
    rw [← lintegral_add_left ((hF i).min hG), ← lintegral_add_right]
    · rw [← lintegral_add_left (hF i)]
      apply lintegral_congr
      intro w
      have he (f g : ℝ≥0∞) : (f - g) + (g - f) + (min f g + min f g) = f + g := by
        rcases le_total f g with h | h
        · rw [min_eq_left h, tsub_eq_zero_of_le h, zero_add, ← add_assoc,
            tsub_add_cancel_of_le h, add_comm]
        · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero, ← add_assoc, tsub_add_cancel_of_le h]
      exact he _ _
    · exact ((hF i).min hG).add ((hF i).min hG)
  have hle : ∀ᶠ i in l, (∫⁻ w, (F i w - G w) + (G w - F i w) ∂μ) ≤
      M + B i + M - (A i + A i) := by
    filter_upwards [hbound] with i hi
    have hAi : A i ≠ ⊤ := ne_top_of_le_ne_top hfin (lintegral_mono fun _ => min_le_right _ _)
    apply ENNReal.le_sub_of_add_le_right (ENNReal.add_ne_top.mpr ⟨hAi, hAi⟩)
    rw [hdiff]
    exact add_le_add_left hi _
  have hupper : Tendsto (fun i => M + B i + M - (A i + A i)) l (𝓝 0) := by
    simpa only [add_zero, tsub_self] using
      (ENNReal.Tendsto.sub (((tendsto_const_nhds (x := M)).add hB).add
        (tendsto_const_nhds (x := M))) (hA.add hA) (Or.inr (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => zero_le) hle

private theorem measurable_cutEveSideCell {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α : ℝ) (e : Path) (b t : ℝ≥0) (j : ℕ) (u : Ulam) :
    Measurable (fun w => cutEveSideCell α e (ξ w) (ζ w) b t j u) := by
  unfold cutEveSideCell
  split_ifs
  · exact measurable_cellAt (isCellDriving_subtree h [j]) α _ _ _
  · exact measurable_const

private theorem continuous_birthWeight_pos {q : ℝ} (hq : 0 < q) :
    Continuous (birthWeight q : ℝ → ℝ≥0∞) := by
  have he (z : ℝ) : birthWeight q z = ENNReal.ofReal ((max z 0) ^ q) := by
    rcases le_or_gt z 0 with hz | hz
    · simp [birthWeight, hz.not_gt, max_eq_right hz, Real.zero_rpow hq.ne']
    · simp [birthWeight, hz, max_eq_left hz.le]
  rw [funext he]
  exact ENNReal.continuous_ofReal.comp ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr hq.le))

/-- The expected side power at the uncut time is finite whenever the power
of the entrance jumps on the horizon is finite. -/
theorem lintegral_cutEveSideCell_zero_ne_top {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α q : ℝ} (hc : c.IsAdmissible ω) (hq : 0 ≤ q) (hk : c.kappa q ≤ 0)
    (h : IsCellDriving c ξ ζ μ) (e : Path) (t : ℝ≥0)
    (hJ : jumpPowerSum e q (t + 1 : ℝ≥0) ≠ ⊤) :
    (∫⁻ w, ∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 t j u) ∂μ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono ?_).trans (lintegral_popSumE_le (α := α) h hq hk hc.1 e t))
  · apply ENNReal.add_ne_top.mpr
    refine ⟨by unfold birthWeight; split_ifs <;> simp, ne_top_of_le_ne_top hJ ?_⟩
    refine (tsum_eveDaughter_le_jumpPowerSum e q t).trans ?_
    unfold jumpPowerSum
    apply ENNReal.tsum_le_tsum
    intro s
    by_cases hs : 0 < s ∧ (s : ℝ≥0∞) ≤ t ∧ 0 < negJump e s
    · have hst : (s : ℝ≥0∞) ≤ (t + 1 : ℝ≥0) :=
        hs.2.1.trans (ENNReal.coe_le_coe.mpr (le_self_add (a := t) (b := 1)))
      rw [ite_eq_left hs, ite_eq_left ⟨hs.1, hst, hs.2.2⟩]
    · rw [ite_eq_right hs]
      exact zero_le
  · intro w
    change (∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 t j u)) ≤
      popSumE α e (ξ w) (ζ w) q t
    rw [popSumE_eq]
    refine le_trans (show (∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 t j u)) ≤
        (∑' j, if eveJumpTime e j ≤ t then popSum α (eveDaughterSize e j)
          (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
          (t - (eveJumpTime e j).toNNReal) else 0) from ?_) (le_add_left le_rfl)
    · apply ENNReal.tsum_le_tsum
      intro j
      by_cases hj : (↑(0 : ℝ≥0) : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (t : ℝ≥0∞)
      · simp only [cutEveSideCell, zero_add, hj.1, hj.2, true_and, ite_true, birthWeight, popSum, le_rfl]
      · simp only [cutEveSideCell, zero_add, ite_eq_right hj, birthWeight, lt_irrefl, ite_false, tsum_zero, zero_le]

/-- The expected sum of coordinatewise power differences tends to zero
for the side families kept by a shrinking cut. -/
theorem tendsto_lintegral_cutEveSideCell_powerDifference {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α q : ℝ} (hc : c.IsAdmissible ω) (hq : 0 < q) (hk : c.kappa q ≤ 0)
    (h : IsCellDriving c ξ ζ μ) (e : Path) (t : ℝ≥0)
    (hJ : jumpPowerSum e q (t + 1 : ℝ≥0) ≠ ⊤) :
    let V (b : ℝ≥0) (w : Ω) (j : ℕ) (u : Ulam) :=
      birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b t j u)
    Tendsto (fun b => ∫⁻ w, ∑' j, ∑' u, ((V b w j u - V 0 w j u) +
      (V 0 w j u - V b w j u)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro V
  have hfin := lintegral_cutEveSideCell_zero_ne_top (α := α) hc hq.le hk h e t hJ
  let : MeasurableSpace Ulam := ⊤
  let : MeasurableSingletonClass Ulam := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let := (h.isDriver []).isProbabilityMeasure
  let F (b : ℝ≥0) (p : Ω × (ℕ × Ulam)) := V b p.1 p.2.1 p.2.2
  let M : Measure (Ω × (ℕ × Ulam)) := μ.prod Measure.count
  have hF (b : ℝ≥0) : Measurable (F b) := by
    apply measurable_from_prod_countable_left
    intro l
    exact (measurable_birthWeight q).comp (measurable_cutEveSideCell h α e b t l.1 l.2)
  have hEval (b : ℝ≥0) :
      (∫⁻ p, F b p ∂M) = ∫⁻ w, ∑' j, ∑' u, V b w j u ∂μ := by
    rw [lintegral_prod _ (hF b).aemeasurable]
    apply lintegral_congr
    intro w
    rw [lintegral_count, ENNReal.tsum_prod']
  have hb (p : Ω × (ℕ × Ulam)) : Tendsto (fun b => F b p) (𝓝[>] 0) (𝓝 (F 0 p)) :=
    (continuous_birthWeight_pos hq).continuousAt.tendsto.comp
      (tendsto_cutEveSideCell e (fun v => (h.isDriver v).cadlag _) t p.2.1 p.2.2)
  have hh := tendsto_lintegral_tsub_add_tsub_zero hF (hF 0) ((hEval 0).symm ▸ hfin)
    (ae_of_all _ hb) (tendsto_newDaughterWeight e t q hJ)
    (Eventually.of_forall fun b => by
      rw [hEval b, hEval 0]
      exact lintegral_cutEveSideCell_le hc hq hk h e b t)
  refine hh.congr' (Eventually.of_forall fun b => ?_)
  let J (p : Ω × (ℕ × Ulam)) := (F b p - F 0 p) + (F 0 p - F b p)
  change (∫⁻ p, J p ∂M) = _
  have hJ' : Measurable J := ((hF b).sub (hF 0)).add ((hF 0).sub (hF b))
  rw [lintegral_prod _ hJ'.aemeasurable]
  apply lintegral_congr
  intro w
  rw [lintegral_count, ENNReal.tsum_prod']

/-- The sum of coordinatewise power differences for the cut side population
converges to zero in probability. -/
theorem tendsto_measure_cutEveSideCell_powerDifference {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α q : ℝ} (hc : c.IsAdmissible ω) (hq : 0 < q) (hk : c.kappa q ≤ 0)
    (h : IsCellDriving c ξ ζ μ) (e : Path) (t : ℝ≥0)
    (hJ : jumpPowerSum e q (t + 1 : ℝ≥0) ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ⊤) :
    let V (b : ℝ≥0) (w : Ω) (j : ℕ) (u : Ulam) :=
      birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b t j u)
    Tendsto (fun b => μ {w | ε ≤ ∑' j, ∑' u,
      ((V b w j u - V 0 w j u) + (V 0 w j u - V b w j u))}) (𝓝[>] 0) (𝓝 0) := by
  intro V
  let D (b : ℝ≥0) (w : Ω) := ∑' j, ∑' u, ((V b w j u - V 0 w j u) + (V 0 w j u - V b w j u))
  have hV (b : ℝ≥0) (j : ℕ) (u : Ulam) : Measurable (fun w => V b w j u) :=
    (measurable_birthWeight q).comp (measurable_cutEveSideCell h α e b t j u)
  have hD (b : ℝ≥0) : Measurable (D b) := Measurable.tsum fun j => Measurable.tsum fun u =>
    ((hV b j u).sub (hV 0 j u)).add ((hV 0 j u).sub (hV b j u))
  have hlim : Tendsto (fun b => ∫⁻ w, D b w ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_lintegral_cutEveSideCell_powerDifference (α := α) hc hq hk h e t hJ
  have hbound (b : ℝ≥0) : μ {w | ε ≤ D b w} ≤ (∫⁻ w, D b w ∂μ) / ε :=
    meas_ge_le_lintegral_div (hD b).aemeasurable hε.ne' hεfin
  have hu : Tendsto (fun b => (∫⁻ w, D b w ∂μ) / ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      ENNReal.Tendsto.mul_const (b := ε⁻¹) hlim (Or.inr (ENNReal.inv_ne_top.mpr hε.ne'))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) hbound

end GrowthFragmentationMartingales.N28
