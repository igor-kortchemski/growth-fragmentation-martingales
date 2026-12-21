/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ReadoutJumpCover
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalJumpSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.CellReadoutMeasurable
public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Rational tests give a jointly measurable first strict crossing
of a level. At regular cutoffs this is also the first weak crossing. -/
@[expose] noncomputable def rationalFreezeDate (b : ℝ) (f : Path) : ℝ≥0∞ :=
  ⨅ r : ℚ, if f (Real.toNNReal r) < b then ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) else ⊤

theorem antitone_rationalFreezeDate (f : Path) : Antitone (fun b => rationalFreezeDate b f) := by
  intro b c h
  apply iInf_mono
  intro r
  by_cases hr : f (Real.toNNReal r) < b
  · rw [ite_eq_left hr, ite_eq_left (hr.trans_le h)]
  · rw [ite_eq_right hr]
    exact le_top

theorem measurable_rationalFreezeDate {W : Type*} [MeasurableSpace W] {f : W → Path}
    (hf : ∀ t, Measurable (fun w => f w t)) {b : W → ℝ} (hb : Measurable b) :
    Measurable (fun w => rationalFreezeDate (b w) (f w)) :=
  Measurable.iInf fun r => measurable_const.ite (measurableSet_lt (hf (Real.toNNReal r)) hb) measurable_const

theorem rationalFreezeDate_eq_watchFreezeTime {f : Path} (hf : IsCadlag f) {b : ℝ}
    (hb : b ∉ rationalPrefixInfima f) :
    rationalFreezeDate b f = watchFreezeTime b f := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨v, hv, hv'⟩ := exists_between h
    have hfin : v ≠ ⊤ := ne_of_lt (hv'.trans_le le_top)
    have hV : watchFreezeTime b f < (v.toNNReal : ℝ≥0∞) := by
      rwa [ENNReal.coe_toNNReal hfin]
    obtain ⟨s, hs, hval⟩ := strict_undershoot_after_watchFreezeTime hf hb hV
    obtain ⟨t, hst, htest⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hf.isRightContinuous s).tendsto (Iio_mem_nhds hval))
    obtain ⟨r, _, hsr, hrt⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp (lt_min hs hst)
    have h₁ : f (Real.toNNReal r) < b := htest ⟨hsr, hrt.trans_le (min_le_right _ _)⟩
    have h₂ : rationalFreezeDate b f ≤ ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := by
      unfold rationalFreezeDate
      exact iInf_le_of_le r (by rw [ite_eq_left h₁])
    apply hv'.not_ge
    rw [← ENNReal.coe_toNNReal hfin]
    exact h₂.trans (ENNReal.coe_le_coe.mpr (hrt.trans_le (min_le_left _ _)).le)
  · unfold rationalFreezeDate
    apply le_iInf
    intro r
    split
    · exact watchFreezeTime_le_of_le (le_of_lt (by assumption))
    · exact le_top

/-- A candidate date after restarting at mass `m`. The unscaled
date as a function of the inherited cutoff is supplied by the
candidate, and may be constant for a birth or a live jump. -/
@[expose] noncomputable def restartCandidateDate (β : ℝ) (b : ℝ≥0)
    (age : ℝ → ℝ≥0∞) (m : ℝ≥0) : ℝ≥0∞ :=
  ((m ^ β : ℝ≥0) : ℝ≥0∞) * age ((b : ℝ) / m)

theorem restartCandidateDate_lt {β : ℝ} (hβ : 0 < β) (b : ℝ≥0)
    {age : ℝ → ℝ≥0∞} (hanti : Antitone age)
    {u v : ℝ≥0} (hu : 0 < u) (huv : u < v)
    (hpos : 0 < restartCandidateDate β b age u)
    (hfin : restartCandidateDate β b age v < ⊤) :
    restartCandidateDate β b age u < restartCandidateDate β b age v := by
  let F (z : ℝ≥0) := age ((b : ℝ) / z)
  have he : F u ≤ F v := hanti (div_le_div_of_nonneg_left b.2 (show 0 < (u : ℝ) from hu)
    (show (u : ℝ) ≤ v from huv.le))
  have h₀ : F u ≠ 0 := by
    intro h
    apply hpos.ne'
    change ((u ^ β : ℝ≥0) : ℝ≥0∞) * F u = 0
    rw [h, mul_zero]
  have h₁ : F v ≠ ⊤ := by
    intro h
    apply hfin.ne
    change ((v ^ β : ℝ≥0) : ℝ≥0∞) * F v = ⊤
    rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos (hu.trans huv)).ne')]
  have h₂ : F u ≠ ⊤ := ne_of_lt (he.trans_lt h₁.lt_top)
  change ((u ^ β : ℝ≥0) : ℝ≥0∞) * F u < ((v ^ β : ℝ≥0) : ℝ≥0∞) * F v
  refine ((ENNReal.mul_lt_mul_iff_left h₀ h₂).mpr
    (ENNReal.coe_lt_coe.mpr (NNReal.rpow_lt_rpow huv hβ))).trans_le ?_
  gcongr

/-- Positive finite collisions of two candidate dates have a null set
of negative jump marks. This covers a freeze in one subtree and a
birth or live jump in the other, as well as two freezes. -/
theorem measure_restartCandidateDate_collision
    (ν : Measure ℝ) [NullSingletonClass ν] {β : ℝ} (hβ : 0 < β) (b P : ℝ≥0)
    (hP : 0 < P) {L R : ℝ → ℝ≥0∞} (hL : Antitone L) (hR : Antitone R) :
    let m (j : ℝ) := ((P : ℝ) * Real.exp j).toNNReal
    ν {j : ℝ | j < 0 ∧ 0 < restartCandidateDate β b L (m j) ∧
      restartCandidateDate β b L (m j) < ⊤ ∧
      restartCandidateDate β b L (m j) = restartCandidateDate β b R (P - m j)} = 0 := by
  intro m
  have hmpos (j : ℝ) : 0 < (P : ℝ) * Real.exp j := mul_pos hP (Real.exp_pos _)
  have hmono : StrictMono m := by
    intro j k hjk
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ (hmpos j).le, Real.coe_toNNReal _ (hmpos k).le]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hjk) hP
  have hrange (j : ℝ) (hj : j < 0) : m j ∈ Ioo 0 P := by
    refine ⟨Real.toNNReal_pos.mpr (hmpos j), ?_⟩
    have H := hmono hj
    simpa only [m, Real.exp_zero, mul_one, Real.toNNReal_coe] using H
  apply Set.Subsingleton.measure_zero
  intro j hj k hk
  have H (j k : ℝ) (hj : 0 < restartCandidateDate β b L (m j))
      (hk : restartCandidateDate β b L (m k) < ⊤)
      (hj' : restartCandidateDate β b L (m j) = restartCandidateDate β b R (P - m j))
      (hk' : restartCandidateDate β b L (m k) = restartCandidateDate β b R (P - m k))
      (hjP : m j < P) (hkP : m k < P) (hjk : j < k) : False := by
    have h := hmono hjk
    have H₁ := restartCandidateDate_lt hβ b hL (Real.toNNReal_pos.mpr (hmpos j)) h hj hk
    have H₂ := restartCandidateDate_lt hβ b hR (tsub_pos_of_lt hkP)
      (tsub_lt_tsub_left_of_le hkP.le h) (hk' ▸ hj.trans H₁) (hj' ▸ H₁.trans hk)
    exact H₁.not_gt (by rwa [← hj', ← hk'] at H₂)
  rcases lt_trichotomy j k with h | h | h
  · exact (H j k hj.2.1 hk.2.2.1 hj.2.2.2 hk.2.2.2 (hrange j hj.1).2 (hrange k hk.1).2 h).elim
  · exact h
  · exact (H k j hk.2.1 hj.2.2.1 hk.2.2.2 hj.2.2.2 (hrange k hk.1).2 (hrange j hj.1).2 h).elim

/-- Birth, full-cell jump, or cutoff erasure of a fixed Ulam label. -/
abbrev RestartDateIndex := Ulam × (ℕ ⊕ Bool)

/-- A deterministic measurable candidate family from the age, birth
and full-cell observations. The cover holds at every tree satisfying
the stated path conditions. -/
theorem exists_measurable_unit_restartDateFamily_of_eval
    {W : Type*} [MeasurableSpace W] {ξ : W → Ulam → Path} {ζ : W → Ulam → ℝ≥0∞}
    (α : ℝ) (hξ : ∀ w u, IsCadlag (ξ w u))
    (hB : ∀ u, Measurable (fun w => birthTime α 1 (ξ w) (ζ w) u))
    (hA : ∀ u t, Measurable (fun w => cell α 1 (ξ w) (ζ w) u t))
    (hAt : ∀ u t, Measurable (fun w => cellAt α 1 (ξ w) (ζ w) u t)) :
    ∃ C : RestartDateIndex → W × ℝ → ℝ≥0∞,
      (∀ i, Measurable (C i)) ∧ (∀ i w, Antitone (fun b => C i (w, b))) ∧
      (∀ w₁ w₂ : W,
        (∀ u, birthTime α 1 (ξ w₁) (ζ w₁) u = birthTime α 1 (ξ w₂) (ζ w₂) u) →
        (∀ u, cellAt α 1 (ξ w₁) (ζ w₁) u = cellAt α 1 (ξ w₂) (ζ w₂) u) →
        (∀ u, birthTime α 1 (ξ w₁) (ζ w₁) u ≠ ⊤ → cell α 1 (ξ w₁) (ζ w₁) u = cell α 1 (ξ w₂) (ζ w₂) u) →
        ∀ i b, C i (w₁, b) = C i (w₂, b)) ∧
      ∀ w : W, (∀ u, IsCadlag (cellAt α 1 (ξ w) (ζ w) u)) → ∀ b : ℝ, (∀ u, IsCadlag (cell α 1 (ξ w) (ζ w) u) ∧
        b ∉ rationalPrefixInfima (cell α 1 (ξ w) (ζ w) u)) →
      (∀ T : ℝ≥0, (retainedBirths α 1 b (ξ w) (ζ w) T).Finite) →
      ∀ (t : ℝ≥0), 0 < t → ∀ a : List Bool, ¬ ContinuousAt (fun s => cellBinaryReadout α 1 b (ξ w) (ζ w) s a) t →
        ∃ i, (t : ℝ≥0∞) = C i (w, b) := by
  classical
  obtain ⟨Recover, hRecover, hRecover_eq⟩ := exists_measurable_cadlag_recovery
  let D (u : Ulam) (w : W) := Recover (fun r : ℚ => cellAt α 1 (ξ w) (ζ w) u (Real.toNNReal r))
  have hD (u : Ulam) : Measurable (D u) :=
    hRecover.comp (Measurable.of_eval fun r : ℚ => hAt u (Real.toNNReal r))
  let C (i : RestartDateIndex) (wb : W × ℝ) : ℝ≥0∞ :=
    match i.2 with
    | .inl n => ((BGW.Skorokhod.localJumpTimeCover n (D i.1 wb.1)).untopD 0 : ℝ≥0)
    | .inr false => birthTime α 1 (ξ wb.1) (ζ wb.1) i.1
    | .inr true => birthTime α 1 (ξ wb.1) (ζ wb.1) i.1 +
        rationalFreezeDate wb.2 (cell α 1 (ξ wb.1) (ζ wb.1) i.1)
  have hC (i : RestartDateIndex) : Measurable (C i) := by
    obtain ⟨u, n | b⟩ := i
    · exact measurable_coe_nnreal_ennreal.comp
        (((BGW.Skorokhod.localJumpTimeCover_spec.1 n).comp ((hD u).comp measurable_fst)).untopD 0)
    · cases b
      · exact (hB u).comp measurable_fst
      · exact ((hB u).comp measurable_fst).add
          (measurable_rationalFreezeDate
            (fun t => (hA u t).comp measurable_fst) measurable_snd)
  have hanti (i : RestartDateIndex) (w : W) : Antitone (fun b => C i (w, b)) := by
    obtain ⟨u, n | b⟩ := i
    · exact fun _ _ _ => le_rfl
    · cases b
      · exact fun _ _ _ => le_rfl
      · intro a b hab
        exact add_le_add_right ((antitone_rationalFreezeDate (cell α 1 (ξ w) (ζ w) u)) hab) _
  refine ⟨C, hC, hanti, ?_, ?_⟩
  · intro w₁ w₂ hbirth hpath hage i b
    obtain ⟨u, n | k⟩ := i
    · have hDu : D u w₁ = D u w₂ := by simp only [D, hpath u]
      simp only [C, hDu]
    · cases k
      · exact hbirth u
      · change birthTime α 1 (ξ w₁) (ζ w₁) u + rationalFreezeDate b (cell α 1 (ξ w₁) (ζ w₁) u) =
          birthTime α 1 (ξ w₂) (ζ w₂) u + rationalFreezeDate b (cell α 1 (ξ w₂) (ζ w₂) u)
        by_cases hu : birthTime α 1 (ξ w₁) (ζ w₁) u = ⊤
        · rw [← hbirth u, hu, top_add, top_add]
        · rw [hbirth u, hage u hu]

  intro w hw b hreg hfin t ht a hjump
  have hDw (u : Ulam) : (D u w).1 = cellAt α 1 (ξ w) (ζ w) u :=
    congrArg Subtype.val (hRecover_eq ⟨_, hw u⟩)
  by_contra! hnone
  have hbirth (u : Ulam) (_ : u ∈ retainedBirthHistory α 1 b (ξ w) (ζ w) t) :
      birthTime α 1 (ξ w) (ζ w) u ≠ (t : ℝ≥0∞) :=
    Ne.symm (hnone (u, .inr false))
  have hfreeze (u : Ulam) : (t : ℝ≥0∞) ≠ cellFreezeDate α 1 b (ξ w) (ζ w) u := by
    intro he
    apply hnone (u, .inr true)
    change (t : ℝ≥0∞) = birthTime α 1 (ξ w) (ζ w) u +
      rationalFreezeDate b (cell α 1 (ξ w) (ζ w) u)
    rwa [rationalFreezeDate_eq_watchFreezeTime (hreg u).1 (hreg u).2]
  have hcell (u : Ulam) : ContinuousAt (cellAt α 1 (ξ w) (ζ w) u) t := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨?_, (hw u).isRightContinuous t⟩
    change Tendsto (cellAt α 1 (ξ w) (ζ w) u) (𝓝[<] t) (𝓝 (cellAt α 1 (ξ w) (ζ w) u t))
    have he : Function.leftLim (cellAt α 1 (ξ w) (ζ w) u) t = cellAt α 1 (ξ w) (ζ w) u t := by
      by_contra hn
      have hd : (D u w).1 t ≠ Function.leftLim (D u w).1 t := by
        rw [hDw u]
        exact fun h => hn h.symm
      obtain ⟨k, hk⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 (D u w) t ht hd
      apply hnone (u, .inl k)
      change (t : ℝ≥0∞) = ↑((BGW.Skorokhod.localJumpTimeCover k (D u w)).untopD 0)
      rw [hk, WithTop.untopD_coe]
    rw [← he]
    exact (hw u).tendsto_nhdsLT_leftLim t
  apply hjump
  have he := leftLim_cellBinaryReadout_eq_of_no_candidate
    (hξ w) ht (hfin t) hbirth hcell hfreeze a
  have H := isCadlag_cellBinaryReadout (hξ w) hw hfin a
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_, H.isRightContinuous t⟩
  change Tendsto _ (𝓝[<] t) (𝓝 (cellBinaryReadout α 1 b (ξ w) (ζ w) t a))
  rw [← he]
  exact H.tendsto_nhdsLT_leftLim t

/-- A jointly measurable countable cover of all candidate ages for
one random unit-mass tree. Each age is antitone in the cutoff and
the cover is valid at every cutoff regular for the sampled cell
paths. -/
theorem exists_measurable_unit_restartDateFamily
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {c : Characteristics}
    {ξ : W → Ulam → Path} {ζ : W → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ)
    (hcad : ∀ᵐ w ∂μ, ∀ u, IsCadlag (cellAt α 1 (ξ w) (ζ w) u)) :
    ∃ C : RestartDateIndex → W × ℝ → ℝ≥0∞,
      (∀ i, Measurable (C i)) ∧ (∀ i w, Antitone (fun b => C i (w, b))) ∧
      (∀ w₁ w₂ : W,
        (∀ u, birthTime α 1 (ξ w₁) (ζ w₁) u = birthTime α 1 (ξ w₂) (ζ w₂) u) →
        (∀ u, cellAt α 1 (ξ w₁) (ζ w₁) u = cellAt α 1 (ξ w₂) (ζ w₂) u) →
        (∀ u, birthTime α 1 (ξ w₁) (ζ w₁) u ≠ ⊤ → cell α 1 (ξ w₁) (ζ w₁) u = cell α 1 (ξ w₂) (ζ w₂) u) →
        ∀ i b, C i (w₁, b) = C i (w₂, b)) ∧
      ∀ᵐ w ∂μ, ∀ b : ℝ, (∀ u, IsCadlag (cell α 1 (ξ w) (ζ w) u) ∧
        b ∉ rationalPrefixInfima (cell α 1 (ξ w) (ζ w) u)) →
      (∀ T : ℝ≥0, (retainedBirths α 1 b (ξ w) (ζ w) T).Finite) →
      ∀ (t : ℝ≥0), 0 < t → ∀ a : List Bool, ¬ ContinuousAt (fun s => cellBinaryReadout α 1 b (ξ w) (ζ w) s a) t →
        ∃ i, (t : ℝ≥0∞) = C i (w, b) := by
  obtain ⟨C, hC, hmono, hcongr, hCover⟩ := exists_measurable_unit_restartDateFamily_of_eval α
    (fun w u => (hξ.isDriver u).cadlag w)
    (measurable_cell_birthTime hξ α 1)
    (fun u t => (measurable_cell_age_eval hξ α 1 u).comp (measurable_id.prodMk measurable_const))
    (N6.measurable_cellAt hξ α 1)
  exact ⟨C, hC, hmono, hcongr, hcad.mono hCover⟩

/-- The unit-mass dates at the inherited cutoff cover the
discontinuities of the readout restarted at mass `m`. -/
theorem exists_restartCandidateDate_of_discontinuous
    {α : ℝ} (b m : ℝ≥0) (hm : 0 < m) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    {I : Type*} (C : I → ℝ → ℝ≥0∞)
    (hC : ∀ (s : ℝ≥0), 0 < s → ∀ v : List Bool,
      ¬ ContinuousAt (fun t => cellBinaryReadout α 1 ((b : ℝ) / m) y ζ t v) s →
        ∃ i, (s : ℝ≥0∞) = C i ((b : ℝ) / m))
    (hf : ∀ T : ℝ≥0, (retainedBirths α 1 ((b : ℝ) / m) y ζ T).Finite)
    {t : ℝ≥0} (ht : 0 < t) (v : List Bool)
    (hd : ¬ ContinuousAt (fun s => cellBinaryReadout α (m : ℝ) b y ζ s v) t) :
    ∃ i, restartCandidateDate (-α) b (C i) m = (t : ℝ≥0∞) := by
  let c : ℝ≥0 := m ^ α
  have hc : 0 < c := NNReal.rpow_pos hm
  have he (s : ℝ≥0) : cellBinaryReadout α (m : ℝ) b y ζ s v =
      (m : ℝ) * cellBinaryReadout α 1 ((b : ℝ) / m) y ζ (c * s) v := by
    have H := cellBinaryReadout_scale α 1 (b : ℝ) (show 0 < (m : ℝ) from hm) y ζ s (hf _) v
    simpa only [mul_one, c, ← NNReal.coe_rpow, Real.toNNReal_coe] using H
  have hdis : ¬ ContinuousAt (fun s => cellBinaryReadout α 1 ((b : ℝ) / m) y ζ s v) (c * t) := by
    intro h
    apply hd
    simp_rw [he]
    exact continuousAt_const.mul (h.comp (continuousAt_const.mul continuousAt_id))
  obtain ⟨i, hi⟩ := hC (c * t) (mul_pos hc ht) v hdis
  refine ⟨i, ?_⟩
  have H : (m ^ α)⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  rw [restartCandidateDate, ← hi, NNReal.rpow_neg, ← ENNReal.coe_mul, ← mul_assoc, H, one_mul]

end GrowthFragmentationMartingales.T68R
