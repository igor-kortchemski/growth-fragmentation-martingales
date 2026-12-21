/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.UnitLifetimeMoments
public import GrowthFragmentationMartingales.Proofs.Lemma3_2

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private noncomputable def occupied (P : Measure (ℝ × ℕ)) : ℝ≥0∞ :=
  if 0 < P univ then 1 else 0

private theorem measurable_occupied : Measurable occupied :=
  measurable_const.ite (measurableSet_lt measurable_const (Measure.measurable_coe MeasurableSet.univ))
    measurable_const

private theorem occupied_enrichedPop (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    occupied (enrichedPop α x y l t) = (open Classical in if ∃ u, 0 < cellAt α x y l u t then 1 else 0) := by
  classical
  unfold occupied enrichedPop
  rw [Measure.sum_apply _ MeasurableSet.univ]
  by_cases h : ∃ u, 0 < cellAt α x y l u t
  · obtain ⟨u, hu⟩ := h
    have hh := ENNReal.le_tsum (f := fun v : Ulam => (if 0 < cellAt α x y l v t then
      Measure.dirac (cellAt α x y l v t, v.length) else 0) univ) u
    rw [ite_eq_left hu, Measure.dirac_apply_of_mem (mem_univ _)] at hh
    simp only [ite_eq_left (zero_lt_one.trans_le hh), ite_eq_left (show ∃ u, 0 < cellAt α x y l u t from ⟨u, hu⟩)]
  · have hh (u : Ulam) : ¬ 0 < cellAt α x y l u t := fun hu => h ⟨u, hu⟩
    simp [hh]

private theorem occupied_sum_le (m : Ulam → Measure (ℝ × ℕ)) :
    occupied (Measure.sum m) ≤ ∑' u, occupied (m u) := by
  classical
  unfold occupied
  rw [Measure.sum_apply _ MeasurableSet.univ]
  split_ifs with h
  · have hh : ∃ u, 0 < m u univ := by
      by_contra! hzero
      exact h.ne' (ENNReal.tsum_eq_zero.mpr fun u => (hzero u).antisymm zero_le)
    obtain ⟨u, hu⟩ := hh
    simpa only [ite_eq_left hu] using ENNReal.le_tsum
      (f := fun u => if 0 < m u univ then (1 : ℝ≥0∞) else 0) u
  · exact zero_le

/-- The probability of survival across a second time interval is bounded
by the expected sum of the individual survival probabilities at the cut. -/
theorem measure_survival_le_lintegral_cell_survival (h : IsCellDriving c ξ ζ μ)
    {α ω : ℝ} (hc : c.IsAdmissible ω) (s d : ℝ≥0) :
    μ {w | ((s + d : ℝ≥0) : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)} ≤
      ∫⁻ w, ∑' u : Ulam, if 0 < cellAt α 1 (ξ w) (ζ w) u s then
        μ {v | (d : ℝ≥0∞) < extinctionTime α (cellAt α 1 (ξ w) (ζ w) u s) (ξ v) (ζ v)}
      else 0 ∂μ := by
  classical
  let _ := (h.isDriver []).isProbabilityMeasure
  let G (p : ℝ≥0 → Measure (ℝ × ℕ)) := occupied (p d)
  have hG : Measurable G := measurable_occupied.comp (measurable_pi_apply d)
  have hB := lemma3_2_proof c ω α 1 hc one_pos Ω μ ξ ζ h s G hG univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hB
  let T (a : ℝ) := {w | (d : ℝ≥0∞) < extinctionTime α a (ξ w) (ζ w)}
  have hT (a : ℝ) : MeasurableSet (T a) :=
    measurableSet_lt measurable_const (measurable_extinctionTime h α a)
  have hInt (a : ℝ) : (∫⁻ v, occupied (enrichedPop α a (ξ v) (ζ v) d) ∂μ) = μ (T a) := by
    rw [← lintegral_indicator_one (hT a)]
    apply lintegral_congr
    intro w
    rw [occupied_enrichedPop]
    rw [indicator_apply]
    have he : w ∈ T a ↔ ∃ u, 0 < cellAt α a (ξ w) (ζ w) u d :=
      lt_extinctionTime_iff (fun u => (h.isDriver u).cadlag w) d
    by_cases hw : w ∈ T a
    · simp [hw, he.mp hw]
    · have hnot : ¬∃ u, 0 < cellAt α a (ξ w) (ζ w) u d := fun H => hw (he.mpr H)
      simp only [hw, hnot, ite_false]
  have hleft : μ {w | ((s + d : ℝ≥0) : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)} =
      ∫⁻ w, G (fun t => enrichedPop α 1 (ξ w) (ζ w) (s + t)) ∂μ := by
    let V := {w | ((s + d : ℝ≥0) : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)}
    have hV : MeasurableSet V := measurableSet_lt measurable_const (measurable_extinctionTime h α 1)
    rw [← lintegral_indicator_one hV]
    apply lintegral_congr
    intro w
    rw [indicator_apply]
    change _ = occupied (enrichedPop α 1 (ξ w) (ζ w) (s + d))
    rw [occupied_enrichedPop]
    have he : w ∈ V ↔ ∃ u, 0 < cellAt α 1 (ξ w) (ζ w) u (s + d) :=
      lt_extinctionTime_iff (fun u => (h.isDriver u).cadlag w) (s + d)
    by_cases hw : w ∈ V
    · simp [hw, he.mp hw]
    · have hnot : ¬∃ u, 0 < cellAt α 1 (ξ w) (ζ w) u (s + d) := fun H => hw (he.mpr H)
      simp only [hw, hnot, ite_false]
  rw [hleft, hB]
  apply lintegral_mono
  intro w
  let x (u : Ulam) := cellAt α 1 (ξ w) (ζ w) u s
  let B (W : Ulam → Ω) (u : Ulam) :=
    if 0 < x u then (enrichedPop α (x u) (ξ (W u)) (ζ (W u)) d).map
      (shiftGen u.length) else 0
  let N := Measure.infinitePi (fun _ : Ulam => μ)
  have hS (W : Ulam → Ω) (u : Ulam) : occupied (B W u) =
      if 0 < x u then occupied (enrichedPop α (x u) (ξ (W u)) (ζ (W u)) d) else 0 := by
    by_cases hx : 0 < x u
    · simp [B, hx, occupied, Measure.map_apply (measurable_shiftGen _)]
    · simp [B, hx, occupied]
  have hm (u : Ulam) : Measurable (fun W => occupied (B W u)) := by
    simp_rw [hS]
    by_cases hx : 0 < x u
    · simp only [hx, ite_true]
      exact measurable_occupied.comp (((measurable_enrichedPop h α (x u)).eval (a := d)).comp (measurable_pi_apply u))
    · simp only [hx, ite_false]
      exact measurable_const
  change (∫⁻ W, occupied (Measure.sum (B W)) ∂N) ≤ _
  refine (lintegral_mono fun W => occupied_sum_le (B W)).trans ?_
  rw [lintegral_tsum (fun u => (hm u).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro u
  rw [show cellAt α 1 (ξ w) (ζ w) u s = x u from rfl]
  by_cases hx : 0 < x u
  · simp only [hS, hx, ite_true]
    have hm' : Measurable (fun v => occupied (enrichedPop α (x u) (ξ v) (ζ v) d)) :=
      measurable_occupied.comp ((measurable_enrichedPop h α (x u)).eval (a := d))
    calc
      _ = ∫⁻ v, occupied (enrichedPop α (x u) (ξ v) (ζ v) d) ∂N.map (fun W => W u) :=
        (lintegral_map hm' (measurable_pi_apply u)).symm
      _ = μ {v | (d : ℝ≥0∞) < extinctionTime α (x u) (ξ v) (ζ v)} := by
        rw [show N.map (fun W => W u) = μ from Measure.infinitePi_map_eval _ u, hInt]
    exact le_rfl
  · simp [hS, hx]

/-- A finite unit-mass extinction moment gives the corresponding
conditional survival bound after branching at a fixed time. -/
theorem measure_survival_le_moment_popSum (h : IsCellDriving c ξ ζ μ)
    {α ω p : ℝ} (hc : c.IsAdmissible ω) (hp : 0 < p) (s : ℝ≥0) {d : ℝ≥0} (hd : 0 < d) :
    μ {w | ((s + d : ℝ≥0) : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)} ≤
      ((∫⁻ w, extinctionTime α 1 (ξ w) (ζ w) ^ p ∂μ) / (d : ℝ≥0∞) ^ p) *
        ∫⁻ w, popSum α 1 (ξ w) (ζ w) (-(α * p)) s ∂μ := by
  let M := ∫⁻ w, extinctionTime α 1 (ξ w) (ζ w) ^ p ∂μ
  let C := M / (d : ℝ≥0∞) ^ p
  have hn := measure_survival_le_lintegral_cell_survival (α := α) h hc s d
  refine hn.trans ?_
  have hsurv (a : ℝ) (ha : 0 < a) :
      μ {w | (d : ℝ≥0∞) < extinctionTime α a (ξ w) (ζ w)} ≤
        C * ENNReal.ofReal (a ^ (-(α * p))) := by
    let b := ENNReal.ofReal (a ^ α)
    have hb : 0 < b := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)
    have hbfin : b ≠ ⊤ := ENNReal.ofReal_ne_top
    have hscale (w : Ω) : b * extinctionTime α a (ξ w) (ζ w) = extinctionTime α 1 (ξ w) (ζ w) := by
      change (↑(a ^ α).toNNReal : ℝ≥0∞) * _ = _
      simpa only [mul_one] using extinctionTime_scale α ha 1 (ξ w) (ζ w)
    have he : {w | (d : ℝ≥0∞) < extinctionTime α a (ξ w) (ζ w)} =
        {w | b * (d : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)} := by
      ext w
      simp only [mem_ofPred_eq, ← hscale w]
      exact (ENNReal.mul_lt_mul_iff_right hb.ne' hbfin).symm
    let k := (b * (d : ℝ≥0∞)) ^ p
    have hk : 0 < k := ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos hb.ne' (ENNReal.coe_pos.mpr hd).ne') hp.le
    have hkfin : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le
      (ENNReal.mul_ne_top hbfin ENNReal.coe_ne_top)
    have hcheb := mul_meas_ge_le_lintegral (μ := μ) ((measurable_extinctionTime h α 1).pow_const p) k
    have hsub : {w | b * (d : ℝ≥0∞) < extinctionTime α 1 (ξ w) (ζ w)} ⊆
        {w | k ≤ extinctionTime α 1 (ξ w) (ζ w) ^ p} :=
      fun w hw => ENNReal.rpow_le_rpow hw.le hp.le
    rw [he]
    calc
      _ ≤ M / k := (ENNReal.le_div_iff_mul_le (Or.inl hk.ne') (Or.inl hkfin)).mpr
        (by simpa only [mul_comm] using (mul_le_mul_right (measure_mono hsub) k).trans hcheb)
      _ = _ := by
        unfold C k
        have hbpow : (b ^ p)⁻¹ = ENNReal.ofReal (a ^ (-(α * p))) := by
          rw [← ENNReal.rpow_neg]
          unfold b
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ha _),
            ← Real.rpow_mul ha.le, mul_neg]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, div_eq_mul_inv, ENNReal.mul_inv, hbpow,
          div_eq_mul_inv]
        · ac_rfl
        · exact Or.inl (ENNReal.rpow_pos (p := p) hb hbfin).ne'
        · exact Or.inl (ENNReal.rpow_ne_top_of_nonneg hp.le hbfin)
  have hm := measurable_popSum h α 1 (-(α * p)) s
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro w
  change (∑' u : Ulam, _) ≤ C * ∑' u : Ulam, birthWeight (-(α * p)) (cellAt α 1 (ξ w) (ζ w) u s)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases hu : 0 < cellAt α 1 (ξ w) (ζ w) u s
  · simp only [hu, ite_true]
    simpa only [birthWeight, ite_eq_left hu] using hsurv _ hu
  · simp [hu]

end GrowthFragmentationMartingales.N28
