/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.SpineTail
public import GrowthFragmentationMartingales.Proofs.C35.Lifetime

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

private theorem lintegral_min_mul_le {D : Measure ℝ≥0∞} [IsProbabilityMeasure D]
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) {K ε : ℝ≥0∞} (hK : D {x | K < f x} ≤ ε)
    (u R : ℝ≥0∞) : (∫⁻ x, min (u * f x) R ∂D) ≤ u * K + R * ε := by
  let S := {x | K < f x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  calc
    _ ≤ ∫⁻ x, u * K + S.indicator (fun _ => R) x ∂D := by
      apply lintegral_mono
      intro x
      change min (u * f x) R ≤ u * K + S.indicator (fun _ => R) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact (min_le_right _ _).trans le_add_self
      · rw [indicator_of_notMem hx, add_zero]
        exact (min_le_left _ _).trans (mul_le_mul_right (le_of_not_gt (show ¬ K < f x from hx)) u)
    _ = u * K + R * D S := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add_right (mul_le_mul_right hK R) _

set_option maxHeartbeats 800000 in
/-- A finite perpetuity has a finite moment whenever the cut clock has that moment
and the multiplier strictly contracts it. -/
theorem lintegral_rpow_lt_top_of_perpetuity (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsProbabilityMeasure M] [IsProbabilityMeasure D] {p : ℝ} (hp : 0 < p)
    (hlaw : ∀ G : ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ y, G y ∂D) = ∫⁻ z, ∫⁻ y, G (z.2 + expWeight z.1 * y) ∂D ∂M)
    (hfin : ∀ᵐ y ∂D, y < ⊤)
    (hA : (∫⁻ z, expWeight z.1 ^ p ∂M) < 1)
    (hB : (∫⁻ z, z.2 ^ p ∂M) < ⊤) : (∫⁻ y, y ^ p ∂D) < ⊤ := by
  let A := ∫⁻ z, expWeight z.1 ^ p ∂M
  have hA0 : A < 1 := hA
  have hc : Continuous (fun q : ℝ => ENNReal.ofReal (q ^ p) * A) :=
    (ENNReal.continuous_mul_const (a := A) (hA0.trans ENNReal.one_lt_top).ne).comp
      (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hp.le))
  have hlt : ∀ᶠ q : ℝ in 𝓝[>] 1, ENNReal.ofReal (q ^ p) * A < 1 := by
    have hc1 : ENNReal.ofReal ((1 : ℝ) ^ p) * A < 1 := by simpa using hA0
    apply ((hc.continuousAt (x := 1)).eventually_lt continuousAt_const hc1).filter_mono
    exact nhdsWithin_le_nhds
  have hright : ∀ᶠ q in 𝓝[>] (1 : ℝ), 1 < q := self_mem_nhdsWithin
  obtain ⟨q, hq, hqA⟩ := (hright.and hlt).exists
  have hq1 : 1 < q := hq
  let k := ENNReal.ofReal (q ^ p)
  let c := ENNReal.ofReal ((1 + (q - 1)⁻¹) ^ p)
  let m := k * A
  let B := c * ∫⁻ z, z.2 ^ p ∂M
  have hm : m < 1 := hqA
  have hBfin : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne
  have hsplit (a b : ℝ≥0∞) : (a + b) ^ p ≤ c * a ^ p + k * b ^ p := by
    let e := ENNReal.ofReal (q - 1)
    have he0 : 0 < e := ENNReal.ofReal_pos.mpr (sub_pos.mpr hq1)
    have hefin : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc' : c = (1 + e⁻¹) ^ p := by
      dsimp [c, e]
      rw [← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr hq1.le)),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    have hk' : k = (1 + e) ^ p := by
      dsimp [k, e]
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hq1.le),
        show 1 + (q - 1) = q by ring, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    by_cases hab : a ≤ e * b
    · calc
        _ ≤ ((1 + e) * b) ^ p := by
          apply ENNReal.rpow_le_rpow _ hp.le
          rw [add_mul, one_mul, add_comm b]
          exact add_le_add_left hab _
        _ ≤ _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← hk']; exact le_add_self
    · have hba : b ≤ e⁻¹ * a := by
        calc
          b = e⁻¹ * (e * b) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel he0.ne' hefin, one_mul]
          _ ≤ _ := mul_le_mul_right (le_of_not_ge hab) _
      calc
        _ ≤ ((1 + e⁻¹) * a) ^ p := by
          apply ENNReal.rpow_le_rpow _ hp.le
          rw [add_mul, one_mul]
          exact add_le_add_right hba _
        _ ≤ _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← hc']; exact le_self_add
  let E (R u : ℝ≥0∞) := ∫⁻ y, min (u * y ^ p) R ∂D
  have hep (R u : ℝ≥0∞) : E R u ≤ u * B + ∫⁻ z, E R (u * (k * expWeight z.1 ^ p)) ∂M := by
    have hpow : Measurable (fun y : ℝ≥0∞ => y ^ p) := measurable_id.pow_const p
    have hz : Measurable (fun z : ℝ × ℝ≥0∞ => u * (c * z.2 ^ p)) :=
      measurable_const.mul (measurable_const.mul (measurable_snd.pow_const p))
    change (∫⁻ y, min (u * y ^ p) R ∂D) ≤ _
    rw [hlaw (fun y => min (u * y ^ p) R) ((measurable_const.mul hpow).min measurable_const)]
    unfold B
    rw [← lintegral_const_mul _
      (measurable_snd.pow_const p),
      ← lintegral_const_mul u (f := fun z : ℝ × ℝ≥0∞ => c * z.2 ^ p)
        (measurable_const.mul (measurable_snd.pow_const p)),
      ← lintegral_add_left hz]
    apply lintegral_mono
    intro z
    dsimp only [E]
    have hcD : (∫⁻ _ : ℝ≥0∞, u * (c * z.2 ^ p) ∂D) = u * (c * z.2 ^ p) := by simp
    rw [← hcD, ← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro y
    have hle := mul_le_mul_right (hsplit z.2 (expWeight z.1 * y)) u
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_add, ← mul_assoc k, ← mul_assoc u] at hle
    apply (min_le_min_right R hle).trans
    change min (u * c * z.2 ^ p + u * (k * expWeight z.1 ^ p * y ^ p)) R ≤
      u * (c * z.2 ^ p) + min (u * (k * expWeight z.1 ^ p) * y ^ p) R
    simp only [mul_assoc]
    by_cases hy : u * (k * (expWeight z.1 ^ p * y ^ p)) ≤ R
    · rw [min_eq_left hy]; exact min_le_left _ _
    · rw [min_eq_right (le_of_not_ge hy)]; exact (min_le_right _ _).trans le_add_self
  let L := ∑' n : ℕ, m ^ n * B
  have hLfin : L ≠ ⊤ := by
    dsimp [L]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_geometric_lt_top.mpr hm).ne hBfin
  have hL : B + m * L = L := by
    dsimp only [L]
    rw [← ENNReal.tsum_mul_left]
    simp_rw [← mul_assoc, ← pow_succ']
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simp
  have hcapped (R : ℝ≥0∞) (hR : R ≠ ⊤) : E R 1 ≤ L := by
    have hbound (K : ℝ≥0) : E R 1 ≤ L + R * D {y | (K : ℝ≥0∞) < y ^ p} := by
      let d := D {y | (K : ℝ≥0∞) < y ^ p}
      have hiter (n : ℕ) (u : ℝ≥0∞) : E R u ≤ u * (L + m ^ n * K) + R * d := by
        induction n generalizing u with
        | zero =>
          refine (lintegral_min_mul_le (K := (K : ℝ≥0∞)) (ε := d)
            (measurable_id.pow_const p) le_rfl u R).trans ?_
          simp only [pow_zero, one_mul]
          exact add_le_add_left (mul_le_mul_right le_add_self _) _
        | succ n ih =>
          have hmon : (∫⁻ z, E R (u * (k * expWeight z.1 ^ p)) ∂M) ≤
              ∫⁻ z, u * (k * expWeight z.1 ^ p) * (L + m ^ n * K) + R * d ∂M :=
            lintegral_mono fun z => ih (u * (k * expWeight z.1 ^ p))
          refine ((hep R u).trans (add_le_add_right hmon (u * B))).trans_eq ?_
          have hw : Measurable (fun z : ℝ × ℝ≥0∞ => expWeight z.1 ^ p) :=
            (Real.measurable_exp.ennreal_ofReal.comp measurable_fst).pow_const p
          calc
            _ = u * B + (u * (k * A) * (L + m ^ n * K) + R * d) := by
              have hkw : Measurable (fun z : ℝ × ℝ≥0∞ => k * expWeight z.1 ^ p) :=
                measurable_const.mul hw
              have huw : Measurable (fun z : ℝ × ℝ≥0∞ => u * (k * expWeight z.1 ^ p)) :=
                measurable_const.mul hkw
              rw [lintegral_add_right (fun z : ℝ × ℝ≥0∞ =>
                u * (k * expWeight z.1 ^ p) * (L + m ^ n * K))
                (g := fun _ => R * d) measurable_const]
              simp only [lintegral_const, measure_univ, mul_one]
              rw [lintegral_mul_const _ huw, lintegral_const_mul _ hkw,
                lintegral_const_mul _ hw]
            _ = _ := by
              change u * B + (u * m * (L + m ^ n * (K : ℝ≥0∞)) + R * d) = _
              calc
                _ = u * ((B + m * L) + m * (m ^ n * (K : ℝ≥0∞))) + R * d := by
                  simp only [mul_add, add_assoc, mul_assoc]
                _ = _ := by rw [hL, pow_succ', mul_assoc m]
      have hseq : Tendsto (fun n : ℕ => m ^ n * (K : ℝ≥0∞)) atTop (𝓝 0) := by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm) (b := (K : ℝ≥0∞))
          (Or.inr ENNReal.coe_ne_top)
      have hseq' : Tendsto (fun n : ℕ => (L + m ^ n * (K : ℝ≥0∞)) + R * d)
          atTop (𝓝 (L + R * d)) := by
        simpa only [add_zero] using ((tendsto_const_nhds (x := L)).add hseq).add_const (R * d)
      apply ge_of_tendsto hseq'
      exact Eventually.of_forall fun n => by simpa only [one_mul] using hiter n 1
    have ht := tendsto_survival_toReal_zero (ν := D) (L := fun y => y ^ p)
      (measurable_id.pow_const p) (hfin.mono fun y hy => ENNReal.rpow_lt_top_of_nonneg hp.le hy.ne)
      (b := 1) zero_lt_one
    simp only [one_mul] at ht
    have htail : Tendsto (fun K : ℝ≥0 => D {y | (K : ℝ≥0∞) < y ^ p}) atTop (𝓝 0) := by
      have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      rw [ENNReal.ofReal_zero] at ht'
      exact ht'.congr (fun K => ENNReal.ofReal_toReal (measure_ne_top _ _))
    have H : Tendsto (fun K : ℝ≥0 => L + R * D {y | (K : ℝ≥0∞) < y ^ p})
        atTop (𝓝 L) := by
      simpa only [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul htail (a := R) (Or.inr hR)).const_add L
    exact ge_of_tendsto H (Eventually.of_forall hbound)
  have he (y : ℝ≥0∞) : (⨆ n : ℕ, min (1 * y ^ p) (n : ℝ≥0∞)) = y ^ p := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq, one_mul]
  calc
    (∫⁻ y, y ^ p ∂D) = ∫⁻ y, ⨆ n : ℕ, min (1 * y ^ p) (n : ℝ≥0∞) ∂D :=
      lintegral_congr fun y => (he y).symm
    _ < ⊤ := by
      rw [lintegral_iSup (μ := D) (f := fun (n : ℕ) (y : ℝ≥0∞) => min (1 * y ^ p) (n : ℝ≥0∞))
        (fun _ => (measurable_const.mul (measurable_id.pow_const p)).min measurable_const)
        (fun _ _ hnm _ => min_le_min_left _ (Nat.cast_le.mpr hnm))]
      exact (iSup_le fun n : ℕ => hcapped n (ENNReal.natCast_ne_top n)).trans_lt hLfin.lt_top

open N5 N13

/-- Subcritical lifetime moments follow from the single critical cut-clock moment. -/
theorem lintegral_spineLifetimeLaw_rpow_lt_top {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hnon : ¬ IsLatticeProcess (fun f : ZeroDriver => f.1.1) Q)
    {α β a : ℝ} (hα : α ≠ 0) (ha : a < 0)
    (hprob : IsProbabilityMeasure (tiltedLogMultiplier (spineCutLaw Q α a) β))
    (hfin : ∀ᵐ f ∂Q, lampertiTotal α f.1.1 ⊤ < ⊤)
    (hclock : (∫⁻ z, z.2 ^ β ∂spineCutLaw Q α a) < ⊤)
    {p : ℝ} (hp : 0 < p) (hpβ : p < β) :
    (∫⁻ y, y ^ p ∂spineLifetimeLaw Q α) < ⊤ := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  let _ := hprob
  let M := spineCutLaw Q α a
  let D := spineLifetimeLaw Q α
  let l (f : ZeroDriver) := lampertiTotal α f.1.1 ⊤
  have hl : Measurable l :=
    (measurable_dloc_lampertiTotal α).comp (measurable_const.prodMk measurable_subtype_coe)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).2 h.isProbabilityMeasure
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (measurable_spineCutData h α).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (M.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hnon0 : 0 < (M.map Prod.fst) {z | z ≠ 0} := by
    rw [show M.map Prod.fst = sampledIncrementLaw Q (-α) a from map_spineCutLaw_fst h α ha]
    refine (sampledIncrementLaw_nonArithmetic h hnon (neg_ne_zero.mpr hα) ha 1 zero_lt_one).trans_le
      (measure_mono ?_)
    exact fun z hz he => hz ⟨0, by simp [he]⟩
  have hcrit : (∫⁻ z, expWeight (β * z) ∂M.map Prod.fst) = 1 := by
    have H := withDensity_apply (μ := M.map Prod.fst) (fun z => expWeight (β * z))
      MeasurableSet.univ
    rw [Measure.restrict_univ] at H
    exact H.symm.trans hprob.measure_univ
  have hm := lintegral_expWeight_lt_one_between hp hpβ hcrit hnon0
  have hW : Measurable (fun z => expWeight (p * z)) := by unfold expWeight; fun_prop
  rw [lintegral_map hW measurable_fst] at hm
  have he (z : ℝ) : expWeight z ^ p = expWeight (p * z) := by
    unfold expWeight
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm z]
  simp_rw [← he] at hm
  have hc : (∫⁻ z, z.2 ^ p ∂M) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_)
      (show (∫⁻ z, 1 + z.2 ^ β ∂M) < ⊤ by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hclock⟩)
    by_cases hz : z.2 ≤ 1
    · exact (ENNReal.rpow_le_rpow hz hp.le).trans (by simp)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hz) hpβ.le).trans le_add_self
  exact lintegral_rpow_lt_top_of_perpetuity M D hp
    (fun G hG => lintegral_spineLifetimeLaw_perpetuity h α ha hG)
    ((ae_map_iff hl.aemeasurable measurableSet_Iio).mpr hfin) hm hc

end GrowthFragmentationMartingales.N22
