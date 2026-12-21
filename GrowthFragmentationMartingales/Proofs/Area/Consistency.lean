/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Genealogy
public import GrowthFragmentationMartingales.Proofs.Area.Scaling
public import GrowthFragmentationMartingales.Proofs.P41.DaughterWeights

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N19 N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem birthWeight_mul (q : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    N20.birthWeight q (a * b) = N20.birthWeight q a * N20.birthWeight q b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [N20.birthWeight]
  rcases hb.eq_or_lt with rfl | hb
  · simp [N20.birthWeight]
  simp only [N20.birthWeight, mul_pos ha hb, ha, hb, ite_true, Real.mul_rpow ha.le hb.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]

/-- The sums of birth weights rescale by the initial birth weight. -/
theorem generationBirthMass_eq_mul (α q : ℝ) {x : ℝ} (hx : 0 ≤ x) (D : DrivingArray) (n : ℕ) :
    generationBirthMass α x q D n = N20.birthWeight q x * generationBirthMass α 1 q D n := by
  unfold generationBirthMass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  rw [initialSize_eq_mul hx (fun v => (D v).1.2) u,
    birthWeight_mul q hx (initialSize_nonneg zero_le_one _ _ u)]

/-- The unit-cell genealogical limit expressed as a function of its driver array. -/
@[expose] noncomputable def unitBirthLimit (α q : ℝ) (D : DrivingArray) : ℝ≥0∞ :=
  liminf (generationBirthMass α 1 q D) atTop

theorem measurable_unitBirthLimit (α q : ℝ) : Measurable (unitBirthLimit α q) :=
  Measurable.liminf fun n => measurable_generationBirthMass (x := fun _ => 1)
    measurable_const measurable_id α q n

theorem ae_generationBirthMass_eq_genSum (h : IsCellDriving c ξ ζ μ) (α q : ℝ) :
    ∀ᵐ w ∂μ, ∀ x : ℝ, ∀ n : ℕ, generationBirthMass α x q (drivingArray h w) n =
      genSum α x (ξ w) (ζ w) q n := by
  have hl (u : Ulam) : ∀ᵐ w ∂μ, 0 < ζ w u := by
    have := (h.isDriver u).isProbabilityMeasure
    apply (ae_iff_measure_eq
      (measurableSet_lt measurable_const (h.isDriver u).measurable_lifetime).nullMeasurableSet).mpr
    simpa using (h.isDriver u).lifetime_gt 0
  filter_upwards [ae_all_iff.mpr hl] with w hw
  intro x n
  apply tsum_congr
  intro u
  let z := initialSize α x (ξ w) (ζ w) u
  have he : cell α x (ξ w) (ζ w) u = cellProcess α z (ξ w u) (ζ w u) :=
    by rcases u with ⟨_ | _, _⟩ <;> rfl
  change N20.birthWeight q z = N20.birthWeight q (cell α x (ξ w) (ζ w) u 0)
  rw [he]
  by_cases hz : 0 < z
  · have hh := N5.cellProcess_eventTime (α := α) ((h.isDriver u).cadlag w) hz (s := 0)
      (show (↑(0 : ℝ≥0) : ℝ≥0∞) < ζ w u by simpa only [ENNReal.coe_zero] using hw u)
    simpa [(h.isDriver u).zero w] using (congrArg (N20.birthWeight q) hh).symm
  · simp [cellProcess, N20.birthWeight, hz]

/-- Every initial size in the same realized subtree has a finite genealogical limit obtained by scaling. -/
theorem ae_generationBirthMass_tendsto (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) :
    ∀ᵐ w ∂μ, unitBirthLimit α q (drivingArray h w) ≠ ⊤ ∧ ∀ x : ℝ, 0 ≤ x →
      Tendsto (generationBirthMass α x q (drivingArray h w)) atTop
        (𝓝 (N20.birthWeight q x * unitBirthLimit α q (drivingArray h w))) := by
  filter_upwards [ae_genSum_tendsto h hq hneg zero_lt_one α,
    ae_generationBirthMass_eq_genSum h α q] with w ⟨z, hz, ht⟩ he
  have ht' : Tendsto (generationBirthMass α 1 q (drivingArray h w)) atTop (𝓝 z) :=
    ht.congr (fun n => (he 1 n).symm)
  rw [unitBirthLimit, ht'.liminf_eq]
  refine ⟨hz, fun x hx => ?_⟩
  have hf : N20.birthWeight q x ≠ ⊤ := by by_cases h : 0 < x <;> simp [N20.birthWeight, h]
  exact (ENNReal.Tendsto.const_mul ht' (Or.inr hf)).congr (fun n =>
    (generationBirthMass_eq_mul α q hx _ n).symm)

/-- On the event of convergence, the sum of the limiting daughter masses cannot exceed the
limiting mass of the Eve cell. -/
private theorem tsum_daughterLimit_le {D : DrivingArray} (α q : ℝ)
    (hroot : Tendsto (generationBirthMass α 1 q D) atTop (𝓝 (unitBirthLimit α q D)))
    (hd : ∀ j : ℕ, Tendsto (generationBirthMass α (negJumpSize (motherPath α 1 (D [])) j) q
      (fun u => D (u ++ [j]))) atTop (𝓝 (N20.birthWeight q (negJumpSize (motherPath α 1 (D [])) j) *
        unitBirthLimit α q (fun u => D (u ++ [j]))))) :
    (∑' j : ℕ, N20.birthWeight q (negJumpSize (motherPath α 1 (D [])) j) *
      unitBirthLimit α q (fun u => D (u ++ [j]))) ≤ unitBirthLimit α q D := by
  let F (n j : ℕ) := generationBirthMass α (negJumpSize (motherPath α 1 (D [])) j) q
    (fun u => D (u ++ [j])) n
  have hF (n : ℕ) : Measurable (F n) := measurable_of_countable _
  have hs : Tendsto (fun n => ∫⁻ j, F n j ∂(Measure.count : Measure ℕ)) atTop (𝓝 (unitBirthLimit α q D)) := by
    simp_rw [lintegral_count]
    exact (hroot.comp (tendsto_add_atTop_nat 1)).congr (generationBirthMass_succ α 1 q D)
  have hh (j : ℕ) : liminf (fun n => F n j) atTop = _ := (hd j).liminf_eq
  calc
    _ = ∫⁻ j, liminf (fun n => F n j) atTop ∂(Measure.count : Measure ℕ) := by
      rw [lintegral_count]
      exact tsum_congr fun j => (hh j).symm
    _ ≤ liminf (fun n => ∫⁻ j, F n j ∂(Measure.count : Measure ℕ)) atTop :=
      lintegral_liminf_le' (fun n => (hF n).aemeasurable)
    _ = _ := hs.liminf_eq

/-- Independence and stationarity of the daughter driver arrays preserve the expectation in the
countable decomposition, so Fatou's inequality is an equality almost surely. -/
theorem ae_unitBirthLimit_eq_tsum (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) :
    ∀ᵐ w ∂μ, unitBirthLimit α q (drivingArray h w) =
      ∑' j : ℕ, N20.birthWeight q (negJumpSize (motherPath α 1 (drivingArray h w [])) j) *
        unitBirthLimit α q (fun u => drivingArray h w (u ++ [j])) := by
  have := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let R := μ.map (fun w => D w [])
  let ν := μ.map D
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  let W := unitBirthLimit α q
  let a (j : ℕ) (d : KilledDriver) := N20.birthWeight q (negJumpSize (motherPath α 1 d) j)
  let v (w : Ω) := ∑' j, a j (D w []) * W (fun u => D w (u ++ [j]))
  have hD := measurable_drivingArray h
  have hW := measurable_unitBirthLimit α q
  have ha (j : ℕ) : Measurable (a j) := (measurable_daughterBirthWeight α q).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff (hD.eval (a := [])).aemeasurable).mpr inferInstance
  have hfinite : (∫⁻ w, W (D w) ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal ((1 : ℝ) ^ q)) ENNReal.ofReal_ne_top
    have he : (fun w => W (D w)) =ᵐ[μ] fun w => genLimit α 1 (ξ w) (ζ w) q := by
      filter_upwards [ae_generationBirthMass_eq_genSum h α q] with w hw
      unfold W unitBirthLimit genLimit genMartingale
      rw [← liminf_nat_add (generationBirthMass α 1 q (drivingArray h w)) 1]
      exact congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop) (funext fun n => hw 1 (n + 1))
    rw [lintegral_congr_ae he]
    exact lintegral_genLimit_le h hq hneg zero_lt_one α
  have hd (j : ℕ) : ∀ᵐ w ∂μ, Tendsto (generationBirthMass α (negJumpSize (motherPath α 1 (D w [])) j) q
      (fun u => D w (u ++ [j]))) atTop (𝓝 (a j (D w []) * W (fun u => D w (u ++ [j])))) := by
    filter_upwards [ae_generationBirthMass_tendsto (isCellDriving_subtree h [j]) hq hneg α] with w hw
    apply hw.2
    rcases negJumpSize_eq_zero_or_pos (motherPath α 1 (D w [])) j with hz | hp
    · simp [hz]
    · exact hp.le
  have hle : v ≤ᵐ[μ] fun w => W (D w) := by
    filter_upwards [ae_generationBirthMass_tendsto h hq hneg α, ae_all_iff.mpr hd] with w h₁ h₂
    refine tsum_daughterLimit_le α q ?_ h₂
    simpa only [N20.birthWeight, zero_lt_one, ite_true, Real.one_rpow, ENNReal.ofReal_one, one_mul] using h₁.2 1 zero_le_one
  have hvmean : (∫⁻ w, v w ∂μ) = ∫⁻ w, W (D w) ∂μ := by
    let f (z : KilledDriver × (ℕ → DrivingArray)) := ∑' j, a j z.1 * W (z.2 j)
    have hf : Measurable f := Measurable.tsum fun j =>
      ((ha j).comp measurable_fst).mul (hW.comp ((measurable_pi_apply j).comp measurable_snd))
    have hg : Measurable (fun w => (D w [], fun j u => D w (u ++ [j]))) :=
      hD.eval.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
    calc
      _ = ∫⁻ z, f z ∂R.prod N := by
        rw [← map_root_daughterArrays h]
        exact (lintegral_map hf hg).symm
      _ = (∫⁻ d, ∑' j, a j d ∂R) * ∫⁻ E, W E ∂ν := by
        rw [lintegral_prod _ hf.aemeasurable, ← lintegral_mul_const _ (Measurable.tsum ha)]
        refine lintegral_congr fun d => ?_
        change (∫⁻ z, ∑' j, a j d * W (z j) ∂N) = _
        have he (j : ℕ) : (∫⁻ z, a j d * W (z j) ∂N) = a j d * ∫⁻ E, W E ∂ν := by
          have hmap : (∫⁻ z, W (z j) ∂N) = ∫⁻ E, W E ∂ν := by
            calc
              _ = ∫⁻ E, W E ∂N.map (fun z => z j) := (lintegral_map hW (measurable_pi_apply j)).symm
              _ = _ := by rw [Measure.infinitePi_map_eval]
          exact (lintegral_const_mul _ (hW.comp (measurable_pi_apply j))).trans (congrArg (a j d * ·) hmap)
        calc
          _ = ∑' j, ∫⁻ z, a j d * W (z j) ∂N :=
            lintegral_tsum (f := fun j (z : ℕ → DrivingArray) => a j d * W (z j)) (fun j =>
              (measurable_const.mul (hW.comp (measurable_pi_apply j))).aemeasurable)
          _ = ∑' j, a j d * ∫⁻ E, W E ∂ν := tsum_congr he
          _ = _ := ENNReal.tsum_mul_right
      _ = _ := by
        have hRmean : (∫⁻ d, ∑' j, a j d ∂R) = 1 := by
          rw [lintegral_map (Measurable.tsum ha) (hD.eval (a := []))]
          exact (lintegral_tsum_daughterBirthWeight (h.isDriver []) (α := α) hq hneg zero_lt_one).trans
            (by simp)
        rw [hRmean, one_mul, lintegral_map hW hD]
  exact (ae_eq_of_ae_le_of_lintegral_le hle (hvmean.symm ▸ hfinite) (hW.comp hD).aemeasurable hvmean.ge).symm

end GrowthFragmentationMartingales.N26
