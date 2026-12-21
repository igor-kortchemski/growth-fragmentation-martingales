/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceCycleJumps
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.ExistsEntranceLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N17 N5

private theorem backward_mass_power_le {Ω : Type*} (y : Ω → Path) (p : ℕ → Ω × ℝ)
    (u : ℝ) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (ha : (p n).2 ≤ cycleHeight y (p n)) :
    ENNReal.ofReal (backwardInitialMass y p u n ^ q) *
      ENNReal.ofReal (Real.exp (q * (p n).2)) ≤
      ENNReal.ofReal (Real.exp (-(q * u))) *
        ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(q * cycleHeight y (p i)))) := by
  calc
    _ ≤ ENNReal.ofReal (backwardInitialMass y p u n ^ q) *
        ENNReal.ofReal (Real.exp (q * cycleHeight y (p n))) := by gcongr
    _ = _ := by
      rw [backwardInitialMass, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Finset.sum_range_succ]
      have he : (-u - ((∑ i ∈ Finset.range n, cycleHeight y (p i)) + cycleHeight y (p n))) * q +
          q * cycleHeight y (p n) = -(q * u) +
            ∑ i ∈ Finset.range n, -(q * cycleHeight y (p i)) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      rw [he, Real.exp_add, Real.exp_sum, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

private theorem backward_mass_end {Ω : Type*} (y : Ω → Path) (p : ℕ → Ω × ℝ) (u : ℝ)
    (n : ℕ) :
    backwardInitialMass y p u n * Real.exp (cycleHeight y (p n)) =
      (match n with | 0 => Real.exp (-u) | k + 1 => backwardInitialMass y p u k) := by
  rw [backwardInitialMass, ← Real.exp_add, Finset.sum_range_succ]
  rw [show -u - ((∑ i ∈ Finset.range n, cycleHeight y (p i)) + cycleHeight y (p n)) +
    cycleHeight y (p n) = -u - ∑ i ∈ Finset.range n, cycleHeight y (p i) by ring]
  cases n <;> simp [backwardInitialMass]

private theorem ae_equilibrium_jumpPowerSum_lt_top {c c' : Characteristics} {ω β q : ℝ}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hn : ¬ IsLatticeProcess y μ) (hβ : 0 < β) (hq : 0 < q)
    (hmoment : (∫⁻ z, negativeMarkPower q z ∂c'.levy) < ⊤)
    {B : Set (EquilibriumAssemblySample Ω)} (hB : MeasurableSet B)
    {Z : B → Path} (hZcad : ∀ w, IsCadlag (Z w))
    (hZ : ∀ w n t, pastClockCut (physicalCycleDuration (-β)
      (backwardInitialMass y w.1.1 w.1.2.2) (fun i => N4.driverPath hy (w.1.1 i).1)
      (fun i => (w.1.1 i).2)) n < t →
      Z w t = cycleTails (pastClockCut (physicalCycleDuration (-β)
        (backwardInitialMass y w.1.1 w.1.2.2) (fun i => N4.driverPath hy (w.1.1 i).1)
        (fun i => (w.1.1 i).2))) (physicalCycleSegments (-β)
          (backwardInitialMass y w.1.1 w.1.2.2) (fun i => N4.driverPath hy (w.1.1 i).1)
          (fun i => (w.1.1 i).2) (Real.exp (-w.1.2.2)) (N4.driverPath hy w.1.2.1.1)) n t)
    (t : ℝ≥0) :
    ∀ᵐ w ∂(equilibriumAssemblyLaw μ y).comap (Subtype.val : B → _), jumpPowerSum (Z w) q t < ⊤ := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let E := equilibriumCycleLaw μ y
  let A := equilibriumAssemblyLaw μ y
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hn).1
  let W (p : Ω × ℝ) := ENNReal.ofReal (Real.exp (-(q * cycleHeight y p)))
  let K (p : Ω × ℝ) := markSumBefore q (y p.1) (upperPassage p.2 (y p.1))
  have hW : Measurable W :=
    ((measurable_const.mul (measurable_cycleHeight hy)).neg.exp).ennreal_ofReal
  have hK : Measurable K :=
    (measurable_markSumBefore q).comp ((measurable_upperPassage measurable_snd
      (fun s => (hy.measurable s).comp measurable_fst) (fun p => hy.cadlag p.1)).prodMk
        ((N4.measurable_driverPath hy).comp measurable_fst))
  have hpos : ∀ᵐ p ∂ρ, 0 < cycleHeight y p :=
    (ae_map_iff (measurable_cycleHeight hy).aemeasurable measurableSet_Ioi).mp
      (renewalStepLaw_properties hc hs hy hn).2.1
  have hdrift := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
  have hpair := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae hdrift
  have hcoords : ∀ᵐ p ∂P, ∀ n, 0 < cycleHeight y (p n) ∧ Tendsto (y (p n).1) atTop atTop := by
    refine ae_all_iff.mpr fun n => ?_
    have he : MeasurePreserving (fun p : ℕ → Ω × ℝ => p n) P ρ :=
      ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ _⟩
    exact he.quasiMeasurePreserving.ae (hpos.and hpair)
  have hsum := ae_discounted_duration_sum_lt_top ρ hK hW
    (lintegral_markSumBefore_cycle_lt_top hc hs hy hmoment)
    (lintegral_cycleDiscount_lt_one ρ hpos hq)
  have hclock := ae_backwardCycleClock_sum_lt_top hc hs hy hn hβ
  have hback : ∀ᵐ w ∂A, (∀ n, 0 < cycleHeight y (w.1 n) ∧ Tendsto (y (w.1 n).1) atTop atTop) ∧
      (∑' n, (∏ i ∈ Finset.range n, W (w.1 i)) * K (w.1 n)) < ⊤ ∧
      (∑' n, (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(β * cycleHeight y (w.1 i))))) *
        backwardCycleClock β y (w.1 n)) < ⊤ :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := E)).ae (hcoords.and (hsum.and hclock))
  have hE : ∀ᵐ p ∂E, Tendsto (y p.1.1) atTop atTop ∧ ∀ T : ℝ≥0, markSumBefore q (y p.1.1) T < ⊤ := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    exact (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := volume)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae
        (hdrift.and (ae_markSumBefore_lt_top hy hmoment)))
  have hcenter := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := E)).ae hE
  have hback' := (ae_restrict_iff_subtype hB).mp (ae_restrict_of_ae hback)
  have hcenter' := (ae_restrict_iff_subtype hB).mp (ae_restrict_of_ae hcenter)
  filter_upwards [hback', hcenter'] with w hw hw₀
  let x := backwardInitialMass y w.1.1 w.1.2.2
  let f (n : ℕ) := N4.driverPath hy (w.1.1 n).1
  let a (n : ℕ) := (w.1.1 n).2
  let d := physicalCycleDuration (-β) x f a
  let x₀ := Real.exp (-w.1.2.2)
  let f₀ := N4.driverPath hy w.1.2.1.1
  have hx (n : ℕ) : 0 < x n := Real.exp_pos _
  have hx₀ : 0 < x₀ := Real.exp_pos _
  have hfin (n : ℕ) : upperPassage (a n) (f n).1 < ⊤ := upperPassage_lt_top (hw.1 n).2
  have hd (n : ℕ) : 0 < d n := by
    have hT : 0 < (upperPassage (a n) (f n).1).toNNReal := by
      by_contra! hz
      have hh := (hw.1 n).1
      change 0 < y (w.1.1 n).1 (upperPassage (a n) (f n).1).toNNReal at hh
      rw [le_antisymm hz zero_le, hy.zero] at hh
      exact lt_irrefl _ hh
    simpa [d, physicalCycleDuration] using (eventTime_strictMono (α := -β) (f n).2 (hx n) hT)
  have hds : (∑' n, (d n : ℝ≥0∞)) < ⊤ := by
    simp_rw [d, x, f, a, physicalCycleDuration_backward_eq hy, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2.2
  refine (jumpPowerSum_le_physicalCycleSegments hβ.le hx₀ hw₀.1 (hy.zero _) hx
    (fun n => (hw.1 n).2) (fun _ => hy.zero _) hd hds
    (backward_mass_end y w.1.1 w.1.2.2) (hZcad w) (hZ w) q t).trans_lt ?_
  apply ENNReal.add_lt_top.mpr
  refine ⟨jumpPowerSum_cell_lt_top f₀.2 hx₀ hq.le (neg_nonpos.mpr hβ.le) hw₀.1 hw₀.2 t, ?_⟩
  have hpiece (n : ℕ) :
      jumpPowerSum (cellProcess (-β) (x n) (f n).1 ⊤) q (d n) ≤
        ENNReal.ofReal (Real.exp (-(q * w.1.2.2))) *
          ((∏ i ∈ Finset.range n, W (w.1.1 i)) * K (w.1.1 n)) := by
    calc
      _ ≤ ENNReal.ofReal (x n ^ q) * ENNReal.ofReal (Real.exp (q * a n)) * K (w.1.1 n) :=
        jumpPowerSum_cell_to_passage_le (f n).2 (hx n) hq.le (hfin n)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_left (backward_mass_power_le y w.1.1 w.1.2.2 n hq.le
          (level_le_at_upperPassage (f n).2 (hfin n))) _
  refine (ENNReal.tsum_le_tsum hpiece).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2.1

/-- The equilibrium entrance construction has locally summable negative
jump powers at every positive subcritical exponent. -/
theorem entranceRealizationSummable_proof : EntranceRealizationSummable := by
  intro c c' ω α hc hα hlat hs
  obtain ⟨Ω, mΩ, μ, y, ζ, hy⟩ := exists_driver c'
  let _ := mΩ
  have hn := hlat c' hs Ω μ y ζ hy
  let β := -α
  have hβ : 0 < β := neg_pos.mpr hα
  have he : α = -β := (neg_neg α).symm
  obtain ⟨B, hB, hB₁, Z, hmZ, hcad, htail⟩ :=
    exists_equilibrium_concatenation hc hs hy hn hβ
  let ρ := (equilibriumAssemblyLaw μ y).comap (Subtype.val : B → _)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    calc
      ρ univ = (ρ.map (Subtype.val : B → _)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
      _ = 1 := by
        rw [map_comap_subtype_coe hB, Measure.restrict_apply_univ]
        exact hB₁
  refine ⟨B, inferInstance, ρ, Z, ?_, ?_⟩
  · rw [he]
    refine isEntranceLaw_of_one_driver hy (shift_positive_mean hc hs).1 hρ hmZ
      (ae_of_all _ fun w => (hcad w).1) ?_
    intro j s g hg hgB
    exact tendsto_entrance_observations hc hs hy hn hβ hB hB₁ hmZ
      (fun w => (hcad w).1) htail (fun w => (hcad w).2) j s g hg hgB
  · intro t q hq hk
    obtain ⟨c₀, hk₀, _, hl, hs₀, _⟩ := lemma2_1_analytic c ω hc
    have hk' := (shift_positive_mean hc hs).1
    have hψ (r : ℝ) (hr : 0 ≤ r) : c'.Psi r = c₀.Psi r := (hs r hr).trans (hs₀ r hr).symm
    let hy₀ : IsDriver c₀ y ζ μ :=
      { hy with
        laplace := fun s t hst r hr hfin => by
          rw [← hψ r hr, hk₀, ← hk']
          exact hy.laplace s t hst r hr (hψ r hr ▸ hfin)
        lifetime_gt := fun t => by rw [hk₀, ← hk']; exact hy.lifetime_gt t }
    have hm : (∫⁻ z, negativeMarkPower q z ∂c₀.levy) < ⊤ := by
      rw [hl]
      exact lintegral_negativeMarkPower_tilted_lt_top hc.2.1.le hc.2.2.2.1 hq.le hk
    exact (ae_equilibrium_jumpPowerSum_lt_top hc hs₀ hy₀ (hlat c₀ hs₀ Ω μ y ζ hy₀)
      hβ hq hm hB (fun w => (hcad w).1) htail t).mono fun _ hw => hw.ne

end GrowthFragmentationMartingales.N28
