/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.SpineLaw
public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import GrowthFragmentationMartingales.Proofs.C35.Ladder

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N6
open N22 (expWeight weightedLogTail)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The distribution of the intrinsic limit at unit initial size. -/
@[expose] noncomputable def unitLimitLaw (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (α q : ℝ) : Measure ℝ≥0∞ :=
  μ.map (fun w => genLimit α 1 (ξ w) (ζ w) q)

theorem aemeasurable_genLimit (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) :
    AEMeasurable (fun w => genLimit α x (ξ w) (ζ w) q) μ :=
  AEMeasurable.liminf fun n =>
    (measurable_genBirthSum h α x q (n + 1)).aemeasurable.congr
      (ae_genSum_eq_genBirthSum h α x q (n + 1)).symm

/-- The weight of one daughter times the intrinsic limit of its normalized subtree. -/
@[expose] noncomputable def daughterContribution (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (α q : ℝ) (j : ℕ) (w : Ω) : ℝ≥0∞ :=
  birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] *
    genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q

theorem aemeasurable_daughterContribution (h : IsCellDriving c ξ ζ μ) (α q : ℝ) (j : ℕ) :
    AEMeasurable (daughterContribution ξ ζ α q j) μ :=
  (measurable_birthWeight h α 1 q [j]).aemeasurable.mul
    (aemeasurable_genLimit (isCellDriving_subtree h [j]) α 1 q)

private theorem measurable_daughterWeight_root (α q : ℝ) (j : ℕ) :
    Measurable (fun d : KilledDriver => sizeWeight q (negJumpSize (cellProcess α 1 d.1.1 d.2) j)) :=
  (measurable_sizeWeight q).comp
    (measurable_ranked_cellProcess measurable_const measurable_fst measurable_snd α j).2

/-- The entire contribution family can be integrated using independent unit limits
and the original law of the daughter weights. -/
theorem lintegral_daughterFamily_prod (h : IsCellDriving c ξ ζ μ) (α q : ℝ)
    {f : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (fun j => daughterContribution ξ ζ α q j w) ∂μ) =
      ∫⁻ v : Ω × (ℕ → ℝ≥0∞), f (fun j =>
        birthWeight (ξ := ξ) (ζ := ζ) α 1 q v.1 [j] * v.2 j)
        ∂μ.prod (Measure.infinitePi fun _ : ℕ => unitLimitLaw μ ξ ζ α q) := by
  let := (h.isDriver []).isProbabilityMeasure
  let D := unitLimitLaw μ ξ ζ α q
  let : IsProbabilityMeasure D := by unfold D unitLimitLaw; infer_instance
  let prodD := Measure.infinitePi (fun _ : ℕ => D)
  let W (w : Ω) (j : ℕ) :=
    genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
  let R (w : Ω) := (drivingArray h w [], W w)
  let A (j : ℕ) (d : KilledDriver) := sizeWeight q (negJumpSize (cellProcess α 1 d.1.1 d.2) j)
  let F (d : KilledDriver × (ℕ → ℝ≥0∞)) := f (fun j => A j d.1 * d.2 j)
  have hF : Measurable F := hf.comp (measurable_pi_iff.mpr fun j =>
    ((measurable_daughterWeight_root α q j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))
  have hR₀ : Measurable (fun w => drivingArray h w []) :=
    (measurable_pi_apply []).comp (measurable_drivingArray h)
  have hR : AEMeasurable R μ := hR₀.aemeasurable.prodMk
    (AEMeasurable.of_eval (fun j => aemeasurable_genLimit (isCellDriving_subtree h [j]) α 1 q))
  have hF' : Measurable (fun v : Ω × (ℕ → ℝ≥0∞) => F (drivingArray h v.1 [], v.2)) :=
    hF.comp ((hR₀.comp measurable_fst).prodMk measurable_snd)
  change (∫⁻ w, F (R w) ∂μ) = ∫⁻ v : Ω × (ℕ → ℝ≥0∞), F (drivingArray h v.1 [], v.2) ∂μ.prod prodD
  rw [← lintegral_map' hF.aemeasurable hR, show μ.map R =
      (μ.map fun w => drivingArray h w []).prod prodD from map_root_subtreeLimits h α q,
    lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF'.aemeasurable]
  have hi : Measurable (fun d => ∫⁻ z, F (d, z) ∂prodD) := hF.lintegral_prod_right'
  exact lintegral_map hi hR₀

/-- Integration of the daughter contribution separates the weight and the unit-limit law. -/
theorem lintegral_daughterContribution (h : IsCellDriving c ξ ζ μ) (α q : ℝ) (j : ℕ)
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (daughterContribution ξ ζ α q j w) ∂μ) =
      ∫⁻ w, ∫⁻ y, f (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * y)
        ∂unitLimitLaw μ ξ ζ α q ∂μ := by
  let := (h.isDriver []).isProbabilityMeasure
  let W (w : Ω) (j : ℕ) :=
    genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
  let D := unitLimitLaw μ ξ ζ α q
  let prodD := Measure.infinitePi (fun _ : ℕ => D)
  let R (w : Ω) := (drivingArray h w [], W w)
  let A (d : KilledDriver) := sizeWeight q (negJumpSize (cellProcess α 1 d.1.1 d.2) j)
  let F (d : KilledDriver × (ℕ → ℝ≥0∞)) := f (A d.1 * d.2 j)
  have hD : IsProbabilityMeasure D := by unfold D unitLimitLaw; infer_instance
  let : IsProbabilityMeasure D := hD
  have hA : Measurable A := measurable_daughterWeight_root α q j
  have hF : Measurable F :=
    hf.comp ((hA.comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd))
  have hR : AEMeasurable R μ :=
    ((measurable_pi_apply []).comp (measurable_drivingArray h)).aemeasurable.prodMk
      (AEMeasurable.of_eval (fun j => aemeasurable_genLimit (isCellDriving_subtree h [j]) α 1 q))
  change (∫⁻ w, F (R w) ∂μ) = _
  rw [← lintegral_map' hF.aemeasurable hR, show μ.map R =
      (μ.map fun w => drivingArray h w []).prod prodD from map_root_subtreeLimits h α q,
    lintegral_prod _ hF.aemeasurable]
  have hi (d : KilledDriver) : (∫⁻ z, F (d, z) ∂prodD) = ∫⁻ y, f (A d * y) ∂D := by
    change (∫⁻ z : ℕ → ℝ≥0∞, f (A d * z j) ∂prodD) = _
    have hm : Measurable (fun y => f (A d * y)) := hf.comp (measurable_id.const_mul (A d))
    rw [← lintegral_map hm (measurable_pi_apply j),
      show prodD.map (fun z => z j) = D from Measure.infinitePi_map_eval _ j]
  simp_rw [hi]
  have hK : Measurable (fun d : KilledDriver => ∫⁻ y, f (A d * y) ∂D) :=
    ((hf.comp ((hA.comp measurable_fst).mul measurable_snd))).lintegral_prod_right'
  have hR₀ : Measurable (fun w => drivingArray h w []) :=
    (measurable_pi_apply []).comp (measurable_drivingArray h)
  rw [lintegral_map hK hR₀]
  rfl

theorem sum_daughterContribution_tail_eq_convolution (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α t : ℝ) :
    (∫⁻ y, weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q) (t - y)
      ∂spineIncrementLaw μ ξ ζ α q p) =
      expWeight (p / q * t) * ∑' j, μ {w | expWeight t < daughterContribution ξ ζ α q j w} := by
  let r := p / q
  let D := unitLimitLaw μ ξ ζ α q
  let A (j : ℕ) (w : Ω) := birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j]
  have hr : 0 < r := div_pos had.2.1 hm.1
  have hD (c : ℝ≥0∞) : Measurable (fun a : ℝ≥0∞ => D {y | c < a * y}) :=
    Monotone.measurable (fun _ _ hab => measure_mono fun y hy => hy.trans_le (mul_le_mul_left hab y))
  have he (a : ℝ≥0∞) (ha : a ≠ ⊤) :
      a ^ r * weightedLogTail D r (t - Real.log a.toReal) =
        expWeight (r * t) * D {y | expWeight t < a * y} := by
    by_cases hz : a = 0
    · simp [hz, ENNReal.zero_rpow_of_pos hr]
    · have hpos := ENNReal.toReal_pos hz ha
      have ha' : a = expWeight (Real.log a.toReal) := by
        rw [expWeight, Real.exp_log hpos, ENNReal.ofReal_toReal ha]
      have hset : Ioi (expWeight (t - Real.log a.toReal)) = {y | expWeight t < a * y} := by
        ext y
        change expWeight (t - Real.log a.toReal) < y ↔ expWeight t < a * y
        have hprod : a * expWeight (t - Real.log a.toReal) = expWeight t := by
          calc
            _ = expWeight (Real.log a.toReal) * expWeight (t - Real.log a.toReal) :=
              congrArg (· * expWeight (t - Real.log a.toReal)) ha'
            _ = _ := by
              rw [expWeight, expWeight, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← Real.exp_add, add_sub_cancel]
        rw [← hprod]
        exact (ENNReal.mul_lt_mul_iff_right hz ha).symm
      have hprod : a ^ r * expWeight (r * (t - Real.log a.toReal)) = expWeight (r * t) := by
        conv_lhs => congr; rw [← ENNReal.ofReal_toReal ha]
        rw [ENNReal.ofReal_rpow_of_pos hpos,
          Real.rpow_def_of_pos hpos, expWeight, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        congr 2
        ring
      rw [weightedLogTail, ← mul_assoc, hprod, hset]
  have hA (j : ℕ) : Measurable (A j) := measurable_birthWeight h α 1 q [j]
  have hAfin (j : ℕ) (w : Ω) : A j w ≠ ⊤ := by
    unfold A birthWeight sizeWeight
    split_ifs <;> simp
  have hF : Measurable (fun y => weightedLogTail D r (t - y)) :=
    (N22.measurable_weightedLogTail D r).comp (measurable_const.sub measurable_id)
  change (∫⁻ y, weightedLogTail D r (t - y) ∂tiltedLogWeights μ A r) = _
  rw [lintegral_tiltedLogWeights hA r hF]
  simp_rw [he _ (hAfin _ _)]
  rw [lintegral_tsum (f := fun j w => expWeight (r * t) * D {y | expWeight t < A j w * y})
    (fun j => (((hD _).comp (hA j)).const_mul _).aemeasurable)]
  have heach (j : ℕ) :
      (∫⁻ w, expWeight (r * t) * D {y | expWeight t < A j w * y} ∂μ) =
      expWeight (r * t) * ∫⁻ w, D {y | expWeight t < A j w * y} ∂μ :=
    lintegral_const_mul _ ((hD _).comp (hA j))
  simp_rw [heach]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  have hh (w : Ω) : D {y | expWeight t < A j w * y} =
      ∫⁻ y, (Ioi (expWeight t)).indicator (fun _ => (1 : ℝ≥0∞)) (A j w * y) ∂D := by
    have hh' : MeasurableSet {y : ℝ≥0∞ | expWeight t < A j w * y} :=
      measurableSet_lt measurable_const (measurable_id.const_mul _)
    change _ = ∫⁻ y, {y : ℝ≥0∞ | expWeight t < A j w * y}.indicator (fun _ => (1 : ℝ≥0∞)) y ∂D
    rw [lintegral_indicator hh', lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hf : Measurable ((Ioi (expWeight t)).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ioi
  calc
    _ = ∫⁻ w, ∫⁻ y, (Ioi (expWeight t)).indicator (fun _ => (1 : ℝ≥0∞)) (A j w * y) ∂D ∂μ := by
      simp_rw [hh]
    _ = ∫⁻ w, (Ioi (expWeight t)).indicator (fun _ => (1 : ℝ≥0∞))
        (daughterContribution ξ ζ α q j w) ∂μ :=
      (lintegral_daughterContribution h α q j hf).symm
    _ = _ := by
      change ∫⁻ w, {w | expWeight t < daughterContribution ξ ζ α q j w}.indicator
        (fun _ => (1 : ℝ≥0∞)) w ∂μ = _
      have hset : NullMeasurableSet {w | expWeight t < daughterContribution ξ ζ α q j w} μ :=
        (aemeasurable_daughterContribution h α q j).nullMeasurable measurableSet_Ioi
      rw [lintegral_indicator₀ hset, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- The exponentially weighted tail of the largest daughter contribution. -/
@[expose] noncomputable def largestContributionTail (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (α q r t : ℝ) : ℝ≥0∞ :=
  expWeight (r * t) * μ {w | expWeight t < ⨆ j, daughterContribution ξ ζ α q j w}

/-- The sum of the exponentially weighted daughter tails. -/
@[expose] noncomputable def sumContributionTails (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (α q r t : ℝ) : ℝ≥0∞ :=
  expWeight (r * t) * ∑' j, μ {w | expWeight t < daughterContribution ξ ζ α q j w}

theorem measurable_largestContributionTail (α q r : ℝ) :
    Measurable (largestContributionTail μ ξ ζ α q r) := by
  have hm : Antitone
      (fun t : ℝ => μ {w | expWeight t < ⨆ j, daughterContribution ξ ζ α q j w}) :=
    fun a b hab => measure_mono fun w hw =>
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hab)).trans_lt hw
  exact (by unfold expWeight; fun_prop : Measurable (fun t : ℝ => expWeight (r * t))).mul hm.measurable

theorem measurable_sumContributionTails (α q r : ℝ) :
    Measurable (sumContributionTails μ ξ ζ α q r) := by
  have hm (j : ℕ) : Antitone
      (fun t : ℝ => μ {w | expWeight t < daughterContribution ξ ζ α q j w}) :=
    fun a b hab => measure_mono fun w hw =>
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hab)).trans_lt hw
  exact (by unfold expWeight; fun_prop : Measurable (fun t : ℝ => expWeight (r * t))).mul
    (Measurable.tsum (fun j => (hm j).measurable))

theorem largestContributionTail_le_sum (α q r t : ℝ) :
    largestContributionTail μ ξ ζ α q r t ≤ sumContributionTails μ ξ ζ α q r t := by
  have he : {w | expWeight t < ⨆ j, daughterContribution ξ ζ α q j w} =
      ⋃ j, {w | expWeight t < daughterContribution ξ ζ α q j w} := by
    ext w
    simp [lt_iSup_iff]
  unfold largestContributionTail sumContributionTails
  rw [he]
  exact mul_le_mul_right (measure_iUnion_le _) _

theorem largestContributionTail_le_weightedLogTail (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α t : ℝ) :
    largestContributionTail μ ξ ζ α q (p / q) t ≤
      weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q) t := by
  unfold largestContributionTail weightedLogTail unitLimitLaw
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genLimit h α 1 q) measurableSet_Ioi]
  refine mul_le_mul_right (measure_mono_ae ?_) _
  filter_upwards [ae_genLimit_eq_weighted_subtree_limits h hm had α] with w hw hmem
  change expWeight t < genLimit α 1 (ξ w) (ζ w) q
  rw [hw]
  exact hmem.trans_le (iSup_le (fun j => ENNReal.le_tsum (f := fun j => daughterContribution ξ ζ α q j w) j))

/-- The signed tail defect is the excess over the largest contribution minus the excess
of counting all contributions. The additive form keeps the two nonnegative pieces separate. -/
theorem weightedLogTail_two_defect_equation (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α t : ℝ) :
    let F := weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q)
    let L := largestContributionTail μ ξ ζ α q (p / q)
    let S := sumContributionTails μ ξ ζ α q (p / q)
    F t + (S t - L t) =
      (F t - L t) + ∫⁻ y, F (t - y) ∂spineIncrementLaw μ ξ ζ α q p := by
  dsimp only
  rw [sum_daughterContribution_tail_eq_convolution h hm had α t]
  change _ = _ + sumContributionTails μ ξ ζ α q (p / q) t
  conv_lhs => rw [← tsub_add_cancel_of_le (largestContributionTail_le_weightedLogTail h hm had α t),
    add_assoc, add_tsub_cancel_of_le (largestContributionTail_le_sum (μ := μ) (ξ := ξ) (ζ := ζ)
      α q (p / q) t)]

/-- A lower moment controls the weighted tail on the whole log scale. -/
theorem weightedLogTail_le_exp_of_moment (h : IsCellDriving c ξ ζ μ) (α q r : ℝ)
    {s : ℝ} (hs : 0 < s) (t : ℝ) :
    weightedLogTail (unitLimitLaw μ ξ ζ α q) r t ≤
      (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ^ s ∂μ) * expWeight ((r - s) * t) := by
  let W (w : Ω) := genLimit α 1 (ξ w) (ζ w) q
  let E := {w | expWeight t < W w}
  have hw := aemeasurable_genLimit h α 1 q
  have hI : expWeight (s * t) * μ E ≤ ∫⁻ w, W w ^ s ∂μ := by
    have hE : NullMeasurableSet E μ := hw.nullMeasurable measurableSet_Ioi
    rw [← setLIntegral_const, ← lintegral_indicator₀ hE]
    apply lintegral_mono
    intro w
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw, ← show expWeight t ^ s = expWeight (s * t) by
        rw [expWeight, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm t, expWeight]]
      exact ENNReal.rpow_le_rpow (le_of_lt (show expWeight t < W w from hw)) hs.le
    · simp [hw]
  rw [weightedLogTail, unitLimitLaw, Measure.map_apply_of_aemeasurable hw measurableSet_Ioi]
  change expWeight (r * t) * μ E ≤ _
  rw [show expWeight (r * t) = expWeight ((r - s) * t) * expWeight (s * t) by
    rw [expWeight, expWeight, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring, mul_assoc]
  exact (mul_le_mul_right hI _).trans_eq (mul_comm _ _)

/-- Both the original weighted tail and the sum of daughter tails obey the contracting
exponential envelope from any strictly subcritical moment above the mean. -/
theorem weightedLogTail_sumContributionTails_bounds (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ)
    {s : ℝ} (hs : 1 < s) (hs' : s < p / q) :
    let b := p / q - s
    let C := ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ^ s ∂μ
    C ≠ ⊤ ∧ (∫⁻ y, N22.lowerTailWeight b y ∂spineIncrementLaw μ ξ ζ α q p) < 1 ∧
      ∀ t, weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q) t ≤ C * expWeight (b * t) ∧
        sumContributionTails μ ξ ζ α q (p / q) t ≤ C * expWeight (b * t) := by
  let b := p / q - s
  let C := ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ^ s ∂μ
  have hC : C ≠ ⊤ := (lintegral_genLimit_rpow_lt_top h hm had one_pos α (zero_lt_one.trans hs) hs').ne
  have he : p + (-b) * q = s * q := by
    dsimp [b]
    field_simp [hm.1.ne']
    ring
  have hρ : (∫⁻ y, N22.lowerTailWeight b y ∂spineIncrementLaw μ ξ ζ α q p) < 1 :=
    lintegral_exp_spineIncrementLaw_lt_one h hm had α
      (he ▸ (by simpa using mul_lt_mul_of_pos_right hs hm.1 : q < s * q))
      (he ▸ (lt_div_iff₀ hm.1).mp hs')
  have hF (t : ℝ) : weightedLogTail (unitLimitLaw μ ξ ζ α q) (p / q) t ≤ C * expWeight (b * t) :=
    weightedLogTail_le_exp_of_moment h α q _ (zero_lt_one.trans hs) t
  refine ⟨hC, hρ, fun t => ⟨hF t, ?_⟩⟩
  unfold sumContributionTails
  rw [← sum_daughterContribution_tail_eq_convolution h hm had α t]
  calc
    _ ≤ ∫⁻ y, C * expWeight (b * t) * N22.lowerTailWeight b y ∂spineIncrementLaw μ ξ ζ α q p := by
      apply lintegral_mono
      intro y
      refine (hF (t - y)).trans_eq ?_
      change _ = C * expWeight (b * t) * N22.lowerTailWeight b y
      rw [mul_assoc]
      simp only [expWeight, N22.lowerTailWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [lintegral_const_mul _ (N22.measurable_lowerTailWeight b)]
      exact mul_le_of_le_one_right' hρ.le

end GrowthFragmentationMartingales.N19
