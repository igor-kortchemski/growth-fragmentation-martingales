/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.WeightedMoments
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.T33.BirthRank
public import PlanarMapsGrowthFragmentations.Limit.GenerationsMoments

public import Mathlib.Probability.Martingale.Convergence

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N19

open N5 N6

@[expose] noncomputable def sizeWeight (q z : ℝ) : ℝ≥0∞ :=
  if 0 < z then ENNReal.ofReal (z ^ q) else 0

theorem measurable_sizeWeight (q : ℝ) : Measurable (sizeWeight q) := by
  unfold sizeWeight
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

theorem sum_ranked_weights {α z q q₀ : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hq₀ : 0 ≤ q₀)
    (hfin : jumpPowerSum (cellProcess α z y l) q₀ ⊤ ≠ ⊤) :
    (∑' j, sizeWeight q (negJumpSize (cellProcess α z y l) j)) =
      sizeWeight q z * driverJumpPowerSum q y l ⊤ := by
  classical
  by_cases hz : 0 < z
  · have hr (j : ℕ) :
        sizeWeight q (negJumpSize (cellProcess α z y l) j) =
          if negJumpTime (cellProcess α z y l) j ≠ ⊤ then
            ENNReal.ofReal (negJumpSize (cellProcess α z y l) j ^ q) else 0 := by
      split_ifs with hj
      · obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp hj
        rw [negJumpSize_of_rank ht]
        simp [sizeWeight, ht.1]
      · have he : ¬∃ t, IsRankedNegJump (cellProcess α z y l) j t :=
          fun he => hj (negJumpTime_ne_top_iff.mpr he)
        simp [negJumpSize, he, sizeWeight]
    simp_rw [hr]
    rw [N13.tsum_daughters_eq_driver hy hz hq₀ hfin (fun _ a => ENNReal.ofReal (a ^ q))]
    simp only [sizeWeight, hz, ite_true, driverJumpPowerSum, le_top, and_true,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    by_cases hs : (s.1 : ℝ≥0∞) < l
    · by_cases hj : signedJump y s.1 < 0
      · have he := (Real.exp_pos (Function.leftLim y s.1)).le
        have hm := (N2Shift.one_sub_exp_pos hj).le
        simp only [hs, hj, true_and, ite_true, negativeMarkPower]
        rw [Real.mul_rpow (mul_nonneg hz.le he) hm, Real.mul_rpow hz.le he,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg he _)),
          ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), ← Real.exp_mul, mul_comm _ q, mul_assoc]
      · simp [hs, hj, negativeMarkPower]
    · simp [hs]
  · have hzero : cellProcess α z y l = 0 := by ext t; simp [cellProcess, hz]
    have hn (j : ℕ) : negJumpSize (cellProcess α z y l) j = 0 := by
      have he : ¬∃ t, IsRankedNegJump (cellProcess α z y l) j t := by
        rintro ⟨t, ht⟩
        have ht' := ht.1
        simp [hzero, negJump] at ht'
      simp [negJumpSize, he]
    simp [hn, sizeWeight, hz]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem ae_lifetime_pos (h : IsCellDriving c ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ u, 0 < ζ w u := by
  let := (h.isDriver []).isProbabilityMeasure
  refine ae_all_iff.mpr fun u => ?_
  have hpos : μ {w | 0 < ζ w u} = 1 := by simpa using (h.isDriver u).lifetime_gt 0
  have hm : MeasurableSet {w | 0 < ζ w u} :=
    measurableSet_lt measurable_const (h.isDriver u).measurable_lifetime
  exact (mem_ae_iff_prob_eq_one hm).2 hpos

private theorem cell_zero_eq_initialSize {α x q : ℝ} {w : Ω}
    (h : IsCellDriving c ξ ζ μ) (hl : ∀ u, 0 < ζ w u) (u : Ulam) :
    sizeWeight q (cell α x (ξ w) (ζ w) u 0) =
      sizeWeight q (initialSize α x (ξ w) (ζ w) u) := by
  let z := initialSize α x (ξ w) (ζ w) u
  have he : cell α x (ξ w) (ζ w) u = cellProcess α z (ξ w u) (ζ w u) := by
    cases u <;> rfl
  by_cases hz : 0 < z
  · have hzero := cellProcess_eventTime (α := α) ((h.isDriver u).cadlag w) hz
      (s := 0) (by simpa using hl u)
    simpa [he, (h.isDriver u).zero w] using congrArg (sizeWeight q) hzero
  · rw [he]
    change sizeWeight q (cellProcess α z (ξ w u) (ζ w u) 0) = sizeWeight q z
    simp [cellProcess, sizeWeight, hz]

/-- At the next level, each parent's birth weight is multiplied by its own unit-cell jump sum. -/
theorem ae_genSum_succ (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) (α x : ℝ) (n : ℕ) :
    ∀ᵐ w ∂μ, genSum α x (ξ w) (ζ w) q (n + 1) =
      ∑' u : {u : Ulam // u.length = n},
        (if 0 < initialSize α x (ξ w) (ζ w) u.1 then
          ENNReal.ofReal (initialSize α x (ξ w) (ζ w) u.1 ^ q) else 0) *
          driverJumpPowerSum q (ξ w u.1) (ζ w u.1) ⊤ := by
  filter_upwards [ae_lifetime_pos h, ae_cell_jumpPowerSum_ne_top h hq hneg α x] with w hl hf
  let f (u : Ulam) := sizeWeight q (cell α x (ξ w) (ζ w) u 0)
  change (∑' u : {u : Ulam // u.length = n + 1}, f u.1) = _
  rw [PlanarMapsGrowthFragmentations.Generations.tsum_generation_succ (n := n) f]
  apply tsum_congr
  intro u
  have he : cell α x (ξ w) (ζ w) u.1 =
      cellProcess α (initialSize α x (ξ w) (ζ w) u.1) (ξ w u.1) (ζ w u.1) := by
    rcases u with ⟨_ | _, _⟩ <;> rfl
  change (∑' j : ℕ, sizeWeight q (cell α x (ξ w) (ζ w) (j :: u.1) 0)) = _
  simp_rw [cell_zero_eq_initialSize h hl, initialSize, he]
  exact sum_ranked_weights ((h.isDriver u.1).cadlag w) hq.1 (he ▸ hf u.1)

private noncomputable def sizeFromPrevious (α x : ℝ) {n : ℕ}
    (d : {u : Ulam // u.length < n} → KilledDriver) : (u : Ulam) → u.length ≤ n → ℝ
  | [], _ => x
  | j :: u, hu =>
    let hu' : u.length < n := Nat.lt_of_succ_le hu
    let driver := d ⟨u, hu'⟩
    negJumpSize (cellProcess α (sizeFromPrevious α x d u hu'.le) driver.1.1 driver.2) j

private theorem measurable_sizeFromPrevious (α x : ℝ) {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable (fun d => sizeFromPrevious α x d u hu) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    let hu' : u.length < n := Nat.lt_of_succ_le hu
    have hm : Measurable (fun d : {v : Ulam // v.length < n} → KilledDriver => d ⟨u, hu'⟩) :=
      measurable_pi_apply _
    exact (measurable_ranked_cellProcess (ih hu'.le) (measurable_fst.comp hm)
      (measurable_snd.comp hm) α j).2

private theorem sizeFromPrevious_eq (h : IsCellDriving c ξ ζ μ) (α x : ℝ) {n : ℕ} (w : Ω)
    (u : Ulam) (hu : u.length ≤ n) :
    sizeFromPrevious α x (fun v => drivingArray h w v.1) u hu =
      initialSize α x (ξ w) (ζ w) u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    have hu' : u.length < n := Nat.lt_of_succ_le hu
    have he : cell α x (ξ w) (ζ w) u =
        cellProcess α (initialSize α x (ξ w) (ζ w) u) (ξ w u) (ζ w u) := by
      cases u <;> rfl
    change negJumpSize (cellProcess α (sizeFromPrevious α x (fun v => drivingArray h w v.1)
      u hu'.le) (ξ w u) (ζ w u)) j = negJumpSize (cell α x (ξ w) (ζ w) u) j
    rw [ih hu'.le, ← he]

@[expose] noncomputable def birthWeight (α x q : ℝ) (w : Ω) (u : Ulam) : ℝ≥0∞ :=
  sizeWeight q (initialSize α x (ξ w) (ζ w) u)

private noncomputable def reproductionWeight (q : ℝ) (u : Ulam) (w : Ω) : ℝ≥0∞ :=
  driverJumpPowerSum q (ξ w u) (ζ w u) ⊤

theorem measurable_birthWeight (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (u : Ulam) :
    Measurable (fun w => birthWeight (ξ := ξ) (ζ := ζ) α x q w u) := by
  simp_rw [birthWeight, ← sizeFromPrevious_eq h α x (n := u.length) _ u le_rfl]
  exact (measurable_sizeWeight q).comp ((measurable_sizeFromPrevious α x u le_rfl).comp
    (measurable_pi_iff.mpr fun v => (measurable_pi_apply v.1).comp (measurable_drivingArray h)))

private theorem measurable_reproductionWeight (h : IsCellDriving c ξ ζ μ) (q : ℝ) (u : Ulam) :
    Measurable (reproductionWeight (ξ := ξ) (ζ := ζ) q u) :=
  (measurable_driverJumpPowerSum q ⊤).comp
    ((h.isDriver u).measurable_lifetime.prodMk (N4.measurable_driverPath (h.isDriver u)))

private theorem indepFun_previous_reproductionWeight (h : IsCellDriving c ξ ζ μ) (q : ℝ)
    {n : ℕ} (u : {u : Ulam // u.length = n}) {F : ({v : Ulam // v.length < n} → KilledDriver) → ℝ≥0∞}
    (hF : Measurable F) :
    IndepFun (fun w => F (fun v => drivingArray h w v.1))
      (reproductionWeight (ξ := ξ) (ζ := ζ) q u.1) μ := by
  let S : Set Ulam := {v | v.length < n}
  let T : Set Ulam := {v | v.length = n}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun v hv hv' =>
    (show v.length < n from hv).ne (show v.length = n from hv')
  have hi := (iIndepFun_drivingArray h).indepFun_set S T hd
    (fun v => (measurable_pi_apply v).comp (measurable_drivingArray h))
  have hm : Measurable (fun d : T → KilledDriver => ((d u).2, (d u).1)) :=
    (measurable_snd.prodMk measurable_fst).comp (measurable_pi_apply u)
  exact hi.comp hF ((measurable_driverJumpPowerSum q ⊤).comp hm)

private theorem ae_genSum_eq_birthWeight_sum (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    ∀ᵐ w ∂μ, genSum α x (ξ w) (ζ w) q n =
      ∑' u : {u : Ulam // u.length = n}, birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 := by
  filter_upwards [ae_lifetime_pos h] with w hl
  exact tsum_congr fun u => cell_zero_eq_initialSize h hl u.1

omit [MeasurableSpace Ω] in
private theorem sum_birthWeight_zero (α : ℝ) {x : ℝ} (hx : 0 < x) (q : ℝ) (w : Ω) :
    (∑' u : {u : Ulam // u.length = 0},
      birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1) = ENNReal.ofReal (x ^ q) := by
  rw [tsum_eq_single (⟨[], rfl⟩ : {u : Ulam // u.length = 0})]
  · simp [birthWeight, sizeWeight, initialSize, hx]
  · intro u hu
    exact (hu (Subsingleton.elim _ _)).elim

/-- At a root, the expected mass in every generation is the initial mass to that power. -/
theorem lintegral_genSum (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) (n : ℕ) :
    (∫⁻ w, genSum α x (ξ w) (ζ w) q n ∂μ) = ENNReal.ofReal (x ^ q) := by
  let := (h.isDriver []).isProbabilityMeasure
  induction n with
  | zero =>
    rw [lintegral_congr_ae (ae_genSum_eq_birthWeight_sum h α x q 0)]
    simp_rw [sum_birthWeight_zero α hx q]
    simp
  | succ n ih =>
    rw [lintegral_congr_ae (ae_genSum_succ h hq hneg α x n)]
    change (∫⁻ w, ∑' u : {u : Ulam // u.length = n},
      birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 *
        reproductionWeight (ξ := ξ) (ζ := ζ) q u.1 w ∂μ) = _
    rw [lintegral_tsum (f := fun (u : {u : Ulam // u.length = n}) w =>
      birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 *
        reproductionWeight (ξ := ξ) (ζ := ζ) q u.1 w)
      (fun u => ((measurable_birthWeight h α x q u.1).mul
        (measurable_reproductionWeight h q u.1)).aemeasurable)]
    have he (u : {u : Ulam // u.length = n}) :
        (∫⁻ w, birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 *
          reproductionWeight (ξ := ξ) (ζ := ζ) q u.1 w ∂μ) =
          ∫⁻ w, birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 ∂μ := by
      have hF := (measurable_sizeWeight q).comp (measurable_sizeFromPrevious α x u.1 u.2.le)
      have hi := indepFun_previous_reproductionWeight h q u hF
      change IndepFun (fun w => sizeWeight q (sizeFromPrevious α x
        (fun v => drivingArray h w v.1) u.1 u.2.le)) (reproductionWeight q u.1) μ at hi
      simp_rw [sizeFromPrevious_eq h α x] at hi
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (measurable_birthWeight h α x q u.1).aemeasurable
        (measurable_reproductionWeight h q u.1).aemeasurable hi]
      change _ * (∫⁻ w, driverJumpPowerSum q (ξ w u.1) (ζ w u.1) ⊤ ∂μ) = _
      rw [lintegral_driverJumpPowerSum_top (h.isDriver u.1) hq hneg, mul_one]
    simp_rw [he]
    rw [← lintegral_tsum (fun (u : {u : Ulam // u.length = n}) => (measurable_birthWeight h α x q u.1).aemeasurable),
      ← lintegral_congr_ae (ae_genSum_eq_birthWeight_sum h α x q n)]
    exact ih

/-- The expected liminf of the genealogical martingale is bounded by the initial root weight. -/
theorem lintegral_genLimit_le (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    (∫⁻ w, genLimit α x (ξ w) (ζ w) q ∂μ) ≤ ENNReal.ofReal (x ^ q) := by
  have hm (n : ℕ) : AEMeasurable (fun w => genMartingale α x (ξ w) (ζ w) q n) μ := by
    have hm' : Measurable (fun w : Ω => ∑' u : {u : Ulam // u.length = n + 1},
        birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1) :=
      Measurable.tsum (fun u => measurable_birthWeight h α x q u.1)
    exact hm'.aemeasurable.congr (Filter.EventuallyEq.symm (ae_genSum_eq_birthWeight_sum h α x q (n + 1)))
  unfold genLimit
  refine (lintegral_liminf_le' (u := atTop) hm).trans ?_
  simp [genMartingale, lintegral_genSum h hq hneg hx α]

/-- Every positive moment of order at most one is finite, including for lattice drivers. -/
theorem lintegral_genLimit_rpow_lt_top_of_le_one (h : IsCellDriving c ξ ζ μ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Set.Iio 0) ≠ 0) {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr' : r ≤ 1) (α : ℝ) :
    (∫⁻ w, genLimit α x (ξ w) (ζ w) q ^ r ∂μ) < ⊤ := by
  let := (h.isDriver []).isProbabilityMeasure
  have hpoint (z : ℝ≥0∞) : z ^ r ≤ 1 + z := by
    rcases le_total z 1 with hz | hz
    · exact (ENNReal.rpow_le_one hz hr.le).trans le_self_add
    · calc
        z ^ r ≤ z ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hz hr'
        _ = z := ENNReal.rpow_one _
        _ ≤ 1 + z := le_add_self
  calc
    _ ≤ ∫⁻ w, 1 + genLimit α x (ξ w) (ζ w) q ∂μ := lintegral_mono fun w => hpoint _
    _ = 1 + ∫⁻ w, genLimit α x (ξ w) (ζ w) q ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      (lintegral_genLimit_le h hq hneg hx α).trans_lt ENNReal.ofReal_lt_top⟩

private theorem lintegral_reproductionWeight_rpow_eq (h : IsCellDriving c ξ ζ μ)
    (q p : ℝ) (u : Ulam) :
    (∫⁻ w, reproductionWeight (ξ := ξ) (ζ := ζ) q u w ^ p ∂μ) =
      ∫⁻ w, reproductionWeight (ξ := ξ) (ζ := ζ) q [] w ^ p ∂μ := by
  let F (d : KilledDriver) := driverJumpPowerSum q d.1.1 d.2 ⊤ ^ p
  have hF : Measurable F :=
    ((measurable_driverJumpPowerSum q ⊤).comp (measurable_snd.prodMk measurable_fst)).pow_const _
  have hd (v : Ulam) : Measurable (fun w => drivingArray h w v) :=
    (measurable_pi_apply v).comp (measurable_drivingArray h)
  change (∫⁻ w, F (drivingArray h w u) ∂μ) = ∫⁻ w, F (drivingArray h w []) ∂μ
  rw [← lintegral_map hF (hd u), ← lintegral_map hF (hd []),
    show μ.map (fun w => drivingArray h w u) = μ.map (fun w => drivingArray h w []) from
      killedDriverLaw_eq (h.isDriver u) (h.isDriver [])]

private theorem lintegral_rpow_congr {f g : Ω → ℝ≥0∞} (he : f =ᵐ[μ] g) (p : ℝ) :
    (∫⁻ w, f w ^ p ∂μ) = ∫⁻ w, g w ^ p ∂μ :=
  lintegral_congr_ae (he.mono fun _ hw => congrArg (· ^ p) hw)

/-- A daughter moment of order greater than one transfers to the next generation. -/
theorem lintegral_genSum_succ_rpow_le (h : IsCellDriving c ξ ζ μ) {q p : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Set.Iio 0) ≠ 0) (hp : 1 < p) (α x : ℝ) (n : ℕ) :
    (∫⁻ w, genSum α x (ξ w) (ζ w) q (n + 1) ^ p ∂μ) ≤
      (∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ^ p ∂μ) *
        ∫⁻ w, genSum α x (ξ w) (ζ w) q n ^ p ∂μ := by
  rw [lintegral_rpow_congr (ae_genSum_succ h hq hneg α x n) p,
    lintegral_rpow_congr (ae_genSum_eq_birthWeight_sum h α x q n) p]
  let a (u : {u : Ulam // u.length = n}) (w : Ω) := birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1
  let b (u : {u : Ulam // u.length = n}) := reproductionWeight (ξ := ξ) (ζ := ζ) q u.1
  change (∫⁻ w, (∑' u, a u w * b u w) ^ p ∂μ) ≤ _ * ∫⁻ w, (∑' u, a u w) ^ p ∂μ
  refine lintegral_rpow_weighted_sum_le (a := a) (b := b) hp (fun u => measurable_birthWeight h α x q u.1)
    (fun u => measurable_reproductionWeight h q u.1)
    (fun u => (lintegral_reproductionWeight_rpow_eq h q p u.1).le) ?_
  intro u
  let A (v : {u : Ulam // u.length = n}) (d : {v : Ulam // v.length < n} → KilledDriver) :=
    sizeWeight q (sizeFromPrevious α x d v.1 v.2.le)
  have hm (v : {u : Ulam // u.length = n}) : Measurable (A v) :=
    (measurable_sizeWeight q).comp (measurable_sizeFromPrevious α x v.1 v.2.le)
  have hF : Measurable (fun d => (∑' v, A v d) ^ (p - 1) * A u d) :=
    ((Measurable.tsum hm).pow_const _).mul (hm u)
  have hi := indepFun_previous_reproductionWeight h q u hF
  simpa only [A, sizeFromPrevious_eq, a, b, birthWeight] using hi

/-- The moment of the unit-cell jump sum is sufficient for the second-generation moment
in the indexing of Lemma 2.3 (`L5'`). -/
theorem generation_one_moment_of_driver_moment (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Set.Iio 0) ≠ 0) (hp : 1 < p)
    {x : ℝ} (hx : 0 < x) (α : ℝ)
    (hD : (∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ^ p ∂μ) < ⊤) :
    (∫⁻ w, genMartingale α x (ξ w) (ζ w) q 1 ^ p ∂μ) < ⊤ := by
  let := (h.isDriver []).isProbabilityMeasure
  have hbase : (∫⁻ w, genSum α x (ξ w) (ζ w) q 0 ^ p ∂μ) < ⊤ := by
    rw [lintegral_rpow_congr (ae_genSum_eq_birthWeight_sum h α x q 0) p]
    simp_rw [sum_birthWeight_zero α hx q, lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp.le) ENNReal.ofReal_ne_top
  have hfirst := (lintegral_genSum_succ_rpow_le h hq hneg hp α x 0).trans_lt
    (ENNReal.mul_lt_top hD hbase)
  exact (lintegral_genSum_succ_rpow_le h hq hneg hp α x 1).trans_lt (ENNReal.mul_lt_top hD hfirst)

private def pastDrivers (h : IsCellDriving c ξ ζ μ) (n : ℕ) (w : Ω) :
    {u : Ulam // u.length < n} → KilledDriver :=
  fun u => drivingArray h w u.1

private theorem measurable_pastDrivers (h : IsCellDriving c ξ ζ μ) (n : ℕ) :
    Measurable (pastDrivers h n) :=
  measurable_pi_iff.mpr fun u => (measurable_pi_apply u.1).comp (measurable_drivingArray h)

/-- The history at level n records just the drivers of parents of generation n. -/
noncomputable def birthFiltration (h : IsCellDriving c ξ ζ μ) : Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap (pastDrivers h n) inferInstance
  le' n := (measurable_pastDrivers h n).comap_le
  mono' := by
    intro n k hnk
    let restriction (f : {u : Ulam // u.length < k} → KilledDriver)
        (u : {u : Ulam // u.length < n}) := f ⟨u.1, u.2.trans_le hnk⟩
    have hm : Measurable restriction := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    change MeasurableSpace.comap (restriction ∘ pastDrivers h k) _ ≤
      MeasurableSpace.comap (pastDrivers h k) _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le

/-- Genealogical mass computed directly from the birth sizes. -/
@[expose] noncomputable def genBirthSum (α x q : ℝ) (n : ℕ) (w : Ω) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n}, birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1

private theorem measurable_genBirthSum_filtration (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    Measurable[birthFiltration h n] (genBirthSum (ξ := ξ) (ζ := ζ) α x q n) := by
  have hm (u : {u : Ulam // u.length = n}) :
      Measurable[birthFiltration h n] (fun w => birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1) := by
    have hF := (measurable_sizeWeight q).comp (measurable_sizeFromPrevious α x u.1 u.2.le)
    have hP : Measurable[birthFiltration h n] (pastDrivers h n) :=
      Measurable.of_comap_le le_rfl
    have he (w : Ω) : sizeWeight q (sizeFromPrevious α x (pastDrivers h n w) u.1 u.2.le) =
        birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1 :=
      congrArg (sizeWeight q) (sizeFromPrevious_eq h α x w u.1 u.2.le)
    have hF' : Measurable[birthFiltration h n]
        (fun w => sizeWeight q (sizeFromPrevious α x (pastDrivers h n w) u.1 u.2.le)) :=
      hF.comp hP
    simpa only [he] using hF'
  let : MeasurableSpace Ω := birthFiltration h n
  exact Measurable.tsum hm

theorem measurable_genBirthSum (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    Measurable (genBirthSum (ξ := ξ) (ζ := ζ) α x q n) :=
  (measurable_genBirthSum_filtration h α x q n).mono ((birthFiltration h).le n) le_rfl

theorem ae_genSum_eq_genBirthSum (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    (fun w => genSum α x (ξ w) (ζ w) q n) =ᵐ[μ] genBirthSum (ξ := ξ) (ζ := ζ) α x q n :=
  ae_genSum_eq_birthWeight_sum h α x q n

private theorem setLIntegral_genBirthSum_succ (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Set.Iio 0) ≠ 0) (α x : ℝ) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet[birthFiltration h n] s) :
    (∫⁻ w in s, genBirthSum (ξ := ξ) (ζ := ζ) α x q (n + 1) w ∂μ) =
      ∫⁻ w in s, genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ∂μ := by
  classical
  have hs' : MeasurableSet s := (birthFiltration h).le n _ hs
  obtain ⟨B, hB, heB⟩ := hs
  let a (u : {u : Ulam // u.length = n}) (w : Ω) :=
    birthWeight (ξ := ξ) (ζ := ζ) α x q w u.1
  let b (u : {u : Ulam // u.length = n}) := reproductionWeight (ξ := ξ) (ζ := ζ) q u.1
  have ha (u) : Measurable (a u) := measurable_birthWeight h α x q u.1
  have hb (u) : Measurable (b u) := measurable_reproductionWeight h q u.1
  have hstep : genBirthSum (ξ := ξ) (ζ := ζ) α x q (n + 1) =ᵐ[μ]
      fun w => ∑' u, a u w * b u w :=
    (ae_genSum_eq_genBirthSum h α x q (n + 1)).symm.trans (ae_genSum_succ h hq hneg α x n)
  rw [lintegral_congr_ae (ae_restrict_of_ae hstep)]
  change (∫⁻ w in s, ∑' u, a u w * b u w ∂μ) = ∫⁻ w in s, ∑' u, a u w ∂μ
  rw [lintegral_tsum (f := fun u w => a u w * b u w)
      (fun u => ((ha u).mul (hb u)).aemeasurable),
    lintegral_tsum (fun u => (ha u).aemeasurable)]
  apply tsum_congr
  intro u
  let F (d : {v : Ulam // v.length < n} → KilledDriver) :=
    B.indicator (fun d => sizeWeight q (sizeFromPrevious α x d u.1 u.2.le)) d
  have hF : Measurable F :=
    ((measurable_sizeWeight q).comp (measurable_sizeFromPrevious α x u.1 u.2.le)).indicator hB
  have hFe (w : Ω) : F (pastDrivers h n w) = s.indicator (a u) w := by
    have hh : pastDrivers h n w ∈ B ↔ w ∈ s := by rw [← heB]; rfl
    simp only [F, Set.indicator, hh, a, birthWeight]
    change (if w ∈ s then sizeWeight q (sizeFromPrevious α x
      (fun v => drivingArray h w v.1) u.1 u.2.le) else 0) = _
    rw [sizeFromPrevious_eq]
  have hi := indepFun_previous_reproductionWeight h q u hF
  change IndepFun (fun w => F (pastDrivers h n w)) (b u) μ at hi
  simp_rw [hFe] at hi
  rw [← lintegral_indicator hs', ← lintegral_indicator hs']
  have hpoint (w : Ω) : s.indicator (fun w => a u w * b u w) w =
      s.indicator (a u) w * b u w := by
    by_cases hw : w ∈ s <;> simp [hw]
  simp_rw [hpoint]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((ha u).indicator hs').aemeasurable (hb u).aemeasurable hi]
  change _ * (∫⁻ w, driverJumpPowerSum q (ξ w u.1) (ζ w u.1) ⊤ ∂μ) = _
  rw [lintegral_driverJumpPowerSum_top (h.isDriver u.1) hq hneg, mul_one]

/-- At each cumulant root, the birth masses in consecutive generations form a martingale. -/
theorem martingale_genBirthSum (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Martingale (fun n w => (genBirthSum (ξ := ξ) (ζ := ζ) α x q n w).toReal)
      (birthFiltration h) μ := by
  let := (h.isDriver []).isProbabilityMeasure
  have hmean (n : ℕ) : (∫⁻ w, genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ∂μ) =
      ENNReal.ofReal (x ^ q) := by
    rw [← lintegral_congr_ae (ae_genSum_eq_genBirthSum h α x q n), lintegral_genSum h hq hneg hx α n]
  have hfm (n : ℕ) : Measurable (genBirthSum (ξ := ξ) (ζ := ζ) α x q n) :=
    measurable_genBirthSum h α x q n
  have hfin (n : ℕ) : ∀ᵐ w ∂μ, genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ≠ ⊤ :=
    (ae_lt_top (hfm n) (by rw [hmean]; exact ENNReal.ofReal_ne_top)).mono (fun _ hw => hw.ne)
  refine martingale_of_setIntegral_eq_succ
    (fun n => (measurable_genBirthSum_filtration h α x q n).ennreal_toReal.stronglyMeasurable)
    (fun n => (integrable_toReal_iff (hfm n).aemeasurable (hfin n)).mpr
      (by rw [hmean]; exact ENNReal.ofReal_ne_top)) fun n s hs => ?_
  have he (k : ℕ) :
      (∫ w in s, (genBirthSum (ξ := ξ) (ζ := ζ) α x q k w).toReal ∂μ) =
        (∫⁻ w in s, genBirthSum (ξ := ξ) (ζ := ζ) α x q k w ∂μ).toReal :=
    integral_toReal (hfm k).aemeasurable (ae_restrict_of_ae ((hfin k).mono (fun _ hw => lt_top_iff_ne_top.mpr hw)))
  rw [he, he, setLIntegral_genBirthSum_succ h hq hneg α x n hs]

/-- The nonnegative genealogical martingale converges almost surely to the frozen limit. -/
theorem ae_tendsto_genSum_genLimit (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ w ∂μ, genLimit α x (ξ w) (ζ w) q ≠ ⊤ ∧
      Tendsto (fun n => genSum α x (ξ w) (ζ w) q n) atTop
        (𝓝 (genLimit α x (ξ w) (ζ w) q)) := by
  let := (h.isDriver []).isProbabilityMeasure
  let G := genBirthSum (ξ := ξ) (ζ := ζ) α x q
  have hG (n : ℕ) : Measurable (G n) := measurable_genBirthSum h α x q n
  have hmean (n : ℕ) : (∫⁻ w, G n w ∂μ) = ENNReal.ofReal (x ^ q) := by
    rw [← lintegral_congr_ae (ae_genSum_eq_genBirthSum h α x q n), lintegral_genSum h hq hneg hx α n]
  have hbdd (n : ℕ) : eLpNorm (fun w => (G n w).toReal) 1 μ ≤
      (Real.toNNReal (x ^ q) : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hG n).ennreal_toReal.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ w, G n w ∂μ := lintegral_mono fun w => by
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ = _ := hmean n
  have hZ := (martingale_genBirthSum h hq hneg α hx).submartingale.exists_ae_tendsto_of_bdd hbdd
  have hfin (n : ℕ) : ∀ᵐ w ∂μ, G n w ≠ ⊤ :=
    (ae_lt_top (hG n) (by rw [hmean]; exact ENNReal.ofReal_ne_top)).mono fun _ hw => hw.ne
  filter_upwards [hZ, ae_all_iff.mpr hfin,
    ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α x q n)] with w hw hf he
  obtain ⟨z, hz⟩ := hw
  have hh : Tendsto (fun n => ENNReal.ofReal (G n w).toReal) atTop (𝓝 (ENNReal.ofReal z)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz
  have hg (n : ℕ) : ENNReal.ofReal (G n w).toReal = genSum α x (ξ w) (ζ w) q n :=
    (ENNReal.ofReal_toReal (hf n)).trans (he n).symm
  simp_rw [hg] at hh
  have hh' := hh.comp (tendsto_add_atTop_nat 1)
  have hlim : genLimit α x (ξ w) (ζ w) q = ENNReal.ofReal z := hh'.liminf_eq
  exact ⟨hlim ▸ ENNReal.ofReal_ne_top, hlim ▸ hh⟩

/-- Measurability of the birth sum as a function of its driving array. -/
theorem measurable_genBirthSum_array (α x q : ℝ) (n : ℕ) :
    Measurable (genBirthSum (ξ := fun (d : DrivingArray) u => (d u).1.1)
      (ζ := fun d u => (d u).2) α x q n) := by
  refine Measurable.tsum fun (u : {u : Ulam // u.length = n}) => ?_
  have he (d : DrivingArray) (u : Ulam) (hh : u.length ≤ n) :
      sizeFromPrevious α x (fun v => d v.1) u hh =
        initialSize α x (fun v => (d v).1.1) (fun v => (d v).2) u := by
    induction u with
    | nil => rfl
    | cons j u ih =>
      have hu' : u.length < n := Nat.lt_of_succ_le hh
      have hh' : cell α x (fun v => (d v).1.1) (fun v => (d v).2) u =
          cellProcess α (initialSize α x (fun v => (d v).1.1) (fun v => (d v).2) u)
            (d u).1.1 (d u).2 := by cases u <;> rfl
      simp only [sizeFromPrevious, initialSize, hh', ih hu'.le]
  simp_rw [birthWeight, ← he _ u.1 u.2.le]
  exact ((measurable_sizeWeight q).comp (measurable_sizeFromPrevious α x u.1 u.2.le)).comp
    (measurable_pi_iff.mpr fun v => measurable_pi_apply v.1)

/-- The expected birth sum equals the initial size to the root exponent. -/
theorem lintegral_genBirthSum (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Set.Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) (n : ℕ) :
    (∫⁻ w, genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ∂μ) = ENNReal.ofReal (x ^ q) :=
  (lintegral_congr_ae (ae_genSum_eq_genBirthSum h α x q n)).symm.trans
    (lintegral_genSum h hq hneg hx α n)

omit [MeasurableSpace Ω] in
theorem genBirthSum_zero (α : ℝ) {x : ℝ} (hx : 0 < x) (q : ℝ) (w : Ω) :
    genBirthSum (ξ := ξ) (ζ := ζ) α x q 0 w = ENNReal.ofReal (x ^ q) :=
  sum_birthWeight_zero α hx q w

end GrowthFragmentationMartingales.N19
