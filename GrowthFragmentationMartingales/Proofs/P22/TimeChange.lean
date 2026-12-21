/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N5

open Classical

theorem driverJumpTail_le_top (q : ℝ) (y : Path) (ζ : ℝ≥0∞) (r : ℝ≥0) :
    driverJumpTail q y ζ r ≤ driverJumpPowerSum q y ζ ⊤ := by
  rw [driverJumpPowerSum_split q y ζ r]
  exact le_add_self

theorem driverJumpTail_eq_zero {q : ℝ} {y : Path} {ζ : ℝ≥0∞} {r : ℝ≥0}
    (h : ζ ≤ (r : ℝ≥0∞)) : driverJumpTail q y ζ r = 0 := by
  unfold driverJumpTail
  refine ENNReal.tsum_eq_zero.mpr fun s => ?_
  by_cases hs : r < s.1
  · have hnot := not_lt_of_ge (h.trans (ENNReal.coe_le_coe.mpr hs.le))
    simp [hs, hnot]
  · simp [hs]

private theorem tendsto_driverJumpTail {q : ℝ} {y : Path} {ζ : ℝ≥0∞} {r : ℝ≥0}
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝[≥] r))
    (hfin : driverJumpPowerSum q y ζ ⊤ ≠ ⊤) :
    Tendsto (fun n => driverJumpTail q y ζ (a n)) atTop (𝓝 (driverJumpTail q y ζ r)) := by
  let : MeasurableSpace (jumpTimes y) := ⊤
  let W (b : ℝ≥0) (s : jumpTimes y) := if (s.1 : ℝ≥0∞) < ζ ∧ b < s.1 then
    ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
      negativeMarkPower q (signedJump y s.1) else 0
  let T (s : jumpTimes y) := if (s.1 : ℝ≥0∞) < ζ then
    ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
      negativeMarkPower q (signedJump y s.1) else 0
  have he (b : ℝ≥0) : driverJumpTail q y ζ b = ∫⁻ s, W b s ∂Measure.count :=
    (lintegral_count (W b)).symm
  simp_rw [he]
  refine tendsto_lintegral_of_dominated_convergence T (fun _ => Measurable.of_comap_le le_top) ?_ ?_ ?_
  · intro n
    exact ae_of_all _ fun s => by
      by_cases hs : (s.1 : ℝ≥0∞) < ζ <;> by_cases ht : a n < s.1 <;> simp [W, T, hs, ht]
  · rw [lintegral_count]
    simpa [driverJumpPowerSum, T] using hfin
  · apply ae_of_all
    intro s
    apply tendsto_const_nhds.congr'
    by_cases hs : r < s.1
    · have hlt : ∀ᶠ n in atTop, a n < s.1 :=
        (ha.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds hs)
      filter_upwards [hlt] with n hn
      simp [W, hs, hn]
    · have hge : ∀ᶠ n in atTop, r ≤ a n := ha.eventually self_mem_nhdsWithin
      filter_upwards [hge] with n hn
      simp [W, hs, not_lt_of_ge ((le_of_not_gt hs).trans hn)]

/-- A bounded multiplier for passing the deterministic-time identity through grid times. -/
private noncomputable def damping (q : ℝ) (j : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((j : ℝ) + 1) / ((j : ℝ) + 1 + Real.exp (q * v)))

private theorem damping_continuous (q : ℝ) (j : ℕ) : Continuous (damping q j) := by
  unfold damping
  apply ENNReal.continuous_ofReal.comp
  apply continuous_const.div (by fun_prop)
  intro v
  positivity

private theorem damping_le_one (q : ℝ) (j : ℕ) (v : ℝ) : damping q j v ≤ 1 := by
  rw [damping, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

private theorem damping_mul_mass_le (q : ℝ) (j : ℕ) (v : ℝ) :
    damping q j v * ENNReal.ofReal (Real.exp (q * v)) ≤ ENNReal.ofReal ((j : ℝ) + 1) := by
  rw [damping, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ (j : ℝ) + 1 by positivity)) (by positivity)

private theorem damping_tendsto (q v : ℝ) :
    Tendsto (fun j => damping q j v) atTop (𝓝 1) := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    by simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := (hj.const_div_atTop (Real.exp (q * v))).const_add 1
  have he (j : ℕ) : ((j : ℝ) + 1) / ((j : ℝ) + 1 + Real.exp (q * v)) =
      (1 + Real.exp (q * v) / ((j : ℝ) + 1))⁻¹ := by
    have hpos : 0 < (j : ℝ) + 1 := by positivity
    field_simp [hpos.ne', show (j : ℝ) + 1 + Real.exp (q * v) ≠ 0 by positivity]
  simp_rw [damping, he]
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (h.inv₀ (show (1 : ℝ) + 0 ≠ 0 by norm_num))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics}

private noncomputable def gridMass (α x q : ℝ) (t : ℝ≥0) (n k : ℕ) (l : ℝ≥0∞) (f : DLoc) :
    ℝ≥0∞ := if gridCrossing (-α) (clockScale α x * t) n k f ∧
        (clockGrid n (k + 1) : ℝ≥0∞) < l then
      ENNReal.ofReal (Real.exp (q * f.1 (clockGrid n (k + 1)))) else 0

private noncomputable def gridTail (α x q : ℝ) (t : ℝ≥0) (n k : ℕ) (l : ℝ≥0∞) (f : DLoc) :
    ℝ≥0∞ := if gridCrossing (-α) (clockScale α x * t) n k f ∧
        (clockGrid n (k + 1) : ℝ≥0∞) < l then
      driverJumpTail q f.1 l (clockGrid n (k + 1)) else 0

private theorem lintegral_grid (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x)
    (α : ℝ) (t : ℝ≥0) {K : (Iic t → ℝ) → ℝ≥0∞} (hK : Measurable K)
    (n k j : ℕ) :
    (∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
      damping q j (ξ w (clockGrid n (k + 1))) *
        gridTail α x q t n k (ζ w) (N4.driverPath hξ w) ∂μ) =
      ∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
        damping q j (ξ w (clockGrid n (k + 1))) *
          gridMass α x q t n k (ζ w) (N4.driverPath hξ w) ∂μ := by
  let a := clockGrid n (k + 1)
  let U (f : DLoc) := if gridCrossing (-α) (clockScale α x * t) n k f then
    K (fun s => cellProcess α x f.1 ⊤ s.1) * damping q j (f.1 a) else 0
  have hU : Measurable U := by
    refine Measurable.ite (measurableSet_gridCrossing (-α) (clockScale α x * t) n k) ?_
      measurable_const
    refine (hK.comp (measurable_pi_iff.mpr fun s : Iic t => ?_)).mul
      ((damping_continuous q j).measurable.comp (DLoc.measurable_eval a))
    exact (measurable_dloc_cellProcess hx α s.1).comp (measurable_const.prodMk measurable_id)
  have he := lintegral_driverJumpTail_mul_past hξ hq hneg a hU
  have hpoint (w : Ω) : gridCrossing (-α) (clockScale α x * t) n k (N4.driverPath hξ w) →
      (a : ℝ≥0∞) < ζ w →
      U (driverPrefix a (N4.driverPath hξ w)) =
        K (fun s => cellProcess α x (ξ w) (ζ w) s.1) * damping q j (ξ w a) := by
    intro hc hl
    have hcp := (gridCrossing_prefix (-α) (clockScale α x * t) n k (N4.driverPath hξ w)).mpr hc
    rw [show U (driverPrefix a (N4.driverPath hξ w)) =
      K (fun s => cellProcess α x (driverPrefix a (N4.driverPath hξ w)).1 ⊤ s.1) *
        damping q j ((driverPrefix a (N4.driverPath hξ w)).1 a) from ite_eq_left hcp]
    congr 1
    · congr 1
      funext s
      symm
      apply cellProcess_eq_prefix hx (N4.driverPath hξ w) _ hl
      have hs : clockScale α x * s.1 ≤ clockScale α x * t := by gcongr; exact s.2
      exact (ENNReal.coe_le_coe.mpr hs).trans_lt hc.2
    · change damping q j (ξ w (min a a)) = _
      rw [min_self]
  have hzero (w : Ω) (hl : ¬ (a : ℝ≥0∞) < ζ w) :
      driverJumpTail q (ξ w) (ζ w) a = 0 := driverJumpTail_eq_zero (le_of_not_gt hl)
  have hpoint0 (w : Ω) (hc : ¬ gridCrossing (-α) (clockScale α x * t) n k (N4.driverPath hξ w)) :
      U (driverPrefix a (N4.driverPath hξ w)) = 0 :=
    ite_eq_right (mt (gridCrossing_prefix (-α) (clockScale α x * t) n k (N4.driverPath hξ w)).mp hc)
  calc
    _ = ∫⁻ w, U (driverPrefix a (N4.driverPath hξ w)) * driverJumpTail q (ξ w) (ζ w) a ∂μ := by
      apply lintegral_congr
      intro w
      by_cases hc : gridCrossing (-α) (clockScale α x * t) n k (N4.driverPath hξ w)
      · by_cases hl : (a : ℝ≥0∞) < ζ w
        · rw [hpoint w hc hl]
          rw [gridTail, ite_eq_left ⟨hc, hl⟩]
          rfl
        · rw [hzero w hl]
          simp [gridTail, hc, hl, a]
      · rw [hpoint0 w hc]
        simp [gridTail, hc]
    _ = _ := he.trans (lintegral_congr fun w => by
      by_cases hc : gridCrossing (-α) (clockScale α x * t) n k (N4.driverPath hξ w)
      · by_cases hl : (a : ℝ≥0∞) < ζ w
        · rw [hpoint w hc hl]
          rw [ite_eq_left hl, gridMass, ite_eq_left ⟨hc, hl⟩]
          rfl
        · simp [gridMass, hc, hl, a]
      · rw [hpoint0 w hc]
        simp [gridMass, hc])

/-- The living value of the driver, taken at the inverse Lamperti clock. -/
noncomputable def clockDriverValue (α x : ℝ) (t : ℝ≥0) (f : DLoc) : ℝ :=
  f.1 (inverseClock (-α) f.1 (clockScale α x * t))

/-- The unit-normalized live mass at physical time `t`. -/
noncomputable def clockLiveMass (α x q : ℝ) (t : ℝ≥0) (l : ℝ≥0∞) (f : DLoc) : ℝ≥0∞ :=
  if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 l then
    ENNReal.ofReal (Real.exp (q * clockDriverValue α x t f)) else 0

/-- The unit-normalized jump sum strictly after physical time `t`. -/
noncomputable def clockJumpTail (α x q : ℝ) (t : ℝ≥0) (l : ℝ≥0∞) (f : DLoc) : ℝ≥0∞ :=
  if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 l then
    driverJumpTail q f.1 l (inverseClock (-α) f.1 (clockScale α x * t)) else 0

theorem measurable_clockDriverValue (α x : ℝ) (t : ℝ≥0) :
    Measurable (clockDriverValue α x t) :=
  DLoc.measurable_eval₂.comp
    (measurable_id.prodMk (measurable_dloc_inverseClock (-α) (clockScale α x * t)))

theorem measurable_clockLiveMass (α x q : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ℝ≥0∞ × DLoc => clockLiveMass α x q t p.1 p.2) :=
  ((measurable_const.mul ((measurable_clockDriverValue α x t).comp
    measurable_snd)).exp.ennreal_ofReal).ite
    (measurableSet_lt measurable_const (measurable_dloc_lampertiTotal α)) measurable_const

theorem measurable_clockJumpTail (α x q : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ℝ≥0∞ × DLoc => clockJumpTail α x q t p.1 p.2) := by
  let r (f : DLoc) := inverseClock (-α) f.1 (clockScale α x * t)
  have hr : Measurable r := measurable_dloc_inverseClock (-α) (clockScale α x * t)
  let V (p : ℝ≥0∞ × DLoc) := driverJumpTail q p.2.1 p.1 (r p.2)
  have hV : Measurable V := by
    simp_rw [V, driverJumpTail_shift]
    exact ((measurable_const.mul ((measurable_clockDriverValue α x t).comp
      measurable_snd)).exp.ennreal_ofReal).mul
      ((measurable_driverJumpPowerSum q ⊤).comp
        ((measurable_fst.sub (measurable_coe_nnreal_ennreal.comp (hr.comp measurable_snd))).prodMk
          (DLoc.measurable_shift.comp ((hr.comp measurable_snd).prodMk measurable_snd))))
  exact hV.ite (measurableSet_lt measurable_const (measurable_dloc_lampertiTotal α)) measurable_const

private theorem lintegral_clockJumpTail_damped (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x)
    (α : ℝ) (t : ℝ≥0) {K : (Iic t → ℝ) → ℝ≥0∞} (hK : Measurable K)
    (hK1 : ∀ p, K p ≤ 1) (j : ℕ) :
    (∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
      damping q j (clockDriverValue α x t (N4.driverPath hξ w)) *
        clockJumpTail α x q t (ζ w) (N4.driverPath hξ w) ∂μ) =
      ∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
        damping q j (clockDriverValue α x t (N4.driverPath hξ w)) *
          clockLiveMass α x q t (ζ w) (N4.driverPath hξ w) ∂μ := by
  let := hξ.isProbabilityMeasure
  let Z := N4.driverPath hξ
  let u := clockScale α x * t
  let Test (w : Ω) := K (fun s => cellProcess α x (ξ w) (ζ w) s.1)
  let v (n k : ℕ) (w : Ω) := ξ w (clockGrid n (k + 1))
  let L (n : ℕ) (w : Ω) := ∑' k, Test w * damping q j (v n k w) * gridTail α x q t n k (ζ w) (Z w)
  let R (n : ℕ) (w : Ω) := ∑' k, Test w * damping q j (v n k w) * gridMass α x q t n k (ζ w) (Z w)
  let Total (w : Ω) := driverJumpPowerSum q (ξ w) (ζ w) ⊤
  have hZ := N4.measurable_driverPath hξ
  have hTest : Measurable Test := hK.comp (measurable_pi_iff.mpr fun s : Iic t =>
    (measurable_dloc_cellProcess hx α s.1).comp (hξ.measurable_lifetime.prodMk hZ))
  have hWeight (n k : ℕ) : Measurable (fun w => Test w * damping q j (v n k w)) :=
    hTest.mul ((damping_continuous q j).measurable.comp (hξ.measurable _))
  have hGuard (n k : ℕ) : MeasurableSet {w | gridCrossing (-α) u n k (Z w) ∧
      (clockGrid n (k + 1) : ℝ≥0∞) < ζ w} :=
    (hZ (measurableSet_gridCrossing (-α) u n k)).inter
      (measurableSet_lt measurable_const hξ.measurable_lifetime)
  have hLterm (n k : ℕ) : Measurable (fun w => Test w * damping q j (v n k w) *
      gridTail α x q t n k (ζ w) (Z w)) :=
    (hWeight n k).mul ((measurable_driverJumpTail hξ q _).ite (hGuard n k) measurable_const)
  have hRterm (n k : ℕ) : Measurable (fun w => Test w * damping q j (v n k w) *
      gridMass α x q t n k (ζ w) (Z w)) :=
    (hWeight n k).mul (((measurable_const.mul (hξ.measurable _)).exp.ennreal_ofReal).ite
      (hGuard n k) measurable_const)
  have hEq (n : ℕ) : (∫⁻ w, L n w ∂μ) = ∫⁻ w, R n w ∂μ := by
    rw [lintegral_tsum (fun k => (hLterm n k).aemeasurable),
      lintegral_tsum (fun k => (hRterm n k).aemeasurable)]
    exact tsum_congr fun k => lintegral_grid hξ hq hneg hx α t hK n k j
  have hTfin : ∫⁻ w, Total w ∂μ ≠ ⊤ := by
    rw [lintegral_driverJumpPowerSum_top hξ hq hneg]
    exact ENNReal.one_ne_top
  have hTmeas : Measurable Total :=
    (measurable_driverJumpPowerSum q ⊤).comp (hξ.measurable_lifetime.prodMk hZ)
  have hdead (w : Ω) (h : ¬ (u : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)) (n k : ℕ) :
      ¬ (gridCrossing (-α) u n k (Z w) ∧ (clockGrid n (k + 1) : ℝ≥0∞) < ζ w) := by
    intro hg
    exact h (hg.1.2.trans ((clock_lt_lampertiTotal_iff (hξ.cadlag w) _).mpr hg.2))
  have hcollapse (w : Ω) (h : (u : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)) (n : ℕ) :
      let r := inverseClock (-α) (ξ w) u
      let k := ⌊r * ((n : ℝ≥0) + 1)⌋₊
      L n w = Test w * damping q j (v n k w) * gridTail α x q t n k (ζ w) (Z w) ∧
        R n w = Test w * damping q j (v n k w) * gridMass α x q t n k (ζ w) (Z w) := by
    dsimp only
    have hu := inverseClock_lt_lifetime (hξ.cadlag w) h
    constructor
    · apply tsum_eq_single
      intro b hb
      have hno : ¬ gridCrossing (-α) u n b (Z w) := fun hc =>
        hb ((gridCrossing_iff (f := Z w) hu n b).mp hc).symm
      simp [gridTail, hno, u]
    · apply tsum_eq_single
      intro b hb
      have hno : ¬ gridCrossing (-α) u n b (Z w) := fun hc =>
        hb ((gridCrossing_iff (f := Z w) hu n b).mp hc).symm
      simp [gridMass, hno, u]
  have hLbound (n : ℕ) : L n ≤ᵐ[μ] Total := by
    apply ae_of_all
    intro w
    by_cases hw : (u : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)
    · rw [(hcollapse w hw n).1]
      apply (mul_le_mul' (show Test w * damping q j _ ≤ 1 from
        mul_le_one' (hK1 _) (damping_le_one _ _ _)) le_rfl).trans
      simp only [one_mul, gridTail]
      split_ifs
      · exact driverJumpTail_le_top _ _ _ _
      · exact zero_le
    · have hz (k : ℕ) : gridTail α x q t n k (ζ w) (Z w) = 0 := ite_eq_right (hdead w hw n k)
      simp [L, hz]
  have hRbound (n : ℕ) : R n ≤ᵐ[μ] fun _ => ENNReal.ofReal ((j : ℝ) + 1) := by
    apply ae_of_all
    intro w
    by_cases hw : (u : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)
    · rw [(hcollapse w hw n).2]
      simp only [gridMass]
      split_ifs
      · rw [mul_assoc]
        exact ((mul_le_mul' (hK1 _) le_rfl).trans_eq (one_mul _)).trans
          (damping_mul_mass_le q j _)
      · simp
    · have hz (k : ℕ) : gridMass α x q t n k (ζ w) (Z w) = 0 := ite_eq_right (hdead w hw n k)
      simp [R, hz]
  have hlim : ∀ᵐ w ∂μ,
      Tendsto (fun n => L n w) atTop (𝓝 (Test w * damping q j (clockDriverValue α x t (Z w)) *
        clockJumpTail α x q t (ζ w) (Z w))) ∧
      Tendsto (fun n => R n w) atTop (𝓝 (Test w * damping q j (clockDriverValue α x t (Z w)) *
        clockLiveMass α x q t (ζ w) (Z w))) := by
    filter_upwards [ae_lt_top hTmeas hTfin] with w hfin
    by_cases hw : (u : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w)
    · let r := inverseClock (-α) (ξ w) u
      let k (n : ℕ) := ⌊r * ((n : ℝ≥0) + 1)⌋₊
      let a (n : ℕ) := clockGrid n (k n + 1)
      have ha := clockGrid_tendsto_right r
      have hc (n : ℕ) : gridCrossing (-α) u n (k n) (Z w) :=
        (gridCrossing_iff (f := Z w) (inverseClock_lt_lifetime (hξ.cadlag w) hw) n _).mpr rfl
      have hr : (r : ℝ≥0∞) < ζ w := by
        apply (clock_lt_lampertiTotal_iff (hξ.cadlag w) r).mp
        rw [clock_inverseClock (hξ.cadlag w) (inverseClock_lt_lifetime (hξ.cadlag w) hw)]
        exact hw
      have hl : ∀ᶠ n in atTop, (a n : ℝ≥0∞) < ζ w :=
        (ENNReal.continuous_coe.continuousAt.tendsto.comp
          (ha.mono_right nhdsWithin_le_nhds)).eventually (eventually_lt_nhds hr)
      have hv : Tendsto (fun n => ξ w (a n)) atTop (𝓝 (ξ w r)) :=
        ((hξ.cadlag w).isRightContinuous r).tendsto.comp ha
      have hd := (damping_continuous q j).continuousAt.tendsto.comp hv
      have hm : Tendsto (fun n => ENNReal.ofReal (Real.exp (q * ξ w (a n)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (q * ξ w r)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hv))
      have hjump := tendsto_driverJumpTail (ha.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)) hfin.ne
      have hd1 : damping q j (ξ w r) ≠ ⊤ := ENNReal.ofReal_ne_top
      have htestfin : Test w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hK1 _)
      have hmult : Tendsto (fun n => Test w * damping q j (ξ w (a n))) atTop
          (𝓝 (Test w * damping q j (ξ w r))) :=
        ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hd1) hd (Or.inr htestfin)
      have hwZ : (u : ℝ≥0∞) < lampertiTotal α (Z w).1 (ζ w) := hw
      have htfin : driverJumpTail q (ξ w) (ζ w) r ≠ ⊤ :=
        ne_top_of_le_ne_top hfin.ne (driverJumpTail_le_top _ _ _ _)
      constructor
      · rw [clockJumpTail, ite_eq_left hwZ]
        apply (ENNReal.Tendsto.mul hmult (Or.inr htfin) hjump
          (Or.inr (ENNReal.mul_ne_top htestfin hd1))).congr'
        filter_upwards [hl] with n hn
        rw [(hcollapse w hw n).1, gridTail, ite_eq_left ⟨hc n, hn⟩]
        rfl
      · rw [clockLiveMass, ite_eq_left hwZ]
        apply (ENNReal.Tendsto.mul hmult (Or.inr ENNReal.ofReal_ne_top) hm
          (Or.inr (ENNReal.mul_ne_top htestfin hd1))).congr'
        filter_upwards [hl] with n hn
        rw [(hcollapse w hw n).2, gridMass, ite_eq_left ⟨hc n, hn⟩]
        rfl
    · have hLz (n : ℕ) : L n w = 0 := by
        have hz (k : ℕ) : gridTail α x q t n k (ζ w) (Z w) = 0 := ite_eq_right (hdead w hw n k)
        simp [L, hz]
      have hRz (n : ℕ) : R n w = 0 := by
        have hz (k : ℕ) : gridMass α x q t n k (ζ w) (Z w) = 0 := ite_eq_right (hdead w hw n k)
        simp [R, hz]
      have hwZ : ¬ (u : ℝ≥0∞) < lampertiTotal α (Z w).1 (ζ w) := hw
      have hzL : clockJumpTail α x q t (ζ w) (Z w) = 0 := ite_eq_right hwZ
      have hzR : clockLiveMass α x q t (ζ w) (Z w) = 0 := ite_eq_right hwZ
      simp only [hLz, hRz, hzL, hzR, mul_zero]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have hLt := tendsto_lintegral_of_dominated_convergence Total
    (fun n => Measurable.tsum (hLterm n)) hLbound hTfin (hlim.mono fun _ h => h.1)
  have hRt := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => ENNReal.ofReal ((j : ℝ) + 1))
    (fun n => Measurable.tsum (hRterm n)) hRbound (by simp) (hlim.mono fun _ h => h.2)
  exact tendsto_nhds_unique_of_eventuallyEq hLt hRt (Eventually.of_forall hEq)

private theorem damping_mono (q v : ℝ) : Monotone (fun j => damping q j v) := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((i : ℝ) + 1) * Real.exp (q * v) ≤ ((j : ℝ) + 1) * Real.exp (q * v) :=
    mul_le_mul_of_nonneg_right (by gcongr) (Real.exp_pos _).le
  nlinarith [he]

/-- At the inverse Lamperti time, the future jump sum has the same integral as the
live mass against any measurable test of the physical-time prefix bounded by one. -/
theorem lintegral_clockJumpTail_mul_prefix (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x)
    (α : ℝ) (t : ℝ≥0) {K : (Iic t → ℝ) → ℝ≥0∞} (hK : Measurable K)
    (hK1 : ∀ p, K p ≤ 1) :
    (∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
        clockJumpTail α x q t (ζ w) (N4.driverPath hξ w) ∂μ) =
      ∫⁻ w, K (fun s => cellProcess α x (ξ w) (ζ w) s.1) *
          clockLiveMass α x q t (ζ w) (N4.driverPath hξ w) ∂μ := by
  let Z := N4.driverPath hξ
  let Test (w : Ω) := K (fun s => cellProcess α x (ξ w) (ζ w) s.1)
  let v (w : Ω) := clockDriverValue α x t (Z w)
  let F (w : Ω) := clockJumpTail α x q t (ζ w) (Z w)
  let G (w : Ω) := clockLiveMass α x q t (ζ w) (Z w)
  have hZ := N4.measurable_driverPath hξ
  have hpair := hξ.measurable_lifetime.prodMk hZ
  have hTest : Measurable Test := hK.comp (measurable_pi_iff.mpr fun s : Iic t =>
    (measurable_dloc_cellProcess hx α s.1).comp hpair)
  have hF : Measurable F := (measurable_clockJumpTail α x q t).comp hpair
  have hG : Measurable G := (measurable_clockLiveMass α x q t).comp hpair
  have hm (j : ℕ) : Measurable (fun w => Test w * damping q j (v w)) :=
    hTest.mul ((damping_continuous q j).measurable.comp
      ((measurable_clockDriverValue α x t).comp hZ))
  have hs (P : Ω → ℝ≥0∞) (hP : Measurable P) :
      (∫⁻ w, Test w * P w ∂μ) = ⨆ j, ∫⁻ w, Test w * damping q j (v w) * P w ∂μ := by
    have hmono : Monotone (fun j w => Test w * damping q j (v w) * P w) := by
      intro i j hij w
      dsimp
      gcongr
      exact damping_mono _ _ hij
    have hc := lintegral_iSup (μ := μ) (f := fun j w => Test w * damping q j (v w) * P w)
      (fun j => (hm j).mul hP) hmono
    rw [← hc]
    apply lintegral_congr
    intro w
    have he := iSup_eq_of_tendsto (damping_mono q (v w)) (damping_tendsto q (v w))
    rw [← ENNReal.iSup_mul (fun j => Test w * damping q j (v w)) (P w),
      ← ENNReal.mul_iSup (Test w) (fun j => damping q j (v w)), he, mul_one]
  change (∫⁻ w, Test w * F w ∂μ) = ∫⁻ w, Test w * G w ∂μ
  rw [hs F hF, hs G hG]
  exact iSup_congr fun j => lintegral_clockJumpTail_damped hξ hq hneg hx α t hK hK1 j

end GrowthFragmentationMartingales.N5
