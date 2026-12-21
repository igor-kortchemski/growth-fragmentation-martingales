/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RootCut
public import GrowthFragmentationMartingales.Proofs.P22.TerminalMoment

/-!
# A single cell at a subcritical power

For `q ≥ 0` with `κ(q) ≤ 0` (not necessarily a root), put `m(q) = 1 - κ(q) / Ψ(q) ∈ (0, 1]`, the
mean total daughter weight `E_1[∑_j |Δ_j|^q]` of a cell started from `1`. Restarting the cell at a
deterministic time `t` (the Markov property of `L32`), the future daughter weight has mean
`m(q) E_x[X(t)^q]`. Consequently `E_x[X(t)^q] ≤ x^q` and
`E_x[X(t)^q + ∑_{b_j ≤ t} |Δ_j|^q] ≤ x^q`: the supermartingale inequality of the single cell that
replaces the root identity of Proposition 2.2 in the population bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N2Shift N5 N6 N20

/-- The mean total daughter weight `1 - κ(q)/Ψ(q)` of a unit cell. -/
noncomputable def subMean (c : Characteristics) (q : ℝ) : ℝ :=
  1 - (c.kappa q).toReal / (c.Psi q).toReal

/-- Scalar facts at a subcritical power. -/
theorem subcritical_facts {c : Characteristics} {q : ℝ} (hk : c.kappa q ≤ 0)
    (hneg : c.levy (Iio 0) ≠ 0) :
    c.Psi q < 0 ∧ c.kappa q ≠ ⊤ ∧ 0 < subMean c q ∧ subMean c q ≤ 1 := by
  have hkt : c.kappa q ≠ ⊤ := ne_top_of_le_ne_top EReal.zero_ne_top hk
  have hψ := (psi_ne_top_iff c q).mpr (largeMoment_ne_top_of_kappa_ne_top hkt)
  have hn := negativeMoment_ne_top_of_kappa_ne_top hkt
  have hsum : (c.kappa q).toReal = (c.Psi q).toReal + (negativeMoment c q).toReal := by
    rw [Characteristics.kappa, ← negativeMoment_def, EReal.toReal_add hψ (psi_ne_bot c q)
      (by simpa using hn) (EReal.coe_ennreal_ne_bot _), EReal.toReal_coe_ennreal]
  have hkr : (c.kappa q).toReal ≤ 0 := by
    have h := EReal.toReal_le_toReal hk (kappa_ne_bot c q) EReal.zero_ne_top
    simpa using h
  have hnpos : 0 < (negativeMoment c q).toReal := by
    apply ENNReal.toReal_pos _ hn
    intro hz
    have hm : Measurable (fun z : ℝ => ENNReal.ofReal ((1 - Real.exp z) ^ q)) := by fun_prop
    have hae := (lintegral_eq_zero_iff hm).mp hz
    apply hneg
    have hempty : ∀ᵐ z ∂c.levy.restrict (Iio 0), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Iio] with z hzero hz
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_sub_exp_pos hz) q)))
        hzero
    rw [ae_iff] at hempty
    simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hempty
  have hψr : (c.Psi q).toReal < 0 := by linarith
  refine ⟨?_, hkt, ?_, ?_⟩
  · rw [← EReal.coe_toReal hψ (psi_ne_bot c q)]
    exact_mod_cast hψr
  · unfold subMean
    rw [sub_pos, div_lt_one_of_neg hψr]
    linarith
  · unfold subMean
    have h := div_nonneg_of_nonpos hkr hψr.le
    linarith

private theorem tsum_daughterBirthWeight_eq_jumpPowerSum' {α q x : ℝ} (hx : 0 < x)
    (hq : 0 ≤ q) (d : KilledDriver)
    (hfin : jumpPowerSum (cellProcess α x d.1.1 d.2) q ⊤ ≠ ⊤) :
    (∑' j, daughterBirthWeight α q x d j) = jumpPowerSum (cellProcess α x d.1.1 d.2) q ⊤ := by
  classical
  let X := cellProcess α x d.1.1 d.2
  calc
    _ = ∑' j : ℕ, if negJumpTime X j ≠ ⊤ then birthWeight q (negJumpSize X j) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : negJumpTime X j = ⊤
      · rw [ite_eq_right (not_not_intro hj)]
        have hnone : ¬ ∃ s, IsRankedNegJump X j s :=
          fun ⟨s, hs⟩ => ENNReal.coe_ne_top ((negJumpTime_of_rank hs).symm.trans hj)
        simp [daughterBirthWeight, X, negJumpSize, hnone, birthWeight]
      · simp [hj, daughterBirthWeight, X]
    _ = _ := by
      rw [N13.tsum_daughters_eq_driver d.1.2 hx hq hfin (fun _ z => birthWeight q z),
        jumpPowerSum_top_eq_driver d.1.2 hx, driverJumpPowerSum, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro s
      by_cases hs : (s.1 : ℝ≥0∞) < d.2
      · by_cases hj : PlanarMapsGrowthFragmentations.Xi.signedJump d.1.1 s.1 < 0
        · have hz := N2Shift.one_sub_exp_pos hj
          rw [ite_eq_left ⟨hs, hj⟩, ite_eq_left ⟨hs, le_top⟩, birthWeight,
            ite_eq_left (mul_pos (mul_pos hx (Real.exp_pos _)) hz), negativeMarkPower,
            ite_eq_left hj, Real.mul_rpow (mul_nonneg hx.le (Real.exp_pos _).le) hz.le,
            Real.mul_rpow hx.le (Real.exp_pos _).le,
            ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.le _)
              (Real.rpow_nonneg (Real.exp_pos _).le _)),
            ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), mul_assoc, ← Real.exp_mul, mul_comm _ q]
        · simp [hs, hj, negativeMarkPower]
      · simp [hs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The terminal jump power sum of a cell is almost surely finite at a subcritical power. -/
theorem ae_jumpPowerSum_ne_top_sub (hξ : IsDriver c ξ ζ μ) {α q x : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) :
    ∀ᵐ w ∂μ, jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ≠ ⊤ := by
  obtain ⟨hψ, hkt, -, -⟩ := subcritical_facts hk hneg
  have hcell := lintegral_cell_jumpPowerSum (α := α) hξ hq hneg hx
  rw [ite_eq_left ⟨hψ, hkt⟩] at hcell
  have he (w : Ω) := jumpPowerSum_top_eq_driver (α := α) (ζ := ζ w) (hξ.cadlag w) hx q
  have hm : Measurable (fun w => ENNReal.ofReal (x ^ q) * driverJumpPowerSum q (ξ w) (ζ w) ⊤) :=
    measurable_const.mul ((measurable_driverJumpPowerSum q ⊤).comp
      (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ)))
  have hint : (∫⁻ w, ENNReal.ofReal (x ^ q) * driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) ≠ ⊤ := by
    rw [← lintegral_congr he, hcell]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hm hint] with w hw
  rw [he w]
  exact hw.ne

/-- The mean total daughter weight of a cell started from `x` is `x^q m(q)`. -/
theorem lintegral_tsum_daughterBirthWeight_sub (hξ : IsDriver c ξ ζ μ) {α q x : ℝ}
    (hq : 0 ≤ q) (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) :
    (∫⁻ w, ∑' j, daughterBirthWeight α q x (N4.driverPath hξ w, ζ w) j ∂μ) =
      ENNReal.ofReal (x ^ q * subMean c q) := by
  obtain ⟨hψ, hkt, -, -⟩ := subcritical_facts hk hneg
  have hcell := lintegral_cell_jumpPowerSum (α := α) hξ hq hneg hx
  rw [ite_eq_left ⟨hψ, hkt⟩] at hcell
  rw [subMean, ← hcell]
  apply lintegral_congr_ae
  filter_upwards [ae_jumpPowerSum_ne_top_sub (α := α) hξ hq hk hneg hx] with w hw
  exact tsum_daughterBirthWeight_eq_jumpPowerSum' hx hq _ hw

/-- The daughter weights born up to time `t`. -/
noncomputable def pastDaughterMass (α x q : ℝ) (t : ℝ≥0) (d : KilledDriver) : ℝ≥0∞ :=
  ∑' j, if negJumpTime (motherPath α x d) j ≤ (t : ℝ≥0∞) then
    daughterBirthWeight α q x d j else 0

theorem measurable_pastDaughterMass (α x q : ℝ) (t : ℝ≥0) :
    Measurable (pastDaughterMass α x q t) := by
  apply Measurable.tsum
  intro j
  have hm := measurable_ranked_cellProcess (x := fun _ : KilledDriver => x)
    measurable_const measurable_fst measurable_snd α j
  exact ((measurable_birthWeight q).comp hm.2).ite (measurableSet_le hm.1 measurable_const)
    measurable_const

theorem past_add_future (α x q : ℝ) (t : ℝ≥0) (d : KilledDriver) :
    pastDaughterMass α x q t d + futureDaughterMass α x q t d =
      ∑' j, daughterBirthWeight α q x d j := by
  rw [pastDaughterMass, futureDaughterMass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro j
  by_cases h : negJumpTime (motherPath α x d) j ≤ (t : ℝ≥0∞)
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

set_option maxHeartbeats 800000 in
/-- Restarting at time `t`: the future daughter weight of a living cell has mean `m(q)` times
the mean of its current power. -/
theorem lintegral_live_future_sub (hξ : IsDriver c ξ ζ μ) {α q x : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, liveTest (fun _ => 1) (motherPath α x (N4.driverPath hξ w, ζ w) t) *
        futureDaughterMass α x q t (N4.driverPath hξ w, ζ w) ∂μ) =
      ENNReal.ofReal (subMean c q) *
        ∫⁻ w, birthWeight q (motherPath α x (N4.driverPath hξ w, ζ w) t) ∂μ := by
  classical
  let R (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  let X (d : KilledDriver) := motherPath α x d t
  let E := {w : Ω | 0 < X (R w)}
  have hR : Measurable R := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hX : Measurable X := measurable_motherEval α x t
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hX.comp hR)
  have h1 : (∫⁻ w, liveTest (fun _ => 1) (X (R w)) * futureDaughterMass α x q t (R w) ∂μ) =
      ∫⁻ w in E, futureDaughterMass α x q t (R w) ∂μ := by
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro w
    by_cases hw : 0 < X (R w)
    · simp [E, hw,liveTest]
    · simp [E, hw,liveTest]
  have h2 : (∫⁻ w, birthWeight q (X (R w)) ∂μ) =
      ∫⁻ w in E, ENNReal.ofReal (X (R w) ^ q) ∂μ := by
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro w
    by_cases hw : 0 < X (R w)
    · simp [E, hw,birthWeight]
    · simp [E, hw,birthWeight]
  change (∫⁻ w, liveTest (fun _ => 1) (X (R w)) * futureDaughterMass α x q t (R w) ∂μ) =
    ENNReal.ofReal (subMean c q) * ∫⁻ w, birthWeight q (X (R w)) ∂μ
  have hpow : Measurable (fun w => ENNReal.ofReal (X (R w) ^ q)) :=
    ((hX.comp hR).pow_const q).ennreal_ofReal
  rw [h1, h2, ← lintegral_const_mul _ hpow]
  let V (w : Ω) (s : Iic t) := motherPath α x (R w) s
  let J (p : ((Iic t → ℝ) × DLoc) × KilledDriver) :=
    ∑' j, daughterBirthWeight α q (p.1.1 ⟨t, le_rfl⟩) p.2 j
  have hJ : Measurable J := by
    have hs : Measurable (fun p : ((Iic t → ℝ) × DLoc) × KilledDriver => p.1.1 ⟨t, le_rfl⟩) :=
      measurable_fst.fst.eval
    exact Measurable.tsum fun j => (measurable_daughterBirthWeight α q).comp
      (hs.prodMk (measurable_snd.prodMk measurable_const))
  have hfin : ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x (R w)) q ⊤ ≠ ⊤ :=
    ae_jumpPowerSum_ne_top_sub (α := α) hξ hq hk hneg hx
  calc
    _ = ∫⁻ w in E, J ((V w, stoppedMother (α := α) hx t (R w)),
          motherRestartDriver α x t (R w)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hfin, ae_restrict_mem hE] with w hw he
      exact futureDaughterMass_eq_restart hx hq (R w) he hw
    _ = ∫⁻ w in E, ∫⁻ d, J ((V w, stoppedMother (α := α) hx t (R w)), d) ∂μ.map R ∂μ :=
      lintegral_motherRestartDriver_with_prefix hξ hx t J hJ
    _ = _ := by
      apply setLIntegral_congr_fun hE
      intro w hw
      have hW : Measurable (fun d : KilledDriver => ∑' j,
          daughterBirthWeight α q (X (R w)) d j) := Measurable.tsum fun j =>
        (measurable_daughterBirthWeight α q).comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      change (∫⁻ d, ∑' j, daughterBirthWeight α q (X (R w)) d j ∂μ.map R) = _
      rw [lintegral_map hW hR,
        lintegral_tsum_daughterBirthWeight_sub (α := α) hξ hq hk hneg (show 0 < X (R w) from hw),
        mul_comm, ENNReal.ofReal_mul (subcritical_facts hk hneg).2.2.1.le]

/-- The power of a single cell at a deterministic time has mean at most the initial power. -/
theorem lintegral_birthWeight_motherPath_le (hξ : IsDriver c ξ ζ μ) {α q x : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, birthWeight q (motherPath α x (N4.driverPath hξ w, ζ w) t) ∂μ) ≤
      ENNReal.ofReal (x ^ q) := by
  obtain ⟨-, -, hm0, -⟩ := subcritical_facts hk hneg
  have hm : ENNReal.ofReal (subMean c q) ≠ 0 := (ENNReal.ofReal_pos.mpr hm0).ne'
  refine (ENNReal.mul_le_mul_iff_right hm ENNReal.ofReal_ne_top).mp ?_
  rw [← lintegral_live_future_sub hξ hq hk hneg hx t, ← ENNReal.ofReal_mul hm0.le, mul_comm,
    ← lintegral_tsum_daughterBirthWeight_sub (α := α) hξ hq hk hneg hx]
  apply lintegral_mono
  intro w
  refine (mul_le_of_le_one_left' ?_).trans ?_
  · unfold liveTest
    split_ifs <;> simp
  · change futureDaughterMass α x q t (N4.driverPath hξ w, ζ w) ≤
      ∑' j, daughterBirthWeight α q x (N4.driverPath hξ w, ζ w) j
    rw [← past_add_future]
    exact le_add_self

/-- The supermartingale inequality of a single cell: the current power plus the daughter weights
already born have mean at most the initial power. -/
theorem lintegral_live_add_past_le (hξ : IsDriver c ξ ζ μ) {α q x : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, birthWeight q (motherPath α x (N4.driverPath hξ w, ζ w) t) +
      pastDaughterMass α x q t (N4.driverPath hξ w, ζ w) ∂μ) ≤ ENNReal.ofReal (x ^ q) := by
  obtain ⟨-, -, hm0, hm1⟩ := subcritical_facts hk hneg
  let R (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  have hR : Measurable R := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hX : Measurable (fun w => birthWeight q (motherPath α x (R w) t)) :=
    (measurable_birthWeight q).comp ((measurable_motherEval α x t).comp hR)
  have hP : Measurable (fun w => pastDaughterMass α x q t (R w)) :=
    (measurable_pastDaughterMass α x q t).comp hR
  have hF : Measurable (fun w => futureDaughterMass α x q t (R w)) :=
    (measurable_futureDaughterMass α x q t).comp hR
  have hLF : Measurable (fun w => liveTest (fun _ => 1) (motherPath α x (R w) t) *
      futureDaughterMass α x q t (R w)) :=
    ((measurable_liveTest measurable_const).comp ((measurable_motherEval α x t).comp hR)).mul hF
  set L := ∫⁻ w, birthWeight q (motherPath α x (R w) t) ∂μ with hLdef
  set P := ∫⁻ w, pastDaughterMass α x q t (R w) ∂μ with hPdef
  set F := ∫⁻ w, futureDaughterMass α x q t (R w) ∂μ with hFdef
  have hPF : P + F = ENNReal.ofReal (x ^ q * subMean c q) := by
    rw [hPdef, hFdef, ← lintegral_add_left hP,
      ← lintegral_tsum_daughterBirthWeight_sub (α := α) hξ hq hk hneg hx]
    exact lintegral_congr fun w => past_add_future α x q t (R w)
  have hLF' : ENNReal.ofReal (subMean c q) * L ≤ F := by
    rw [hLdef, ← lintegral_live_future_sub hξ hq hk hneg hx t]
    apply lintegral_mono
    intro w
    refine mul_le_of_le_one_left' ?_
    unfold liveTest
    split_ifs <;> simp
  have hLx : L ≤ ENNReal.ofReal (x ^ q) := lintegral_birthWeight_motherPath_le hξ hq hk hneg hx t
  have hLt : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLx
  have hPt : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPF ▸ le_self_add)
  have hFt : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPF ▸ le_add_self)
  change (∫⁻ w, birthWeight q (motherPath α x (R w) t) + pastDaughterMass α x q t (R w) ∂μ) ≤ _
  rw [lintegral_add_left hX, ← hLdef, ← hPdef]
  have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx.le q
  have hPF' : P.toReal + F.toReal = x ^ q * subMean c q := by
    have h := congrArg ENNReal.toReal hPF
    rwa [ENNReal.toReal_add hPt hFt, ENNReal.toReal_ofReal (mul_nonneg hxq hm0.le)] at h
  have hLF'' : subMean c q * L.toReal ≤ F.toReal := by
    have h := ENNReal.toReal_mono hFt hLF'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0.le] at h
  have hLx' : L.toReal ≤ x ^ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLx
    rwa [ENNReal.toReal_ofReal hxq] at h
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.mpr ⟨hLt, hPt⟩) hxq,
    ENNReal.toReal_add hLt hPt]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hLx')]

end GrowthFragmentationMartingales.N28
