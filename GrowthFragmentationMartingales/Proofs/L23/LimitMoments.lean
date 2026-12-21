/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.ReproductionMoment
public import GrowthFragmentationMartingales.Proofs.L23.Scaling
public import GrowthFragmentationMartingales.Proofs.L23.SumMomentRecurrence

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

open N5 N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private noncomputable def unitBirthMoment (α q : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w ^ r ∂μ

private noncomputable def arrayBirthSum (α q : ℝ) (n : ℕ) : DrivingArray → ℝ≥0∞ :=
  genBirthSum (ξ := fun (d : DrivingArray) u => (d u).1.1) (ζ := fun d u => (d u).2) α 1 q n

@[expose] noncomputable def daughterWeight (α q : ℝ) (j : ℕ) (d : KilledDriver) : ℝ≥0∞ :=
  sizeWeight q (negJumpSize (cellProcess α 1 d.1.1 d.2) j)

theorem measurable_daughterWeight (α q : ℝ) (j : ℕ) :
    Measurable (daughterWeight α q j) :=
  (measurable_sizeWeight q).comp
    (measurable_ranked_cellProcess measurable_const measurable_fst measurable_snd α j).2

private theorem daughterWeight_eq (h : IsCellDriving c ξ ζ μ) (α q : ℝ) (j : ℕ) (w : Ω) :
    daughterWeight α q j (drivingArray h w []) = birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] := rfl

private theorem sizeWeight_rpow {z q r : ℝ} (hr : 0 < r) :
    sizeWeight q z ^ r = sizeWeight (r * q) z := by
  by_cases hz : 0 < z
  · simp only [sizeWeight, hz, ite_true]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hz _), ← Real.rpow_mul hz.le, mul_comm q r]
  · simp [sizeWeight, hz, ENNReal.zero_rpow_of_pos hr]

private theorem ae_daughterWeight_sum_rpow (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂μ, (∑' j, daughterWeight α q j (drivingArray h w []) ^ r) =
      driverJumpPowerSum (r * q) (ξ w []) (ζ w []) ⊤ := by
  filter_upwards [ae_cell_jumpPowerSum_ne_top h hq hneg α 1] with w hw
  simp_rw [daughterWeight, sizeWeight_rpow hr]
  change (∑' j, sizeWeight (r * q) (negJumpSize (cellProcess α 1 (ξ w []) (ζ w [])) j)) = _
  have he := sum_ranked_weights (q := r * q) ((h.isDriver []).cadlag w) hq.1 (hw [])
  rw [show sizeWeight (r * q) 1 = 1 by simp [sizeWeight], one_mul] at he
  exact he

/-- The expected powers of the unit cell's daughter weights use the rescaled exponent. -/
theorem ae_sum_daughter_birthWeight_rpow (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂μ, (∑' j, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] ^ r) =
      driverJumpPowerSum (r * q) (ξ w []) (ζ w []) ⊤ := by
  simpa only [daughterWeight_eq] using ae_daughterWeight_sum_rpow h hq hneg α hr

private theorem ae_daughterWeight_sum (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) :
    ∀ᵐ w ∂μ, (∑' j, daughterWeight α q j (drivingArray h w [])) =
      driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ := by
  simpa only [ENNReal.rpow_one, one_mul] using
    ae_daughterWeight_sum_rpow h hq hneg α (r := 1) zero_lt_one

private theorem unitBirthMoment_recursion (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hq0 : 0 < q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) (n : ℕ)
    {r : ℝ} (hr : 1 < r) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤)
    {K : ℝ≥0∞} (hK : 1 ≤ K) (hsmall : 1 < r - 1 →
      unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q n (r - 1) ≤ K) :
    unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q (n + 1) r ≤
      ((1 + δ) ^ (r - 1) * (∫⁻ w, driverJumpPowerSum (r * q) (ξ w []) (ζ w []) ⊤ ∂μ)) *
          unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q n r +
      (1 + δ⁻¹) ^ (r - 1) * ((∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ^ r ∂μ) * K) := by
  let := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let ν := μ.map D
  let η := Measure.infinitePi (fun _ : ℕ => ν)
  let R (w : Ω) : KilledDriver × (ℕ → DrivingArray) := (D w [], fun j u => D w (u ++ [j]))
  let A (p : KilledDriver) (j : ℕ) := daughterWeight α q j p
  let G := arrayBirthSum α q n
  let F (z : KilledDriver × (ℕ → DrivingArray)) :=
    (∑' j, A z.1 j * G (z.2 j)) ^ r
  let m (s : ℝ) := unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q n s
  have hmD : Measurable D := measurable_drivingArray h
  have hmR₀ : Measurable (fun w => D w []) := (measurable_pi_apply _).comp hmD
  have hmR : Measurable R :=
    hmR₀.prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp hmD)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map D))
  have hmG : Measurable G := measurable_genBirthSum_array α 1 q n
  have hmF : Measurable F := (Measurable.tsum (fun j =>
    ((measurable_daughterWeight α q j).comp measurable_fst).mul
      (hmG.comp ((measurable_pi_apply j).comp measurable_snd)))).pow_const _
  have hmap : μ.map R = (μ.map (fun w => D w [])).prod η := map_root_daughterArrays h
  have he (w : Ω) : genBirthSum (ξ := ξ) (ζ := ζ) α 1 q (n + 1) w ^ r = F (R w) := by
    rw [genBirthSum_succ_eq_subtrees zero_le_one hq0 w (fun u => (h.isDriver u).cadlag w) n]
    rfl
  change (∫⁻ w, genBirthSum (ξ := ξ) (ζ := ζ) α 1 q (n + 1) w ^ r ∂μ) ≤ _
  simp_rw [he]
  rw [← lintegral_map hmF hmR, hmap, lintegral_prod _ hmF.aemeasurable]
  let b (j : ℕ) (z : ℕ → DrivingArray) := G (z j)
  have hb (j : ℕ) : Measurable (b j) := hmG.comp (measurable_pi_apply j)
  have hind : iIndepFun b η := iIndepFun_infinitePi (fun _ => hmG)
  have hmark (j : ℕ) (s : ℝ) : (∫⁻ z, b j z ^ s ∂η) = m s := by
    change (∫⁻ z : ℕ → DrivingArray, G (z j) ^ s ∂η) = _
    rw [← lintegral_map (hmG.pow_const s) (measurable_pi_apply j),
      show η.map (fun z => z j) = ν from Measure.infinitePi_map_eval _ j,
      lintegral_map (hmG.pow_const s) hmD]
    rfl
  have hmean (j : ℕ) : (∫⁻ z, b j z ∂η) = 1 := by
    simpa only [ENNReal.rpow_one, m, unitBirthMoment, lintegral_genBirthSum h hq hneg one_pos,
      Real.one_rpow, ENNReal.ofReal_one] using hmark j 1
  let Ξ (d : KilledDriver) :=
      (1 + δ) ^ (r - 1) * ((∑' j, A d j ^ r) * m r) +
        (1 + δ⁻¹) ^ (r - 1) * ((∑' j, A d j) ^ r * K)
  have hbound (d : KilledDriver) : (∫⁻ z, F (d, z) ∂η) ≤ Ξ d :=
    lintegral_rpow_indep_weighted_sum_le hb hind (A d) hδ hδ' hr hmean hK
      (fun j => (hmark j r).le) (fun hl j => (hmark j (r - 1)).trans_le (hsmall hl))
  refine (lintegral_mono hbound).trans_eq ?_
  have hsum : Measurable (fun d => ∑' j, A d j) := Measurable.tsum (measurable_daughterWeight α q)
  have hrpow : Measurable (fun d => ∑' j, A d j ^ r) :=
    Measurable.tsum (fun j => (measurable_daughterWeight α q j).pow_const _)
  have hmΞ : Measurable Ξ := ((hrpow.mul_const _).const_mul _).add
    (((hsum.pow_const _).mul_const _).const_mul _)
  rw [lintegral_map hmΞ hmR₀]
  change (∫⁻ w, Ξ (D w []) ∂μ) = _
  have h₁ := ae_daughterWeight_sum_rpow h hq hneg α (zero_lt_one.trans hr)
  have h₂ := ae_daughterWeight_sum h hq hneg α
  have hAe : (fun w => Ξ (D w [])) =ᵐ[μ] fun w =>
      (1 + δ) ^ (r - 1) * (driverJumpPowerSum (r * q) (ξ w []) (ζ w []) ⊤ * m r) +
        (1 + δ⁻¹) ^ (r - 1) * (driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ^ r * K) := by
    filter_upwards [h₁, h₂] with w hw₁ hw₂
    simp [Ξ, A, D, hw₁, hw₂]
  rw [lintegral_congr_ae hAe]
  have hJ (s : ℝ) : Measurable (fun w => driverJumpPowerSum s (ξ w []) (ζ w []) ⊤) :=
    (measurable_driverJumpPowerSum s ⊤).comp
      ((h.isDriver []).measurable_lifetime.prodMk (N4.measurable_driverPath (h.isDriver [])))
  rw [lintegral_add_left (((hJ (r * q)).mul_const _).const_mul _),
    lintegral_const_mul _ ((hJ (r * q)).mul_const _),
    lintegral_const_mul _ (((hJ q).pow_const _).mul_const _),
    lintegral_mul_const _ (hJ (r * q)), lintegral_mul_const _ ((hJ q).pow_const _), mul_assoc]

private theorem exists_small_perturbation {m : ℝ≥0∞} (hm : m < 1) (t : ℝ) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ (1 + δ) ^ t * m < 1 := by
  let f (z : ℝ≥0) : ℝ≥0∞ := (1 + (z : ℝ≥0∞)) ^ t * m
  have hc : Continuous f := (ENNReal.continuous_mul_const (hm.trans ENNReal.one_lt_top).ne).comp
    (ENNReal.continuous_rpow_const.comp (continuous_const.add ENNReal.continuous_coe))
  have hzero : f 0 < 1 := by simpa [f] using hm
  let : (𝓝[>] (0 : ℝ≥0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hleft : ∀ᶠ z in 𝓝[>] (0 : ℝ≥0), f z < 1 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  have hright : ∀ᶠ z in 𝓝[>] (0 : ℝ≥0), 0 < z := self_mem_nhdsWithin
  obtain ⟨z, hz, hz'⟩ := (hleft.and hright).exists
  exact ⟨z, (ENNReal.coe_pos.mpr hz').ne', ENNReal.coe_ne_top, hz⟩

private theorem exists_invariant_bound {A B : ℝ≥0∞} (hA : A < 1) (hB : B ≠ ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ 1 ≤ M ∧ A * M + B ≤ M := by
  have hAfin := (hA.trans ENNReal.one_lt_top).ne
  have ha : A.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hAfin ENNReal.one_ne_top).mpr hA
  let m := 1 + B.toReal / (1 - A.toReal)
  have hm : 1 ≤ m := le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg (sub_pos.mpr ha).le)
  refine ⟨ENNReal.ofReal m, ENNReal.ofReal_ne_top, ENNReal.one_le_ofReal.mpr hm, ?_⟩
  have hh : (1 - A.toReal) * (B.toReal / (1 - A.toReal)) = B.toReal :=
    mul_div_cancel₀ _ (sub_pos.mpr ha).ne'
  have he : A.toReal * m + B.toReal ≤ m := by dsimp [m]; nlinarith [hh, A.toReal_nonneg]
  rw [← ENNReal.ofReal_toReal hAfin, ← ENNReal.ofReal_toReal hB,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hm)) ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal he

private theorem unitBirthMoment_le_one (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q n r ≤ 1 := by
  let := (h.isDriver []).isProbabilityMeasure
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (measurable_genBirthSum h α 1 q n).aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hr (sub_nonneg.mpr hr') (add_sub_cancel r 1)
  simpa only [unitBirthMoment, ENNReal.one_rpow, mul_one, lintegral_const, measure_univ,
    lintegral_genBirthSum h hq hneg one_pos, Real.one_rpow, ENNReal.ofReal_one] using hh

private theorem lintegral_driverJumpPowerSum_rpow_lt_top (h : IsDriver c
    (fun w => ξ w []) (fun w => ζ w []) μ) {m p : ℝ} (hm : c.IsLowerRoot m p)
    (had : c.IsAdmissible p) {r : ℝ} (hr : 0 < r) (hr' : r ≤ p / m) :
    (∫⁻ w, driverJumpPowerSum m (ξ w []) (ζ w []) ⊤ ^ r ∂μ) < ⊤ := by
  let := h.isProbabilityMeasure
  have hp := lintegral_driverJumpPowerSum_critical_lt_top h hm had
  have hb (x : ℝ≥0∞) : x ^ r ≤ 1 + x ^ (p / m) := by
    rcases le_total x 1 with h | h
    · exact (ENNReal.rpow_le_one h hr.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hr').trans le_add_self
  refine (lintegral_mono fun w => hb _).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hp⟩

/-- All moments strictly below the Cramér ratio are bounded uniformly in generation. -/
theorem exists_uniform_unit_birth_moment_bound (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < p / q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ n : ℕ, (∫⁻ w, genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w ^ r ∂μ) ≤ K := by
  let := (h.isDriver []).isProbabilityMeasure
  let m := unitBirthMoment (ξ := ξ) (ζ := ζ) (μ := μ) α q
  have hq : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  change ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ 1 ≤ K ∧ ∀ n, m n r ≤ K
  suffices hh : ∀ N : ℕ, ∀ s : ℝ, 0 < s → s < p / q → s ≤ N →
      ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ 1 ≤ K ∧ ∀ n, m n s ≤ K by
    exact hh ⌈r⌉₊ r hr hr' (Nat.le_ceil r)
  intro N
  induction N with
  | zero =>
    intro s hs _ hN
    exact ((not_lt_of_ge (by simpa using hN)) hs).elim
  | succ N ih =>
    intro s hs hs' hN
    by_cases hsmall : s ≤ 1
    · exact ⟨1, ENNReal.one_ne_top, le_rfl,
        fun n => unitBirthMoment_le_one h hq had.1 α n hs.le hsmall⟩
    · have hbig : 1 < s := lt_of_not_ge hsmall
      have ht : 0 < s - 1 := sub_pos.mpr hbig
      have hN' : s - 1 ≤ (N : ℝ) := by push_cast at hN; linarith
      obtain ⟨K, hKfin, hK, hKm⟩ := ih (s - 1) ht (by linarith) hN'
      let U := ∫⁻ w, driverJumpPowerSum (s * q) (ξ w []) (ζ w []) ⊤ ∂μ
      have hU : U < 1 := lintegral_driverJumpPowerSum_lt_one (h.isDriver []) had hm
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right hbig hm.1)
        ((lt_div_iff₀ hm.1).mp hs')
      obtain ⟨δ, hδ, hδ', hcontract⟩ := exists_small_perturbation hU (s - 1)
      let A := (1 + δ) ^ (s - 1) * U
      let J := ∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ^ s ∂μ
      let B := (1 + δ⁻¹) ^ (s - 1) * (J * K)
      have hJ : J ≠ ⊤ :=
        (lintegral_driverJumpPowerSum_rpow_lt_top (h.isDriver []) hm had hs hs'.le).ne
      have hB : B ≠ ⊤ := ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg ht.le
          (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ⟩)).ne
        (ENNReal.mul_ne_top hJ hKfin)
      obtain ⟨M, hMfin, hM, hstep⟩ := exists_invariant_bound (A := A) (B := B) hcontract hB
      refine ⟨M, hMfin, hM, fun n => ?_⟩
      induction n with
      | zero => simpa [m, unitBirthMoment, genBirthSum_zero α one_pos] using hM
      | succ n ih =>
        exact (unitBirthMoment_recursion h hq hm.1 had.1 α n hbig hδ hδ' hK
          (fun _ => hKm n)).trans ((add_le_add (mul_le_mul_right ih A) le_rfl).trans hstep)

/-- Fatou transfers the uniform bounds to the frozen limit of the system started from one. -/
theorem lintegral_unit_genLimit_rpow_lt_top (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < p / q) :
    (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ^ r ∂μ) < ⊤ := by
  obtain ⟨K, hK, _, hbound⟩ := exists_uniform_unit_birth_moment_bound h hm had α hr hr'
  have he : (fun w => genLimit α 1 (ξ w) (ζ w) q ^ r) =ᵐ[μ]
      fun w => liminf (fun n => genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w ^ r) atTop := by
    filter_upwards [ae_tendsto_genSum_genLimit h ⟨hm.1.le, hm.2.2.1⟩ had.1 α one_pos,
      ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α 1 q n)] with w hw he
    have hh : Tendsto (fun n => genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w ^ r) atTop
        (𝓝 (genLimit α 1 (ξ w) (ζ w) q ^ r)) := by
      simp_rw [← he]
      exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hw.2
    exact hh.liminf_eq.symm
  rw [lintegral_congr_ae he]
  exact ((lintegral_liminf_le (fun n => (measurable_genBirthSum h α 1 q n).pow_const r)).trans
    (liminf_le_of_frequently_le (Frequently.of_forall hbound))).trans_lt hK.lt_top

/-- The uniform moment bound above order one preserves the unit mean in the limit. -/
theorem lintegral_unit_genLimit_eq_one (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ∂μ) = 1 := by
  let := (h.isDriver []).isProbabilityMeasure
  have hp : 1 < p / q := (lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1)
  obtain ⟨r, hr, hr'⟩ := exists_between hp
  obtain ⟨M, hM, _, hbound⟩ :=
    exists_uniform_unit_birth_moment_bound h hm had α (zero_lt_one.trans hr) hr'
  let G := genBirthSum (ξ := ξ) (ζ := ζ) α 1 q
  let W (w : Ω) := genLimit α 1 (ξ w) (ζ w) q
  have hroot : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  have hG (n : ℕ) : Measurable (G n) := measurable_genBirthSum h α 1 q n
  have hmean (n : ℕ) : (∫⁻ w, G n w ∂μ) = 1 := by
    simpa [G] using lintegral_genBirthSum h hroot had.1 one_pos α n
  have hW : (∫⁻ w, W w ∂μ) ≤ 1 := by
    simpa [W] using lintegral_genLimit_le h hroot had.1 one_pos α
  have hconv : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop (𝓝 (W w)) := by
    filter_upwards [ae_tendsto_genSum_genLimit h hroot had.1 α one_pos,
      ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α 1 q n)] with w hw he
    simpa only [G, W, ← he] using hw.2
  refine le_antisymm hW (ENNReal.le_of_forall_pos_le_add ?_)
  intro ε hε _
  let b : ℝ≥0∞ := (ε : ℝ≥0∞) / (M + 1)
  have hM1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hM, ENNReal.one_ne_top⟩
  have hM0 : M + 1 ≠ 0 := by simp
  have hb0 : b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(ENNReal.coe_pos.mpr hε).ne', hM1⟩
  have hbfin : b ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hM0
  have hbM : b * M ≤ ε := by
    calc
      _ ≤ b * (M + 1) := mul_le_mul_right le_self_add _
      _ = ε := ENNReal.div_mul_cancel hM0 hM1
  let L : ℝ≥0∞ := b⁻¹ ^ (r - 1)⁻¹
  have hL : L ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
      (ENNReal.inv_ne_top.mpr hb0)).ne
  have hlpower : L ^ (r - 1) = b⁻¹ := by
    change (b⁻¹ ^ (r - 1)⁻¹) ^ (r - 1) = b⁻¹
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (sub_pos.mpr hr).ne', ENNReal.rpow_one]
  have hpoint (x : ℝ≥0∞) : x ≤ min x L + b * x ^ r := by
    rcases le_total x L with hx | hx
    · rw [min_eq_left hx]
      exact le_self_add
    · have h1 : 1 ≤ b * x ^ (r - 1) := by
        calc
          _ = b * b⁻¹ := (ENNReal.mul_inv_cancel hb0 hbfin).symm
          _ = b * L ^ (r - 1) := by rw [hlpower]
          _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hr.le)) _
      have hxpow : x * x ^ (r - 1) = x ^ r := by
        calc
          _ = x ^ (1 : ℝ) * x ^ (r - 1) := by rw [ENNReal.rpow_one]
          _ = _ := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hr.le),
              show (1 : ℝ) + (r - 1) = r by ring]
      calc
        x = x * 1 := (mul_one _).symm
        _ ≤ x * (b * x ^ (r - 1)) := mul_le_mul_right h1 _
        _ = b * x ^ r := by rw [mul_left_comm, hxpow]
        _ ≤ _ := le_add_self
  have hle (n : ℕ) : 1 ≤ (∫⁻ w, min (G n w) L ∂μ) + (ε : ℝ≥0∞) := by
    rw [← hmean n]
    refine (lintegral_mono fun w => hpoint (G n w)).trans ?_
    rw [lintegral_add_left ((hG n).min measurable_const),
      lintegral_const_mul _ ((hG n).pow_const _)]
    exact add_le_add le_rfl ((mul_le_mul_right (hbound n) b).trans hbM)
  have hh := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => L)
    (fun n => (hG n).min measurable_const) (fun n => ae_of_all _ (fun w => min_le_right (G n w) L))
    (by simpa using hL)
    (hconv.mono (fun _ hw => hw.min tendsto_const_nhds))
  have hlim : 1 ≤ (∫⁻ w, min (W w) L ∂μ) + (ε : ℝ≥0∞) :=
    ge_of_tendsto (hh.add tendsto_const_nhds) (Eventually.of_forall hle)
  exact hlim.trans (add_le_add (lintegral_mono fun _ => min_le_left _ _) le_rfl)

noncomputable def arrayBirthLimit (α q : ℝ) (d : DrivingArray) : ℝ≥0∞ :=
  liminf (fun n => arrayBirthSum α q (n + 1) d) atTop

theorem measurable_arrayBirthLimit (α q : ℝ) : Measurable (arrayBirthLimit α q) :=
  Measurable.liminf (fun n => measurable_genBirthSum_array α 1 q (n + 1))

theorem ae_arrayBirthLimit_eq_genLimit (h : IsCellDriving c ξ ζ μ) (α q : ℝ) :
    (fun w => arrayBirthLimit α q (drivingArray h w)) =ᵐ[μ]
      fun w => genLimit α 1 (ξ w) (ζ w) q := by
  filter_upwards [ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α 1 q (n + 1))] with w hw
  change (liminf (fun n => genBirthSum (ξ := ξ) (ζ := ζ) α 1 q (n + 1) w) atTop) =
    liminf (fun n => genSum α 1 (ξ w) (ζ w) q (n + 1)) atTop
  simp_rw [← hw]

/-- At the lower Cramér root, the limit at unit initial size equals the weighted sum of the
unit limits in the daughter subtrees. The weights are the Eve's daughter birth weights. -/
theorem ae_genLimit_eq_weighted_subtree_limits (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    ∀ᵐ w ∂μ, genLimit α 1 (ξ w) (ζ w) q =
      ∑' j : ℕ, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] *
        genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q := by
  let := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let A (d : KilledDriver) (j : ℕ) := daughterWeight α q j d
  let B := arrayBirthLimit α q
  let W (w : Ω) := genLimit α 1 (ξ w) (ζ w) q
  let Wj (j : ℕ) (w : Ω) := genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q
  let S (w : Ω) := ∑' j, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * Wj j w
  have hroot : c.IsRoot q := ⟨hm.1.le, hm.2.2.1⟩
  have hWm (h' : IsCellDriving c ξ ζ μ) : AEMeasurable W μ :=
    ((measurable_arrayBirthLimit α q).comp (measurable_drivingArray h')).aemeasurable.congr
      (ae_arrayBirthLimit_eq_genLimit h' α q)
  have hMeasWj (j : ℕ) : AEMeasurable (Wj j) μ :=
    ((measurable_arrayBirthLimit α q).comp (measurable_drivingArray (isCellDriving_subtree h [j]))).aemeasurable.congr
      (ae_arrayBirthLimit_eq_genLimit (isCellDriving_subtree h [j]) α q)
  have hwconv := ae_tendsto_genSum_genLimit h hroot had.1 α one_pos
  have hjconv (j : ℕ) := ae_tendsto_genSum_genLimit (isCellDriving_subtree h [j]) hroot had.1 α one_pos
  have hle : S ≤ᵐ[μ] W := by
    filter_upwards [hwconv, ae_all_iff.mpr hjconv,
      ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α 1 q n),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun n =>
        ae_genSum_eq_genBirthSum (isCellDriving_subtree h [j]) α 1 q n))] with w hw hws he hes
    change (∑' j, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * Wj j w) ≤ W w
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hZ : Tendsto (fun n => genBirthSum (ξ := ξ) (ζ := ζ) α 1 q (n + 1) w) atTop
        (𝓝 (W w)) := by
      simp_rw [← he]
      exact hw.2.comp (tendsto_add_atTop_nat 1)
    have hterm (j : ℕ) : Tendsto
        (fun n => birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] *
          genBirthSum (ξ := fun w u => ξ w (u ++ [j])) (ζ := fun w u => ζ w (u ++ [j])) α 1 q n w)
        atTop (𝓝 (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * Wj j w)) := by
      have ha : birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] ≠ ⊤ := by
        unfold birthWeight sizeWeight
        split_ifs <;> simp
      simp_rw [← hes j]
      exact (ENNReal.continuous_const_mul ha).continuousAt.tendsto.comp (hws j).2
    have hsum := tendsto_finsetSum s (fun j _ => hterm j)
    refine le_of_tendsto_of_tendsto hsum hZ (Eventually.of_forall fun n => ?_)
    change (∑ j ∈ s, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] *
      genBirthSum (ξ := fun w u => ξ w (u ++ [j])) (ζ := fun w u => ζ w (u ++ [j])) α 1 q n w) ≤
        genBirthSum (ξ := ξ) (ζ := ζ) α 1 q (n + 1) w
    rw [genBirthSum_succ_eq_subtrees zero_le_one hm.1 w (fun u => (h.isDriver u).cadlag w)]
    exact ENNReal.sum_le_tsum s
  have hS : (∫⁻ w, S w ∂μ) = 1 := by
    let ν := μ.map D
    let η := Measure.infinitePi (fun _ : ℕ => ν)
    let R (w : Ω) : KilledDriver × (ℕ → DrivingArray) := (D w [], fun j u => D w (u ++ [j]))
    let F (z : KilledDriver × (ℕ → DrivingArray)) := ∑' j, A z.1 j * B (z.2 j)
    have hmD : Measurable D := measurable_drivingArray h
    let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map D))
    have hmR₀ : Measurable (fun w => D w []) := (measurable_pi_apply _).comp hmD
    have hmR : Measurable R := hmR₀.prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp hmD)
    have hmB : Measurable B := measurable_arrayBirthLimit α q
    have hmF : Measurable F := Measurable.tsum (fun j =>
      ((measurable_daughterWeight α q j).comp measurable_fst).mul
        (hmB.comp ((measurable_pi_apply j).comp measurable_snd)))
    have he : S =ᵐ[μ] fun w => F (R w) := by
      filter_upwards [ae_all_iff.mpr (fun j => ae_arrayBirthLimit_eq_genLimit
        (isCellDriving_subtree h [j]) α q)] with w hw
      exact tsum_congr fun j => congrArg (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * ·) (hw j).symm
    rw [lintegral_congr_ae he, ← lintegral_map hmF hmR,
      show μ.map R = (μ.map (fun w => D w [])).prod η from map_root_daughterArrays h,
      lintegral_prod _ hmF.aemeasurable]
    have hBi (j : ℕ) : (∫⁻ z : ℕ → DrivingArray, B (z j) ∂η) = 1 := by
      rw [← lintegral_map hmB (measurable_pi_apply j),
        show η.map (fun z => z j) = ν from Measure.infinitePi_map_eval _ j, lintegral_map hmB hmD]
      exact (lintegral_congr_ae (ae_arrayBirthLimit_eq_genLimit h α q)).trans
        (lintegral_unit_genLimit_eq_one h hm had α)
    have hFi (d : KilledDriver) : (∫⁻ z, F (d, z) ∂η) = ∑' j, A d j := by
      change (∫⁻ z, ∑' j, A d j * B (z j) ∂η) = _
      rw [lintegral_tsum (f := fun j (z : ℕ → DrivingArray) => A d j * B (z j))
        (fun j => ((hmB.comp (measurable_pi_apply j)).const_mul (A d j)).aemeasurable)]
      have ht (j : ℕ) : (∫⁻ z : ℕ → DrivingArray, A d j * B (z j) ∂η) = A d j := by
        have hme : Measurable (fun z : ℕ → DrivingArray => B (z j)) :=
          hmB.comp (measurable_pi_apply j)
        rw [lintegral_const_mul _ hme, hBi, mul_one]
      exact tsum_congr ht
    simp_rw [hFi]
    rw [lintegral_map (Measurable.tsum (measurable_daughterWeight α q)) hmR₀]
    exact (lintegral_congr_ae (ae_daughterWeight_sum h hroot had.1 α)).trans
      (lintegral_driverJumpPowerSum_top (h.isDriver []) hroot had.1)
  have he := ae_eq_of_ae_le_of_lintegral_le hle (by rw [hS]; exact ENNReal.one_ne_top)
    (hWm h) (by rw [hS]; exact (lintegral_unit_genLimit_eq_one h hm had α).le)
  exact he.symm

/-- All positive moments of the intrinsic limit below the Cramér ratio are finite. -/
theorem lintegral_genLimit_rpow_lt_top (h : IsCellDriving c ξ ζ μ)
    {q p x : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (hx : 0 < x)
    (α : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < p / q) :
    (∫⁻ w, genLimit α x (ξ w) (ζ w) q ^ r ∂μ) < ⊤ := by
  have he := ae_genLimit_eq_size_mul h ⟨hm.1.le, hm.2.2.1⟩ had.1 hm.1 hx α
  rw [lintegral_congr_ae (he.mono (fun _ hw => congrArg (· ^ r) hw))]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  have hfin := ENNReal.rpow_lt_top_of_nonneg hr.le ENNReal.ofReal_ne_top
    (x := ENNReal.ofReal (x ^ q))
  rw [lintegral_const_mul' _ _ hfin.ne]
  exact ENNReal.mul_lt_top hfin (lintegral_unit_genLimit_rpow_lt_top h hm had α hr hr')

/-- The unit subtree limits are independent copies of the unit limit, jointly independent
of the Eve's entire driver and lifetime. -/
theorem map_root_subtreeLimits (h : IsCellDriving c ξ ζ μ) (α q : ℝ) :
    μ.map (fun w => (drivingArray h w [], fun j : ℕ =>
      genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q)) =
      (μ.map (fun w => drivingArray h w [])).prod
        (Measure.infinitePi fun _ : ℕ => μ.map (fun w => genLimit α 1 (ξ w) (ζ w) q)) := by
  let := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let B := arrayBirthLimit α q
  let ν := μ.map D
  let R (w : Ω) : KilledDriver × (ℕ → DrivingArray) := (D w [], fun j u => D w (u ++ [j]))
  let J (d : ℕ → DrivingArray) (j : ℕ) := B (d j)
  have hmD : Measurable D := measurable_drivingArray h
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map D))
  have hmR₀ : Measurable (fun w => D w []) := (measurable_pi_apply _).comp hmD
  have hmR : Measurable R := hmR₀.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp hmD)
  have hmB : Measurable B := measurable_arrayBirthLimit α q
  have hmJ : Measurable J := measurable_pi_iff.mpr fun j => hmB.comp (measurable_pi_apply j)
  have he : (Prod.map id J) ∘ R =ᵐ[μ] (fun w => (D w [], fun j : ℕ =>
      genLimit α 1 (fun u => ξ w (u ++ [j])) (fun u => ζ w (u ++ [j])) q)) := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_arrayBirthLimit_eq_genLimit
      (isCellDriving_subtree h [j]) α q)] with w hw
    exact Prod.ext rfl (funext hw)
  rw [← Measure.map_congr he, ← Measure.map_map (measurable_id.prodMap hmJ) hmR,
    show μ.map R = (μ.map (fun w => D w [])).prod (Measure.infinitePi (fun _ : ℕ => ν)) from
      map_root_daughterArrays h,
    ← Measure.map_prod_map _ _ measurable_id hmJ, Measure.map_id]
  have hJ : (Measure.infinitePi (fun _ : ℕ => ν)).map J =
      Measure.infinitePi (fun _ : ℕ => ν.map B) :=
    Measure.infinitePi_map_pi _ (fun _ => hmB)
  rw [hJ, show ν.map B = μ.map (fun w => genLimit α 1 (ξ w) (ζ w) q) from
    (Measure.map_map hmB hmD).trans (Measure.map_congr (ae_arrayBirthLimit_eq_genLimit h α q))]

end GrowthFragmentationMartingales.N19
