/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.GenerationLifetime
public import GrowthFragmentationMartingales.Proofs.S42.SubcriticalGeneration
public import GrowthFragmentationMartingales.Proofs.L23.ExponentialFunctional

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The lifetime clock at unit mass, as a measurable function of a killed driver. -/
noncomputable def lifetimeMomentTest (α p : ℝ) (d : KilledDriver) : ℝ≥0∞ :=
  lampertiTotal α d.1.1 d.2 ^ p

theorem measurable_lifetimeMomentTest (α p : ℝ) : Measurable (lifetimeMomentTest α p) :=
  ((measurable_dloc_lampertiTotal α).comp measurable_swap).pow_const p

/-- Each generational supremum has its moment bounded by the unit-cell
moment times the expected birth weight of that generation. -/
theorem lintegral_generationLifetime_rpow_le (h : IsCellDriving c ξ ζ μ) {α q p : ℝ}
    (hα : α < 0) (hp : 0 < p) (hqp : p * (-α) = q)
    (hk : c.kappa q ≤ 0) (hn : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫⁻ w, generationLifetime α x (ξ w) (ζ w) n ^ p ∂μ) ≤
      (birthWeight q x * ENNReal.ofReal (subMean c q) ^ n) *
        ∫⁻ w, lampertiTotal α (ξ w []) (ζ w []) ^ p ∂μ := by
  let U := {u : Ulam // u.length = n}
  let W (w : Ω) (u : U) := initialSize α x (ξ w) (ζ w) u.1
  let A (w : Ω) (u : U) := birthWeight q (W w u)
  let C := ∫⁻ w, lampertiTotal α (ξ w []) (ζ w []) ^ p ∂μ
  let J := lifetimeMomentTest α p
  have hJ : Measurable J := measurable_lifetimeMomentTest α p
  let F (z : ℝ × KilledDriver) := birthWeight q z.1 * J z.2
  have hF : Measurable F :=
    ((measurable_birthWeight q).comp measurable_fst).mul (hJ.comp measurable_snd)
  have hq : 0 < q := hqp ▸ mul_pos hp (neg_pos.mpr hα)
  have hsize (w : Ω) (u : U) : 0 ≤ W w u := by
    obtain ⟨v, hv⟩ := u
    cases v with
    | nil => exact hx
    | cons j v =>
      change 0 ≤ negJumpSize (cell α x (ξ w) (ζ w) v) j
      by_cases he : ∃ t, IsRankedNegJump (cell α x (ξ w) (ζ w) v) j t
      · obtain ⟨t, ht⟩ := he
        rw [negJumpSize_of_rank ht]
        exact ht.1.le
      · rw [negJumpSize, ite_eq_right he]
  have hpow (w : Ω) (u : U) :
      cellLifetime α (W w u) (ξ w u.1) (ζ w u.1) ^ p = F (W w u, drivingArray h w u.1) := by
    rw [cellLifetime, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    change (ENNReal.ofReal (W w u ^ (-α))) ^ p * J (drivingArray h w u.1) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hsize w u) _) hp.le,
      ← Real.rpow_mul (hsize w u), mul_comm (-α) p, hqp]
    by_cases hw : 0 < W w u
    · rw [show F (W w u, drivingArray h w u.1) = birthWeight q (W w u) * J (drivingArray h w u.1) from rfl,
        birthWeight, ite_eq_left hw]
    · have ho : W w u = 0 := (not_lt.mp hw).antisymm (hsize w u)
      simp [F, ho, birthWeight, Real.zero_rpow hq.ne']
  have hW (u : U) : Measurable[previousFiltration h u.1.length, inferInstance] (fun w => W w u) :=
    measurable_initialSize_previousFiltration h α x u.1 le_rfl
  have hWm (u : U) : Measurable (fun w => W w u) := (hW u).mono ((previousFiltration h).le _) le_rfl
  have hA (u : U) : Measurable (fun w => A w u) := (measurable_birthWeight q).comp (hWm u)
  have hD (u : U) : Measurable (fun w => drivingArray h w u.1) := (measurable_drivingArray h).eval
  have hF' (u : U) : Measurable (fun w => F (W w u, drivingArray h w u.1)) :=
    hF.comp ((hWm u).prodMk (hD u))
  have hJlaw (u : U) : (∫⁻ w, J (drivingArray h w u.1) ∂μ) = C := by
    rw [← lintegral_map hJ (hD u), show μ.map (fun w => drivingArray h w u.1) =
      μ.map (fun w => drivingArray h w []) from killedDriverLaw_eq (h.isDriver u.1) (h.isDriver [])]
    exact lintegral_map hJ ((measurable_drivingArray h).eval)
  calc
    _ ≤ ∫⁻ w, ∑' u : U, F (W w u, drivingArray h w u.1) ∂μ := by
      apply lintegral_mono
      intro w
      apply (ENNReal.le_rpow_inv_iff hp).mp
      unfold generationLifetime
      apply iSup_le
      intro u
      exact (ENNReal.le_rpow_inv_iff hp).mpr ((hpow w u).le.trans (ENNReal.le_tsum (f := fun u : U => F (W w u, drivingArray h w u.1)) u))
    _ = ∑' u : U, ∫⁻ w, F (W w u, drivingArray h w u.1) ∂μ :=
      lintegral_tsum (fun u => (hF' u).aemeasurable)
    _ = ∑' u : U, (∫⁻ w, A w u ∂μ) * C := by
      apply tsum_congr
      intro u
      rw [lintegral_previous_cellDriver h u.1 (hW u) hF]
      have he (w : Ω) : (∫⁻ w', F (W w u, drivingArray h w' u.1) ∂μ) = A w u * C := by
        change (∫⁻ w', A w u * J (drivingArray h w' u.1) ∂μ) = _
        have hJu : Measurable (fun w => J (drivingArray h w u.1)) := hJ.comp (hD u)
        rw [lintegral_const_mul _ hJu, hJlaw u]
      simp_rw [he]
      exact lintegral_mul_const _ (hA u)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← lintegral_tsum (fun u => (hA u).aemeasurable)]
      exact congrArg (· * C) (lintegral_genBirthSum_sub (α := α) h hq.le hk hn x n)

/-- Positive powers commute with suprema of nonnegative extended reals. -/
theorem iSup_rpow_pos {I : Type*} (a : I → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, a i ^ p := by
  refine le_antisymm ?_ (iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup a i) hp.le)
  exact (ENNReal.le_rpow_inv_iff hp).mp (iSup_le fun i =>
    (ENNReal.le_rpow_inv_iff hp).mpr (le_iSup (fun i => a i ^ p) i))

/-- A nonnegative series with geometric bounds on its individual moments
has a finite moment of the same order. -/
theorem lintegral_tsum_rpow_lt_top_of_geometric {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {f : ℕ → A → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {p : ℝ} (hp : 0 < p)
    {C r : ℝ≥0∞} (hC : C ≠ ⊤) (hr : r < 1)
    (hgeo : ∀ n, (∫⁻ w, f n w ^ p ∂ν) ≤ C * r ^ n) :
    (∫⁻ w, (∑' n, f n w) ^ p ∂ν) < ⊤ := by
  let S (n : ℕ) (w : A) := ∑ i ∈ Finset.range n, f i w
  have hS (n : ℕ) : Measurable (S n) := Finset.measurable_fun_sum _ (fun i _ => hf i)
  have hmon (w : A) : Monotone (fun n => S n w) := monotone_nat_of_le_succ (fun n => by
    change ∑ i ∈ Finset.range n, f i w ≤ ∑ i ∈ Finset.range (n + 1), f i w
    rw [Finset.sum_range_succ]
    exact le_self_add)
  let M (n : ℕ) := ∫⁻ w, S n w ^ p ∂ν
  have hM : Monotone M := fun _ _ hle => lintegral_mono fun w =>
    ENNReal.rpow_le_rpow (hmon w hle) hp.le
  have hlimit : (∫⁻ w, (∑' n, f n w) ^ p ∂ν) = ⨆ n, M n := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    change (∫⁻ w, (⨆ n, S n w) ^ p ∂ν) = _
    simp_rw [iSup_rpow_pos _ hp]
    exact lintegral_iSup (fun n => (hS n).pow_const _) (fun _ _ hle w =>
      ENNReal.rpow_le_rpow (hmon w hle) hp.le)
  rw [hlimit]
  have hgeom {d : ℝ≥0∞} (hd : d < 1) : (∑' n : ℕ, d ^ n) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hd).ne'
  rcases le_or_gt p 1 with hp₁ | hp₁
  · have hb (n : ℕ) : M n ≤ ∑ i ∈ Finset.range n, C * r ^ i := by
      induction n with
      | zero => simp [M, S, ENNReal.zero_rpow_of_pos hp]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        calc
          M (n + 1) ≤ ∫⁻ w, S n w ^ p + f n w ^ p ∂ν := by
            apply lintegral_mono
            intro w
            change S (n + 1) w ^ p ≤ S n w ^ p + f n w ^ p
            rw [show S (n + 1) w = S n w + f n w from Finset.sum_range_succ _ _]
            exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp₁
          _ ≤ _ := by
            rw [lintegral_add_left ((hS n).pow_const _)]
            exact add_le_add ih (hgeo n)
    refine lt_of_le_of_lt (iSup_le fun n => (hb n).trans (ENNReal.sum_le_tsum _)) ?_
    rw [ENNReal.tsum_mul_left]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC (hgeom hr))
  · let β := 1 / p
    have hβ : 0 < β := one_div_pos.mpr hp
    have hb (n : ℕ) : M n ^ β ≤ ∑ i ∈ Finset.range n, C ^ β * (r ^ β) ^ i := by
      induction n with
      | zero => simp [M, S, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos hβ]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have he : S (n + 1) = S n + f n := funext fun _ => Finset.sum_range_succ _ _
        calc
          M (n + 1) ^ β ≤ M n ^ β + (∫⁻ w, f n w ^ p ∂ν) ^ β := by
            unfold M
            rw [he]
            exact ENNReal.lintegral_Lp_add_le (hS n).aemeasurable (hf n).aemeasurable hp₁.le
          _ ≤ _ := by
            apply add_le_add ih
            refine (ENNReal.rpow_le_rpow (hgeo n) hβ.le).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le, ← ENNReal.rpow_natCast_mul,
              mul_comm (n : ℝ) β, ENNReal.rpow_mul, ENNReal.rpow_natCast]
    have htot : (⨆ n, M n) ^ β ≤ ∑' i : ℕ, C ^ β * (r ^ β) ^ i := by
      rw [iSup_rpow_pos _ hβ]
      exact iSup_le fun n => (hb n).trans (ENNReal.sum_le_tsum _)
    have hfin : (∑' i : ℕ, C ^ β * (r ^ β) ^ i) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hβ.le hC)
        (hgeom (ENNReal.rpow_lt_one hr hβ))
    by_contra! h
    rw [top_unique h, ENNReal.top_rpow_of_pos hβ] at htot
    exact hfin (top_unique htot)

end GrowthFragmentationMartingales.N28
