/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.Safety
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Oscillation on unit time blocks
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

abbrev DyadicIndex := Σ n : ℕ, Fin (2 ^ n + 1)

noncomputable def dyadicTime (i : DyadicIndex) : ℝ≥0 := gridTime (2 ^ i.1) i.2

private lemma dyadicTime_le_one (i : DyadicIndex) : dyadicTime i ≤ 1 :=
  gridTime_le_one (by positivity) (Nat.lt_succ_iff.mp i.2.isLt)

/-- Supremum of the absolute value of a path on the dyadic points of the unit interval. -/
noncomputable def blockFunctional (f : Path) : ℝ := ⨆ i : DyadicIndex, |f (dyadicTime i)|

lemma measurable_blockFunctional : Measurable blockFunctional := by
  apply Measurable.iSup
  intro i
  simpa only [Real.norm_eq_abs] using
    (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (dyadicTime i)).norm

private lemma blockFunctional_nonneg (f : Path) : 0 ≤ blockFunctional f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) {ζ : Ω → ℝ≥0∞} (μ : Measure Ω)

/-- Oscillation over a shifted unit interval. -/
noncomputable def blockOscillation (η : Ω → Path) (ω : Ω) (s : ℝ≥0) : ℝ :=
  blockFunctional (fun t => η ω (s + t) - η ω s)

private lemma bddAbove_shifted (h : IsDriver c η ζ μ) (ω : Ω) (s : ℝ≥0) :
    BddAbove (range fun i : DyadicIndex => |η ω (s + dyadicTime i) - η ω s|) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_image_iff.mp
    (isBounded_image_of_isCadlag_of_isCompact (h.cadlag ω)
      (isCompact_Icc : IsCompact (Icc s (s + 1))))
  refine ⟨C, ?_⟩
  rintro x ⟨i, rfl⟩
  have hi : s + dyadicTime i ∈ Icc s (s + 1) :=
    ⟨by simp, add_le_add_right (dyadicTime_le_one i) s⟩
  simpa only [Real.dist_eq] using hC (s + dyadicTime i) hi s ⟨le_rfl, by simp⟩

private lemma gridTime_two_succ (n k : ℕ) :
    gridTime (2 ^ n) k = gridTime (2 ^ (n + 1)) (2 * k) := by
  apply NNReal.eq
  rw [gridTime]
  rw [gridTime]
  rw [pow_succ]
  push_cast
  field_simp

private lemma exists_gridTime_between {t r : ℝ≥0} (htr : t < r) :
    ∃ n k, t < gridTime (2 ^ n) k ∧ gridTime (2 ^ n) k < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (sub_pos.mpr (show (t : ℝ) < (r : ℝ) by exact_mod_cast htr))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn' : 1 / (2 ^ n : ℝ) < (r : ℝ) - (t : ℝ) := by
    simpa [one_div, inv_pow] using hn
  have hden : 0 < (2 ^ n : ℝ) := by positivity
  refine ⟨n, ⌊(t : ℝ) * 2 ^ n⌋₊ + 1, ?_, ?_⟩
  · apply NNReal.coe_lt_coe.mp
    exact_mod_cast (lt_div_iff₀ hden).mpr (Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n))
  · apply NNReal.coe_lt_coe.mp
    have hfloor : (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) ≤ (t : ℝ) * 2 ^ n :=
      Nat.floor_le (mul_nonneg t.2 (by positivity))
    have hclose : 1 < ((r : ℝ) - (t : ℝ)) * (2 ^ n : ℝ) :=
      (div_lt_iff₀ hden).mp hn'
    have hupper : ((⌊(t : ℝ) * (2 ^ n : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < r := by
      apply (div_lt_iff₀ hden).mpr
      norm_num only [Nat.cast_add, Nat.cast_one] at hfloor ⊢
      nlinarith
    exact_mod_cast hupper

private lemma exists_dyadicTime_between {t r : ℝ≥0} (htr : t < r) (hr : r ≤ 1) :
    ∃ i : DyadicIndex, t < dyadicTime i ∧ dyadicTime i < r := by
  obtain ⟨n, k, htk, hkr⟩ := exists_gridTime_between htr
  have hden : 0 < (2 ^ n : ℝ≥0) := by positivity
  have hk : (k : ℝ≥0) ≤ 2 ^ n := by
    have h := (div_le_iff₀ hden).mp
      (show (k : ℝ≥0) / 2 ^ n ≤ 1 by simpa [gridTime] using hkr.le.trans hr)
    simpa only [one_mul] using h
  exact ⟨⟨n, k, Nat.lt_succ_of_le (by exact_mod_cast hk)⟩, htk, hkr⟩

private lemma abs_le_blockFunctional {f : Path} (hf : IsRightContinuous (fun t => |f t|))
    (hb : BddAbove (range fun i : DyadicIndex => |f (dyadicTime i)|))
    {t : ℝ≥0} (ht : t < 1) : |f t| ≤ blockFunctional f := by
  apply le_of_not_gt
  intro hbig
  have hev := hf t (Ioi_mem_nhds hbig)
  obtain ⟨r, htr, hr⟩ := (nhdsGT_basis t).mem_iff.mp hev
  obtain ⟨i, hti, hir⟩ := exists_dyadicTime_between (lt_min htr ht) (min_le_right r 1)
  have hi : blockFunctional f < |f (dyadicTime i)| :=
    hr ⟨hti, hir.trans_le (min_le_left r 1)⟩
  exact hi.not_ge (le_ciSup hb i)

private def dyadicEvent (η : Ω → Path) (u : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k ≤ 2 ^ n, u < |η ω (gridTime (2 ^ n) k)|}

omit [MeasurableSpace Ω] in
private lemma dyadicEvent_monotone (η : Ω → Path) (u : ℝ) :
    Monotone (dyadicEvent η u) := by
  apply monotone_nat_of_le_succ
  intro n ω hω
  obtain ⟨k, hk, hval⟩ := hω
  refine ⟨2 * k, ?_, ?_⟩
  · calc
      2 * k ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ hk
      _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
  · rw [← gridTime_two_succ]
    exact hval


private lemma blockFunctional_tail_eq (h : IsDriver c η ζ μ) (u : ℝ) :
    {ω | u < blockFunctional (η ω)} = ⋃ n, dyadicEvent η u n := by
  ext ω
  have hb : BddAbove (range fun i : DyadicIndex => |η ω (dyadicTime i)|) := by
    simpa only [zero_add, h.zero, sub_zero] using bddAbove_shifted c η μ h ω 0
  change (u < ⨆ i : DyadicIndex, |η ω (dyadicTime i)|) ↔ _
  rw [lt_ciSup_iff hb, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨n, k⟩, hk⟩
    exact ⟨n, k, Nat.lt_succ_iff.mp k.isLt, hk⟩
  · rintro ⟨n, k, hk, hval⟩
    exact ⟨⟨n, k, Nat.lt_succ_of_le hk⟩, hval⟩

variable [IsProbabilityMeasure μ]

/-- Beyond a uniform safety threshold, the block tail is bounded by twice the terminal tail. -/
theorem blockFunctional_tail_le_two (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤)
    {C : ℝ}
    (hsafe : ∀ R ≥ C, ∀ t : ℝ≥0, t ≤ 1 → (1 / 2 : ℝ) ≤ μ.real {ω | |η ω t| ≤ R})
    {R : ℝ} (hR : C ≤ R) :
    μ.real {ω | 2 * R < blockFunctional (η ω)} ≤ 2 * μ.real {ω | R < |η ω 1|} := by
  rw [blockFunctional_tail_eq c η μ h]
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) (dyadicEvent_monotone η (2 * R))
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim)
  apply Eventually.of_forall
  intro n
  exact grid_maxTail_le_two c η μ h hkill hr hfin (show 0 < 2 ^ n by positivity)
    (fun j hj => hsafe R hR _ (gridTime_le_one (by positivity) hj))

omit [IsProbabilityMeasure μ] in
/-- Every block oscillation has the same law as the initial block oscillation. -/
theorem identDistrib_blockOscillation (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤) (s : ℝ≥0) :
    IdentDistrib (fun ω => blockOscillation η ω s) (fun ω => blockFunctional (η ω)) μ μ := by
  have hp := identDistrib_shifted_path c η ζ μ h hkill hr hfin s
  simpa only [blockOscillation, Function.comp_def] using (hp.comp measurable_blockFunctional).symm

omit [IsProbabilityMeasure μ] in
/-- Every increment on a unit integer block is bounded by the oscillation of that block. -/
theorem abs_increment_le_blockOscillation (h : IsDriver c η ζ μ) (ω : Ω)
    (n : ℕ) (t : ℝ≥0) (hnt : (n : ℝ≥0) ≤ t) (htn : t < n + 1) :
    |η ω t - η ω n| ≤ blockOscillation η ω n := by
  have hu : t - (n : ℝ≥0) < 1 :=
    (tsub_lt_iff_right hnt).mpr (by simpa [add_comm] using htn)
  have hcl : IsRightContinuous (fun u : ℝ≥0 => (n : ℝ≥0) + u) := by
    intro u
    fun_prop
  have hshift : IsRightContinuous (fun u : ℝ≥0 => η ω (n + u)) := by
    intro u
    simpa only [Function.comp_def] using ((h.cadlag ω).isRightContinuous (n + u)).comp
      (hcl u) (fun v hv => by simpa [Set.mem_Ioi] using hv)
  have hf : IsRightContinuous (fun u : ℝ≥0 => |η ω (n + u) - η ω n|) := by
    intro u
    exact ((hshift u).sub_const (η ω n)).abs
  have habs := abs_le_blockFunctional hf (bddAbove_shifted c η μ h ω n) hu
  simpa only [blockOscillation, add_tsub_cancel_of_le hnt] using habs

private lemma tsum_measure_ne_top_of_tail (A : ℕ → Set Ω) (N : ℕ)
    (htail : (∑' n, μ (A (n + N))) ≠ ∞) : (∑' n, μ (A n)) ≠ ∞ := by
  rw [← Summable.sum_add_tsum_nat_add' (f := fun n => μ (A n)) (k := N) ENNReal.summable]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _, htail⟩

/-- Block oscillations divided by the block index tend to zero almost surely. -/
theorem ae_tendsto_blockOscillation_div (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0) {d a : ℝ} (ha : 0 < a) (hfin_a : c.Psi a ≠ ⊤)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hfin : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤) {r : ℝ} (hr : 0 < r)
    (hfinr : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => blockOscillation η ω n / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hsafe⟩ := exists_uniform_grid_safe c η μ h hkill hzero ha hfin_a hder hfin
  have hint := (integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfin_a hder hfin 1).1
  have hev (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      blockOscillation η ω n ≤ (1 / (k + 1 : ℝ)) * n := by
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let X : Ω → ℝ := fun ω => (2 / ε) * |η ω 1|
    let : MeasureSpace Ω := ⟨μ⟩
    have hX : Integrable X μ := hint.norm.const_mul _
    have hX₀ : 0 ≤ X := fun ω => mul_nonneg (by positivity) (abs_nonneg _)
    have hterm : (∑' n : ℕ, μ {ω | (n : ℝ) < X ω}) < ∞ :=
      tsum_prob_mem_Ioi_lt_top hX hX₀
    let A : ℕ → Set Ω := fun n => {ω | ε * (n : ℝ) < blockOscillation η ω n}
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * C / ε)
    have hbound (n : ℕ) (hn : N ≤ n) : μ (A n) ≤ 2 * μ {ω | (n : ℝ) < X ω} := by
      have hR : C ≤ ε * (n : ℝ) / 2 := by
        have hle : 2 * C / ε ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        linarith [(div_le_iff₀ hε).mp hle]
      have hident : μ (A n) = μ {ω | ε * (n : ℝ) < blockFunctional (η ω)} :=
        (identDistrib_blockOscillation c η μ h hkill hr hfinr n).measure_mem_eq
          measurableSet_Ioi
      have hterminal : {ω | ε * (n : ℝ) / 2 < |η ω 1|} = {ω | (n : ℝ) < X ω} := by
        ext ω
        change ε * (n : ℝ) / 2 < |η ω 1| ↔ (n : ℝ) < (2 / ε) * |η ω 1|
        rw [show (2 / ε) * |η ω 1| = (2 * |η ω 1|) / ε by ring,
          lt_div_iff₀ hε, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm ε, mul_comm (2 : ℝ)]
      have hb := blockFunctional_tail_le_two c η μ h hkill hr hfinr hsafe hR
      rw [hterminal, show 2 * (ε * (n : ℝ) / 2) = ε * (n : ℝ) by ring] at hb
      have hbr : (μ (A n)).toReal ≤ 2 * (μ {ω | (n : ℝ) < X ω}).toReal := by
        rw [hident]
        exact hb
      have hof := ENNReal.ofReal_le_ofReal hbr
      rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal
        (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_ofNat] at hof
    have hsum : (∑' n, μ (A n)) ≠ ∞ := by
      have htail : (∑' n, μ (A (n + N))) ≤ 2 * ∑' n : ℕ, μ {ω | (n : ℝ) < X ω} := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro n
        apply (hbound (n + N) (Nat.le_add_left N n)).trans
        have hm : μ {ω | ((n + N : ℕ) : ℝ) < X ω} ≤ μ {ω | (n : ℝ) < X ω} :=
          measure_mono fun ω hω => by
            simp only [Set.mem_ofPred_eq] at hω ⊢
            exact (Nat.cast_le.mpr (Nat.le_add_right n N)).trans_lt hω
        gcongr
      exact tsum_measure_ne_top_of_tail μ A N
        (htail.trans_lt (ENNReal.mul_lt_top (by norm_num) hterm)).ne
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    exact hω.mono fun _ hn => le_of_not_gt hn
  filter_upwards [ae_all_iff.2 hev] with ω hω
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le
      (div_nonneg (blockFunctional_nonneg _) (Nat.cast_nonneg n))
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
    filter_upwards [hω k, eventually_gt_atTop 0] with n hn hnpos
    exact ((div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr hn).trans_lt hk

end GrowthFragmentationMartingales.DriverLLN
