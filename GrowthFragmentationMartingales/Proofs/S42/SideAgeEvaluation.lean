/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.RankedPopulation
public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideLaw
public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N20

/-- A rank read from the counts strictly above each nonnegative rational. -/
noncomputable def observableRank (m : Measure ℝ) (k : ℕ) : ℝ :=
  (⨆ r : ℚ≥0, if (k : ℝ≥0∞) < m (Ioi (r : ℝ)) then ENNReal.ofReal (r : ℝ) else 0).toReal

theorem measurable_observableRank (k : ℕ) : Measurable (fun m => observableRank m k) :=
  (Measurable.iSup fun (r : ℚ≥0) =>
    measurable_const.ite (measurableSet_lt measurable_const (Measure.measurable_coe
      (measurableSet_Ioi (a := ((r : ℚ≥0) : ℝ))))) measurable_const).ennreal_toReal

/-- The rational readback also agrees with the frozen supremum convention
when the positive test set is unbounded. -/
theorem observableRank_eq_rankedAtom (m : Measure ℝ) (k : ℕ) :
    observableRank m k = rankedAtom m k := by
  let S := {a : ℝ | 0 < a ∧ (k : ℝ≥0∞) < m (Ici a)} ∪ {0}
  let R (r : ℚ≥0) : ℝ≥0∞ := if (k : ℝ≥0∞) < m (Ioi (r : ℝ)) then ENNReal.ofReal (r : ℝ) else 0
  have hS0 : (0 : ℝ) ∈ S := Or.inr rfl
  have hlow (c : ℝ≥0∞) (hc : c ≠ ⊤) (x : ℝ) (hx : x ∈ S) (hcx : c.toReal < x) :
      c ≤ ⨆ r, R r := by
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hcx
    let r' : ℚ≥0 := ⟨r, by exact_mod_cast ENNReal.toReal_nonneg.trans hr.le⟩
    have hx' : 0 < x := ENNReal.toReal_nonneg.trans_lt hcx
    have hin : (k : ℝ≥0∞) < m (Ici x) := hx.elim (fun h => h.2)
      (fun h => ((Set.mem_singleton_iff.mp h).not_gt hx').elim)
    have htest : (k : ℝ≥0∞) < m (Ioi (r' : ℝ)) := hin.trans_le (measure_mono (Ici_subset_Ioi.mpr hr'))
    refine le_trans ?_ (le_iSup R r')
    change c ≤ (if (k : ℝ≥0∞) < m (Ioi (r' : ℝ)) then ENNReal.ofReal (r' : ℝ) else 0)
    rw [ite_eq_left htest]
    exact (ENNReal.ofReal_toReal hc).ge.trans (ENNReal.ofReal_le_ofReal hr.le)
  change (⨆ r, R r).toReal = sSup S
  by_cases hbdd : BddAbove S
  · have hnon := le_csSup hbdd hS0
    have he : (⨆ r, R r) = ENNReal.ofReal (sSup S) := by
      refine le_antisymm (iSup_le fun r => ?_) (le_of_forall_lt_imp_le_of_dense fun c hc => ?_)
      · unfold R
        by_cases hr : 0 < (r : ℝ)
        · split_ifs with h
          · have hin : (r : ℝ) ∈ S := Or.inl ⟨hr, h.trans_le (measure_mono Ioi_subset_Ici_self)⟩
            exact ENNReal.ofReal_le_ofReal (le_csSup hbdd hin)
          · exact zero_le
        · have hz : (r : ℝ) = 0 := le_antisymm (not_lt.mp hr) (by positivity)
          simp only [hz, ENNReal.ofReal_zero, ite_self, zero_le]
      · have hb : 0 < sSup S := ENNReal.ofReal_pos.mp (zero_le.trans_lt hc)
        have hcf := ne_top_of_lt hc
        have hlt : c.toReal < sSup S := by
          rw [← ENNReal.ofReal_lt_ofReal_iff hb, ENNReal.ofReal_toReal hcf]
          exact hc
        obtain ⟨x, hx, hxc⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hlt
        exact hlow c hcf x hx hxc
    rw [he, ENNReal.toReal_ofReal hnon]
  · have htop : (⨆ r, R r) = ⊤ := by
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc => ?_)
      have hcf := ne_top_of_lt hc
      obtain ⟨x, hx, hcx⟩ := not_bddAbove_iff.mp hbdd c.toReal
      exact hlow c hcf x hx hcx
    rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

theorem measurable_rankedAtom (k : ℕ) : Measurable (fun m => rankedAtom m k) := by
  simp_rw [← observableRank_eq_rankedAtom]
  exact measurable_observableRank k

/-- A countable grid approximation from the right. -/
noncomputable def sideDyadicAge (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

theorem tendsto_sideDyadicAge (t : ℝ≥0) :
    Tendsto (fun n => sideDyadicAge n t) atTop (𝓝[≥] t) := by
  have hpow (n : ℕ) : (0 : ℝ≥0) < 2 ^ n := by positivity
  have hlow (n : ℕ) : t ≤ sideDyadicAge n t :=
    (le_div_iff₀ (hpow n)).mpr (Nat.le_ceil _)
  have hhi (n : ℕ) : sideDyadicAge n t ≤ t + (2 : ℝ≥0)⁻¹ ^ n := by
    have H := Nat.ceil_lt_add_one (a := t * 2 ^ n) (by positivity)
    apply (div_le_iff₀ (hpow n)).mpr
    rw [add_mul, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0), one_pow]
    exact H.le
  have hlim : Tendsto (fun n => t + (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ≥0) ≤ 2⁻¹ by positivity)
        (show (2 : ℝ≥0)⁻¹ < 1 by norm_num)).const_add t
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim hlow hhi, Eventually.of_forall hlow⟩

/-- Limit of the ranks read on the countable grids. It is defined on raw
observations and agrees with evaluation on the right-continuous population paths. -/
noncomputable def sideAgeObservation (p : (ℝ≥0 → Measure ℝ) × ℝ≥0) : Measure ℝ :=
  pointPopulation (fun k => (liminf (fun n =>
    ENNReal.ofReal (observableRank (p.1 (sideDyadicAge n p.2)) k)) atTop).toReal)

theorem measurable_sideAgeObservation : Measurable sideAgeObservation := by
  have hm (n k : ℕ) : Measurable (fun p : (ℝ≥0 → Measure ℝ) × ℝ≥0 =>
      ENNReal.ofReal (observableRank (p.1 (sideDyadicAge n p.2)) k)) := by
    have h := measurable_sideGridObservation (fun j => (j : ℝ≥0) / 2 ^ n)
      (Nat.measurable_ceil.comp (measurable_id.mul_const (2 ^ n : ℝ≥0)))
    exact ((measurable_observableRank k).comp h).ennreal_ofReal
  exact measurable_sum_measure fun k => measurable_liveAtom.comp ((Measurable.liminf (fun n => hm n k)).ennreal_toReal)

/-- A family with summable power bounds has right-continuous ranks whenever
its individual cells are right-continuous. -/
theorem isRightContinuous_rankedPointPath {I : Type*} {z : ℝ≥0 → I → ℝ}
    (hn : ∀ s i, 0 ≤ z s i) (hz : ∀ i, IsRightContinuous (fun s => z s i))
    {q : ℝ} (hq : 0 < q) {B : I → ℝ≥0∞} (hB : (∑' i, B i) ≠ ⊤)
    (hbound : ∀ s i, ENNReal.ofReal (z s i ^ q) ≤ B i) (k : ℕ) :
    IsRightContinuous (fun t => rankedAtom (pointPopulation (z t)) k) := by
  intro t
  change Tendsto (fun s => rankedAtom (pointPopulation (z s)) k) (𝓝[>] t) (𝓝 _)
  have hs (s : ℝ≥0) : Summable (fun i => (z s i ^ q).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (ne_top_of_le_ne_top hB
      (ENNReal.tsum_le_tsum (hbound s)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  classical
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let S : Set I := {i | ENNReal.ofReal (δ ^ q) ≤ B i}
  have hS : S.Finite := by
    have h := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hB).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ q)))
    simpa only [S, not_lt] using Filter.eventually_cofinite.mp h
  have ht (i : I) : ∀ᶠ s in 𝓝[>] t, |z s i - z t i| ≤ δ := by
    have hi : Tendsto (fun s => z s i) (𝓝[>] t) (𝓝 (z t i)) := hz i t
    exact ((Metric.tendsto_nhds.mp hi δ hδ).mono fun _ hs => by simpa only [Real.dist_eq] using hs.le)
  have hu : ∀ᶠ s in 𝓝[>] t, ∀ i ∈ S, |z s i - z t i| ≤ δ :=
    (hS.eventually_all).mpr fun i _ => ht i
  filter_upwards [hu] with s hst
  have hb (i : I) : |z s i - z t i| ≤ δ := by
    by_cases hi : i ∈ S
    · exact hst i hi
    · have hsmall (u : ℝ≥0) : z u i < δ := by
        apply (Real.rpow_lt_rpow_iff (hn u i) hδ.le hq).mp
        apply (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hδ q)).mp
        exact (hbound u i).trans_lt (lt_of_not_ge hi)
      exact abs_le.mpr ⟨by linarith [hn s i, hsmall t], by linarith [hn t i, hsmall s]⟩
  rw [Real.dist_eq]
  refine (abs_le.mpr ⟨?_, ?_⟩).trans_lt (half_lt_self hε)
  · have H := rankedAtom_pointPopulation_le_add (a := z t) (b := z s) hδ.le
      (fun i => by linarith [(abs_le.mp (hb i)).1]) k
      (rankedAtom_bddAbove_of_powerSummable hq (hn s) (hs s) k)
    dsimp [δ] at H
    linarith
  · have H := rankedAtom_pointPopulation_le_add (a := z s) (b := z t) hδ.le
      (fun i => by linarith [(abs_le.mp (hb i)).2]) k
      (rankedAtom_bddAbove_of_powerSummable hq (hn t) (hs t) k)
    dsimp [δ] at H
    linarith

theorem sideAgeObservation_eq_of_pointPath {I : Type*} {z : ℝ≥0 → I → ℝ}
    (hn : ∀ s i, 0 ≤ z s i) (hz : ∀ i, IsRightContinuous (fun s => z s i))
    {q : ℝ} (hq : 0 < q) {B : I → ℝ≥0∞} (hB : (∑' i, B i) ≠ ⊤)
    (hbound : ∀ s i, ENNReal.ofReal (z s i ^ q) ≤ B i) (a : ℝ≥0) :
    sideAgeObservation ((fun t => pointPopulation (z t)), a) = pointPopulation (z a) := by
  have hs (s : ℝ≥0) : Summable (fun i => (z s i ^ q).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (ne_top_of_le_ne_top hB
      (ENNReal.tsum_le_tsum (hbound s)))
  have he (k : ℕ) : (liminf (fun n => ENNReal.ofReal
      (observableRank (pointPopulation (z (sideDyadicAge n a))) k)) atTop).toReal =
      rankedAtom (pointPopulation (z a)) k := by
    simp_rw [observableRank_eq_rankedAtom]
    let R (t : ℝ≥0) := rankedAtom (pointPopulation (z t)) k
    have hR : ContinuousWithinAt R (Ioi a) a :=
      isRightContinuous_rankedPointPath hn hz hq hB hbound k a
    have hR' : Tendsto R (𝓝[≥] a) (𝓝 (R a)) :=
      continuousWithinAt_Ioi_iff_Ici.mp hR
    have hlim : Tendsto (fun n => ENNReal.ofReal (R (sideDyadicAge n a))) atTop
        (𝓝 (ENNReal.ofReal (R a))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hR'.comp (tendsto_sideDyadicAge a))
    have hr : 0 ≤ R a := by
      unfold R
      rw [rankedAtom_pointPopulation _ (hn _) hq (hs _)]
      positivity
    rw [hlim.liminf_eq, ENNReal.toReal_ofReal hr]
  unfold sideAgeObservation
  simp_rw [he]
  exact pointPopulation_rankedAtom_eq _ (hn a) hq (hs a)

end GrowthFragmentationMartingales.N28
