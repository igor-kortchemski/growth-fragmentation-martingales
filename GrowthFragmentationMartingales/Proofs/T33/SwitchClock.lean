/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SwitchLaw
public import BGW.Probability.RealWalk
public import BGW.Probability.ExponentialRace
public import Mathlib.Probability.Distributions.Poisson.Basic
public import BGW.Probability.ExponentialSums
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# Exponential switch clock

The unit-rate construction follows BGW's exponential-arrival argument. The arrival
index is right-continuous. Memorylessness gives the restarted gap sequence at each
deterministic observation time, yielding the joint Poisson law on count cylinders.
-/

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N13

private noncomputable def switchIndex (A : ℕ → ℝ) (t : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ k : ℕ, t < A (k + 1) then Nat.find h else 0

private theorem switchIndex_eq_iff {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (t : ℝ) (k : ℕ) :
    switchIndex A t = k ↔ (k = 0 ∨ A k ≤ t) ∧ t < A (k + 1) := by
  classical
  have hex : ∃ k : ℕ, t < A (k + 1) := by
    obtain ⟨j, hj⟩ := (hdiv.eventually_gt_atTop t).exists
    exact ⟨j, hj.trans (hA (Nat.lt_succ_self j))⟩
  rw [switchIndex, dite_eq_left hex]
  constructor
  · rintro rfl
    refine ⟨?_, Nat.find_spec hex⟩
    by_cases h : Nat.find hex = 0
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hc => by
        have hlt : Nat.find hex - 1 < Nat.find hex := by omega
        rcases Nat.find_min hex hlt with hn
        apply hn
        rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega])
  · rintro ⟨h₁, h₂⟩
    have hle := Nat.find_min' hex h₂
    by_contra hne
    have hlt : Nat.find hex < k := lt_of_le_of_ne hle hne
    have htk := Nat.find_spec hex
    rcases h₁ with rfl | hk
    · omega
    exact (htk.trans_le ((hA.monotone (Nat.succ_le_of_lt hlt)).trans hk)).false

private theorem measurable_switchIndex {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → ℕ → ℝ} {u : Ω → ℝ} (hA : ∀ k, Measurable (fun ω => A ω k))
    (hu : Measurable u) (hm : ∀ ω, StrictMono (A ω))
    (hdiv : ∀ ω, Tendsto (A ω) atTop atTop) :
    Measurable (fun ω => switchIndex (A ω) (u ω)) := by
  apply measurable_to_countable'
  intro k
  have heq : (fun ω => switchIndex (A ω) (u ω)) ⁻¹' {k} =
      {ω | k = 0 ∨ A ω k ≤ u ω} ∩ {ω | u ω < A ω (k + 1)} := by
    ext ω
    exact switchIndex_eq_iff (hm ω) (hdiv ω) (u ω) k
  rw [heq]
  have h₂ : MeasurableSet {ω | u ω < A ω (k + 1)} := measurableSet_lt hu (hA _)
  by_cases hk : k = 0
  · simpa only [hk, true_or, ofPred_true, univ_inter] using h₂
  · simpa only [hk, false_or] using (measurableSet_le (hA k) hu).inter h₂

private theorem isCadlag_switchIndex_comp {T E : Type*} [LinearOrder T]
    [TopologicalSpace T] [TopologicalSpace E] {u : T → ℝ}
    (hu : Continuous u) (hu' : StrictMono u) {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (v : ℕ → E) :
    IsCadlag (fun t => v (switchIndex A (u t))) := by
  constructor
  · intro t
    let k := switchIndex A (u t)
    obtain ⟨hl, hr⟩ := (switchIndex_eq_iff hA hdiv (u t) k).mp rfl
    have he : ∀ᶠ s in 𝓝[>] t, switchIndex A (u s) = k := by
      have hI : ∀ᶠ s in 𝓝[>] t, u s < A (k + 1) :=
        (hu.continuousAt.tendsto.eventually (Iio_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsr
      apply (switchIndex_eq_iff hA hdiv (u s) k).mpr
      exact ⟨hl.imp_right fun h => h.trans (hu'.monotone (le_of_lt hs)), hsr⟩
    exact tendsto_const_nhds.congr' (he.mono fun _ hs => congrArg v hs.symm)
  · intro t
    let k := switchIndex A (u t)
    obtain ⟨hl, hr⟩ := (switchIndex_eq_iff hA hdiv (u t) k).mp rfl
    by_cases he : k = 0 ∨ A k < u t
    · refine ⟨v k, tendsto_const_nhds.congr' ?_⟩
      have hh : ∀ᶠ s in 𝓝[<] t, k = 0 ∨ A k ≤ u s := by
        rcases he with h | h
        · exact Eventually.of_forall fun _ => Or.inl h
        · exact ((hu.continuousAt.tendsto.eventually (Ioi_mem_nhds h)).filter_mono
            nhdsWithin_le_nhds).mono fun _ hs => Or.inr hs.le
      filter_upwards [self_mem_nhdsWithin, hh] with s hs hsl
      exact congrArg v ((switchIndex_eq_iff hA hdiv (u s) k).mpr
        ⟨hsl, (hu' hs).trans hr⟩).symm
    · have hk₀ : k ≠ 0 := fun h => he (Or.inl h)
      have hkt : A k = u t :=
        (hl.resolve_left hk₀).antisymm (le_of_not_gt (fun h => he (Or.inr h)))
      have hk : k - 1 + 1 = k := by omega
      have hleft : A (k - 1) < u t := (hA (by omega : k - 1 < k)).trans_eq hkt
      refine ⟨v (k - 1), tendsto_const_nhds.congr' ?_⟩
      have hI : ∀ᶠ s in 𝓝[<] t, A (k - 1) < u s :=
        (hu.continuousAt.tendsto.eventually (Ioi_mem_nhds hleft)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsl
      exact congrArg v ((switchIndex_eq_iff hA hdiv (u s) (k - 1)).mpr
        ⟨Or.inr hsl.le, (hu' hs).trans_eq (hkt.symm.trans (congrArg A hk.symm))⟩).symm

private theorem monotone_switchIndex {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) : Monotone (switchIndex A) := by
  intro s t hst
  by_contra! h
  obtain ⟨hs, _⟩ := (switchIndex_eq_iff hA hdiv s (switchIndex A s)).mp rfl
  obtain ⟨_, ht⟩ := (switchIndex_eq_iff hA hdiv t (switchIndex A t)).mp rfl
  have hs' := hs.resolve_left (by omega)
  exact (ht.trans_le ((hA.monotone (Nat.succ_le_of_lt h)).trans (hs'.trans hst))).false

private noncomputable def unitGapMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

local instance : IsProbabilityMeasure unitGapMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => expMeasure 1))

private theorem unitGapMeasure_isProbabilityMeasure : IsProbabilityMeasure unitGapMeasure := inferInstance

private theorem unitGapMeasure_map_eval (i : ℕ) :
    unitGapMeasure.map (fun z => z i) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ i

private theorem unitGapMeasure_indep :
    iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) unitGapMeasure :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (by fun_prop)

private theorem unitGapMeasure_ae_pos : ∀ᵐ z ∂unitGapMeasure, ∀ i, 0 < z i :=
  ae_forall_pos_of_exponential unitGapMeasure (fun i z => z i) (fun _ => 1)
    measurable_pi_apply unitGapMeasure_map_eval

private theorem prefix_indep_shift (m : ℕ) :
    IndepFun (RealWalk.prefixVec m) (RealWalk.shift m) unitGapMeasure := by
  have hdisj : Disjoint (Iio m) (Ici m) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (mem_Ici.mp h₂)) (mem_Iio.mp h₁)
  have h := unitGapMeasure_indep.indepFun_set _ _ hdisj measurable_pi_apply
  exact h.comp
    (Measurable.of_eval fun i : Fin m => measurable_pi_apply ⟨i, i.isLt⟩)
    (Measurable.of_eval fun i : ℕ => measurable_pi_apply ⟨m + i, Nat.le_add_right m i⟩)

private theorem unitGapMeasure_shift_map (m : ℕ) :
    unitGapMeasure.map (RealWalk.shift m) = unitGapMeasure :=
  Measure.map_infinitePi_infinitePi_of_inj (f := (m + ·)) (add_right_injective m)

private theorem unitGapMeasure_head_tail :
    unitGapMeasure.map (fun z => (z 0, RealWalk.shift 1 z)) = (expMeasure 1).prod unitGapMeasure := by
  have h : IndepFun (fun z => z 0) (RealWalk.shift 1) unitGapMeasure :=
    (prefix_indep_shift 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  have hs : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable hs.aemeasurable,
    unitGapMeasure_map_eval, unitGapMeasure_shift_map]

private def goodGaps : Set (ℕ → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ Tendsto (RealWalk.partialSum z) atTop atTop}

private theorem measurableSet_goodGaps : MeasurableSet goodGaps := by
  have heq : goodGaps = (⋂ i : ℕ, {z : ℕ → ℝ | 0 < z i}) ∩
      ⋂ m : ℕ, ⋃ n : ℕ, ⋂ k : ℕ, if n ≤ k then
        {z | (m : ℝ) ≤ RealWalk.partialSum z k} else univ := by
    ext z
    simp only [goodGaps, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, and_congr_right_iff]
    intro _
    constructor
    · intro ht m
      obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp ht (m : ℝ))
      refine ⟨n, fun k => ?_⟩
      split_ifs with h
      · exact hn k h
      · exact trivial
    · intro h
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge b
      obtain ⟨n, hn⟩ := h m
      exact eventually_atTop.mpr
        ⟨n, fun k hk => hm.trans (by simpa only [ite_eq_left hk, mem_ofPred_eq] using hn k)⟩
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun k => ?_
  split_ifs
  · exact measurableSet_le measurable_const (RealWalk.measurable_partialSum k)
  · exact MeasurableSet.univ

private theorem ae_goodGaps : ∀ᵐ z ∂unitGapMeasure, z ∈ goodGaps := by
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have h' := h.tendsto_atTop_zero
    simp only [inv_one] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  filter_upwards [unitGapMeasure_ae_pos, ae_tendsto_sum_atTop_of_iIndepFun_exponential unitGapMeasure
    (fun i z => z i) (fun _ => 1) measurable_pi_apply unitGapMeasure_indep unitGapMeasure_map_eval
    (fun _ => one_pos) hnot] with z hz hsum
  exact ⟨hz, hsum⟩

private noncomputable def regularGaps (z : ℕ → ℝ) : ℕ → ℝ := by
  classical
  exact if z ∈ goodGaps then z else fun _ => 1

private theorem measurable_regularGaps : Measurable regularGaps := by
  classical
  exact measurable_id.ite measurableSet_goodGaps measurable_const

private theorem regularGaps_good (z : ℕ → ℝ) : regularGaps z ∈ goodGaps := by
  classical
  by_cases hz : z ∈ goodGaps
  · simpa only [regularGaps, ite_eq_left hz] using hz
  · rw [regularGaps, ite_eq_right hz]
    refine ⟨fun _ => one_pos, ?_⟩
    change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ)) atTop atTop
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

private theorem strictMono_partialSum_of_pos {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) :
    StrictMono (RealWalk.partialSum z) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold RealWalk.partialSum
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (hz k)

private noncomputable def unitSwitchCount (z : ℕ → ℝ) (t : ℝ) : ℕ :=
  switchIndex (RealWalk.partialSum (regularGaps z)) t

private theorem measurable_unitSwitchCount :
    Measurable (fun p : (ℕ → ℝ) × ℝ => unitSwitchCount p.1 p.2) :=
  measurable_switchIndex
    (fun k => (RealWalk.measurable_partialSum k).comp
      (measurable_regularGaps.comp measurable_fst))
    measurable_snd
    (fun p => strictMono_partialSum_of_pos (regularGaps_good p.1).1)
    (fun p => (regularGaps_good p.1).2)

private theorem monotone_unitSwitchCount (z : ℕ → ℝ) : Monotone (unitSwitchCount z) :=
  monotone_switchIndex (strictMono_partialSum_of_pos (regularGaps_good z).1)
    (regularGaps_good z).2

private theorem unitSwitchCount_nonpos (z : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    unitSwitchCount z t = 0 := by
  apply (switchIndex_eq_iff (strictMono_partialSum_of_pos (regularGaps_good z).1)
    (regularGaps_good z).2 t 0).mpr
  refine ⟨Or.inl rfl, ht.trans_lt ?_⟩
  simpa [RealWalk.partialSum] using (regularGaps_good z).1 0

/-- Integrating the probability that the next gap straddles the remaining time
gives the Poisson mass at the number of completed gaps. -/
private theorem first_count_mass (q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x)))
      ∂unitGapMeasure.map (fun z => RealWalk.partialSum z q)) = poissonMeasure a.toNNReal {q} := by
  classical
  let F (q : ℕ) (t : ℝ) :=
    ∫⁻ z, (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
      (RealWalk.partialSum z q) ∂unitGapMeasure
  have hF (q : ℕ) (t : ℝ) :
      (∫⁻ x in Iic t, ENNReal.ofReal (Real.exp (-(t - x)))
        ∂unitGapMeasure.map (fun z => RealWalk.partialSum z q)) = F q t := by
    rw [← lintegral_indicator measurableSet_Iic,
      lintegral_map (Measurable.indicator (by fun_prop) measurableSet_Iic)
        (RealWalk.measurable_partialSum _)]
  rw [hF]
  have hnonneg (q : ℕ) : ∀ᵐ z ∂unitGapMeasure, 0 ≤ RealWalk.partialSum z q := by
    filter_upwards [unitGapMeasure_ae_pos] with z hz
    exact Finset.sum_nonneg fun i _ => (hz i).le
  have hzero (q : ℕ) {t : ℝ} (ht : t < 0) : F q t = 0 := by
    have hfun : (fun z : ℕ → ℝ =>
        (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
          (RealWalk.partialSum z q)) =ᵐ[unitGapMeasure] (fun _ => 0) := by
      filter_upwards [hnonneg q] with z hz
      exact indicator_of_notMem (s := Iic t) (not_le.mpr (ht.trans_le hz)) _
    exact (lintegral_congr_ae hfun).trans (by simp)
  induction q generalizing a with
  | zero =>
      simp [F, RealWalk.partialSum, ha, poissonMeasure_singleton]
  | succ q ih =>
      have hm (z : ℕ → ℝ) : RealWalk.partialSum z (q + 1) =
          z 0 + RealWalk.partialSum (RealWalk.shift 1 z) q := by
        rw [Nat.add_comm q 1, RealWalk.partialSum_add]
        simp [RealWalk.partialSum, RealWalk.blockSum_eq_partialSum_shift]
      let f (p : ℝ × (ℕ → ℝ)) :=
        (Iic a).indicator (fun s => ENNReal.ofReal (Real.exp (-(a - s))))
          (p.1 + RealWalk.partialSum p.2 q)
      have hf : Measurable f := by
        exact ((show Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(a - s)))) by
          fun_prop).indicator measurableSet_Iic).comp
          (measurable_fst.add ((RealWalk.measurable_partialSum _).comp measurable_snd))
      have hp : Measurable (fun z => (z 0, RealWalk.shift 1 z)) :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
      have hdecomp : F (q + 1) a = ∫⁻ x, F q (a - x) ∂expMeasure 1 := by
        simp only [F, hm]
        change ∫⁻ z, f (z 0, RealWalk.shift 1 z) ∂unitGapMeasure = _
        rw [← lintegral_map hf hp, unitGapMeasure_head_tail, lintegral_prod f hf.aemeasurable]
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro z
        change (Iic a).indicator _ (x + RealWalk.partialSum z q) =
          (Iic (a - x)).indicator _ (RealWalk.partialSum z q)
        simp only [Set.indicator, mem_Iic]
        have hc : x + RealWalk.partialSum z q ≤ a ↔
            RealWalk.partialSum z q ≤ a - x := by
          constructor <;> intro h <;> linarith
        have he : a - (x + RealWalk.partialSum z q) = (a - x) - RealWalk.partialSum z q := by
          ring
        simp only [hc, he]
      rw [hdecomp]
      have hmeas : Measurable (fun x => F q (a - x)) := by
        let h (p : ℝ × (ℕ → ℝ)) :=
          (if RealWalk.partialSum p.2 q ≤ a - p.1 then
            ENNReal.ofReal (Real.exp (-((a - p.1) - RealWalk.partialSum p.2 q))) else 0)
        have hmeas : Measurable h :=
          Measurable.ite
            (measurableSet_le ((RealWalk.measurable_partialSum _).comp measurable_snd)
              (measurable_const.sub measurable_fst))
            (Real.measurable_exp.comp (((measurable_const.sub measurable_fst).sub
              ((RealWalk.measurable_partialSum _).comp measurable_snd)).neg)).ennreal_ofReal
            measurable_const
        exact hmeas.lintegral_prod_right'
      change (∫⁻ x, F q (a - x) ∂volume.withDensity (exponentialPDF 1)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF 1) hmeas]
      have heq : (fun x : ℝ => exponentialPDF 1 x * F q (a - x)) =
          (Icc 0 a).indicator (fun x =>
            ENNReal.ofReal (Real.exp (-a) / q.factorial * (a - x) ^ q)) := by
        funext x
        by_cases hx : 0 ≤ x
        · by_cases hxa : x ≤ a
          · have hax : 0 ≤ a - x := sub_nonneg.mpr hxa
            rw [ih hax, indicator_of_mem (show x ∈ Icc 0 a from ⟨hx, hxa⟩),
              exponentialPDF_of_nonneg hx,
              poissonMeasure_singleton, Real.coe_toNNReal _ hax, one_mul, one_mul,
              ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            rw [show Real.exp (-x) * (Real.exp (-(a - x)) * (a - x) ^ q / q.factorial) =
                (Real.exp (-x) * Real.exp (-(a - x))) / q.factorial * (a - x) ^ q by ring,
              ← Real.exp_add]
            ring_nf
          · rw [hzero q (sub_neg.mpr (lt_of_not_ge hxa)), mul_zero,
              indicator_of_notMem (fun h => hxa h.2)]
        · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul,
            indicator_of_notMem (fun h => hx h.1)]
      rw [show (exponentialPDF 1 * fun x => F q (a - x)) =
          (fun x => exponentialPDF 1 x * F q (a - x)) from rfl, heq,
        lintegral_indicator measurableSet_Icc]
      have hc : Continuous (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q) :=
        by fun_prop
      have hI : IntegrableOn (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q)
          (Icc 0 a) := hc.integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hI]
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
          intervalIntegral.integral_const_mul,
          show (∫ x in (0 : ℝ)..a, (a - x) ^ q) =
              a ^ (q + 1) / ((q : ℝ) + 1) by
            rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ q) a,
              sub_self, sub_zero, integral_pow, zero_pow (by omega), sub_zero],
          poissonMeasure_singleton, Real.coe_toNNReal _ ha, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ]
        congr 1
        field_simp
      · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := a))]
          with x hx
        exact
          mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private theorem unitGapMeasure_split (q : ℕ) :
    unitGapMeasure.map (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) =
      (unitGapMeasure.map (fun z => RealWalk.partialSum z q)).prod unitGapMeasure := by
  let S (p : Fin q → ℝ) := ∑ i, p i
  have hS : Measurable S := by fun_prop
  have hEq (z : ℕ → ℝ) : (S ∘ RealWalk.prefixVec q) z = RealWalk.partialSum z q :=
    Fin.sum_univ_eq_sum_range (fun i => z i) q
  have h := (prefix_indep_shift q).comp hS measurable_id
  have hind : IndepFun (fun z => RealWalk.partialSum z q) (RealWalk.shift q) unitGapMeasure := by
    rw [← funext hEq]
    exact h
  have hs : Measurable (RealWalk.shift q) :=
    Measurable.of_eval fun i => measurable_pi_apply (q + i)
  rw [hind.map_prod_eq_prod_map_map (RealWalk.measurable_partialSum _).aemeasurable
    hs.aemeasurable, unitGapMeasure_shift_map]

private def prepend (y : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  Nat.casesOn i y z

private theorem measurable_prepend :
    Measurable (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

private def restart (q : ℕ) (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z)

private theorem prepend_map :
    ((expMeasure 1).prod unitGapMeasure).map (fun z => prepend z.1 z.2) = unitGapMeasure := by
  rw [← unitGapMeasure_head_tail, Measure.map_map measurable_prepend
    ((measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i)))]
  have h : (fun z : ℕ → ℝ => prepend (z 0) (RealWalk.shift 1 z)) = id := by
    funext z i
    cases i with
    | zero => rfl
    | succ i => simp [prepend, RealWalk.shift, Nat.add_comm]
  change unitGapMeasure.map (fun z => prepend (z 0) (RealWalk.shift 1 z)) = unitGapMeasure
  rw [h, Measure.map_id]

private theorem residual_event {d : ℝ} (hd : 0 ≤ d) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    unitGapMeasure {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      ENNReal.ofReal (Real.exp (-d)) * unitGapMeasure A := by
  let F (z : ℝ × (ℕ → ℝ)) := (z.1 - d, z.2)
  have hF : Measurable F := (measurable_fst.sub_const d).prodMk measurable_snd
  have hp : Measurable (fun z : ℕ → ℝ => (z 0, RealWalk.shift 1 z)) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
  let D := (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) ⁻¹' A
  have hD : MeasurableSet D := measurable_prepend hA
  have htail : MeasurableSet (Ioi d ×ˢ (univ : Set (ℕ → ℝ))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpre : {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      (fun z => (z 0, RealWalk.shift 1 z)) ⁻¹' (F ⁻¹' D ∩ (Ioi d ×ˢ univ)) := by
    ext z
    simp [F, D, and_comm]
  rw [hpre, ← Measure.map_apply hp ((hF hD).inter htail), unitGapMeasure_head_tail,
    ← Measure.restrict_apply (hF hD), ← Measure.map_apply hF hD,
    ← Measure.prod_restrict, Measure.restrict_univ]
  have hmap : F = Prod.map (fun y : ℝ => y - d) id := rfl
  have hres := Measure.map_prod_map ((expMeasure 1).restrict (Ioi d)) unitGapMeasure
    (measurable_sub_const d) measurable_id
  rw [Measure.map_id, exponential_residual_law one_pos hd, one_mul,
    Measure.prod_smul_left] at hres
  rw [hmap, ← hres, Measure.smul_apply]
  rw [← Measure.map_apply measurable_prepend hA, prepend_map, smul_eq_mul]

/-- On the event of exactly `q` arrivals by `a`, the residual gap and all
following gaps have the original product law. -/
private theorem restart_event (q : ℕ) {a : ℝ} (ha : 0 ≤ a) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    unitGapMeasure {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = poissonMeasure a.toNNReal {q} * unitGapMeasure A := by
  let D : Set (ℝ × (ℕ → ℝ)) := {p | p.1 ≤ a ∧
    a - p.1 < p.2 0 ∧ prepend (p.2 0 - (a - p.1)) (RealWalk.shift 1 p.2) ∈ A}
  have hshift : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  have hm : Measurable (fun z : ℝ × (ℕ → ℝ) => prepend (z.2 0 - (a - z.1))
      (RealWalk.shift 1 z.2)) :=
    measurable_prepend.comp ((((measurable_pi_apply 0).comp measurable_snd).sub
      (measurable_const.sub measurable_fst)).prodMk
      (hshift.comp measurable_snd))
  have h₁ : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 ≤ a} :=
    measurableSet_le measurable_fst measurable_const
  have h₂ : MeasurableSet {p : ℝ × (ℕ → ℝ) | a - p.1 < p.2 0} :=
    measurableSet_lt (measurable_const.sub measurable_fst)
      ((measurable_pi_apply 0).comp measurable_snd)
  have hD : MeasurableSet D := h₁.inter (h₂.inter (hm hA))
  have hpre : {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) ⁻¹' D := by
    ext z
    change (RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
        prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z) ∈ A) ↔
      (RealWalk.partialSum z q ≤ a ∧ a - RealWalk.partialSum z q < z q ∧
        prepend (z q - (a - RealWalk.partialSum z q)) (RealWalk.shift 1 (RealWalk.shift q z)) ∈ A)
    have ht : a < RealWalk.partialSum z q + z q ↔ a - RealWalk.partialSum z q < z q := by
      constructor <;> intro h <;> linarith
    have hshift' : RealWalk.shift (q + 1) z = RealWalk.shift 1 (RealWalk.shift q z) := by
      funext i
      simp [RealWalk.shift, Nat.add_assoc]
    rw [show RealWalk.partialSum z (q + 1) = RealWalk.partialSum z q + z q from
      Finset.sum_range_succ _ _, ht, hshift',
      show RealWalk.partialSum z q + z q - a = z q - (a - RealWalk.partialSum z q) by ring]
  have hPair : Measurable (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) :=
    (RealWalk.measurable_partialSum _).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (q + i))
  rw [hpre, ← Measure.map_apply hPair hD, unitGapMeasure_split, Measure.prod_apply hD]
  let μ := unitGapMeasure.map fun z => RealWalk.partialSum z q
  calc
    _ = ∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x))) * unitGapMeasure A ∂μ := by
      rw [← lintegral_indicator measurableSet_Iic]
      apply lintegral_congr
      intro x
      by_cases hx : x ≤ a
      · rw [indicator_of_mem (show x ∈ Iic a from hx)]
        change unitGapMeasure {z | x ≤ a ∧ a - x < z 0 ∧
          prepend (z 0 - (a - x)) (RealWalk.shift 1 z) ∈ A} = _
        simp only [hx, true_and]
        exact residual_event (sub_nonneg.mpr hx) A hA
      · rw [indicator_of_notMem (show x ∉ Iic a from hx)]
        simp [D, hx]
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), first_count_mass q ha]

private theorem restart_partialSum (q : ℕ) (a : ℝ) (z : ℕ → ℝ) (m : ℕ) :
    RealWalk.partialSum (restart q a z) (m + 1) = RealWalk.partialSum z (q + (m + 1)) - a := by
  induction m with
  | zero => simp [RealWalk.partialSum, restart, prepend]
  | succ m ih =>
      rw [show RealWalk.partialSum (restart q a z) (m + 1 + 1) =
        RealWalk.partialSum (restart q a z) (m + 1) + restart q a z (m + 1) from
        Finset.sum_range_succ _ _, ih,
        show q + (m + 1 + 1) = q + (m + 1) + 1 by omega,
        show RealWalk.partialSum z (q + (m + 1) + 1) =
          RealWalk.partialSum z (q + (m + 1)) + z (q + (m + 1)) from
          Finset.sum_range_succ _ _]
      simp only [restart, prepend, RealWalk.shift, Nat.add_assoc, Nat.add_comm 1 m]
      ring

private def arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) : Set (ℕ → ℝ) :=
  {j | ∀ i, j (q i) ≤ t i ∧ t i < j (q i + 1)}

private theorem measurableSet_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) :
    MeasurableSet (arrivalCylinder t q) := by
  have h : arrivalCylinder t q = ⋂ i, {j | j (q i) ≤ t i ∧ t i < j (q i + 1)} := by
    ext j
    simp [arrivalCylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_pi_apply (q i)) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply (q i + 1)))

private theorem arrivalCylinder_succ {k : ℕ} (t : Fin (k + 1) → ℝ) (q : Fin (k + 1) → ℕ)
    (ht : Monotone t) (hq : Monotone q) (z : ℕ → ℝ)
    (hl : RealWalk.partialSum z (q 0) ≤ t 0) :
    (∀ i : Fin k, RealWalk.partialSum z (q i.succ) ≤ t i.succ ∧
      t i.succ < RealWalk.partialSum z (q i.succ + 1)) ↔
      RealWalk.partialSum (restart (q 0) (t 0) z) ∈
        arrivalCylinder (fun i => t i.succ - t 0) (fun i => q i.succ - q 0) := by
  apply forall_congr'
  intro i
  have ht' : t 0 ≤ t i.succ := ht (Fin.zero_le _)
  have hq' : q 0 ≤ q i.succ := hq (Fin.zero_le _)
  change (_ ∧ _) ↔
    (RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0) ≤ t i.succ - t 0 ∧
      t i.succ - t 0 < RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0 + 1))
  have hr := restart_partialSum (q 0) (t 0) z (q i.succ - q 0)
  rw [show q 0 + (q i.succ - q 0 + 1) = q i.succ + 1 by omega] at hr
  rw [hr, sub_lt_sub_iff_right]
  apply and_congr_left'
  cases he : q i.succ - q 0 with
  | zero =>
      rw [show q i.succ = q 0 by omega]
      have hzero : RealWalk.partialSum (restart (q 0) (t 0) z) 0 = 0 := by
        simp [RealWalk.partialSum]
      rw [hzero]
      exact iff_of_true (hl.trans ht') (sub_nonneg.mpr ht')
  | succ j =>
      rw [restart_partialSum, show q 0 + (j + 1) = q i.succ by omega, sub_le_sub_iff_right]

private theorem exp_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ)
    (htpos : ∀ i, 0 ≤ t i) (ht : Monotone t) (hq : Monotone q) :
    unitGapMeasure ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q) =
      ∏ i : Fin k,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  induction k with
  | zero =>
      simp [arrivalCylinder]
  | succ k ih =>
      let t' (i : Fin k) := t i.succ - t 0
      let q' (i : Fin k) := q i.succ - q 0
      let A := (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q'
      have hA : MeasurableSet A :=
        (Measurable.of_eval RealWalk.measurable_partialSum) (measurableSet_arrivalCylinder _ _)
      have hset : (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q =
          {z | RealWalk.partialSum z (q 0) ≤ t 0 ∧ t 0 < RealWalk.partialSum z (q 0 + 1) ∧
            restart (q 0) (t 0) z ∈ A} := by
        ext z
        simp only [mem_preimage, arrivalCylinder, mem_ofPred_eq, Fin.forall_fin_succ]
        constructor
        · rintro ⟨⟨hl, hu⟩, h⟩
          exact ⟨hl, hu, (arrivalCylinder_succ t q ht hq z hl).mp h⟩
        · rintro ⟨hl, hu, h⟩
          exact ⟨⟨hl, hu⟩, (arrivalCylinder_succ t q ht hq z hl).mpr h⟩
      rw [hset, restart_event (q 0) (htpos 0) A hA]
      have ht' : Monotone t' := fun _ _ hij =>
        sub_le_sub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _
      have hq' : Monotone q' := fun _ _ hij =>
        Nat.sub_le_sub_right (hq (Fin.succ_le_succ_iff.mpr hij)) _
      have htp' (i : Fin k) : 0 ≤ t' i := sub_nonneg.mpr (ht (Fin.zero_le _))
      change poissonMeasure (t 0).toNNReal {q 0} *
        unitGapMeasure ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q') = _
      rw [ih t' q' htp' ht' hq', Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, Nat.succ_sub_one,
        ↓reduceDIte, sub_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val = 0
      · simp only [dite_eq_left hi, sub_zero, t', q']
        rw [show (⟨i.val, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext hi, Nat.sub_zero]
      · simp only [dite_eq_right hi, t', q']
        have hidx : (⟨i.val - 1, by omega⟩ : Fin k).succ =
            (⟨i.val, by omega⟩ : Fin (k + 1)) := Fin.ext (by simp; omega)
        rw [hidx, sub_sub_sub_cancel_right]
        congr 2
        have hp : q 0 ≤ q (⟨i.val, by omega⟩ : Fin (k + 1)) := hq (Fin.zero_le _)
        have hs : q 0 ≤ q i.succ := hq (Fin.zero_le _)
        omega

private theorem unitSwitchCount_cylinder {l : ℕ} (t : Fin l → ℝ) (q : Fin l → ℕ)
    (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) (hq : Monotone q) :
    unitGapMeasure {z | ∀ i, unitSwitchCount z (t i) = q i} =
      ∏ i : Fin l,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  classical
  refine (measure_congr ?_).trans (exp_arrivalCylinder t q ht0 ht hq)
  filter_upwards [ae_goodGaps] with z hz
  apply propext
  change (∀ i, unitSwitchCount z (t i) = q i) ↔
    ∀ i, RealWalk.partialSum z (q i) ≤ t i ∧ t i < RealWalk.partialSum z (q i + 1)
  apply forall_congr'
  intro i
  rw [unitSwitchCount, regularGaps, ite_eq_left hz,
    switchIndex_eq_iff (strictMono_partialSum_of_pos hz.1) hz.2]
  refine and_congr_left' ⟨?_, Or.inr⟩
  rintro (he | h)
  · simpa [he, RealWalk.partialSum] using ht0 i
  · exact h

private def previous {α : Type*} [Zero α] {l : ℕ}
    (s : Fin l → α) (i : Fin l) : α :=
  if h : i.val = 0 then 0 else s ⟨i.val - 1, by omega⟩

private theorem map_unitSwitchCount_increments {l : ℕ} (t : Fin l → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) :
    unitGapMeasure.map (fun z i => unitSwitchCount z (t i) - previous (fun j => unitSwitchCount z (t j)) i) =
      Measure.pi (fun i => poissonMeasure (t i - previous t i).toNNReal) := by
  let I (z : ℕ → ℝ) (i : Fin l) := unitSwitchCount z (t i) - previous (fun j => unitSwitchCount z (t j)) i
  have hm : Measurable I := by
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((measurable_unitSwitchCount.comp (measurable_id.prodMk measurable_const)).prodMk
        (show Measurable (fun z => previous (fun j => unitSwitchCount z (t j)) i) by
          by_cases hi : i.val = 0
          · simp only [previous, dite_eq_left hi]
            exact measurable_const
          · simp only [previous, dite_eq_right hi]
            exact measurable_unitSwitchCount.comp (measurable_id.prodMk measurable_const)))
  change unitGapMeasure.map I = _
  apply Measure.ext_of_singleton
  intro y
  let y' (k : ℕ) := if hk : k < l then y ⟨k, hk⟩ else 0
  let q (i : Fin l) := ∑ k ∈ Finset.range (i.val + 1), y' k
  have hq : Monotone q := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      (fun _ _ _ => zero_le)
  have hstep (i : Fin l) : q i = previous q i + y i := by
    change (∑ k ∈ Finset.range (i.val + 1), y' k) = previous q i + y i
    rw [Finset.sum_range_succ]
    dsimp only [y']
    rw [dite_eq_left i.isLt]
    by_cases hi : i.val = 0
    · simp [previous, hi]
      congr 1
      exact Fin.ext hi.symm
    · simp only [previous, dite_eq_right hi, q]
      rw [show i.val - 1 + 1 = i.val by omega]
  have hpre : I ⁻¹' {y} = {z | ∀ i, unitSwitchCount z (t i) = q i} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro h
      have hx (k : ℕ) : ∀ hk : k < l, unitSwitchCount z (t ⟨k, hk⟩) = q ⟨k, hk⟩ := by
        intro hk
        induction k using Nat.strong_induction_on with
        | h k ih =>
          let i : Fin l := ⟨k, hk⟩
          have hi := congrFun h i
          change unitSwitchCount z (t i) - previous (fun j => unitSwitchCount z (t j)) i = y i at hi
          have he : previous (fun j => unitSwitchCount z (t j)) i = previous q i := by
            by_cases h₀ : k = 0
            · simp [previous, i, h₀]
            · simp only [previous, i, dite_eq_right h₀]
              exact ih (k - 1) (by omega) (by omega)
          have hle : previous (fun j => unitSwitchCount z (t j)) i ≤ unitSwitchCount z (t i) := by
            unfold previous
            split_ifs
            · simp
            · exact monotone_unitSwitchCount z (ht (by exact Nat.sub_le _ _))
          change unitSwitchCount z (t i) = q i
          rw [hstep, ← he]
          omega
      exact fun i => hx i.val i.isLt
    · intro h
      funext i
      have he : previous (fun j => unitSwitchCount z (t j)) i = previous q i := by
        unfold previous
        split_ifs
        · rfl
        · exact h _
      change unitSwitchCount z (t i) - previous (fun j => unitSwitchCount z (t j)) i = y i
      rw [h, he, hstep]
      omega
  rw [Measure.map_apply hm (measurableSet_singleton _), hpre, Measure.pi_singleton,
    unitSwitchCount_cylinder t q ht0 ht hq]
  apply Finset.prod_congr rfl
  intro i _
  change poissonMeasure (t i - previous t i).toNNReal {q i - previous q i} = _
  rw [hstep]
  simp

private theorem map_unitSwitchCount_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    unitGapMeasure.map (fun z => unitSwitchCount z t - unitSwitchCount z s) =
      poissonMeasure (t - s).toNNReal := by
  let u : Fin 2 → ℝ := ![s, t]
  have hu₀ (i : Fin 2) : 0 ≤ u i := by fin_cases i <;> simp [u, hs, hs.trans hst]
  have hu : Monotone u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [u]
  let I (z : ℕ → ℝ) (i : Fin 2) := unitSwitchCount z (u i) - previous (fun j => unitSwitchCount z (u j)) i
  have hmap := map_unitSwitchCount_increments u hu₀ hu
  change unitGapMeasure.map I = _ at hmap
  have hm (i : Fin 2) : Measurable (fun z => unitSwitchCount z (u i)) :=
    measurable_unitSwitchCount.comp (measurable_id.prodMk measurable_const)
  have hI : Measurable I := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · simpa [I, previous] using hm 0
    · exact (hm 1).sub (hm 0)
  have heval := congrArg (Measure.map (fun z : Fin 2 → ℕ => z 1)) hmap
  rw [Measure.map_map (measurable_pi_apply _) hI, (measurePreserving_eval _ 1).map_eq] at heval
  simpa [I, u, previous, Function.comp_def] using heval

private theorem unitSwitchCount_hasIndepIncrements :
    HasIndepIncrements (fun t z => (unitSwitchCount z t : ℝ)) unitGapMeasure := by
  intro n t ht
  let u (i : Fin (n + 1)) := max 0 (t i)
  let I (z : ℕ → ℝ) (i : Fin (n + 1)) := unitSwitchCount z (u i) -
    previous (fun j => unitSwitchCount z (u j)) i
  have hmap := map_unitSwitchCount_increments u (fun _ => le_max_left _ _)
    (fun _ _ hij => max_le_max_left _ (ht hij))
  change unitGapMeasure.map I = _ at hmap
  have hm (i : Fin (n + 1)) : Measurable (I · i) := by
    unfold I
    apply Measurable.sub (measurable_unitSwitchCount.comp (measurable_id.prodMk measurable_const))
    by_cases hi : i.val = 0
    · simp only [previous, dite_eq_left hi]
      exact measurable_const
    · simp only [previous, dite_eq_right hi]
      exact measurable_unitSwitchCount.comp (measurable_id.prodMk measurable_const)
  have hI := Measurable.of_eval hm
  have hlaw (i : Fin (n + 1)) :
      unitGapMeasure.map (I · i) = poissonMeasure (u i - previous u i).toNNReal :=
    calc
      _ = (unitGapMeasure.map I).map (fun z => z i) :=
        (Measure.map_map (measurable_pi_apply i) hI).symm
      _ = _ := by rw [hmap, (measurePreserving_eval _ i).map_eq]
  have hind : iIndepFun (fun i z => I z i) unitGapMeasure := by
    apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).mpr
    simpa only [hlaw] using hmap
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hh := (hind.precomp (Fin.succ_injective n)).comp (fun _ => (Nat.cast : ℕ → ℝ))
    (fun _ => hcast)
  have heq (i : Fin n) (z : ℕ → ℝ) :
      ((I z i.succ : ℕ) : ℝ) = (unitSwitchCount z (t i.succ) : ℝ) - unitSwitchCount z (t i.castSucc) := by
    have he (r : ℝ) : unitSwitchCount z (max 0 r) = unitSwitchCount z r := by
      rcases le_total 0 r with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, unitSwitchCount_nonpos z le_rfl, unitSwitchCount_nonpos z h]
    have hprev : previous (fun j => unitSwitchCount z (u j)) i.succ = unitSwitchCount z (u i.castSucc) := by
      unfold previous
      have hi : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      rw [dite_eq_right hi]
      rfl
    rw [show I z i.succ = unitSwitchCount z (u i.succ) - unitSwitchCount z (u i.castSucc) by
      dsimp only [I]
      rw [hprev]]
    simp only [u, he]
    exact Nat.cast_sub (monotone_unitSwitchCount z (ht (Fin.castSucc_le_succ i)))
  simpa only [Function.comp_def, heq] using hh

public section

/-- The probability law of independent unit exponential gaps. -/
noncomputable def gapLaw : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨unitGapMeasure, unitGapMeasure_isProbabilityMeasure⟩

/-- The number of switches up to time `t` when the clock is run at rate `rate`. -/
noncomputable def switchCount (rate : ℝ) (g : ℕ → ℝ) (t : ℝ≥0) : ℕ :=
  unitSwitchCount g (rate * (t : ℝ))

theorem measurable_switchCount (rate : ℝ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ≥0 => switchCount rate p.1 p.2) :=
  measurable_unitSwitchCount.comp (measurable_fst.prodMk (by fun_prop))

theorem switchCount_zero (rate : ℝ) (g : ℕ → ℝ) : switchCount rate g 0 = 0 := by
  simpa [switchCount] using unitSwitchCount_nonpos g (t := 0) le_rfl

theorem monotone_switchCount {rate : ℝ} (hrate : 0 ≤ rate) (g : ℕ → ℝ) :
    Monotone (switchCount rate g) :=
  (monotone_unitSwitchCount g).comp fun _ _ h => mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) hrate

/-- Applying any fixed map to the discrete switch count gives a càdlàg path. -/
theorem isCadlag_switchCount_comp {E : Type*} [TopologicalSpace E]
    {rate : ℝ} (hrate : 0 < rate) (g : ℕ → ℝ) (F : ℕ → E) :
    IsCadlag (fun t => F (switchCount rate g t)) :=
  isCadlag_switchIndex_comp (by fun_prop)
    (fun _ _ h => mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr h) hrate)
    (strictMono_partialSum_of_pos (regularGaps_good g).1) (regularGaps_good g).2 F

theorem hasIndepIncrements_switchCount {rate : ℝ} (hrate : 0 ≤ rate) :
    HasIndepIncrements (fun (t : ℝ≥0) g => (switchCount rate g t : ℝ)) (gapLaw : Measure _) := by
  intro k a ha
  exact unitSwitchCount_hasIndepIncrements k (fun i => rate * (a i : ℝ))
    (fun _ _ h => mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ha h)) hrate)

theorem map_switchCount_increment {rate : ℝ} (hrate : 0 ≤ rate) {s t : ℝ≥0} (hst : s ≤ t) :
    (gapLaw : Measure _).map (fun g => switchCount rate g t - switchCount rate g s) =
      poissonMeasure (rate * ((t : ℝ) - s)).toNNReal := by
  have he := map_unitSwitchCount_increment (mul_nonneg hrate s.2)
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) hrate)
  rw [← mul_sub] at he
  exact he

theorem ae_gapLaw_good :
    ∀ᵐ g ∂(gapLaw : Measure _), (∀ i, 0 < g i) ∧ Tendsto (RealWalk.partialSum g) atTop atTop :=
  ae_goodGaps

theorem switchCount_eq_iff {rate : ℝ} {g : ℕ → ℝ}
    (hg : (∀ i, 0 < g i) ∧ Tendsto (RealWalk.partialSum g) atTop atTop)
    (t : ℝ≥0) (k : ℕ) :
    switchCount rate g t = k ↔
      (k = 0 ∨ RealWalk.partialSum g k ≤ rate * t) ∧ rate * t < RealWalk.partialSum g (k + 1) := by
  classical
  simpa only [switchCount, unitSwitchCount, regularGaps, ite_eq_left (show g ∈ goodGaps from hg)] using
    switchIndex_eq_iff (strictMono_partialSum_of_pos hg.1) hg.2 (rate * t) k

/-- The first switch time, in Lévy time units. -/
@[expose] noncomputable def firstSwitch (rate : ℝ) (g : ℕ → ℝ) : ℝ≥0 :=
  (g 0 / rate).toNNReal

theorem measurable_firstSwitch (rate : ℝ) : Measurable (firstSwitch rate) :=
  measurable_real_toNNReal.comp ((measurable_pi_apply (X := fun _ : ℕ => ℝ) 0).div_const rate)

theorem map_firstSwitch_head_tail {rate : ℝ} (hrate : 0 < rate) :
    (gapLaw : Measure _).map (fun g => (firstSwitch rate g, RealWalk.shift 1 g)) =
      (switchTimeLaw (-rate)).prod (gapLaw : Measure _) := by
  let G (x : ℝ) := (x / rate).toNNReal
  have hG : Measurable G := measurable_real_toNNReal.comp (measurable_id.div_const rate)
  have hscaled : (expMeasure 1).map G = switchTimeLaw (-rate) := by
    let := isProbabilityMeasure_expMeasure (r := 1) one_pos
    let := isProbabilityMeasure_switchTimeLaw (a := -rate) (neg_lt_zero.mpr hrate)
    refine ext_of_generate_finite (range Ioi)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi (α := ℝ≥0)))
      isPiSystem_Ioi ?_ (by simp [Measure.map_apply hG])
    rintro _ ⟨t, rfl⟩
    rw [Measure.map_apply hG measurableSet_Ioi, switchTimeLaw_Ioi (neg_lt_zero.mpr hrate)]
    have he : G ⁻¹' Ioi t = Ioi ((t : ℝ) * rate) := by
      ext x
      exact Real.lt_toNNReal_iff_coe_lt.trans (lt_div_iff₀ hrate)
    rw [he]
    exact (expMeasure_Ioi_of_nonneg (r := 1) (x := (t : ℝ) * rate) one_pos
      (mul_nonneg t.2 hrate.le)).trans (by simp)
  let := unitGapMeasure_isProbabilityMeasure
  change Measure.map (Prod.map G id ∘ fun g => (g 0, RealWalk.shift 1 g)) unitGapMeasure = _
  rw [← Measure.map_map (hG.prodMap measurable_id) (measurable_pi_apply 0 |>.prodMk
    (RealWalk.measurable_shift 1)), unitGapMeasure_head_tail, ← Measure.map_prod_map _ _ hG measurable_id,
    hscaled, Measure.map_id]
  rfl

theorem switchCount_before_first {rate : ℝ} (hrate : 0 < rate) {g : ℕ → ℝ}
    (hg : (∀ i, 0 < g i) ∧ Tendsto (RealWalk.partialSum g) atTop atTop) {t : ℝ≥0}
    (ht : t < firstSwitch rate g) : switchCount rate g t = 0 := by
  apply (switchCount_eq_iff hg t 0).mpr
  refine ⟨Or.inl rfl, ?_⟩
  have ht' : (t : ℝ) < g 0 / rate := Real.lt_toNNReal_iff_coe_lt.mp ht
  simpa [RealWalk.partialSum, mul_comm rate] using (lt_div_iff₀ hrate).mp ht'

/-- Immediately at the first switch the count advances by one. All subsequent
counts are obtained from the tail sequence of gaps. -/
theorem switchCount_restart {rate : ℝ} (hrate : 0 < rate) {g : ℕ → ℝ}
    (hg : (∀ i, 0 < g i) ∧ Tendsto (RealWalk.partialSum g) atTop atTop) (s : ℝ≥0) :
    switchCount rate g (firstSwitch rate g + s) = 1 + switchCount rate (RealWalk.shift 1 g) s := by
  have hspos : ∀ i, 0 < RealWalk.shift 1 g i := fun i => hg.1 (1 + i)
  have hsdiv : Tendsto (RealWalk.partialSum (RealWalk.shift 1 g)) atTop atTop := by
    have he (n : ℕ) : RealWalk.partialSum (RealWalk.shift 1 g) n =
        RealWalk.partialSum g (1 + n) - g 0 := by
      rw [RealWalk.partialSum_add, RealWalk.blockSum_eq_partialSum_shift]
      simp [RealWalk.partialSum]
    change Tendsto (fun n => RealWalk.partialSum (RealWalk.shift 1 g) n) atTop atTop
    simp_rw [he]
    have ha : Tendsto (fun n : ℕ => 1 + n) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat 1
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right _ (-g 0) (hg.2.comp ha)
  let n := switchCount rate (RealWalk.shift 1 g) s
  obtain ⟨hL, hR⟩ := (switchCount_eq_iff ⟨hspos, hsdiv⟩ s n).mp rfl
  have hL' : RealWalk.partialSum (RealWalk.shift 1 g) n ≤ rate * s := by
    rcases hL with hn | hL
    · simpa [hn, RealWalk.partialSum] using mul_nonneg hrate.le s.2
    · exact hL
  have hd : rate * (firstSwitch rate g : ℝ) = g 0 := by
    rw [firstSwitch, Real.coe_toNNReal _ (div_nonneg (hg.1 0).le hrate.le)]
    field_simp
  have hsum (k : ℕ) : RealWalk.partialSum g (1 + k) =
      g 0 + RealWalk.partialSum (RealWalk.shift 1 g) k := by
    rw [RealWalk.partialSum_add, RealWalk.blockSum_eq_partialSum_shift]
    simp [RealWalk.partialSum]
  apply (switchCount_eq_iff hg _ _).mpr
  simp only [NNReal.coe_add, mul_add, hd, hsum, add_le_add_iff_left]
  exact ⟨Or.inr hL', by
    change g 0 + rate * (s : ℝ) < RealWalk.partialSum g (1 + n + 1)
    rw [add_assoc, hsum]
    exact add_lt_add_right hR _⟩

end

end GrowthFragmentationMartingales.N13
