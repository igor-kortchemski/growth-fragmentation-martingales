/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SpinePopulationReadback
public import BGW.Probability.MassPartition

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open BGW.Probability

/-- The counting measure of the positive members of an indexed population. -/
noncomputable def pointPopulation {ι : Type*} (z : ι → ℝ) : Measure ℝ :=
  Measure.sum fun i => liveAtom (z i)

theorem pointPopulation_Ioi {ι : Type*} (z : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    pointPopulation z (Ioi a) = ({i | a < z i} : Set ι).encard := by
  classical
  rw [pointPopulation, Measure.sum_apply _ measurableSet_Ioi, ← ENNReal.tsum_set_one]
  rw [tsum_subtype ({i | a < z i} : Set ι) (fun _ => (1 : ℝ≥0∞))]
  apply tsum_congr
  intro i
  by_cases h : a < z i
  · rw [liveAtom, ite_eq_left (ha.trans_lt h), Measure.dirac_apply' _ measurableSet_Ioi]
    simp [h]
  · by_cases hi : 0 < z i
    · rw [liveAtom, ite_eq_left hi, Measure.dirac_apply' _ measurableSet_Ioi]
      simp [h]
    · simp [liveAtom, h, hi]

private theorem lt_apply_iff_encard {r : ℕ → ℝ≥0} (hr : Antitone r) (a : ℝ≥0) (n : ℕ) :
    a < r n ↔ (n : ℕ∞) < {j | a < r j}.encard := by
  constructor
  · intro hn
    have hc : ((n + 1 : ℕ) : ℕ∞) ≤ {j | a < r j}.encard := by
      rw [← Nat.encard_range (n + 1)]
      exact encard_mono fun j hj => hn.trans_le (hr (Nat.le_of_lt_succ hj))
    exact (by exact_mod_cast Nat.lt_succ_self n : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)).trans_le hc
  · intro h
    by_contra hn
    apply h.not_ge
    rw [← Nat.encard_range n]
    apply encard_mono
    intro j hj
    by_contra hj'
    exact hn (hj.trans_le (hr (Nat.le_of_not_gt hj')))

/-- Rank positive sizes by ranking their (q)-powers as summable masses.
This identifies the frozen point-measure rank with the decreasing rearrangement
for every positive exponent, including powers below one. -/
theorem rankedAtom_pointPopulation {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {q : ℝ} (hq : 0 < q) (hs : Summable fun i => (z i ^ q).toNNReal) (k : ℕ) :
    rankedAtom (pointPopulation z) k =
      (rankedMasses (fun i => (z i ^ q).toNNReal) k : ℝ) ^ (1 / q) := by
  classical
  let m (i : ι) := (z i ^ q).toNNReal
  let r := rankedMasses m k
  let b := (r : ℝ) ^ (1 / q)
  have hb : 0 ≤ b := Real.rpow_nonneg r.2 _
  have hbpow : b ^ q = (r : ℝ) := by
    change ((r : ℝ) ^ (1 / q)) ^ q = _
    calc
      _ = (r : ℝ) ^ ((1 / q) * q) := (Real.rpow_mul (show 0 ≤ (r : ℝ) from r.2) _ _).symm
      _ = _ := by rw [one_div_mul_cancel hq.ne', Real.rpow_one]
  have hcount {a : ℝ} (ha : 0 < a) :
      (k : ℝ≥0∞) < pointPopulation z (Ioi a) ↔ a < b := by
    let d := (a ^ q).toNNReal
    have hd : 0 < d := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha _)
    have hset : {i | a < z i} = {i | d < m i} := by
      ext i
      change a < z i ↔ (a ^ q).toNNReal < (z i ^ q).toNNReal
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _),
        Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _),
        Real.rpow_lt_rpow_iff ha.le (hz i) hq]
    rw [pointPopulation_Ioi z ha.le, hset, ← ENat.toENNReal_coe, ENat.toENNReal_lt]
    change (k : ℕ∞) < exceedance m d ↔ _
    rw [← exceedance_rankedMasses (m := m) hs hd]
    rw [exceedance, ← lt_apply_iff_encard antitone_rankedMasses d k]
    change d < r ↔ a < b
    rw [← NNReal.coe_lt_coe, show (d : ℝ) = a ^ q from Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _),
      ← hbpow, Real.rpow_lt_rpow_iff ha.le hb hq]
  let S := {a : ℝ | 0 < a ∧ (k : ℝ≥0∞) < pointPopulation z (Ici a)} ∪ {0}
  have hub : ∀ a ∈ S, a ≤ b := by
    intro a ha
    rcases ha with ha | ha
    · by_contra! h
      obtain ⟨d, hbd, hda⟩ := exists_between h
      have hd := hb.trans_lt hbd
      have hmono := measure_mono (μ := pointPopulation z) (Ici_subset_Ioi.mpr hda)
      exact hbd.not_gt ((hcount hd).mp (ha.2.trans_le hmono))
    · simpa only [mem_singleton_iff.mp ha] using hb
  have hS : BddAbove S := ⟨b, hub⟩
  have hS₀ : (0 : ℝ) ∈ S := Or.inr rfl
  change sSup S = b
  refine le_antisymm (csSup_le ⟨0, hS₀⟩ hub) ?_
  by_contra! h
  obtain ⟨a, hsa, hab⟩ := exists_between h
  have ha := (le_csSup hS hS₀).trans_lt hsa
  have hgood : a ∈ S := Or.inl ⟨ha, ((hcount ha).mpr hab).trans_le (measure_mono Ioi_subset_Ici_self)⟩
  exact hsa.not_ge (le_csSup hS hgood)

/-- The ranked point population has the same total (q)-power as the input family. -/
theorem rankedAtom_pointPopulation_power {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {q : ℝ} (hq : 0 < q) (hs : Summable fun i => (z i ^ q).toNNReal) :
    (Summable fun k => |rankedAtom (pointPopulation z) k| ^ q) ∧
      (∑' k, |rankedAtom (pointPopulation z) k| ^ q) = ∑' i, z i ^ q := by
  have he (k : ℕ) : |rankedAtom (pointPopulation z) k| ^ q =
      (rankedMasses (fun i => (z i ^ q).toNNReal) k : ℝ) := by
    rw [rankedAtom_pointPopulation z hz hq hs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  simp_rw [he]
  refine ⟨(NNReal.summable_coe).mpr (summable_rankedMasses hs), ?_⟩
  rw [tsum_coe_rankedMasses hs]
  exact tsum_congr fun i => Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _)

private theorem liveAtom_max_zero (a : ℝ) : liveAtom (max a 0) = liveAtom a := by
  by_cases ha : 0 < a
  · rw [max_eq_left ha.le]
  · simp [max_eq_right (not_lt.mp ha), liveAtom, ha]

private theorem rankedAtom_power_of_finite {ι : Type*} (z : ι → ℝ)
    {q : ℝ} (hq : 0 < q) (hs : (∑' i, N20.birthWeight q (z i)) ≠ ⊤) :
    (Summable fun k => |rankedAtom (pointPopulation z) k| ^ q) ∧
      ENNReal.ofReal (∑' k, |rankedAtom (pointPopulation z) k| ^ q) =
        ∑' i, N20.birthWeight q (z i) := by
  let v (i : ι) := max (z i) 0
  have hnon (i : ι) : 0 ≤ v i := le_max_right _ _
  have hp (i : ι) : ENNReal.ofReal (v i ^ q) = N20.birthWeight q (z i) := by
    by_cases h : 0 < z i
    · simp [v, max_eq_left h.le, N20.birthWeight, h]
    · simp [v, max_eq_right (not_lt.mp h), N20.birthWeight, h, Real.zero_rpow hq.ne']
  have hm : Summable fun i => (v i ^ q).toNNReal :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by
      change (∑' i, ENNReal.ofReal (v i ^ q)) ≠ ⊤
      simpa only [hp] using hs)
  have he : pointPopulation v = pointPopulation z := by
    unfold pointPopulation
    congr 1
    exact funext fun i => liveAtom_max_zero (z i)
  obtain ⟨h₁, h₂⟩ := rankedAtom_pointPopulation_power v hnon hq hm
  rw [← he]
  refine ⟨h₁, ?_⟩
  rw [h₂, ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (hnon i) _)]
  · exact tsum_congr hp
  · have hh (i : ι) : ((v i ^ q).toNNReal : ℝ) = v i ^ q :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (hnon i) _)
    simpa only [hh] using NNReal.summable_coe.mpr hm

theorem pop_eq_pointPopulation (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    pop α x y ζ t = pointPopulation (fun u => cellAt α x y ζ u t) := by
  classical
  ext S hS
  rw [pop, Measure.map_apply measurable_fst hS, enrichedPop, pointPopulation,
    Measure.sum_apply _ (measurable_fst hS), Measure.sum_apply _ hS]
  apply tsum_congr
  intro u
  by_cases h : 0 < cellAt α x y ζ u t
  · simp only [liveAtom, h, ite_true, Measure.dirac_apply' _ (measurable_fst hS),
      Measure.dirac_apply' _ hS, indicator_apply, mem_preimage, Pi.one_apply]
  · simp [liveAtom, h]

theorem popE_eq_pointPopulation (α : ℝ) (Z : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) :
    popE α Z y ζ t = pointPopulation (fun u => cellAtE α Z y ζ u t) := by
  classical
  unfold popE pointPopulation
  congr 1
  funext u
  by_cases hb : birthTimeE α Z y ζ u ≤ t
  · simp [hb, cellAtE, liveAtom]
  · simp [hb, cellAtE, liveAtom]

/-- Ranking a finite-power population preserves its power sum. -/
theorem rankedAtom_pop_power (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0)
    {q : ℝ} (hq : 0 < q) (h : popSum α x y ζ q t ≠ ⊤) :
    (Summable fun k => |rankedAtom (pop α x y ζ t) k| ^ q) ∧
      ENNReal.ofReal (∑' k, |rankedAtom (pop α x y ζ t) k| ^ q) = popSum α x y ζ q t := by
  rw [pop_eq_pointPopulation]
  exact rankedAtom_power_of_finite _ hq h

/-- Ranking a finite-power entrance population preserves its power sum. -/
theorem rankedAtom_popE_power (α : ℝ) (Z : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0)
    {q : ℝ} (hq : 0 < q) (h : popSumE α Z y ζ q t ≠ ⊤) :
    (Summable fun k => |rankedAtom (popE α Z y ζ t) k| ^ q) ∧
      ENNReal.ofReal (∑' k, |rankedAtom (popE α Z y ζ t) k| ^ q) = popSumE α Z y ζ q t := by
  rw [popE_eq_pointPopulation, popSumE_eq_tsum] at *
  exact rankedAtom_power_of_finite _ hq h

/-- The ranked coordinate is stable under uniformly small perturbations
of the cell masses on a common index set. -/
theorem rankedAtom_pointPopulation_le_add {ι : Type*} {a b : ι → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, a i ≤ b i + d) (k : ℕ)
    (hb : BddAbove ({z : ℝ | 0 < z ∧ (k : ℝ≥0∞) < pointPopulation b (Ici z)} ∪ {0})) :
    rankedAtom (pointPopulation a) k ≤ rankedAtom (pointPopulation b) k + d := by
  let S (v : ι → ℝ) := {z : ℝ | 0 < z ∧ (k : ℝ≥0∞) < pointPopulation v (Ici z)} ∪ {0}
  have hz (v : ι → ℝ) : 0 ∈ S v := Or.inr rfl
  change sSup (S a) ≤ sSup (S b) + d
  apply csSup_le ⟨0, hz a⟩
  intro z hz'
  have hb₀ : 0 ≤ sSup (S b) := le_csSup hb (hz b)
  by_contra! hbad
  obtain ⟨e, he, he'⟩ := exists_between hbad
  have hed : 0 < e - d := sub_pos.mpr (lt_of_le_of_lt (le_add_of_nonneg_left hb₀) he)
  rcases hz' with hz' | hz'
  · have hsa : pointPopulation a (Ici z) ≤ pointPopulation a (Ioi e) :=
      measure_mono (Ici_subset_Ioi.mpr he')
    have hab : pointPopulation a (Ioi e) ≤ pointPopulation b (Ioi (e - d)) := by
      rw [pointPopulation_Ioi _ (by linarith : 0 ≤ e), pointPopulation_Ioi _ hed.le, ENat.toENNReal_le]
      apply encard_mono
      intro i hi
      have hh := h i
      change e < a i at hi
      change e - d < b i
      linarith
    have hm : e - d ∈ S b := Or.inl ⟨hed, hz'.2.trans_le
      (hsa.trans (hab.trans (measure_mono Ioi_subset_Ici_self)))⟩
    linarith [le_csSup hb hm]
  · have : z = 0 := hz'
    linarith

/-- Coordinate convergence and convergence of the power sums imply
convergence for the `ℓ^q` distance on nonnegative sequences. -/
theorem tendsto_lqDist_zero_of_powerSum {ι : Type*} {p : Filter ι}
    {a : ι → ℕ → ℝ} {b : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (hn : ∀ i, 0 ≤ b i) (hs : Summable fun i => b i ^ q)
    (ha : ∀ᶠ j in p, (∀ i, 0 ≤ a j i) ∧ Summable (fun i => a j i ^ q))
    (hc : ∀ i, Tendsto (fun j => a j i) p (𝓝 (b i)))
    (ht : Tendsto (fun j => ∑' i, a j i ^ q) p (𝓝 (∑' i, b i ^ q))) :
    Tendsto (fun j => lqDist q (a j) b) p (𝓝 0) := by
  have hr : 0 < min 1 (1 / q) := lt_min one_pos (one_div_pos.mpr hq)
  have hsum : Tendsto (fun j => ∑' i, |a j i - b i| ^ q) p (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun e he => Eventually.of_forall fun j => he.trans_le
      (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), ?_⟩
    intro e he
    have ht₀ := Metric.tendsto_nhds.mp hs.hasSum (e / 4) (by linarith)
    obtain ⟨S, hS⟩ := ht₀.exists
    have htail : (∑' i : (Sᶜ : Set ℕ), b i.1 ^ q) < e / 4 := by
      have heq := hs.sum_add_tsum_compl (s := S)
      rw [Real.dist_eq, abs_lt] at hS
      linarith [hS.1]
    have hfinite : Tendsto (fun j => ∑ i ∈ S, a j i ^ q) p (𝓝 (∑ i ∈ S, b i ^ q)) :=
      tendsto_finsetSum _ (fun i _ => (hc i).rpow_const (Or.inr hq.le))
    have htS := (ht.sub hfinite).eventually (eventually_lt_nhds
      (show (∑' i, b i ^ q) - ∑ i ∈ S, b i ^ q < e / 4 by
        linarith [hs.sum_add_tsum_compl (s := S)]))
    have hf : Tendsto (fun j => ∑ i ∈ S, |a j i - b i| ^ q) p (𝓝 0) := by
      have hh (i : ℕ) : Tendsto (fun j => |a j i - b i| ^ q) p (𝓝 0) := by
        simpa only [sub_self, abs_zero, Real.zero_rpow hq.ne'] using
          ((hc i).sub_const (b i)).abs.rpow_const (Or.inr hq.le)
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun i _ => hh i)
    filter_upwards [ha, htS, hf.eventually (eventually_lt_nhds (show (0 : ℝ) < e / 4 by linarith))]
      with j hj hjt hjf
    have hle (i : ℕ) : |a j i - b i| ^ q ≤ a j i ^ q + b i ^ q := by
      by_cases h : a j i ≤ b i
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact (Real.rpow_le_rpow (sub_nonneg.mpr h) (by linarith [hj.1 i]) hq.le).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (hj.1 i) _))
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        exact (Real.rpow_le_rpow (sub_nonneg.mpr (le_of_not_ge h)) (by linarith [hn i]) hq.le).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (hn i) _))
    have hsd := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (abs_nonneg _) _) hle (hj.2.add hs)
    let A (i : (Sᶜ : Set ℕ)) := a j i.1 ^ q
    let B (i : (Sᶜ : Set ℕ)) := b i.1 ^ q
    let D (i : (Sᶜ : Set ℕ)) := |a j i.1 - b i.1| ^ q
    have hA : Summable A := hj.2.subtype _
    have hB : Summable B := hs.subtype _
    have hD : Summable D := hsd.subtype _
    have hle' : (∑' i, D i) ≤ (∑' i, A i) + ∑' i, B i := by
      rw [← hA.tsum_add hB]
      exact hD.tsum_le_tsum (fun i => hle i.1) (hA.add hB)
    change (∑' i : (Sᶜ : Set ℕ), |a j i.1 - b i.1| ^ q) ≤
      (∑' i : (Sᶜ : Set ℕ), a j i.1 ^ q) + ∑' i : (Sᶜ : Set ℕ), b i.1 ^ q at hle'
    change (∑ i ∈ S, |a j i - b i| ^ q) < e / 4 at hjf
    change (∑' i, a j i ^ q) - (∑ i ∈ S, a j i ^ q) < e / 4 at hjt
    rw [← hsd.sum_add_tsum_compl (s := S)]
    linarith [hj.2.sum_add_tsum_compl (s := S)]
  simpa only [lqDist, Real.zero_rpow hr.ne'] using hsum.rpow_const (Or.inr hr.le)

theorem rankedAtom_bddAbove_of_powerSummable {ι : Type*} {z : ι → ℝ} {q : ℝ}
    (hq : 0 < q) (hz : ∀ i, 0 ≤ z i) (hs : Summable fun i => (z i ^ q).toNNReal) (k : ℕ) :
    BddAbove ({a : ℝ | 0 < a ∧ (k : ℝ≥0∞) < pointPopulation z (Ici a)} ∪ {0}) := by
  let f (i : ι) := (z i ^ q).toNNReal
  let b := ((∑' i, f i : ℝ≥0) : ℝ) ^ (1 / q)
  have hbn : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have hb (i : ι) : z i ≤ b := by
    have h₁ : z i ^ q ≤ ((∑' i, f i : ℝ≥0) : ℝ) := by
      simpa only [f, Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _)] using
        (NNReal.coe_le_coe.mpr (hs.le_tsum i (fun _ _ => zero_le)))
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (hz i) _) h₁ (one_div_nonneg.mpr hq.le)
    rwa [← Real.rpow_mul (hz i), mul_one_div_cancel hq.ne', Real.rpow_one] at hh
  refine ⟨b, fun a ha => ?_⟩
  rcases ha with ha | ha
  · by_contra! h
    obtain ⟨c, hc, hca⟩ := exists_between h
    have hzero : pointPopulation z (Ioi c) = 0 := by
      rw [pointPopulation_Ioi _ (hbn.trans hc.le), show {i | c < z i} = ∅ by
        ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact not_lt.mpr ((hb i).trans hc.le)]
      simp
    have hh := measure_mono (μ := pointPopulation z) (Ici_subset_Ioi.mpr hca)
    rw [hzero] at hh
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ k from zero_le)) (ha.2.trans_le hh)
  · simpa only [mem_singleton_iff.mp ha] using hbn

/-- Uniform convergence of the underlying masses and convergence of their
power sums imply convergence of the ranked populations in `ℓ^q`. -/
theorem tendsto_lqDist_rankedAtom_pointPopulation {ι κ : Type*} {p : Filter κ}
    {a : κ → ι → ℝ} {b : ι → ℝ} {q : ℝ} (hq : 0 < q)
    (hn : ∀ i, 0 ≤ b i) (hs : Summable fun i => (b i ^ q).toNNReal)
    (ha : ∀ᶠ j in p, (∀ i, 0 ≤ a j i) ∧ Summable (fun i => (a j i ^ q).toNNReal))
    (hc : ∀ ε > 0, ∀ᶠ j in p, ∀ i, |a j i - b i| ≤ ε)
    (ht : Tendsto (fun j => ∑' i, a j i ^ q) p (𝓝 (∑' i, b i ^ q))) :
    Tendsto (fun j => lqDist q (rankedAtom (pointPopulation (a j))) (rankedAtom (pointPopulation b)))
      p (𝓝 0) := by
  have hnR (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hS : Summable fun i => (z i ^ q).toNNReal)
      (i : ℕ) : 0 ≤ rankedAtom (pointPopulation z) i := by
    rw [rankedAtom_pointPopulation z hz hq hS]
    positivity
  have hB := rankedAtom_pointPopulation_power b hn hq hs
  have he (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) : (fun i => |z i| ^ q) = fun i => z i ^ q :=
    funext fun i => by rw [abs_of_nonneg (hz i)]
  have hB' := hB.1
  rw [he _ (hnR b hn hs)] at hB'
  apply tendsto_lqDist_zero_of_powerSum hq (hnR b hn hs) hB'
  · filter_upwards [ha] with j hj
    have hJ := (rankedAtom_pointPopulation_power (a j) hj.1 hq hj.2).1
    rw [he _ (hnR (a j) hj.1 hj.2)] at hJ
    exact ⟨hnR (a j) hj.1 hj.2, hJ⟩
  · intro k
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hε' : 0 < ε / 2 := half_pos hε
    filter_upwards [ha, hc (ε / 2) hε'] with j hj hcomp
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) (half_lt_self hε)
    · have h := rankedAtom_pointPopulation_le_add (a := b) (b := a j) hε'.le
        (fun i => by linarith [(abs_le.mp (hcomp i)).1]) k
        (rankedAtom_bddAbove_of_powerSummable hq hj.1 hj.2 k)
      linarith
    · have h := rankedAtom_pointPopulation_le_add (a := a j) (b := b) hε'.le
        (fun i => by linarith [(abs_le.mp (hcomp i)).2]) k
        (rankedAtom_bddAbove_of_powerSummable hq hn hs k)
      linarith
  · have hh (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hS : Summable fun i => (z i ^ q).toNNReal) :
        (∑' n, rankedAtom (pointPopulation z) n ^ q) = ∑' i, z i ^ q := by
      have hh := (rankedAtom_pointPopulation_power z hz hq hS).2
      rwa [he _ (hnR z hz hS)] at hh
    rw [hh b hn hs]
    refine ht.congr' ?_
    filter_upwards [ha] with j hj
    exact (hh (a j) hj.1 hj.2).symm

set_option maxHeartbeats 600000 in
/-- Summable differences of the coordinate powers control convergence after
ranking, including when the power defining the ranked distance is below one. -/
theorem tendsto_lqDist_rankedAtom_of_powerL1 {ι κ : Type*} {p : Filter κ}
    {a : κ → ι → ℝ} {b : ι → ℝ} {q : ℝ} (hq : 0 < q)
    (hn : ∀ i, 0 ≤ b i) (hs : Summable fun i => (b i ^ q).toNNReal)
    (ha : ∀ᶠ j in p, (∀ i, 0 ≤ a j i) ∧ Summable (fun i => (a j i ^ q).toNNReal))
    (hL : Tendsto (fun j => ∑' i, |a j i ^ q - b i ^ q|) p (𝓝 0)) :
    Tendsto (fun j => lqDist q (rankedAtom (pointPopulation (a j))) (rankedAtom (pointPopulation b)))
      p (𝓝 0) := by
  have hb (i : ι) : 0 ≤ b i ^ q := Real.rpow_nonneg (hn i) _
  have hs' : Summable (fun i => b i ^ q) := by
    simpa only [Real.coe_toNNReal _ (hb _)] using NNReal.summable_coe.mpr hs
  have has (j : κ) (hj : (∀ i, 0 ≤ a j i) ∧ Summable (fun i => (a j i ^ q).toNNReal)) :
      Summable (fun i => a j i ^ q) := by
    have H (i : ι) : ((a j i ^ q).toNNReal : ℝ) = a j i ^ q :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (hj.1 i) _)
    simpa only [H] using NNReal.summable_coe.mpr hj.2
  have hsum : Tendsto (fun j => ∑' i, a j i ^ q) p (𝓝 (∑' i, b i ^ q)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha, hL.eventually (Iio_mem_nhds hε)] with j hj hjε
    let D (i : ι) := a j i ^ q - b i ^ q
    have hD : Summable (fun i => ‖D i‖) := ((has j hj).sub hs').norm
    have hineq : ‖∑' i, D i‖ ≤ ∑' i, ‖D i‖ := norm_tsum_le_tsum_norm hD
    rw [Real.dist_eq, ← (has j hj).tsum_sub hs']
    exact hineq.trans_lt (show (∑' i, ‖D i‖) < ε from hjε)
  refine tendsto_lqDist_rankedAtom_pointPopulation hq hn hs ha ?_ hsum
  intro ε hε
  let C := (∑' i, b i ^ q) + 1
  have hC (i : ι) : b i ^ q ≤ C := (hs'.le_tsum i (fun j _ => hb j)).trans (by
    unfold C
    linarith)
  have hu : UniformContinuousOn (fun s : ℝ => s ^ q⁻¹) (Icc 0 C) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const (inv_nonneg.mpr hq.le)).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hinv (z : ℝ) (hz : 0 ≤ z) : (z ^ q) ^ q⁻¹ = z := by
    rw [← Real.rpow_mul hz, mul_inv_cancel₀ hq.ne', Real.rpow_one]
  filter_upwards [ha, hsum.eventually (Iio_mem_nhds (show (∑' i, b i ^ q) < C by
      unfold C; linarith)), hL.eventually (Iio_mem_nhds hδ)] with j hj hjC hjδ i
  have hjS := has j hj
  have hdiff : dist (a j i ^ q) (b i ^ q) < δ := by
    rw [Real.dist_eq]
    exact (((hjS.sub hs').abs).le_tsum i (fun _ _ => abs_nonneg _)).trans_lt hjδ
  have h₁ : a j i ^ q ∈ Icc 0 C := ⟨Real.rpow_nonneg (hj.1 i) _,
    (hjS.le_tsum i (fun k _ => Real.rpow_nonneg (hj.1 k) _)).trans hjC.le⟩
  have h₂ : b i ^ q ∈ Icc 0 C := ⟨hb _, hC _⟩
  have H := hδ' _ h₁ _ h₂ hdiff
  rw [Real.dist_eq, hinv _ (hj.1 i), hinv _ (hn i)] at H
  exact H.le

/-- Positive threshold counts determine the ranked coordinate. -/
theorem lt_rankedAtom_pointPopulation_iff {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {q : ℝ} (hq : 0 < q) (hs : Summable fun i => (z i ^ q).toNNReal)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    a < rankedAtom (pointPopulation z) k ↔ (k : ℝ≥0∞) < pointPopulation z (Ioi a) := by
  let m (i : ι) := (z i ^ q).toNNReal
  let r := rankedMasses m k
  let d := (a ^ q).toNNReal
  have hd : 0 < d := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha _)
  have he : {i | a < z i} = {i | d < m i} := by
    ext i
    change a < z i ↔ (a ^ q).toNNReal < (z i ^ q).toNNReal
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _),
      Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _),
      Real.rpow_lt_rpow_iff ha.le (hz i) hq]
  rw [pointPopulation_Ioi z ha.le, he, ← ENat.toENNReal_coe, ENat.toENNReal_lt]
  change _ ↔ (k : ℕ∞) < exceedance m d
  rw [← exceedance_rankedMasses hs hd]
  rw [exceedance, ← lt_apply_iff_encard antitone_rankedMasses d k,
    rankedAtom_pointPopulation z hz hq hs]
  have hb : ((r : ℝ) ^ (1 / q)) ^ q = (r : ℝ) := by
    rw [← Real.rpow_mul r.coe_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one]
  change a < (r : ℝ) ^ (1 / q) ↔ d < r
  rw [← NNReal.coe_lt_coe, show (d : ℝ) = a ^ q from Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _)]
  have H := Real.rpow_lt_rpow_iff ha.le (Real.rpow_nonneg r.coe_nonneg (1 / q)) hq
  rw [hb] at H
  exact H.symm

/-- Ranking and then forming the point measure preserves all positive
threshold counts. -/
theorem pointPopulation_rankedAtom_Ioi {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {q : ℝ} (hq : 0 < q) (hs : Summable fun i => (z i ^ q).toNNReal)
    {a : ℝ} (ha : 0 < a) :
    pointPopulation (rankedAtom (pointPopulation z)) (Ioi a) = pointPopulation z (Ioi a) := by
  let m (i : ι) := (z i ^ q).toNNReal
  let d := (a ^ q).toNNReal
  have hd : 0 < d := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha _)
  have he : {i | a < z i} = {i | d < m i} := by
    ext i
    change a < z i ↔ (a ^ q).toNNReal < (z i ^ q).toNNReal
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _),
      Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _),
      Real.rpow_lt_rpow_iff ha.le (hz i) hq]
  have hr : {k | a < rankedAtom (pointPopulation z) k} = {k | d < rankedMasses m k} := by
    ext k
    simp only [mem_ofPred_eq, rankedAtom_pointPopulation z hz hq hs]
    let r := rankedMasses m k
    have hb : ((r : ℝ) ^ (1 / q)) ^ q = (r : ℝ) := by
      rw [← Real.rpow_mul r.coe_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one]
    change a < (r : ℝ) ^ (1 / q) ↔ d < r
    rw [← NNReal.coe_lt_coe, show (d : ℝ) = a ^ q from Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _)]
    have H := Real.rpow_lt_rpow_iff ha.le (Real.rpow_nonneg r.coe_nonneg (1 / q)) hq
    rw [hb] at H
    exact H.symm
  rw [pointPopulation_Ioi _ ha.le, pointPopulation_Ioi _ ha.le, hr, he]
  exact congrArg ENat.toENNReal (exceedance_rankedMasses hs hd)

/-- The ranked point measure is the original point measure on the positive sizes. -/
theorem pointPopulation_rankedAtom_eq {ι : Type*} (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {q : ℝ} (hq : 0 < q) (hs : Summable fun i => (z i ^ q).toNNReal) :
    pointPopulation (rankedAtom (pointPopulation z)) = pointPopulation z := by
  classical
  let A := pointPopulation (rankedAtom (pointPopulation z))
  let B := pointPopulation z
  have htail (a : ℝ) (ha : 0 < a) : A (Ioi a) = B (Ioi a) :=
    pointPopulation_rankedAtom_Ioi z hz hq hs ha
  have hfin (a : ℝ) (ha : 0 < a) : B (Ioi a) ≠ ⊤ := by
    let m (i : ι) := (z i ^ q).toNNReal
    let r := (a ^ q).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha _)
    have he : {i | a < z i} = {i | r < m i} := by
      ext i
      change a < z i ↔ (a ^ q).toNNReal < (z i ^ q).toNNReal
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.rpow_nonneg ha.le _),
        Real.coe_toNNReal _ (Real.rpow_nonneg (hz i) _), Real.rpow_lt_rpow_iff ha.le (hz i) hq]
    have hf : {i | r < m i}.Finite := by
      have hf' : {i | r ≤ m i}.Finite := by
        simpa only [not_lt] using Filter.eventually_cofinite.1
          ((NNReal.tendsto_cofinite_zero_of_summable hs).eventually (Iio_mem_nhds hr))
      exact hf'.subset fun i hi => le_of_lt hi
    rw [pointPopulation_Ioi _ ha.le, he]
    exact ENat.toENNReal_ne_top.mpr (encard_ne_top_iff.mpr hf)
  have hrestrict (a : ℝ) (ha : 0 < a) : A.restrict (Ioi a) = B.restrict (Ioi a) := by
    apply Measure.ext_of_Ioc'
    · intro u v huv
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact ne_top_of_le_ne_top ((htail a ha).trans_ne (hfin a ha)) (measure_mono inter_subset_right)
    · intro u v huv
      rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        show Ioc u v ∩ Ioi a = Ioc (max u a) v by ext x; simp [max_lt_iff, and_comm]]
      by_cases hlt : max u a < v
      · have hpos : 0 < max u a := ha.trans_le (le_max_right _ _)
        have hsubset : Ioi v ⊆ Ioi (max u a) := Ioi_subset_Ioi hlt.le
        rw [← Ioi_sdiff_Ioi, measure_sdiff hsubset measurableSet_Ioi.nullMeasurableSet
          ((htail v (hpos.trans hlt)).trans_ne (hfin v (hpos.trans hlt))),
          measure_sdiff hsubset measurableSet_Ioi.nullMeasurableSet (hfin v (hpos.trans hlt)),
          htail _ hpos, htail v (hpos.trans hlt)]
      · simp [Ioc_eq_empty hlt]
  have hsupport (v : ℕ → ℝ) : (pointPopulation v).restrict (Ioi 0) = pointPopulation v := by
    unfold pointPopulation
    rw [Measure.restrict_sum _ measurableSet_Ioi]
    congr 1
    funext j
    by_cases hj : 0 < v j
    · simp [liveAtom, hj, restrict_dirac' measurableSet_Ioi, mem_Ioi]
    · simp [liveAtom, hj]
  have hsupport' : B.restrict (Ioi 0) = B := by
    unfold B pointPopulation
    rw [Measure.restrict_sum _ measurableSet_Ioi]
    congr 1
    funext j
    by_cases hj : 0 < z j
    · simp [liveAtom, hj, restrict_dirac' measurableSet_Ioi, mem_Ioi]
    · simp [liveAtom, hj]
  let a (n : ℕ) : ℝ := 1 / (n + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ham : Antitone a := fun n m hnm => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hnm)
  have hi : (⋃ n, Ioi (a n)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨n, hn⟩ => (ha n).trans hn, fun hx =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hx)).exists⟩
  ext S hS
  change A S = B S
  have hm : Monotone (fun n => Ioi (a n)) := fun i j hij => Ioi_subset_Ioi (ham hij)
  have hA : A.restrict (Ioi 0) = A := hsupport _
  nth_rw 1 [← hA]
  rw [← hsupport', ← hi,
    Measure.restrict_iUnion_apply_eq_iSup hm.directed_le hS,
    Measure.restrict_iUnion_apply_eq_iSup hm.directed_le hS]
  exact iSup_congr fun n => congrArg (fun M : Measure ℝ => M S) (hrestrict (a n) (ha n))

end GrowthFragmentationMartingales.N28
