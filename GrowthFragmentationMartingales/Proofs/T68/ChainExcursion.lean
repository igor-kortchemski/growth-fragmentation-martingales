/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Estimates.Unstopping

public section

open MeasureTheory ProbabilityTheory Filter Set Preorder
open scoped ENNReal NNReal
open BGW.Probability.TimeChange

namespace GrowthFragmentationMartingales.T68

private theorem measurableSet_historyCoordinate {j k : ℕ} (hj : j ≤ k) (s : Set ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      ((fun w : ℕ → ℕ => w j) ⁻¹' s) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact ⟨(fun u : Finset.Iic k → ℕ => u ⟨j, Finset.mem_Iic.mpr hj⟩) ⁻¹' s,
    MeasurableSet.of_discrete, rfl⟩

private def highBy (y : ℝ) (r : ℕ) : Set (ℕ → ℕ) :=
  {w | ∃ k ≤ r, y ≤ w k}

private def high (y : ℝ) : Set (ℕ → ℕ) := {w | ∃ k, y ≤ w k}

private theorem measurableSet_highBy (y : ℝ) (r : ℕ) : MeasurableSet (highBy y r) := by
  rw [show highBy y r = ⋃ k : ℕ, ⋃ _ : k ≤ r, {w : ℕ → ℕ | y ≤ (w k : ℝ)} by
    ext w
    simp [highBy]]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const ((measurable_of_countable _).comp (measurable_pi_apply k))

private theorem measure_highBy {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (weight : ℕ → ℝ≥0∞) (hrow : ∀ p, (∑' q, P p {q} * weight q) ≤ weight p)
    (y : ℝ) (B : ℝ≥0∞)
    (hB : ∀ q : ℕ, y ≤ q → B ≤ weight q) :
    ∀ r p, B * canonicalChainMeasure P p (highBy y r) ≤ weight p := by
  intro r
  induction r with
  | zero =>
    intro p
    have hstart := ae_apply_zero_canonicalChainMeasure P p
    by_cases hp : y ≤ (p : ℝ)
    · exact (mul_le_mul_right (prob_le_one : canonicalChainMeasure P p (highBy y 0) ≤ 1) B).trans
        (by simpa using hB p hp)
    · have hnull : canonicalChainMeasure P p (highBy y 0) = 0 := by
        apply measure_mono_null (t := {w | w 0 ≠ p}) _ (ae_iff.mp hstart)
        intro w hw he
        exact hp (he ▸ (by simpa [highBy] using hw : y ≤ (w 0 : ℝ)))
      rw [hnull, mul_zero]
      exact zero_le
  | succ r ih =>
    intro p
    by_cases hp : y ≤ (p : ℝ)
    · exact (mul_le_mul_right (prob_le_one : canonicalChainMeasure P p (highBy y (r + 1)) ≤ 1) B).trans
        (by simpa using hB p hp)
    let A (q : ℕ) : Set (ℕ → ℕ) := (fun w : ℕ → ℕ => w 1) ⁻¹' {q}
    let U : Set (ℕ → ℕ) :=
      ⋃ q, A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r
    have hstart := ae_apply_zero_canonicalChainMeasure P p
    have he : canonicalChainMeasure P p (highBy y (r + 1)) = canonicalChainMeasure P p U := by
      apply measure_congr
      filter_upwards [hstart] with w hw
      apply propext
      constructor
      · rintro ⟨k, hk, hy⟩
        have hk0 : k ≠ 0 := by
          rintro rfl
          exact hp (hw ▸ hy)
        exact mem_iUnion.mpr ⟨w 1, rfl, ⟨k - 1, by omega, by
          change y ≤ (w (1 + (k - 1)) : ℝ)
          rwa [show 1 + (k - 1) = k by omega]⟩⟩
      · intro h
        obtain ⟨q, _, k, hk, hy⟩ := mem_iUnion.mp h
        exact ⟨1 + k, by omega, hy⟩
    have hh (q : ℕ) : canonicalChainMeasure P p (A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r) =
        P p {q} * canonicalChainMeasure P q (highBy y r) := by
      have hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) 1] (A q) :=
        measurableSet_historyCoordinate le_rfl {q}
      have h := Lamperti.canonicalChain_shift_inter_of_measurable p 1 q hA
        (fun _ hw => hw) (measurableSet_highBy y r) (P := P)
      change canonicalChainMeasure P p _ = canonicalChainMeasure P p (A q) * canonicalChainMeasure P q (highBy y r) at h
      rw [h]
      congr 1
      rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
        map_one_canonicalChainMeasure]
    calc
      _ = B * canonicalChainMeasure P p U := by rw [he]
      _ ≤ B * ∑' q, P p {q} * canonicalChainMeasure P q (highBy y r) := by
        apply mul_le_mul_right
        simpa only [hh] using measure_iUnion_le (μ := canonicalChainMeasure P p)
          (fun q => A q ∩ (fun w k => w (1 + k)) ⁻¹' highBy y r)
      _ ≤ ∑' q, P p {q} * weight q := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro q
        rw [mul_left_comm]
        exact mul_le_mul_right (ih q) _
      _ ≤ _ := hrow p

private theorem measure_high {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (weight : ℕ → ℝ≥0∞) (hrow : ∀ p, (∑' q, P p {q} * weight q) ≤ weight p)
    (y : ℝ) (B : ℝ≥0∞)
    (hB : ∀ q : ℕ, y ≤ q → B ≤ weight q) (p : ℕ) :
    B * canonicalChainMeasure P p (high y) ≤ weight p := by
  have hmon : Monotone (highBy y) :=
    fun _ _ h _ ⟨k, hk, hy⟩ => ⟨k, hk.trans h, hy⟩
  rw [show high y = ⋃ r, highBy y r by
    ext w
    simp only [high, highBy, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩,
    hmon.directed_le.measure_iUnion,
    ENNReal.mul_iSup]
  exact iSup_le fun r => measure_highBy weight hrow y B hB r p

/-- An excursion reaching the level `y` at or after a visit to perimeter at most `z`. -/
@[expose] def lowThenHighEvent (z y : ℝ) : Set (ℕ → ℕ) :=
  {w | ∃ j k, j ≤ k ∧ (w j : ℝ) ≤ z ∧ y ≤ w k}

private def firstLow (z : ℝ) (j q : ℕ) : Set (ℕ → ℕ) :=
  {w | w j = q ∧ ∀ i < j, z < (w i : ℝ)}

private theorem measurableSet_firstLow (z : ℝ) (j q : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j] (firstLow z j q) := by
  have he : firstLow z j q = {w : ℕ → ℕ | w j = q} ∩
      ⋂ i : ℕ, ⋂ _ : i < j, {w : ℕ → ℕ | z < (w i : ℝ)} := by
    ext w
    simp [firstLow]
  rw [he]
  refine (measurableSet_historyCoordinate (j := j) le_rfl {q}).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_historyCoordinate hi.le {q : ℕ | z < (q : ℝ)}

/-- The probability of a high excursion is controlled by the maximal weight at the low states. -/
theorem measure_lowThenHigh_le_of_row {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (weight : ℕ → ℝ≥0∞) (hrow : ∀ p, (∑' q, P p {q} * weight q) ≤ weight p)
    (p : ℕ) (z y : ℝ) {B C : ℝ≥0∞}
    (hB : ∀ q : ℕ, y ≤ q → B ≤ weight q)
    (hC : ∀ q : ℕ, (q : ℝ) ≤ z → weight q ≤ C) :
    B * canonicalChainMeasure P p (lowThenHighEvent z y) ≤ C := by
  classical
  let Q := {q : ℕ // (q : ℝ) ≤ z}
  let S (i : ℕ × Q) := firstLow z i.1 i.2
  let E (i : ℕ × Q) := S i ∩ (fun w k => w (i.1 + k)) ⁻¹' high y
  have hcov : lowThenHighEvent z y ⊆ ⋃ i, E i := by
    intro w hw
    obtain ⟨j, k, hjk, hj, hk⟩ := hw
    have hex : ∃ i, (w i : ℝ) ≤ z := ⟨j, hj⟩
    let i := Nat.find hex
    have hi : (w i : ℝ) ≤ z := Nat.find_spec hex
    have hik : i ≤ k := (Nat.find_min' hex hj).trans hjk
    refine mem_iUnion.mpr ⟨(i, ⟨w i, hi⟩), ⟨rfl, ?_⟩, k - i, ?_⟩
    · exact fun l hl => lt_of_not_ge (Nat.find_min hex hl)
    · change y ≤ (w (i + (k - i)) : ℝ)
      rwa [Nat.add_sub_of_le hik]
  have hS (i : ℕ × Q) :
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) i.1] (S i) :=
    measurableSet_firstLow z i.1 i.2
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro ⟨i, q⟩ ⟨j, r⟩ h
    apply Set.disjoint_left.mpr
    intro w hi hj
    have hq : w i = q := hi.1
    have hr : w j = r := hj.1
    have hij : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · have hb := hj.2 i hij
        exact ((not_lt_of_ge q.property) (by rwa [hq] at hb)).elim
      · exact hij
      · have hb := hi.2 j hij
        exact ((not_lt_of_ge r.property) (by rwa [hr] at hb)).elim
    subst j
    apply h
    exact Prod.ext rfl (Subtype.ext (hq.symm.trans hr))
  have hhigh : MeasurableSet (high y) := by
    rw [show high y = ⋃ k : ℕ, {w : ℕ → ℕ | y ≤ (w k : ℝ)} by ext w; simp [high]]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      ((measurable_of_countable _).comp (measurable_pi_apply k))
  calc
    B * canonicalChainMeasure P p (lowThenHighEvent z y) ≤ B * ∑' i, canonicalChainMeasure P p (E i) :=
      mul_le_mul_right ((measure_mono hcov).trans (measure_iUnion_le _)) _
    _ ≤ ∑' i, canonicalChainMeasure P p (S i) * C := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      have he := Lamperti.canonicalChain_shift_inter_of_measurable p i.1 i.2 (hS i)
        (fun _ hw => hw.1) hhigh (P := P)
      change canonicalChainMeasure P p (E i) = canonicalChainMeasure P p (S i) * canonicalChainMeasure P i.2 (high y) at he
      rw [he, mul_left_comm]
      exact mul_le_mul_right ((measure_high weight hrow y B hB i.2).trans (hC i.2 i.2.property)) _
    _ = canonicalChainMeasure P p (⋃ i, S i) * C := by
      rw [ENNReal.tsum_mul_right, measure_iUnion hd
        (fun i => (Filtration.piLE (X := fun _ : ℕ => ℕ)).le i.1 _ (hS i))]
    _ ≤ C := by simpa using mul_le_mul_left (prob_le_one : canonicalChainMeasure P p (⋃ i, S i) ≤ 1) C


/-- The excursion event is measurable in the coordinate sigma algebra. -/
theorem measurableSet_lowThenHighEvent (z y : ℝ) : MeasurableSet (lowThenHighEvent z y) := by
  rw [show lowThenHighEvent z y =
    ⋃ j : ℕ, ⋃ k : ℕ, ⋃ _ : j ≤ k, {w : ℕ → ℕ | (w j : ℝ) ≤ z ∧ y ≤ (w k : ℝ)} by
    ext w
    simp only [lowThenHighEvent, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨j, k, hjk, hj, hk⟩ => ⟨j, k, hjk, hj, hk⟩,
      fun ⟨j, k, hjk, hj, hk⟩ => ⟨j, k, hjk, hj, hk⟩⟩]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro _
  have hm (i : ℕ) : Measurable fun w : ℕ → ℕ => (w i : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply i)
  exact (measurableSet_le (hm j) measurable_const).inter (measurableSet_le measurable_const (hm k))

end GrowthFragmentationMartingales.T68
