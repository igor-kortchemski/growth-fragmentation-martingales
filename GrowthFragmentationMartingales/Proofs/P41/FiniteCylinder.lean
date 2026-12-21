/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.GenHistory
public import GrowthFragmentationMartingales.Proofs.T42.TaggedMeasurable

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace GrowthFragmentationMartingales.N20

/-- A nonnegative test of a cell's size, vanishing on the cemetery state. -/
noncomputable def liveTest (f : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ := if 0 < z then f z else 0

theorem measurable_liveTest {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (liveTest f) :=
  hf.ite measurableSet_Ioi measurable_const

/-- The nonnegative tagged-cell test on a cylinder of depth `n + 1`, stopped at that depth.
The sum singles out the consecutive births around the cut. -/
noncomputable def cylinderCutTest (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) (f : ℝ → ℝ≥0∞) (v : Ulam) : ℝ≥0∞ :=
  if v.length = n + 1 then ∑ i ∈ Finset.range (n + 1),
    let u := v.drop (n + 1 - i)
    let u' := v.drop (n - i)
    if birthTime α x y l u ≤ t ∧ (t : ℝ≥0∞) < birthTime α x y l u' then
      liveTest f (cellAt α x y l u t) else 0
  else 0

private theorem leafAncestor_drop_at {ℓ : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) :
    (leafAncestor ℓ b).drop (b - a) = leafAncestor ℓ a := by
  have he (k m : ℕ) : (leafAncestor ℓ (k + m)).drop m = leafAncestor ℓ k := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (leafAncestor ℓ ((k + m) + 1)).drop (m + 1) = leafAncestor ℓ k
      rw [leafAncestor_succ, List.drop_succ_cons, ih]
  simpa only [Nat.add_sub_of_le h] using he a (b - a)

/-- The stopped test agrees with the tagged-cell observable until the last revealed birth. -/
theorem cylinderCutTest_leafAncestor (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) (f : ℝ → ℝ≥0∞) (ℓ : ℕ → ℕ) :
    cylinderCutTest α x y l t n f (leafAncestor ℓ (n + 1)) =
      if (t : ℝ≥0∞) < birthTime α x y l (leafAncestor ℓ (n + 1)) then
        liveTest f (taggedPath α x y l ℓ t).1 else 0 := by
  classical
  let b (i : ℕ) := birthTime α x y l (leafAncestor ℓ i)
  have hb : Monotone b := monotone_leafAncestor_birthTime
  have hdrop (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (leafAncestor ℓ (n + 1)).drop (n + 1 - i) = leafAncestor ℓ i :=
    leafAncestor_drop_at (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hdrop' (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (leafAncestor ℓ (n + 1)).drop (n - i) = leafAncestor ℓ (i + 1) := by
    simpa only [Nat.succ_sub_succ] using
      (leafAncestor_drop_at (ℓ := ℓ) (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  unfold cylinderCutTest
  rw [ite_eq_left (leafAncestor_length ℓ (n + 1))]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), if b i ≤ t ∧ (t : ℝ≥0∞) < b (i + 1) then
          liveTest f (cellAt α x y l (leafAncestor ℓ i) t) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hdrop i hi, hdrop' i hi]
    _ = _ := by
      change _ = if (t : ℝ≥0∞) < b (n + 1) then _ else _
      by_cases ht : (t : ℝ≥0∞) < b (n + 1)
      · rw [ite_eq_left ht]
        obtain ⟨i, hi, huniq⟩ := existsUnique_taggedInterval (α := α) (x := x) (y := y) (ζ := l) (ℓ := ℓ)
          (ht.trans_le (le_iSup b (n + 1)))
        have hin : i < n + 1 := by
          by_contra! hle
          exact (ht.trans_le (hb hle)).not_ge hi.1
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hin), ite_eq_left hi,
          taggedPath_eq_of_interval hi.1 hi.2]
        intro j _ hj
        exact ite_eq_right (fun h => hj (huniq j h))
      · rw [ite_eq_right ht]
        apply Finset.sum_eq_zero
        intro i hi
        have hs := hb (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        exact ite_eq_right fun h => ht (h.2.trans_le hs)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {α x : ℝ}

theorem measurable_cylinderCutTest_generation (h : IsCellDriving c ξ ζ μ) (t : ℝ≥0)
    (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (v : Ulam) :
    Measurable[genFiltration α x ξ ζ n] (fun w => cylinderCutTest α x (ξ w) (ζ w) t n f v) := by
  let m := genFiltration α x ξ ζ n
  by_cases hv : v.length = n + 1
  · simp only [cylinderCutTest, hv, ite_true]
    apply Finset.measurable_sum
    intro i hi
    let u := v.drop (n + 1 - i)
    let u' := v.drop (n - i)
    have hu : u.length ≤ n := by
      have hi' := Finset.mem_range.mp hi
      simp only [u, List.length_drop, hv]
      omega
    have hu' : u'.length ≤ n + 1 := by simp [u', List.length_drop, hv]
    have hb : Measurable[m] (fun w => birthTime α x (ξ w) (ζ w) u) :=
      @measurable_birthTime_generation Ω mΩ μ c ξ ζ α x h n u (hu.trans (Nat.le_succ n))
    have hb' : Measurable[m] (fun w => birthTime α x (ξ w) (ζ w) u') :=
      @measurable_birthTime_generation Ω mΩ μ c ξ ζ α x h n u' hu'
    have hX : Measurable[m] (fun w => cellAt α x (ξ w) (ζ w) u t) :=
      @measurable_cellAt_generation Ω mΩ μ c ξ ζ α x h n u hu t
    exact ((measurable_liveTest hf).comp hX).ite
      ((measurableSet_le hb measurable_const).inter (measurableSet_lt measurable_const hb')) measurable_const
  · simp only [cylinderCutTest, hv, ite_false]
    exact measurable_const

/-- The stopped tilted integral is the ordinary birth-weighted sum over the cylinder cutoff. -/
theorem lintegral_tagged_cylinderCut (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    (t : ℝ≥0) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {B : Ω → ℝ≥0∞} (hB : Measurable[genFiltration α x ξ ζ n] B) :
    (∫⁻ p, (if (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (n + 1)) then
        liveTest f (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1 else 0) * B p.1 ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w, (∑' v : {v : Ulam // v.length = n + 1},
        birthWeight q (N6.initialSize α x (ξ w) (ζ w) v) *
          cylinderCutTest α x (ξ w) (ζ w) t n f v) * B w ∂μ := by
  classical
  let F (v : Ulam) (w : Ω) := cylinderCutTest α x (ξ w) (ζ w) t n f v * B w
  have hF (v : Ulam) : Measurable[genFiltration α x ξ ζ n] (F v) :=
    (@measurable_cylinderCutTest_generation Ω mΩ μ c ξ ζ α x h t n f hf v).mul hB
  simp_rw [← cylinderCutTest_leafAncestor]
  change (∫⁻ p, F (leafAncestor p.2 (n + 1)) p.1 ∂P) = _
  rw [N21.lintegral_tiltedGeneration h hP n hF, ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro v
    apply lintegral_congr_ae
    filter_upwards [ae_birthWeight_cell_zero h α x q v] with w hw
    change birthWeight q (cell α x (ξ w) (ζ w) v 0) * F v w = _
    rw [hw, ← mul_assoc]
  · intro v
    have hm : Measurable (fun w => birthWeight q (N6.initialSize α x (ξ w) (ζ w) v)) :=
      (measurable_birthWeight q).comp (measurable_initialSize h α x v)
    have hZ : Measurable (fun w => cylinderCutTest α x (ξ w) (ζ w) t n f v * B w) :=
      (hF v).mono (genFiltration_le h α x n) le_rfl
    simpa only [mul_assoc] using (hm.fun_mul hZ).aemeasurable (μ := μ)

end GrowthFragmentationMartingales.N20
