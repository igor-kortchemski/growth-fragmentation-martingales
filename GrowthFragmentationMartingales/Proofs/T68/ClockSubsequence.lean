/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Analysis.SpecificLimits.Basic

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- A measurable coupling transfers an outer-measure upper bound for
an arbitrary test by using a measurable envelope in the target law. -/
theorem measure_preimage_le_of_map {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {f : Ω → X} (hf : AEMeasurable f μ)
    (hmap : μ.map f = ν) (E : Set X) : μ (f ⁻¹' E) ≤ ν E := by
  calc
    _ ≤ μ (f ⁻¹' toMeasurable ν E) := measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = _ := by rw [← Measure.map_apply_of_aemeasurable hf (measurableSet_toMeasurable _ _),
      hmap,measure_toMeasurable]

/-- Countably many outer-measure estimates tending to zero can be made
simultaneously eventual almost surely along one subsequence. -/
theorem exists_subseq_ae_eventually_notMem {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} (E : I → ℕ → Set Ω)
    (h : ∀ i, Tendsto (fun n => μ (E i n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ i, ∀ᶠ n in atTop, w ∉ E i (φ n) := by
  classical
  by_cases hI : Nonempty I
  · let : Nonempty I := hI
    obtain ⟨g,hg⟩ := exists_surjective_nat I
    let V (N n : ℕ) := ⋃ i : Fin (N+1), E (g i.val) n
    have H (N : ℕ) : Tendsto (fun n => μ (V N n)) atTop (𝓝 0) := by
      induction N with
      | zero =>
        have he (n : ℕ) : V 0 n = E (g 0) n := by ext w; simp [V]
        simpa only [he] using h (g 0)
      | succ N ih =>
        have he (n : ℕ) : V (N+1) n = V N n ∪ E (g (N+1)) n := by
          ext w
          simp only [V,mem_iUnion,mem_union]
          constructor
          · rintro ⟨i,hi⟩
            by_cases hle : i.val < N+1
            · exact Or.inl ⟨⟨i.val,hle⟩,hi⟩
            · right
              have he : i.val = N+1 := by have := i.isLt; omega
              rwa [he] at hi
          · rintro (⟨i,hi⟩ | hi)
            · exact ⟨⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩,hi⟩
            · exact ⟨⟨N+1,Nat.lt_succ_self _⟩,hi⟩
        have hsum := ih.add (h (g (N+1)))
        rw [add_zero] at hsum
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
        intro n
        change μ (V (N+1) n) ≤ _
        rw [he]
        exact measure_union_le _ _
    have H' (N : ℕ) : ∃ k, ∀ n ≥ k, μ (V N n) ≤ (2⁻¹ : ℝ≥0∞)^N :=
      eventually_atTop.mp ((H N).eventually_le_const (ENNReal.pow_pos (by norm_num) _))
    choose k hk using H'
    let φ (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (k 0) (fun i prev => max (k (i+1)) (prev+1)) n
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun n =>
      (Nat.lt_succ_self _).trans_le (le_max_right (k (n+1)) (φ n+1)))
    have hφ' (n : ℕ) : k n ≤ φ n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_left _ _
    have hsum : (∑' n, μ (V n (φ n))) ≠ ⊤ := by
      refine ne_of_lt ((ENNReal.tsum_le_tsum (fun n => hk n _ (hφ' n))).trans_lt ?_)
      rw [ENNReal.tsum_geometric]
      norm_num
    refine ⟨φ,hφ,?_⟩
    filter_upwards [ae_eventually_notMem hsum] with w hw i
    obtain ⟨j,rfl⟩ := hg i
    filter_upwards [hw,eventually_ge_atTop j] with n hn hj
    intro he
    exact hn (mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_iff.mpr hj⟩,he⟩)
  · refine ⟨id,strictMono_id,Eventually.of_forall fun _ i => (hI ⟨i⟩).elim⟩

end GrowthFragmentationMartingales.T68
