/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PointedStepBound

public section

open Function Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- Countable disjoint continuation cylinders with constant transition
probability yield the same transition probability for the prefix. -/
theorem measure_eq_mul_of_continuation_cover {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} {H B : Set Ω} {r : ℝ≥0∞}
    (C : I → Set Ω) (hC : ∀ i, MeasurableSet (C i)) (hB : MeasurableSet B)
    (hpair : ∀ i j, C i = C j ∨ Disjoint (C i) (C j))
    (hBH : B ⊆ H) (hsub : ∀ i, C i ⊆ H) (hcover : H ≤ᵐ[μ] ⋃ i, C i)
    (hstep : ∀ i, μ (B ∩ C i) = μ (C i) * r) : μ B = μ H * r := by
  let J := Set.range C
  let : Countable J := (Set.countable_range C).to_subtype
  have hd : Pairwise (Disjoint on (fun j : J => j.val)) := by
    intro i j hij
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    rcases hpair a b with hab | hab
    · exact (hij (Subtype.ext (ha.symm.trans (hab.trans hb)))).elim
    · change Disjoint i.val j.val
      rw [← ha, ← hb]
      exact hab
  have hj (j : J) : MeasurableSet j.val := by
    obtain ⟨i, hi⟩ := j.property
    exact hi ▸ hC i
  have hbj (j : J) : μ (B ∩ j.val) = μ j.val * r := by
    obtain ⟨i, hi⟩ := j.property
    exact hi ▸ hstep i
  have he : (⋃ i, C i) = ⋃ j : J, j.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨C i, mem_range_self i⟩, hi⟩
    · intro hw
      obtain ⟨⟨S, i, rfl⟩, hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i, hi⟩
  have hH : (⋃ j : J, j.val) =ᵐ[μ] H := by
    rw [← he]
    filter_upwards [hcover] with w hw
    exact propext ⟨fun h => iUnion_subset hsub h, hw⟩
  have hBE : (⋃ j : J, B ∩ j.val) =ᵐ[μ] B := by
    rw [he] at hcover
    filter_upwards [hcover] with w hw
    apply propext
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hw (hBH h))
      exact mem_iUnion.mpr ⟨i, h, hi⟩
  have hdB : Pairwise (Disjoint on (fun j : J => B ∩ j.val)) :=
    fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
  calc
    μ B = μ (⋃ j : J, B ∩ j.val) := (measure_congr hBE).symm
    _ = ∑' j : J, μ (B ∩ j.val) := measure_iUnion hdB fun j => hB.inter (hj j)
    _ = ∑' j : J, μ j.val * r := tsum_congr hbj
    _ = μ (⋃ j : J, j.val) * r := by rw [ENNReal.tsum_mul_right, measure_iUnion hd hj]
    _ = μ H * r := by rw [measure_congr hH]

/-- Every positive successor has the exact kernel mass after restricting
to a whole pointed perimeter prefix. -/
theorem perimPointed_prefix_pos_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (ℓ k : ℕ) (x : ℕ → ℕ)
    {y : ℕ} (hy : 0 < y) :
    pointedBoltzmannLaw q ℓ {u | (∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k + 1) = y} =
      pointedBoltzmannLaw q ℓ {u | ∀ r ≤ k, A.perimPointed u r = x r} *
        perimeterAtom .pointed q γ (x k) y := by
  let μ := pointedBoltzmannLaw q ℓ
  let H := {u | ∀ r ≤ k, A.perimPointed u r = x r}
  let B := {u | u ∈ H ∧ A.perimPointed u (k + 1) = y}
  change μ B = μ H * _
  by_cases hp : 0 < x k
  · let J := {a : PointedWatchIndex A ℓ // ∃ u ∈ a.finiteCylinder, PointedWatchAt A k a.1 u ∧ u ∈ H}
    let C (a : J) := a.val.finiteCylinder
    let : Countable (PointedWatchIndex A ℓ) := pointedWatchIndex_countable A ℓ
    have hu (a : J) {w : PMap} (hw : w ∈ C a) : PointedWatchAt A k a.val.1 w ∧ w ∈ H := by
      obtain ⟨u, huc, hU, hH⟩ := a.property
      let : Finite u.map.Dart := huc.2
      let : Finite w.map.Dart := hw.2
      obtain ⟨hW, hprefix⟩ := hU.transport hA huc.1 hw.1
      exact ⟨hW, fun i hi => (hprefix i hi).symm.trans (hH i hi)⟩
    refine measure_eq_mul_of_continuation_cover C (fun _ => by trivial) (by trivial) ?_
      (fun _ h => h.1) (fun a _ h => (hu a h).2) ?_ ?_
    · intro a b
      by_cases h : Disjoint (C a) (C b)
      · exact Or.inr h
      · obtain ⟨w, ha, hb⟩ := not_disjoint_iff.mp h
        exact Or.inl (PointedWatchIndex.finiteCylinder_eq ha hb ((hu a ha).1.time_eq (hu b hb).1))
    · filter_upwards [ae_perimeter_pointedBoltzmann q ℓ, ae_pointedBoltzmann_finiteDart q ℓ]
        with w hw hf hH
      let : Finite w.map.Dart := hf
      obtain ⟨a, ha, hW⟩ := exists_pointedWatchIndex hA w hw (by rwa [hH k le_rfl])
      exact mem_iUnion.mpr ⟨⟨a, w, ⟨ha, hf⟩, hW, hH⟩, ha, hf⟩
    · intro a
      obtain ⟨u, huc, hU, hH⟩ := a.property
      let : Finite u.map.Dart := huc.2
      have he : B ∩ C a = C a ∩ {v | A.perimPointed v (k + 1) = y} := by
        ext w
        exact ⟨fun hw => ⟨hw.2, hw.1.2⟩, fun hw => ⟨⟨(hu a hw.1).2, hw.2⟩, hw.1⟩⟩
      rw [he, ← hH k le_rfl]
      exact pointed_cylinder_step_eq hq A hA a.val u huc.1 hU hy
  · have hp' : x k = 0 := by omega
    have hnull : B ≤ᵐ[μ] (∅ : Set PMap) := by
      filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with w hf hw
      let : Finite w.map.Dart := hf
      have hzero := perimPointed_zero_of_le w (Nat.le_succ k) ((hw.1 k le_rfl).trans hp')
      exact (hy.ne' (hw.2.symm.trans hzero)).elim
    have hz : μ B = 0 := le_antisymm ((measure_mono_ae hnull).trans_eq (measure_empty)) zero_le
    simp [hz, perimeterAtom, hp', hy.ne']

/-- The pointed prefix law at zero follows by normalization of the row and
the exact masses of its positive successors. -/
theorem perimPointed_prefix_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ)
    (x : ℕ → ℕ) (y : ℕ) :
    pointedBoltzmannLaw q ℓ {u | (∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k + 1) = y} =
      pointedBoltzmannLaw q ℓ {u | ∀ r ≤ k, A.perimPointed u r = x r} *
        perimeterAtom .pointed q γ (x k) y := by
  by_cases hy : 0 < y
  · exact perimPointed_prefix_pos_eq hq A hA ℓ k x hy
  have hy : y = 0 := by omega
  subst y
  let μ := pointedBoltzmannLaw q ℓ
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hℓ (N12.partWpt_pos hq hℓ) (N12.partWpt_finite hq hℓ)
  let H := {u | ∀ r ≤ k, A.perimPointed u r = x r}
  let B (y : ℕ) := {u | u ∈ H ∧ A.perimPointed u (k + 1) = y}
  let f (y : ℕ) := μ (B y)
  let g (y : ℕ) := μ H * perimeterAtom .pointed q γ (x k) y
  have hpos (y : ℕ) : f (y + 1) = g (y + 1) :=
    perimPointed_prefix_pos_eq hq A hA ℓ k x (Nat.succ_pos y)
  have he : (⋃ y, B y) = H := by ext w; simp [B]
  have hd : Pairwise (Disjoint on B) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun w ha hb => hab (ha.2.symm.trans hb.2)
  have hf : (∑' y : ℕ, f y) = μ H := by
    rw [← measure_iUnion hd (fun _ => by trivial), he]
  have hg : (∑' y : ℕ, g y) = μ H := by
    simp only [g, ENNReal.tsum_mul_left, perimeterAtom_doob_tsum hq
      (by decide : PerimeterRule.pointed ≠ .largest), mul_one]
  have hc : f 0 + (∑' y : ℕ, g (y + 1)) = g 0 + (∑' y : ℕ, g (y + 1)) := by
    have hf' := tsum_eq_zero_add' (f := f) ENNReal.summable
    have hg' := tsum_eq_zero_add' (f := g) ENNReal.summable
    calc
      _ = f 0 + (∑' y : ℕ, f (y + 1)) := congrArg (f 0 + ·) (tsum_congr hpos).symm
      _ = μ H := hf'.symm.trans hf
      _ = _ := hg.symm.trans hg'
  have ht : (∑' y : ℕ, g (y + 1)) ≠ ⊤ := by
    intro ht
    have hg' := tsum_eq_zero_add' (f := g) ENNReal.summable
    rw [hg, ht, add_top] at hg'
    exact measure_ne_top μ H hg'
  exact (ENNReal.add_left_inj ht).mp hc

/-- The full pointed prefix bound needed for the scaling limit. -/
theorem perimPointed_prefix_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (k : ℕ) (x : ℕ → ℕ) (y : ℕ) :
    pointedBoltzmannLaw q ℓ {u | (∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k + 1) = y} ≤
      pointedBoltzmannLaw q ℓ {u | ∀ r ≤ k, A.perimPointed u r = x r} *
        perimeterAtom .pointed q γ (x k) y :=
  (perimPointed_prefix_eq hq A hA hℓ k x y).le

/-- The original pointed perimeter is an exact chain after the state
translation. -/
theorem isChain_perimPointed {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    SelfSimilarMarkovChains.IsChain (perimeterKernel hq .pointed) (Nat.succPNat ℓ)
      (fun k u => Nat.succPNat (A.perimPointed u k)) (pointedBoltzmannLaw q ℓ) :=
  isChain_perimPointed_of_prefix_le hq A hℓ (perimPointed_prefix_le hq A hA hℓ)

/-- A chain version of the pointed perimeter, in the same form as the other
two rules. -/
theorem exists_isChain_perimPointed {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ P : ℕ → PMap → ℕ, (∀ᵐ u ∂pointedBoltzmannLaw q ℓ, ∀ k, P k u = A.perimPointed u k) ∧
      SelfSimilarMarkovChains.IsChain (perimeterKernel hq .pointed) (Nat.succPNat ℓ)
        (fun k u => Nat.succPNat (P k u)) (pointedBoltzmannLaw q ℓ) :=
  ⟨fun k u => A.perimPointed u k, ae_of_all _ (fun _ _ => rfl), isChain_perimPointed hq A hA hℓ⟩

end GrowthFragmentationMartingales.P66
