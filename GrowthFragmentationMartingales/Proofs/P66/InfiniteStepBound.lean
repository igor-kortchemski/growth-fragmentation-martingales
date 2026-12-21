/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedCylinderStep
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- At a positive state the two orientations have half the walk-step
mass when the step is a gluing. -/
theorem continuation_rate_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .largest) {p y : ℕ} (hp : 0 < p) :
    (if p ≤ y then
      ENNReal.ofReal ((OrientedStep.discovery (y - p)).rate q γ *
        (perimeterWeight rule q γ y / perimeterWeight rule q γ p))
    else
      ENNReal.ofReal ((OrientedStep.gluing (p - y - 1) true).rate q γ *
        (perimeterWeight rule q γ y / perimeterWeight rule q γ p)) +
      ENNReal.ofReal ((OrientedStep.gluing (p - y - 1) false).rate q γ *
        (perimeterWeight rule q γ y / perimeterWeight rule q γ p))) =
    perimeterAtom rule q γ p y := by
  have hf : splitFactor rule p y = 1 := by cases rule <;> simp_all [splitFactor]
  rw [perimeterAtom, ite_eq_right hp.ne', hf, one_mul]
  split
  · rename_i h
    rw [OrientedStep.rate, Nat.cast_sub h]
  · rename_i h
    have hc : Int.negSucc (p - y - 1) = (y : ℤ) - p := by omega
    rw [OrientedStep.rate, OrientedStep.rate, hc, ← ENNReal.ofReal_add]
    · congr 1; ring
    all_goals
      have hγ := hq.2.2.1
      have hstep : 0 ≤ stepLaw q γ ((y : ℤ) - p) := by unfold stepLaw; split <;> positivity
      have hw (n : ℕ) : 0 ≤ perimeterWeight rule q γ n := by
        cases rule
        · change 0 ≤ hUp n
          cases n with
          | zero => simp [hUp]
          | succ n => exact (hUp_pos (Nat.succ_pos n)).le
        · exact (tiltedPartition_pos hq n).le
        · exact (N12.hDown_pos n).le
      exact mul_nonneg (div_nonneg hstep (by norm_num)) (div_nonneg (hw _) (hw _))

theorem InfiniteWatchIndex.measure_goodCylinder {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (a : InfiniteWatchIndex A ℓ) :
    μ a.goodCylinder = μ a.cylinder := by
  apply measure_congr
  filter_upwards [ae_infiniteWatchGood hq A hℓ hμ] with u hu
  exact propext ⟨And.left, fun hc => ⟨hc, hu⟩⟩

private theorem slot_of_infinite_mark {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : InfiniteWatchIndex A ℓ) {u : BMap} (hu : u ∈ a.goodCylinder)
    {b : List u.Dart} (hb : b ∈ (A.explore u a.1).holes) (hi : (u.inside b).Infinite) :
    (A.explore u a.1).holes[a.2.2.val]? = some b := by
  let T := infiniteFrontierMark A hu.2.approx hu.2.frontier a.1
  let c := matchingHole A a.1 hu.1.1 a.2.2
  have hc := matchingHole_lookup A a.1 hu.1.1 a.2.2
  have h₁ := T.unique a.1 le_rfl b hb hi
  have h₂ := T.unique a.1 le_rfl c (matchingHole_mem A a.1 hu.1.1 a.2.2) (hu.1.2 c hc)
  exact (h₂.trans h₁.symm) ▸ hc

private theorem infinite_successor_shape {A : EdgePeelingAlgorithm} {ℓ k y : ℕ}
    {a : InfiniteWatchIndex A ℓ} {u : BMap}
    (hu : u ∈ a.goodCylinder) (hU : InfiniteWatchAt A ℓ k a.1 u) (hy : A.perimInf u (k + 1) = y) :
    0 < A.perimInf u k ∧ 0 < y ∧
      SelectedSlot A u a.1 a.2.2.val (A.perimInf u k) ∧
      ∃ s, u ∈ infiniteContinuation A (Quotient.out a.2.1.val) a.1 a.2.2.val (A.perimInf u k) y s := by
  obtain ⟨d, b, c, hb, hc, hbi, hci, hd, hdb, hchild, hP, hY⟩ := hU.successor
  let T := infiniteFrontierMark A hu.2.approx hu.2.frontier (a.1 + 1)
  have he (j : ℕ) (v : List u.Dart) (hv : v ∈ (A.explore u j).holes) : Even v.length := by
    obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu.2.approx j
    let : Finite m.Dart := hm
    exact (explore_cutGeometry A j ⟨f, hf⟩ hu.2.approx).even v hv
  obtain ⟨a₀, ha₀⟩ := he a.1 b hb
  obtain ⟨a₁, ha₁⟩ := he (a.1 + 1) c hc
  have hb₀ : b ≠ [] := (T.frontier a.1 (Nat.le_succ _)).valid.nonempty _ hb
  have hc₀ : c ≠ [] := (T.frontier (a.1 + 1) le_rfl).valid.nonempty _ hc
  have hposb := List.length_pos_iff.mpr hb₀
  have hposc := List.length_pos_iff.mpr hc₀
  have hp : 0 < A.perimInf u k := by omega
  have hy' : 0 < y := by omega
  have hslot := slot_of_infinite_mark a hu hb hbi
  obtain ⟨s, hs, hnew⟩ := letter_of_observed_daughter hu.2.approx hd hslot hdb hchild (by omega)
  rw [hP, hY, hy] at hs
  refine ⟨hp, hy', ⟨d, b, hd, hslot, hdb, by omega⟩, s, hu.1.1, hs, ?_⟩
  intro c' hc'
  exact Option.some.inj (hnew.symm.trans hc') ▸ hci

/-- The outstanding infinite continuation bound of Proposition 6.6. -/
theorem infinite_cylinder_step_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ)
    (a : InfiniteWatchIndex A ℓ) (k y : ℕ) (u : BMap) (hu : u ∈ a.cylinder)
    (hU : InfiniteWatchAt A ℓ k a.1 u) :
    μ (a.goodCylinder ∩ {v | A.perimInf v (k + 1) = y}) ≤
      μ a.goodCylinder * perimeterAtom .infinite q γ (A.perimInf u k) y := by
  let m := Quotient.out a.2.1.val
  let : Finite m.Dart := allMapClasses_out_finite _
  let B := a.goodCylinder ∩ {v | A.perimInf v (k + 1) = y}
  let p := A.perimInf u k
  let C (s : OrientedStep) := infiniteContinuation A m a.1 a.2.2.val p y s
  change μ B ≤ μ a.goodCylinder * perimeterAtom .infinite q γ p y
  by_cases hB : B.Nonempty
  · obtain ⟨v, hv, hY⟩ := hB
    obtain ⟨hV, hprefix⟩ := hU.transport hu hv.1 hv.2
    have hP : A.perimInf v k = p := (hprefix k le_rfl).symm
    obtain ⟨hp, hy, hvSlot, _⟩ := infinite_successor_shape hv hV hY
    rw [hP] at hp hvSlot
    have H := (selectedSlot_iff hv.1.1.choose_spec
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m a.1))).mpr hvSlot
    obtain ⟨n, hn⟩ := mem_iUnion.mp a.2.1.property
    have hper : m.perimeter = 2 * ℓ :=
      (P61.mapClass_out_constraints (⟨a.2.1.val, hn⟩ : mapClasses ℓ n)).2.1
    have hmass (s : OrientedStep) (hs : (p ≤ y ∧ s = .discovery (y - p)) ∨
        (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) :
        μ (C s) = μ a.goodCylinder * ENNReal.ofReal (s.rate q γ * (hUp y / hUp p)) := by
      rw [a.measure_goodCylinder hq hℓ hμ]
      exact measure_infiniteContinuation hq hper hμ H hp hy hs
    have hmap (w : BMap) (hw : w ∈ B) :
        ∃ s, w ∈ C s ∧ ((p ≤ y ∧ s = .discovery (y - p)) ∨
          (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) := by
      obtain ⟨hW, hprefix'⟩ := hU.transport hu hw.1.1 hw.1.2
      have he : A.perimInf w k = p := (hprefix' k le_rfl).symm
      obtain ⟨_, _, _, s, hs⟩ := infinite_successor_shape hw.1 hW hw.2
      rw [he] at hs
      exact ⟨s, hs, realizedLetter_cases hs.2.1⟩
    have hrate := continuation_rate_eq hq (by decide : PerimeterRule.infinite ≠ .largest) (y := y) hp
    by_cases h : p ≤ y
    · have hsub : B ⊆ C (.discovery (y - p)) := by
        intro w hw
        obtain ⟨s, hs, hl | hl⟩ := hmap w hw
        · exact hl.2 ▸ hs
        · omega
      refine (measure_mono hsub).trans_eq ?_
      rw [hmass _ (Or.inl ⟨h, rfl⟩), ← hrate, ite_eq_left h]
      rfl
    · have hl : y < p := by omega
      have hsub : B ⊆ C (.gluing (p - y - 1) true) ∪ C (.gluing (p - y - 1) false) := by
        intro w hw
        obtain ⟨s, hs, hh | hh⟩ := hmap w hw
        · exact (h hh.1).elim
        · rcases hh.2 with he | he
          · exact Or.inl (he ▸ hs)
          · exact Or.inr (he ▸ hs)
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
      rw [hmass _ (Or.inr ⟨hl, Or.inl rfl⟩), hmass _ (Or.inr ⟨hl, Or.inr rfl⟩),
        ← mul_add, ← hrate, ite_eq_right h]
      rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hB, measure_empty]
    exact zero_le

/-- The infinite perimeter has a measurable version with exactly the
translated upper Doob-transform transition probabilities. -/
theorem exists_isChain_perimInf {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∃ P : ℕ → BMap → ℕ, (∀ᵐ u ∂μ, ∀ k, P k u = A.perimInf u k) ∧
      SelfSimilarMarkovChains.IsChain (perimeterKernel hq .infinite) (Nat.succPNat ℓ)
        (fun k u => Nat.succPNat (P k u)) μ :=
  exists_isChain_perimInf_of_cylinder_le hq A hA hℓ hμ (infinite_cylinder_step_le hq A hℓ hμ)

end GrowthFragmentationMartingales.P66
