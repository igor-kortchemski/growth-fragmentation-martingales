/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport
public import GrowthFragmentationMartingales.Proofs.P66.PerimeterAtoms
public import GrowthFragmentationMartingales.Proofs.P64.Volume

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- Express gluing rates using the larger daughter. Propagating the
back orientation gives the same formula when the back daughter is larger. -/
noncomputable def OrderedPeel.largestRate (o : OrderedPeel) (q : ℕ → ℝ≥0)
    (γ : ℝ) (p : ℕ) : ℝ≥0∞ :=
  match o with
  | .discovery k => ENNReal.ofReal
      (stepLaw q γ k * (tiltedPartition q γ (p + k) / tiltedPartition q γ p))
  | .gluing a b => ENNReal.ofReal
      ((stepLaw q γ (Int.negSucc (min a b)) / 2) *
        (tiltedPartition q γ (max a b) / tiltedPartition q γ p))

/-- The probability of a realized ordered continuation is its exact
transition mass times the probability of the old history. -/
theorem OrderedPeel.Realizes.ordinary_cylinder_ratio
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {j p ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) {o : OrderedPeel} (h : o.Realizes A m j p) :
    cylinderMass q ℓ A m (j + 1) = cylinderMass q ℓ A m j * o.largestRate q γ p := by
  cases o with
  | discovery k => exact (show RealizedLetter (m := m) A j p (p + k) (.discovery k) from h).cylinder_ratio hq A hp
  | gluing a b =>
    rcases le_total b a with hab | hba
    · simpa only [OrderedPeel.largestRate, min_eq_right hab, max_eq_left hab, OrientedStep.rate,
        ordinaryWeight, tiltedPartition] using h.2.cylinder_ratio hq A hp
    · simpa only [OrderedPeel.largestRate, min_eq_left hba, max_eq_right hba, OrientedStep.rate,
        ordinaryWeight, tiltedPartition] using h.back_letter.cylinder_ratio hq A hp

/-- The same mass bounds a continuation inside any fixed old cylinder,
whether or not that ordered outcome has a finite representative. -/
theorem ordinary_ordered_continuation_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {m : BMap} {ℓ j p : ℕ} (o : OrderedPeel) :
    boltzmannLaw q ℓ {u : BMap | (A.explore m j).Same (A.explore u j) ∧ o.Realizes A u j p}
      ≤ cylinderMass q ℓ A m j * o.largestRate q γ p := by
  let E := {u : BMap | (A.explore m j).Same (A.explore u j) ∧ o.Realizes A u j p}
  by_cases h : ∃ v ∈ E, Finite v.Dart ∧ v.perimeter = 2 * ℓ
  · obtain ⟨v, ⟨hmv, hvo⟩, hv, hp⟩ := h
    let : Finite v.Dart := hv
    have hm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)
    have hv' := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v j)
    have he : {u : BMap | (A.explore m j).Same (A.explore u j)} =
        {u : BMap | (A.explore v j).Same (A.explore u j)} := by
      ext u
      exact ⟨fun h => same_trans hv' (same_symm hm hv' hmv) h,
        fun h => same_trans hm hmv h⟩
    have hE : E = {u | (A.explore v (j + 1)).Same (A.explore u (j + 1))} := by
      change {u | u ∈ {u : BMap | (A.explore m j).Same (A.explore u j)} ∧
        o.Realizes A u j p} = _
      rw [he]
      exact hvo.event_eq
    change boltzmannLaw q ℓ E ≤ _
    rw [hE]
    change cylinderMass q ℓ A v (j + 1) ≤ _
    rw [hvo.ordinary_cylinder_ratio hq hp]
    exact le_of_eq (congrArg (fun S => boltzmannLaw q ℓ S * o.largestRate q γ p) he.symm)
  · have hnull : ∀ᵐ u ∂boltzmannLaw q ℓ, u ∉ E :=
      (GrowthFragmentationMartingales.P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono
        fun u hu huv => h ⟨u, huv, hu⟩
    have he : boltzmannLaw q ℓ E = 0 := by
      rwa [ae_iff, show {u | ¬u ∉ E} = E by ext u; simp] at hnull
    change boltzmannLaw q ℓ E ≤ _
    rw [he]
    exact zero_le

/-- The probability of an ordinary continuation that retains a prescribed
largest perimeter satisfies the corresponding kernel bound. -/
theorem ordinary_largest_continuation_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {m : BMap} {ℓ j p k : ℕ} (hp : 0 < p) :
    boltzmannLaw q ℓ {u : BMap | (A.explore m j).Same (A.explore u j) ∧
      ∃ o : OrderedPeel, o.Realizes A u j p ∧ o.keepLargest p = k} ≤
      cylinderMass q ℓ A m j * perimeterAtom .largest q γ p k := by
  let E (o : OrderedPeel) := {u : BMap | (A.explore m j).Same (A.explore u j) ∧ o.Realizes A u j p}
  let H := {u : BMap | (A.explore m j).Same (A.explore u j) ∧
    ∃ o : OrderedPeel, o.Realizes A u j p ∧ o.keepLargest p = k}
  have hE (o : OrderedPeel) :
      boltzmannLaw q ℓ (E o) ≤ cylinderMass q ℓ A m j * o.largestRate q γ p :=
    ordinary_ordered_continuation_le hq A o
  change boltzmannLaw q ℓ H ≤ _
  by_cases hpk : p ≤ k
  · have hs : H ⊆ E (.discovery (k - p)) := by
      rintro u ⟨hu, o, ho, hk⟩
      cases o with
      | discovery a =>
        change p + a = k at hk
        have ha : a = k - p := by omega
        subst a
        exact ⟨hu, ho⟩
      | gluing a b =>
        change max a b = k at hk
        have he := ho.1
        omega
    refine (measure_mono hs).trans ((hE _).trans_eq ?_)
    have hz : (↑(k - p : ℕ) : ℤ) = (k : ℤ) - p := Nat.cast_sub hpk
    simp [OrderedPeel.largestRate, perimeterAtom, hp.ne', splitFactor, show p ≤ 2 * k by omega,
      hz, Nat.add_sub_of_le hpk, perimeterWeight]
  · let b := p - k - 1
    have hs : H ⊆ E (.gluing k b) ∪ E (.gluing b k) := by
      rintro u ⟨hu, o, ho, hk⟩
      cases o with
      | discovery a =>
        change p + a = k at hk
        omega
      | gluing a d =>
        change max a d = k at hk
        have he := ho.1
        rcases le_total d a with hda | had
        · rw [max_eq_left hda] at hk
          subst a
          have hd : d = b := by dsimp [b]; omega
          subst d
          exact Or.inl ⟨hu, ho⟩
        · rw [max_eq_right had] at hk
          subst d
          have ha : a = b := by dsimp [b]; omega
          subst a
          exact Or.inr ⟨hu, ho⟩
    by_cases hbk : b ≤ k
    · have hstep : Int.negSucc b = (k : ℤ) - p := by dsimp [b]; omega
      have hR₁ : (OrderedPeel.gluing k b).largestRate q γ p =
          ENNReal.ofReal ((stepLaw q γ ((k : ℤ) - p) / 2) *
            (tiltedPartition q γ k / tiltedPartition q γ p)) := by
        rw [OrderedPeel.largestRate, min_eq_right hbk, max_eq_left hbk, hstep]
      have hR₂ : (OrderedPeel.gluing b k).largestRate q γ p =
          (OrderedPeel.gluing k b).largestRate q γ p := by
        simp only [OrderedPeel.largestRate, min_comm b k, max_comm b k]
      by_cases he : b = k
      · have hs' : H ⊆ E (.gluing k b) := by simpa only [he, union_self] using hs
        refine (measure_mono hs').trans ((hE _).trans_eq ?_)
        have h₁ : ¬ p ≤ 2 * k := by dsimp [b] at he; omega
        have h₂ : p = 2 * k + 1 := by dsimp [b] at he; omega
        rw [hR₁, perimeterAtom, ite_eq_right hp.ne', splitFactor, ite_eq_right h₁, ite_eq_left h₂,
          perimeterWeight, perimeterWeight]
        congr 3
        ring
      · have h₁ : p ≤ 2 * k := by dsimp [b] at hbk he; omega
        refine (measure_mono hs).trans ((measure_union_le _ _).trans
          ((add_le_add (hE _) (hE _)).trans_eq ?_))
        rw [hR₂, ← mul_add, hR₁, perimeterAtom, ite_eq_right hp.ne', splitFactor, ite_eq_left h₁,
          perimeterWeight, perimeterWeight, one_mul]
        congr 1
        rw [← ENNReal.ofReal_add]
        · congr 1
          ring
        all_goals
          have hν : 0 ≤ stepLaw q γ ((k : ℤ) - p) := by
            rw [← hstep]
            have hγ := hq.2.2.1
            unfold stepLaw
            split <;> positivity
          have hratio := div_nonneg (tiltedPartition_pos hq k).le (tiltedPartition_pos hq p).le
          exact mul_nonneg (div_nonneg hν (by norm_num)) hratio
    · have hempty : H = ∅ := by
        ext u
        refine ⟨?_, False.elim⟩
        rintro ⟨_, o, ho, hk⟩
        cases o with
        | discovery a =>
          change p + a = k at hk
          omega
        | gluing a d =>
          change max a d = k at hk
          have he := ho.1
          dsimp [b] at hbk
          omega
      rw [hempty, measure_empty]
      exact zero_le

end GrowthFragmentationMartingales.P66
