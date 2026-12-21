/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteNormalization

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- Each unpointed class contributes its weight once for each vertex. -/
theorem partWpt_eq_tsum (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWpt q ℓ =
      ∑' x : allMapClasses ℓ,
        (Nat.card (Quotient.out x.val).Vertex : ℝ≥0∞) * (Quotient.out x.val).weight q := by
  rw [partWpt, ite_eq_right hℓ.ne', ← (mapClassesSigmaEquiv ℓ).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  rw [partW, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  rw [mapClassesSigmaEquiv_val, (P61.mapClass_out_constraints x).2.2]

theorem partWpt_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : partWpt q ℓ ≠ ∞ := by
  rw [P61.pointedTotal hq hℓ]
  exact ENNReal.ofReal_ne_top

theorem partWpt_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < partWpt q ℓ := by
  rw [P61.pointedTotal hq hℓ, ENNReal.ofReal_pos, hDown]
  have hg : 0 < γ := hq.2.2.1
  have hc : 0 < Nat.choose (2 * ℓ) ℓ := Nat.choose_pos (by omega)
  positivity

theorem partWfull_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < partWfull q ℓ := by
  by_contra! h
  have hz := (partWfull_eq_tsum q hℓ).symm.trans (le_antisymm h bot_le)
  have he : partWpt q ℓ = 0 := by
    rw [partWpt_eq_tsum q hℓ, ENNReal.tsum_eq_zero]
    intro x
    rw [ENNReal.tsum_eq_zero.mp hz x, mul_zero]
  exact (partWpt_pos hq hℓ).ne' he

/-- The area correction is the ratio of pointed and unpointed partition functions. -/
theorem ofReal_fDown_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ENNReal.ofReal (fDown q γ ℓ) = partWpt q ℓ / partWfull q ℓ := by
  have hg : 0 < γ := hq.2.2.1
  have hc : 0 < Nat.choose (2 * ℓ) ℓ := Nat.choose_pos (by omega)
  have hd : 0 ≤ hDown ℓ := by unfold hDown; positivity
  have hw : 0 < (partWfull q ℓ).toReal :=
    ENNReal.toReal_pos (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)
  rw [P61.pointedTotal hq hℓ, ← ENNReal.ofReal_toReal (partWfull_ne_top hq hℓ),
    ← ENNReal.ofReal_div_of_pos hw, fDown, zpow_neg, zpow_natCast]
  congr 1
  ring

theorem fDown_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < fDown q γ ℓ := by
  rw [← ENNReal.ofReal_pos, ofReal_fDown_eq hq hℓ]
  exact ENNReal.div_pos (partWpt_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)

/-- A pointed event is the normalized sum over classes and their marked vertices. -/
theorem pointedBoltzmannLaw_apply (q : ℕ → ℝ≥0) (ℓ : ℕ) (S : Set PMap) :
    pointedBoltzmannLaw q ℓ S =
      (∑' x : allMapClasses ℓ,
        ∑' _ : {v : (Quotient.out x.val).Vertex // ⟨Quotient.out x.val, v⟩ ∈ S},
          (Quotient.out x.val).weight q) / partWpt q ℓ := by
  have hS : MeasurableSet S := trivial
  rw [pointedBoltzmannLaw, Measure.sum_apply _ hS, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  let m := Quotient.out x.val
  let T : Set m.Vertex := {v | (⟨m, v⟩ : PMap) ∈ S}
  let w : m.Vertex → ℝ≥0∞ := fun _ => m.weight q * (partWpt q ℓ)⁻¹
  rw [Measure.sum_apply _ hS, ← ENNReal.tsum_mul_right]
  change _ = ∑' v : T, w v.val
  rw [tsum_subtype T w]
  apply tsum_congr
  intro v
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, div_eq_mul_inv]
  by_cases hv : (⟨m, v⟩ : PMap) ∈ S <;> simp [hv, T, w, m]

theorem pointedBoltzmannLaw_apply_fibre (q : ℕ → ℝ≥0) (ℓ : ℕ) (S : Set BMap)
    (T : Set PMap) :
    pointedBoltzmannLaw q ℓ {p | p.map ∈ S ∧ p ∈ T} =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        ∑' _ : {v : (Quotient.out x.val.val).Vertex // ⟨Quotient.out x.val.val, v⟩ ∈ T},
          (Quotient.out x.val.val).weight q) / partWpt q ℓ := by
  rw [pointedBoltzmannLaw_apply]
  apply congrArg (· / partWpt q ℓ)
  let C : Set (allMapClasses ℓ) := {x | Quotient.out x.val ∈ S}
  let w (x : allMapClasses ℓ) := ∑' _ : {v : (Quotient.out x.val).Vertex //
    ⟨Quotient.out x.val, v⟩ ∈ T}, (Quotient.out x.val).weight q
  change _ = ∑' x : C, w x.val
  rw [tsum_subtype C w]
  apply tsum_congr
  intro x
  let m := Quotient.out x.val
  let V : Set m.Vertex := {v | (⟨m, v⟩ : PMap) ∈ T}
  change (∑' _ : {v : m.Vertex // x ∈ C ∧ v ∈ V}, m.weight q) = C.indicator w x
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]
    exact (Equiv.subtypeEquivRight (fun v : m.Vertex => and_iff_right hx :
      ∀ v, (x ∈ C ∧ v ∈ V) ↔ v ∈ V)).tsum_eq (fun _ : V => m.weight q)
  · rw [indicator_of_notMem hx]
    exact ENNReal.tsum_eq_zero.mpr fun v => (hx v.property.1).elim

theorem pointedBoltzmannLaw_apply_map (q : ℕ → ℝ≥0) (ℓ : ℕ) (S : Set BMap) :
    pointedBoltzmannLaw q ℓ {p | p.map ∈ S} =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) *
          (Quotient.out x.val.val).weight q) / partWpt q ℓ := by
  have h : {p : PMap | p.map ∈ S} = {p : PMap | p.map ∈ S ∧ p ∈ (univ : Set PMap)} := by simp
  rw [h, pointedBoltzmannLaw_apply_fibre]
  apply congrArg (· / partWpt q ℓ)
  apply tsum_congr
  intro x
  let m := Quotient.out x.val.val
  change (∑' _ : (univ : Set m.Vertex), m.weight q) = _
  rw [(Equiv.Set.univ m.Vertex).tsum_eq (fun _ => m.weight q)]
  let : Finite m.Dart := allMapClasses_out_finite x.val
  let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Fintype m.Vertex := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

end GrowthFragmentationMartingales.P63
