/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.Enumeration
public import GrowthFragmentationMartingales.Proofs.P63.FiniteLaw

@[expose] public section


open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations

namespace GrowthFragmentationMartingales.N12

theorem partWfull_le_partWpt (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWfull q ℓ ≤ partWpt q ℓ := by
  rw [partWfull, partWpt, ite_eq_right hℓ.ne', ite_eq_right hℓ.ne']
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : n = 0
  · subst n
    suffices partW q ℓ 0 = 0 by simp [this]
    rw [partW, ENNReal.tsum_eq_zero]
    intro x
    obtain ⟨hfinite, _, hcard⟩ := P61.mapClass_out_constraints x
    let M := Quotient.out (x : Quotient BMap.isoSetoid)
    let : Finite M.Dart := hfinite
    let : Finite M.Vertex := inferInstanceAs (Finite (Quotient _))
    let : Nonempty M.Vertex := ⟨RootedMap.origin M.root⟩
    have hpos : 0 < Nat.card M.Vertex := Nat.card_pos
    rw [hcard] at hpos
    exact (lt_irrefl 0 hpos).elim
  · exact le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

theorem partWfull_pos_of_partWpt_pos (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (h : 0 < partWpt q ℓ) : 0 < partWfull q ℓ := by
  have hne : partWpt q ℓ ≠ 0 := h.ne'
  rw [partWpt, ite_eq_right hℓ.ne'] at hne
  have hne' : ¬ ∀ n : ℕ, (n : ℝ≥0∞) * partW q ℓ n = 0 := by
    intro hall
    apply hne
    exact ENNReal.tsum_eq_zero.mpr hall
  push Not at hne'
  obtain ⟨n, hn⟩ := hne'
  have hp : partW q ℓ n ≠ 0 := fun hzero => hn (by simp [hzero])
  rw [partWfull, ite_eq_right hℓ.ne']
  exact pos_iff_ne_zero.mpr fun hzero => hp ((ENNReal.tsum_eq_zero.mp hzero) n)

theorem hDown_pos (ℓ : ℕ) : 0 < hDown ℓ := by
  rw [hDown]
  exact div_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos (by norm_num) _)

theorem partWpos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < partWfull q ℓ := by
  apply partWfull_pos_of_partWpt_pos q hℓ
  rw [P61.pointedTotal hq hℓ, ENNReal.ofReal_pos]
  exact mul_pos (hDown_pos ℓ) (zpow_pos hq.2.2.1 _)

theorem partWfinite {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : partWfull q ℓ < ⊤ := by
  apply (partWfull_le_partWpt q hℓ).trans_lt
  rw [P61.pointedTotal hq hℓ]
  exact ENNReal.ofReal_lt_top

theorem boltzmannLaw_prob (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hpos : 0 < partWfull q ℓ) (hfin : partWfull q ℓ < ⊤) :
    IsProbabilityMeasure (boltzmannLaw q ℓ) := by
  constructor
  rw [boltzmannLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul]
  simp only [div_eq_mul_inv, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.tsum_mul_right]
  rw [← P63.partWfull_eq_tsum q hℓ, ENNReal.mul_inv_cancel hpos.ne' hfin.ne]


theorem partWpt_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < partWpt q ℓ := by
  rw [P61.pointedTotal hq hℓ, ENNReal.ofReal_pos]
  exact mul_pos (hDown_pos ℓ) (zpow_pos hq.2.2.1 _)

theorem partWpt_finite {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : partWpt q ℓ < ⊤ := by
  rw [P61.pointedTotal hq hℓ]
  exact ENNReal.ofReal_lt_top

private theorem class_size_unique {ℓ n k : ℕ} {x : Quotient BMap.isoSetoid}
    (hn : x ∈ mapClasses ℓ n) (hk : x ∈ mapClasses ℓ k) : n = k := by
  exact ((P61.mapClass_out_constraints ⟨x, hn⟩).2.2.symm.trans
    (P61.mapClass_out_constraints ⟨x, hk⟩).2.2)

private noncomputable def classSigmaEquiv (ℓ : ℕ) :
    (Σ n : ℕ, mapClasses ℓ n) ≃ allMapClasses ℓ := by
  let F : (Σ n : ℕ, mapClasses ℓ n) → allMapClasses ℓ := fun x =>
    ⟨x.2.val, mem_iUnion.mpr ⟨x.1, x.2.property⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro a b h
    have hab : a.2.val = b.2.val := congrArg Subtype.val h
    have hsize := class_size_unique a.2.property (show a.2.val ∈ mapClasses ℓ b.1 by
      rw [hab]
      exact b.2.property)
    obtain ⟨n, x⟩ := a
    obtain ⟨k, y⟩ := b
    dsimp only at hsize
    subst k
    exact congrArg (Sigma.mk n) (Subtype.ext hab)
  · intro a
    obtain ⟨n, hn⟩ := mem_iUnion.mp a.property
    exact ⟨⟨n, a.val, hn⟩, rfl⟩

theorem partWpt_eq_tsum_pointed (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWpt q ℓ = ∑' x : allMapClasses ℓ,
      ∑' _v : (Quotient.out (x : Quotient BMap.isoSetoid)).Vertex,
        (Quotient.out (x : Quotient BMap.isoSetoid)).weight q := by
  rw [partWpt, ite_eq_right hℓ.ne', ← (classSigmaEquiv ℓ).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [← P61.sum_pointed_weights q ℓ n, ENNReal.tsum_sigma']
  rfl

theorem pointedBoltzmannLaw_prob (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hpos : 0 < partWpt q ℓ) (hfin : partWpt q ℓ < ⊤) :
    IsProbabilityMeasure (pointedBoltzmannLaw q ℓ) := by
  constructor
  rw [pointedBoltzmannLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul]
  simp only [div_eq_mul_inv, Set.indicator_univ, Pi.one_apply, mul_one]
  simp_rw [ENNReal.tsum_mul_right]
  rw [← partWpt_eq_tsum_pointed q hℓ, ENNReal.mul_inv_cancel hpos.ne' hfin.ne]

theorem weightClassNondegenerate_proof : WeightClassNondegenerate := by
  intro q c γ θ hq ℓ hℓ
  have hℓ' : 0 < ℓ := hℓ
  exact ⟨partWpos hq hℓ', partWfinite hq hℓ', partWpt_finite hq hℓ',
    boltzmannLaw_prob q hℓ' (partWpos hq hℓ') (partWfinite hq hℓ'),
    pointedBoltzmannLaw_prob q hℓ' (partWpt_pos hq hℓ') (partWpt_finite hq hℓ')⟩

end GrowthFragmentationMartingales.N12
