/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.VolumeLimit

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

theorem pointedBoltzmann_vertex_count (q : ℕ → ℝ≥0) (ℓ j : ℕ) :
    pointedBoltzmannLaw q ℓ {p | Nat.card p.map.Vertex = j} =
      (j : ℝ≥0∞) * partW q ℓ j / partWpt q ℓ := by
  let S : Set BMap := {m | Nat.card m.Vertex = j}
  let A := {x : allMapClasses ℓ // Quotient.out x.val ∈ S}
  change pointedBoltzmannLaw q ℓ {p | p.map ∈ S} = _
  rw [P63.pointedBoltzmannLaw_apply_map, partW]
  have hp (x : allMapClasses ℓ) : (Quotient.out x.val).perimeter = 2 * ℓ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)).2.1
  let e : A ≃ mapClasses ℓ j := Equiv.ofBijective
    (fun x => ⟨x.val.val, Quotient.out x.val.val, ⟨P63.allMapClasses_out_finite x.val,
      hp x.val, x.property⟩, Quotient.out_eq _⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : mapClasses ℓ j => z.val) h)), fun x =>
      ⟨⟨P63.sizedToAll ℓ j x, (P61.mapClass_out_constraints x).2.2⟩, Subtype.ext rfl⟩⟩
  apply congrArg (· / partWpt q ℓ)
  rw [← ENNReal.tsum_mul_left, ← e.tsum_eq]
  exact tsum_congr fun x => by
    change (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) *
      (Quotient.out x.val.val).weight q = (j : ℝ≥0∞) * (Quotient.out x.val.val).weight q
    rw [show Nat.card (Quotient.out x.val.val).Vertex = j from x.property]

/-- Exact transform of the pointed volume. The factor `s` counts the marked
vertex, outside the forest leaf count. -/
theorem pointedBoltzmann_volume_transform {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℝ≥0∞) :
    ∫⁻ p, s ^ Nat.card p.map.Vertex ∂pointedBoltzmannLaw q ℓ =
      s * P64.leafTransform (P61.mobileOffspring q γ hq) s ^ ℓ := by
  let m := pointedBoltzmannLaw q ℓ
  let V (p : PMap) := Nat.card p.map.Vertex
  let C := (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ
  have hC : partWpt q ℓ = C := by
    rw [P61.pointedTotal hq hℓ, ← P61.boundary_coefficient,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by have := hq.2.2.1; positivity),
      ENNReal.ofReal_natCast]
  change (∫⁻ p, s ^ V p ∂m) = _
  rw [← lintegral_map' (measurable_of_countable (fun k : ℕ => s ^ k)).aemeasurable
    (show Measurable V from fun _ _ => trivial).aemeasurable, lintegral_countable']
  have hf (k : ℕ) : m.map V {k} = (k : ℝ≥0∞) * partW q ℓ k / partWpt q ℓ := by
    rw [Measure.map_apply (show Measurable V from fun _ _ => trivial) (measurableSet_singleton _)]
    exact pointedBoltzmann_vertex_count q ℓ k
  simp_rw [hf]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, ENNReal.zero_div, mul_zero, zero_add]
  have hterm (j : ℕ) : s ^ (j + 1) *
      ((↑(j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) / partWpt q ℓ) =
      s * (s ^ j * P61.forestLeafMass (P61.mobileOffspring q γ hq) ℓ j) := by
    rw [P61.pointedCoeff q c γ θ hq ℓ hℓ j]
    change s ^ (j + 1) * (C * P61.forestLeafMass (P61.mobileOffspring q γ hq) ℓ j /
      partWpt q ℓ) = _
    rw [← hC, mul_comm (partWpt q ℓ),
      ENNReal.mul_div_cancel_right (P63.partWpt_pos hq hℓ).ne' (P63.partWpt_ne_top hq hℓ),
      pow_succ]
    ac_rfl
  calc
    _ = ∑' j : ℕ, s * (s ^ j * P61.forestLeafMass (P61.mobileOffspring q γ hq) ℓ j) :=
      tsum_congr fun j => by simpa only [Nat.cast_add_one] using hterm j
    _ = _ := by rw [ENNReal.tsum_mul_left, P64.forestLeafMass_transform hq]

/-- Pointed vertex volume at scale `ℓ^(θ + 1/2)` converges at every positive
Laplace parameter. -/
theorem tendsto_pointedVolume_laplace {q : ℕ → ℝ≥0} {c γ θ z : ℝ}
    (hq : IsWeightClass q c γ θ) (hz : 0 < z) :
    let a := θ + 1 / 2
    let μ := P61.mobileOffspring q γ hq
    Tendsto (fun n : ℕ =>
      (∫⁻ p, ENNReal.ofReal (Real.exp ((-z / ((n : ℝ) + 1) ^ a) * Nat.card p.map.Vertex))
        ∂pointedBoltzmannLaw q (n + 1)).toReal) atTop
      (𝓝 (Real.exp (-((z * (μ 0).toReal / offspringLaplaceCoeff c a) ^ (1 / a))))) := by
  intro a μ
  let v (n : ℕ) := -z / ((n : ℝ) + 1) ^ a
  let F (n : ℕ) := (P64.leafTransform μ (ENNReal.ofReal (Real.exp (v n)))).toReal ^ (n + 1)
  have ha : 0 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Nat.cast_add, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha).comp hR)
  have he : Tendsto (fun n => Real.exp (v n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hv
  have hF := tendsto_mobileForest_transform hq hz
  change Tendsto F atTop _ at hF
  have h := he.mul hF
  rw [one_mul] at h
  apply h.congr
  intro n
  change Real.exp (v n) * F n =
    (∫⁻ p, ENNReal.ofReal (Real.exp (v n * Nat.card p.map.Vertex))
      ∂pointedBoltzmannLaw q (n + 1)).toReal
  have hterm (p : PMap) :
      ENNReal.ofReal (Real.exp (v n * Nat.card p.map.Vertex)) =
        ENNReal.ofReal (Real.exp (v n)) ^ Nat.card p.map.Vertex := by
    rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  simp_rw [hterm]
  rw [pointedBoltzmann_volume_transform hq (Nat.succ_pos n), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
end GrowthFragmentationMartingales.C67
