/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedMass
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import BGW.LocallyFinite.GenerationField
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryLimit

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P61 P63

private noncomputable abbrev treeLaw (μ : PMF ℕ) := BGW.LocallyFinite.bienaymeLaw μ.toMeasure

private noncomputable def leafTotal {k : ℕ} (T : Fin k → BGW.LocallyFinite.Tree) : ℕ∞ :=
  ∑ i, zetaA {0} (T i)

private noncomputable def inverseLeafCount (j : ℕ∞) : ℝ≥0∞ :=
  ((j : ℝ≥0∞) + 1)⁻¹

private noncomputable def forestInverseMoment (μ : PMF ℕ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ T, inverseLeafCount (leafTotal T) ∂(Measure.pi fun _ : Fin k => treeLaw μ)

private theorem measurable_leafCount :
    Measurable (fun T : BGW.LocallyFinite.Tree => (zetaA {0} T : ℝ≥0∞)) := by
  have he (T : BGW.LocallyFinite.Tree) :
      (zetaA {0} T : ℝ≥0∞) =
        ∑' u : BGW.LocallyFinite.Address, ({T : BGW.LocallyFinite.Tree |
          BGW.LocallyFinite.Present T u ∧ T.val u = 0}).indicator (fun _ => 1) T := by
    rw [zetaA, ← ENNReal.tsum_set_one]
    rw [tsum_subtype {u : BGW.LocallyFinite.Address | BGW.LocallyFinite.Present T u ∧ T.val u ∈ {0}}
      (fun _ => (1 : ℝ≥0∞))]
    apply tsum_congr
    intro u
    by_cases h : BGW.LocallyFinite.Present T u ∧ T.val u = 0 <;> simp [h]
  simp_rw [he]
  apply Measurable.tsum
  intro u
  apply measurable_const.indicator
  exact (BGW.LocallyFinite.measurableSet_present u).inter
    ((measurable_pi_apply u).comp measurable_subtype_coe (measurableSet_singleton 0))

private theorem measurable_leafTotal {k : ℕ} :
    Measurable (fun T : Fin k → BGW.LocallyFinite.Tree => (leafTotal T : ℝ≥0∞)) := by
  have he (T : Fin k → BGW.LocallyFinite.Tree) :
      (leafTotal T : ℝ≥0∞) = ∑ i, (zetaA {0} (T i) : ℝ≥0∞) :=
    map_sum ENat.toENNRealRingHom _ _
  simp_rw [he]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    measurable_leafCount.comp (measurable_pi_apply i)

private theorem inverseLeafCount_antitone : Antitone inverseLeafCount :=
  fun _ _ h => ENNReal.inv_le_inv.mpr (add_le_add_left (ENat.toENNReal_mono h) _)

private theorem forestInverseMoment_eq_sum (μ : PMF ℕ) (k : ℕ) :
    forestInverseMoment μ k =
      ∑' j : ℕ, ((j : ℝ≥0∞) + 1)⁻¹ * forestLeafMass μ k j := by
  let E (j : ℕ) : Set (Fin k → BGW.LocallyFinite.Tree) := {T | leafTotal T = (j : ℕ∞)}
  have hm (j : ℕ) : MeasurableSet (E j) := by
    have he : E j = (fun T : Fin k → BGW.LocallyFinite.Tree => (leafTotal T : ℝ≥0∞)) ⁻¹' {(j : ℝ≥0∞)} := by
      ext T
      change leafTotal T = (j : ℕ∞) ↔ (leafTotal T : ℝ≥0∞) = (j : ℝ≥0∞)
      rw [← ENat.toENNReal_coe, ENat.toENNReal_inj]
    rw [he]
    exact measurable_leafTotal (measurableSet_singleton _)
  have he (x : ℕ∞) : inverseLeafCount x =
      ∑' j : ℕ, ({z : ℕ∞ | z = (j : ℕ∞)}).indicator (fun _ => ((j : ℝ≥0∞) + 1)⁻¹) x := by
    cases x with
    | top => simp [inverseLeafCount]
    | coe k =>
      rw [tsum_eq_single k (fun j hj => by simp [hj.symm])]
      simp [inverseLeafCount]
  unfold forestInverseMoment
  simp_rw [he]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro j
    change (∫⁻ T, (E j).indicator (fun _ => ((j : ℝ≥0∞) + 1)⁻¹) T ∂_) = _
    rw [lintegral_indicator_const (hm j)]
    rfl
  · intro j
    exact (measurable_const.indicator (hm j)).aemeasurable

private theorem forestInverseMoment_succ_le (μ : PMF ℕ) (k : ℕ) :
    forestInverseMoment μ (k + 1) ≤ forestInverseMoment μ k := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => BGW.LocallyFinite.Tree) 0
  have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => treeLaw μ) 0
  let V := (treeLaw μ).prod (Measure.pi fun _ : Fin k => treeLaw μ)
  have h₁ : forestInverseMoment μ (k + 1) =
      ∫⁻ z, inverseLeafCount (leafTotal (E.symm z)) ∂V := by
    simpa only [E, MeasurableEquiv.symm_apply_apply, forestInverseMoment, V] using
      (hE.lintegral_map_equiv (fun z => inverseLeafCount (leafTotal (E.symm z)))).symm
  rw [h₁]
  calc
    _ ≤ ∫⁻ z, inverseLeafCount (leafTotal z.2) ∂V := by
      apply lintegral_mono
      intro z
      apply inverseLeafCount_antitone
      change (∑ i, zetaA {0} (z.2 i)) ≤ ∑ i, zetaA {0} (E.symm z i)
      rw [Fin.sum_univ_succ]
      change _ ≤ zetaA {0} z.1 + (∑ i, zetaA {0} (z.2 i))
      exact le_add_left le_rfl
    _ = _ := by
      have hm : Measurable (fun T : Fin k → BGW.LocallyFinite.Tree => inverseLeafCount (leafTotal T)) :=
        (measurable_leafTotal.add measurable_const).inv
      change (∫⁻ z, ((fun T => inverseLeafCount (leafTotal T)) ∘ Prod.snd) z
      ∂((treeLaw μ).prod (Measure.pi fun _ : Fin k => treeLaw μ))) = _
      rw [lintegral_prod _ (hm.comp measurable_snd).aemeasurable]
      simp [forestInverseMoment]

private theorem partWfull_eq_forestInverseMoment {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k : ℕ} (hk : 0 < k) :
    partWfull q k = ENNReal.ofReal (hDown k * γ ^ (-(k : ℤ))) *
      forestInverseMoment (mobileOffspring q γ hq) k := by
  have hz : partW q k 0 = 0 := by
    rw [partW, ENNReal.tsum_eq_zero]
    intro x
    have hx := (mapClass_out_constraints x).2.2
    let m := Quotient.out x.val
    let : Finite m.Dart := (mapClass_out_constraints x).1
    let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
    let : Nonempty m.Vertex := ⟨RootedMap.origin m.root⟩
    exact False.elim ((Nat.ne_of_gt Nat.card_pos) hx)
  rw [partWfull, ite_eq_right hk.ne', tsum_eq_zero_add' ENNReal.summable, hz, zero_add,
    forestInverseMoment_eq_sum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  have h := pointedCoeff q c γ θ hq k hk j
  have hB : ENNReal.ofReal (hDown k * γ ^ (-(k : ℤ))) =
      (Nat.choose (2 * k) k : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ k := by
    have := hq.2.2.1
    rw [← boundary_coefficient, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity)]
  rw [hB, ← mul_left_comm, ← h, ← mul_assoc, Nat.cast_add, Nat.cast_one]
  have hval : (j : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hfin : (j : ℝ≥0∞) + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
  rw [ENNReal.inv_mul_cancel hval hfin, one_mul]

/-- The unmarked partition ratio that occurs when an adjacent
identification leaves a single positive-perimeter hole. -/
theorem partWfull_adjacent_lower_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal γ * partWfull q (k + 1) ≤ partWfull q k := by
  have hγ := hq.2.2.1
  have hD (j : ℕ) : 0 ≤ hDown j := by unfold hDown; positivity
  have hB (j : ℕ) : 0 ≤ hDown j * γ ^ (-(j : ℤ)) :=
    mul_nonneg (hD _) (zpow_nonneg hγ.le _)
  have he : γ * (hDown (k + 1) * γ ^ (-((k + 1 : ℕ) : ℤ))) ≤ hDown k * γ ^ (-(k : ℤ)) := by
    have hg : γ ^ (-((k + 1 : ℕ) : ℤ)) = γ ^ (-(k : ℤ)) / γ := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hγ.ne']
      congr 1
      omega
    rw [hg]
    calc
      _ = hDown (k + 1) * γ ^ (-(k : ℤ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hDown_antitone (Nat.le_succ k))
        (zpow_nonneg hγ.le _)
  rw [partWfull_eq_forestInverseMoment hq (Nat.succ_pos k), partWfull_eq_forestInverseMoment hq hk,
    ← mul_assoc, ← ENNReal.ofReal_mul hγ.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal he) (forestInverseMoment_succ_le _ _)

end GrowthFragmentationMartingales.InfBoltzmann
