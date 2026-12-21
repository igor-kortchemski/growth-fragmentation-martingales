/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Cycle
public import GrowthFragmentationMartingales.Proofs.P64.CycleKernel
public import GrowthFragmentationMartingales.Proofs.T68.SmallPieces
public import PlanarMapsGrowthFragmentations.Proofs.Proposition15Maximal

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

/-- On each history at which the cutoff exploration stops, use the cycle
martingale of the continuation. Its maximal inequality is charged to the
frozen cycles at the stopping time. The total charge is at most twice the
cutoff times the mean area. The hypothesis on `E` is the geometric comparison
with the frontier of the continuation. -/
theorem frozenDescendant_measure_le {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (cutoff : ℕ)
    (A : ℕ → EdgePeelingAlgorithm) (S : ℕ → Set BMap)
    (hS : ∀ k, MeasurableSet[(A k).filtration k] (S k))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hsmall : ∀ k m, m ∈ S k → ∀ cy ∈ ((A k).explore m k).holes, cy.length / 2 ≤ cutoff)
    (E : Set BMap) (b : NNReal)
    (hE : ∀ᵐ m ∂boltzmannLaw q ℓ, m ∈ E →
      ∃ k, m ∈ S k ∧ ∃ n, (b : ℝ) ≤ (A k).cycleMart q γ (k + n) m) :
    (b : ℝ≥0∞) * boltzmannLaw q ℓ E ≤
      (2 * (cutoff : ℝ≥0∞)) * ENNReal.ofReal (fDown q γ ℓ) := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  let V (m : BMap) : ℝ≥0∞ := Nat.card m.Vertex
  let hit (k : ℕ) := {m | ∃ n, (b : ℝ) ≤ (A k).cycleMart q γ (k + n) m} ∩ S k
  have hSm (k : ℕ) : MeasurableSet (S k) := (A k).filtration.le k _ (hS k)
  have hc (k : ℕ) (m : BMap) (hm : m ∈ S k) :
      (A k).cycleMart q γ k m ≤ 2 * (cutoff : ℝ) * (A k).areaMart q γ k m := by
    have H := T68.frozen_hole_weight_le_areaMart hq (A k) k cutoff m
    have hf : (Finset.univ : Finset (Fin ((A k).explore m k).holes.length)).filter
        (fun i => ((A k).explore m k).holes[i].length / 2 ≤ cutoff) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => hsmall k m hm _ (List.getElem_mem i.isLt)
    rw [hf] at H
    unfold EdgePeelingAlgorithm.cycleMart
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact H
  have hbound (k : ℕ) : (b : ℝ≥0∞) * μ (hit k) ≤ (2 * (cutoff : ℝ≥0∞)) * ∫⁻ m in S k, V m ∂μ := by
    have hh := Proposition15Node.maximal_on_history (P64.martingale_cycleMart hq hℓ (A k))
      (P64.cycleMart_nonneg (A k) hq) k (hS k) b
    refine hh.trans ?_
    have hscale : 2 * (cutoff : ℝ≥0∞) = ENNReal.ofReal (2 * (cutoff : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      norm_num
    rw [← P64.setLIntegral_areaMart_eq_card hq hℓ (A k) k (hS k), hscale,
      ← lintegral_const_mul _ ((P64.stronglyAdapted_areaMart (A k) q γ k).measurable.mono
        ((A k).filtration.le k) le_rfl |>.ennreal_ofReal)]
    refine lintegral_mono_ae ((ae_restrict_iff' (hSm k)).mpr (Eventually.of_forall fun m hm => ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hc k m hm)
  calc
    (b : ℝ≥0∞) * μ E ≤ (b : ℝ≥0∞) * μ (⋃ k, hit k) :=
      mul_le_mul_right (measure_mono_ae (hE.mono fun m he hm => by
        obtain ⟨k, hk, n, hn⟩ := he hm
        exact mem_iUnion.mpr ⟨k, ⟨⟨n, hn⟩, hk⟩⟩)) _
    _ ≤ (b : ℝ≥0∞) * ∑' k, μ (hit k) := mul_le_mul_right (measure_iUnion_le hit) _
    _ ≤ (2 * (cutoff : ℝ≥0∞)) * ∑' k, ∫⁻ m in S k, V m ∂μ := by
      simp only [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum hbound
    _ = (2 * (cutoff : ℝ≥0∞)) * ∫⁻ m in ⋃ k, S k, V m ∂μ := by
      rw [lintegral_iUnion hSm hd]
    _ ≤ (2 * (cutoff : ℝ≥0∞)) * ENNReal.ofReal (fDown q γ ℓ) := by
      apply mul_le_mul_right _ _
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [← Measure.restrict_univ (μ := μ), P64.lintegral_card_vertex_eq_pointed hq hℓ MeasurableSet.univ]
      let _ := (N12.weightClassNondegenerate_proof q c γ θ hq ℓ hℓ).2.2.2.2
      simp

/-- The upper-root harmonic weight uniformly dominates the power of
the half-perimeter. -/
theorem exists_fUp_lower_power_bound {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 0 < k → a * (k : ℝ) ^ (θ + 3 / 2) ≤ fUp q γ k := by
  obtain ⟨L, _, hL, _, hw⟩ := T68.exists_fDown_power_bounds hq
  refine ⟨2 * L, by positivity, fun k hk => ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : fUp q γ k = 2 * (k : ℝ) * fDown q γ k := by
    rw [fUp, fDown, P61.hUp_eq_two_mul_hDown, mul_div_assoc]
  rw [h, show θ + 3 / 2 = (θ + 1 / 2) + 1 by ring, Real.rpow_add hk', Real.rpow_one]
  calc
    _ = 2 * (k : ℝ) * (L * (k : ℝ) ^ (θ + 1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw k hk).1 (by positivity)

/-- Normalized frozen-descendant bound under the ordinary map law. At each
radius the geometric comparison must put the discarded mass below the
cycle martingale of a continuation of the corresponding stopped history. -/
theorem exists_frozenDescendant_power_tail_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ cutoff : ℕ,
      ∀ (A : ℕ → EdgePeelingAlgorithm) (S : ℕ → Set BMap),
      (∀ k, MeasurableSet[(A k).filtration k] (S k)) →
      Pairwise (fun i j => Disjoint (S i) (S j)) →
      (∀ k m, m ∈ S k → ∀ cy ∈ ((A k).explore m k).holes, cy.length / 2 ≤ cutoff) →
      ∀ (R : BMap → ℕ → ℝ) (ε : ℝ), 0 < ε →
      (∀ᵐ m ∂boltzmannLaw q ℓ, ∀ r, ∃ k, m ∈ S k ∧ ∃ n,
        (ℓ : ℝ) ^ (θ + 3 / 2) * R m r ≤ (A k).cycleMart q γ (k + n) m) →
      boltzmannLaw q ℓ {m | ∃ r, ε ≤ R m r} ≤ ENNReal.ofReal (C * cutoff / ℓ / ε) := by
  obtain ⟨_, U, _, hU, hw⟩ := T68.exists_fDown_power_bounds hq
  refine ⟨2 * U, by positivity, fun {ℓ} hℓ cutoff A S hS hd hs R ε hε hR => ?_⟩
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  let a := (ℓ : ℝ) ^ (θ + 3 / 2) * ε
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos hℓ' _) hε
  let b : ℝ≥0 := ⟨a, ha.le⟩
  have hhit := frozenDescendant_measure_le hq hℓ cutoff A S hS hd hs
    {m | ∃ r, ε ≤ R m r} b (by
      filter_upwards [hR] with m hm
      rintro ⟨r, hr⟩
      obtain ⟨k, hk, n, hn⟩ := hm r
      exact ⟨k, hk, n, (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hℓ'.le _)).trans hn⟩)
  have hb : (0 : ℝ≥0) < b := ha
  have hhit' : boltzmannLaw q ℓ {m | ∃ r, ε ≤ R m r} ≤
      ((2 * (cutoff : ℝ≥0∞)) * ENNReal.ofReal (fDown q γ ℓ)) / b := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hb).ne')
      (Or.inl ENNReal.coe_ne_top)).mpr ?_
    rwa [mul_comm]
  refine hhit'.trans ?_
  have hbound : fDown q γ ℓ ≤ U * (ℓ : ℝ) ^ (θ + 1 / 2) := (hw ℓ hℓ).2
  calc
    _ ≤ ((2 * (cutoff : ℝ≥0∞)) * ENNReal.ofReal (U * (ℓ : ℝ) ^ (θ + 1 / 2))) / b := by
      gcongr
    _ = ENNReal.ofReal (2 * U * cutoff / ℓ / ε) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
        ← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        show (b : ℝ) = a from rfl, ← ENNReal.ofReal_div_of_pos ha]
      congr 1
      dsimp [b, a]
      rw [show θ + 3 / 2 = (θ + 1 / 2) + 1 by ring, Real.rpow_add hℓ' (θ + 1 / 2) 1, Real.rpow_one]
      field_simp [hℓ'.ne', hε.ne', (Real.rpow_pos_of_pos hℓ' (θ + 1 / 2)).ne']

end GrowthFragmentationMartingales.T68R
