/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.CutoffRestart

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- Descendant power mass of one filling, without removing any descendants
that have grown above the original cutoff. -/
@[expose] noncomputable def frontierPower (θ : ℝ) (ℓ : ℕ) (A : EdgePeelingAlgorithm)
    (n : ℕ) (u : BMap) : ℝ :=
  ((A.explore u n).holes.map (fun d => ((d.length / 2 : ℕ) / (ℓ : ℝ)) ^ (θ+3/2))).sum

private theorem frontierPower_le_upperMass {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {L : ℝ} (hL : 0 < L)
    (hweight : ∀ k : ℕ, 0 < k → L * (k : ℝ) ^ (θ+1/2) ≤ fDown q γ k)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ) (u : BMap) :
    (2*L*(ℓ : ℝ)^(θ+3/2)) * frontierPower θ ℓ A n u ≤ upperFrontierMass q γ A n u := by
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  unfold frontierPower upperFrontierMass
  simp only [← List.ofFn_getElem_eq_map,List.sum_ofFn,Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  let k := (A.explore u n).holes[j.val].length / 2
  change (2*L*(ℓ : ℝ)^(θ+3/2)) * (((k : ℕ) : ℝ) / ℓ) ^ (θ+3/2) ≤ fUp q γ k
  by_cases hk : k = 0
  · have H : θ+3/2 ≠ 0 := by linarith [hq.2.2.2.1]
    simp only [hk,Nat.cast_zero,zero_div,Real.zero_rpow H,mul_zero]
    simp [fUp, P61.hUp_eq_two_mul_hDown]
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have H := hweight k (Nat.pos_of_ne_zero hk)
    have hF : fUp q γ k = 2 * k * fDown q γ k := by
      rw [fUp,fDown,P61.hUp_eq_two_mul_hDown,mul_div_assoc]
    rw [hF,Real.div_rpow hk'.le hℓ'.le,
      show θ+3/2 = θ+1/2+1 by ring,Real.rpow_add hk',Real.rpow_one]
    rw [show (2 * L * (ℓ : ℝ) ^ (θ+1/2+1)) *
        (((k : ℝ) ^ (θ+1/2) * k) / (ℓ : ℝ) ^ (θ+1/2+1)) =
        2*(k : ℝ)*(L*(k : ℝ)^(θ+1/2)) by
      field_simp [Real.rpow_pos_of_pos hℓ' (θ+1/2+1) |>.ne']]
    exact mul_le_mul_of_nonneg_left H (by positivity)

/-- The probability that one filling frozen at a small size ever exceeds
the indicated descendant power mass tends uniformly to zero with the cutoff.
The bound counts all descendants inside the restarted filling. -/
theorem exists_measure_ordinary_frozen_descendantPower_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ A : EdgePeelingAlgorithm,
      let C := cutoffLayerAlgorithm ⌊δ * ℓ⌋₊
      boltzmannLaw q ℓ {u | ∃ n, C.next u (C.explore u n) = none ∧
        (∀ j < n, C.next u (C.explore u j) ≠ none) ∧
        ∃ (H : CutGeometry (C.explore u n)) (d : List u.Dart) (hd : d ∈ (C.explore u n).holes),
          ∃ i, ε ≤ frontierPower θ ℓ A i (H.filling hd)} ≤ ENNReal.ofReal ρ := by
  obtain ⟨L,U,hL,hU,hweight⟩ := exists_fDown_power_bounds hq
  let M := 2*U/ρ
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := (ρ/2) * (L*ε) / M
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun {ℓ} hℓ A => ?_⟩
  let cutoff := ⌊δ * (ℓ : ℝ)⌋₊
  let C := cutoffLayerAlgorithm cutoff
  let s := (ℓ : ℝ)^(θ+1/2)
  let a := M*s
  let budget := 2 * (δ * ℓ) * a
  let threshold := (2*L*(ℓ : ℝ)^(θ+3/2))*ε
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hs : 0 < s := Real.rpow_pos_of_pos hℓ' _
  have ha : 0 < a := mul_pos hM hs
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  let E := {u | ∃ n, a ≤ C.areaMart q γ n u}
  let F := {u | ∃ n, C.next u (C.explore u n) = none ∧
    (∀ j < n, C.next u (C.explore u j) ≠ none) ∧ upperFrontierMass q γ C n u ≤ budget ∧
    ∃ (H : CutGeometry (C.explore u n)) (d : List u.Dart) (hd : d ∈ (C.explore u n).holes),
      ∃ i, threshold ≤ upperFrontierMass q γ A i (H.filling hd)}
  have hF := measure_ordinary_cutoff_any_filling_upperFrontier_le hq hℓ cutoff A (budget := budget) ht
  change boltzmannLaw q ℓ F ≤ ENNReal.ofReal (budget / threshold) at hF
  have hratio : budget / threshold = ρ/2 := by
    dsimp only [budget,threshold,a,s,δ]
    have hpow : (ℓ : ℝ) ^ (θ+3/2) = (ℓ : ℝ) ^ (θ+1/2) * ℓ := by
      calc
        _ = (ℓ : ℝ) ^ ((θ+1/2)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hℓ', Real.rpow_one]
    rw [hpow]
    field_simp [hM.ne',(Real.rpow_pos_of_pos hℓ' (θ+1/2)).ne']
  rw [hratio] at hF
  have hArea := measure_areaMart_sup_le hq hℓ C a.toNNReal
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ ha.le] at hArea
  change ENNReal.ofReal a * boltzmannLaw q ℓ E ≤ _ at hArea
  have hE : boltzmannLaw q ℓ E ≤ ENNReal.ofReal (ρ/2) := by
    -- Cancel the positive macroscopic area scale.
    have H : boltzmannLaw q ℓ E ≤ ENNReal.ofReal (fDown q γ ℓ) / ENNReal.ofReal a :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    refine H.trans ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_div_of_nonneg_right (hweight ℓ hℓ).2 ha.le).trans_eq ?_
    change U*s/(M*s) = ρ/2
    rw [mul_div_mul_right _ _ hs.ne']
    dsimp [M]
    field_simp
  have hsub : {u | ∃ n, C.next u (C.explore u n) = none ∧
      (∀ j < n, C.next u (C.explore u j) ≠ none) ∧
      ∃ (H : CutGeometry (C.explore u n)) (d : List u.Dart) (hd : d ∈ (C.explore u n).holes),
        ∃ i, ε ≤ frontierPower θ ℓ A i (H.filling hd)} ⊆ E ∪ F := by
    rintro u ⟨n,hn,hs',H,b,hb,i,hi⟩
    by_cases hArea' : a ≤ C.areaMart q γ n u
    · exact Or.inl ⟨n,hArea'⟩
    · right
      have hcap := (cutoffLayerAlgorithm_none_iff (explore_reachable C u n) cutoff).mp hn
      have hbudget : upperFrontierMass q γ C n u ≤ budget := by
        have hW := frozen_hole_weight_le_areaMart hq C n cutoff u
        have hAll : (Finset.univ.filter (fun j : Fin (C.explore u n).holes.length =>
            (C.explore u n).holes[j].length / 2 ≤ cutoff)) = Finset.univ :=
          Finset.filter_true_of_mem (fun j _ => hcap _ (List.getElem_mem j.isLt))
        rw [hAll] at hW
        unfold upperFrontierMass
        rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
        have hco : (cutoff : ℝ) ≤ δ*ℓ := Nat.floor_le (by positivity)
        exact hW.trans (mul_le_mul (by gcongr) (le_of_not_ge hArea')
          (P64.areaMart_nonneg C hq n u) (by positivity))
      refine ⟨n,hn,hs',hbudget,H,b,hb,i,?_⟩
      exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
        (frontierPower_le_upperMass hq hL (fun k hk => (hweight k hk).1) hℓ A i _)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hE hF).trans_eq ?_))
  rw [← ENNReal.ofReal_add (half_pos hρ).le (half_pos hρ).le,add_halves]

end GrowthFragmentationMartingales.T68
