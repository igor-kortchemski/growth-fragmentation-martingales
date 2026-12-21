/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.CycleReduction
public import GrowthFragmentationMartingales.Proofs.P64.FibreVolume
public import GrowthFragmentationMartingales.Proofs.P64.TransformLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P64

/-- Internal volume and ordered hole half-perimeters suffice for the
conditional volume transforms. -/
noncomputable def explorationProfile (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) : ℕ × List ℕ :=
  (internalVertices (A.explore m n), (A.explore m n).holes.map (fun c => c.length / 2))

theorem explorationProfile_eq_of_same (A : EdgePeelingAlgorithm) {n : ℕ} {m u : BMap}
    (h : (A.explore m n).Same (A.explore u n)) :
    explorationProfile A n m = explorationProfile A n u := by
  obtain ⟨f, hf⟩ := h
  have hs := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
  have he := congrArg (List.map (fun k : ℕ => k / 2)) (same_perimeters ⟨f, hf⟩)
  exact Prod.ext (internalVertices_eq_of_isIso hf hs) (by
    simpa only [explorationProfile, List.map_map, Function.comp_def] using he)

noncomputable def markedProfile (q : ℕ → ℝ≥0) (γ : ℝ) (s t : ℝ≥0∞)
    (P : ℕ × List ℕ) : ℝ≥0∞ :=
  let b := P.1
  let L (i : Fin P.2.length) := P.2[i]
  s ^ b * ((b : ℝ≥0∞) * ∏ i, volumeTransform q (L i) s) +
  s ^ b * ∑ j, (ENNReal.ofReal (fDown q γ (L j)) * (s * t ^ L j)) *
    ∏ i, if i = j then 1 else volumeTransform q (L i) s

/-- The state-dependent prediction of the volume weighted by the
Boltzmann generating-function parameter. -/
noncomputable def markedVolumePred {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (s : ℝ≥0∞) (m : BMap) : ℝ≥0∞ :=
  markedProfile q γ s (leafTransform (P61.mobileOffspring q γ hq) s) (explorationProfile A n m)

theorem markedVolumePred_eq_of_same {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {n : ℕ} (s : ℝ≥0∞) {m u : BMap}
    (h : (A.explore m n).Same (A.explore u n)) :
    markedVolumePred hq A n s m = markedVolumePred hq A n s u := by
  unfold markedVolumePred
  rw [explorationProfile_eq_of_same A h]

/-- The profile formula written with the original exploration's hole indices. -/
theorem markedVolumePred_eq_formula {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (s : ℝ≥0∞) (m : BMap) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let t := leafTransform (P61.mobileOffspring q γ hq) s
    markedVolumePred hq A n s m =
      s ^ internalVertices e * ((internalVertices e : ℝ≥0∞) * ∏ i, volumeTransform q (L i) s) +
      s ^ internalVertices e * ∑ j, (ENNReal.ofReal (fDown q γ (L j)) * (s * t ^ L j)) *
        ∏ i, if i = j then 1 else volumeTransform q (L i) s := by
  intro e L t
  let l := e.holes.map (fun x => x.length / 2)
  let I : Fin l.length ≃ Fin e.holes.length := finCongr (List.length_map _)
  have hi (i : Fin l.length) : l[i] = L (I i) := by
    change (e.holes.map (fun x => x.length / 2))[i.val]'i.isLt = _
    rw [List.getElem_map]
    rfl
  change s ^ internalVertices e * ((internalVertices e : ℝ≥0∞) *
    ∏ i : Fin l.length, volumeTransform q l[i] s) +
      s ^ internalVertices e * (∑ j : Fin l.length,
        (ENNReal.ofReal (fDown q γ l[j]) * (s * t ^ l[j])) *
          ∏ i : Fin l.length, if i = j then 1 else volumeTransform q l[i] s) = _
  rw [Fintype.prod_equiv I (fun i => volumeTransform q l[i] s) (fun i => volumeTransform q (L i) s)
    (fun i => congrArg (fun k => volumeTransform q k s) (hi i))]
  have hsum : (∑ j : Fin l.length, (ENNReal.ofReal (fDown q γ l[j]) * (s * t ^ l[j])) *
      ∏ i : Fin l.length, if i = j then 1 else volumeTransform q l[i] s) =
      ∑ j : Fin e.holes.length, (ENNReal.ofReal (fDown q γ (L j)) * (s * t ^ L j)) *
        ∏ i : Fin e.holes.length, if i = j then 1 else volumeTransform q (L i) s := by
    apply Fintype.sum_equiv I
    intro j
    simp only [hi j]
    congr 1
    apply Fintype.prod_equiv I
    intro i
    simp only [hi i, I.apply_eq_iff_eq]
  rw [hsum]

/-- The conditional marked-volume prediction integrates correctly on every
event in the peeling filtration. -/
theorem setLIntegral_markedVolumePred {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (ℓ n : ℕ) (s : ℝ≥0∞) {S : Set BMap}
    (hS : MeasurableSet[A.filtration n] S) :
    (∫⁻ u in S, markedVolumePred hq A n s u ∂boltzmannLaw q ℓ) =
      ∫⁻ u in S, (Nat.card u.Vertex : ℝ≥0∞) * s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ := by
  refine setLIntegral_eq_of_explore_events A n ?_ hS
  intro m hm hp E
  have hE := A.filtration.le _ _ (measurableSet_filtration_explore A m n)
  have hconst : (∫⁻ u in E, markedVolumePred hq A n s u ∂boltzmannLaw q ℓ) =
      ∫⁻ _ in E, markedVolumePred hq A n s m ∂boltzmannLaw q ℓ := by
    refine setLIntegral_congr_fun hE fun u hu => ?_
    exact (markedVolumePred_eq_of_same hq A s hu).symm
  rw [hconst, setLIntegral_const, setLIntegral_markedVolumeTransform_explore hq A ℓ n hp s]
  rw [markedVolumePred_eq_formula hq A n s m]
  dsimp only [E]
  ring

/-- The marked transform is bounded by the conditional mean volume. -/
theorem markedVolumePred_le_areaMart {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℝ≥0∞} (hs : s ≤ 1) (m : BMap) [Finite m.Dart] :
    markedVolumePred hq A n s m ≤ ENNReal.ofReal (A.areaMart q γ n m) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let t := leafTransform (P61.mobileOffspring q γ hq) s
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i :=
    hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  have hG (i : Fin e.holes.length) := volumeTransform_le_one hq (hL i) hs
  have ht : t ≤ 1 := by
    unfold t
    rw [← leafTransform_one hq]
    unfold leafTransform
    apply ENNReal.tsum_le_tsum
    intro x
    rw [one_pow]
    exact mul_le_mul_left (pow_le_one' hs _) _
  have hh : ENNReal.ofReal (A.areaMart q γ n m) =
      (internalVertices e : ℝ≥0∞) + ∑ j, ENNReal.ofReal (fDown q γ (L j)) := by
    unfold EdgePeelingAlgorithm.areaMart
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    change ENNReal.ofReal ((internalVertices e : ℝ) + ∑ i, fDown q γ (L i)) = _
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => (fDown_pos hq (hL i)).le),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => (fDown_pos hq (hL i)).le)]
  rw [markedVolumePred_eq_formula hq A n s m, hh]
  change s ^ internalVertices e * ((internalVertices e : ℝ≥0∞) * ∏ i, volumeTransform q (L i) s) +
    s ^ internalVertices e * (∑ j, (ENNReal.ofReal (fDown q γ (L j)) * (s * t ^ L j)) *
      ∏ i, if i = j then 1 else volumeTransform q (L i) s) ≤ _
  apply add_le_add
  · have hprod : (∏ i, volumeTransform q (L i) s) ≤ 1 := Finset.prod_le_one fun i _ => hG i
    exact (mul_le_mul_left (pow_le_one' hs _) _).trans
      (by simpa only [one_mul, mul_one] using mul_le_mul_right hprod _)
  · calc
      _ ≤ 1 * (∑ j, (ENNReal.ofReal (fDown q γ (L j)) * (s * t ^ L j)) *
        ∏ i, if i = j then 1 else volumeTransform q (L i) s) := mul_le_mul_left (pow_le_one' hs _) _
      _ ≤ _ := by
        rw [one_mul]
        apply Finset.sum_le_sum
        intro j _
        have hp : (∏ i, if i = j then 1 else volumeTransform q (L i) s) ≤ 1 :=
          Finset.prod_le_one fun i _ => by split_ifs; exacts [le_rfl, hG i]
        have hst : s * t ^ L j ≤ 1 := by
          exact (mul_le_mul' hs (pow_le_one' ht _)).trans_eq (one_mul _)
        calc
          _ ≤ (ENNReal.ofReal (fDown q γ (L j)) * 1) * 1 :=
            mul_le_mul' (mul_le_mul_right hst _) hp
          _ = _ := by simp

/-- The area prediction integrates to the volume on events in the filtration. -/
theorem setLIntegral_areaMart_eq_card {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ)
    {S : Set BMap} (hS : MeasurableSet[A.filtration n] S) :
    (∫⁻ u in S, ENNReal.ofReal (A.areaMart q γ n u) ∂boltzmannLaw q ℓ) =
      ∫⁻ u in S, (Nat.card u.Vertex : ℝ≥0∞) ∂boltzmannLaw q ℓ := by
  let μ := boltzmannLaw q ℓ
  let V (u : BMap) : ℝ := Nat.card u.Vertex
  let : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
  have ha := (integrable_areaMart hq hℓ A n).integrableOn (s := S)
  have hv := (integrable_card_vertex hq hℓ).integrableOn (s := S)
  have hna : 0 ≤ᵐ[μ.restrict S] A.areaMart q γ n := Filter.Eventually.of_forall (areaMart_nonneg A hq n)
  have hnv : 0 ≤ᵐ[μ.restrict S] V := Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  have he : ∫ u in S, A.areaMart q γ n u ∂μ = ∫ u in S, V u ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae (ae_areaMart_eq_condExp hq hℓ A n))).trans
      (setIntegral_condExp (A.filtration.le _) (integrable_card_vertex hq hℓ) hS)
  rw [integral_eq_lintegral_of_nonneg_ae hna ha.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnv hv.aestronglyMeasurable] at he
  have h₁ := ((hasFiniteIntegral_iff_ofReal hna).mp ha.2).ne
  have h₂ := ((hasFiniteIntegral_iff_ofReal hnv).mp hv.2).ne
  have hh := (ENNReal.toReal_eq_toReal_iff' h₁ h₂).mp he
  simpa only [V, ENNReal.ofReal_natCast] using hh

/-- The area-minus-marked-volume prediction has consistent integrals
at any two times on an event known at the earlier time. -/
theorem setLIntegral_marked_deficit_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) {i j : ℕ} (hij : i ≤ j)
    {s : ℝ≥0∞} (hs : s ≤ 1) {S : Set BMap} (hS : MeasurableSet[A.filtration i] S) :
    (∫⁻ u in S, ENNReal.ofReal (A.areaMart q γ i u) - markedVolumePred hq A i s u ∂boltzmannLaw q ℓ) =
      ∫⁻ u in S, ENNReal.ofReal (A.areaMart q γ j u) - markedVolumePred hq A j s u ∂boltzmannLaw q ℓ := by
  let μ := boltzmannLaw q ℓ
  have hle (n : ℕ) :
      markedVolumePred hq A n s ≤ᵐ[μ.restrict S] fun m => ENNReal.ofReal (A.areaMart q γ n m) := by
    apply ae_restrict_of_ae
    filter_upwards [ae_finiteDart_boltzmannLaw q ℓ] with m hm
    let : Finite m.Dart := hm
    exact markedVolumePred_le_areaMart hq A n hs m
  have hm (n : ℕ) : Measurable (markedVolumePred hq A n s) :=
    (measurable_of_explore_same A n _ fun _ _ => markedVolumePred_eq_of_same hq A s).mono
      (A.filtration.le n) le_rfl
  have hfin (n : ℕ) : (∫⁻ m in S, markedVolumePred hq A n s m ∂μ) ≠ ∞ := by
    have hna : 0 ≤ᵐ[μ.restrict S] A.areaMart q γ n :=
      Filter.Eventually.of_forall (areaMart_nonneg A hq n)
    exact ne_top_of_le_ne_top
      ((hasFiniteIntegral_iff_ofReal hna).mp (integrable_areaMart hq hℓ A n).integrableOn.2).ne
      (lintegral_mono_ae (hle n))
  rw [lintegral_sub (hm i) (hfin i) (hle i), lintegral_sub (hm j) (hfin j) (hle j),
    setLIntegral_areaMart_eq_card hq hℓ A i hS,
    setLIntegral_areaMart_eq_card hq hℓ A j (A.filtration.mono hij _ hS),
    setLIntegral_markedVolumePred hq A ℓ i s hS,
    setLIntegral_markedVolumePred hq A ℓ j s (A.filtration.mono hij _ hS)]

end GrowthFragmentationMartingales.P64
