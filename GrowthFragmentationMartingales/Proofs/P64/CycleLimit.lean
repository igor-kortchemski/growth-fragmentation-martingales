/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.CycleKernel
public import GrowthFragmentationMartingales.Proofs.P64.TransformError

@[expose] public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P64

/-- The area deficit divided by the deficit of the mobile leaf transform. -/
noncomputable def normalizedDeficit {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (s : ℝ≥0∞) (m : BMap) : ℝ≥0∞ :=
  (ENNReal.ofReal (A.areaMart q γ n m) - markedVolumePred hq A n s m) /
    (1 - leafTransform (P61.mobileOffspring q γ hq) s)

theorem measurable_normalizedDeficit {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (s : ℝ≥0∞) :
    Measurable[A.filtration n] (normalizedDeficit hq A n s) := by
  apply measurable_of_explore_same A n
  intro m u h
  unfold normalizedDeficit
  rw [areaMart_eq_of_same A q γ h, markedVolumePred_eq_of_same hq A s h]

/-- The normalized predictions have the same integral on any event known
at the earlier time. -/
theorem setLIntegral_normalizedDeficit_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    {i j : ℕ} (hij : i ≤ j) {s : ℝ≥0∞} (hs : s < 1) {S : Set BMap}
    (hS : MeasurableSet[A.filtration i] S) :
    (∫⁻ m in S, normalizedDeficit hq A i s m ∂boltzmannLaw q ℓ) =
      ∫⁻ m in S, normalizedDeficit hq A j s m ∂boltzmannLaw q ℓ := by
  have ht := leafTransform_lt_one hq hs
  have hfin : (1 - leafTransform (P61.mobileOffspring q γ hq) s)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne'
  simp only [normalizedDeficit, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ hfin, lintegral_mul_const' _ _ hfin,
    setLIntegral_marked_deficit_eq hq hℓ A hij hs.le hS]

private theorem halfPerimeter_pos_explore (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap)
    [Finite m.Dart] (i : Fin (A.explore m n).holes.length) :
    0 < (A.explore m n).holes[i].length / 2 :=
  hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt)

theorem areaMart_eq_fin_sum (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ) (n : ℕ)
    (m : BMap) : A.areaMart q γ n m = (internalVertices (A.explore m n) : ℝ) +
      ∑ i : Fin (A.explore m n).holes.length, fDown q γ ((A.explore m n).holes[i].length / 2) := by
  rw [EdgePeelingAlgorithm.areaMart, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem half_cycleMart_eq_fin_sum (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ) (n : ℕ)
    (m : BMap) : A.cycleMart q γ n m / 2 =
      ∑ i : Fin (A.explore m n).holes.length,
        fDown q γ ((A.explore m n).holes[i].length / 2) *
          (((A.explore m n).holes[i].length / 2 : ℕ) : ℝ) := by
  rw [EdgePeelingAlgorithm.cycleMart, ← List.ofFn_getElem_eq_map, List.sum_ofFn, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change fUp q γ ((A.explore m n).holes[i].length / 2) / 2 = _
  unfold fUp fDown
  rw [P61.hUp_eq_two_mul_hDown]
  ring

private theorem markedVolumePred_toReal {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℝ≥0∞} (hs : s < 1)
    (m : BMap) [Finite m.Dart] :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let t := (leafTransform (P61.mobileOffspring q γ hq) s).toReal
    let g (i : Fin e.holes.length) := (volumeTransform q (L i) s).toReal
    (markedVolumePred hq A n s m).toReal =
      s.toReal ^ internalVertices e * ((internalVertices e : ℝ) * ∏ i, g i) +
      s.toReal ^ internalVertices e * ∑ j, (fDown q γ (L j) * (s.toReal * t ^ L j)) *
        ∏ i ∈ Finset.univ.erase j, g i := by
  intro e L t g
  let T := leafTransform (P61.mobileOffspring q γ hq) s
  let G (i : Fin e.holes.length) := volumeTransform q (L i) s
  let w (j : Fin e.holes.length) :=
    (ENNReal.ofReal (fDown q γ (L j)) * (s * T ^ L j)) * ∏ i, if i = j then 1 else G i
  have hG (i : Fin e.holes.length) : G i ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (volumeTransform_le_one hq (halfPerimeter_pos_explore A n m i) hs.le)
  have hsf := (hs.trans ENNReal.one_lt_top).ne
  have htf := ((leafTransform_lt_one hq hs).trans ENNReal.one_lt_top).ne
  have hpow : s ^ internalVertices e ≠ ∞ := ENNReal.pow_ne_top hsf
  have hw (j : Fin e.holes.length) : w j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hsf (ENNReal.pow_ne_top htf)))
      (ENNReal.prod_ne_top fun i _ => by split_ifs; exacts [ENNReal.one_ne_top, hG i])
  rw [markedVolumePred_eq_formula hq A n s m]
  change (s ^ internalVertices e * ((internalVertices e : ℝ≥0∞) * ∏ i, G i) +
    s ^ internalVertices e * ∑ j, w j).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hpow (ENNReal.mul_ne_top
      (by simp) (ENNReal.prod_ne_top fun i _ => hG i)))
    (ENNReal.mul_ne_top hpow (ENNReal.sum_ne_top.mpr fun j _ => hw j))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_prod]
  rw [ENNReal.toReal_sum (fun j _ => hw j)]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have hj : 0 ≤ fDown q γ (L j) := (P63.fDown_pos hq (halfPerimeter_pos_explore A n m j)).le
  simp only [w, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal hj,
    apply_ite ENNReal.toReal, ENNReal.toReal_one]
  rw [← Finset.filter_ne' Finset.univ j, Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = j <;> simp [h, g, G]

theorem normalizedDeficit_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℝ≥0∞} (hs : s < 1) (m : BMap) :
    normalizedDeficit hq A n s m ≠ ∞ := by
  rw [normalizedDeficit, div_eq_mul_inv]
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (leafTransform_lt_one hq hs)).ne')

private theorem normalizedDeficit_toReal {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℝ≥0∞} (hs : s < 1) (m : BMap) [Finite m.Dart] :
    (normalizedDeficit hq A n s m).toReal =
      (A.areaMart q γ n m - (markedVolumePred hq A n s m).toReal) /
        (1 - (leafTransform (P61.mobileOffspring q γ hq) s).toReal) := by
  rw [normalizedDeficit, ENNReal.toReal_div, ENNReal.toReal_sub_of_le
    (markedVolumePred_le_areaMart hq A n hs.le m) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (areaMart_nonneg A hq n m), ENNReal.toReal_sub_of_le
      (leafTransform_lt_one hq hs).le ENNReal.one_ne_top, ENNReal.toReal_one]

/-- The coefficient of the error term, written in terms of the revealed
vertex count and the means of the remaining fillings. -/
noncomputable def cycleErrorBound (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ)
    (n : ℕ) (m : BMap) : ℝ :=
  let e := A.explore m n
  let b := (internalVertices e : ℝ)
  let d (i : Fin e.holes.length) := fDown q γ (e.holes[i].length / 2)
  b * A.areaMart q γ n m + ∑ j, d j * (b + 1 + ∑ i ∈ Finset.univ.erase j, d i)

/-- The normalized deficit is bounded by the limiting cycle value plus
the error estimate from the marked transform. -/
theorem normalizedDeficit_toReal_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℝ≥0∞} (hs : s < 1) (m : BMap) [Finite m.Dart] :
    (normalizedDeficit hq A n s m).toReal ≤ A.cycleMart q γ n m / 2 +
      ((1 - s.toReal) / (1 - (leafTransform (P61.mobileOffspring q γ hq) s).toReal)) *
        cycleErrorBound A q γ n m := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let d (i : Fin e.holes.length) := fDown q γ (L i)
  let t := (leafTransform (P61.mobileOffspring q γ hq) s).toReal
  let g (i : Fin e.holes.length) := (volumeTransform q (L i) s).toReal
  have hsr : s.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs.le
  have htr : t < 1 := by
    have ht := leafTransform_lt_one hq hs
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_lt_toReal ((ht.trans ENNReal.one_lt_top).ne) ENNReal.one_ne_top |>.mpr ht
  have hG (i : Fin e.holes.length) : g i ≤ 1 := by
    have hh : volumeTransform q (L i) s ≤ 1 :=
      volumeTransform_le_one hq (halfPerimeter_pos_explore A n m i) hs.le
    simpa only [g, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hh
  have hd (i : Fin e.holes.length) : 0 ≤ d i := (P63.fDown_pos hq (halfPerimeter_pos_explore A n m i)).le
  have herr := (marked_transform_error (internalVertices e) s.toReal t L d g
    ENNReal.toReal_nonneg hsr ENNReal.toReal_nonneg htr.le hd
    (fun _ => ENNReal.toReal_nonneg) hG
    (fun i => volumeTransform_deficit_le hq (halfPerimeter_pos_explore A n m i) hs.le)).2
  have hpow (k : ℕ) : 1 - t ^ k ≤ (k : ℝ) * (1 - t) := by
    rw [← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr htr.le)
    exact (Finset.sum_le_sum (g := fun _ => (1 : ℝ))
      fun _ _ => pow_le_one₀ ENNReal.toReal_nonneg htr.le).trans_eq (by simp)
  have hgeom : (∑ i, d i * (1 - t ^ L i)) ≤ (∑ i, d i * (L i : ℝ)) * (1 - t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow _) (hd i)
  rw [normalizedDeficit_toReal hq A n hs m, markedVolumePred_toReal hq A n hs m,
    half_cycleMart_eq_fin_sum, cycleErrorBound, areaMart_eq_fin_sum]
  apply (div_le_iff₀ (sub_pos.mpr htr)).mpr
  change _ ≤ ((∑ i, d i * (L i : ℝ)) + (1 - s.toReal) / (1 - t) * _) * (1 - t)
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr htr.ne')]
  change _ ≤ _ at herr
  linarith

/-- On each finite map the normalized deficits tend to half the cycle sum. -/
theorem tendsto_normalizedDeficit {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {s : ℕ → ℝ≥0∞}
    (hs : ∀ k, s k < 1) (hs₁ : Tendsto s atTop (𝓝 1)) (m : BMap) [Finite m.Dart] :
    Tendsto (fun k => normalizedDeficit hq A n (s k) m) atTop
      (𝓝 (ENNReal.ofReal (A.cycleMart q γ n m / 2))) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let d (i : Fin e.holes.length) := fDown q γ (L i)
  let t (k : ℕ) := (leafTransform (P61.mobileOffspring q γ hq) (s k)).toReal
  let g (k : ℕ) (i : Fin e.holes.length) := (volumeTransform q (L i) (s k)).toReal
  have ht (k : ℕ) : t k < 1 := by
    have h := leafTransform_lt_one hq (hs k)
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (h.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr h
  have ht₁ : Tendsto t atTop (𝓝 1) := by
    simpa only [t, Function.comp_def, ENNReal.toReal_one] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (tendsto_leafTransform_one hq (fun k => (hs k).le) hs₁)
  have hc := tendsto_marked_transform_deficit (internalVertices e) (fun k => (s k).toReal)
    t L d g (fun _ => ENNReal.toReal_nonneg)
    (fun k => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hs k).le)
    (fun _ => ENNReal.toReal_nonneg) ht ht₁ (leafTransform_ratio_tendsto_zero hq hs hs₁)
    (fun i => (P63.fDown_pos hq (halfPerimeter_pos_explore A n m i)).le)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun k i => by
      have hh : volumeTransform q (L i) (s k) ≤ 1 :=
        volumeTransform_le_one hq (halfPerimeter_pos_explore A n m i) (hs k).le
      simpa only [g, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hh)
    (fun k i => volumeTransform_deficit_le hq (halfPerimeter_pos_explore A n m i) (hs k).le)
  rw [half_cycleMart_eq_fin_sum]
  apply (ENNReal.tendsto_ofReal hc).congr
  intro k
  rw [← ENNReal.ofReal_toReal (normalizedDeficit_ne_top hq A n (hs k) m),
    normalizedDeficit_toReal hq A n (hs k) m, areaMart_eq_fin_sum,
    markedVolumePred_toReal hq A n (hs k) m]

end GrowthFragmentationMartingales.P64
