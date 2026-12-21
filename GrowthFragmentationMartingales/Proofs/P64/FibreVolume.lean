/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Transforms
public import GrowthFragmentationMartingales.Proofs.P64.History
public import GrowthFragmentationMartingales.Proofs.P64.Limit
public import GrowthFragmentationMartingales.Proofs.P63.PointedLaw

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P64

/-- An observable of the total volume is averaged on an exploration event by
summing the internal volume and the independent filling volumes. -/
theorem setLIntegral_volume_fillingEquiv {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (ℓ n : ℕ)
    (hp : m.perimeter = 2 * ℓ) (g : ℕ → ℝ≥0∞) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    (∫⁻ u in S, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ) =
      boltzmannLaw q ℓ S * ∑' y : FillingTuple (m := m) A n,
        g (internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex) *
          ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i)) := by
  intro e L S
  let E := fillingEquiv A n ℓ hp
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i :=
    hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  have hP₀ : (∏ i, partWfull q (L i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (partWfull_pos hq (hL i)).ne'
  have hP : (∏ i, partWfull q (L i)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ => partWfull_ne_top hq (hL i)
  have hS : MeasurableSet S := A.filtration.le _ _ (measurableSet_filtration_explore A m n)
  rw [lintegral_volume_observable q g hS, boltzmannLaw_explore A n ℓ q hp]
  change ((∑' x : FiniteFibre (m := m) A n ℓ, _) / _) = _
  let F (y : FillingTuple (m := m) A n) :=
    g (internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex) *
      ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i))
  have hterm (x : FiniteFibre (m := m) A n ℓ) :
      g (Nat.card (Quotient.out x.val.val).Vertex) * (Quotient.out x.val.val).weight q =
        (tildeWeight q e * ∏ i, partWfull q (L i)) * F (E x) := by
    rw [fillingEquiv_vertex_count A n ℓ hp x, fillingEquiv_weight A n ℓ q hp x]
    dsimp only [F, E]
    rw [ENNReal.prod_div_distrib_of_ne_top (fun i _ => partWfull_ne_top hq (hL i)), div_eq_mul_inv]
    calc
      _ = _ * ((∏ i, partWfull q (L i)) * (∏ i, partWfull q (L i))⁻¹) := by
        rw [ENNReal.mul_inv_cancel hP₀ hP, mul_one]
      _ = _ := by ac_rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, E.tsum_eq F]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Integrating a volume observable over the whole finite law reduces to
the series of fixed-size partition functions. -/
theorem lintegral_volume_partition (q : ℕ → ℝ≥0) (ℓ : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ u, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ =
      (∑' n, g n * partW q ℓ n) / partWfull q ℓ := by
  rw [← Measure.restrict_univ (μ := boltzmannLaw q ℓ),
    lintegral_volume_observable q g MeasurableSet.univ]
  let w (x : allMapClasses ℓ) := g (Nat.card (Quotient.out x.val).Vertex) *
    (Quotient.out x.val).weight q
  change (∑' x : (univ : Set (allMapClasses ℓ)), w x.val) / _ = _
  have hw : (∑' x : (univ : Set (allMapClasses ℓ)), w x.val) = ∑' x, w x :=
    (Equiv.Set.univ (allMapClasses ℓ)).tsum_eq w
  rw [hw, ← (mapClassesSigmaEquiv ℓ).tsum_eq w, ENNReal.tsum_sigma']
  congr 1
  apply tsum_congr
  intro k
  rw [partW, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [w, mapClassesSigmaEquiv_val, (P61.mapClass_out_constraints x).2.2]

/-- The volume transform with a vertex mark separates into the pointed
partition ratio and the forest leaf transform. -/
theorem lintegral_markedVolumeTransform {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℝ≥0∞) :
    ∫⁻ u, (Nat.card u.Vertex : ℝ≥0∞) * s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ =
      ENNReal.ofReal (fDown q γ ℓ) * (s * leafTransform (P61.mobileOffspring q γ hq) s ^ ℓ) := by
  rw [lintegral_volume_partition q ℓ (fun k : ℕ => (k : ℝ≥0∞) * s ^ k),
    tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0∞) * s ^ (j + 1) * partW q ℓ (j + 1) =
      s * ((j + 1 : ℝ≥0∞) * s ^ j * partW q ℓ (j + 1)) := by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ac_rfl
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [mul_div_assoc, markedVolumeTransform_eq hq hℓ]
  ac_rfl

/-- The probability generating function of the volume of a finite Boltzmann disk. -/
noncomputable def volumeTransform (q : ℕ → ℝ≥0) (ℓ : ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u, s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ

private theorem lintegral_volume_all_classes (q : ℕ → ℝ≥0) (ℓ : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ u, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ =
      ∑' x : allMapClasses ℓ, g (Nat.card (Quotient.out x.val).Vertex) *
        ((Quotient.out x.val).weight q / partWfull q ℓ) := by
  rw [← Measure.restrict_univ (μ := boltzmannLaw q ℓ),
    lintegral_volume_observable q g MeasurableSet.univ]
  let w (x : allMapClasses ℓ) := g (Nat.card (Quotient.out x.val).Vertex) *
    (Quotient.out x.val).weight q
  change (∑' x : (univ : Set (allMapClasses ℓ)), w x.val) / _ = _
  have hw : (∑' x : (univ : Set (allMapClasses ℓ)), w x.val) = ∑' x, w x :=
    (Equiv.Set.univ (allMapClasses ℓ)).tsum_eq w
  rw [hw, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  simp only [w, div_eq_mul_inv, mul_assoc]

private theorem tsum_fin_product_marked_factor {k : ℕ} {α : Fin k → Type*}
    (w D : ∀ i, α i → ℝ≥0∞) (j : Fin k) :
    (∑' y : (i : Fin k) → α i, D j (y j) * ∏ i, w i (y i)) =
      (∑' x, D j x * w j x) * ∏ i, if i = j then 1 else ∑' x, w i x := by
  classical
  calc
    _ = ∑' y : (i : Fin k) → α i, ∏ i, (if i = j then D i (y i) else 1) * w i (y i) := by
      apply tsum_congr
      intro y
      rw [mul_prod_eq_prod_mul_at j]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs with h
      · subst i
        rfl
      · rfl
    _ = ∏ i, ∑' x, (if i = j then D i x else 1) * w i x :=
      tsum_fin_product (fun i x => (if i = j then D i x else 1) * w i x)
    _ = _ := by
      rw [mul_prod_eq_prod_mul_at j]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp
      · simp [h]

/-- On an explored-state event, the vertex mark is either internal or is
carried by one of the independent fillings. The latter coordinate uses
the pointed leaf transform. -/
theorem setLIntegral_markedVolumeTransform_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ) (s : ℝ≥0∞) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    let T := leafTransform (P61.mobileOffspring q γ hq) s
    (∫⁻ u in S, (Nat.card u.Vertex : ℝ≥0∞) * s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ) =
      boltzmannLaw q ℓ S * s ^ internalVertices e *
        ((internalVertices e : ℝ≥0∞) * ∏ i, volumeTransform q (L i) s) +
      boltzmannLaw q ℓ S * s ^ internalVertices e *
        ∑ j, (ENNReal.ofReal (fDown q γ (L j)) * (s * T ^ L j)) *
          ∏ i, if i = j then 1 else volumeTransform q (L i) s := by
  intro e L S T
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i :=
    hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  rw [setLIntegral_volume_fillingEquiv hq A ℓ n hp (fun v => (v : ℝ≥0∞) * s ^ v)]
  let v (i : Fin e.holes.length) (x : allMapClasses (L i)) := Nat.card (Quotient.out x.val).Vertex
  let w (i : Fin e.holes.length) (x : allMapClasses (L i)) :=
    s ^ v i x * ((Quotient.out x.val).weight q / partWfull q (L i))
  have hw (i : Fin e.holes.length) : (∑' x, w i x) = volumeTransform q (L i) s :=
    (lintegral_volume_all_classes q (L i) (fun k => s ^ k)).symm
  have hD (i : Fin e.holes.length) : (∑' x, (v i x : ℝ≥0∞) * w i x) =
      ENNReal.ofReal (fDown q γ (L i)) * (s * T ^ L i) := by
    rw [← lintegral_markedVolumeTransform hq (hL i) s]
    rw [lintegral_volume_all_classes q (L i) (fun k => (k : ℝ≥0∞) * s ^ k)]
    exact tsum_congr fun x => (mul_assoc _ _ _).symm
  have hterm (y : FillingTuple (m := m) A n) :
      ((internalVertices e + ∑ i, v i (y i) : ℕ) : ℝ≥0∞) *
          s ^ (internalVertices e + ∑ i, v i (y i)) *
          (∏ i, (Quotient.out (y i).val).weight q / partWfull q (L i)) =
        s ^ internalVertices e * (((internalVertices e : ℝ≥0∞) + ∑ i, (v i (y i) : ℝ≥0∞)) *
          ∏ i, w i (y i)) := by
    simp only [w, Nat.cast_add, Nat.cast_sum, pow_add, Finset.prod_pow_eq_pow_sum,
      Finset.prod_mul_distrib]
    let b := s ^ internalVertices e
    let a := s ^ ∑ i, v i (y i)
    let wProd := ∏ i, (Quotient.out (y i).val).weight q / partWfull q (L i)
    let count := (internalVertices e : ℝ≥0∞) + ∑ i, (v i (y i) : ℝ≥0∞)
    change count * (b * a) * wProd = b * (count * (a * wProd))
    ac_rfl
  change boltzmannLaw q ℓ S * (∑' y : FillingTuple (m := m) A n,
    ((internalVertices e + ∑ i, v i (y i) : ℕ) : ℝ≥0∞) *
        s ^ (internalVertices e + ∑ i, v i (y i)) *
        (∏ i, (Quotient.out (y i).val).weight q / partWfull q (L i))) = _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  simp only [add_mul, Finset.sum_mul, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have hsum : (∑' y : FillingTuple (m := m) A n, ∑ j, (v j (y j) : ℝ≥0∞) *
      ∏ i, w i (y i)) =
      ∑ j, (∑' x, (v j x : ℝ≥0∞) * w j x) * ∏ i, if i = j then 1 else ∑' x, w i x := by
    simp only [← tsum_fintype (L := SummationFilter.unconditional _)]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun j => tsum_fin_product_marked_factor w (fun i x => v i x) j
  rw [hsum, tsum_fin_product w]
  simp_rw [hw, hD]
  ring

/-- The generating function of a finite Boltzmann volume is at most one
for a parameter at most one. -/
theorem volumeTransform_le_one {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {s : ℝ≥0∞} (hs : s ≤ 1) :
    volumeTransform q ℓ s ≤ 1 := by
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) := isProbabilityMeasure_boltzmannLaw hq hℓ
  unfold volumeTransform
  exact (lintegral_mono (fun _ => pow_le_one' hs _)).trans_eq (by simp)

theorem lintegral_volume_eq_fDown {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∫⁻ u, (Nat.card u.Vertex : ℝ≥0∞) ∂boltzmannLaw q ℓ =
      ENNReal.ofReal (fDown q γ ℓ) := by
  simpa only [one_pow, mul_one, leafTransform_one hq] using
    lintegral_markedVolumeTransform hq hℓ 1

/-- The unpointed volume transform has deficit at most the parameter
deficit times the mean volume. -/
theorem volumeTransform_deficit_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {s : ℝ≥0∞} (hs : s ≤ 1) :
    1 - (volumeTransform q ℓ s).toReal ≤ (1 - s.toReal) * fDown q γ ℓ := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
  let v (m : BMap) := Nat.card m.Vertex
  let a (m : BMap) : ℝ≥0∞ := s ^ v m
  have ha (m : BMap) : a m ≤ 1 := pow_le_one' hs _
  have ham : Measurable a := (measurable_of_countable (fun k : ℕ => s ^ k)).comp measurable_card_vertex
  have hb (m : BMap) : 1 - a m ≤ (1 - s) * (v m : ℝ≥0∞) := by
    have hsreal : s.toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hs
    have hfin : s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    have h₁ : 1 - a m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have h₂ : (1 - s) * (v m : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (by simp)
    apply (ENNReal.toReal_le_toReal h₁ h₂).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ha m) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le hs ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_natCast]
    change 1 - (s ^ v m).toReal ≤ (1 - s.toReal) * (v m : ℝ)
    rw [ENNReal.toReal_pow, ← mul_neg_geom_sum]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hsreal)
    have hsum : (∑ i ∈ Finset.range (v m), s.toReal ^ i) ≤
        ∑ _ ∈ Finset.range (v m), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => pow_le_one₀ ENNReal.toReal_nonneg hsreal
    simpa using hsum
  have hmass : (∫⁻ m, a m ∂μ) + (∫⁻ m, 1 - a m ∂μ) = 1 := by
    rw [← lintegral_add_left ham]
    have hpoint : (fun m => a m + (1 - a m)) = fun _ => (1 : ℝ≥0∞) :=
      funext fun m => add_tsub_cancel_of_le (ha m)
    rw [hpoint, lintegral_const, measure_univ, mul_one]
  have hle : (∫⁻ m, 1 - a m ∂μ) ≤ (1 - s) * ENNReal.ofReal (fDown q γ ℓ) := by
    exact (lintegral_mono hb).trans_eq (by
      have hm : Measurable (fun m : BMap => (v m : ℝ≥0∞)) :=
        (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_card_vertex
      rw [lintegral_const_mul _ hm, lintegral_volume_eq_fDown hq hℓ])
  have hfin : (1 - s) * ENNReal.ofReal (fDown q γ ℓ) ≠ ∞ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ENNReal.ofReal_ne_top
  have ht : (∫⁻ m, a m ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (volumeTransform_le_one hq hℓ hs)
  have he := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add ht (ne_top_of_le_ne_top hfin hle), ENNReal.toReal_one] at he
  have hh := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hs ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (fDown_pos hq hℓ).le] at hh
  unfold volumeTransform
  linarith

end GrowthFragmentationMartingales.P64
