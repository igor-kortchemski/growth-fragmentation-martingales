/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.SiblingWeights
public import GrowthFragmentationMartingales.Proofs.T68P.LayerProjection

/-!
Identify the pointed law on a finite exploration fibre using the additive
vertex count and the ordinary filling equivalence. The split between
ordinary and singly pointed filling laws is available for any measurable
test of the actual map.
-/

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open P63

private theorem lintegral_boltzmannLaw_classes (q : ℕ → NNReal) (ℓ : ℕ)
    {S : Set BMap} (hS : MeasurableSet S) {F : BMap → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ m in S, F m ∂boltzmannLaw q ℓ =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        F (Quotient.out x.val.val) * (Quotient.out x.val.val).weight q) / partWfull q ℓ := by
  rw [boltzmannLaw, Measure.restrict_sum _ hS, lintegral_sum_measure, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  let w (x : allMapClasses ℓ) :=
    F (Quotient.out x.val) * (Quotient.out x.val).weight q * (partWfull q ℓ)⁻¹
  let T : Set (allMapClasses ℓ) := {x | Quotient.out x.val ∈ S}
  change _ = ∑' x : T, w x.val
  rw [tsum_subtype T w]
  apply tsum_congr
  intro x
  rw [setLIntegral_smul_measure, restrict_dirac' hS]
  by_cases hx : Quotient.out x.val ∈ S
  · rw [ite_eq_left hx, lintegral_dirac' _ hF, indicator_of_mem (show x ∈ T from hx),
      smul_eq_mul, div_eq_mul_inv]
    dsimp only [w]
    ac_rfl
  · rw [ite_eq_right hx, lintegral_zero_measure, smul_zero, indicator_of_notMem (show x ∉ T from hx)]

/-- The actual pointed map integral on an explored-state cylinder agrees
with the ordinary history mass times the internal-vertex term and the
sum of all singly pointed filling tests. -/
theorem setLIntegral_pointed_map_fillingMixture
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ n : ℕ}
    (hp : m.perimeter = 2 * ℓ) {F : BMap → ℝ≥0∞} (hF : Measurable F)
    (G : FillingTuple (m := m) A n → ℝ≥0∞)
    (hG : ∀ x : FiniteFibre (m := m) A n ℓ,
      F (Quotient.out x.val.val) = G (fillingEquiv A n ℓ hp x)) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    let w (i : Fin e.holes.length) (a : allMapClasses (L i)) :=
      (Quotient.out a.val).weight q / partWfull q (L i)
    let z (i : Fin e.holes.length) (a : allMapClasses (L i)) :=
      (Nat.card (Quotient.out a.val).Vertex : ℝ≥0∞) *
        (Quotient.out a.val).weight q / partWpt q (L i)
    let D := ENNReal.ofReal (fDown q γ ℓ)
    (∫⁻ u in S, F u ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
      boltzmannLaw q ℓ S * ((internalVertices e : ℝ≥0∞) / D * (∑' y, G y * ∏ i, w i (y i)) +
        ∑ j, ENNReal.ofReal (fDown q γ (L j)) / D *
          ∑' y, G y * ∏ i, if i = j then z i (y i) else w i (y i)) := by
  intro e L S w z D
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hS : MeasurableSet S := A.filtration.le _ _ (P64.measurableSet_filtration_explore A m n)
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i :=
    hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  have hP₀ : (∏ i, partWfull q (L i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (partWfull_pos hq (hL i)).ne'
  have hP : (∏ i, partWfull q (L i)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ => partWfull_ne_top hq (hL i)
  let W (u : BMap) : ℝ≥0∞ := (Nat.card u.Vertex : ℝ≥0∞) / D
  have hW' : W = volumeDensity q γ ℓ := by
    funext u
    change (Nat.card u.Vertex : ℝ≥0∞) / D = D⁻¹ * (Nat.card u.Vertex : ℝ≥0∞)
    rw [div_eq_mul_inv, mul_comm]
  have hW : Measurable W := hW' ▸ measurable_volumeDensity q γ ℓ
  have htilt : (pointedBoltzmannLaw q ℓ).map PMap.map = (boltzmannLaw q ℓ).withDensity W := by
    rw [hW', map_pointed_eq_withDensity_volume hq hℓ]
  rw [htilt, setLIntegral_withDensity_eq_setLIntegral_mul _ hW hF hS]
  rw [lintegral_boltzmannLaw_classes q ℓ hS (hW.mul hF), boltzmannLaw_explore A n ℓ q hp,
    ← sibling_test_volume_bias hq A hp G]
  change ((∑' x : FiniteFibre (m := m) A n ℓ,
    W (Quotient.out x.val.val) * F (Quotient.out x.val.val) *
      (Quotient.out x.val.val).weight q) / partWfull q ℓ) = _
  let E := fillingEquiv A n ℓ hp
  have hterm (x : FiniteFibre (m := m) A n ℓ) :
      W (Quotient.out x.val.val) * F (Quotient.out x.val.val) *
        (Quotient.out x.val.val).weight q =
      (tildeWeight q e * ∏ i, partWfull q (L i)) *
        (G (E x) * W (Quotient.out x.val.val) * ∏ i, w i (E x i)) := by
    rw [hG x, fillingEquiv_weight A n ℓ q hp x]
    change W (Quotient.out x.val.val) * G (E x) *
      (tildeWeight q e * ∏ i, (Quotient.out (E x i).val).weight q) = _
    dsimp only [w]
    rw [ENNReal.prod_div_distrib_of_ne_top (fun i _ => partWfull_ne_top hq (hL i)), div_eq_mul_inv]
    calc
      _ = _ * ((∏ i, partWfull q (L i)) * (∏ i, partWfull q (L i))⁻¹) := by
        rw [ENNReal.mul_inv_cancel hP₀ hP, mul_one]
      _ = _ := by
        let P := ∏ i, partWfull q (L i)
        let Q := ∏ i, (Quotient.out (E x i).val).weight q
        change W _ * G (E x) * (tildeWeight q e * Q) * (P * P⁻¹) =
          (tildeWeight q e * P) * (G (E x) * W _ * (Q * P⁻¹))
        ac_rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  simp only [W, div_eq_mul_inv]
  ac_rfl

private noncomputable def classWeightMeasure {A : Type*} [MeasurableSpace A]
    (w : A → ℝ≥0∞) : Measure A :=
  Measure.sum fun x => w x • Measure.dirac x

private theorem classWeightMeasure_singleton {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (w : A → ℝ≥0∞) (x : A) :
    classWeightMeasure w {x} = w x := by
  rw [classWeightMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hy]

private theorem isProbabilityMeasure_classWeightMeasure {A : Type*} [MeasurableSpace A]
    (w : A → ℝ≥0∞) (hw : ∑' x, w x = 1) :
    IsProbabilityMeasure (classWeightMeasure w) := by
  constructor
  simpa [classWeightMeasure, Measure.sum_apply _ MeasurableSet.univ] using hw

private theorem map_select_two_pi
    {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun y => (y i, y j)) = (μ i).prod (μ j) := by
  apply Measure.ext_prod
  intro S T hS hT
  let R (k : ι) := Function.update (Function.update (fun k => (univ : Set (A k))) i S) j T k
  have hRi : R i = S := by simp [R, Function.update_of_ne hij]
  have hRj : R j = T := by simp [R]
  have he : (fun y : ∀ i, A i => (y i, y j)) ⁻¹' (S ×ˢ T) = ((↑({i, j} : Finset ι)) : Set ι).pi R := by
    ext y
    simp [hRi, hRj]
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hS.prod hT),
    he, Measure.pi_pi_finset, Finset.prod_insert (by simpa using hij), Finset.prod_singleton,
    hRi, hRj, Measure.prod_prod]

private theorem tsum_classWeights_select_two
    {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Countable (A i)]
    (w : ∀ i, A i → ℝ≥0∞) (hw : ∀ i, ∑' x, w i x = 1)
    {i j : ι} (hij : i ≠ j) (F : A i × A j → ℝ≥0∞) :
    (∑' y : ∀ i, A i, F (y i, y j) * ∏ k, w k (y k)) =
      ∑' x : A i × A j, F x * (w i x.1 * w j x.2) := by
  let (i : ι) : MeasurableSpace (A i) := ⊤
  let (i : ι) : DiscreteMeasurableSpace (A i) := ⟨fun _ => trivial⟩
  let Q (i : ι) : Measure (A i) := classWeightMeasure (w i)
  let (i : ι) : IsProbabilityMeasure (Q i) := isProbabilityMeasure_classWeightMeasure _ (hw i)
  have he (y : ∀ i, A i) : Measure.pi Q {y} = ∏ k, w k (y k) := by
    simp only [Measure.pi_singleton, Q, classWeightMeasure_singleton]
  have hF : Measurable F := measurable_of_countable F
  simp_rw [← he]
  rw [← lintegral_countable', ← lintegral_map hF ((measurable_pi_apply i).prodMk (measurable_pi_apply j)),
    map_select_two_pi Q hij, lintegral_countable']
  apply tsum_congr
  intro x
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [Q, classWeightMeasure_singleton]

private theorem map_classWeightMeasure
    {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) (w : A → ℝ≥0∞) {S : Set B} (hS : MeasurableSet S) :
    (classWeightMeasure w).map f S = ∑' x : {x : A // f x ∈ S}, w x := by
  rw [Measure.map_apply hf hS, classWeightMeasure, Measure.sum_apply _ (hf hS)]
  change _ = ∑' x : f ⁻¹' S, w x
  rw [tsum_subtype]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' _ (hf hS)]
  by_cases hx : f x ∈ S <;> simp [hx]

private noncomputable def ordinaryClassWeight (q : ℕ → NNReal) (ℓ : ℕ)
    (x : allMapClasses ℓ) : ℝ≥0∞ :=
  (Quotient.out x.val).weight q / partWfull q ℓ

private noncomputable def pointedClassWeight (q : ℕ → NNReal) (ℓ : ℕ)
    (x : allMapClasses ℓ) : ℝ≥0∞ :=
  (Nat.card (Quotient.out x.val).Vertex : ℝ≥0∞) * (Quotient.out x.val).weight q / partWpt q ℓ

private theorem tsum_ordinaryClassWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : ∑' x, ordinaryClassWeight q ℓ x = 1 := by
  simp only [ordinaryClassWeight, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← partWfull_eq_tsum q hℓ,
    ENNReal.mul_inv_cancel (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)]

private theorem tsum_pointedClassWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : ∑' x, pointedClassWeight q ℓ x = 1 := by
  simp only [pointedClassWeight, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← partWpt_eq_tsum q hℓ,
    ENNReal.mul_inv_cancel (partWpt_pos hq hℓ).ne' (partWpt_ne_top hq hℓ)]

/-- Ordinary and singly pointed filling distributions at a selected slot,
with the vertex forgotten after sampling the pointed filling. -/
@[expose] noncomputable def fillingMapLaw (q : ℕ → NNReal) (ℓ : ℕ) (pointed : Bool) : Measure BMap :=
  if pointed then (pointedBoltzmannLaw q ℓ).map PMap.map else boltzmannLaw q ℓ

private theorem map_classWeight_fillingMapLaw
    (q : ℕ → NNReal) (ℓ : ℕ) (b : Bool) :
    let _ : MeasurableSpace (allMapClasses ℓ) := ⊤
    (classWeightMeasure (if b then pointedClassWeight q ℓ else ordinaryClassWeight q ℓ)).map
      (fun x => Quotient.out x.val) = fillingMapLaw q ℓ b := by
  intro m
  have : DiscreteMeasurableSpace (allMapClasses ℓ) := ⟨fun _ => trivial⟩
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  ext S hS
  rw [map_classWeightMeasure (measurable_of_countable _) _ hS]
  cases b
  · rw [show fillingMapLaw q ℓ false = boltzmannLaw q ℓ from rfl, boltzmannLaw_apply _ _ hS]
    simp only [Bool.false_eq_true, ite_false, ordinaryClassWeight, div_eq_mul_inv, ENNReal.tsum_mul_right]
  · have hm : Measurable PMap.map := fun _ _ => trivial
    rw [show fillingMapLaw q ℓ true = (pointedBoltzmannLaw q ℓ).map PMap.map from rfl,
      Measure.map_apply hm hS]
    change _ = pointedBoltzmannLaw q ℓ {p | p.map ∈ S}
    rw [pointedBoltzmannLaw_apply_map]
    simp only [ite_true, pointedClassWeight, div_eq_mul_inv, ENNReal.tsum_mul_right]

private theorem tsum_fillingMaps_select_two
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (L : Fin k → ℕ) (hL : ∀ i, 0 < L i) (mark : Fin k → Bool)
    {i j : Fin k} (hij : i ≠ j) {G : BMap × BMap → ℝ≥0∞} (hG : Measurable G) :
    let w (a : Fin k) := if mark a then pointedClassWeight q (L a) else ordinaryClassWeight q (L a)
    (∑' y : ∀ a, allMapClasses (L a),
      G (Quotient.out (y i).val, Quotient.out (y j).val) * ∏ a, w a (y a)) =
      ∫⁻ v, G v ∂((fillingMapLaw q (L i) (mark i)).prod (fillingMapLaw q (L j) (mark j))) := by
  intro w
  let (a : Fin k) : Countable (allMapClasses (L a)) := countable_allMapClasses _
  have hw (a : Fin k) : ∑' x, w a x = 1 := by
    cases hb : mark a
    · simpa only [w, hb, Bool.false_eq_true, ite_false] using tsum_ordinaryClassWeight hq (hL a)
    · simpa only [w, hb, ite_true] using tsum_pointedClassWeight hq (hL a)
  rw [tsum_classWeights_select_two w hw hij (fun y => G (Quotient.out y.1.val, Quotient.out y.2.val))]
  let (a : Fin k) : MeasurableSpace (allMapClasses (L a)) := ⊤
  let (a : Fin k) : DiscreteMeasurableSpace (allMapClasses (L a)) := ⟨fun _ => trivial⟩
  let Q (a : Fin k) : Measure (allMapClasses (L a)) := classWeightMeasure (w a)
  let (a : Fin k) : IsProbabilityMeasure (Q a) := isProbabilityMeasure_classWeightMeasure _ (hw a)
  let f (a : Fin k) (x : allMapClasses (L a)) := Quotient.out x.val
  have hf (a : Fin k) : Measurable (f a) := measurable_of_countable _
  have H (a : Fin k) : (Q a).map (f a) = fillingMapLaw q (L a) (mark a) :=
    map_classWeight_fillingMapLaw q (L a) (mark a)
  rw [← H i, ← H j, Measure.map_prod_map _ _ (hf i) (hf j),
    lintegral_map hG ((hf i).prodMap (hf j)), lintegral_countable']
  apply tsum_congr
  intro y
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [Q, classWeightMeasure_singleton, Prod.map_apply', f]

/-- Three conditional terms for a test depending only on two selected
fillings. A point outside the two slots contributes the ordinary pair
test and a point in either slot weights that coordinate alone. -/
theorem setLIntegral_pointed_map_twoFillingMixture
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ n : ℕ}
    (hp : m.perimeter = 2 * ℓ) (i j : Fin (A.explore m n).holes.length) (hij : i ≠ j)
    {F : BMap → ℝ≥0∞} (hF : Measurable F) {G : BMap × BMap → ℝ≥0∞} (hG : Measurable G)
    (hFg : ∀ x : FiniteFibre (m := m) A n ℓ,
      F (Quotient.out x.val.val) =
        G (Quotient.out ((fillingEquiv A n ℓ hp x) i).val,
          Quotient.out ((fillingEquiv A n ℓ hp x) j).val)) :
    let e := A.explore m n
    let L (k : Fin e.holes.length) := e.holes[k].length / 2
    let S := {u | e.Same (A.explore u n)}
    let D := ENNReal.ofReal (fDown q γ ℓ)
    let w (k : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (L k)) / D
    let T (b b' : Bool) := ∫⁻ v, G v ∂((fillingMapLaw q (L i) b).prod (fillingMapLaw q (L j) b'))
    (∫⁻ u in S, F u ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
      boltzmannLaw q ℓ S * (((internalVertices e : ℝ≥0∞) / D +
        ∑ k ∈ (Finset.univ.erase i).erase j, w k) * T false false +
        w i * T true false + w j * T false true) := by
  intro e L S D w T
  have hL (k : Fin e.holes.length) : 0 < L k :=
    hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem k.isLt)
  let G' (y : FillingTuple (m := m) A n) :=
    G (Quotient.out (y i).val, Quotient.out (y j).val)
  rw [setLIntegral_pointed_map_fillingMixture hq A hp hF G' hFg]
  have hbase := tsum_fillingMaps_select_two hq L hL (fun _ => false) hij hG
  have hmark (k : Fin e.holes.length) := tsum_fillingMaps_select_two hq L hL
    (fun v => decide (v = k)) hij hG
  simp only [Bool.false_eq_true, ite_false] at hbase
  change _ * (((internalVertices e : ℝ≥0∞) / D *
    (∑' y, G' y * ∏ k, ordinaryClassWeight q (L k) (y k))) +
    ∑ k, w k * (∑' y, G' y * ∏ z, if z = k then pointedClassWeight q (L z) (y z)
      else ordinaryClassWeight q (L z) (y z))) = _
  have hmark' (k : Fin e.holes.length) :
      (∑' y, G' y * ∏ z, if z = k then pointedClassWeight q (L z) (y z)
        else ordinaryClassWeight q (L z) (y z)) = T (decide (i = k)) (decide (j = k)) := by
    refine (tsum_congr fun y => congrArg (G' y * ·) ?_).trans (hmark k)
    apply Finset.prod_congr rfl
    intro z _
    by_cases hz : z = k <;> simp [hz]
  rw [hbase]
  simp_rw [hmark']
  congr 1
  let U (k : Fin e.holes.length) := w k * T (decide (i = k)) (decide (j = k))
  change (internalVertices e : ℝ≥0∞) / D * T false false + ∑ k, U k = _
  rw [← Finset.sum_erase_add _ U (Finset.mem_univ i),
    ← Finset.sum_erase_add _ U (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have he : (∑ k ∈ (Finset.univ.erase i).erase j, U k) =
      (∑ k ∈ (Finset.univ.erase i).erase j, w k) * T false false := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have H := Finset.mem_erase.mp hk
    have hi := (Finset.mem_erase.mp H.2).1
    simp [U, hi.symm, H.1.symm]
  rw [he, add_mul]
  simp only [U, hij, hij.symm, decide_true, decide_false]
  ac_rfl

end GrowthFragmentationMartingales.T68P
