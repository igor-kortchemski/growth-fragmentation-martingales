/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.FibreVolume
public import GrowthFragmentationMartingales.Proofs.P64.History
public import GrowthFragmentationMartingales.Proofs.P66.CycleTracking

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

private theorem lintegral_volume_pow_allClasses (q : ℕ → ℝ≥0) (ℓ : ℕ) (s : ℝ≥0∞) :
    (∫⁻ u, s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ) =
      ∑' x : allMapClasses ℓ, s ^ Nat.card (Quotient.out x.val).Vertex *
        ((Quotient.out x.val).weight q / partWfull q ℓ) := by
  rw [← Measure.restrict_univ (μ := boltzmannLaw q ℓ),
    P64.lintegral_volume_observable q (fun k : ℕ => s ^ k) MeasurableSet.univ]
  let w (x : allMapClasses ℓ) :=
    s ^ Nat.card (Quotient.out x.val).Vertex * (Quotient.out x.val).weight q
  change ((∑' x : (univ : Set (allMapClasses ℓ)), w x.val) / _) = _
  have hw : (∑' x : (univ : Set (allMapClasses ℓ)), w x.val) = ∑' x, w x :=
    (Equiv.Set.univ (allMapClasses ℓ)).tsum_eq w
  rw [hw, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun x => by simp only [w, div_eq_mul_inv, mul_assoc]

/-- Proposition 6.3 (prop:peeling) and the closed volume decomposition
give the ordinary disk volume transform on an exploration fibre. -/
theorem setLIntegral_volumeTransform_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ) (s : ℝ≥0∞) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    (∫⁻ u in S, s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ) =
      boltzmannLaw q ℓ S * s ^ internalVertices e *
        ∏ i, (∫⁻ u, s ^ Nat.card u.Vertex ∂boltzmannLaw q (L i)) := by
  intro e L S
  have hF := P64.setLIntegral_volume_fillingEquiv hq A ℓ n hp (fun k => s ^ k)
  change (∫⁻ u in S, s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ) =
    boltzmannLaw q ℓ S * ∑' y : P63.FillingTuple (m := m) A n,
      s ^ (internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex) *
        ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i)) at hF
  let w (i : Fin e.holes.length) (x : allMapClasses (L i)) :=
    s ^ Nat.card (Quotient.out x.val).Vertex *
      ((Quotient.out x.val).weight q / partWfull q (L i))
  have hs : (∑' y : P63.FillingTuple (m := m) A n,
      s ^ (internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex) *
        ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i))) =
      ∑' y : (i : Fin e.holes.length) → allMapClasses (L i),
        s ^ internalVertices e * ∏ i, w i (y i) := by
    apply tsum_congr
    intro y
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc]
    simp only [w, Finset.prod_mul_distrib]
    rfl
  rw [hF, mul_assoc, hs, ENNReal.tsum_mul_left, P63.tsum_fin_product]
  simp_rw [lintegral_volume_pow_allClasses]
  rfl

/-- On an exploration fibre, the total-volume transform is bounded above by
the transform of the sum of any selected frozen fillings. -/
theorem setLIntegral_volumeTransform_le_selected {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ) {s : ℝ≥0∞} (hs : s ≤ 1) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    ∀ J : Finset (Fin e.holes.length),
      (∫⁻ u in S, s ^ Nat.card u.Vertex ∂boltzmannLaw q ℓ) ≤
        boltzmannLaw q ℓ S * ∏ i ∈ J, (∫⁻ u, s ^ Nat.card u.Vertex ∂boltzmannLaw q (L i)) := by
  intro e L S J
  rw [setLIntegral_volumeTransform_explore hq A ℓ n hp s, mul_assoc]
  apply mul_le_mul_right
  have he := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i :=
    P63.hole_halfPerimeter_pos he (List.getElem_mem i.isLt)
  apply (mul_le_mul_left (pow_le_one' hs _) _).trans
  rw [one_mul]
  apply Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ J)
  intro i _ _
  let := P64.isProbabilityMeasure_boltzmannLaw hq (hL i)
  exact (lintegral_mono fun _ => pow_le_one' hs _).trans_eq (by simp)

/-- Every increasing volume observable bounds the observable of the total
volume of finitely many selected fillings on the same exploration fibre. -/
theorem selected_filling_volume_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ) {g : ℕ → ℝ≥0∞} (hg : Monotone g) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let S := {u | e.Same (A.explore u n)}
    ∀ J : Finset (Fin e.holes.length),
      (boltzmannLaw q ℓ S * ∑' y : P63.FillingTuple (m := m) A n,
        g (∑ i ∈ J, Nat.card (Quotient.out (y i).val).Vertex) *
          ∏ i, ((Quotient.out (y i).val).weight q / partWfull q (L i))) ≤
        ∫⁻ u in S, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ := by
  intro e L S J
  rw [P64.setLIntegral_volume_fillingEquiv hq A ℓ n hp g]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro y
  apply mul_le_mul_left
  exact hg ((Finset.sum_le_sum_of_subset (Finset.subset_univ J)).trans (Nat.le_add_left _ _))

/-- A stopping rule represented by countably many disjoint exploration
fibres yields a disk-wide bound on the corresponding mixture of selected
independent fillings. -/
theorem mixture_selected_filling_volume_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {I : Type*} [Countable I] (ℓ : ℕ) (n : I → ℕ) (m : I → BMap)
    [∀ i, Finite (m i).Dart] (hp : ∀ i, (m i).perimeter = 2 * ℓ)
    {g : ℕ → ℝ≥0∞} (hg : Monotone g)
    (J : ∀ i, Finset (Fin (A.explore (m i) (n i)).holes.length)) :
    let e i := A.explore (m i) (n i)
    let L (i : I) (j : Fin (e i).holes.length) := (e i).holes[j].length / 2
    let S (i : I) := {u | (e i).Same (A.explore u (n i))}
    (∀ ⦃i j⦄, i ≠ j → Disjoint (S i) (S j)) →
      (∑' i, boltzmannLaw q ℓ (S i) * ∑' y : P63.FillingTuple (m := m i) A (n i),
        g (∑ j ∈ J i, Nat.card (Quotient.out (y j).val).Vertex) *
          ∏ j, ((Quotient.out (y j).val).weight q / partWfull q (L i j))) ≤
        ∫⁻ u, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ := by
  intro e L S hdisj
  have hm (i : I) : MeasurableSet (S i) :=
    (P64.measurableSet_filtration_explore A (m i) (n i)).1
  calc
    _ ≤ ∑' i, ∫⁻ u in S i, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ :=
      ENNReal.tsum_le_tsum fun i => selected_filling_volume_le hq A ℓ (n i) (hp i) hg (J i)
    _ = ∫⁻ u in ⋃ i, S i, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ :=
      (lintegral_iUnion hm hdisj _).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_le_self) le_rfl

/-- Finite distinct frozen holes can be assigned distinct indices in the
final state of an exploration and used in its conditional volume bound. -/
theorem frozen_holes_volume_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] {ℓ n k : ℕ} (hp : m.perimeter = 2 * ℓ)
    {g : ℕ → ℝ≥0∞} (hg : Monotone g)
    {b : Fin k → List m.Dart} (hb : Function.Injective b) {s : Fin k → ℕ}
    (hs : ∀ i, s i ≤ n) (hborn : ∀ i, b i ∈ (A.explore m (s i)).holes)
    (hfrozen : ∀ i j, s i ≤ j → j < n →
      ∀ d ∈ b i, A.next m (A.explore m j) ≠ some d) :
    let e := A.explore m n
    let L (j : Fin e.holes.length) := e.holes[j].length / 2
    let S := {u | e.Same (A.explore u n)}
    ∃ ix : Fin k ↪ Fin e.holes.length, (∀ i, e.holes[ix i] = b i) ∧
      (boltzmannLaw q ℓ S * ∑' y : P63.FillingTuple (m := m) A n,
        g (∑ i, Nat.card (Quotient.out (y (ix i)).val).Vertex) *
          ∏ j, ((Quotient.out (y j).val).weight q / partWfull q (L j))) ≤
        ∫⁻ u in S, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ := by
  classical
  intro e L S
  have he (i : Fin k) : ∃ j : Fin e.holes.length, e.holes[j] = b i := by
    obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem
      (P66.mem_holes_of_unpeeled A m (hs i) (hborn i) (hfrozen i))
    exact ⟨⟨j, hj⟩, hj'⟩
  choose f hf using he
  let ix : Fin k ↪ Fin e.holes.length := ⟨f, fun i j h => hb
    ((hf i).symm.trans ((congrArg (fun z : Fin e.holes.length => e.holes[z]) h).trans (hf j)))⟩
  refine ⟨ix, hf, ?_⟩
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using
    selected_filling_volume_le hq A ℓ n hp hg (Finset.univ.map ix)

end GrowthFragmentationMartingales.C67
