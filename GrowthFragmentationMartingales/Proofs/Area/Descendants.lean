/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.Cylinders
public import GrowthFragmentationMartingales.Proofs.L32.Subtree
public import Mathlib.Order.Filter.ENNReal

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N20 N6

/-- The descendants at depth `n` within a rooted subtree, indexed by absolute tree addresses. -/
noncomputable def descendantEquiv (u : Ulam) (n : ℕ) :
    {v : Ulam // v.length = n} ≃ {v : Ulam // v.length = n + u.length ∧ IsAncestor u v} :=
  Equiv.ofBijective (fun v => ⟨v.val ++ u, by simp [v.property], ⟨v.val, rfl⟩⟩) (by
    constructor
    · intro v w h
      exact Subtype.ext (List.append_cancel_right (congrArg Subtype.val h))
    · rintro ⟨v, hlen, a, rfl⟩
      exact ⟨⟨a, Nat.add_right_cancel (by simpa only [List.length_append] using hlen)⟩, rfl⟩)

/-- The sum in the area-measure definition is a generation sum of the same subtree with a new
starting size. -/
theorem tsum_descendant_eq_genSum (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (u : Ulam) (n : ℕ) :
    (∑' v : {v : Ulam // v.length = n + u.length ∧ IsAncestor u v},
      if 0 < cell α x y l v 0 then ENNReal.ofReal (cell α x y l v 0 ^ q) else 0) =
    genSum α (initialSize α x y l u) (fun v => y (v ++ u)) (fun v => l (v ++ u)) q n := by
  unfold genSum
  rw [← (descendantEquiv u n).tsum_eq]
  apply tsum_congr
  intro v
  change (if 0 < cell α x y l (v.val ++ u) 0 then
    ENNReal.ofReal (cell α x y l (v.val ++ u) 0 ^ q) else 0) = _
  rw [cell_subtree]

/-- Read the area-measure condition using relative generation numbers in each subtree. -/
theorem isAreaMeasure_iff_subtree (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (A : Measure (ℕ → ℕ)) :
    IsAreaMeasure α x y l q A ↔ ∀ u : Ulam,
      Tendsto (fun n => genSum α (initialSize α x y l u)
        (fun v => y (v ++ u)) (fun v => l (v ++ u)) q n) atTop (𝓝 (A (leafCylinder u))) := by
  unfold IsAreaMeasure
  refine forall_congr' fun u => ?_
  rw [← Filter.tendsto_add_atTop_iff_nat (k := u.length)]
  simp only [tsum_descendant_eq_genSum, leafCylinder]

/-- The root cylinder gives the total mass of any area measure. -/
theorem areaMeasure_univ_eq_genLimit {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    {A : Measure (ℕ → ℕ)} (hA : IsAreaMeasure α x y l q A) :
    A univ = genLimit α x y l q := by
  have h := (isAreaMeasure_iff_subtree α x q y l A).mp hA []
  have he : leafCylinder [] = univ := by ext ℓ; simp [leafCylinder, leafAncestor]
  simp only [initialSize, List.append_nil, he] at h
  have hm : Tendsto (fun n => genMartingale α x y l q n) atTop (𝓝 (A univ)) :=
    h.comp (tendsto_add_atTop_nat 1)
  exact hm.liminf_eq.symm

/-- The event that the leaf's generation-`n` ancestor was born by time `t`. -/
@[expose] def bornCylinderEvent (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) (n : ℕ) :
    Set (ℕ → ℕ) := {ℓ | birthTime α x y l (leafAncestor ℓ n) ≤ t}

theorem bornCylinderEvent_eq_iUnion (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) :
    bornCylinderEvent α x y l t n =
      ⋃ u : {u : Ulam // u.length = n ∧ birthTime α x y l u ≤ t}, leafCylinder u.val := by
  ext ℓ
  constructor
  · intro hℓ
    exact mem_iUnion.mpr ⟨⟨leafAncestor ℓ n, leafAncestor_length ℓ n, hℓ⟩, by simp [leafCylinder]⟩
  · intro hℓ
    obtain ⟨u, hu⟩ := mem_iUnion.mp hℓ
    change leafAncestor ℓ u.val.length = u.val at hu
    rw [u.property.1] at hu
    change birthTime α x y l (leafAncestor ℓ n) ≤ t
    rw [hu]
    exact u.property.2

/-- The mass born by a fixed time in one generation is the sum of its born cylinder masses. -/
theorem measure_bornCylinderEvent (A : Measure (ℕ → ℕ)) (α x : ℝ) (y : Ulam → Path)
    (l : Ulam → ℝ≥0∞) (t : ℝ≥0) (n : ℕ) :
    A (bornCylinderEvent α x y l t n) =
      ∑' u : {u : Ulam // u.length = n ∧ birthTime α x y l u ≤ t}, A (leafCylinder u.val) := by
  rw [bornCylinderEvent_eq_iUnion]
  refine measure_iUnion ?_ (fun u => measurableSet_leafCylinder u.val)
  intro u v huv
  refine Set.disjoint_left.mpr fun ℓ hu hv => huv (Subtype.ext ?_)
  change leafAncestor ℓ u.val.length = u.val at hu
  change leafAncestor ℓ v.val.length = v.val at hv
  rw [u.property.1] at hu
  rw [v.property.1] at hv
  exact hu.symm.trans hv

/-- The leaf birth event is the decreasing intersection of the finite-depth birth events. -/
theorem tendsto_measure_bornCylinderEvent (A : Measure (ℕ → ℕ)) [IsFiniteMeasure A]
    (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Tendsto (fun n => A (bornCylinderEvent α x y l t n)) atTop
      (𝓝 (A {ℓ | leafBirthTime α x y l ℓ ≤ t})) := by
  have he : {ℓ | leafBirthTime α x y l ℓ ≤ t} = ⋂ n, bornCylinderEvent α x y l t n := by
    ext ℓ
    simp [leafBirthTime, bornCylinderEvent, iSup_le_iff]
  rw [he]
  have hm (n : ℕ) : MeasurableSet (bornCylinderEvent α x y l t n) := by
    rw [bornCylinderEvent_eq_iUnion]
    exact MeasurableSet.iUnion fun u => measurableSet_leafCylinder u.val
  have ha : Antitone (bornCylinderEvent α x y l t) := by
    apply antitone_nat_of_succ_le
    intro n ℓ hℓ
    change birthTime α x y l (leafAncestor ℓ (n + 1)) ≤ t at hℓ
    rw [leafAncestor_succ, birthTime] at hℓ
    exact le_self_add.trans hℓ
  exact tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩

end GrowthFragmentationMartingales.N26
