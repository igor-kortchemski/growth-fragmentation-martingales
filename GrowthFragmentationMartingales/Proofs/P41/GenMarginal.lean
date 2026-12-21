/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

public section

open MeasureTheory Set
open scoped ENNReal NNReal Function

namespace GrowthFragmentationMartingales.N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The marginal of any tilted law on `𝒢_n` has the genealogical martingale density. -/
theorem lintegral_tagGen {α x q : ℝ} (h : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    {n : ℕ} {F : Ω → ℝ≥0∞} (hF : Measurable[genFiltration α x ξ ζ n] F) :
    (∫⁻ p, F p.1 ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w, F w * genMartingale α x (ξ w) (ζ w) q n ∂μ := by
  classical
  let C (v : {u : Ulam // u.length = n + 1}) : Set (Ω × (ℕ → ℕ)) := univ ×ˢ leafCylinder v
  have hm (v : {u : Ulam // u.length = n + 1}) : MeasurableSet (C v) :=
    MeasurableSet.univ.prod (measurableSet_leafCylinder v)
  have hd : Pairwise (Disjoint on C) := by
    intro u v huv
    change Disjoint (C u) (C v)
    rw [Set.disjoint_left]
    rintro p ⟨_, hp⟩ ⟨_, hp'⟩
    change leafAncestor p.2 u.val.length = u.val at hp
    change leafAncestor p.2 v.val.length = v.val at hp'
    rw [u.property] at hp
    rw [v.property] at hp'
    exact huv (Subtype.ext (hp.symm.trans hp'))
  have hU : (⋃ v, C v) = univ := by
    apply eq_univ_of_forall
    intro p
    refine mem_iUnion.mpr ⟨⟨leafAncestor p.2 (n + 1), leafAncestor_length _ _⟩, mem_univ _, ?_⟩
    simp [leafCylinder]
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  have he (v : {u : Ulam // u.length = n + 1}) :
      (∫⁻ p in C v, F p.1 ∂P) = ENNReal.ofReal (x ^ (-q)) *
        ∫⁻ w, F w * birthWeight q (cell α x (ξ w) (ζ w) v 0) ∂μ :=
    lintegral_tagCylinder hP (genFiltration_le h α x n) v.property
      ((measurable_birthWeight q).comp (measurable_cell_eval h α x v 0)) hF
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  congr 1
  change (∑' v : {u : Ulam // u.length = n + 1}, ∫⁻ w, F w *
      birthWeight q (cell α x (ξ w) (ζ w) v 0) ∂μ) =
    ∫⁻ w, F w * (∑' v : {u : Ulam // u.length = n + 1}, birthWeight q (cell α x (ξ w) (ζ w) v 0)) ∂μ
  simp_rw [← ENNReal.tsum_mul_left]
  symm
  exact lintegral_tsum (fun v => ((hF.mono (genFiltration_le h α x n) le_rfl).mul
    ((measurable_birthWeight q).comp (measurable_cell_eval h α x v 0))).aemeasurable)

end GrowthFragmentationMartingales.N20
