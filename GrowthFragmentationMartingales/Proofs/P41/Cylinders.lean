/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Measure.WithDensity

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

@[simp] theorem leafAncestor_length (ℓ : ℕ → ℕ) (n : ℕ) :
    (leafAncestor ℓ n).length = n := by
  simp [leafAncestor]

theorem leafAncestor_succ (ℓ : ℕ → ℕ) (n : ℕ) :
    leafAncestor ℓ (n + 1) = ℓ n :: leafAncestor ℓ n := by
  rw [leafAncestor, List.ofFn_succ', List.concat_eq_append, List.reverse_concat]
  rfl

/-- The clopen cylinder of leaves whose ancestor at depth `v.length` is `v`. -/
@[expose] def leafCylinder (v : Ulam) : Set (ℕ → ℕ) := {ℓ | leafAncestor ℓ v.length = v}

theorem measurable_leafAncestor (n : ℕ) : Measurable[inferInstance, ⊤] (fun ℓ => leafAncestor ℓ n) := by
  have hm : Measurable (fun ℓ : ℕ → ℕ => fun i : Fin n => ℓ i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  let : MeasurableSpace Ulam := ⊤
  exact (measurable_of_countable (fun f : Fin n → ℕ => (List.ofFn f).reverse)).comp hm

theorem measurableSet_leafCylinder (v : Ulam) : MeasurableSet (leafCylinder v) :=
  (measurable_leafAncestor v.length) (t := {v}) (by trivial)

@[simp] theorem mem_leafCylinder_cons {ℓ : ℕ → ℕ} {u : Ulam} {j : ℕ} :
    ℓ ∈ leafCylinder (j :: u) ↔ ℓ u.length = j ∧ ℓ ∈ leafCylinder u := by
  simp [leafCylinder, leafAncestor_succ]

theorem leafAncestor_eq_iff {ℓ ℓ' : ℕ → ℕ} {n : ℕ} :
    leafAncestor ℓ n = leafAncestor ℓ' n ↔ ∀ i : Fin n, ℓ i = ℓ' i := by
  unfold leafAncestor
  rw [List.reverse_injective.eq_iff, List.ofFn_inj, funext_iff]

/-- Every address is the ancestor of a leaf at the corresponding depth. -/
theorem exists_leafAncestor_eq (v : Ulam) : ∃ ℓ : ℕ → ℕ, leafAncestor ℓ v.length = v := by
  let ℓ (i : ℕ) := (v.reverse[i]?).getD 0
  refine ⟨ℓ, List.reverse_injective ?_⟩
  simp only [leafAncestor, List.reverse_reverse]
  have he : List.ofFn (fun i : Fin v.reverse.length => ℓ i) = v.reverse := by
    rw [← List.ofFn_get v.reverse]
    -- Compare the coordinate functions at the original length.
    simp only [List.length_ofFn, List.ofFn_inj]
    funext i
    simp [ℓ, List.getElem?_eq_getElem i.isLt]
  simpa only [List.length_reverse, Fin.val_cast] using he

/-- A nonnegative test of the cell system on one tag cylinder, expressed using the birth weight. -/
theorem lintegral_tagCylinder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {α x ω : ℝ} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {μ : Measure Ω} {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ ω P)
    {n : ℕ} (hm : genFiltration α x ξ ζ n ≤ mΩ)
    {v : Ulam} (hv : v.length = n + 1)
    (hW : Measurable (fun w : Ω => open Classical in
      if 0 < cell α x (ξ w) (ζ w) v 0 then ENNReal.ofReal (cell α x (ξ w) (ζ w) v 0 ^ ω)
      else 0)) {F : Ω → ℝ≥0∞}
    (hF : Measurable[genFiltration α x ξ ζ n] F) :
    (∫⁻ p in univ ×ˢ leafCylinder v, F p.1 ∂P) =
      ENNReal.ofReal (x ^ (-ω)) * ∫⁻ w, F w * (open Classical in
        if 0 < cell α x (ξ w) (ζ w) v 0 then ENNReal.ofReal (cell α x (ξ w) (ζ w) v 0 ^ ω)
        else 0) ∂μ := by
  classical
  let m := genFiltration α x ξ ζ n
  let W (w : Ω) : ℝ≥0∞ := if 0 < cell α x (ξ w) (ζ w) v 0 then
    ENNReal.ofReal (cell α x (ξ w) (ζ w) v 0 ^ ω) else 0
  let k := ENNReal.ofReal (x ^ (-ω))
  let C := (univ : Set Ω) ×ˢ leafCylinder v
  have hp : Measurable[(mΩ.prod inferInstance), m] (Prod.fst : Ω × (ℕ → ℕ) → Ω) :=
    (@measurable_fst Ω (ℕ → ℕ) mΩ inferInstance).mono le_rfl hm
  have hmeas : @Measure.map _ _ (mΩ.prod inferInstance) m Prod.fst (P.restrict C) =
      ((k • μ.withDensity W).trim hm) := by
    apply @Measure.ext _ m
    intro s hs
    rw [Measure.map_apply hp hs, Measure.restrict_apply (hp hs), trim_measurableSet_eq hm hs,
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hm s hs)]
    have he : Prod.fst ⁻¹' s ∩ C = s ×ˢ leafCylinder v := by ext p; simp [C]
    rw [he]
    simpa only [leafCylinder, hv] using hP n s hs v hv
  change (∫⁻ p in C, F p.1 ∂P) = k * ∫⁻ w, F w * W w ∂μ
  calc
    _ = @lintegral Ω m (@Measure.map _ _ (mΩ.prod inferInstance) m Prod.fst (P.restrict C)) F :=
      (@lintegral_map (Ω × (ℕ → ℕ)) Ω (mΩ.prod inferInstance) m
        (P.restrict C) F Prod.fst hF hp).symm
    _ = _ := by
      rw [hmeas, lintegral_trim hm hF, lintegral_smul_measure, smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul μ (show Measurable[mΩ] W from hW) (show Measurable[mΩ] F from hF.mono hm le_rfl)]
      congr 1
      exact lintegral_congr fun w => mul_comm (W w) (F w)

end GrowthFragmentationMartingales.N20
