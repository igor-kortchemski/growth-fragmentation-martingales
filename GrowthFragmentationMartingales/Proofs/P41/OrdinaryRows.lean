/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Driver.Realization
public import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- Read the driving sample at address `u` from the row of its generation. -/
theorem isCellDriving_ordinaryRows (hξ : IsDriver c ξ ζ μ) :
    let _ := hξ.isProbabilityMeasure
    IsCellDriving c (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
      (fun r u => ζ (r u.length u))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ) := by
  let := hξ.isProbabilityMeasure
  let M := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ
  let A (r : ℕ → Ulam → Ω) (u : Ulam) := r u.length u
  have hA : Measurable A := Measurable.of_eval fun u =>
    (measurable_pi_apply u).comp (measurable_pi_apply u.length)
  have he : M.map A = Measure.infinitePi (fun _ : Ulam => μ) := by
    let e := MeasurableEquiv.curry ℕ Ulam Ω
    have hi : Function.Injective (fun u : Ulam => (u.length, u)) := fun _ _ h => congrArg Prod.snd h
    rw [show A = (fun r : ℕ × Ulam → Ω => fun u => r (u.length, u)) ∘ e.symm from rfl,
      ← Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _) e.symm.measurable,
      Measure.infinitePi_map_curry_symm, Measure.map_infinitePi_infinitePi_of_inj hi]
  have hm := (measurable_pi_iff.mpr hξ.measurable).prodMk hξ.measurable_lifetime
  constructor
  · intro u
    have hmp : MeasurePreserving A M (Measure.infinitePi fun _ : Ulam => μ) := ⟨hA, he⟩
    have hEval := measurePreserving_eval_infinitePi (fun _ : Ulam => μ) u
    have hComp := hEval.comp hmp
    exact N1.driver_comp hComp hξ
  · let G (d : Ulam → Ω) (u : Ulam) := (ξ (d u), ζ (d u))
    have hG (u : Ulam) : Measurable (fun d => G d u) := hm.comp (measurable_pi_apply u)
    have hG' : Measurable G := Measurable.of_eval hG
    have hI := iIndepFun_infinitePi (P := fun _ : Ulam => μ) (fun _ => hm)
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hG u).comp hA)).mpr
    change M.map (G ∘ A) = Measure.infinitePi (fun u => M.map ((fun d => G d u) ∘ A))
    rw [← Measure.map_map hG' hA, he, hI.map_fun_eq_infinitePi_map hG]
    congr with u
    rw [← Measure.map_map (hG u) hA, he]

/-- The newly sampled ordinary row is independent of every preceding row. -/
theorem lintegral_ordinaryRows_succ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    {F : ((Finset.Iic n → Ω) × Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (frestrictLe n r, r (n + 1)) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      ∫⁻ r, ∫⁻ d, F (frestrictLe n r, d) ∂μ ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  let M := Measure.infinitePi fun _ : ℕ => μ
  have hI := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x) (fun _ => measurable_id)
  have hd : Disjoint (Finset.Iic n) ({n + 1} : Finset ℕ) := by simp
  have hind := (hI.indepFun_finset (Finset.Iic n) {n + 1} hd (fun i => measurable_pi_apply i)).comp
    measurable_id (measurable_pi_apply ⟨n + 1, Finset.mem_singleton_self _⟩)
  have hmap : M.map (fun r => (frestrictLe n r, r (n + 1))) = (M.map (frestrictLe n)).prod μ := by
    rw [hind.map_prod_eq_prod_map_map (measurable_frestrictLe n).aemeasurable
      (measurable_pi_apply (n + 1)).aemeasurable, Measure.infinitePi_map_eval]
  rw [← lintegral_map hF ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
    hmap, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' (measurable_frestrictLe n)]

end GrowthFragmentationMartingales.N20
