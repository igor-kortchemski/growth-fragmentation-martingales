/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitArrayLaw

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GrowthFragmentationMartingales.N6

/-- Pair the daughter rows of two independent trees after separating their
root data. -/
theorem lintegral_pair_daughterRows {A B I E E' : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace E']
    (P : Measure A) (Q : Measure B) (μ : Measure E) (ν : Measure E')
    [SFinite P] [SFinite Q] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : A → B → (I → E × E') → ℝ≥0∞)
    (hF : Measurable (fun p : A × B × (I → E × E') => F p.1 p.2.1 p.2.2)) :
    let N := Measure.infinitePi fun _ : I => μ
    let M := Measure.infinitePi fun _ : I => ν
    (∫⁻ p, F p.1.1 p.2.1 (fun j => (p.1.2 j, p.2.2 j)) ∂(P.prod N).prod (Q.prod M)) =
      ∫⁻ a, ∫⁻ b, ∫⁻ D, F a b D ∂Measure.infinitePi (fun _ : I => μ.prod ν) ∂Q ∂P := by
  let N := Measure.infinitePi fun _ : I => μ
  let M := Measure.infinitePi fun _ : I => ν
  let zip := PlanarMapsGrowthFragmentations.Lemma17Node.measurePreserving_zip (ι := I) μ ν
  let G (p : (A × (I → E)) × (B × (I → E'))) := F p.1.1 p.2.1 (fun j => (p.1.2 j, p.2.2 j))
  have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
    (zip.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))))
  change (∫⁻ p, G p ∂(P.prod N).prod (Q.prod M)) = _
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro a
  have hh (D : I → E) : Measurable (fun r : B × (I → E') => G ((a, D), r)) :=
    hG.comp measurable_prodMk_left
  simp_rw [lintegral_prod _ (hh _).aemeasurable]
  let K (p : (I → E) × B) := ∫⁻ D', G ((a, p.1), (p.2, D')) ∂M
  have hK : Measurable K :=
    (hG.comp ((measurable_const.prodMk measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  calc
    (∫⁻ D, ∫⁻ b, K (D, b) ∂Q ∂N) = ∫⁻ b, ∫⁻ D, K (D, b) ∂N ∂Q :=
      lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro b
      have hf : Measurable (F a b) := hF.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
      rw [← zip.lintegral_comp hf]
      exact (lintegral_prod _ (hf.comp zip.measurable).aemeasurable).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Independent copies indexed by cells split into the copy for the
mother and the groups for her daughter subtrees. -/
theorem map_fresh_root_daughterRows (hξ : IsCellDriving c ξ ζ μ) :
    let ν := μ.map (drivingArray hξ)
    (Measure.infinitePi fun _ : Ulam => μ).map
      (fun p => (drivingArray hξ (p []), fun j u => drivingArray hξ (p (u ++ [j])))) =
      ν.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => ν) := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let R := drivingArray hξ
  let ν := μ.map R
  let P := Measure.infinitePi fun _ : Ulam => μ
  let Q := Measure.infinitePi fun _ : Ulam => ν
  let F (p : Ulam → Ω) (u : Ulam) := R (p u)
  let G (p : Ulam → DrivingArray) := (p [], fun (j : ℕ) (u : Ulam) => p (u ++ [j]))
  have hR : Measurable R := measurable_drivingArray hξ
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hF : Measurable F := Measurable.of_eval fun u => hR.comp (measurable_pi_apply u)
  have hG : Measurable G := (measurable_pi_apply []).prodMk (Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _)
  have hP : P.map F = Q := Measure.infinitePi_map_pi _ (fun _ => hR)
  change P.map (G ∘ F) = _
  rw [← Measure.map_map hG hF, hP]
  have h := map_root_daughterRows (fun u : Ulam => measurable_pi_apply (X := fun _ => DrivingArray) u)
    (iIndepFun_infinitePi (P := fun _ : Ulam => ν)
      (X := fun (_ : Ulam) (p : DrivingArray) => p) (fun _ => measurable_id))
    (fun u => (Measure.infinitePi_map_eval (fun _ : Ulam => ν) u).trans
      (Measure.infinitePi_map_eval (fun _ : Ulam => ν) []).symm)
  simp_rw [Measure.infinitePi_map_eval] at h
  exact h

end GrowthFragmentationMartingales.N6
