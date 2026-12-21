/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory Set Filter

namespace GrowthFragmentationMartingales.N6

/-- Under an external parameter, coordinatewise equality of the transformed
row laws extends to equality for the entire independent array. The observable
may retain the external parameter along with the array. -/
theorem map_prod_infinitePi_congr_rows {A I E E' F : Type*}
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace F]
    (P : Measure A) (μ : Measure E) (ν : Measure E') [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : A → I → E → F) (g : A → I → E' → F)
    (hf : ∀ i, Measurable (fun p : A × E => f p.1 i p.2))
    (hg : ∀ i, Measurable (fun p : A × E' => g p.1 i p.2))
    (h : ∀ᵐ a ∂P, ∀ i, μ.map (f a i) = ν.map (g a i)) :
    (P.prod (Measure.infinitePi fun _ : I => μ)).map
        (fun p => (p.1, fun i => f p.1 i (p.2 i))) =
      (P.prod (Measure.infinitePi fun _ : I => ν)).map
        (fun p => (p.1, fun i => g p.1 i (p.2 i))) := by
  let T (p : A × (I → E)) := (p.1, fun i => f p.1 i (p.2 i))
  let U (p : A × (I → E')) := (p.1, fun i => g p.1 i (p.2 i))
  have hT : Measurable T := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hU : Measurable U := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (hg i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  change (P.prod (Measure.infinitePi fun _ : I => μ)).map T =
    (P.prod (Measure.infinitePi fun _ : I => ν)).map U
  ext B hB
  rw [Measure.map_apply hT hB, Measure.map_apply hU hB,
    Measure.prod_apply (hT hB), Measure.prod_apply (hU hB)]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  have hf' (i : I) : Measurable (f a i) := (hf i).comp measurable_prodMk_left
  have hg' (i : I) : Measurable (g a i) := (hg i).comp measurable_prodMk_left
  have hF : Measurable (fun v : I → E => fun i => f a i (v i)) :=
    measurable_pi_iff.mpr fun i => (hf' i).comp (measurable_pi_apply i)
  have hG : Measurable (fun v : I → E' => fun i => g a i (v i)) :=
    measurable_pi_iff.mpr fun i => (hg' i).comp (measurable_pi_apply i)
  change (Measure.infinitePi fun _ : I => μ) ((fun v i => f a i (v i)) ⁻¹' (Prod.mk a ⁻¹' B)) =
    (Measure.infinitePi fun _ : I => ν) ((fun v i => g a i (v i)) ⁻¹' (Prod.mk a ⁻¹' B))
  rw [← Measure.map_apply hF (measurable_prodMk_left hB),
    ← Measure.map_apply hG (measurable_prodMk_left hB),
    Measure.infinitePi_map_pi _ hf', Measure.infinitePi_map_pi _ hg']
  congr 2
  funext i
  exact ha i

end GrowthFragmentationMartingales.N6
