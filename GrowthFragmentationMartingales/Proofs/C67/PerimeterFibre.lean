/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.FiniteHorizon
public import GrowthFragmentationMartingales.Proofs.C67.FrozenKernel

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- Countable support suffices to condition on exact discrete paths. The
ambient path space can have uncountably many elements. -/
theorem integrated_volume_tail_le_of_countably_supported_paths
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    (μ : ∀ n, Measure (Ωₙ n)) [∀ n, IsFiniteMeasure (μ n)]
    {Y : ∀ n, Ωₙ n → Path} (hY : ∀ n, AEPath (μ n) (Y n))
    {Y' : ℕ → Ω → CadlagPath ℝ} (hY' : ∀ n, Measurable (Y' n))
    (hlaw : ∀ n, ν.map (Y' n) = (μ n).map (CadlagPath.ofFun ∘ Y n))
    (K : ℕ → Set (CadlagPath ℝ)) (hK : ∀ n, (K n).Countable)
    (hne : ∀ n, (K n).Nonempty)
    (hmem : ∀ n, ∀ᵐ v ∂μ n, CadlagPath.ofFun (Y n v) ∈ K n)
    {F : ∀ n, Ωₙ n → ℝ → ℝ≥0∞}
    {V : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ v, F n v r ∂μ n) ≤ (V n : Measure ℝ) (Ioi r))
    {Q : Ω → ProbabilityMeasure ℝ} (hQ : ∀ r, Measurable (fun w => (Q w : Measure ℝ) (Ioi r)))
    (hsel : ∀ r, ∀ᵐ w ∂ν, ∃ R : ℕ → ProbabilityMeasure ℝ,
      Tendsto R atTop (𝓝 (Q w)) ∧ ∀ᶠ n in atTop,
        ∀ᵐ v ∂μ n, Y n v = ⇑(Y' n w) → (R n : Measure ℝ) (Ioi r) ≤ F n v r)
    (r : ℝ) :
    (∫⁻ w, (Q w : Measure ℝ) (Ioi r) ∂ν) ≤ (S : Measure ℝ) (Ioi r) := by
  let C (n : ℕ) := ↥(K n)
  let (n : ℕ) : Countable (C n) := (hK n).to_subtype
  let (n : ℕ) : Nonempty (C n) := (hne n).to_subtype
  let i (n : ℕ) : C n → CadlagPath ℝ := Subtype.val
  have hi (n : ℕ) : MeasurableEmbedding (i n) :=
    MeasurableEmbedding.subtype_coe (hK n).measurableSet
  let j (n : ℕ) : CadlagPath ℝ → C n := (hi n).invFun
  have hj (n : ℕ) : Measurable (j n) := (hi n).measurable_invFun
  let D₀ (n : ℕ) (v : Ωₙ n) : C n := j n (CadlagPath.ofFun (Y n v))
  have hD₀ (n : ℕ) : AEMeasurable (D₀ n) (μ n) :=
    (hj n).comp_aemeasurable (hY n).aemeasurable_ofFun
  let D (n : ℕ) := (hD₀ n).mk (D₀ n)
  let D' (n : ℕ) (w : Ω) : C n := j n (Y' n w)
  have hD' (n : ℕ) : Measurable (D' n) := (hj n).comp (hY' n)
  have hu (n : ℕ) : ν.map (D' n) = (μ n).map (D n) := by
    change ν.map (j n ∘ Y' n) = _
    have hm : AEMeasurable (CadlagPath.ofFun ∘ Y n) (μ n) := (hY n).aemeasurable_ofFun
    rw [← Measure.map_map (hj n) (hY' n), hlaw,
      AEMeasurable.map_map_of_aemeasurable (hj n).aemeasurable hm]
    exact Measure.map_congr (hD₀ n).ae_eq_mk
  have hmem' (n : ℕ) : ∀ᵐ w ∂ν, Y' n w ∈ K n := by
    apply (ae_map_iff (hY' n).aemeasurable (hK n).measurableSet).mp
    rw [hlaw]
    exact (ae_map_iff (hY n).aemeasurable_ofFun (hK n).measurableSet).mpr (hmem n)
  refine integrated_volume_tail_le_of_fibre_selection ν μ
    (fun n => (hD₀ n).measurable_mk) hD' hu hV hdom hQ ?_ r
  intro s
  filter_upwards [hsel s, ae_all_iff.mpr hmem'] with w hw hw'
  obtain ⟨R, hR, h⟩ := hw
  refine ⟨R, hR, h.mono fun n hn => ?_⟩
  apply (ae_restrict_iff' ((hD₀ n).measurable_mk (measurableSet_singleton _))).mpr
  filter_upwards [hn, hmem n, (hD₀ n).ae_eq_mk, (hY n).ofFun_ae_eq] with v hv hKv hDv hyv hg
  apply hv
  have hEq : j n (CadlagPath.ofFun (Y n v)) = j n (Y' n w) :=
    hDv.trans (mem_singleton_iff.mp hg)
  have hleft (x : CadlagPath ℝ) (hx : x ∈ K n) : i n (j n x) = x := by
    let y : C n := ⟨x, hx⟩
    change i n ((hi n).invFun (i n y)) = i n y
    rw [(hi n).leftInverse_invFun y]
  have hf := congrArg (i n) hEq
  rw [hleft _ hKv, hleft _ (hw' n)] at hf
  exact hyv.symm.trans (congrArg (fun z : CadlagPath ℝ => ⇑z) hf)

/-- Finite indexed contours with the required weights are a subfamily of
the frontier, so their tail is bounded by the independent frontier sum. -/
theorem weightedVolumeLaw_tail_le_frontier {p : ℕ} {I : Type*} [Fintype I] (a : ℕ → ℝ)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hP : ∀ j, ∀ᵐ v ∂(P j : Measure ℝ), 0 ≤ v) (ha : ∀ j, 0 ≤ a j)
    (L : Fin p → ℕ) (d : I → ℕ) (e : I ↪ Fin p) (he : ∀ j, L (e j) = d j)
    (r : ℝ) :
    (weightedVolumeLaw (fun j => a (d j)) (fun j => P (d j)) : Measure ℝ) (Ioi r) ≤
      (weightedVolumeLaw (fun j => a (L j)) (fun j => P (L j)) : Measure ℝ) (Ioi r) := by
  have hh := weightedVolumeLaw_tail_le_of_embedding e (fun j => P (L j))
    (fun j => hP (L j)) (fun j => a (L j)) (fun j => ha (L j)) r
  have ha' : (fun j => a (L j)) ∘ e = fun j => a (d j) := funext fun j => congrArg a (he j)
  have hP' : (fun j => P (L j)) ∘ e = fun j => P (d j) := funext fun j => congrArg P (he j)
  rwa [ha', hP'] at hh

end GrowthFragmentationMartingales.C67
