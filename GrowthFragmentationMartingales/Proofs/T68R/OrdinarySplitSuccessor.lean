/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CodedSiblingUpdate
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryStopCases
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.T68R
open K4InverseSampling T68

/-- Sample a marked row at heights in the units of ambient perimeter
`ℓ`, keeping its coordinates through the specified binary depth. -/
@[expose] noncomputable def sampleMarkedBinary (θ : ℝ) (ℓ D : ℕ) (Z : RetainedMarkedReadout)
    (t : ℝ≥0) (a : cutoffAddresses D) : ℝ :=
  Z.1 ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ a.val

/-- The sampled full marked map row recovers the finite-depth path
used in the ordinary ranked reduction. -/
theorem sampleMarkedBinary_eq_retainedLabelPathAt (θ : ℝ) (ℓ cutoff D : ℕ)
    (m : BMap) [Finite m.Dart] :
    sampleMarkedBinary θ ℓ D (finiteRetainedMarkedReadout ℓ cutoff m) =
      fun t a => retainedLabelPathAt θ cutoff ℓ m t a.val := by
  funext t a
  simp only [sampleMarkedBinary, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
    ite_eq_left (inferInstance : Finite m.Dart), retainedMarkedReadout, zero_add, List.nil_append,
    retainedLabelPathAt]

/-- The arithmetic of putting a row of a filling on the ambient
height axis. The shift is exact, including at the activation layer. -/
theorem sampleMarkedBinary_ambientize (D : ℕ) (θ : ℝ) {ℓ p r : ℕ}
    (hℓ : 0 < ℓ) (hp : 0 < p) (hr : 0 < r) (Z : RetainedMarkedReadout) (t : ℝ≥0) :
    let birth := Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1))
    let scale := Real.toNNReal (((ℓ : ℝ) ^ (θ - 1)) / ((p : ℝ) ^ (θ - 1)))
    sampleMarkedBinary θ ℓ D
        (ambientizeMarkedReadout r
          (fun h a => ((p : ℝ) / ℓ) * Z.1 h a, Z.2)) t =
      fromBirthPath birth (fun s => ((p : ℝ) / ℓ) • sampleMarkedBinary θ p D Z (scale * s)) t := by
  intro birth scale
  let L := (ℓ : ℝ) ^ (θ - 1)
  let P := (p : ℝ) ^ (θ - 1)
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ) _
  have hP : 0 < P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _
  have hb : (birth : ℝ) = r / L := Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hL.le)
  have hs : (scale : ℝ) = L / P := Real.coe_toNNReal _ (div_nonneg hL.le hP.le)
  have hc : r ≤ ⌊L * (t : ℝ)⌋₊ ↔ birth ≤ t := by
    rw [Nat.le_floor_iff' hr.ne', ← NNReal.coe_le_coe, hb, div_le_iff₀ hL, mul_comm (t : ℝ)]
  funext a
  change (if r ≤ ⌊L * (t : ℝ)⌋₊ then ((p : ℝ) / ℓ) * Z.1 (⌊L * (t : ℝ)⌋₊ - r) a.val else 0) =
    (fromBirthPath birth (fun s => ((p : ℝ) / ℓ) •
      sampleMarkedBinary θ p D Z (scale * s)) t) a
  by_cases ht : birth ≤ t
  · rw [ite_eq_left (hc.mpr ht), fromBirthPath, ite_eq_left ht]
    change ((p : ℝ) / ℓ) * Z.1 (⌊L * (t : ℝ)⌋₊ - r) a.val =
      ((p : ℝ) / ℓ) * Z.1 ⌊P * (((scale * (t - birth) : ℝ≥0) : ℝ))⌋₊ a.val
    have H : P * (((scale * (t - birth) : ℝ≥0) : ℝ)) = L * (t : ℝ) - r := by
      rw [NNReal.coe_mul, NNReal.coe_sub ht, hb, hs]
      field_simp
    rw [H, Nat.floor_sub_natCast]
  · rw [ite_eq_right (hc.not.mpr ht), fromBirthPath, ite_eq_right ht, Pi.zero_apply]

/-- On the split event, two depth-`D` couplings in continuation units
give the depth-`D + 1` coupling of the seeded marked row. The same
integer cutoff is used in each filling, corresponding to the
cutoff fraction (b/(p/ell)) in its own units. -/
theorem j1Tendsto_marked_sibling_successor_at_inherited_cutoff
    (D : ℕ) (θ : ℝ) {ell r : ℕ → ℕ} {p : Bool → ℕ → ℕ}
    (hℓ : ∀ n, 0 < ell n) (hr : ∀ n, 0 < r n) (hp : ∀ i n, 0 < p i n)
    {x : Bool → ℝ} (hx : ∀ i, 0 < x i)
    (hsize : ∀ i, Tendsto (fun n => (p i n : ℝ) / ell n) atTop (𝓝 (x i)))
    {A : ℕ → (ℕ → ℝ) × (Bool → ℕ → ℕ → Bool)}
    {U : Bool → ℕ → RetainedMarkedReadout}
    {g : Bool → ℝ≥0 → cutoffAddresses D → ℝ}
    (hg : ∀ i, IsCadlag (g i))
    (hU : ∀ i, J1Tendsto (fun n => sampleMarkedBinary θ (p i n) D (U i n)) (g i))
    {Q : Path} (hQ : IsCadlag Q)
    {s : ℝ≥0} (hs : 0 < s) {b : ℝ} (hb : 0 < b) :
    let birth n := Real.toNNReal ((r n : ℝ) / (ell n : ℝ) ^ (θ - 1))
    let P n (t : ℝ≥0) := (A n).1 ⌊(ell n : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
    let G i (t : ℝ≥0) := x i • g i (Real.toNNReal (x i ^ (1 - θ)) * t)
    let B n : RetainedMarkedReadout := assembleMarkedSiblingRow (A n, fun i =>
      ambientizeMarkedReadout (r n) (fun h a => ((p i n : ℝ) / ell n) * (U i n).1 h a, (U i n).2))
    (Tendsto birth atTop (𝓝 s)) →
    J1Tendsto P Q →
    (∀ t < s, b ≤ Q t) → (∀ t ≥ s, Q t = 0) →
    (∀ᶠ n in atTop, ∀ t < birth n, b ≤ P n t) → (∀ᶠ n in atTop, P n (birth n) = 0) →
    (∀ (i j : cutoffAddresses D) t, s < t →
      drop (fun u => fromBirthPath s (G false) u i) t = 0 ∨
      drop (fun u => fromBirthPath s (G true) u j) t = 0) →
    ∀ {Z : ℝ≥0 → cutoffAddresses (D + 1) → ℝ},
      (∀ t i, Z t ((cutoffAddresses_succ_equiv D).symm i) =
        (match i with | none => Q t | some (j, a) => fromBirthPath s (G j) t a)) →
      J1Tendsto (fun n => sampleMarkedBinary θ (ell n) (D + 1) (B n)) Z := by
  intro birth P G B hbirth hroot hQlive hQstop hPlive hPstop hsep Z hZ
  let F (i : Bool) (n : ℕ) (t : ℝ≥0) :=
    ((p i n : ℝ) / ell n) • sampleMarkedBinary θ (p i n) D (U i n)
      (Real.toNNReal (((ell n : ℝ) ^ (θ - 1)) / ((p i n : ℝ) ^ (θ - 1))) * t)
  have hF (i : Bool) : J1Tendsto (F i) (G i) :=
    j1Tendsto_restart_family_parent_units (hU i) (hg i) (hx i) (hsize i)
  have hf (i : Bool) (a : cutoffAddresses D) (n : ℕ) : IsCadlag (fun t => F i n t a) := by
    let k := Real.toNNReal (((ell n : ℝ) ^ (θ - 1)) / ((p i n : ℝ) ^ (θ - 1)))
    have hn : 0 ≤ (p i n : ℝ) ^ (θ - 1) * (k : ℝ) := mul_nonneg (by positivity) k.2
    have H := K4Clocks.isCadlag_natFloorPath _ hn
      (fun h => ((p i n : ℝ) / ell n) * (U i n).1 h a.val)
    change IsCadlag (fun t : ℝ≥0 => ((p i n : ℝ) / ell n) *
      (U i n).1 ⌊((p i n : ℝ) ^ (θ - 1) * (k : ℝ)) * (t : ℝ)⌋₊ a.val) at H
    simpa only [F, sampleMarkedBinary, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, k, ← mul_assoc] using H
  have hg' (i : Bool) (a : cutoffAddresses D) : IsCadlag (fun t => G i t a) := by
    let k := Real.toNNReal (x i ^ (1 - θ))
    have H := isCadlag_comp_monotone (hg i) (continuous_const.mul continuous_id)
      (fun _ _ hst => mul_le_mul_of_nonneg_left hst k.2)
    have hc : Continuous (fun z : cutoffAddresses D → ℝ => (x i • z) a) :=
      continuous_const.mul (continuous_apply a)
    exact H.continuous_comp hc
  have hP (n : ℕ) : IsCadlag (P n) :=
    K4Clocks.isCadlag_natFloorPath _ (by positivity) (A n).1
  refine j1Tendsto_cutoffAddresses_succ_of_stopped_parent D hf hg' hF hP hQ hroot hs hbirth
    hb hQlive hQstop hPlive hPstop hsep ?_ hZ
  intro n t i
  cases i with
  | none => simp [sampleMarkedBinary, cutoffAddresses_succ_equiv_symm_none_val, B, P, assembleMarkedSiblingRow]
  | some i =>
    obtain ⟨j, a⟩ := i
    simpa [sampleMarkedBinary, cutoffAddresses_succ_equiv_symm_some_val, B, F, birth, assembleMarkedSiblingRow]
      using congrFun (sampleMarkedBinary_ambientize D θ (hℓ n) (hp j n) (hr n) (U j n) t) a

/-- Apply the stopped-root map coupling at the perimeters selected
from the history. The size ratio and the ambient cutoff convergence
give the correct threshold in each restarted chain. -/
theorem j1Tendsto_restarted_ordinary_root_at_inherited_cutoff
    (θ : ℝ) {ell p K : ℕ → ℕ} (hℓ : Tendsto ell atTop atTop)
    (hp : ∀ n, 0 < p n) {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hsize : Tendsto (fun n => (p n : ℝ) / ell n) atTop (𝓝 x))
    (hK : Tendsto (fun n => (K n : ℝ) / ell n) atTop (𝓝 b))
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {g : Path} (hg : IsCadlag g) {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hreg : RegularWatchCutoff (b / x) g) (hstart : b / x < g 0) :
    let c (n : ℕ) := ((p n : ℝ) ^ (θ - 1)).toNNReal
    let h (n : ℕ) := layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest
    let u (n i : ℕ) := (layerAlgorithm.perimLargest (m n) i : ℝ) / p n
    Tendsto c atTop atTop →
    J1Tendsto (fun n => meshPath (a n) (u n)) g →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T)) →
    ContinuousOn clock (beforeAbsorption ζ) → clock 0 = 0 →
    StrictMonoOn clock (beforeAbsorption ζ) → IsClockEndpoint ζ B clock →
    SmallAfterEntrance u → (B < ⊤ → SmallBeforeAbsorption ζ g) →
    J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (p n) (m n) t [])
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop (b / x) (b / x) g then g t else 0)) := by
  obtain ⟨hpInf, hval, _⟩ := tendsto_inherited_cutoff_at_continuation_perimeters hℓ hx hsize hK
  exact j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_cutoffs θ hp hpInf m K
    ha ha₀ hg (div_pos hb hx) hreg hstart hval

/-- A common coupling can sample only the full marked row. Its
ordinary marginal identifies the finite-depth law by pushforward,
so no reconstruction of the ambient map from the seed is required. -/
theorem tendstoInLaw_ordinary_binary_of_marked_readout_couplings
    {q : ℕ → NNReal} {θ : ℝ} (D : ℕ) {ell K : ℕ → ℕ}
    {V : Type} [MeasurableSpace V] {ν : Measure V}
    {Z : V → ℝ≥0 → cutoffAddresses D → ℝ} (hZ : AEPath ν Z)
    (hc : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ (ms : ℕ → ℕ) (_ : StrictMono ms) (W : Type) (mW : MeasurableSpace W)
        (ρ : @Measure W mW) (_ : IsProbabilityMeasure ρ)
        (X : ℕ → W → RetainedMarkedReadout) (L : W → V),
        (∀ n, let j := ns (ms n)
          MeasurePreserving (X n) ρ
            ((boltzmannLaw q (ell j)).map (finiteRetainedMarkedReadout (ell j) (K j)))) ∧
        MeasurePreserving L ρ ν ∧
        ∀ᵐ w ∂ρ, J1Tendsto (fun n => sampleMarkedBinary θ (ell (ns (ms n))) D (X n w)) (Z (L w))) :
    TendstoInLaw atTop (fun n => boltzmannLaw q (ell n))
      (fun n m t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (ell n) m t a.val) ν Z := by
  let Y (n : ℕ) (u : BMap) (t : ℝ≥0) (a : cutoffAddresses D) :=
    retainedLabelPathAt θ (K n) (ell n) u t a.val
  have hFin (n : ℕ) := P64.ae_finiteDart_perimeter_boltzmannLaw q (ell n)
  have hY (n : ℕ) : AEPath (boltzmannLaw q (ell n)) (Y n) :=
    aePath_retainedLabelPathAt_finite ((hFin n).mono fun u hu => by
      let : Finite u.Dart := hu.1
      exact ⟨P63.finite_hasFiniteApproximants u, hu.2⟩) θ (K n) (cutoffAddresses D)
  apply TendstoInLawJoint.tendstoInLaw (M := Unit)
  apply tendstoInLawJoint_of_subseq (R := fun _ => ()) (S := fun _ _ => ()) hY
    (fun _ => aemeasurable_const) hZ aemeasurable_const
  intro ns hns
  obtain ⟨ms, hms, W, mW, ρ, hρ, X, L, hX, hL, hJ⟩ := hc ns hns
  let : MeasurableSpace W := mW
  let : IsProbabilityMeasure ρ := hρ
  let j (n : ℕ) := ns (ms n)
  let A (n : ℕ) := sampleMarkedBinary θ (ell (j n)) D
  have hA (n : ℕ) (μ : Measure RetainedMarkedReadout) : AEPath μ (A n) := by
    refine ⟨fun t => (Measurable.of_eval fun a => ?_).aemeasurable,
      ae_of_all _ fun z => K4Clocks.isCadlag_natFloorPath _ (by positivity)
        (fun h (a : cutoffAddresses D) => z.1 h a.val)⟩
    exact (measurable_pi_apply a.val).comp ((measurable_pi_apply _).comp measurable_fst)
  have hAX (n : ℕ) : AEPath ρ (A n ∘ X n) :=
    ⟨fun t => ((hA n _).1 t).comp_aemeasurable (hX n).measurable.aemeasurable,
      ae_of_all _ fun w => K4Clocks.isCadlag_natFloorPath _ (by positivity)
        (fun h (a : cutoffAddresses D) => (X n w).1 h a.val)⟩
  have hZL : AEPath ρ (Z ∘ L) :=
    ⟨fun t => (hL.map_eq.symm ▸ hZ.1 t).comp_aemeasurable hL.measurable.aemeasurable,
      hL.quasiMeasurePreserving.ae hZ.2⟩
  have hlim := tendstoInLawJoint_of_ae_tendsto (S := fun _ _ => ()) (R := fun _ => ())
    hAX (fun _ => aemeasurable_const) hZL aemeasurable_const
    (hJ.mono fun _ hw => ⟨hw, tendsto_const_nhds⟩)
  refine ⟨ms, hms, fun n => ⟨(hY _).1, aemeasurable_const⟩, ⟨hZ.1, aemeasurable_const⟩,
    fun n => (hY _).2, hZ.2, ?_⟩
  intro f hf hbf hcf
  have hlimit := hlim.2.2.2.2 f hf hbf hcf
  have hZeq : ∫ w, f (Z (L w), ()) ∂ρ = ∫ w, f (Z w, ()) ∂ν := by
    have H : AEMeasurable (fun w => f (Z w, ())) ν :=
      hf.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
    rw [← hL.map_eq, integral_map hL.measurable.aemeasurable (hL.map_eq.symm ▸ H.aestronglyMeasurable)]
  change Tendsto (fun n => ∫ w, f (A n (X n w), ()) ∂ρ) atTop
    (𝓝 (∫ w, f (Z (L w), ()) ∂ρ)) at hlimit
  rw [hZeq] at hlimit
  apply hlimit.congr
  intro n
  let μ := boltzmannLaw q (ell (j n))
  let F := finiteRetainedMarkedReadout (ell (j n)) (K (j n))
  have hF : Measurable F := measurable_finiteRetainedMarkedReadout _ _
  have htest := hf.comp_aemeasurable
    ((hA n (μ.map F)).aemeasurable.prodMk (aemeasurable_const (b := ())))
  change (∫ w, f (A n (X n w), ()) ∂ρ) = ∫ u, f (Y (j n) u, ()) ∂μ
  calc
    _ = ∫ z, f (A n z, ()) ∂μ.map F := by
      have hmap : ρ.map (X n) = μ.map F := (hX n).map_eq
      rw [← hmap]
      exact (integral_map (hX n).measurable.aemeasurable
        (hmap.symm ▸ htest.aestronglyMeasurable)).symm
    _ = ∫ u, f (A n (F u), ()) ∂μ := integral_map hF.aemeasurable htest.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hFin (j n)] with u hu
      let : Finite u.Dart := hu.1
      have hsame : A n (F u) = Y (j n) u := sampleMarkedBinary_eq_retainedLabelPathAt _ _ _ _ _
      rw [hsame]

end GrowthFragmentationMartingales.T68R
