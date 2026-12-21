/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.MapRestartLaws
public import GrowthFragmentationMartingales.Proofs.T68P.RootTest
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCoupledParents

/-!
Match the pointed mixture's cutoff certificates against the ordinary
largest-watch coupling, including the fallback path at a freeze.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R T68W K4InverseSampling

set_option maxHeartbeats 800000 in
theorem mapRestart_geometry_of_calibrated_mesh
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) (hb : 0 < b) (D : ℕ)
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    (m : ℕ → BMap) (hm : ∀ n, Finite (m n).Dart) (hper : ∀ n, (m n).perimeter = 2 * ℓ n)
    (C : ∀ n, MapRestartMixture hq (ℓ n) (K n) D)
    {F G : Path} {ζ : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0} {v : ℕ → ℝ≥0}
    (hv : ∀ n, 0 < v n) (hvInf : Tendsto v atTop atTop)
    (hF : IsCadlag F) (hreg : RegularWatchCutoff b F)
    (hcc : ContinuousOn clock (beforeAbsorption ζ))
    (hJ : J1Tendsto (fun n => meshPath (v n) (fun j => (layerAlgorithm.perimLargest (m n) j : ℝ) / ℓ n)) F)
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn (fun n => meshPath (v n) (fun j =>
        (layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) /
          Real.toNNReal ((ℓ n : ℝ) ^ (θ - 1)))) clock atTop (Iic T))
    (hroot : J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (ℓ n) (m n) t [])
      (fun t => if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0))
    (hwin : ∀ k : ℕ, ∀ i : Bool, ∀ᶠ n in atTop, ∀ t j,
      RetainedSplitSlot layerAlgorithm (K n) [] i (m n) (t + 1) j →
      ((k : ℝ) + 1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n) (t + 1) j 0 →
      (daughterHalfPerim (m n) (t + 1) j 0 : ℝ) ≤ ((k : ℝ) + 1) * ℓ n →
      ¬ DaughterWindowBad (m n) (t + 1) j (((k : ℝ) + 1)⁻¹ * ℓ n))
    {P : StoppedRestartParent}
    (hrootP : ∀ t, P.2.2.2 t = if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0)
    (hsplitP : P.1 = true →
      ∃ s > 0, s ∈ beforeAbsorption ζ ∧ WatchRetainedSplit b b F s ∧
        (∀ r < s, ¬ WatchRetainedSplit b b F r) ∧ P.2.1 = clock s ∧ 0 < P.2.1 ∧
        P.2.2.1 = (fun i => if i then drop F s else F s) ∧
        (∀ t < P.2.1, b ≤ P.2.2.2 t) ∧ (∀ t ≥ P.2.1, P.2.2.2 t = 0))
    (hfreezeP : P.1 = false → ∃ t, F t < b ∧ ∀ u ≤ t, ¬ WatchRetainedSplit b b F u) :
    let T (n : ℕ) := (C n).parent (m n)
    let X (n : ℕ) := sampledFillingPath θ (D + 1) (ℓ n) (K n) (m n)
    let Y := joinedRestartPath θ D (P, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩)
    let A (n : ℕ) := (m n) ∈ (C n).active
    (P.1 = true →
      (∀ᶠ n in atTop, A n) ∧ Tendsto T atTop (𝓝 P) ∧
      (∀ i, b < P.2.2.1 i ∧ Tendsto (fun n => ((C n).perimeter i (m n) : ℝ) / ℓ n)
        atTop (𝓝 (P.2.2.1 i))) ∧
      0 < P.2.1 ∧ (∀ t < P.2.1, b ≤ P.2.2.2 t) ∧ (∀ t ≥ P.2.1, P.2.2.2 t = 0) ∧
      (∀ᶠ n in atTop, (∀ t < (T n).2.1, b / 2 ≤ (T n).2.2.2 t) ∧
        (T n).2.2.2 (T n).2.1 = 0)) ∧
      (P.1 = false → (∀ᶠ n in atTop, ¬ A n) ∧ Tendsto X atTop (𝓝 Y)) := by
  intro T X Y A
  let : ∀ n, Finite (m n).Dart := hm
  let p (n : ℕ) (i : Bool) := (C n).perimeter i (m n)
  have hc (n : ℕ) : (∃ i j, SiblingContinuationStop (K n) [] (m n) i j) → A n := by
    rintro ⟨i, j, h⟩
    obtain ⟨j', hj'⟩ := exists_cutoffSiblingStop_of_full h
    exact ((C n).active_iff _ (hper n)).mpr ⟨_, j', hj'⟩
  have hphysical (n : ℕ) (hn : A n) :
      ∃ r : ℕ, (T n).1 = true ∧
        (T n).2.1 = Real.toNNReal ((r : ℝ) / (ℓ n : ℝ) ^ (θ - 1)) ∧
        (T n).2.2.1 = (fun i => (p n i : ℝ) / ℓ n) ∧
        SiblingContinuationReadout (K n) [] (m n) r (p n) ∧
        ∀ t, (T n).2.2.2 t = retainedLabelPathAt θ (K n) (ℓ n) (m n) t [] := by
    obtain ⟨_, _, r, _, _, _, hflag, hdate, hsize, hrow, hpath, _⟩ := (C n).active_readout (m n) hn
    exact ⟨r, hflag, hdate, hsize, hrow, hpath⟩
  have hK' : Tendsto (fun n => ((K n : ℝ) + 1) / ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero, Function.comp_def] using hK.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  refine ⟨?_, ?_⟩
  · intro htrue
    obtain ⟨s, hs, hz, hsplit, hfirst, ht, htpos, hsize, hlive, hstop⟩ := hsplitP htrue
    obtain ⟨align, halign, hu⟩ := hJ
    obtain ⟨hC, hdate, hmass, hT⟩ := tendsto_certified_parent_of_first_watchSplit hm hℓ hℓInf hθ hv hvInf hF
      halign hcc hb hreg hK hs hz hsplit hfirst hc hphysical hwin hu hclock
    rw [← ht] at hdate
    have hmass' (i : Bool) : Tendsto (fun n => (p n i : ℝ) / ℓ n) atTop (𝓝 (P.2.2.1 i)) := by
      rw [hsize]
      exact hmass i
    have hsize' (i : Bool) : Tendsto (fun n => (T n).2.2.1 i) atTop (𝓝 (P.2.2.1 i)) :=
      (hmass' i).congr' (hT.mono fun _ h => (congrFun h.2.1 i).symm)
    have hroot' := j1Tendsto_of_eventually_eq_rows hroot
      (hT.mono fun _ h t => h.2.2.1 t)
    rw [← funext hrootP] at hroot'
    refine ⟨hC, tendsto_stoppedRestartParent_of_readout (hT.mono fun _ h => h.1)
      htrue hdate hsize' hroot', fun i => ⟨?_, hmass' i⟩, htpos, hlive, hstop, ?_⟩
    · rw [hsize]
      exact Bool.rec (hsplit.2 s le_rfl) hsplit.1 i
    · filter_upwards [hT, hK'.eventually_const_lt (half_lt_self hb)] with n h hn
      exact ⟨fun t ht => hn.le.trans (h.2.2.2.1 t ht), h.2.2.2.2⟩
  · intro hfalse
    obtain ⟨t, hsmall, hno⟩ := hfreezeP hfalse
    obtain ⟨align, _, hu⟩ := hJ
    have hnoc := eventually_uncertified_of_no_split hm hℓ hv
      (P := A) (p := p) (fun n hn => by
        obtain ⟨r, _, _, _, hrow, _⟩ := hphysical n hn
        exact ⟨r, hrow⟩) hF (hu t) hb hreg hK hK' hno hsmall
    rw [← funext hrootP] at hroot
    exact ⟨hnoc.mono fun _ h => h.1, tendsto_fallback_of_inactive_parent θ D hm ℓ K P hfalse
      hroot (hnoc.mono fun _ h => h.2 θ)⟩

end GrowthFragmentationMartingales.T68P
