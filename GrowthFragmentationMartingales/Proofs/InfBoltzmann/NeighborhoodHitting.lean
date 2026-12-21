/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WindowHitting

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- An explored history glues every dart incident to the given
neighborhood in a finite representative. -/
@[expose] def HistoryGluesBall {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (r : ℕ) (e : History A n ℓ) : Prop :=
  ∃ x : allMapClasses ℓ, historyEvent A n x = e.val ∧
    ∀ d ∈ near (Quotient.out x.val).toRootedMap r, IsGlued (A.explore (Quotient.out x.val) n) d

private theorem path_history_antitone {A : EdgePeelingAlgorithm} {ℓ : ℕ} (x : HistoryPath A ℓ) :
    Antitone (fun n => (x.val n).val) := by
  apply antitone_nat_of_succ_le
  intro n
  exact x.property n ▸ history_subset_parent A n ℓ (x.val (n + 1))

private theorem path_gluesBall_mono {A : EdgePeelingAlgorithm} {ℓ r n N : ℕ}
    (x : HistoryPath A ℓ) (hn : n ≤ N) (hg : HistoryGluesBall r (x.val n)) :
    HistoryGluesBall r (x.val N) := by
  obtain ⟨m, hm, hg⟩ := hg
  let u := Classical.choose (x.val N).property
  have hu : historyEvent A N u = (x.val N).val := Classical.choose_spec (x.val N).property
  let : Finite (Quotient.out m.val).Dart := allMapClasses_out_finite m
  let : Finite (Quotient.out u.val).Dart := allMapClasses_out_finite u
  have hmem : Quotient.out u.val ∈ (x.val N).val := hu ▸ same_refl _
  have hs : (A.explore (Quotient.out m.val) n).Same (A.explore (Quotient.out u.val) n) := by
    change Quotient.out u.val ∈ historyEvent A n m
    rw [hm]
    exact path_history_antitone x hn hmem
  refine ⟨u, hu, fun d hd => ?_⟩
  exact explore_isGlued_mono (perimeter_pos _) A hn d
    (glued_neighborhood_of_same (explore_reachable A _ _) (explore_reachable A _ _) hg hs d hd)

private def displaysFaces {A : EdgePeelingAlgorithm} {ℓ : ℕ} (s r : ℕ) :
    Set (HistoryPath A ℓ) := {x | ∃ n, ∀ (u : allMapClasses ℓ),
      Quotient.out u.val ∈ (x.val n).val →
      ∀ d ∈ near (Quotient.out u.val).toRootedMap s, FaceVisible (Quotient.out u.val).toRootedMap r d}

private theorem displaysFaces_mono {A : EdgePeelingAlgorithm} {ℓ s : ℕ} :
    Monotone (displaysFaces (A := A) (ℓ := ℓ) s) := by
  intro r R hr x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, fun u hu d hd a ha => let hh := hn u hu d hd a ha
    ⟨near_mono hr hh.1, near_mono hr hh.2⟩⟩

private theorem exists_displaysFaces {A : EdgePeelingAlgorithm} {ℓ s n : ℕ}
    {x : HistoryPath A ℓ} (h : HistoryGluesBall s (x.val n)) : ∃ r ≥ s, x ∈ displaysFaces s r := by
  obtain ⟨m, hm, hg⟩ := h
  let : Finite (Quotient.out m.val).Dart := allMapClasses_out_finite m
  obtain ⟨r, hr, hR⟩ := exists_face_window_of_glued_neighborhood (explore_reachable A _ n) s hg
  refine ⟨r, hr, n, fun u hu => ?_⟩
  let : Finite (Quotient.out u.val).Dart := allMapClasses_out_finite u
  have hs : Quotient.out u.val ∈ historyEvent A n m := hm.symm ▸ hu
  exact hR _ (explore_reachable A _ n) hs

private theorem closesWindow_of_displaysFaces {A : EdgePeelingAlgorithm} {ℓ s r : ℕ}
    {x : HistoryPath A ℓ} (hv : x ∈ displaysFaces s r) (hg : ∃ n, HistoryGluesBall r (x.val n)) :
    ∃ n, HistoryClosesWindow s r (x.val n) := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨k, hk⟩ := hg
  let N := max n k
  obtain ⟨m, hm, hg⟩ := path_gluesBall_mono x (le_max_right n k) hk
  have hmem : Quotient.out m.val ∈ (x.val N).val := hm ▸ same_refl _
  exact ⟨N, m, hm, hg, hn m (path_history_antitone x (le_max_left n k) hmem)⟩

/-- Almost-sure gluing of each fixed primal ball suffices for complete
face windows. The explored sides give the additional radius needed for
the faces, so a separate face-degree tightness estimate is unnecessary. -/
theorem window_hitting_of_neighborhood_hitting {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (ν : Measure (HistoryPath A ℓ)) [IsProbabilityMeasure ν]
    (hgl : ∀ r, ∀ᵐ x ∂ν, ∃ n, HistoryGluesBall r (x.val n)) :
    ∀ s (a : ℝ≥0∞), a < 1 → ∃ r ≥ s,
      a < ν {x | ∃ n, HistoryClosesWindow s r (x.val n)} := by
  intro s a ha
  have hu : ∀ᵐ x ∂ν, x ∈ ⋃ r, displaysFaces s r := by
    filter_upwards [hgl s] with x hx
    obtain ⟨n, hn⟩ := hx
    obtain ⟨r, _, hr⟩ := exists_displaysFaces hn
    exact mem_iUnion.mpr ⟨r, hr⟩
  have h1 : ν (⋃ r, displaysFaces s r) = 1 :=
    (measure_congr (ae_eq_univ.mpr hu)).trans measure_univ
  have ht := tendsto_measure_iUnion_atTop (μ := ν) (displaysFaces_mono (A := A) (ℓ := ℓ) (s := s))
  rw [h1] at ht
  obtain ⟨r, hr, hm⟩ := ((eventually_ge_atTop s).and (ht.eventually_const_lt ha)).exists
  refine ⟨r, hr, hm.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [hgl r] with x hx hv
  exact closesWindow_of_displaysFaces hv hx

/-- The outstanding estimate is the almost-sure completion of each
fixed-radius primal ball by a suitable exploration. -/
theorem exists_infiniteBoltzmann_of_neighborhood_hitting
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ν : Measure (HistoryPath A ℓ)) [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    (hgl : ∀ r, ∀ᵐ x ∂ν, ∃ n, HistoryGluesBall r (x.val n)) :
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ :=
  exists_infiniteBoltzmann_of_history_hitting hq hℓ ν hlim (window_hitting_of_neighborhood_hitting ν hgl)

end GrowthFragmentationMartingales.InfBoltzmann
