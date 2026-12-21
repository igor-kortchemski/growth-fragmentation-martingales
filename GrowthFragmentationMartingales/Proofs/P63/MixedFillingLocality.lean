/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutBall
public import GrowthFragmentationMartingales.Proofs.P63.FixedFillingEvents

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- The ordered hole at the marked index is tested against a map event,
and every other filling is prescribed. -/
def MixedFillingEvent (A : EdgePeelingAlgorithm) (m : BMap) (n j : ℕ)
    (D : ℕ → BMap) (B : Set BMap) : Set BMap :=
  {u | u ∈ FixedFillingEvent A m n {j} D ∧
    ∃ c, (A.explore u n).holes[j]? = some c ∧ ∃ t ∈ B, IsFilling c t.toRootedMap}

/-- Finite side fillings and a ball test of the marked filling form a
fixed-radius event on the support of the local limiting laws. -/
theorem mixedFillingEvent_ball_invariant (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) (j : Fin (A.explore m n).holes.length) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart)
    {r : ℕ} (B : Set BMap)
    (hB : ∀ a b : BMap, a.toRootedMap.AgreeUpTo r b.toRootedMap → (a ∈ B ↔ b ∈ B)) :
    ∃ R : ℕ, ∀ u v : BMap, HasFiniteApproximants u → HasFiniteApproximants v →
      u.toRootedMap.AgreeUpTo R v.toRootedMap →
      (u ∈ MixedFillingEvent A m n j D B ↔ v ∈ MixedFillingEvent A m n j D B) := by
  obtain ⟨R₀, hR₀⟩ := fixedFillingEvent_ball_invariant A m n {j.val} D hD
  obtain ⟨s, hs⟩ := exists_explore_subset_near A m n
  let b := s + 1
  let R := max R₀ (b + r)
  have move {u v : BMap} (hu : HasFiniteApproximants u) (hv : HasFiniteApproximants v)
      (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
      (h : u ∈ MixedFillingEvent A m n j D B) :
      v ∈ MixedFillingEvent A m n j D B := by
    obtain ⟨hfix, c, hc, t, ht, htfill⟩ := h
    have hR₀' : R₀ ≤ R + 1 := (le_max_left R₀ _).trans (Nat.le_succ _)
    have hfix' := (hR₀ u v (BallIso.nonempty_iff.mp ⟨F.restrict hR₀'⟩)).mp hfix
    have gu := explore_cutGeometry A n hfix.1 hu
    have gv := explore_cutGeometry A n hfix'.1 hv
    have hsides := hs hfix.1
    have hc₁ := List.mem_of_getElem? hc
    have hz (a : u.Dart) (ha : a ∈ c) : a ∈ near u.toRootedMap b := by
      have hh := edge_near_succ (hsides (gu.frontier.valid.right_side c hc₁ a ha))
      simpa only [u.edge_edge] using hh
    have hbR : b + r ≤ R := le_max_right _ _
    have hbR' : b ≤ R + 1 := (Nat.le_add_right b r).trans (hbR.trans (Nat.le_succ _))
    obtain ⟨_, hh⟩ := explore_ball_image A n hfix.1.choose_spec
      ((hsides).trans (near_mono (by dsimp [b] at hbR; omega))) F
    have hc' : (A.explore v n).holes[j.val]? = some (c.map F.darts) := by
      rw [hh, List.getElem?_map, hc, Option.map_some]
    have hc₂ := List.mem_of_getElem? hc'
    have hroot : gu.incl hc₁ (gu.filling hc₁).root ∈ near u.toRootedMap b := by
      rw [gu.incl_root]
      exact hz _ (List.getElem_mem _)
    have hcut := cutBall_agreeUpTo gu gv hc₁ F hc₂ (fun d hd => near_mono hbR' (hz d hd)) hbR hroot
    have hne := gu.frontier.valid.nonempty c hc₁
    obtain ⟨I⟩ := nonempty_mapIso (filling_unique hne htfill (gu.isFilling hc₁))
    have ht' : gu.filling hc₁ ∈ B :=
      (hB _ _ ((I.agreeUpTo_right t.toRootedMap r).mp ((agreeUpTo_equivalence r).refl _))).mp ht
    exact ⟨hfix', _, hc', gv.filling hc₂, (hB _ _ hcut).mp ht', gv.isFilling hc₂⟩
  refine ⟨R + 1, fun u v hu hv h => ?_⟩
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr h
  exact ⟨move hu hv F, move hv hu F.symm⟩

private theorem ae_hasFiniteApproximants_sized (q : ℕ → ℝ≥0) (ℓ N : ℕ) :
    ∀ᵐ u ∂boltzmannSized q ℓ N, HasFiniteApproximants u := by
  apply ae_all_iff.mpr
  intro r
  let S : Set BMap := {u | ∃ v : BMap, Finite v.Dart ∧ u.toRootedMap.AgreeUpTo r v.toRootedMap}
  have hm : MeasurableSet S := by
    apply measurableSet_of_ball_invariant r
    intro u v h
    exact ⟨fun ⟨w, hw, huw⟩ => ⟨w, hw,
      (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm h) huw⟩,
      fun ⟨w, hw, hvw⟩ => ⟨w, hw, (agreeUpTo_equivalence r).trans h hvw⟩⟩
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let : Countable (mapClasses ℓ N) := (sizedToAll_injective ℓ N).countable
  rw [boltzmannSized, Measure.ae_sum_iff]
  intro x
  apply Measure.ae_smul_measure
  apply (ae_dirac_iff hm).mpr
  let : Finite (Quotient.out x.val).Dart := (P61.mapClass_out_constraints x).1
  exact finite_hasFiniteApproximants (Quotient.out x.val) r

/-- Fixed-radius events on the common support pass to the local limit. -/
theorem tendsto_boltzmannSized_of_ball_invariant_on_approx {q : ℕ → ℝ≥0} {ℓ : ℕ}
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (r : ℕ) {S : Set BMap}
    (hS : ∀ u v : BMap, HasFiniteApproximants u → HasFiniteApproximants v →
      u.toRootedMap.AgreeUpTo r v.toRootedMap → (u ∈ S ↔ v ∈ S)) :
    Tendsto (fun N => boltzmannSized q ℓ N S) atTop (𝓝 (μ S)) := by
  let T : Set BMap := {u | ∃ v ∈ S, HasFiniteApproximants v ∧ u.toRootedMap.AgreeUpTo r v.toRootedMap}
  have hT (u v : BMap) (h : u.toRootedMap.AgreeUpTo r v.toRootedMap) : u ∈ T ↔ v ∈ T := by
    exact ⟨fun ⟨w, hw, ha, huw⟩ => ⟨w, hw, ha,
      (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm h) huw⟩,
      fun ⟨w, hw, ha, hvw⟩ => ⟨w, hw, ha, (agreeUpTo_equivalence r).trans h hvw⟩⟩
  have H (ν : Measure BMap) (hν : ∀ᵐ u ∂ν, HasFiniteApproximants u) : ν S = ν T := by
    apply measure_congr
    filter_upwards [hν] with u hu
    apply propext
    exact ⟨fun hs => ⟨u, hs, hu, (agreeUpTo_equivalence r).refl _⟩, fun ⟨v, hv, ha, ha'⟩ =>
      (hS u v hu ha ha').mpr hv⟩
  rw [H μ (ae_hasFiniteApproximants hμ)]
  apply (tendsto_boltzmannSized_of_ball_invariant hμ r hT).congr
  exact fun N => (H _ (ae_hasFiniteApproximants_sized q ℓ N)).symm

/-- The mixed event for a single filling ball passes to the local limit. -/
theorem tendsto_boltzmannSized_mixedFillingEvent {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) (j : Fin (A.explore m n).holes.length) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart)
    (r : ℕ) (t : BMap) :
    Tendsto (fun N => boltzmannSized q ℓ N (MixedFillingEvent A m n j D (mapCylinder r t))) atTop
      (𝓝 (μ (MixedFillingEvent A m n j D (mapCylinder r t)))) := by
  have hB (a b : BMap) (h : a.toRootedMap.AgreeUpTo r b.toRootedMap) :
      a ∈ mapCylinder r t ↔ b ∈ mapCylinder r t :=
    ⟨fun ha => (agreeUpTo_equivalence r).trans ha h,
      fun hb => (agreeUpTo_equivalence r).trans hb ((agreeUpTo_equivalence r).symm h)⟩
  obtain ⟨R, hR⟩ := mixedFillingEvent_ball_invariant A m n j D hD (mapCylinder r t) hB
  exact tendsto_boltzmannSized_of_ball_invariant_on_approx hμ R hR

end GrowthFragmentationMartingales.P63
