/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.ApproximantCutReplay
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartRectangle

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2 Counting UIPT
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private def birthAt (m : BMap) (cutoff n : ℕ) (a : List Bool) (bit : Bool) (h p : ℕ) : Prop :=
  ∃ d : m.Dart, layerAlgorithm.next m (layerAlgorithm.explore m n) = some d ∧
    boundarySideHeight m d = h ∧
    (∃ b, (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n) ∧
    ∃ b : List m.Dart, (b, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff (n + 1) ∧
      b.length = p

private theorem birthAt_iff_of_same
    {m u : BMap} [Finite m.Dart] (hu : HasFiniteApproximants u) {n : ℕ}
    (hs : (layerAlgorithm.explore m (n+1)).Same (layerAlgorithm.explore u (n+1)))
    (cutoff : ℕ) (a : List Bool) (i : Bool) (height size : ℕ) :
    birthAt m cutoff n a i height size ↔ birthAt u cutoff n a i height size := by
  obtain ⟨f, hf⟩ := hs
  have hp := finite_history_prefix_iso layerAlgorithm (Nat.le_succ n) hf
  let g := across (T := m.toRootedMap) (T' := u.toRootedMap) f
  have hd := layerAlgorithm.next_eq m u _ _ f (explore_reachable layerAlgorithm m n)
    (explore_reachable layerAlgorithm u n) hp
  have cycles (k) (hk : k ≤ n+1) (a' : List Bool) (P : ℕ → Prop) :
      (∃ b, (b, some a') ∈ retainedAddresses layerAlgorithm m cutoff k ∧ P b.length) ↔
      (∃ b, (b, some a') ∈ retainedAddresses layerAlgorithm u cutoff k ∧ P b.length) := by
    rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf k hk]
    constructor
    · rintro ⟨b, hb, hv⟩
      exact ⟨b.map g, List.mem_map_of_mem hb, by simpa only [List.length_map] using hv⟩
    · rintro ⟨b, hb, hv⟩
      obtain ⟨⟨b', o⟩, hb', he⟩ := List.mem_map.mp hb
      have h₁ : b'.map g = b := congrArg Prod.fst he
      have h₂ : o = some a' := congrArg Prod.snd he
      subst o
      exact ⟨b', hb', by simpa only [← h₁, List.length_map] using hv⟩
  have hparent :
      (∃ b, (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n) ↔
      (∃ b, (b, some a) ∈ retainedAddresses layerAlgorithm u cutoff n) := by
    simpa only [and_true] using cycles n (Nat.le_succ n) a (fun _ => True)
  have hchild := cycles (n+1) le_rfl (a ++ [i]) (· = size)
  cases hm : layerAlgorithm.next m (layerAlgorithm.explore m n) with
  | none =>
    have hh : layerAlgorithm.next u (layerAlgorithm.explore u n) = none := by simpa [hm] using hd
    simp [birthAt, hm, hh]
  | some d =>
    have hdu : layerAlgorithm.next u (layerAlgorithm.explore u n) = some (g d) := by
      simpa only [hm, Option.map_some] using hd
    obtain ⟨b, hb, hdb⟩ := layerAlgorithm.mem_hole m _ d hm
    have vm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
    have vu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u n)
    have hub := hp.holes.symm ▸ List.mem_map_of_mem hb
    have H := exploredHeight_across hp vm (vm.right_side b hb d hdb)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _ (vm.right_side b hb d hdb)),
      exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u hu n _
        (vu.right_side (b.map g) hub (g d) (List.mem_map_of_mem hdb)))] at H
    have hh : boundarySideHeight u (g d) = boundarySideHeight m d := WithTop.coe_injective H
    simp only [birthAt, hm, hdu, Option.some.injEq, exists_eq_left', hh, hparent, hchild]

/-- Every height and birth coordinate of the replayed observation is
measurable on the law of maps with finite approximants. -/
theorem aemeasurable_retainedMarkedReadout
    {μ : Measure BMap} {perim : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * perim)
    (ℓ cutoff start r : ℕ) (a : List Bool) :
    AEMeasurable (retainedMarkedReadout ℓ cutoff start r a) μ := by
  apply AEMeasurable.prodMk
  · refine aemeasurable_pi_iff.mpr fun h => aemeasurable_pi_iff.mpr fun v => ?_
    have hh := (aemeasurable_retainedLabelAt hs cutoff (r+h) (a++v)).mul_const (perim : ℝ)
    refine (hh.div_const (ℓ : ℝ)).congr ?_
    filter_upwards [hs] with m ⟨hm, hp⟩
    obtain ⟨n, hn⟩ := exists_firstSettled m hm (r+h)
    have hpos : 0 < perim := by have := perimeter_pos m; omega
    change retainedLabelAt perim cutoff (r+h) m (a++v) * perim / ℓ = _
    rw [retainedLabelAt_of_firstSettled hn, retainedLabelAt_of_firstSettled hn]
    dsimp only
    split
    · rw [div_mul_cancel₀ _ (by exact_mod_cast hpos.ne')]
    · simp
  · refine aemeasurable_pi_iff.mpr fun v => aemeasurable_pi_iff.mpr fun bit =>
      aemeasurable_pi_iff.mpr fun h => aemeasurable_pi_iff.mpr fun p => ?_
    let J := {n : ℕ // start ≤ n}
    let C (n : J) := {x : allMapClasses perim |
      birthAt (Quotient.out x.val) cutoff n.val (a++v) bit (r+h) p}
    let : Countable (allMapClasses perim) := countable_allMapClasses perim
    let E := ⋃ (n : J) (x : C n), InfBoltzmann.historyEvent layerAlgorithm (n.val+1) x.val
    have hE : MeasurableSet E := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun x =>
      InfBoltzmann.measurableSet_history layerAlgorithm _ _ ⟨_, mem_range_self x.val⟩
    let G (m : BMap) := if m ∈ E then true else false
    have hG : Measurable G := measurable_const.ite hE measurable_const
    refine hG.aemeasurable.congr ?_
    filter_upwards [hs] with m ⟨hm, hp⟩
    have he : m ∈ E ↔ RetainedBirthMark m cutoff start (a++v) bit (r+h) p := by
      simp only [E, mem_iUnion]
      constructor
      · rintro ⟨n, x, hx⟩
        let : Finite (Quotient.out x.val.val).Dart := allMapClasses_out_finite _
        exact ⟨n, n.property, (birthAt_iff_of_same hm hx _ _ _ _ _).mp x.property⟩
      · rintro ⟨n, hn, hb⟩
        obtain ⟨x, hx⟩ := P66.exists_perimeter_class_explore_same layerAlgorithm m hm hp (n+1)
        let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite _
        exact ⟨⟨n, hn⟩, ⟨x, (birthAt_iff_of_same hm hx _ _ _ _ _).mpr hb⟩, hx⟩
    change G m = decide (RetainedBirthMark m cutoff start (a++v) bit (r+h) p)
    by_cases hmem : m ∈ E
    · simp [G, hmem, he.mp hmem]
    · simp [G, hmem, he.not.mp hmem]

private theorem approximants_of_MapIso {m u : BMap} (hm : HasFiniteApproximants m)
    (F : MapIso m.toRootedMap u.toRootedMap) : HasFiniteApproximants u := by
  intro r
  obtain ⟨v, hfin, hv⟩ := hm r
  exact ⟨v, hfin, (agreeUpTo_equivalence r).symm
    ((F.agreeUpTo_right _ _).mp ((agreeUpTo_equivalence r).symm hv))⟩

private theorem history_of_compMapIso {m u v : BMap} [Finite m.Dart] (n : ℕ)
    (F : MapIso u.toRootedMap v.toRootedMap)
    (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n) := by
  obtain ⟨f, hf⟩ := hs
  let A := layerAlgorithm
  have h := (sideEmbedding_of_isIso hf).compMapIso F
  have hp := perimeter_pos m
  rw [replay_image A hp h n le_rfl]
  exact ⟨_, h.image_iso subset_rfl le_rfl
    (frontier_of_reachable hp (explore_reachable A m n))⟩

/-- Rooted isomorphisms preserve the full marked observation on the
support with finite approximants. -/
theorem retainedMarkedReadout_eq_of_approximantIso {m u : BMap} (hm : HasFiniteApproximants m)
    (hi : m.Iso u) (ℓ cutoff start r : ℕ) (a : List Bool) :
    retainedMarkedReadout ℓ cutoff start r a m = retainedMarkedReadout ℓ cutoff start r a u := by
  obtain ⟨F⟩ := nonempty_mapIso hi
  have hu := approximants_of_MapIso hm F
  apply Prod.ext
  · funext h v
    obtain ⟨n, hn⟩ := exists_firstSettled m hm (r+h)
    obtain ⟨ref, hfin, hs⟩ := exists_finite_explore_same layerAlgorithm m hm n
    let : Finite ref.Dart := hfin
    have hr := (firstSettled_iff_of_same hs).mpr hn
    exact (retainedLabelAt_eq_of_same hr hs ℓ cutoff (a++v)).symm.trans
      (retainedLabelAt_eq_of_same hr (history_of_compMapIso n F hs) ℓ cutoff (a++v))
  · funext v bit h p
    have hAt (n : ℕ) :
        birthAt m cutoff n (a++v) bit (r+h) p ↔ birthAt u cutoff n (a++v) bit (r+h) p := by
      obtain ⟨ref, hfin, hs⟩ := exists_finite_explore_same layerAlgorithm m hm (n+1)
      let : Finite ref.Dart := hfin
      exact (birthAt_iff_of_same hm hs _ _ _ _ _).symm.trans
        (birthAt_iff_of_same hu (history_of_compMapIso (n+1) F hs) _ _ _ _ _)
    have he : RetainedBirthMark m cutoff start (a++v) bit (r+h) p ↔
        RetainedBirthMark u cutoff start (a++v) bit (r+h) p :=
      exists_congr fun n => and_congr_right fun _ => hAt n
    change decide _ = decide _
    by_cases hB : RetainedBirthMark m cutoff start (a++v) bit (r+h) p
    · simp [hB, he.mp hB]
    · simp [hB, he.not.mp hB]

end GrowthFragmentationMartingales.T68W
