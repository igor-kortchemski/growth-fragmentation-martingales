/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepGeometry
public import GrowthFragmentationMartingales.Proofs.T68.LayerAlgorithm

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

/-- Count the oriented sides of all glued edges. The test only uses the
revealed sides and the ordered frontier. -/
noncomputable def gluedDartCount {m : BMap} (e : WithHoles m.toRootedMap) : ℕ :=
  {d ∈ e.sides | m.edge d ∉ e.holes.flatten}.ncard

theorem gluedDartCount_eq_of_iso {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (he : EdgeReachable e)
    (hf : IsIso f e s) : gluedDartCount e = gluedDartCount s := by
  let V := valid_of_edgeReachable (perimeter_pos m) he
  apply Set.BijOn.ncard_eq (f := f)
  refine ⟨fun d hd => ⟨hf.bijOn.mapsTo hd.1, (T68.cross_allowed_iff hf V hd.1).mpr hd.2⟩,
    hf.bijOn.injOn.mono (fun _ hd => hd.1), ?_⟩
  intro d hd
  obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hd.1
  exact ⟨a, ⟨ha, (T68.cross_allowed_iff hf V ha).mp hd.2⟩, rfl⟩

theorem gluedDartCount_eq_ncard {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (h : Frontier e) :
    gluedDartCount e = {d | IsGlued e d}.ncard := by
  unfold gluedDartCount
  congr 1
  ext d
  exact ⟨fun hd => (isGlued_iff h hd.1).mpr hd.2, fun hd => ⟨hd.1, hd.2.2⟩⟩

private theorem gluedDartCount_start (m : BMap) :
    gluedDartCount (start m.toRootedMap) = 0 := by
  have he : {d ∈ (start m.toRootedMap).sides |
      m.edge d ∉ (start m.toRootedMap).holes.flatten} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun d hd => hd.2 ?_
    have h : m.leftFace d = m.externalFace := by simpa [WithHoles.sides, start] using hd.1
    simpa [start] using (boundary_mem (perimeter_pos m) (m.edge d)).mpr
      (by simpa only [m.edge_edge] using h)
  rw [gluedDartCount, he, Set.ncard_empty]

private theorem gluedDartCount_peel {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (he : EdgeReachable e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) :
    gluedDartCount (edgePeel e d) = gluedDartCount e + 2 := by
  have F := frontier_of_reachable (perimeter_pos m) he
  obtain ⟨c, hc, hdc⟩ := hd
  have hnew := F.peeled_glued ⟨c, hc, hdc⟩
  have hD : {a | IsGlued (edgePeel e d) a} = {a | IsGlued e a} ∪ {d, m.edge d} := by
    ext a
    constructor
    · intro ha
      rcases InfBoltzmann.glued_after_peel_cases F hc hdc ha with rfl | rfl | ha
      · exact Or.inr (mem_insert _ _)
      · exact Or.inr (mem_insert_of_mem _ (mem_singleton _))
      · exact Or.inl ha
    · rintro (ha | ha)
      · exact F.isGlued_peel d a ha
      · rcases (show a = d ∨ a = m.edge d from ha) with rfl | rfl
        · exact (isGlued_edge (F.peel ⟨c, hc, hdc⟩) _).mp hnew
        · exact hnew
  have hdis : Disjoint {a | IsGlued e a} ({d, m.edge d} : Set m.Dart) := by
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    rcases (show a = d ∨ a = m.edge d from hb) with rfl | rfl
    · exact ha.2.1 (List.mem_flatten.mpr ⟨c, hc, hdc⟩)
    · exact ha.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr ⟨c, hc, hdc⟩)
  rw [gluedDartCount_eq_ncard (F.peel ⟨c, hc, hdc⟩), gluedDartCount_eq_ncard F, hD,
    Set.ncard_union_eq hdis]
  simp [Set.ncard_insert_of_notMem, (m.edge_ne d).symm]

/-- At peeling count k, switch from A to by-layer peeling. -/
@[expose] noncomputable def resumeAt (A : EdgePeelingAlgorithm) (k : ℕ) : EdgePeelingAlgorithm where
  next m e := if gluedDartCount e < 2 * k then A.next m e else T68.layerAlgorithm.next m e
  mem_hole m e d hd := by
    split at hd
    · exact A.mem_hole m e d hd
    · exact T68.layerAlgorithm.mem_hole m e d hd
  next_eq m u e s f he hs hf := by
    rw [← gluedDartCount_eq_of_iso he hf]
    split_ifs
    · exact A.next_eq m u e s f he hs hf
    · exact T68.layerAlgorithm.next_eq m u e s f he hs hf

theorem gluedDartCount_explore_le (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart] (n : ℕ) :
    gluedDartCount (A.explore m n) ≤ 2 * n := by
  induction n with
  | zero => simp [EdgePeelingAlgorithm.explore, gluedDartCount_start]
  | succ n ih =>
    cases h : A.next m (A.explore m n) with
    | none =>
      simpa only [EdgePeelingAlgorithm.explore, h] using ih.trans (by omega : 2 * n ≤ 2 * (n + 1))
    | some d =>
      rw [EdgePeelingAlgorithm.explore, h,
        gluedDartCount_peel (explore_reachable A m n) (A.mem_hole m _ _ h)]
      omega

theorem gluedDartCount_explore_eq (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart] {n : ℕ}
    (h : ∀ i < n, A.next m (A.explore m i) ≠ none) :
    gluedDartCount (A.explore m n) = 2 * n := by
  induction n with
  | zero => simp [EdgePeelingAlgorithm.explore, gluedDartCount_start]
  | succ n ih =>
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (h n (Nat.lt_succ_self _))
    rw [EdgePeelingAlgorithm.explore, hd,
      gluedDartCount_peel (explore_reachable A m n) (A.mem_hole m _ _ hd),
      ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))]
    omega

/-- Resuming preserves the entire prefix and the stopped frontier. -/
theorem resumeAt_explore_prefix (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k n : ℕ} (h : n ≤ k) : (resumeAt A k).explore m n = A.explore m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : gluedDartCount (A.explore m n) < 2 * k := by
      have := gluedDartCount_explore_le A m n
      omega
    rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, ih (by omega)]
    simp [resumeAt, hlt]

/-- On the first-halt fibre the switch is active at the stopped frontier. -/
theorem resumeAt_next_of_firstHalt (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (h : ∀ i < k, A.next m (A.explore m i) ≠ none) :
    (resumeAt A k).next m ((resumeAt A k).explore m k) =
      T68.layerAlgorithm.next m (A.explore m k) := by
  rw [resumeAt_explore_prefix A m le_rfl]
  simp [resumeAt, gluedDartCount_explore_eq A m h]

/-- The switch remains in effect at every subsequent step on the
first-halt fibre. -/
theorem resumeAt_next_after (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k n : ℕ} (h : ∀ i < k, A.next m (A.explore m i) ≠ none) (hn : k ≤ n) :
    (resumeAt A k).next m ((resumeAt A k).explore m n) =
      T68.layerAlgorithm.next m ((resumeAt A k).explore m n) := by
  let B := resumeAt A k
  have hc : gluedDartCount (B.explore m k) ≤ gluedDartCount (B.explore m n) := by
    rw [gluedDartCount_eq_ncard (frontier_of_reachable (perimeter_pos m) (explore_reachable B m k)),
      gluedDartCount_eq_ncard (frontier_of_reachable (perimeter_pos m) (explore_reachable B m n))]
    exact Set.ncard_le_ncard (explore_isGlued_mono (perimeter_pos m) B hn)
  have he : gluedDartCount (B.explore m k) = 2 * k := by
    rw [resumeAt_explore_prefix A m le_rfl, gluedDartCount_explore_eq A m h]
  rw [he] at hc
  change (if gluedDartCount (B.explore m n) < 2 * k then _ else _) = _
  rw [ite_eq_right (not_lt_of_ge hc)]

end GrowthFragmentationMartingales.T68R
