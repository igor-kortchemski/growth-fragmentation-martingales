/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Replay
public import GrowthFragmentationMartingales.Proofs.P63.FiniteLaw
public import GrowthFragmentationMartingales.Proofs.P61.FiniteBipartite

@[expose] public section

open MeasureTheory Set BGW.RandomMaps PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.Counting PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- The finite Boltzmann laws only require invariance under relabeling on
the finite maps charged by their summands. -/
def FiniteIsoInvariant (S : Set BMap) : Prop :=
  ∀ ⦃m u : BMap⦄, Finite m.Dart → m.Iso u → (m ∈ S ↔ u ∈ S)

theorem allMapClasses_out_finite {ℓ : ℕ} (x : allMapClasses ℓ) :
    Finite (Quotient.out x.val).Dart := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.property
  exact (P61.mapClass_out_constraints ⟨x.val, hn⟩).1

/-- The finite Boltzmann support is countable via finite labelled rotation systems. -/
theorem countable_allMapClasses (ℓ : ℕ) : Countable (allMapClasses ℓ) := by
  let : ∀ k : ℕ, Finite (RawOrientedRootedMap k) := fun k =>
    Finite.of_injective (fun r => (r.rotation.edge, r.rotation.vertex, r.rootDart)) (by
      rintro ⟨⟨a, v, _, _, _, _, _⟩, r⟩ ⟨⟨a', v', _, _, _, _, _⟩, r'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
  let F (a : Σ k : ℕ, RawOrientedRootedMap k) :=
    Quotient.mk BMap.isoSetoid (P61.ofRawBipartite a.2)
  have hc : (range F).Countable := countable_range F
  have hs : allMapClasses ℓ ⊆ range F := by
    intro x hx
    let m := Quotient.out x
    have : Finite m.Dart := allMapClasses_out_finite ⟨x, hx⟩
    obtain ⟨r, hr⟩ := P61.finiteBMap_raw m
    exact ⟨⟨_, r⟩, (Quotient.sound hr).symm.trans (Quotient.out_eq x)⟩
  exact (hc.mono hs).to_subtype

/-- A finite rooted isomorphism class is determined by one local ball. -/
theorem finiteIsoClass_eq_cylinder (m : BMap) [Finite m.Dart] :
    ∃ r : ℕ, {u : BMap | m.Iso u} =
      {u : BMap | RootedMap.AgreeUpTo r m.toRootedMap u.toRootedMap} := by
  obtain ⟨r, hr⟩ := exists_full_radius m.toRootedMap
  refine ⟨r, ?_⟩
  ext u
  constructor
  · rintro ⟨f, hroot, hf⟩
    let F : MapIso m.toRootedMap u.toRootedMap :=
      ⟨f, hroot, fun d => (hf d).1, fun d => (hf d).2⟩
    exact (F.agreeUpTo_right _ _).mp (agreeUpTo_self _ _)
  · intro hu
    obtain ⟨F⟩ := mapIso_of_agreeUpTo hr hu
    exact ⟨F.darts, F.root, fun d => ⟨F.edge d, F.vertex d⟩⟩

/-- Each finite rooted isomorphism class is a measurable cylinder. -/
theorem measurable_finiteIsoClass (m : BMap) [Finite m.Dart] :
    MeasurableSet {u : BMap | m.Iso u} := by
  obtain ⟨r, he⟩ := finiteIsoClass_eq_cylinder m
  rw [he]
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨r, m, rfl⟩

/-- A finite Dirac summand evaluates an invariant event by membership, with
no global measurability premise on the event. -/
theorem dirac_finiteIsoInvariant {S : Set BMap} (hS : FiniteIsoInvariant S)
    (m : BMap) [Finite m.Dart] :
    Measure.dirac m S = if m ∈ S then 1 else 0 := by
  by_cases hm : m ∈ S
  · rw [ite_eq_left hm, Measure.dirac_apply_of_mem hm]
  · rw [ite_eq_right hm]
    have hsub : S ⊆ {u : BMap | m.Iso u}ᶜ := by
      intro u hu hi
      exact hm ((hS ‹Finite m.Dart› hi).mpr hu)
    have hnull : Measure.dirac m ({u : BMap | m.Iso u}ᶜ) = 0 := by
      rw [Measure.dirac_apply' _ (measurable_finiteIsoClass m).compl]
      exact indicator_of_notMem (by
        intro he
        exact he ⟨Equiv.refl _, rfl, fun _ => ⟨rfl, rfl⟩⟩) _
    exact measure_mono_null hsub hnull

/-- A finite Boltzmann event can be summed over its classes as soon as its
membership on the finite support is invariant under isomorphism. -/
theorem boltzmannLaw_apply_finiteIsoInvariant (q : ℕ → ℝ≥0) (ℓ : ℕ) {S : Set BMap}
    (hS : FiniteIsoInvariant S) :
    boltzmannLaw q ℓ S =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        (Quotient.out x.val.val).weight q) / partWfull q ℓ := by
  have := countable_allMapClasses ℓ
  rw [boltzmannLaw, Measure.sum_apply_of_countable, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let T : Set (allMapClasses ℓ) := {x | Quotient.out x.val ∈ S}
  let w (x : allMapClasses ℓ) := (Quotient.out x.val).weight q * (partWfull q ℓ)⁻¹
  calc
    _ = ∑' x : allMapClasses ℓ, T.indicator w x := by
      apply tsum_congr
      intro x
      have := allMapClasses_out_finite x
      rw [Measure.smul_apply, dirac_finiteIsoInvariant hS _, smul_eq_mul, div_eq_mul_inv]
      by_cases hx : Quotient.out x.val ∈ S <;> simp [hx, T, w]
    _ = ∑' x : T, w x.val := (tsum_subtype T w).symm

/-- Replay shows that a finite source map's exploration is invariant under
a rooted map isomorphism. -/
theorem explore_same_of_finiteIso (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart]
    (he : m.Iso u) (n : ℕ) : (A.explore m n).Same (A.explore u n) := by
  obtain ⟨f, hroot, hf⟩ := he
  let F : MapIso m.toRootedMap u.toRootedMap :=
    ⟨f, hroot, fun d => (hf d).1, fun d => (hf d).2⟩
  have hEmbedding : SideEmbedding (A.explore m n) f :=
    ⟨f.injective.injOn, ((hf m.root).1).trans (congrArg u.edge hroot),
      fun d _ => F.face d, fun d _ => (hf d).1⟩
  have hp := perimeter_pos m
  rw [replay_image A hp hEmbedding n le_rfl]
  exact ⟨f, hEmbedding.image_iso subset_rfl le_rfl
    (frontier_of_reachable hp (explore_reachable A m n))⟩

/-- The exploration event is invariant under relabeling on the finite support. -/
theorem exploreEvent_finiteIsoInvariant (A : EdgePeelingAlgorithm)
    (m₀ : BMap) (n : ℕ) :
    FiniteIsoInvariant {m | (A.explore m₀ n).Same (A.explore m n)} := by
  intro m u hm he
  have hr := explore_same_of_finiteIso A he n
  have hv (m : BMap) := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
  exact ⟨fun hm => same_trans (hv m₀) hm hr,
    fun hu => same_trans (hv m₀) hu (same_symm (hv m) (hv u) hr)⟩

/-- For the finite law, the weight-preserving class equivalence suffices to
obtain eq:peellaw1 on the exploration event. -/
theorem boltzmannLaw_explore_of_fillingEquiv (q : ℕ → ℝ≥0) (A : EdgePeelingAlgorithm)
    (m₀ : BMap) (ℓ n k : ℕ) (L : Fin k → ℕ) (hL : ∀ i, 0 < L i) (w₀ : ℝ≥0∞)
    (E : {x : allMapClasses ℓ // (A.explore m₀ n).Same (A.explore (Quotient.out x.val) n)} ≃
      ((i : Fin k) → allMapClasses (L i)))
    (hw : ∀ x, (Quotient.out x.val.val).weight q =
      w₀ * ∏ i, (Quotient.out ((E x) i).val).weight q) :
    boltzmannLaw q ℓ {m | (A.explore m₀ n).Same (A.explore m n)} =
      w₀ / partWfull q ℓ * ∏ i, partWfull q (L i) := by
  rw [boltzmannLaw_apply_finiteIsoInvariant q ℓ (exploreEvent_finiteIsoInvariant A m₀ n)]
  exact normalized_weight_of_fillingEquiv q L hL w₀ E hw


private theorem faces_eq_univ_of_no_holes {m : BMap} {e : WithHoles m.toRootedMap}
    (h : Valid e) (he : e.holes = []) : e.faces = univ := by
  apply Set.eq_univ_of_forall
  intro F
  rcases face_covered h F with hF | ⟨c, hc, _⟩
  · exact hF
  · simp [he] at hc

/-- If the reference exploration has no holes, its fibre is its single
rooted isomorphism class. -/
theorem explore_same_iff_iso_of_no_holes (A : EdgePeelingAlgorithm)
    {m u : BMap} [Finite m.Dart] (n : ℕ) (he : (A.explore m n).holes = []) :
    (A.explore m n).Same (A.explore u n) ↔ m.Iso u := by
  refine ⟨?_, fun hi => explore_same_of_finiteIso A hi n⟩
  rintro ⟨f, hf⟩
  have he' : (A.explore u n).holes = [] := by rw [hf.holes, he, List.map_nil]
  have h₁ := faces_eq_univ_of_no_holes
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)) he
  have h₂ := faces_eq_univ_of_no_holes
    (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)) he'
  have hs₁ : (A.explore m n).sides = Set.univ := by
    change RootedMap.leftFace ⁻¹' (A.explore m n).faces = _
    rw [h₁, Set.preimage_univ]
  have hs₂ : (A.explore u n).sides = Set.univ := by
    change RootedMap.leftFace ⁻¹' (A.explore u n).faces = _
    rw [h₂, Set.preimage_univ]
  have hbij := hf.bijOn
  rw [hs₁, hs₂, Set.bijOn_univ] at hbij
  have hface (d : m.Dart) : f (m.face d) = u.face (f d) :=
    hf.face d (hs₁.symm ▸ Set.mem_univ _)
  have hedge (d : m.Dart) : f (m.edge d) = u.edge (f d) :=
    hf.edge d (hs₁.symm ▸ Set.mem_univ _) (fun c hc => by simp [he] at hc)
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
  · change f m.root = u.root
    rw [← m.edge_edge m.root, hedge, hf.root, u.edge_edge]
  · intro d
    refine ⟨hedge d, ?_⟩
    have hh := hface (m.edge d)
    rw [hedge] at hh
    change f (m.vertex (m.edge (m.edge d))) = u.vertex (u.edge (u.edge (f d))) at hh
    change f (m.vertex d) = u.vertex (f d)
    simpa only [m.edge_edge, u.edge_edge] using hh

/-- The unpointed probability formula of eq:peellaw1 for a completed
exploration, where the empty product equals one. -/
theorem boltzmannLaw_explore_no_holes (q : ℕ → ℝ≥0) (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] (ℓ n : ℕ) (hp : m.perimeter = 2 * ℓ)
    (he : (A.explore m n).holes = []) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} =
      tildeWeight q (A.explore m n) / partWfull q ℓ := by
  let S : Set BMap := {u | (A.explore m n).Same (A.explore u n)}
  have hS (u : BMap) : u ∈ S ↔ m.Iso u := explore_same_iff_iso_of_no_holes A n he
  let a : allMapClasses ℓ :=
    ⟨Quotient.mk BMap.isoSetoid m, mem_iUnion.mpr ⟨Nat.card m.Vertex,
      m, ⟨inferInstance, hp, rfl⟩, rfl⟩⟩
  have ha : (Quotient.out a.val) ∈ S := (hS _).mpr (Quotient.exact (Quotient.out_eq a.val).symm)
  let a' : {x : allMapClasses ℓ // Quotient.out x.val ∈ S} := ⟨a, ha⟩
  have : Subsingleton {x : allMapClasses ℓ // Quotient.out x.val ∈ S} := by
    refine ⟨fun x y => ?_⟩
    have hq (z : {x : allMapClasses ℓ // Quotient.out x.val ∈ S}) : a.val = z.val.val :=
      (Quotient.sound ((hS _).mp z.property)).trans (Quotient.out_eq _)
    exact Subtype.ext (Subtype.ext ((hq x).symm.trans (hq y)))
  have : Unique {x : allMapClasses ℓ // Quotient.out x.val ∈ S} := uniqueOfSubsingleton a'
  have hsum : (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
      (Quotient.out x.val.val).weight q) = (Quotient.out a.val).weight q := by
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [show (default : {x : allMapClasses ℓ // Quotient.out x.val ∈ S}) = a' from
      Subsingleton.elim _ _]
  change boltzmannLaw q ℓ S = _
  rw [boltzmannLaw_apply_finiteIsoInvariant q ℓ (exploreEvent_finiteIsoInvariant A m n), hsum]
  rw [← P61.weight_eq_of_iso q ((hS _).mp ha)]
  have he' := faces_eq_univ_of_no_holes
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)) he
  simp only [tildeWeight, BMap.weight, he', Set.mem_univ, true_and]


end GrowthFragmentationMartingales.P63
