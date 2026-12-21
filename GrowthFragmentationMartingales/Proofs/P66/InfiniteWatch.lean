/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCylinder
public import GrowthFragmentationMartingales.Proofs.T68.RealizeLetter
public import GrowthFragmentationMartingales.Proofs.P64.Limit
public import GrowthFragmentationMartingales.Proofs.P63.SideSectors

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- Each explored frontier has a finite representative of the same
perimeter on maps with finite approximants. -/
theorem exists_perimeter_class_explore_same (A : EdgePeelingAlgorithm)
    (u : BMap) (hu : HasFiniteApproximants u) {ℓ : ℕ} (hℓ : u.perimeter = 2 * ℓ) (j : ℕ) :
    ∃ x : allMapClasses ℓ, (A.explore (Quotient.out x.val) j).Same (A.explore u j) := by
  obtain ⟨v, hfin, f, hf⟩ := exists_finite_explore_same A u hu j
  let : Finite v.Dart := hfin
  have hp := (perimeter_eq_of_same_history A j ⟨f, hf⟩).trans hℓ
  let x : allMapClasses ℓ := ⟨Quotient.mk BMap.isoSetoid v,
    mem_iUnion.mpr ⟨Nat.card v.Vertex, v, ⟨hfin, hp, rfl⟩, rfl⟩⟩
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  have he : (Quotient.out x.val).Iso v := Quotient.exact (Quotient.out_eq x.val)
  have hs := explore_same_of_finiteIso A he j
  exact ⟨x, same_trans (valid_of_edgeReachable (perimeter_pos _) (explore_reachable A _ j))
    hs ⟨f, hf⟩⟩

/-- There are only finitely many faces outside a hole when every side
filling on the current frontier is finite. -/
theorem finite_compl_inside_of_finite_sides (A : EdgePeelingAlgorithm) (u : BMap)
    {j : ℕ} {c : List u.Dart} (hside : ∀ b ∈ (A.explore u j).holes, b ≠ c →
      (u.inside b).Finite) :
    (u.inside c)ᶜ.Finite := by
  have he (n : ℕ) : (A.explore u n).faces.Finite := by
    induction n with
    | zero => exact Set.finite_singleton _
    | succ n ih =>
      rw [EdgePeelingAlgorithm.explore]
      split
      · exact ih.insert _
      · exact ih
  let S := {b | b ∈ (A.explore u j).holes ∧ b ≠ c}
  have hS : S.Finite := (List.finite_toSet _).subset fun _ hb => hb.1
  apply ((he j).union (hS.biUnion fun b hb => hside b hb.1 hb.2)).subset
  intro F hF
  rcases face_covered (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)) F with
    h | ⟨b, hb, hi⟩
  · exact Or.inl h
  · have hbc : b ≠ c := fun he => hF (he ▸ hi)
    exact Or.inr (mem_iUnion₂.mpr ⟨b, ⟨hb, hbc⟩, hi⟩)

/-- An exhaustive algorithm must eventually peel a hole if the
complement of its interior is finite. Every peel while waiting glues a
new dart whose right face lies in that finite complement. -/
theorem exists_peel_on_hole_of_finite_compl (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {u : BMap} (hu : HasFiniteApproximants u) {s : ℕ} {c : List u.Dart}
    (hc : c ∈ (A.explore u s).holes) (hfinite : (u.inside c)ᶜ.Finite) :
    ∃ j, s ≤ j ∧ ∃ d ∈ c, A.next u (A.explore u j) = some d := by
  classical
  by_contra hn
  have hstay (n : ℕ) (hn' : s ≤ n) : c ∈ (A.explore u n).holes :=
    mem_holes_of_unpeeled A u hn' hc fun t ht _ d hd h => hn ⟨t, ht, d, hd, h⟩
  have hnext (n : ℕ) : ∃ d, A.next u (A.explore u (s + n)) = some d := by
    apply Option.ne_none_iff_exists'.mp
    apply hA u _ (explore_reachable A u _)
    intro he
    have H := hstay (s + n) (Nat.le_add_right ..)
    simp [he] at H
  choose d hd using hnext
  have hright (n : ℕ) : u.leftFace (u.edge (d n)) ∉ u.inside c := by
    obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu (s + n)
    let : Finite m.Dart := hm
    have hsep := explored_disjoint_inside A (s + n) ⟨f, hf⟩ hu (hstay _ (Nat.le_add_right ..))
    obtain ⟨b, hb, hdb⟩ := A.mem_hole u _ (d n) (hd n)
    have hside := (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u _))
      |>.right_side b hb (d n) hdb
    exact disjoint_left.mp hsep hside
  have hnot (n : ℕ) : ¬ IsGlued (A.explore u (s + n)) (u.edge (d n)) := by
    obtain ⟨b, hb, hdb⟩ := A.mem_hole u _ (d n) (hd n)
    exact fun hg => hg.2.2 (by rw [u.edge_edge]; exact List.mem_flatten.mpr ⟨b, hb, hdb⟩)
  have hmono : Monotone (fun n => IsGlued (A.explore u (s + n))) := by
    apply monotone_nat_of_le_succ
    intro n
    exact (explore_glued_step A hu (s + n) (hd n)).1
  have hinj : Function.Injective d := by
    intro a b hab
    rcases lt_trichotomy a b with hl | he | hr
    · exact (hnot b (hab ▸ hmono (Nat.succ_le_of_lt hl) _
        (explore_glued_step A hu (s + a) (hd a)).2)).elim
    · exact he
    · exact (hnot a (hab.symm ▸ hmono (Nat.succ_le_of_lt hr) _
        (explore_glued_step A hu (s + b) (hd b)).2)).elim
  have hD : ((fun a => u.leftFace (u.edge a)) ⁻¹' (u.inside c)ᶜ).Finite := by
    have hf := hfinite.preimage' (f := u.leftFace) fun F _ => finite_face_fiber u F
    change (u.edge ⁻¹' (u.leftFace ⁻¹' (u.inside c)ᶜ)).Finite
    exact hf.preimage u.edge.injective.injOn
  let f (n : ℕ) : {a | u.leftFace (u.edge a) ∉ u.inside c} := ⟨d n, hright n⟩
  let : Finite {a | u.leftFace (u.edge a) ∉ u.inside c} := hD
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  let : Finite ℕ := Finite.of_injective f hf
  exact _root_.not_finite ℕ

/-- The infinite Boltzmann root perimeter is the prescribed one. -/
theorem ae_perimeter_infiniteBoltzmann {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, u.perimeter = 2 * ℓ := by
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) :=
    GrowthFragmentationMartingales.P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  obtain ⟨m, hm, hp⟩ :=
    (GrowthFragmentationMartingales.P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).exists
  let : Finite m.Dart := hm
  let E := {u | (A.explore m 0).Same (A.explore u 0)}
  obtain ⟨R, hR⟩ := exploreEvent_ball_invariant A m 0
  have hmE : MeasurableSet E := measurableSet_of_ball_invariant R hR
  let : IsProbabilityMeasure μ := hμ.1
  have hμE : μ E = 1 := by
    have H := infiniteBoltzmann_explore hq A 0 ℓ hp hμ
    change μ E = _ at H
    have he : boltzmannLaw q ℓ E = 1 := cylinderMass_zero hq A hp
    rw [H, he, mul_one]
    have hn : fUp q γ ℓ ≠ 0 := (fUp_positive hq hℓ).ne'
    have hlen : m.boundary.length / 2 = ℓ := by rw [length_boundary, hp]; omega
    simp [EdgePeelingAlgorithm.explore, WithHoles.start, hlen, hn]
    change (Finset.univ : Finset (Fin 1)).card = 1
    simp
  have hE : ∀ᵐ u ∂μ, u ∈ E := (mem_ae_iff_prob_eq_one hmE).mpr hμE
  exact hE.mono
    fun u hu => (perimeter_eq_of_same_history A 0 hu).symm.trans hp

/-- Almost surely, every exploration frontier of an infinite Boltzmann
map has exactly one infinite filling. -/
theorem ae_infinite_hole_and_finite_sides {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, ∀ j, ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
      ∀ b ∈ (A.explore u j).holes, b ≠ c → (u.inside b).Finite := by
  apply ae_all_iff.mpr
  intro j
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  have hc (x : allMapClasses ℓ) := allMapClasses_out_finite x
  have hh (x : allMapClasses ℓ) :
      ∀ᵐ u ∂μ, (A.explore (Quotient.out x.val) j).Same (A.explore u j) →
        ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
          ∀ b ∈ (A.explore u j).holes, b ≠ c → (u.inside b).Finite := by
    let m := Quotient.out x.val
    let : Finite m.Dart := hc x
    obtain ⟨n, hn⟩ := mem_iUnion.mp x.property
    have hp : m.perimeter = 2 * ℓ := (P61.mapClass_out_constraints (⟨x.val, hn⟩ : mapClasses ℓ n)).2.1
    by_cases h : (A.explore m j).holes = []
    · have hnull := infiniteBoltzmann_explore_no_holes hμ A m j h
      have hn : ∀ᵐ u ∂μ, u ∉ {u | (A.explore m j).Same (A.explore u j)} := by
        apply ae_iff.mpr
        simpa using hnull
      exact hn.mono fun _ hana hs => (hana hs).elim
    · have hpos : 0 < (A.explore m j).holes.length := List.length_pos_iff.mpr h
      filter_upwards [ae_sideSector_cover A j hq ℓ hp hμ ⟨0, hpos⟩] with u hu hs
      obtain ⟨⟨i, z⟩, hz⟩ := mem_iUnion.mp ((Iff.of_eq hu).mpr hs)
      let c := matchingHole A j hs i
      refine ⟨c, matchingHole_mem A j hs i, ?_, ?_⟩
      · exact sideSector_marked_infinite A j i hz c (matchingHole_lookup A j hs i)
      · intro b hb hne
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hb
        let r' : Fin (A.explore m j).holes.length :=
          ⟨r.val, (same_hole_count hs).symm ▸ r.isLt⟩
        have hlookup : (A.explore u j).holes[r'.val]? = some b :=
          (List.getElem?_eq_getElem r.isLt).trans (congrArg some hr)
        have hr' : r' ≠ i := by
          intro he
          rw [he, matchingHole_lookup A j hs i] at hlookup
          exact hne (Option.some.inj hlookup.symm)
        exact sideSector_side_finite A j i r' hr' hz b hlookup
  filter_upwards [ae_all_iff.mpr hh, ae_hasFiniteApproximants hμ, ae_perimeter_infiniteBoltzmann hq A hℓ hμ]
    with u hhu hau hpu
  obtain ⟨x, hx⟩ := exists_perimeter_class_explore_same A u hau hpu j
  exact hhu x hx

end GrowthFragmentationMartingales.P66
