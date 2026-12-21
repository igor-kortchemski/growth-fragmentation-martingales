/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.BallTransfer
public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality

@[expose] public section

open Set MeasureTheory Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- At every radius the rooted ball is realized by some finite bipartite map. -/
def HasFiniteApproximants (u : BMap) : Prop :=
  ∀ r : ℕ, ∃ v : BMap, Finite v.Dart ∧ u.toRootedMap.AgreeUpTo r v.toRootedMap

theorem finite_hasFiniteApproximants (u : BMap) [Finite u.Dart] : HasFiniteApproximants u :=
  fun r => ⟨u, inferInstance, (agreeUpTo_equivalence r).refl _⟩

/-- Every local limit of size-conditioned Boltzmann laws has finite
bipartite representatives of all its balls almost surely. -/
theorem ae_hasFiniteApproximants {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) : ∀ᵐ u ∂μ, HasFiniteApproximants u := by
  apply ae_all_iff.mpr
  intro r
  let S : Set BMap := {u | ∃ v : BMap, Finite v.Dart ∧ u.toRootedMap.AgreeUpTo r v.toRootedMap}
  have hi (u v : BMap) (h : u.toRootedMap.AgreeUpTo r v.toRootedMap) :
      u ∈ S ↔ v ∈ S := by
    constructor
    · rintro ⟨w, hw, huw⟩
      exact ⟨w, hw, (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm h) huw⟩
    · rintro ⟨w, hw, hvw⟩
      exact ⟨w, hw, (agreeUpTo_equivalence r).trans h hvw⟩
  have ht := tendsto_boltzmannSized_of_ball_invariant hμ r
    (S := Sᶜ) (fun u v h => (hi u v h).not)
  have hz (N : ℕ) : boltzmannSized q ℓ N Sᶜ = 0 := by
    have H : FiniteIsoInvariant Sᶜ := by
      intro u v _ huv
      obtain ⟨F⟩ := nonempty_mapIso huv
      exact (hi u v ((F.agreeUpTo_right u.toRootedMap r).mp ((agreeUpTo_equivalence r).refl _))).not
    rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N H]
    have hz' : (∑' x : {x : mapClasses ℓ N // Quotient.out x.val ∈ Sᶜ},
        (Quotient.out x.val.val).weight q) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro x
      let u := Quotient.out x.val.val
      let : Finite u.Dart := (P61.mapClass_out_constraints x.val).1
      exact (x.property (finite_hasFiniteApproximants u r)).elim
    rw [hz', ENNReal.zero_div]
  have hzero : μ Sᶜ = 0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun N => (hz N).symm))
  exact ae_iff.mpr hzero

/-- A dart path witnessing membership of an interior uses only a finite
ball. Every larger ball isomorphism transports that witness. -/
theorem inside_eventually_maps {u : BMap} {c : List u.Dart} {d : u.Dart}
    (hd : u.leftFace d ∈ u.inside c) :
    ∃ R : ℕ, ∀ {r : ℕ}, R ≤ r → ∀ {v : BMap} (F : BallIso r u.toRootedMap v.toRootedMap),
      v.leftFace (F.darts d) ∈ v.inside (c.map F.darts) := by
  let T := u.toRootedMap
  let P (a : T.Dart) : T.Face := T.leftFace a
  let nearAt (a : T.Dart) := T.graph.dist (T.origin T.root) (T.origin a)
  let C := (c.toFinset.sup nearAt) + 1
  have hbound {a : T.Dart} (ha : a ∈ c) : a ∈ near T (C - 1) := by
    change nearAt a ≤ c.toFinset.sup nearAt + 1 - 1
    rw [Nat.add_sub_cancel]
    exact Finset.le_sup (f := nearAt) (List.mem_toFinset.mpr ha)
  have hcmp {r : ℕ} (hr : C ≤ r) {v : BMap} (F : BallIso r T v.toRootedMap)
      {a : T.Dart} (ha : a ∈ near T r) :
      F.darts a ∈ c.map F.darts ↔ a ∈ c := by
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact F.bij.injOn (near_mono (by omega) (hbound hb)) ha he ▸ hb
    · exact fun hm => List.mem_map.mpr ⟨a, hm, rfl⟩
  have hface {a b : T.Dart} (hab : P a = P b) :
      ∃ s : ℕ, ∀ {r : ℕ}, s ≤ r → ∀ {v : BMap} (F : BallIso r T v.toRootedMap),
        v.leftFace (F.darts a) = v.leftFace (F.darts b) := by
    obtain ⟨n, _, hn⟩ := exists_face_pow (m := u) hab.symm
    change (T.face ^ n) a = b at hn
    have H (k : ℕ) : ∃ s : ℕ, ∀ {r : ℕ}, s ≤ r → ∀ {v : BMap} (F : BallIso r T v.toRootedMap),
        F.darts ((T.face ^ k) a) = (v.face ^ k) (F.darts a) := by
      induction k with
      | zero => exact ⟨0, fun {_} _ {_} _ => rfl⟩
      | succ k ih =>
        obtain ⟨s, hs⟩ := ih
        let z := (T.face ^ k) a
        refine ⟨max s (nearAt z + 1), fun {r} hr {v} F => ?_⟩
        have hz : z ∈ near T (nearAt z) := show nearAt z ≤ nearAt z from le_rfl
        have hz' : z ∈ near T r := near_mono (by omega) hz
        have he : T.edge z ∈ near T r := near_mono ((le_max_right s _).trans hr) (edge_near_succ hz)
        have hw : F.darts (T.face z) = v.face (F.darts z) := by
          change F.darts (T.vertex (T.edge z)) = v.vertex (v.edge (F.darts z))
          rw [F.vertex _ he, Proposition3Infinite.edge_map F hz' he]
        rw [pow_succ', pow_succ' v.face, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rw [hw, hs ((le_max_left s _).trans hr) F]
    obtain ⟨s, hs⟩ := H n
    refine ⟨s, fun {r} hr {v} F => ?_⟩
    have hh := hs hr F
    rw [hn] at hh
    exact (Quotient.sound (show v.face.SameCycle (F.darts a) (F.darts b) from
      ⟨n, by rw [zpow_natCast, hh]⟩))
  obtain ⟨a, ha, he, hpath⟩ := hd
  let Rel : T.Face → T.Face → Prop := fun X Y =>
    ∃ b, P b = X ∧ P (T.edge b) = Y ∧ b ∉ c ∧ T.edge b ∉ c
  have H (X : T.Face) (p : Relation.ReflTransGen Rel (P a) X) :
      ∀ b : T.Dart, P b = X →
      ∃ R : ℕ, ∀ {r : ℕ}, R ≤ r → ∀ {v : BMap} (F : BallIso r T v.toRootedMap),
        v.leftFace (F.darts b) ∈ v.inside (c.map F.darts) := by
    induction p with
    | refl =>
      intro b hb
      obtain ⟨s, hs⟩ := hface hb
      refine ⟨max C s, fun {r} hr {v} F => ?_⟩
      have hC := (le_max_left C s).trans hr
      have ha' := hbound ha
      have hCpos : 0 < C := Nat.succ_pos _
      have hCr : C - 1 + 1 ≤ r := by omega
      have har : a ∈ near T r := near_mono ((Nat.sub_le C 1).trans hC) ha'
      have hea : T.edge a ∈ near T r := near_mono hCr (edge_near_succ ha')
      rw [hs ((le_max_right C s).trans hr) F]
      refine leftFace_mem_inside (List.mem_map.mpr ⟨a, ha, rfl⟩) ?_
      rw [← Proposition3Infinite.edge_map F har hea, hcmp hC F hea]
      exact he
    | @tail X Y p hstep ih =>
      obtain ⟨a', ha', ha'', h1, h2⟩ := hstep
      intro b hb
      obtain ⟨s, hs⟩ := ih a' ha'
      obtain ⟨t, ht⟩ := hface (hb.trans ha''.symm)
      refine ⟨max (max C s) (max t (nearAt a' + 1)), fun {r} hr {v} F => ?_⟩
      have hCs := (le_max_left (max C s) _).trans hr
      have hta := (le_max_right (max C s) _).trans hr
      have haNear : a' ∈ near T (nearAt a') := show nearAt a' ≤ nearAt a' from le_rfl
      have hea := near_mono ((le_max_right t _).trans hta) (edge_near_succ haNear)
      have har : a' ∈ near T r := near_mono ((Nat.le_succ _).trans ((le_max_right t _).trans hta)) haNear
      rw [ht ((le_max_left t _).trans hta) F, Proposition3Infinite.edge_map F har hea]
      apply leftFace_edge_mem_inside (hs ((le_max_right C s).trans hCs) F)
      · exact (hcmp ((le_max_left C s).trans hCs) F har).not.mpr h1
      · rw [← Proposition3Infinite.edge_map F har hea]
        exact (hcmp ((le_max_left C s).trans hCs) F hea).not.mpr h2
  exact H _ hpath d rfl

end GrowthFragmentationMartingales.P63
