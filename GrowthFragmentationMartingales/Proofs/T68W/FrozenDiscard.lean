/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.NestedHoles
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenLabels

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- The two defining equations for the inherited tags, specialized to the
full layer algorithm. These equations are the interface with the tagged run. -/
structure FrozenAncestryEquations (m : BMap) (cutoff : ℕ) : Prop where
  zero : frozenAncestry layerAlgorithm m cutoff 0 =
    [(m.boundary, decide (m.boundary.length / 2 ≤ cutoff))]
  succ (n : ℕ) :
    frozenAncestry layerAlgorithm m cutoff (n + 1) =
      let e := layerAlgorithm.explore m n
      match layerAlgorithm.next m e with
      | none => frozenAncestry layerAlgorithm m cutoff n
      | some d => (frozenAncestry layerAlgorithm m cutoff n).flatMap fun (c, tag) =>
          if d ∈ c then
            (peelHole e.faces d (after d c)).map fun b =>
              (b, tag || decide (b.length / 2 ≤ cutoff))
          else [(c, tag)]

/-- Constructor for the geometric discard predicate. -/
@[expose] def InCutHoleIntro (m : BMap) : Prop :=
  ∀ (e : WithHoles m.toRootedMap) (D : Set m.Dart),
    (∃ c ∈ e.holes, ∀ d ∈ D, holeRegion c d) → InCutHole e D

/-- A finite certificate obtained by reading a halted cutoff run backwards.
Each uncut hole has the unique local rewrite and certificates for its daughters. -/
private inductive CutoffPlan {m : BMap} (cutoff : ℕ) (halt : WithHoles m.toRootedMap) :
    List m.Dart → Prop
  | leaf {c} (hs : c.length / 2 ≤ cutoff) (hc : c ∈ halt.holes) : CutoffPlan cutoff halt c
  | step {c d} (hs : cutoff < c.length / 2) (hd : localDart m c = some d)
      (hg : IsGlued halt (m.edge d))
      (children : ∀ b ∈ localDaughters m c d, CutoffPlan cutoff halt b) :
      CutoffPlan cutoff halt c

private theorem cutoffPlan_of_firstHalt {m : BMap} [Finite m.Dart] {cutoff k : ℕ}
    (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k) :
    CutoffPlan cutoff ((cutoffLayerAlgorithm cutoff).explore m k) m.boundary := by
  let C := cutoffLayerAlgorithm cutoff
  let P (n : ℕ) := ∀ c ∈ (C.explore m n).holes, CutoffPlan cutoff (C.explore m k) c
  have H (n : ℕ) (hn : n ≤ k) : P n := by
    induction hn using Nat.decreasingInduction with
    | self =>
      intro c hc
      exact .leaf ((cutoffLayerAlgorithm_none_iff (explore_reachable C m k) cutoff).mp hk.1 c hc) hc
    | of_succ n hn ih =>
      intro c hc
      let e := C.explore m n
      obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (hk.2 n hn)
      have hd' : C.next m e = some d := hd
      have he : C.explore m (n + 1) = edgePeel e d := by
        rw [EdgePeelingAlgorithm.explore, hd']
      let F := frontier_of_reachable (perimeter_pos m) (explore_reachable C m n)
      by_cases hdc : d ∈ c
      · obtain ⟨hs,hl⟩ := localDart_of_cutoffLayerAlgorithm cutoff n hd hc hdc
        have hg : IsGlued (C.explore m (n + 1)) (m.edge d) := by
          rw [he]
          exact F.peeled_glued ⟨c,hc,hdc⟩
        refine .step hs hl (explore_isGlued_mono (perimeter_pos m) C hn _ hg) ?_
        intro b hb
        apply ih b
        rw [he]
        exact List.mem_flatMap.mpr ⟨c,hc,by
          rw [ite_eq_left hdc, ← localDaughters_eq F hc hdc]
          exact hb⟩
      · apply ih c
        rw [he]
        exact List.mem_flatMap.mpr ⟨c,hc,by simp [hdc]⟩
  exact H 0 (Nat.zero_le k) m.boundary (by simp [EdgePeelingAlgorithm.explore, WithHoles.start])

private def WithinHole {m : BMap} (halt : WithHoles m.toRootedMap) (c : List m.Dart) : Prop :=
  ∃ a ∈ halt.holes, m.inside c ⊆ m.inside a ∧ ∀ d ∈ c, holeRegion a d

private theorem CutoffPlan.withinHole {m : BMap} {cutoff : ℕ} {halt : WithHoles m.toRootedMap}
    {c : List m.Dart} (P : CutoffPlan cutoff halt c) (hs : c.length / 2 ≤ cutoff) :
    WithinHole halt c := by
  cases P with
  | leaf _ hc => exact ⟨c,hc,Subset.rfl,fun _ hd => Or.inl hd⟩
  | step hlarge => exact (Nat.not_lt_of_ge hs hlarge).elim

private theorem WithinHole.child {m : BMap} {halt : WithHoles m.toRootedMap} {c b : List m.Dart}
    (H : WithinHole halt c) (hinside : m.inside b ⊆ m.inside c)
    (hside : ∀ a ∈ b, holeRegion c a) : WithinHole halt b := by
  obtain ⟨a,ha,hi,hd⟩ := H
  refine ⟨a,ha,hinside.trans hi,?_⟩
  intro d hb
  rcases hside d hb with h | h | h
  · exact hd d h
  · simpa only [m.edge_edge] using holeRegion_edge (hd _ h)
  · exact Or.inr (Or.inr (hi h))

private theorem frozenAncestry_plan_or_within {m : BMap} [Finite m.Dart] {cutoff k : ℕ}
    (hrec : FrozenAncestryEquations m cutoff)
    (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k) (n : ℕ) :
    ∀ a ∈ frozenAncestry layerAlgorithm m cutoff n,
      if a.2 then WithinHole ((cutoffLayerAlgorithm cutoff).explore m k) a.1
      else CutoffPlan cutoff ((cutoffLayerAlgorithm cutoff).explore m k) a.1 := by
  let halt := (cutoffLayerAlgorithm cutoff).explore m k
  induction n with
  | zero =>
    intro a ha
    rw [hrec.zero,List.mem_singleton] at ha
    subst a
    have H := cutoffPlan_of_firstHalt hk
    by_cases h : m.boundary.length / 2 ≤ cutoff
    · simpa [h] using H.withinHole h
    · simpa [h] using H
  | succ n ih =>
    intro a ha
    cases hd : layerAlgorithm.next m (layerAlgorithm.explore m n) with
    | none =>
      simp only [hrec.succ,hd] at ha
      exact ih a ha
    | some d =>
      simp only [hrec.succ,hd] at ha
      obtain ⟨⟨c,tag⟩,hc,ha⟩ := List.mem_flatMap.mp ha
      by_cases hdc : d ∈ c
      · simp only [ite_eq_left hdc] at ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        have hc' : c ∈ (layerAlgorithm.explore m n).holes := by
          rw [← frozenAncestry_map_fst layerAlgorithm m cutoff n]
          exact List.mem_map_of_mem hc
        let F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
        have H := ih (c,tag) hc
        cases tag with
        | false =>
          have P : CutoffPlan cutoff halt c := by simpa [halt] using H
          cases P with
          | leaf hs _ =>
            have ht := frozenAncestry_mark_of_small layerAlgorithm m cutoff n (c,false) hc hs
            exact Bool.noConfusion ht
          | step _ hl _ children =>
            have he := Option.some.inj (hl.symm.trans (localDart_of_layerAlgorithm n hd hc' hdc))
            subst d
            have Q := children b (by rwa [localDaughters_eq F hc' hdc])
            by_cases hs : b.length / 2 ≤ cutoff
            · simpa [hs,halt] using Q.withinHole hs
            · simpa [hs,halt] using Q
        | true =>
          have H' : WithinHole halt c := by simpa [halt] using H
          obtain ⟨hi,hs⟩ := localDaughters_nested F hc' hdc hb
          simpa [halt] using H'.child hi hs
      · simp only [ite_eq_right hdc,List.mem_singleton] at ha
        subst a
        exact ih (c,tag) hc

/-- For every frontier of the full by-layer exploration, being contained
in a halted cutoff hole is exactly the inherited frozen-ancestry tag. -/
theorem inCutHole_iff_frozenAncestry {m : BMap} [Finite m.Dart] {cutoff k n : ℕ}
    (hrec : FrozenAncestryEquations m cutoff) (hintro : InCutHoleIntro m)
    (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k)
    {c : List m.Dart} {tag : Bool} (hc : (c, tag) ∈ frozenAncestry layerAlgorithm m cutoff n) :
    InCutHole ((cutoffLayerAlgorithm cutoff).explore m k) {d | d ∈ c} ↔ tag = true := by
  let halt := (cutoffLayerAlgorithm cutoff).explore m k
  have H := frozenAncestry_plan_or_within hrec hk n (c,tag) hc
  cases tag with
  | true =>
    have H' : WithinHole halt c := by simpa [halt] using H
    obtain ⟨a,ha,_,hd⟩ := H'
    exact ⟨fun _ => rfl, fun _ => hintro _ _ ⟨a,ha,hd⟩⟩
  | false =>
    have P : CutoffPlan cutoff halt c := by simpa [halt] using H
    refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
    cases P with
    | leaf hs _ =>
      exact frozenAncestry_mark_of_small layerAlgorithm m cutoff n (c,false) hc hs
    | step _ hl hg _ =>
      let F := frontier_of_reachable (perimeter_pos m)
        (explore_reachable (cutoffLayerAlgorithm cutoff) m k)
      have hside := F.valid.edge_mem_of_no_hole hg.1
        (fun a ha hd => hg.2.2 (List.mem_flatten.mpr ⟨a,ha,hd⟩))
      have hg' : IsGlued halt _ := ⟨by simpa only [m.edge_edge] using hside,
        by simpa only [m.edge_edge] using hg.2.2,hg.2.1⟩
      exact (not_glued_of_inCutHole F h (localDart_mem hl) hg').elim

/-- The enumeration used for the finite ranked dual ball also matches its
geometric discard with the tags of the settled layer frontier. -/
theorem exists_dualBallCycles_equiv_frozenAncestry {m : BMap} [Finite m.Dart]
    {cutoff k : ℕ} (hrec : FrozenAncestryEquations m cutoff) (hintro : InCutHoleIntro m)
    (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k) (r : ℕ) :
    ∃ n, let H := frozenAncestry layerAlgorithm m cutoff n
         ∃ f : Fin H.length ≃ dualBallCycles m.toRootedMap r,
           ∀ i, (f i).val.ncard = H[i].1.length ∧
             (InCutHole ((cutoffLayerAlgorithm cutoff).explore m k) (f i).val ↔ H[i].2 = true) := by
  obtain ⟨n,e,he⟩ := exists_dualBallCycles_equiv_holes_exact m r
  let H := frozenAncestry layerAlgorithm m cutoff n
  let holes := (layerAlgorithm.explore m n).holes
  have hmap : H.map Prod.fst = holes := frozenAncestry_map_fst _ _ _ _
  have hlen : H.length = holes.length := by simpa using congrArg List.length hmap
  let f : Fin H.length ≃ dualBallCycles m.toRootedMap r := (finCongr hlen).trans e
  refine ⟨n,f,fun i => ?_⟩
  have helem : holes[finCongr hlen i] = H[i].1 := by
    have hh := congrArg (fun l : List (List m.Dart) => l[i.val]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      List.getElem?_eq_getElem (show i.val < holes.length from hlen ▸ i.isLt)] at hh
    exact (Option.some.inj hh).symm
  obtain ⟨hs,hcard⟩ := he (finCongr hlen i)
  change (f i).val = {d | d ∈ holes[finCongr hlen i]} at hs
  change (f i).val.ncard = (holes[finCongr hlen i]).length at hcard
  rw [helem] at hs hcard
  exact ⟨hcard,hs ▸ inCutHole_iff_frozenAncestry hrec hintro hk (List.getElem_mem i.isLt)⟩

end GrowthFragmentationMartingales.T68W
